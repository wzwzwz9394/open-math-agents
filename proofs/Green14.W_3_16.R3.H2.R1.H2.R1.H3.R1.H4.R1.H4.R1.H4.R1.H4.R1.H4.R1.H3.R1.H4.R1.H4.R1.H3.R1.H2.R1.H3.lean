import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3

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
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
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
  have hn : ¬ Goal 116 238 f := by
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
    ClosedState 116 238 (0x800280000000000000000000000000000, 0x104500920000000000000000000000000) ∧
    ClosedState 116 238 (0x4000280100000000000000000000000000, 0x904500804000000000000000000000000) ∧
    ClosedState 116 238 (0x280020000000000000000000000000, 0x4904500900000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 95
(br 102
(br 94 (k 7 14 0x4cc286425965a46e56ad9214b67a89a1a4d451d1e3ea70a153ca44597250a1a9d0711966213f2d4a89b5c88da570586b646489f2aca70f2649043eaceaea6a59196624d5294f52a16a99ce49127ca72754244d1f265720a54cde4a1aa76b2d61b0b) (br 129 (k 7 15 0x26d3e6189f5bab2464b52e8954c532408812de4b2904f9bd5913e4cade529dd341514d96e7ec952194a76c918a53a944a4c54890627f2929d3e27d76529022e50d95898c9593352664acc96ca5216e9f254ad4ad435391926c92a666325699a7d7711) (br 134 (k 7 14 0x11114f0b07d9296a458e13f50b41dcc494b5266e6431768594ca398c4ed1b47d374c9474dd169296a53a8c629b251c4953888b650b29d46494c64e55529d4c20e168f98a5389929eb23868e5289922d875acb54ae0b630834dcb9222d1a55874c93f4ad875396b430a5628e1415116c94ec3) (br 79 (k 8 14 0x11f57c4cc8344e8eafa979f085d1d1f8d8aa96edc4a5111434d4f55399abea5a3f8730e37916b5a4a8999c45a4a0ac1dae64356cb0a3e6b06d35916632acbb9990b68c8b18c0ae1631d8d73112fd26d06085305c28c9365ba9d1f2ece73f06358c4a9cc836c9368f88b16c609cd1320c9b53976133a394aa747cbb7e93b2b2164a4bb3987d177672761923ec9519ca919b4a7b551574ea3c27a7f1f998359573314e73a991f2ed0b1bc8b2d54735) (br 74 (k 7 13 0x4c94e99a4a4f2c64ed9c4ea4a630ea4ca228b09e68d9350c83bd933318a38c6b721d17351479a8a3cd5226495b53222949534cca9dac8b146a72d66b4913d9993253a4a2ecc92aa649367314c6320da317641aaa64d0ca3993539acfc529923e8893853245892c44ff2949944d4e112872656b2b) (br 144 (k 7 15 0x929873f0ca3a9feb692264d4d2b1121223da9c9d2ad8a4c8990ca9150a2c27499409723b142628834ad16451465d98a509725294e4f1864c8c5102a11129493a99459644c9391d52b20d166313221499132a1459726d) (k 5 11 0x102888fea147c8723e992749b10e4c9368fad4a7)))))))
(br 111
(br 74
(br 136 (k 5 9 0x9aa6696c549d22705132b546442ca354c9d5c8876c96b0d) (br 130 (k 5 8 0x4d496a6b0d4c43f4c55ea6b1515e3a922419772110e529572515313) (br 133 (k 6 11 0x325330a6a989f432868ab0699aa6630989757a485334554a2f4a964a6a45a0c2cebd4d48b9692d2bc8b90a764ee2a8ca8ca995313) (br 157 (k 4 12 0x17a52ace56a4a6b154252d46c314b59ac9519) (br 169 (k 5 8 0x4ac51b24434fd90931545354ce2a3264a1ce3747) (br 172 (k 5 8 0x29315425214b4fd17a3d9562eca74c8c552c34434fdb48bb30a7a5c94735) (k 7 15 0x18cab0837e98abd27e9092145533494c60d85198f364970655b8451b2499b26a19465984e97b332cca3319330db3629cbb558f7350f622d0628735324e61229ac851959a276b10d4553d708c96291ba1858ae509464bb554c99ad94a3a56287474f56590a128aa328da275f)))))))
(br 94 (br 80 (k 5 9 0x1163c93a3f99c4e98a3fa444e902752268fab422d8622e2659a772b) (br 92 (k 5 7 0x42d1f23e90a26a324458a644b4fd4343d419869d) (k 7 15 0x10aa33242d4a92acea28c912acfe6c87511683538a32d4b32aca90eaa720887264a72c851a9c9932cc427f0b96a127ea0a2670b3f62aad2744852b538a49fc51a9d358f8e14d62a11f28d5228dc2a1d1db2524ad0ec5f29c2376328e8ea1a0e170d2263f95a26e8995a48a2d52226914ccf6598811647f21c913253a52889a2ca52754ec5))) (br 89 (k 6 14 0xc52b41a587365194e9425490656b0c569fa8c9c260a640d28923c9b629525690618a99a254570a9450a3256afea4a26b1162ab) (br 84 (k 6 14 0x459124890e2456240992c5274a52b44d63e958e1226428cbf48da6a98a22899313864256c1452986295c26c96a2958a264c34155b0d) (br 134 (k 7 15 0x14330cb190661cfc518fe9cac6aa8c328d2256d4c30c8340a6a88cac2e5061cc992acada9986518ec4254a3aa0a4c8ad15ac52d502450892e4ad2ecb50f6c5529326193c4c8b520d02591726298c6c8631ec7330d8a8b) (k 5 9 0x25a50b14a515318d1330d8a0c6b195b898a127586c526afd28e9dab6568b))))))
(br 108
(br 146 (k 7 14 0xe12650536905324994a8b54b49d408829b4812559154ece4fd5126cb7466bab309c95ae1275053256749064a554d099a394d88ad4ad7094d2b6a2204953258b2b0b75b60a8ac84b6899c655a62c0c13e51ea63d90e957090251d2d5dd2b6053b8289fa8ae12de230d) (br 134 (k 7 14 0x5aca730cb51324a95a62d646196a29cc32d543a3af4ae9865ac9930d5da3b841fe3695a325ad795768f4d09ba328facd8358d5350ed62549d534e1ae8a1c6d1f5ac2caaacaa290a11653cb53d4651f4ad2a6196b1127a9c88b4e4bca64a730e5a8893750d3f30e4256488de45ad1e5705) (br 130 (k 7 14 0x9daead69982c8deb0974b09c692951522cd432a56a2a57a4e9b1585114a895328bd214a927495388b5275133d15da4ac2585399e91ba6a424f50a4ea8490921438b3619392457a5bb146196a4f92144d0b5e92ab9) (br 138 (k 7 15 0x1164ca54b52b42c22e9335d29d334a8b742d5a244a72b4c9628c512a9b94f539894118b5db3af44a96a0a927e82998fa53ab4955ed249994d4449b5a9315e864aa55a38453936bd3258b2b18a8c9420da9ed749eccd2b21) (k 7 12 0x155a9a7f1b47c256e26486dbeacaa6a83211873892b2909caf652237294fd1f40e7aa6853af49c895649773d90a32c51199fa564c4c309998d14651d5650eaad13330ceaa2ae4175612b6ba4c94e42e66955e889ace8daf43ac849dcad8b2d)))))
(br 100
(k 7 13 0x136bb27c9d13d49496a65094a92552c5495a2a81a4aad15e5b88f26ca68da3ea45665d93a136bb2149d4a89ad049e8fb332429eb0d524944be4a9b44e06c513a929323e90a56925176c52b4c15987518699b1549264ad5489496662c9606fd1331669994a4eb14ad3084eb14952e4de24462aa4fa4549d4c89d45612bd)
(br 96
(k 6 11 0x7318ca320c0d68120d4e5893252cac929132c50b82a6a9f15a859628296a116ab2bc95a558ab327a2e91f42dfa4f90a5295aa9)
(br 79
(k 0 0 0x0)
(br 98
(br 90 (k 4 6 0x9eca49ace4b3058ca6562c92295) (br 87 (k 4 7 0x18c56d8629a2c2f4a761a04951364795ab3) (br 66 (k 4 7 0xce4345d1b48f3a95a8b) (br 63 (k 4 7 0x2428b2544aa1a5318c4592a5ec4c73) (br 60 (k 3 3 0x12b1d45ea1a91) (br 57 (k 4 6 0x4d94f2b4e4750e23e87da6a1a91) (br 54 (k 4 5 0x8f10d50867225564650d2f55a8b) (k 6 15 0x1673f46c43038a847d224952ccb126c8f9587b488388f6a73a919434bd56a2c438de3d9362b44aa4ab308c3a9025312a9298c35b0c95c4d1667))))))))
(k 5 11 0x21aa91e5190bd8696a5097256a32b1163291fa4095a5ea9c89))))))))
(br 98
(br 100
(br 91 (k 6 11 0x1332e270c9513226498a65aa5412a9dcbd2192a1e51e270312544d215753513d4b64a9540d2e1e45cac51325522b3096a5d6644cb314e820d68da5c9d2b666bd) (br 97 (k 7 13 0x2be4b2f14cb10875784b93b2f5a95a90844cb4b6cd56212f1e4df4b91ea521cad3bc5c87ab224a38972932b41764a979e8479174aca61ec941752e52ae5379084bc857f43d154dd62b32368b9fa2b62a17d3790aa44b88192a1e4dd252e64225d6303) (br 105 (k 7 15 0x10e44d2ebd226b317a1c5135995211e4d9672154d3fa7af244ed617d5b2e46a91e59a56ba6f23e8da26125395045d3552d536427e9f42a44a9fe8faa2b3acd2b4b90e2cc9d2a52b2b51e49ccc298d619d363b8630ee9b3f8a943840db53744c632a4b95784d6de9f9bd5f216af0954b8ef1f598771c4a52a4ad49c5c0a6972b49111ea50a6871a5660ce4391eb32748ba952b25) (br 87 (k 7 15 0x49513645311fd2f038a3553499394b627172428993b4a64a195292275b8b96b030b98ba8215a529226b13c8f1769628e6c95a40c944d92e479744950b4dd264b9ae7a27a3496f29853a5c949eab33710271438a3a9b254c52d42d2925b1740e2623c930273390a47dc451e4a5c94d0390acc44cb31145293653a092d12f3d3e85cacd0344e2e6faf424d136f8df53e82485314d4fa2628a927534d62ea9) (br 111 (k 4 8 0x99a87354fc99927171372113abd242a9) (br 89 (k 8 15 0x2430f094c961e8712143bfc529625492a318928d27714d362d9271f02e95ab514c614393c35a421c4532b50e571254854f57c9e254b1244ad03e9b0ae931de3e26c93126b58799c1a8922e8e20ce9524c8d5a85c8aa931cc8d4b4772c50a214713f5526f22e5a921243250ce58ae456c4ee20bb171f4b52e490c9513ce87f9e46b0ce5cace92c84b144f0e3264848254adec79bc9da577f57c3e9213390a38c7cff16a54d2b92c3d2a22f4f43e06972829296a29a9112a971fab52a62e4b517ae8549e57516b5117238a6e45d2aa590f2d9a83ca4487a4a45d2a972a6428f) (k 6 10 0x1f4b78711b5271726a4aaef032f4498c23ea2e9d0ff3e90392a2e9b27e8b87b3f606b516a228fa8b8fea9)))))))
(br 135
(br 102 (k 6 13 0x2acbb24a2d5562ac5f1ac7f5d9860b79fa6aaba8e6091f2953c0d2b16247e6a4c52b4d60a9dc344a4b955d562354e1ccab7094a95) (br 111 (k 7 15 0x13c872553d2a68294ab5c4c44d164a8a5869cc6b15247d163ba4c9095a2e4972449aa8ea7254ad468952e56212a89a5c431dc3ba9d7a29d4747d3b52890d2d2958c51539486a71347d26b326a4991f29433a968fa4d669b10d484e626cc6498949059d9dd66bb2da415871a5455fce292858a5cbb23d72c3) (br 112 (br 97 (k 4 10 0x579565ba4a2f54e5cc845ccbcb111705) (br 87 (k 6 15 0x11a4eac619a869510d92a826314e12a2f94e11d4c6b68d5b2a653b472b49893b18a9a4cc68b2a653a86bd29e5396b03) (br 85 (k 5 8 0x13aa753c2757a3ed0525206498a7c848f40e268b304b5) (k 7 15 0x2748d14d4e9509d58d4f0d14553c0c632f42b8861d8fe358a6147a9a5721414b158c98a571340d4e226b747a2c25490a3e95a0a40e268b53a4c86a065e84693b214d5032f54e971212b4bd1270d40d6e9b)))) (k 8 15 0x4690f2920659adc2de5371252a9df56528e2ed6ebea049494790af440d044c57a5053190a57151214ac75a0a9a12b5340c4f5272b94c9448495a39030d256152b5a4cbd1265eaccb5b0ce22048d294bd30cba5d9212f492c356e2f424b5323d26b31664597ac333c143f853a38aea2c531bc8f0baae9f541499214d4bccad4135845a557f5b5131124d6da2f494cad3189d044a53189d74c192b40d1352d2652ede4a68e8fc9566116ada274f5742cd1630d0421c4e92a4391f4b44d6681a43255588f25282a7e8ca7698a6b4f12f4c6264ad7482a429a92f81c94496429a97b415b8a09f421c975992f4ad5b55d4f81c9576058cf6429589aa429e976712c5662c4a15eca4484c12c5669597b790a590a629f88b2ed7a95b64599764f49d39926a913d9ac654ed5))))
(br 93
(br 102 (k 6 9 0x9ac949491f4bc339992f61c5c5596e2dcea1cd1a0673358d4352a54408ea4fd2f1fd1a2849d26e9a26d4b0305f1fd1f9a88ba96b21873f5be0b0d) (br 111 (k 8 15 0xb350ca8a82a69aa9aa622cd33928499dc3526a4b184a8a768d2e6b25647f1cc9b24caf17ece7928a1ace2434bd2f94e92a1c8fa3295a1a14e8d5989d5ecf42966a1873756d2526e148764ee4ab38b91545d7a1b32d4d5312b7258691754c141ac9351d1a4650223296cd4b34952b45daa22f2d435254554a167175a53d2d3254560a18cb35ea54255334ae4a2f8815093d4974a6357b8a89b2cc3196661926792169590eea42d4b50c5ea7b7127a5ea54b8dd44d57a9e941868f5195167e30c9326ca714eb396893137498d653acd5f21) (br 106 (k 7 13 0x98b6529224a18e659a074f2bb792076b232b4a7a2cd1a47d15b6ab69bccc90a3eae8d9225694652b4dd5b9998490953413064fd2b9983b90ebca8b3f1fe57cad215985bca494cbd2181c94218e6b193f9988d25d661ce56a70a6579364a5218184b8f23e8c246abc339364b94e1fc7d6647d3f4be6717) (k 7 15 0xa517a598b93dd342f97229440a849b33ce430cb382a9aa0a532511a5e925528d44491a5093629c5f2e5253d8fc4f47d4989ba689b29d1a2354a2349b5e92481a1a4096626d7a25a4f0fc5f1fca725caf3d94c2f92a16a59c1446ca5412f48aa4a8fa94ce5d2064161a5eadc2449b5e91aad05922e81ddd1f948912557a71))))
(br 86
(br 84 (k 5 12 0x1366f9865d3fc69a0498a2630da70511546434d364385b314588a59a662cd196f94ed5) (br 129 (k 5 10 0x19a99c652b19b2525a449fa92a629c9b31708d92cbd47) (br 94 (br 108 (k 5 11 0x8bd148ba572d28e21e5b394f4166ba9989b2ccfa6f94e959338b8bb1514f0d) (k 6 15 0x2949b25c912c461a84828a4414b117c6344d164395e4b8fe53b7ce128e2e9c25b88ba66d330ca7354dfac91742d15bc90db49645990a3395e4392e3f94e25c7d12e8b2cc48abcc3699154b5aa79)) (br 134 (k 7 14 0x9182a32c3234a525c9b29c3f9564ad1facb1247ed24ee32e1082ce48946586494c6cd364aca96a691f26e4b848a056b116a524d4f1758844ac4a5a0844cb5174c52b4960ad3156232df34cd99ba4ab3) (k 8 15 0x37ef2b48df9c9b32542c6fa6f1346413b9cc951f1b315b88d923e89ae893174829c3593fcb22ccdf30ca7368b33b88fce4792248aa3eb340cac4da3e2d29c9b32542d1959cfc609b20c352a2c589128c9c26ca4d59b891f44d4b26eba384b11c237c7f58a4c5d1a62e84749dacb215693174c60932f87e3bb4c698ee49a9cdf1052c962be94ac336852b7d4f47c8f165c11159baaa8ca2692dc43c9b3851c26ad75664b54f54559504fd25aa0c15254c4a08b196abaa2895b4e0a98a4a13382aacb130d9a415c33912d35565576f28a8a5a0a7298a245454556562929c2515256ac650317)))))
(br 72
(br 89
(k 7 15 0x2790e53cfc9d9254e50b4a4e2af10d38a4b1f3fc5292b4961a368fa4ea3c4349e1789d478bd7fadc3c8933395e4d53112a3cd8caf20b3f27fbf249870d7375fc3c8d658a0aa70d27144c954587958ca3abc389727723ece1c4b92554b41676294469194094b2128f0514b132564adf14a49852903252e49544cce206a547870a4ce24296ed910eb3a4a294bd389163391ed3)
(br 105
(br 71 (k 2 3 0x95952a5) (br 83 (k 5 9 0xfd10e66c3444d0266964439dca9102951263a90d4694a7108190a568b952d5) (br 97 (k 3 6 0xce8b1ec8514c77) (br 73 (k 3 3 0x2047d1528b) (br 69 (k 3 5 0x33a3eb1284a9) (k 6 15 0x14c85a3e99a56b38b92f4a12a4c6971cc579ec4e57b4357a409fc1bd625083eaf4d529481579ac18c534acde9291c771025e942549174955e870bd23495579425c95217a4a99d629b))))))
(br 97 (k 7 13 0x7723cad90a4d21a7149440a9ca387723e6e455193f50d09b05ad89ca6294c150d21d21389212bcb592972df1398ba564bca78aa4a868adadf0d2f4a9828bd43b6422c6b23d4a4392e5096a4dd622dd031bcff23d4ecd) (br 91 (k 6 14 0x14c2c6a98c62993689a2d9a274fd117595a4aaca5aa2268b26d2b2113390a524ce265396a4a4d94e64b0314a82925709b30d2662bca51dd161bd36bd) (br 111 (k 6 15 0x95a994c7b42d5b0bd1350c31a266b0fa1625f1ad1654a4c434a614b0d39814c813c92a5890e19d4d6345921256262a69fc3458e1a771471c6428b49952a7216ad8a64987344c3ba4d4e9b) (k 7 14 0x113454f6bd4349524ca922c49ad644e9e929c48f071458f6b9a8622c9d49a06e12520c7535cc8bc4d4340e9e44c634ac92c0c8e2f54340c8d495c240d2b385265051754b5421a7140d1aa09025282068d24d164a9c5c22548b11f459368d294b1669fa2c4812a412d4a40a168b478969c245af72b0932c529459032145c3f48b39aa5aaa7))))))
(br 149
(br 51
(br 105 (k 6 10 0x8b2531730d334944a91647caf23d663ba2452d5b58e5e47a3e4709b23cc14589b5e8ee1371f2bc8f59ce42565e47a3e7309356d5e47abe505355763f0d) (k 7 15 0x2f44fd1f52a524097ab3037a2e9549a865e8f68193f23c45a665ac7c49517204b54990e47abd662d42d5434aa0624c4359abc8b4db8447894a77259f8951363e45d4157b542548b25c4a936b11164e95ea512ebd59b7ccd16a5995e4097a1cd392254a2c45ca4b216f89322c5e972a117290a75c2284a54fcff2759ac3))
(br 58
(k 7 12 0x7123c4592a5ea8681b848b91770af6d50e24296a1f44d60935234a53fd9a548a96aa9c35a8ea19531ed3312a7344d4edf0bd22d174cd254288d294bd3889329cbdabdaa29d82254811dc8b18d1ed320a94a2e15d3351e6e4352925f17ad8458c64b91a81abca12964a3354e29d72c3)
(br 30
(k 7 13 0x8689a06a71cc53a2c8f9fe3555e930af6a8856c99a9b07322d4e4db7c24d531fd4e4d95e5eb4c46a0a235aa23ed53850e21d625eacc564b157abe978909c4fd379fe6fb0c458ee7f92a5e8d53656623cb10f68990ea76f91f1fc934bda623c9329d8629cb512661a2c21d4e494ff4368eb340c4e92a53af55e4b)
(br 23
(br 44 (k 6 11 0x1ec3f9f8fe24dfea725cdf27e979fe6fb0c5e8a1254972f4d65387f23abc224e16a90a4951347d8225ca92bc7729dbeb3) (br 143 (k 3 4 0x10e5c92ab3) (br 151 (k 0 0 0x0) (k 6 15 0x2792e2054e8f2fe7f166ff14a4794edf09308c43102632cd0392a2e21cb15a94e6f8f6af2feaf8de7f9be66b0c2cd5e27b1eaf8ded3))))
(br 16 (br 44 (k 7 15 0x4e9ac7b19a609aa4fd1f45a9c2e4c12d4a170902589aa9325c6c8ba7e8bdabdaa66a6c44d4e3d8b6319164b936df1874692a608d24097a24b7b0c4ac975aa12a8b2d4c1708936cacc828872c5216f8b129dc266b0c4d5291839d74d554f5252e80d90219a9d2530ef61c4c19ca1ad3) (k 7 11 0x4316c8b44c930952e63ebfabe7facc458a72f4b12949759b7c318863d86314e8b4985aa4c6ca9c4a9827fd1cb959a8681abcc7afeaf8de3865e7f8b1485be66b0c24ca7578a7278dec78938f87faf89522e5ed3)) (br 9 (k 7 14 0x12e8f11f5393c3f57c49dfc8fafe6f1665ebfc23c8b5390e2752edf4bc10ea7295475988625423a2d2631a8681abc278de6cafeafa5e7f8ff669bec314e498a724d5eafa5ed310e226af4586aa9c230de5a91c7749853b54d94d92e17a58a9c8b25c44d4e9b6f84e91657b544990a5eb644097adf598bd384df618a726d9a47c9f9bc5ecbc589aa5eabda659) (br 44 (br 105 (k 5 9 0x41482ab2a097a714d44697a8527e8fa5e57b5454966c1) (br 97 (k 5 12 0x1412f5053fc850774b93adf0932343b14d5e5e9725996253b84cd) (k 7 15 0x5310e5e93a6b1ec33686b1a6619a26818e1354b13993f47d16a70c11ec6b709416a842b84c1116d553a4c5e99a9715e45870af6af6a8856c99a9b0d6ada8e0d7431ed33162732b2a6c4d4edf26a9491229cc1588b1409395e94747c932a4929166f21c39a9cbdabdaa0bd254e2af116df2d4c1708d5136bd15e2790aafa4db2b3))) (k 8 15 0x57c6a8b92c4a58f8862ba3c4084f4591350cfe378b31ec738f91f2a6219fefe2cdfea71fe09eb3478fe931265991f3fd7f494a76a99a9711e2e52544d2e52845ac47b1ac94a9a52c4c94a1d4edf4bc458c6218f629c4513cd5102631aa9b94e8b498709aa9312a828d643a9cc7aeeb995752ea67fd1d6629c7fa1a06af11751cd9cf9052c71e11f8f37afe51ce19788faf9fe4f5331acb1485be29cff66b0c51d4e4992551cc324ca7578a7278af378a7c784a9729729c938f8499febe1269522e5ed3))))))))
(br 156
(br 58
(k 7 14 0x3f4cd4f452898cb4fd3350219a812c877318db171258bcd423d5e58936699565385ba9cab20489112c68f27ea9aa52c64258d3156d3b9f8aaa9d2556e6a8b1165798620a9aa0477699b22948bcd59b0d2428fa529ea6a26ca125da6226a76f85ca95b2bd21a4d9294648ccf5357095703)
(br 37
(br 51 (k 6 12 0x25c8f24c506425e95766aac5ab7c319162acee6188b13c631dc6b49b4c47d16438f22668fae481495134b91e266df47d2655acc31a2e296932149723d6681835a5c7f2957aaf) (br 94 (k 3 6 0x1be3d96e9729ca1) (k 7 15 0x29c7d284892c453a82829125095658a046d1c26196e409dc204c324d4e5c96a63c93558813855f17116579a62be2f3503c96a8d224c36f962578b1a66df57d1f49956b326aa08ab829630d1194d5c303)))
(br 30 (k 7 14 0x52a2cc1334d937c9b0a51bc930a6ab23c9b4588b23c9e318bd284eed307921487499567097a3654ab31665eabc2c5565b936539420ee930da5d1be2e16257937179a90511ae1182b12ad6614f0516eb18689ab86062857a59) (br 23 (k 6 11 0x2d40c31740d025eabc66aac25ca15eb4c2e52e5584d2e4854994ab30b916eb510236ac52e1c29742881a1a36ad4852e4b1498af2ad122046d40d0d2f54259) (br 16 (br 51 (k 7 15 0xab26c2f4f252accaf0a5284fd4162e102b1485169a8c35048fa2e1a2ac8525caf26d7a11eab284ee13caf23d66d305eb4c7f5296a4d966204bd57b645c96a295664d86b2ccb92f55edf1565ca2e9fa6a869360b12947190a2d35435a6cd) (k 6 12 0x58c851716eb32f42f4692e4a13d8bd38935434bd42982d306b5785309c69464c1598a72bcb32e6428697adf087539365e95e5996a5c9254350a50b64539363e9624086f2062e9aa1acd)) (br 9 (k 7 13 0x20a81384b10de498cd40c5c5890296cd41e5725a91242acc9aa0a58c3470c0c2bc6d2c53650af42269723d625c96a34ce1498b56f93610e9723c9b24d662ccb918d03136bd5788f4bd3f1363f2bd5667) (br 51 (k 8 15 0x2268b40cbd304b517a4094a5a982b31474bd3324d2e4296ac31665eabc56cb95896a16a932f4a55993624c7b44d430ec471ac4994ab356cbd57b7c44d1f25c93215664356a509365dc6f09ab3434bd57b642268b45c7f5591e45e6a4b8ab157352961a4db340d68d1862ea98a52422991eab26644e42a9ac4a9ab69b45a6a26f1726e8b868a521c7f0be29aac5290eaf1169b5e83f91eab284ee2c479136439bc4393caf23d66d3) (k 7 15 0x47c1b47b4696e5890b214d490a33030c1aec5cbd17a508b92f4a13d881285412f4e24a535434bd42982d31125090259844f1e7b2162e4a5514fd2581a1a26d7ad9049c5d3557881538b50a68ca8a9708149abc9b10549a9d66868a2a5c7f2857adf1564d9425c9625389aaacc326a588dea78b9052c61acd))))))))
(br 58
(br 177 (k 6 13 0xa72951654c842954d2c632bc97d94953170b73fe5229552294956caf45b98653c0c2bc9b972c3116bda9e4218f3fd2fc58772146d13a98b3c851f9f853c860629d1b47e1b47) (br 184 (k 7 11 0xa68b9287299e8d5624fdbcc8440d2f3067aa6a0b131439ec7cbab127ea9a9aa3f0d172869212e6f294c94232b1224d92864216270c65794a62e4d4a51347d534fd548d5384a93660653569095a28fb294d52d3f57b55) (br 191 (k 7 15 0x232a6a0aa0af26c88b948da3b9292955321093384c38caf254a53171b2b49a661af4669b30305794e55a4c5396e7307629ae635b4c5492a69c4e4261898acf1330d7a5cc1ad1ba9b06b9abcab30e1a15653c850d30e0747) (br 198 (k 6 14 0x54d031c2a69629aaba2c64281c65790b234a07692f469a326aaa490a06d9044de56912a50b64b990869c85521b32147c90c4d7a5a4b9126a197a61b7ccd3661a2bd0d544c14b60747) (br 205 (k 7 12 0x1869697a81a5e85a268fcc492a2681ca489869987912e52544ca634cb73b897a25694a4d7211214a4d94a8cd354d981852963195e5298b845d62254e250ca45b94ad95e8ab30c69a6ca714e774f55355) (br 212 (k 6 12 0x125252b4a326cc842c632bc87754e53171c26a9b3030b1286526caf4a0b1282afa4994a9aaa422729227795a4d92e642364b92529ea5e98c4d7a1732147d13548b92546cc961a173214360747) (k 8 15 0x92c656914e3e962528ab1c4ce4a4d94ac84b48d990cfc70a9a6a9b303282384b18c852a26f21bd351dd5394c5c22eb11c4a1949b2bd02f37898a43954f6d61a529415262e73134e6a52aa4559134dc77286524a54d3c8af285b25c8aea4b294fd692e4d94a91f27a7ec849ea633554894ad2549b25cc844a67ac2c6d1f2ba90a7a98c4d7a12639a86e1334df286a716266b0cab868af172669b32125b0d81d1c9a929364949b2951dc9ea9a7eaa6422629ec851b47d135e9793656986a0623294ad254cd4949b24f54d3f553210a1948d3549b2bd242929b303252bc9038c9194a6a630c5eabb7)))))))
(br 105 (k 5 8 0x1ac6314255a2c53153559dc4a4d94595ebd14f47d6225d7a5788b52956b3) (br 85 (k 5 11 0x5cc84a19870d40c5a4b94852a4588b8697a4851381b845ea06d50b522e3eb3) (br 87 (br 129 (k 0 0 0x0) (k 5 15 0x6306f37d8f49a86898c6952f4252892e4b520526429aa3e9865e8935293a2552eb3)) (k 7 14 0x236bd4345a94a8b40c9304a4debd4582794c5e9aa4096289d1422d7a6a9629540d2e3843baf4c34e84f54b92a1690cfca59254a521a9ad24852525b7c48535709aa94c7d2610282a2658ab234a2c9d52acc7f))))))))))))
(br 92
(br 108
(br 102 (k 5 8 0x4944fa061fe8328c9b5ea9c95039a6651a7e2228d4382962bb) (br 146 (k 6 12 0x3ac452f0d346623174ec51a7a90a5f4d0d35296b4116628d3d4f90a43c9f1b53d4a95a093a396695a2e698f69da561ae104a8f6af30dc230da64e4a527d6f05) (br 130 (br 74 (k 5 12 0x14f25a95a43172d4386c2b4ab286a7a96a925d1134368a4ce5b8925a95a5e8b96a99c4485) (br 94 (k 6 14 0x599f58b24295a1f4328a4d2e24aec3b511b4b5493e89ba913e4bd2287e74a19679129385242485069593e85854a962e4ae1f7922e8d89f4ae4287db443d7d61ad643e9e5ae2f0d21f3d) (k 7 15 0x28d0b34cbb29a2e8fa8896da0b0a4e89da48832ee7aa92564ae6e152c35e4751f56b8da2e968774e96a30cc70d0a35d8a52343f23d4e294615ba7c6196e1527d16f2d52895a1f8721e694e8a3cad3344d6ab3))) (k 8 15 0x29452a7c29531ac91a88a54b2a8a4c52a2743eb0a989d42349b3289b3ad145993a4f96e4da9411a4da7c914aec2584baba8df56a565abd111a78bd6f98614690af45d1d453a2eb123290b8420e7a56a728ca2e8fc4490a7a98e950a1d490b8445d0ab1446ca2c4536423c9628d1374c52b4b68e9d9595ae2ebda28e11bd110959765d589c2234b12ed5a42a23171118b8fb5d0b350d0b5e85d46895a7e22df4ac34b5))))
(br 102
(br 93 (k 7 13 0xb10a32783c9b49b3f8be2654f030c981a0a40d56869dc4c92b2b7174ed4781ae60a170c46c79ed5b304999984ca9c4897c9b398911ec7f2d45a9dd469f09f3a8753f4d2ac89b20c533f4c15651a14cb54951728d92444ff3253295) (br 83 (br 94 (k 6 11 0x11f4c51a4ba145328e7f86685a64b2abea6a6a8b8834d67a859ec20d0f4692e4faac9b11b9ca1ea3) (br 129 (k 4 7 0x2562ae7a50e8f112c45890f55cd517) (k 6 15 0x11f4d4ab075114695655608a3ad15254c9654d56242e0b0d065d055f4fe3ea644d4fec123ce6b189923c4fc46c7ccd8358cf64d87f9d465495054d5064ae269f))) (k 6 11 0xbd17a9912a868954e8ae44a5c20c8ba8d7ab10998f9629b23c9993217a994ce1640d3358adc309324cc8692a9945cb58584ca7d6b4cc4d53f172668bc0c8baf562ab)))
(br 100 (br 94 (k 5 8 0x13526a9b27c45c759692d308759a9fb0b1354867abca6634c9b27e3e9d) (k 6 15 0x3eaecb323c4f9671f2069d06994647b0a98a552512527e3f5d8ba06a6a7aad1768593a518ba2565ea6a262567ab51766998614a4ec847928cb14f91f146bb24c47e6a9eac56649606fd)) (br 111 (k 5 8 0x952aca744c55ab4b527a5187928d7624562c312d9e94610a9728d62bd) (br 93 (k 0 0 0x0) (br 97 (k 5 11 0x4fcd31528197a479669d24251a0a2a51751da6a70972447fccc6f2aca329d7a81966b1) (k 8 15 0xad5393d4ea17054648fa168bbf45992a8ba3f2524a53c7f4fc9fcce0a4153d1318284ca0d3f7ed1c4162e92cac58a44415258bab52a53d095053511a7e93a23d5b0b5443ca42519571f1111ecb71623ca6ea54955a2b52212e53ac5214f6566d2564ae3e9aa7a828469565894aad85a561a29441922b2a7b054344194aa3c2c256857e9052dd1a4a8675292b2461ab120a95922a3a756651c52cac910932de0aad54b4c5290a4ae4238895c5d413fd354f42cc921fece50d1c2852e378fe55ccd62156419371f4ccea17c9996b245358b9327f15e5b9d6164cd172672b1225ba653abd)))))))
(br 89
(br 100
(br 146 (k 7 15 0x26aa3aa6a6a7c2f63c6f5bc8f28e505171c269a4347a589ecd4ff9993f9dc7c9e88911349cf4a35a93d7ea3f2916a5692a4f4264a34aa34850f2d511a33ad46996ead33ae493dc3bf5131513d485aa4fd0919d6a5b54a22b6dc4851a34631c4a5cb54d29a84cf6a24f5210879e946b516a9524251a9a3ea966a07d4fa3f4b28d214f5fabb16a94a9a4f541535294d894a54ad6987d294ad7096ed9) (br 86 (k 6 14 0xa32bd4a6a91f4c50a2652b2d5353d424b50b5a487920d3d2c513c391f4cd2d16a61d253d554b6846e2264b54252b150618aa12bd0932c63e9e9374ae2afd) (k 8 15 0x1871f59d40d4afd1b4b707da596289b550f1fa3694689ad43ea6e4d53344d29485aa96a2a104e12ce9d9f5fa5ecf42daaeb5490976aa4254a468932661a62e4ca13955fd614448d968d95e9374852b16b4922eb29174ce932d2165daf48d8a92b2665aa13154b4425766caf421d3b998874ed293eb567a950951f5214f5761f5265753d5352d6c887d9d4b4f513448892a4176ba849174ad6596a7a9525a850bb24d2a8d8a93d22e85a3f3511aaea7b155a8899773d5352d217150959e899214598ab657b31)))
(br 106
(br 93
(br 146 (k 6 11 0x46d2c45d474ee96952a2a4cf505484d9b26c1a42bd8df4fcff95a069b10e5c5174aa52525299ea433526a4ed339ea4319) (br 86 (k 6 11 0x19c6b0d6238f233a6c571095789eb7abe42d114ee3e465fe8704a87d6f8f95e7fa5c3c8d647c4f43a0a771872565681a330f) (br 140 (k 6 12 0x274d94a4b6909c89174fd0b3fd354a9691dc79a4d9c235699aa06a4d644a982999be2673543d4f3d09ea1c732047d4a86725d069bac450d33be949b3a1f21) (br 152 (k 6 9 0x132ac982871533d48424d3220473539be365298ba1295212949b2609327d20a9e8c14391f43d354249aa0a6fc5d2a89) (br 158 (k 6 11 0x37d2929c274c12c479a49353492143ed24ee526c9f437cb529eda169495a4d9348b5c084d4a53729cfa89) (br 74 (br 176 (k 3 5 0x105424a4c440ec850f) (k 6 15 0x3eb02ac94a84b8220913b52537f2433721294885c8529426fe65496b4a234914e848af4fc9f37ca74269391129c8afe9ba938526a4d6225fd0912c3e93b115a6936d)) (k 3 4 0x871e496ac4298d305)))))))
(br 91
(k 6 13 0x25212d4e588aa39b044fe324492a9d24a2c52a972524a6329da6a9888ca634f4588b4c6f2aea828493d44d7340d051834b92c3c9891944e6625c9d929152c612ad)
(br 105
(k 8 15 0x7f91f3315d1f29ea708f3fe662ba3f8304f25c6723e66538af6b29e7f92e578af47f9615f6b44f66514c104e57a573624a6f0ff06285312273d8589eac51f1321f5626f1b2af33d1c42e9e8f95e1215257f379178f8879f9feb109d2272a42efe88a94276428ba644a4594a8e24c93a50af507550e12f52945e3e4dd5e15e47e6c3647c53a3f3f19917265414949fcccc614eafa9cac23d124e8bd6c8ff4fd62ad)
(br 90 (br 130 (k 4 8 0x9e9429889b92cac389429f24b0f1264493aad) (k 7 15 0x859b2ad43c9f1429295a4ac9f43cadc893528e9ac975a285252b44a24ca73650b19931424fd4d5112091f51d3329cd942c9f4b152949b28593a5d11798a1288a53750a98795a4f888cac9f2b46cc3cd615a54b846914f311294929c9a9372519869364a92092b1530f27cad2794921729364a92ecf4266da4495a27cad708ad27d3622a44ab552a1a1713)) (br 96 (br 133 (k 0 0 0x0) (br 88 (k 5 7 0x1527eac29521296d247e9f48b9731aeaa5bf1a4b4a8d558d4fa1f19) (br 83 (k 6 9 0x4eb84fd22e8f964275c2549fa2f24a3d22682a0c4f5599a9c2509fa4f46b44e329f13d5666a54a330f) (br 78 (k 5 11 0x232508fa128833d5644f8ae478de398fa1f5025ea548ba1eb7a52a3c4c50ac28ba4b05) (k 7 15 0x13d7091a9ac946fc4d1915924b0544d3749947b7a6620a891c887c4d055648624c6743c9a13549adf3d1119ee0d593089ad1cae0554d5129f43cd729296ac83b9ea4a4acff12bba8e2894a895268832b93d5654b255253089924cd71f))))) (k 6 13 0x25253a1e8b14e972bc258ded90b2252e126db258a173d15e3c89538d244b9166c84c94f47166173116226db2ad04195a87a2cdf5890f1649f53a84b3a7645a1e0f28343d429d))))))
(br 108
(br 94 (br 134 (k 5 15 0x631314fd1f2b4914ad1624a764ae2ee109fb58b5a391f40c2c4ae2e85ad6d326c87a42b7) (k 7 11 0x51e932d2168bc842b32daaca44ada62bc9f859c242ec31512a28d2925295709475ac95a6695699365bcf45a8fa9da8242cd32dc4ab84592524d9c27d8aa9a50c9b2dc912faa38deaca565b31069dad5951ca526cb79689b2de2aad)) (br 97 (k 4 8 0x2528ba4a07b871a53b05454a51c25490eb5) (br 91 (k 2 2 0x4fc6f) (br 90 (k 2 3 0x10545525) (br 93 (k 5 7 0x26c859528cc5426c92c453258c342953654a1705088c35254c94a43562ad) (k 6 15 0x954f411f339067d46489528994ad174a52a5093a43c942c4419029921d2a242a4d1d2b52c542c52a4ec3488a4a8aa7a8691f4fd62ad))))))
(br 111 (k 6 14 0x20a9d2b48c95a7eac4a3a528a912b504ec950f2c51311b29574989633545e0a3850512b355ab04509622c5823854ebd17abb) (br 93 (k 0 0 0x0) (br 97 (k 5 9 0xa158bf457afe4565648a8e9d13a8aaf44ead4ad) (br 94 (k 5 8 0x3f4ad42c9d23e20cad7f97d5784f3fc87106254838f99c4a8ca869bd624353ad3) (k 7 15 0x1358fa568bbf4ad4642b4b58fa522d54f252268ba2292c144a90b257150712dc8f48906a7528a14e94f47c831648d2748fcac28495418ce95922fd02aa14e11f67a19d2b3fc914ac144dd1f4fd064fe5614e45c7cb748c3562414a54349154882c2c9d04d2563e525fe9f96eb15688f11f2b11f95bf4674e458ab582d3))))))))
(br 80
(br 86
(br 108 (k 3 4 0x152bb34ccd) (br 102 (k 6 10 0xbb0995d93a58c347ea4a47d1b4c52586a0445d564d94661a2c6193645d772b1624d946448a52c5770323e9f) (br 96 (k 1 1 0xd3) (br 106 (k 4 6 0x2dd1f2c4d309b699568296ebd) (br 111 (k 2 2 0x2f4b1) (k 6 15 0x10d33909206b14cd2570b0c2124f53152447594ff153f50d14689c2c26e95d25558aa1a7eac5a6bd2d4bb))))))
(br 105 (k 3 5 0x3b952c312a54b04b7) (br 108 (k 6 14 0x234a50a982a2a40a4a4e94ac32bcb120a9294a4eadcb511a8c9463883fa7c6d264a35887740d865ab342a29f2051750ca95a9225796ed5) (br 111 (k 5 11 0x152c12c52120a107472050b3fc2c68f296a946bd2ed0d) (k 8 15 0x11727c7ea0aa913a2a49d41916bd2acb12bc1cc7b549024f97ab708345a568ba1e818435331957c94a568ba0686bf489c2d3e12aa54a505234a32069920639a7d761fe94d0c389548d27298a1a94bf47fa530b5e81cbf42b1542c9c56acd041cfd494f89f4592a57d053f5431c6561c6063f57a106cd2a47ea2292cac4f95641c5c27d0621d5645af5aac120610efd27a8d5eb0c94a2e548870f642a7ca522e86a06b1669564352922a0b24b0e46f94b54a35e95e5b903146a920451af586e1)))))
(br 77
(br 86 (br 105 (k 6 11 0xfe3b93a4996222a7f24c9d2c52b172a4648c92a549193314362a193159e8ff47d622948fa36ff435b2bd1535ad1640895c5d2f8fa7acd) (br 100 (k 5 9 0xb11138b9523657aaf1628f95e5e92a54a8d03206b7) (br 111 (k 4 9 0xc6b58cf632962e86aecb1) (k 7 15 0x15281a648d29457a2e8185aaa42947e3fc5ca8ab69ec0d7655b54b11aab72a6a185d4190b89a060838abfcb72950d6caf42f5aae105ad0d0558d5386a268b88890252a2ebb819164f94611796883959794364a8fc443660689a954e4351325e58c0d6ecd)))) (br 105 (k 0 0 0x0) (br 111 (k 3 4 0xa913ebb2acb1) (k 7 15 0x992d4a528641a063b93e5185dc0c8797648a544fe0689a7c8b5b9564d52913f05444a55a845adc9f21a9958b349ea164c9623fc20d437fa833113e951470d6caf412a4f916b72c44593abd66b84930a90e2b1a269f5a95e1f48327c955e9212f489a7d6e10e8299a83095555839f8ee95d0d76d5))))
(br 74
(br 83
(br 105
(k 6 15 0x85a8ea526494a0a5492954e56b1892a672b2a68e56b04ab15ab124426aacaa7334f5152432942eaabf953b193f1fc3fd0c6b4c68e56adcaf)
(br 108
(br 73 (k 0 0 0x0) (k 6 15 0x10328c4a50d1fd03a894628d03a1a3240d1abb08d889fea92bc46976b52c47f88794ca3468a3af88b13e8795a7b28dc2bd))
(br 111
(k 5 11 0x21e4f8a2d5275052b42946654a865683fb54e6bb2d489af4a3)
(br 106
(br 73 (k 4 9 0x4cc3d61d2512e56878b73853ec1) (br 57 (k 6 11 0xb9a269f1c2158e254cac4fd433f87b60c3354ae6bb13e2b8ea529321fd735d8decd1fa4fa2eab25685ac497) (br 137 (k 4 7 0x15645af443c919093e54adc95a2ec1) (k 6 15 0x51c9143c87cfd2b0b748a8e4fd769581fd0b5d97a5896f2d1764b9535117b090d6c10fe95a2c673309f50d7645d8c3fd3f1fd162f4959226b2995753))))
(br 102
(br 81 (k 5 9 0xde3f9feb72f48f93a7faec709828dc3c45a44ad) (br 57 (k 5 10 0x3ad5499216a514a4cd1c3a93252cac438d23aae632aec972acb5) (br 137 (k 4 7 0x88cad1714a5b8b70314c4faac3f91e8b) (br 129 (k 5 9 0x569825ac454705f3d93e4795645adc23e66a9a2ea3a943a9226f) (br 169 (k 4 6 0x15a6b4ac244d653256568267f8be8b) (br 177 (k 4 6 0x14c8fa86bb0fa7f8be47a3e8b) (br 153 (k 6 15 0x99304d62d8993d95645d548ba239d09f358f65591645d11ce964609f495d0ca3a57310e24293256a567fa231f0b745d224fd37485175da5653) (k 3 5 0x9faec9143d2b))))))))
(k 5 10 0x2068ba565cd6324d034fbf4ad0b2b522e92c147e946bd))))))
(br 100 (k 5 11 0x25a495314bc5d092648f2dc9f1158b952a32264192629546df) (br 102 (k 4 7 0x70a742962e20d325aaec85adcd3) (br 96 (k 4 9 0x5d91e4592657b7c20a92a4c778b9525e91ed3) (br 105 (k 4 9 0x25c85abcab8b8d9458b14c6124caf525) (br 106 (k 6 15 0x1172f52b9990b4648cae692c7c5e9ad314192ba19264653d49606bb23c20c935dabc9f1258197ab7) (k 5 10 0x106af086b7d175ea2240c834ca4abb08fa1b1737c995dac4b5)))))))
(br 71
(br 86 (br 134 (k 4 14 0x1114151727ca76696eb147d1537cd934d0b) (k 6 15 0xd30e12354e9f0a76a9b2648a722ca35a982a90df609b249481216a69c27e9aa92a7ca925c549b2af648a7668b1274a7454e161c5c16eb112b88a9d9a162b72d4af6a8b728db303)) (br 97 (k 3 7 0x86b34d3274a530481) (k 6 15 0x1254144d53e45887465525595e90b54225aa8cac454a4281adc5491695a42df22e5bb650d1174d4834343dcad1622e061625596f194342ac835891a7d2253ecd15ed3)))
(br 68
(br 83 (k 7 14 0x2b49d82b04a50de186b1264828c39a9de1a10f9a9dc43e6a5ba8f2945e062c46916e751eca54585110a6515a8316c7b2ed3ecd13a528a55696a3fd052959ad90ad2f8de2a4ad5b8ad2a5820ee52c345296e8b66b4cdf162668cd2c466a2e2e1052c506a991689926c12b4bb1165d92689add3e304d3414ad2d498adc5ac4c1b6da7eac552d5) (br 134 (k 5 10 0x2c50525698a4a85a3ee137d1123ed31767099ad9) (br 84 (k 4 6 0x4ea165dc146a9a661c54fd) (br 129 (k 5 9 0xd5334b11194948c9633d6a98660aec4f5769896a6499a4f946d9) (k 6 15 0xaf0a324d76699865585da4b4b4c4699571f424b140897126bb2bc9e15e5d95661a04b21aa6c99abb2acc3318c918655a04da3f525454b5364d5186cd45c5c28d3f648aec95b26a8d55b99a9f)))))
(br 86
(br 134
(br 111 (k 3 6 0x28e8e8baf4b522ac3) (k 7 15 0x8fd1453a2e8fa16a525a95a32acaa629c9985a2e45ecab111942d4b50e5a8b88318ca38fa5647e4b1117685c142328322d035394614eb16196ee12f458a2a85a3e4f45952588ab2529031f2b270a2222c8152c2d0566896a3654c2c85c7d7ad3081d1d4e45d5d1529929d255d96e5a84ca0ca322258aed9a42d6b2dda6d9))
(br 129
(k 6 13 0xfaa1a571151d4e384819e899204a55d85bc45693f51926562cd1335b96a5e95e1538d12521e8d774257625cbd27cb758b545894657b24988bb2964a6497a4951927daad9)
(br 94
(br 138 (k 6 13 0x234af15f0b226b70592c52e548409f4af518975554a4c51a2dc774cb4c3ea568f95f2dcd342e624147921d2fbc898a2c7d29e7ad5099b653d8591a7eb7c84932439be425464f8995bb24c3) (br 130 (k 4 6 0x5397658b54c322e8d962d3) (br 126 (k 4 7 0x14685962d330cdf23ec9) (br 132 (k 4 4 0x25ab121e61aec699933d) (k 6 15 0xbb42c95c4c283398593216499589550a78fa2e8996f452aa989d4a56c859608a49136cc2d43235be618a327d474f5332dc5190e4fc7d932d2f2aa89f24692ac8914c89ea5fa352c69c7e62d5)))))
(br 84
(br 126 (k 2 2 0x324bb) (br 130 (k 4 7 0x14e8ab0cb71176aaec4c62e95b04d3) (k 5 15 0xc334c2448d4ad17265764992e4593e539a6226a709343a5ebb5a9131e56ed5)))
(br 161 (k 0 0 0x0) (br 139 (br 79 (k 5 8 0x1c28f9fa92b04d922a859152d4d5106fd29689c95bec922631946cd) (br 69 (k 5 11 0x1472d3850549447c52b4d13539460bf334bd1f55b34df2bcb510e99a2ac3) (br 54 (k 5 13 0xd319aab30cbb29c294a3669c28a9aa6c9be5d96a6498677) (k 7 15 0x264d932509155bca4ac8a3371122bca628c8d3354c98f848a8c8744eee3269684d74669a66099261d24699566185d94eb121496c245de2d25464d642d153e8d3334c98f91547d0998a0430d9a6c9aa6486195ed313a5190e5d986cd3546195ec940964559b26f9c26a9a6608a36498634c872bcab354cd30c66aed0263)))) (k 6 14 0x294ff47d4ecd2929c8f266b04df22ac32bc82a32558c6579aa2c56e419be6c8af37d9256da32c46b47cadaacb198c8f90b53a0d9a08370aa689abe7eb34125c2c1182df1be709b260abe569f)))))))
(br 134
(br 105 (k 4 7 0x274a502f8da32a1562cd272b7) (br 111 (k 3 4 0x5192d82af493) (br 108 (k 6 15 0x519624e919274b166b0caf070a448b2749927d9ab72d45a99abb0b716e51b848fa4298a5a8a89b7d4168e166ca53d4325696c16b228c9fa98a2c85374552ba697d2a55f3862ebd) (br 102 (br 79 (k 4 8 0x346b708556cb7a38cb0358c4c892328f683) (br 69 (k 4 10 0x9fadca6428be3fd4ca7c0c8323ea3) (k 6 15 0x10ea51d49d389461f532bb0bb4c90b48adcb50723f96e3eac49e976244995b8831e4655896a4f2a248a7a619765893a5a9644ae8f0323e1328328cc372d8f4fd034ae8ea9a0a8ba16bd))) (k 4 8 0xa32746b21d514f50517ab1)))))
(br 140
(k 7 13 0x4f93545d8213e54c844fcf576d530c61c5445daa619befd04f17d865556320d0f29ebb818a520c41a06b124481add1607320e7e90a065908c2c4912c8475526b31135b9ac699c7c0e65590685265623d9f53ecd)
(br 146
(k 6 12 0x25640977171aa6f9a66c8c1669565796e262b790a2c9a8fe469fa709215b8d55d8b5252b716b5344c83669b2354d91c48d3f4bb3ea7c445352959b03)
(br 152
(br 50 (k 6 13 0x1765796e6096ad538496a2a5ab64c334c249b23cb346c99a69c7c2d4c16a8bd5152d454b56c986698793059a7d) (br 44 (k 6 13 0x17a5b98244c253f53d4156ad5384548a35ab64c334c26a8d2d4995ea425653581916cd082ad5aa29e5ad1c6f4d59a264cd36586699827d) (br 38 (k 5 10 0x5b97a4cb545e8f24cb842f51a4296a96b64c334c4597acd2420f2e1182b54e57a818c1409527d) (br 32 (k 6 10 0x16a4697ad5384c317a368bd8a9225aa5ad934c6cb346a9222f4912d59a618d93f552698bd2a5827d) (br 26 (k 6 10 0x40af4b51825ab544291a4cb8428d7a28d6ad930cd32062657a45b345e9fa4c8af244b5305aa0d651af4bb6c98669881a42a4d1c6f4d59a7d) (br 20 (br 62 (k 5 15 0x26a8b84fb84975e9565797648932d50995e9225ab34a930c66b04d3) (k 5 11 0x27daa9c9b2619c2bd1aa6cad45e916cd0c334e52a89b28adb4548d95a99b3d)) (k 7 15 0x5eb54d33649130484ad44c9b2cd2a430cd39484aa89b28adb44890a54d54364df5e9fa3656a3659a54cf4485aa2d5b2669a71f27a969fa13e70af4b5305aa10687af4bb6c98617a5a982618974713e6f2523ccd59a699f4619226999a60932548d51a7290955136515b6854af499244b5132cdaa85e96ad5304c334c384c312e8e9ab34fa11)))))))
(k 7 14 0x1fac127c1823dca57a1c29aaf477909295a549818fd1ed3ecd10f5e93a5896a5d871668bd334922ed035185eaa515444b1274b53347f42b645e93a609fadf087ad4ab2bcc14593344c835e8cd2349d16ad92f4bb4fb54334ab45952d3)))))))))))))))
  · exact (br 101
(br 138 (k 6 14 0x2e34748c91154a0ab42aa14a284ed1d535364e91927bc8b2a9a2cc9d41b493669a12bd0754257b35232b69a69a96af9) (br 103 (k 7 13 0x13546a8ca9027eb279468d6a09f24ca42b90b2cd4eaa092b46d1f4c902bf13e399724c94210691a7c9b26447d23a2aaaa14589927ca149c7f26d2e1095fa42438f27f11f5fa422723a9aa423d56d3a24e919034555493aaab2af29e93a852733551af45088da4693c7425a4f390c6dbace45c3d462a57e4e4f94250eb5) (br 143 (br 73 (k 5 9 0x15a6396a54c748d0a72a4ea43cd48caa29abe499) (k 8 15 0x9aa342054156a6a5f96a8711d48d1a48d36564794e66abd1251ca648ea124c9094f4cd484bf1391d4d47a21254c743c99b35ad88111a408f643cd6329d0cd918a950e26399a62f454cd53a7510a92a6a1364baf48d14e63a1c284992e57e469524798c194c627a8e8617abf4854b1355e9324f93545a8f262f48d21c6328a92a8f06514a2a4b412835924af91759ca4b1d898a2aaa42d65414d4c729c5eae5a67f)) (br 73 (k 5 10 0x3ca35352a49923aa0a6a17275504812b4424ea59c74b54e9f33d) (br 83 (k 7 15 0x89a46a19d43f91a3ca6a54a744f9474d6569b95f27cdf899359197128e91a6abd87cf4a09f246e6a1fd352a68f8d2d6476b2a9a9a7ca4625689ada7f18651a34a9a3e0ca296a0f28d2a68f7913e9c8c348e8e2874787854d1d234852589dbc48d3f50e8e9a92326a54d1e1f650c38da6e95d6c5eb0aa0aeaa2aaa5366a22ccd2849d2d451a34a94d68f51) (k 6 12 0x2b42cab94257a40a828505cb2b475e9028edd45c8bd23571536d254a3a43e3284cd43a90e505355ed54b5))))))
(br 141
(br 95
(br 90 (k 4 6 0x6f91f2717a52a6c2bc8fa19470b14aa9) (k 8 15 0x27c4da8c20d56df0a0d5525456fe57a64899462bca91aca38a89ac551237c9947d3a27eb9a4e8313eb92728ccde162bc4ca747b5386727ca367a9453532454cf47c419470b1098aa3e8599f3513b5952a146ca2a8f955a8885b688314ac31eca39a84eaa29ea3e679fe863644fa149928e4e28c990cf9aa3e8aa153616351cdb2950a338f64ca0c36686b19165354caf8824da8e16bd09ac9db28f8855389ab649ac7d363663226c2950a4ca0d5328e16cd))
(br 97 (k 7 15 0x214ad11a8f4ac5f04c8863d9fc5f6d89ab6e7a6689a9529bd1d46274ad3353d28ea3a88af3353f4f6b6a70af2e41bd4e57af5b655525908a72aca1668a71dd46d914e14b1d19c87a9d46cf029d4aaf2f4ad6d94715) (br 90 (br 102 (k 4 6 0xad55b650b224294a34da16a7) (br 109 (k 5 15 0x21a3e6b1ec6fa1ac691a2642cdf2b526a725c85a26af1beab14ea3) (k 6 10 0xa1b3c9b153298e649a46a71025eabc23e8d24d4e5293e24b1f4dca9a9d9e55a8c8f93e578ad28ca9539bf13))) (br 102 (k 6 10 0x28c9734c266828ea4a1d66aa723e85a941f3551474ee3e85a952556aac2749b42c3c91671539a6558a751932bd) (br 94 (br 137 (k 5 7 0xa7274d937c8f9b2852a2a1b2a505478fa9496a629ea8315) (k 7 15 0x85085a9d0a3aa2a27c77135a1aa691a9c9b47cd622a67cacab1dd1f26d3720891a9d1f4dc9e26c8b37cad23e9f284ab2ecf48aaaa528a719f371391f4dccf2089b50d3726a8aa9ebea30af147a1ac6a9a46df57c6f538a1946a757caf9b89720c29ac626edf1bd06a7958a78fb6c9e91f26cea5d50a184752754b21)) (k 7 13 0x14690a6ca50a344d3a216db59c85a3f2144d4a2755109f85a3e67a96b20de84a264d8a737cdb33d3b42d3490a94a3c951a43d39273512ea2481e53a75a688d1750a34cf42454e4f8a72bd3adb28c47d0b6dab267a966a4d55928c51a271f33df2b9))))))
(br 111
(br 70
(br 89 (k 5 15 0x12edb4f47948656a74fd3716b2744c8924d1712b2453a43cab26491539131f) (br 99 (k 4 7 0x24641b3d13224932b64b6270b) (br 94 (k 6 13 0x5ad450b25687cd64621cdbb1aa624685a3e899ae862146da747f21d06a710b276269b8388f63592c6953853a13452153541a8c1072353a269f085c752d47d4eab) (k 7 15 0x49a266b1368723e85843538912750e29c9d4992edb24a9f33c3e5135463a25a8e8785384f1d4e93ea3216a389aa269b6ca3e4b83a9323dc8c6da0d2113c7944d4e26a3a9e52167ae4a92168b8738f94e29c8f28d6aab23a8584f95651c75b2549f22468ba2685d34a53e572ad))))
(br 94
(br 133 (k 6 11 0x28ca1a464569eada9c28ca590a629aa5a8a8a354e4ebf14e5597f1f1224cb12348a55c92d6c8a52d67313) (br 147 (k 6 15 0xb93e444cfe3ac5451d5b4e9724889aa74fe5a90e56951518b3558adacd3ed90bf17d5ba3a3a9ac7ccf) (br 63 (k 5 12 0x834555b1535390e4592e4f99f2b4dc2ae862acc651c7d1723e8aa2f13) (br 49 (k 5 9 0x2971f23f3748d0f44c95a4689db55f0bf95a269ba46274bf21c972ac758f99f43) (br 161 (k 4 7 0x48c9ea3e3a89928d9e56cb34e95671) (br 175 (k 3 4 0x59cac59c5d13) (k 7 15 0x15514745294b54542c68314f5313a9ea2ab395a6e9f93733e2e56d6328e3e4dd4d91853acc7328d5348c564ad171b287a3e8a94eb32e6732575348c7228f2b2e5374fc9bc8d1747c8f350d94ad239a99f6d)))))))
(br 90 (br 124 (k 5 7 0x13f10e5fa866319e5513a4994e23edb1acbf28e2a9b) (br 82 (k 5 10 0x545634fd124993b1f23a4e4858f94793a470b33d15) (br 64 (k 5 10 0x272bc93a8fa82476b2711138ec2d2709d5197f35) (br 58 (k 6 15 0x2aaba95a51e4b51156a2ce42ea91b6292da5314e5b643a7a5fcd42473550db69e90e5fdc44dca76d9524397e89d3443a7a8997f41) (k 3 4 0x21c7d0e2b0a2491))))) (br 86 (k 5 8 0x264a514a51c553d09350df2559154cb6452ae44d8c6558a52ae168a8d6c7) (br 66 (k 5 9 0xb3264a91d4b92fc2469921d178fa2a2e49f8599ea5) (k 7 15 0x13549459c7421e8ba7c932ad66f912540afc67a2a992e429c92a2653afc44b1c3f8964e94eb98f851a2690acc89afcaf8a88994ebf2bca6a72b9858af28d9ea511d14ea5598a55f98e651027c853afd4a67885a9572639b44f9364c94a5588f94e8a9fc44e1644aa4265b28aa7a85a3e89a757e2fd5e4b83e51d2e95643cf4a56787358d1348c9351d1533d8e7509944d7e132f9205665c9151730b33d4a7d))))))
(br 146
(br 138 (k 6 14 0x15b54d514df128bc9c9b5a5092a22274726d512e89b90ad23c9b284d34959375356151569939272d6daf92a298a42c48f2b49f34114a9595ad3) (k 8 15 0x146a1a34a1a7e9ba1e7f0e2a691a9fa6e91a1e51d453512345c69aa21d55b415280ea9d38d04a39415153ba19fc294ada0a469b49d324686397e991663a91a2fca35a95b3916a569a66397f098e93f48c96a82b4a969fa734314753d3fb0a5a5854f9cad3277c8db334bf1ec7c9519ca1ea39ac7c8e87ca1cbf5a8813e54d2754617e61c74914c8b52650a24ef915134d814c49b8e896c9d437caccb9568ad26ab2a046916522a629966b646195e14eb530d462069590a4ca7481946b55f94d50642cf))
(br 86
(br 156 (k 7 15 0x44d2d04994f850bda0d55752d6a21a6a719aa09a65ca4cea5653b474c31f01d57a66b72a724c53a4eb58eaa6a68a724d95554557ccf40aa66b1a391d4612e454627a552b2a0d38e95e6391a5c9322f4b9a69d559ba9594f6aa175654ea36c3946c75415ac2c51d7aa685593f752f4b93a8a3af4753e50a217591d54d3e6aa44d372bc58d3f28afa4757d1f4ab1cae28d0618ed644fd510e51a93be56ad9) (br 171 (k 6 8 0x13d13f91a2e53e4f0b0b33e50a3a8f95ab644ca127c94b150a3a9e7a21f23175476c9234b54f4fe1743) (br 176 (k 5 8 0x13d42c42aaa5ab6429656a2a46a0a7b1511f4f54e858a2af4af334b56c8f92653b43) (br 181 (k 6 10 0x13d27aa0a469ba7e8cc2c2ccf9428ea3e56ad927aa0a768ca471518e9f94640c6dc7c87d1d4e4f50f47d3a49d1328e9dc7d0f0b553c8db229cb331e1743) (br 186 (k 6 10 0x145acaa67ca8ed9137acaa64ad2da3a9c40ab24ca7431cb58ea5a5ec2c51d034654e8b885554b51d4992f61627b2b42c42a6317465b251d813e4414262b4d) (br 191 (k 6 14 0x5acf4aa90a5296b0b0f942aaa3a8f95ab64529327cc548598e8f8bd1448d14e8593a814288fa83653a91f51d3b4dd0343d194b527aa8813e5555a82f54f1f2b25cc2d4a4f4db48d534ed4d3668b43) (br 196 (k 5 7 0x24e9fc2c3e50a3ab649da4e91c5429d418f93a47545465b22ab514fe1743) (k 7 15 0x27ad92828ba9e91c5489c2c1fe6e4ad4e5669e42e267b12349e168aa7a8f0a75e8d9469f252a8c6ca3e11a40a9c6117b0b10e46b649d4294127aa8a4e8f919858cd6cd94ea2b2bd504a5ab29914e6cbe6aa204f95556a0c23ac7c1d6325cc2d4a13744e3a9dc7ca6a46a7b668b4325636d138a9274ad376c93149d3b8590f15e4661ed92743f93a4ad4f1f23e8194196c2e8793))))))))
(br 81
(br 166
(k 6 12 0xa590a6e93a469ad1d632ca44d2349d6aa289d52c74596166ca4e9119e4d5b29eaa245d275a89352ce515)
(br 171
(k 6 11 0x93a6b475541656aaaa8a9a8cf52c7485a449e99f0f0a742d55217355e8854d4ab468a097a7cd459923a989f2af4256a2249352ce515)
(br 176 (k 6 11 0xa0a6b472ea5aa8a9ac748fd8c4193553d545399e2cccf2accd8fc3c2f51d5045eaf2993368a3e541aaa6a3e56a2f2a8b3c9342d4b39) (br 181 (k 6 14 0x4250abd3e4a54d68eb1a0c61a6aa28bf5a94b1d26a52a442d59e8fc3c33e8a1b2a8af66a3e453a169e8d322db2bd429352ccab30d1a19c85d8c8b4256a42c93136cf52ce515) (br 186 (k 6 15 0x13a66d948e9f3452269391a48a1e43c917ca148fa17350a94263a7ca6a87ad4365515e53d5e8d95453d7c9794f4cd089b64a724d025091a8488d449f2b58e846a24669735122ed99ace515) (br 191 (br 138 (k 0 0 0x0) (k 7 15 0xbd234990a0cb56f5a5094868eb18cf87a1442b13551525597251d63474918591f67a94679234294b4513b4dd2349ce242ad43653d29ccf5e86a668bd3e54142aaa1c5413e48d49d6a11d5649a30c2c8fa249333d4b39)) (br 196 (k 6 14 0x8994e38b0aaa87aa29455aa6b1d2aaa2a6a49d4a830a726d9e8fc3c5c9425a89ac2d1f44865294b5226f212667a9485ad6a24d493ad4856cce515) (br 156 (k 7 12 0x40b653d29ccf5ed1442d3d3657a8510b10ad95457b3517a2f50a2a2bd9a95629d868d08ea045138844a06824da6a5c46ca13594d51a2353526df23e64eb51565f979186161731f4492647cbf4dd9ea5) (k 6 15 0x4b5479a91d58d475a9633668a2f6aa710bd33e8ea0a6a7c91ab1891a829aa3290a9d5b22453c7c5a95ecf8788fc3f3a29cd948a1458c9143d0aaa91f2454a3668a99)))))))))
(br 82 (k 5 15 0x22caf0d5278e90648aaaca97aa6ab30b151224ce2e4ea48c7c2be42ac97ecf) (k 4 8 0xa730cb95547ca154523429d45555b226aa2bd))))))))
  · exact (br 137
(br 132
(br 124 (k 6 9 0x2c55b1512a548b14c55a4ccb14a5825cc142b4c98a8b792ad49ea525892226658ab53d1d4913262abd) (br 99 (k 6 11 0xb7565235693eaac548a9273d0d556a72499159193dac8a4b553d4545693e9caf4b5a0a231f09cd25624e5128a926226c6aa882a22ad2f6e3331256a96a5eae329) (br 94 (k 6 15 0x9ec7d292631525e4e666a893d43d418fa2b490569933d3565e9ba5a53a2a15a9c9932f8fa537b096c7d151f6925cdc44c5498a8ac9932d455238fa676712f3249d9e8a15e53d4c4c98aa5353) (k 4 7 0x1112af2910f8291f888556669ec1458c555349))))
(br 124
(br 98 (br 146 (k 5 10 0x2b51a278ad5b89b64d3c95992b3ade8f28e4796e7f0755c4c9a3a531f1925b95b2f) (br 130 (k 6 9 0x53d2f126588b52c6722c68e7511ea7abea399c59d1ea3957af94713e9e97cac4f65e26d3d98a364a53d95c3c46ebe2fafe22cb50f7339791b4ae1e4ae9ead) (k 8 15 0x2c4c121eb72e4b52628cab46084b94225d6e478f64d9be9e21ea3a5664cbc47d5a33a1e4a52f4869f3901fd5a75536728c8c990dad1655d21546824e50f2b52b539394bcb331d2b99cf44bca152666b294d574a6de54310fa7a82aedb466d55499492919cc94ad339e89b4f4a3a8253a672b9894f5045edad4328eb2a634d90a334523e28f4f4be562d697a2ca929ab58785e8c6a68c34f4cd412d5925ad5d21d330834111a639527d10ea72d55b15))) (br 138 (k 7 12 0x284995245988d4f48524562950b14a91ab0a32a924697a565b52b245323ea66ad10e929414955ac90b5a662cd55794a93db0895a493d5e44fa5658d845b94f495097b2824cd44b756af446d6e15ab7458ce26eda468b6ab55226ead506a2b5) (br 88 (k 6 12 0x22c852e428a429f67a4cd3d8c912cd28a8d2544e67a8892aad2d45693d99a6e4ce7295a361833d5265305) (k 8 15 0x13eb719ae14644c5494668a1a731524952b60a464756345e99a8cde63a2b64a2d48eaf445a8a88a9256b36caa71c28c8cd2d52553a244165e0ad2d6671d51461e628ea670553d44b7a5e15a46b34b319ac12a4a10753c87545aa247582bd2a269895ab583054954f3d05b982a76689892b475f4b748d7a23a954956a27a9cadca331c98a9292ad4a12a49eb8513291825c9024693313e59a9d7a13253aba4f47560ab4c90ca2b50a4a8a74cceabd15a57e62308d63a94eb58e94b5753346ca1ad64b1f))))
(br 135 (br 149 (br 138 (k 5 8 0x149292a5a9f2925359296a4a7b4d14faca530528a22c972f293b1aaf2f) (k 6 15 0x94e0c2a49b32519384c1494cd94a4c7f13d4152533652a70a94e52149e7a8cac4496824965e918599165488b3792e9315c206be24c1baba9e918dea71fe52c51196292f4a64b51)) (k 7 13 0xc92ce7b294c454c14a6a524aa0b15252a6a0b2527ccd25e9393d166c7a84aeb165249d294be2a23ea8d74aec54458c659b16622b5152763a13d41693294551dbd8aecf5414e494a5e93c14b9476e226305476cebd062d168e3164a2f55d5062a58d4b28650d7b479e93dafab2454a7aba92d1e9a18b3d16d9ec56462c68db149d2545092a53d8ad53346fa9715948a7283154a63b21)) (br 130 (br 149 (k 8 14 0x2bec79fc6f2fd4f51445a4a5a896a22a6d7d4f3d14293a96aba8a22c569734129c50ad67ab125ea3a9ec515fa48a79e8c5a0a4a57d7f2d5115052553e963461baaac5624d39c9574bd4fa2ca4aba4e6984b22f66c195703e63a37472aeb3db4ab8b392f96d32aebbc9d3e2f49eaaaa3a7c2625facafaa3d345657d5769b892aa5cc6c5667a5cc46be2bf8304c9552c62a4eaf9ee9e57db31ed7f3314f4dd2f3789f2d5872534f2fc5acbe8e3147fac88f27c56cbd2715) (k 8 12 0x5353d4c452e6698a5ead17294a629f29e49afe53c6fa9f539c8b91826a97258d4d3e17d6f13d455835bea6df27d5a8eacc3e972948d36285092a98aa6a71729d2c53e4b4a4c553327a2a6a6c5069a0547a49724cac55a8eaf4a8887568b993a5a51d3927d672b4524ca3ba7a93998c13344aa7250ac6524f5495c45ed5498a7b1d1622dc752c53254ab62a0b52cd2e589422d5373925ea7d1c6fa9ea399c093319c8a9b7d6f53eb226e9254ab58ac7)) (k 7 14 0xd52d4928cd614d52d46aa9a9296a93999620d5bcb82aad7ca5d1e7a2325996ad553492a32cd94cac5994e14e4993ab36a96a28f3d5359b4905396294d16929593d4ce3aa90b9354a4ad4cd8f8cd948438c694b548d0ca2a8ea6ab34b558b1c4a9492e495a29554cca49529ca5664cf429e7a649f5aa96853a56cd3264a4f63b21)))))
(br 140
(br 132
(k 6 10 0x8f932ff5355b4cd251529a98f1d18e9a8ea548b14295b1514d2ce929792347d8e254872c52f9f91b43e6ad5)
(br 126
(br 149
(br 144 (k 1 1 0x133) (br 95 (k 5 8 0x4a51d0b1949f28ea9a5c9bc94a3acaaeaaa98711) (br 102 (k 5 10 0xb1314ad18a444a7a872957e3e24eb6a723a1aa9588ccc2c4ad25d16318eec31fe9daa6918bb25) (br 186 (k 7 15 0x2e4c524b294545156d53cb8e555da8af21bd762a26aa8b3b4463e18a4eb7cb6a9b5d30e528aac454515a78b1315be61a4a5d096b15453551558a4a7924a255151d4c32756229cdf122a2ac58a569aa87) (br 207 (k 4 7 0x5e4d514e5da524fd554ee3e8aa6783) (br 214 (k 4 8 0xa2a54ad27475276c5454d5) (br 221 (k 5 13 0x2ba51569a7abeaba9a9da6f292eca2a771f45533) (k 6 15 0x2ba951d54529b1514ed514f57ea25d8a6abab6cfd9763d7729ab6a8a6ad3d5f948a1ca457653454ee3e8a8afca51147e67832aaa68d52b495b6b52209794ce8a4a52247cc34cd73c9))))))))
(br 141
(k 5 9 0x1334953e56aab3f0912b49f538ad619635c5552aacd99a4af92c64f8b2be6aaa69ab21)
(br 147
(k 5 10 0xb327dbea79873f171949ab4931c5349f4e555589026ac8525)
(br 127 (k 6 11 0x1f33d54d31485391f2a4a433750c272b12767a62866a449f476533f1154a516122aaa7e90ac4c56fa4b3b1f29084dd6260be549485162cc9f4854f1f) (br 145 (br 144 (k 4 7 0x13f1627ca44669729f13abb4e537) (br 99 (k 5 9 0x11f5cd774dd530b14551f4f95a5dd3c4e56262b7d25) (br 124 (br 102 (k 4 6 0x11f53d3310ed3ae294a9cc3) (k 5 15 0xad02baad18aa71546922c2aca428ea27cbba2ac44c55a5db141f8c6b9)) (k 5 8 0x628ea4aa44ad47462cd64a533508b12a488a528eb04d52e63e9f)))) (br 144 (k 3 5 0x13f50d3729e6fcecd5) (k 7 15 0x4a4cd354b88316c75d53cdf50e533f1526ac744cd4f37e7f3b26622a4a98b711514fe66bda6ea1a1ccfac9555d511af94f37d43948ad2fc94a6e99b063a2a2a4b3240a7f332669fb7d4f9dbe462ab66f845d8e9ea1a76c7)))))))
(br 124
(br 102 (k 7 13 0x58955214955697f1f4a4c516e4595a0de9b2448f5893e25545314c34f2a24d58a43d1b48d5d94888a872355d372870f9e8a348c51a34439c294a4c9f8fa9ca2a3a18aa72e4aa93e62ab4b18f94344656615358dccca8aeac2a5ab690a2dcb5a7694a671daa955116ba2ed292169a247512bb294ce8a991629e97e4b91d43d4656846e66595453d5398ac3) (br 98 (k 6 13 0x1555c426645a0e3e9191f33cf54d2344f69e27a8bae8954f54e4f5870f11a928c116691c967aa6aec8aa4a22a94d3d791524b90e90b0d25a6cac6194ec0897a2a99a1ea6a2c70a9cc39e92f6064aad) (br 86 (br 138 (k 5 9 0x930c39da9b6d14d6fa9e4b4a14beba9994e61d64a69664ec998faaa91) (k 6 15 0x1276b46d5d53ca7aca5e29c97b863b1f25a53aec96aaab2ccd4d11f48d8230ca71be53a66a1c7e5b3d17699a3725)) (k 4 7 0x999692b43cbb46a7ab10da14a36a9))))
(br 136 (k 7 13 0x155595454944acb360a6a0aa95548a92b297cacc756c744f48d4b45899e8b25661a78a2a5b3f27b494d48ea6b2b99858cfd494d4ac9632b5393d4bd2b92b5458899aa6a7de48f50d294a8a1a563e47c4ccd62ec6aac54235427b6356ebaa7a67458fcfd3e1762ecbf2e63e9523e29d2a5ca7e6a11f49e8a9accc6f13558d3c99a869689fa535da2a645dc958ecd) (br 138 (br 127 (br 86 (k 2 3 0xaeb1d49) (k 6 15 0x96a7a1428b1649f2cc994e899368ea2550a31d1ab12a430e6aa48b19098e54b1443cbb90a9263a6ad5)) (k 5 7 0x4ec954bc354c59dc855d13d4bd8a708a76acd41429d1d4952b56349)) (br 127 (br 98 (k 6 10 0x2ecc72cc484934a8bb245662c552a718e4a6564f4b124d6654a42df2368784daed552b58e336564f56643c87cf64325162174b154a42c3) (br 148 (k 4 6 0xaea924a89f30e6a2c58ecd) (k 7 15 0x125184a731c92aedaa5ccf5351732d27ab2c749aa42639354f44cb1d76cd04bd6b4594ed59ea6a13e63cf59ab117616663a92bb6a9526097214e2a532d558d44958b15754931d9a29e6a26aa75ac2772ba2a65aa2872b4d63b1f))) (k 6 14 0x4aa349d536eb3509d9aa9b214bca69669daba29b991875729e6a90cf49f94d5553d4ae7697895a9ea722d6b9ab544f4a39492b97c94ad25227d29494c39a8c547e5690b344a8d697a6aae99b1d)))))))
(br 143
(br 132
(br 124 (k 7 11 0xa19c275286955544dedaa89c3150e156c9457c9324a5f67ae156854ab33d60c749e8b94c4c2aeb3d4a854cf5314284aa625ccf6ca4f565ae84a952428fb3d0eaad8e8b0ab4a15262abd0a926e3a50e4ab5) (k 8 15 0xb5c745451529ec2ad22ab2a52a0cf48acc44aa8ab90b15683fa725dcf49ec7498c557a44496a2a44d844ed294452a58ab35525f31167256a8b326c715a9112236116b551825ac94b9b8b1c2a4b12cd5a2b4e23ea624ed11aa825ab4594c47d33c5f676ac8acab4bb97a833d5e8b89c2beaf45ed642b4b95e93a2f5594a8bd6acbd412ce5a445411523e98e98b549da46a0af62a4ecb33864b49070a8aa894ba1cf488a66a1d563a50d294765a16663a469dab4b5929234ec8715267d2c92a8a7915156a93592c5ab3f))
(br 126
(br 142
(br 146 (k 5 12 0xc92fc4fcbf5a976508c9569c260be47cacc6097e4e9c26499b351c2b39296697ec7) (br 152 (k 7 13 0x296ac8d66697ec71521fd124d97f3f09b5a9525e99a4a8951d439135795455a11254ad4b3a5485b0955c28a35fbe4a8a76a38f92a5295a55d37d33a595d4cd9a5fcac1555aa26d25453f385f254ab335) (k 7 15 0x895e45e849a256a60be460d64a91524cdf22a4894e4306ba9cbe6c23e45199b55bc8f922561b6a844e8f94aab2baaca8a888be599624a904ac9566aa3e58932539da9555d559266bf28ccdd489da7299be4a92ccaaaf4c72aa5f99a96a8b2bce9151849d22539c296728699afca1a8a9ca8ccdbc84e5124cd39a8aca8abe44aaea5f99b2b31ec2ad)))
(br 127
(br 146 (k 5 9 0x304b951a7a5fbe45fa7a7099a5ccd4176a19673d7c97ec92768da6b21) (br 90 (k 6 12 0xc90875091a4d95ac713d4c49194ab2126a1cad729518ea912a51acc56aaaa88b324e6294a228abe49e8b328d239897335262bd) (br 83 (k 5 10 0xb348d4312b5ad5b598b351a478709328c3e59e7c2ec9324566568872cd3f6f2867f) (br 69 (k 6 13 0x9ea6296a738314c9d93154547930952a4bd31d624ed8c732cd23026c9358966549f495162cd9e9555d495515152571156a635d0c9448ad05186d35b1a46b5cf5622b53b4f) (br 62 (br 181 (k 4 6 0x5bc6713ec70a931ec6ba9835d) (k 8 15 0xd346c4f92a5c91156952371f22e4c94f8d3599bc5994c60d5fb1a961a64ea7c572fede1a69f26d8e3e4c70c65193669a769f2c6c5b374b33d3cb1a962cc9b6394b3397148d114a535aeefc889854c6527ca6a2fc4f8ae5fdbc34d3e4d972c71f26393e3e69667a7ec427cce2cd8e4d577b79154e51148d314a535aee8c206c6a5ade2cc9b638b1a77213e54b338bb244c728cd346cc15d6bb95147b1ab6a59319192152e7652515515474ed232c3354c6bb8728e53ebe919754c65379)) (k 4 7 0xb31762ed122ec6e9f4ac4faf65993c2ee5667))))))
(br 136
(br 92 (k 5 11 0xb1574359a8aa4aa8a7d07d5266ab2a8b3311a7099267b7c468de3dae21f992122952a59eb5) (br 86 (k 6 9 0x95554a910e4f89fa4accaa8bf3356a8acac4f4eaaaa2a255155c475538fa193492b3555abe46696ac7) (br 80 (k 6 13 0x6528a7d2543e9393e72a4adc266a8b3d0cda4a5290abaa2a73912529c9f2304e1a4e144a8ea7c9c2336937912a58a8a8a8c76adb43e5625487d1d4bb2456a609c35510eb8848ad4c62edc361) (br 74 (k 6 12 0x1f3911f27122451559609226a99a2456b49079669227093a6a96a58de4668a931daa58db46a97e5a93d66963610f91a5595893a2c552709aa155592456b55) (br 158 (k 7 15 0x4f9f2690b5813856d0c12fca728d1628ac92fd3e323356155551515176b55496717c8b59845946b12a4c1335f27d16a59a427c98e412da1163aaa46d2bab32048abe5453e9345a8554752755259b24d5334b53e9942248d6493a5a99a71) (k 3 3 0x2a4d5122b5))))))
(br 138 (br 154 (k 5 10 0xca8aa708b153c9d524b5354fb3d0f9565625a848ab2bd2a6929516a709592a57b31) (br 145 (k 5 15 0x1374ec2baa3adab0aa2f95896a3e52b709926acf41c2f99e97b5918f451f325) (k 6 13 0x56a37331aa9ea9e5693d1c49eab490c95922b52bd088da633d16246ab6b24aefb3b19e4f549565215153b4c525c18f909fc9a97216cd4616b5d5f290cf5452db3b4c6c6192399c28b1f4a7495a747))) (k 7 11 0x3e45ca7b354c5291f2989694f6522573d9aa2c4853da38d366c939a93d94a9c98a537929212295574b99a9354ec7328e622a52b9ead40bf58706a1d1df250cd39aa53252929689e92c1b2be939a89fd85972b4aacf67733)))))
(br 127
(br 90
(k 7 15 0x1511c4a931646316c659a4ea196350cb3bd89b2a527316e2c717a315524f652aca722cd733526a48c9cace622a4cd173358894327a48e6351515278ecaca19524c6a22871b4e66a505358a8a1c6d2f4564af9)
(br 83
(br 63 (k 3 5 0x95c8c531cc25916a3) (k 6 15 0x246e12a55d50d2512626aa0a232b5ad5b59abe4d88b2cd4658d4b26d6b49647871265188b5ad259192b245661f1164f966a1dbc07d664994b51adf9f))
(br 146
(k 6 10 0x949c33b5ad4313b53e4669a862553d59b1c8da73350e146d155691b62be45c8c559926698b3c1a3721)
(br 76
(k 6 12 0x5daf51d33490b548e92d1a659c55116392d5154f50539446567cab44862a484ad6a92b8ea8496aba8ea427c92d4757a4862b3115a4e97ab9)
(br 160
(br 69 (k 3 5 0x8aab535474cd) (br 55 (k 2 2 0x314cd) (k 6 15 0x31d213e442aaaa2a6a4e99a8aa3a2cdaa7d0fa9895231ca93e55a5c8a96299a1b23a1f4c12759a2a4f956a625c8b1274b32a58a2919a6295a5193a548dc988f95699a5c8ad274a9629145196653)))
(br 69 (k 7 12 0x60d9348c56ac491962752249d193a3b129895b1530639b26b1a46cd0c748cfe4493b1d19a17ab13367a44a621a72d4c5115151d2da4891269953153355b5d0b5a229ccf4a15891556935669125bd3b4f) (br 62 (br 181 (k 4 9 0x15525485274c51c288b3490a62d5262aec551d) (br 188 (k 4 7 0x1552aacd25466d1490a62d54551d) (br 195 (k 5 11 0x96d849598f2f444608f951d35476c2bf9aa5253b4f6362e589526ea4d6235d) (k 8 15 0x276d328cb348d430b369a6a62a865497e3715251915354c94f8a928d666f136699464ed5b5994c4453e20c7b2ea40a7c9b6393a3e52b31c9ca229f3392950d11b7d3c19e5a2b5318a8c535498cd49ea62a4c551daeefc2a55a4a8ad334d59ea622527cdfc615a47ccf58a5c8b32229f1f2958d34f99c4e67ab4972c713a6a98a8adbe9fb112f96a2a55495274c5335112733535488c551daee8c6998a4d4f925b2b3389f26cb363911b788d4549d1125cb4c6993a9b23a98a2b351824eaea8db16bb95)))) (k 5 7 0xb31aa5e8e134d9a9f4ac6a99a6293c34d3e628c53565667))))))))
(br 136
(br 102 (k 6 12 0x7ca425cd9427d4e4588d386669512ab52661733d5256d5058e58499524952e54190d14908ad2558ed51f2524b55852a17e7d2d573351f20817c96a959e9431d26a908e148d3324d8f25) (br 106 (k 7 13 0xc9234b52044e9524749d0a92989d34ace7a146a94087f56d3e63a24275664f51d409522a56a2d51d2358ea104e8f2bb0fe48ac4fa2848daa4b19993f274b146d4e9512e5189721ce15992a29cb55483a90f332d58ead1669a8ad2cd492d52963a4325) (k 8 15 0x24ec73e47ca521b459a757246b0a5c4cf4a64a46c2e52a59a769212a46d33549f41a52a26d1294e5454a5381095504b364904a1a66ca9543191a648ea2559eb99ecd46493d60942928a5a8687a8aa0a7e93a6b551593265659895638c99acf42658e4d5f3255ac7450527aa9552973d5a8b57c8b5514574a7a19a6b1d567e2d58e34d4b2fc9ea92b31725a976c727e99be64aad13d167494aa4a284991234cd276783aaa7064ca556212ab1468752642935d53d339588b505337cb255a1f263a6c9ea342cd168d949a8aa5270a99ecd56a484c74d5c315)))
(br 135 (br 146 (k 5 10 0x66c8c9b38419b3f91af68da8645cd4a1a929aacc59a6b21) (br 142 (k 5 10 0x13133456aaa9897a4ed594c5294a99a2f4cd9ebe43776b50d2a6694322e7b3f1593366250e7b35) (k 8 15 0x1414c4d5334504d533642aca733d0b18d533687219e8a5c868b471519ea93231759e9432869dacd8a29d9a4f5aa05a9aacf3852627cc7632c28da8c6f967b5c8c9dace6335155316569f93d909319a895ade9d95db19473d16364ebb358d89094b9596a8dcf48dcd5be29651a3691cf5554d6732928694a725699a484b12873d09f53b34ac96266ad66af913b505231275e95a7094962dd44aeeac1ace51a4393162aca43896f898932c9ab693d1c95a9323504629aa48d9f3526ae1b09932b29dd8d832769ac8ed715))) (br 98 (br 141 (k 4 5 0x2578368c5a94f6325733) (br 146 (k 3 3 0x8b15a7915b75) (br 151 (k 4 5 0x29f23097a796b6311622ec733) (k 6 15 0x27a91aba4ad37a3a6aa0d85a70f25894143ab5b112eae95b9d2ba56e4c45a569994f892569da837f2d6aea822b54f75)))) (k 7 14 0xb111a16b56aea2b65a90a35636d2a4568aedb595565622b2ad312c946d449eac254cd45993d46d62e11615055246aa29aad4709be9795127ae14a85d94ec4aa4acd455a1373d584b30a7af2b0a97759eaaae15095954692bd)))))))
(br 152
(br 149
(br 138
(k 6 12 0xa7a6a8e94fa3d845653bb1aea96d5c619355acbc2faa9d3e528ea7614ebd2a4ad314b53568e0f254af4d59a926fd276948bad5cd59aac21524c95b632a262a6a39ad4df30e5f0f)
(br 130
(br 144 (k 4 6 0x69a9cc533c67d3ca195f9ca9b33) (br 147 (k 2 2 0x33d5b) (br 135 (k 6 15 0xb1916608afa4c58db35a5267f9025ed04a0a9d4fadb14a0aea5aaec5e5955067acf0c353eae30e5f29) (k 5 10 0x56b056334e8261b0f4b0a3d5cfd5358229a63d7d67b191669ccc534bf9999f2d))))
(br 126
(k 6 14 0x5455d9f935afaaf294cc9ea8266b14af9feab9f2bc952186a0b368e52c2d5f2cd2fe6615f55d3baeaf299a545e8fe5dafc4ab36531d49c2f4d52ee3b2128f23)
(br 142
(k 5 13 0x147484bf0a8ad5795055d4852db09bea6a5ebb12f5a92b29)
(br 135
(br 102 (k 4 7 0x13670a6b2927abb0e14ab14afa4e2058b5b) (br 154 (k 6 9 0xbb1864da829317a609c2a71639e8a730ee6c7b3c4f59e53897d4576b525ed50f22bb574ab1e6aa9f29) (br 106 (k 4 6 0x2a4ad2ec5067a5d2aa9ea5521) (br 90 (k 4 6 0x29a5d9eb14948aeca5553e58a95) (br 86 (k 3 6 0xa714137cc329e7ac5) (br 74 (k 3 4 0x14eaea533d) (br 144 (k 1 1 0x13b) (k 5 15 0x214152609725e9764b936508c96fabb3d2eb148d05c966539be58d1b49e833d4bd8a79))))))))
(k 4 8 0x2a4b562cf453cd52d0c162d4529))))))
(k 7 13 0x26694be4c54851525ea193582a4284a3647509414e13265224256c158a31d494853746e2aff090b14cf4d60a8ac9c63a13230324a72e5496794753e529522e6a252a7a8735252a1cfd668a89faeccf456430f))
(br 155
(br 149 (br 127 (k 5 10 0x139176949459ec7454d8a58c9ca9906b99663f5554e6528ea7b2148d51) (br 130 (br 154 (k 4 6 0x13d1727cc95474a46292aaea7b15) (k 7 15 0x12967e6d4d54c4ce375f1895c55fb1aa72f06330d1660aea8d892d35414a5535fc99a535f4bd2611eaf99e97a4c9655d452ed33454a0a4b292ee3c9792546d21d096d514afa3749c7a0453d5f9992d4ccb0a9f21a98bf57ccfb9967470554b9af8de5fccc3154955666cf4f5478d93d2b63b59)) (k 6 13 0x56a4b334a453d335e52a92854d455a22cd36286722d6a4d4296649feba5adfc29c7b2368e64a6adf2974f1331ecc9a3a6abf7ec54b917e9791d4d45fd1dfb1b))) (k 6 13 0x253093e47cc542553d8a8ad829094766a9f8598b7234fd5a9c262c551d7c939132709426ac5642ff23a9fa427fa2b27147454a31bcdf23acf2fdf29f9053e6431b))
(br 158
(br 149
(br 135
(br 161 (k 5 12 0x9aa767fa4eb1a8a576b3054e45b60a6a99b112bea6a826a99a88c844d52aa696725) (br 89 (k 7 14 0x9d4548aa4c3b8deaf92ebb16aa72c492d4488a76a6a4229e2a4460aa915b58d3f2aabba9b5794a2a7c94d82881484f93246fbfebe20b4d37d614968210c2f2ee76c52baa0a4a3fd591876353b862afb34ed77352b727) (br 145 (k 6 11 0x2ef7923ca697b672429ca5259d4d52e4a7c94bd9b146f9aab0a2297aa461d115dec69daceace5c58d6752e2a88a4b5129a92a5f35) (br 97 (k 6 12 0x1125894219d5a8b0b12ae2769b0548561628a18a95a24c975aaa429ab0aa48b62a2a5699af914e2d52e4e972569593fd42bd) (br 177 (k 7 15 0x13ca117d16cf19e671bc771ec315835891a40936112b5504df54854ad48b61d41ada3c2859e9f07d186822b4c1458c5354cd304ad538b126a64a2a94a5442a0450a2d6a9315a508a14f88b27d1e1423a95a8b27cf94990c26d9ead894a2ab550457cff62ace50a9d26531412a4fa3786333d162b5be83) (k 7 15 0x1515b4c55dd3b4fc3f9be929162b2bd2c54e4852537d07732b2a28bca6a4e9929526a8b5a93556521aeb0e5b527315354a64a1f462a9c62ad462aa3410954858aa8c97064d58361ca6a6a97c9541e98506b6c554490d7d4b15b45979274c95ab0e4a52192dcf6655d3f2bf9f52c9f93fb696d5debea8e0f4693))))))
(br 130
(br 146
(k 5 9 0x15713b27186bf1674a9f245a8e93b3c8d8b95265a9c94393bfd2f)
(br 138
(k 5 9 0x29cbf05ad8d2dabb3cacacf7f2672714e4599e2cebb472f23c9f32f)
(br 142 (k 5 7 0x24f792d27ce1caca527cb0c8da4f4116960559aba365669b33) (br 162 (k 0 0 0x0) (br 147 (k 3 5 0xc334d4351d41) (br 148 (k 4 7 0x5a98339286a384fde55d30eae34e5f1b) (br 141 (k 6 11 0x4cd412a6378a74fa837f13f472b256541bf943a3afcad94eb3b3e574b5cb8aed9f0e2a6fe3148350e8eff06727eb2a6a8ecf2c64d4ff1dcbd6189ad8cbd51e822e56b2f) (br 151 (k 0 0 0x0) (br 163 (k 3 4 0x16669d2d2d) (k 7 15 0x13315d204952a4fa4ccc21f461a08acccd2d4e5165e5494e559539391a5592e56b5f15f99ab2c0af696a72bf0acd7e6658c99ac35dbb8b996a72cf167a5b3ec3af6c0ab22975f33cc3b1a5a9cdfc2d4c329e9696a72ff))))))))))
(br 126
(br 138
(k 5 8 0x5fc4f91e9ad9ca3afc554c5a3b7c3168e9ad5ca3a6b27)
(br 162
(k 0 0 0x0)
(br 145 (k 4 5 0x50d672d4df2ceb1a873f) (br 144 (k 4 7 0x51d674fc3352a252b1285ab114ed27) (br 146 (k 3 3 0x3fcbf28f3f) (br 147 (k 3 4 0x30d355cd41) (br 157 (k 0 0 0x0) (br 136 (br 159 (k 5 9 0x5cda350d836a4b996669a86618b8d7d5d5254d99ddc30d265c54d1ed8330d4e99ab763) (k 7 15 0x13a8f29c3388b4794e63d8d6d08f1dcbbbb94e29f3e29cc3cbbfc50579284b35556dafa7c4cd435b6bebf173b1adadf1665faa65ed75284b1de4b32bb5550d6dafe1c5a9aa356f22d57950966a1dfcad858bfcbf2b8c33f8b199856ecd9b60cc353d9c52ef2b395daaa868da5b47)) (k 5 11 0x9527ca7bb947c3bfca9a860fe9d50d924fafca1aa63168f7f29a9ad9cbfd5c3265260e8f3f)))))))))
(br 138 (k 5 11 0x2d5252b592cc8b5bcab3670e164ab25498f2f0974a95a62870a6adf4968e97be527) (br 124 (k 4 5 0x12588ab45454e61af4c5) (br 171 (k 0 0 0x0) (br 136 (br 102 (k 5 12 0xb1095194b135475bc9e4a8a6a6916b5912ace91ea1a3690ca44cdaa5ace44f962b9) (k 7 15 0x449925cc9555092b253adcb32bcab31d09aa2d624e92e63952569762ecad2c54e564909f68259ca72be5f23c6f33c8eab33f998ff33d2f92b54caab23e82ff52a907d54e644d91a8da67795663a59ca39874b574b32aa59d44b3cce6a4cd513fc64c764ab5)) (k 6 14 0x285524ab14b5335352864d543a58d546d2f1863fd0e7e32489286a2a2c753949c6a9c2556b2a0cb449d5b449929492922c9f8dc949aa872324e282c53863721))))))))
(k 7 14 0x31c569c22b622f9474fd4d45453588a428e98a2922558f154d45dc849ac26764fcc5a182b6a6a1b1cf9978f926a7cc7646ff22a9aa0b2715b498a126cb79197317133d294ac8cc32d284d0e6a18aa8a9b3f49ca4a52a6cd49ad0d6628e67a9b4390c3c2e5fe2de1e848a19bea3c3d1d21269b242dcb929f1619ab93e89d29ece9f9a87fb253943e431b))
(br 161
(br 149 (br 135 (k 3 6 0x12f4ac95392c4f9) (br 127 (k 5 8 0x929867f37d4f47292444b34164b290bfca5478da46c5) (br 130 (k 7 14 0x1fd251bcbf53c5694251c7f2fe4a28ea0a6b551668ec953aa4ccd2f2aaa4911284a72ce8eb117e99afe97aecab8afd646f53e421fe8e939475e64a97b141523da5cbf17ac310c4ba0cbb99b3ca792a8da2255d2fa49470fea3c6d8a17e8ed5cb353d2f3364b29) (k 7 15 0x2a4c94a42feafcb48ea9ea38aac74cd4965eacd45762d4d533535588b54d45aae54913a5dc966616a9aa5a6aa54a9678b696725556531119e9493f29329252c517e2febf47545fb1b16262a52a8adab1892ccd514a63a91892cb4b55a5214cc5256a4beab5133e22f9)))) (k 7 14 0x475054bca3a3aff4446051d67949a3c3c27ecf4a4c58da1299a229785a9c329315117fbe48da5e7ca220953b8c6b3d1e1f21082ae6a695ac529a64932bb87a529da663153f93acc5da728e9f2a39fa7fa4e9998ac7))
(br 164
(br 149 (br 135 (k 7 12 0x52ccdab2bbd3c3154e49aef632e25ee343fcec9aa9a2562a4be4a30c9f16388892b182941494b530d9a314955eca455d2f4460aa6a4a565054862b790b1b160a37e6aa6a4a49d3b55d2507c3b8ab3cc7a2aaca8a93894a9aacabe934eee636694c1511515154eec6296c557d2759d6c9aa8a92a5f51) (br 138 (k 7 13 0x494b337cc520a88b3ca8a6abf0a3c16c26f89ac169a9294d4ed474d5fa5b4fd28f511673588d3c54e22aca461bec56bcb3a3dfcaa98a26a919939d1fa69a844ce0aa5a4a325fac55e69f772b2a3a6a2858a176c5245357c94d28e9ac154b7ed5c5c4b121c589fa5ad34cf88a7727) (k 8 15 0x51c9ad7d3f58d2714ea0a4a4956aa69752aa59a9ab52e5254be6a4953566853d4f4730aa6a6b33135a795fb1adb297ec444962291be4495414d68e4965224abb544b14a62290a46ff1a65988da4ab5334bd9492155d2d2cca14d51112a50ca5624e453c85255d94153d2f1ff1b2bea7a5ea5aaf2912d46d57a3c958a12661c6d2f53d1149496ada4b6a6b990747678ff24d2f51ccf1253fd8a67ab2b1c6c16381565638da972915f34e968da7311516b62b31b53459c452522292d3c59a4a4b4d3a7a737731ea38e133cc534e4aa7d5e6705))) (br 135 (k 4 12 0x33c754a53a8293e51d9aa6cd4c322b21296b3) (br 147 (k 3 6 0x29a8a99f113f51b) (k 6 15 0x22a84ceca3ace59dfa8489aa535754d3b20a5fa774722b677c895334bf4267e90c6d4b061e2d3b4266a415f290ccc3e57694cbc889474a58e8d9fe62a2a384d3315f23e66b23))))
(br 146
(br 135 (k 7 15 0x3346320c48d765396e5c85cb3c5ce96919736167ea7ca5474a894a8e9545cd44bd354a8cd41448d51a5a5e5467ea7a56524a41278394a0a97a542969594a9b73ad94b4be2a2b42d7072f4151661cac4a54d628c54aace2e6c2a9f295366a2553518a9aa4f0595acc52d8a275754fd768a99e8da5721) (br 132 (k 5 8 0x25f15545294fca7094ad66a2b5297c9334552963c8cab89a97f33b396733e7f1b) (br 130 (k 8 14 0x37cbf7cd1c5c8b99aa7d5313ea9a3b732667c98b6718ba3a73211114754d998a68b39accd3e4cd7e384c5504c0cd59e33cbf948ad2ccbb1327c97659a9d290b929d8a708c559e6acf2fe8e3f49d34c999029ab14cf356609a72918a4c93e679f294d1e9f2b18669a9e90cbc31676adaa20c596d1e568d8a3cad4e31cb34bd2b94bfc2cd8a26ac563859a7daf29e3fe8ec59592b3164214d99cac16b30d735599aa22ccc5a3cd42e63da7d72959aa62c853a049a748d4b5732b1351fc975c9aa9f0955c9aa62c859f27) (br 136 (br 147 (k 4 7 0x13b2b2ccc74841aac9286431527e909aacf) (k 7 15 0x6695a6ad44d3176c73e454e665d4d7b35210ad455c29aafcdfa399e4cc5fd1ccd8e8a5a7ca399ee126d35bb866b849b19b35a788d53c66b849b2537b34e7e26b4f4765f2b0cd4857697a2a9485351a70a6b474fd211775b4a656ff)) (k 7 14 0x4b48db1462ab44bca345a36b53847c93e4ed293865624259b2464d064e2ce9f12a59d465fbe4a0a6b2b19f218dbf412a64ca53351d672fc94b36566792933e3693c741826197f2b3e65228e95335216292f255752fd2915a6296af90a7a8e76b3176314b72fe765ce4f218a89f8755368e5f94697a46bb27e97ca63aff)))))
(br 98
(br 135 (k 7 15 0x14b5d5572f34d4141e68aaba972f29eb69f25d6c3354ec9dd5453d575768a53d4d8aa6a8299a515154d7525354f57c91d5f3a484cd416da574df53c499dc3f92c49a6acfaaca42c259d060a3fd29a699a29b057ca7219b29a292f8ad6c15559e8aa5cbd3b4d62aa08a2d556d94a7351) (br 127 (k 5 10 0x253354fcd53f5055052d0a7a391b14f4782c8523) (br 130 (br 141 (k 6 11 0x5053528329266b09a74728294a6629cc9aef33a3947aba4ecf05eb38ef8f07fa3a737f27249e828f115499029aa8f2f) (k 6 15 0x14f4bc504fe54e9e67a5f4729eaca9aa3ccc534a3bf44cd2e4186e33b3e9e25acf4eeae20ece097619634f278a7d35294d53b59d1e5fccf3f85495b4f5e4c32d65f15139999332d62b27)) (k 6 14 0x23d3f2429f91f294b45c54d324d5a38546974f51e5248567355559d84bd5c2c3215654b37833ac47f4f0ada793c5896a534bd1f552cf1fc5895a10d1b2b56b2f7ca5b15))))
(br 92
(k 7 13 0x4d52115130c657ea669a8954d59a5a99f11272336229a8619672d3f64e91a4249eb6ff2362aea3c6d9e4b5554d539504b533d762829cde4a109f31c95bcc449aa7355998cf4ce4e352c2ac35d53d411554e95f51d6749adb331555b56799aec4e666cf90c14283054e4b35daa30f)
(br 86
(br 170 (k 6 10 0x1fb2d515410b1a0a8b054743562282a1ebb16293a3687d44439263e559589595e8fd64c5446cfd8e9f296a723e62b33) (br 188 (k 6 12 0x43ca0a5aa28a78ed1c8da1f510d51d4b5888acaae93a3aa6d7cbf53e0a7cccc88905445aa5e899c75452cd9315) (br 89 (k 4 7 0x1aa5ac44ff11199c146fc550f) (k 7 15 0x133454b111599d844154547523a395d17eb537e2a455053e6665d96452d2f4ed458a911414f9456679d105a38b537e2a998fd43ea3911234468ea8a66475458a85a9bf1520b332ec47851628a882d1c919a7154ccbb2c8d4474bba39113e5059992d5162a7d0a6c44f98a99a829fa5463aa2a72a1))))
(br 170 (br 68 (br 80 (k 4 7 0x3f51d3049d1fab535463a1ecd) (k 6 15 0x454bb33d29252a88c98a9cc454b5889fa7fa0a8d98c33c4fd6d1531d8c459326fa0c9322ad30fd82ccc5895233cbb456c6298e62c4a92d6a649a662c4c16988c4a6227ea42828df8aa1eb3)) (br 62 (k 7 12 0x41511474889fa82aec35622cf43c7fa232915d22294d3cdf588935a8d349d0f5ec5446e0a2d4a97eccc1d68ec693a51d629c99e2a4e14465226cd314f7caf224bf49d2a493ad47ca1ebd8a88dc147c9269cbf666a1) (br 56 (k 6 12 0x20a8da3a7e9fe87af4852d4d53344993a444fd49d1b43ea22f49d324a92d62a6794f9488dc152d33446d157cbf66695) (br 50 (k 6 11 0x37d5d4a53315264de43056182a1e7f8e1354c1889fa590cfb1ae6538e629d26999a68f20a88aae7eacc4a60a9ca367ca1e88921275392ed517e89d1fab52c62aa1) (br 44 (k 6 13 0x8ea429ca5305454f912124df2485529cbf4ff1fa549ab112c226b1b53d2f26b6182935879fe1c31535505888909762e28e96b4724e2a88be599223792228aaa5fa95) (k 8 14 0x1be835cc7316a53a4cd34cc948fd43d155a95d34d4e2a5be3f666471fa66860be4492a4c923de4679a621ebb33d1523a67611fa45533b08851846dbcacc5144ec768e414f943d9e46d1d3e4ff19a7fb84d3446520998ec44fd43ea212154932a2c148dce52923a5abe6661452d5f224af2fd2a4214a97e93ae1045b849934df20df4ce8ef9124a95e5fa87af62aa10c24caba3994ea99a65a9151fa455355eac49d2a6cf29e5aa2329149053f6662c49d544cf4cd151fe88ca4c92a6f22d4258de2ec144548ac75217c94554a72fd1aa4ec44456b2a8a230f17658aa29493aff508d4479156f96a2a4c9ae85d94f1533c59a2347a795d948fd9986696699324a9152fdbc8cf45533b088ed1ccf20b2921f511f294ccc1a6f943d7a2f5fa4293a548fd5ac55424d)))))) (k 6 12 0x10f4e42bb2182861a4669a9e3aa2d1c4e60a87b3c565625497a2cf47a6a5e52d478e9231877cad347564d3a2c541ab1d536228d92f8aa8a7fa1e9cd4416aa6b0b118e86a96b118a9f2a2a7333))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, false), (131, true), (104, false), (101, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, false), (131, false), (134, true), (98, false), (104, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, false), (131, false), (134, false), (104, false), (101, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3.main
