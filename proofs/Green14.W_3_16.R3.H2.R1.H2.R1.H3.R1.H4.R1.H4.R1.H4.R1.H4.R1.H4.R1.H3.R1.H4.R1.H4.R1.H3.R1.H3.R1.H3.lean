import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3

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
    ClosedState 116 238 (0x200480000000000000000000000000000, 0x1004300000000000000000000000000000) ∧
    ClosedState 116 238 (0x481000000000000000000000000000, 0x9204300200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 128
(br 142
(br 105 (k 5 11 0x16a2d5514c92a928c951dfb592a53d4b464a6a918b527ab9acdaa4c686549a321) (br 104 (k 7 13 0x276bf56419541ac9594bca34e85b522d5494c53cd44a8dd42e546578a331d3b4516e585555d56551455295462dc5cc44bf57cb53d12aaaaca6294a1551f60e88a548396e88914a53165a25e874f4bf28e8aa914a67a4721) (br 106 (k 8 15 0x5c98a6392a246b92dccf51a5e911665256150d5e2fcb751c84890bf57966264812258e64a749f97e45956679665b9591369d87b2aece51ae4b7242c913655afd5eab8b7294ab2bcb33253a264813258efd1422b42dd7e97946a13cab2142872b4922dcab28c9f90dba859cff12b493a872d2a0a7abaa951215a7e93e872949b4c843acce327cb72bd925dd351644310e5197eaf0a326eba15b759aa7a4f6d2574814d5faa29e57210d3cd652f488459235793a995a45290eb4a049119eb4a467932642b5) (br 113 (k 6 14 0x1124c907488e65cad4870974ac9b1b5fa48840bf491568b9215329095b4e8a32dc9912b7e922ad52895bf4b719f2f5ab1c4ea5a9096ac9) (br 100 (k 7 12 0x87145525515493a5a863a1c9b2e5332f12b50d319097e10a4eca55f2665eb70c7b58f6a19274cd3fac8cf194b931c9d2d32997891a74a92ecc75f96931d292469d90bf427494aa52a584b92ab29978af2a57e12a9dacc1c4bd854d5592fdfb25) (k 8 15 0x86ac2a295643561514ab3994548ad4479662653625648a4c3aa6e5e5b8af2956711254a8cb4a4b3d13695cbd5ac716a13652ab58e57aec4a8f29e88f2b4995a83c91e56932b54892e2c22ca552f4f55259c98a86a3264ad14750d4651d294c551ac898d0ecefd0ada1a6695adc2cd6b3d8995d9511d4b74d94595cbcb4879a8cf58eb90ab2a5723f499132265fab52b5256396ebf0892856a5d8ad548b52ed729288913a9692b7eae4528ea56aa49795a2a5fa5bad58ec30508f32f2acbf485524b906564959763d9672f04c95247a94af7e96f212fd8ec5))))))
(br 147
(br 136 (br 151 (k 5 10 0x30c6098a619ca7b38c6797e6192e8b19e5f9ca619826293a71aec639a25f9865d92e91a629b) (k 8 15 0x151575554a5254fd4113a5a85cb1cc1394e316ad315663b54d13cd641ec5b18eab22c9b1375acac6195f5baca1c3058e6a979688c12ecc310ecf13642b46ea26d8b2ec8b18eab5af922d4bb304cf30cbc91ea1b477613c7b10b6d5045e69e9291e86a6383d688725a54e72a0a7f75cf9792748729eaba8aa0a4b75c8863b04d12d6b2a313e518a32ed4a5aca3558e6458ab2ed5e354d14d851b3cd16192b18e5587f6b14d0ebf1365da5650d5b62ce312e4f97e61cacb59468b16c51a6d0e1824ba1f2a14647cc4a19473f29292b049755862ce53149532b1)) (br 145 (k 7 12 0x9d6056d1f4a52e44ea436b12134eeb7f1556399e28cc5354ad5f93b588d3b1caaa7f294dcd59e94790ce47d9a65ac519a65897f5b22ccab4e94bed3b9cb04146fb11e5e9469b27a24d46909ed8e26c45afca331daa504a0afd216488b4ed9efd18630d364b9462a6c5af6a8a6d8e22cc75ed9f2f) (br 135 (k 6 11 0xd51faaba7292a5cac96290a7a2ac8b5ae8e4d6a64f67694b04cdaae4a90d9eb062e464aae69a6e8eb5929a9a775b13d284c57ea86abad64d8c335585a0a76a5) (br 160 (k 0 0 0x0) (br 146 (k 5 10 0x4d433e86a28a7aaec14c4cf9a87da6f594d5654f5435167721) (k 7 15 0x4f4b10c54cce46399ea30ad264a3679c658c9d6389964cbc9f89733d6a52ad2ae90a25f3948aa24ed294bdcad517d61c9edced612298aaf36458c1294cfbda564d86aacac12947e8d1a1a7b693ec7ecde76286ab1377b4acbea6eb4ceeb25954f5b5454354318e71a8b31979374f66a27aa4b049733e5321))))))
(br 97
(br 144 (k 6 13 0xb50c733d3d9aaca284c95a8c752b045352f33da2628275396899e64ced2f53583252523052f6789d4a59223cb363bf45998213644d34c12cd316498a305a2b70ab4a545689425a99ea3) (br 134 (k 5 8 0xc716367cbd2943c4f5294c62251a5f230c5729464e98e6799325) (br 135 (k 7 14 0x13351d354b52b18b5ee5a9ca7a9aa662c292d2e46284c595d3c4e5553169e91a5694db495b0699a929e8d1a5cec99a9a4ed4b9493988847942c12950795d6441cc191a8a4ad474f545889232de6a3253d59e5b63) (k 8 15 0x4cc97b04a315e27582c933c7e94b28e5a2972d97a0e4cd37a6a9252e829e94b4acc99289bce46289b47cbc97a56a692f9a9674be722d48b2bce534e7afd29658a5ec119e6493707b18c128c3f5395c9625a8b360b1ce53144f5fa60b4c60b266241c8f5ac5c91eb120e92a54b79a668cf42b6feb5d2cbf9dc8c98a4658952488954b5254a52b14b4394724e9a94c8c24b2b52d0ea397694cbd8e4dd574bd2b4949593d52d7191a5f6324a97e0491a4a94ddc97a4a94db495a4a97d6497d15a214b5857247939564b95854ba2a5252cbb63cbc52e5ebba8e988aba7cac638c7b18c7a7c8d9e55caca8a52e633727a58c8da711))))
(br 92
(br 145
(br 157 (k 4 7 0xb16a99e64accbf1aa5fa72689529b) (br 177 (k 4 10 0x4e662c7314d1354cf3ecc11f6b3) (br 152 (br 100 (k 0 0 0x0) (k 5 15 0x13d2c56752dfa308f24896a126fd246d660a7297b1ccf)) (k 5 10 0x4c8ce3d95a979aa83a4c63a0e729a26aa6c9e94a24d33639ca0b5bcd04994d5aaa3))))
(br 134 (k 5 11 0x1399899e629aaa8c44244a35b5aa4e98e5499e64a6329) (br 133 (k 5 9 0xc19aa8aa0a5a9ecac96c441655565aa2a73116399331) (br 136 (k 7 15 0x41e9f2f43d4750d3f2b295cf4aed04a795995ce46398a68cdc83a7e52d9f4528a5159e5d97e608cf14a6099f4f6398b2d13d6a98a4e491aa862cb4af2753fa295531545b6ca447982285763f55d514914e4b51e4c12bd8e28a3aa5652b1dc62c58b31) (k 6 14 0x56460a0f354e5454f4559773b28a728af5b491256e56a895b55825d97a5158e6498a26cbb324c59dca453cc151a7ab1a772d)))))
(br 152
(br 77
(k 5 8 0xaba1a4ae22b52f44bd39246468697f55cfd2dd2f5ab1c5164aab92197a0e42d6ac9)
(br 82
(k 5 10 0x22291a1a63ad43cac44851155aa663b044461ae51116098e5aa1ae3048a64b13058ec5)
(br 67
(k 5 11 0x57932b516ac724a519ca71a1683af495a46908af2d4ab2cd8e72b04bf17acf21ac9)
(br 62 (k 5 11 0x2ec9a92148d8ec1254a12f4e529e95a0ec51425eb3cc9) (br 57 (br 100 (k 2 2 0x2fd07) (br 87 (k 3 4 0x62b1c47926e317ad3) (k 5 15 0x19ea725cc127cab2cc9528ce5284b731cbd0d63c92a85a42c5))) (br 52 (k 5 10 0x5797697b14bf304e31626090d5eb1c5198e5d9665eb3c63a1ac9) (br 47 (k 5 11 0x13283a46b52225eb4ce52dcc131ca7a0ec518e719a641d92af) (br 87 (k 5 11 0x1292545e9323d9825a96662b1c85ab6a5b8c91a1a31622d30c192a865ba0ec9) (k 5 15 0xb52f43049941d115a9215592a51976598c12cdca5eb3c2f496a7b1c3c8bd4353241e52c5)))))))))
(br 87
(br 162
(br 144 (k 5 7 0xc94e4b12a4284816a946b3294338f64796e85a9e97) (br 148 (k 4 6 0x4fd4b25d47087a5a7a51c3d07) (k 6 15 0x3244fd435350b4eed234cd12493d2cb3243d3b50eb241e724350b64c9442d3b9292583a82a3ccd35)))
(br 172
(k 6 14 0x13b27483ce551169a1a6ac2a9aa4a8e1256094b851c6a78e3a1da4b49f6a5a9f4d9d892ac2a1cee6f211699d93542d4d92c3c9d853f0a5aed2a6cee421474f23d3731e1687a83334444e61e86a4329)
(br 177
(br 136 (k 2 2 0x314d5) (br 150 (k 3 4 0x1230c95bc850b) (br 135 (k 3 4 0x10d276a1c8535) (br 134 (k 2 2 0x11f23) (br 133 (k 3 6 0x286a5adeafced23) (br 131 (k 2 2 0x4f539) (br 145 (k 5 15 0xc5a969b3ecc1022ca6338e6599377f6ed935adaa304bd314d34793a64e6f3b) (k 5 13 0x13d6a98a9a86ab0b6765d7f57d6f2b8d5325165f8a1b554b3b1432967737))))))))
(br 182 (k 6 10 0x6ad04a0c953d4e492cd53344499a6a91c84649fa9e939297354f646297693253985a1a8793d9489d4a460b24e334e433b) (br 187 (k 6 13 0x21b412832551d374e4a5cd431e4687cb44d6169b93791c8491a1a28252c950b4350f4b529a592342d0d20e608a685cb5295f92543d622d6a1b54b71aa4c96f0d1a2a50d5b5afe433b) (br 192 (k 6 12 0x42d4d0d59aa7a86c8d4724a9cc44a3a6a91cb428e9ab4a47212f24e9fa9c89eb54d3326464e61686a1e42d0f968bf4f54b948599125fda4a52de87a9f4d17f51cfd535aa9cc8e433b) (br 197 (k 6 14 0x1412832550d370d23ea9648cd49aa9333296305465fcb45366a99a6ea1c8434e468690d495621a65729eafa6ea4a867d286911228b43468912a590833ad68394b2342d215f94d14a87c1e973b) (br 202 (br 157 (k 6 15 0x14d5252d1e50d14d6a98a5aa6a2a453b04b32d4bb31492b4cae585374951650d254e61a52c8442d0d4b5293f96a664a790afc525254a5aa5494968cf41aa64b054d25ca590a0e86a1eb1) (k 5 9 0x534c292e4ce9a9ac855b0a385936305f72324a9ba73112f69aa46ad9f72d)) (br 82 (k 5 10 0x49450e764ea6f2112a56b1ce538cc514d90a1ea0a1a88a4ad5) (k 8 15 0x9bc8d2942d0d2667ea8725286a4a6e86c8492a2248e5a5352390d3c86a6e9ea92ad93948d334b521a7e7c2c2fb1f69b42d6b9194d1a53548e4250cc5928275aa4a8d192a6a4d4fb2121686a1e34c7d90ac44de4685a1a90afc6a9533d9d8b3a1b234cc4d4fb2128662c94869351f6424a50d586ce9e89bc8d0b4350f58cec822cf2321b254849493d9292a72a6a6289ac853d3ececaba90f24a8d5439625454343642495394cd3544451cb4b4a4721a78fd57555435394cd354452d4a45a69f21cf9672c46092e91966cfc875291))))))))))
(br 157 (k 7 15 0x2a459aecb512141d235ab542fe4a94a46e538c9e9629c8d51ec5aa4a54a3e424961a2b61ed31a6d11669197e928ab2fd8214d50d5697a8a2fcb36ac8507434ac91325679c614e71925559215b97ec125ee56885397e3d8bf55a5ac12ed8aa5) (k 6 12 0xab2ccc72ec58942bf314cf344314cfac9a43c8d27e8cf0e4695365e99a5b690c53462285a6687a5a90d24344cf3162287a6695a42a9))))))))
(br 144
(br 100
(br 126
(k 7 15 0x2ccb5615751d4c299ace91a2690a166d5328ea53d379aaea64d6113a85196daa119a8e8ded35815b4ea32a96595127d06aa6f4f5791d488bb267494dd2b7f8af2eccf93986c513750d1b579a6638af49d2e3fc505fe5253a8da84bf608af161137936bda112242e16769b846b04af99bfcc35999f25)
(br 96
(br 110 (k 7 14 0x554b49d1b44531a9693a2751b250c792e942a88d4b49d5350b92e544f93a5399425d5e38d424e94e7515e274c761e142bca127c9d92a142ecb3204b129cc7618e3898a127cc757dd453d5e489c63ba4ed5) (br 80 (br 152 (k 4 6 0x579874d5748d9c7350857f9612263725) (br 164 (k 4 6 0x15d037904549f4eb7512b3e8ea46aa325) (br 182 (k 5 9 0xcd30c9129e9bcd49194394b5a9aab37512f534fb61a4ebe9414bd699b9575454d505ff25) (k 7 15 0x274851d4674858998666cd57526a9bad226aa5d849ad448d9aa419324490b4d50569668b7a669ad3575504fa4bd3519ee4d05d91ab694884895e2448966994d284a7d30699baa8d10b9aaa246a744edd6b325135669875d)))) (br 146 (k 7 15 0x29e216ff31c9924512245c64facc5895e4fafc3fcea15e55668790ff2b93257a247fa37311ff493ea9c1869d286e33fd4e4f904225665f94b1bc7d3354e4f9340d2619fe9d1147511bb48ee7d9f54e264853549f599645787dc6c4ae269da74ff53898a86a7718992c49f29d6665) (k 5 9 0x9959471a4e61ad45997e2c93e2bc9f29cca3a88d9c6a72349727e6a10eb330c48b8d6b31))))
(br 106 (k 8 15 0x314d112a5898e4756e5a94f434a126d5e970a93356e6298e49c3ea1a6293693d3569579ecb39623e92a6296a292d11a28da6c4dd85371613dafe8dc355e2bc9d3357e0b54d97f0d3458f2308d579164b88d548926c90a13b4c952af0d232bfc9da83130cb1d1414dd431255e6ca861a0db0d214fa0a9e59b240c352a10aaf2a58a2bc49a8ac744cd992acc2c2531223d926599945492e49b444cc573da96259274f11a52525bf9254de369b5783d8d68da0c0c641508d68d9529b4e9c65f8418d646d36af1531d49cbf11a4aacd8edd) (br 91 (br 89 (k 4 7 0x30c4a90b315250d2a498a3ad9) (k 8 15 0x9b2651d3fc6292250d0aaf18a7d91386a86b5334a498a8689d31d8631d36274a95789d2a6261867fad457a743ec954d95e7fb1cd944831df6a1a2429cbf929f4639fe9566857a4c57292a1a57472ece32fd341fe57d361a1263dabc912ed8a0afa1a56a49174d245a26d12550ace6293b4a61a1773b1432b4befe24cbb534961a27d314c21d4992551a52463c950db4a5c4d92b3fc9b8d91d30ec69689327c9910624922a112242a6d5e4b4af4b8d126c9524a4ca9a55124689362653b4aa158e224591dc48a9c18c691bc794b5125892e2ea6c26e9a4ca556a2c696aa25895ec72764bdf71b5159a16aff31d1b14363545b331)) (br 76 (k 7 15 0x85605594749bac3652621fa1ab509ba1ab52a522c510d4ad49344c58e922244b5122c5989752145d9a6c526262a66b57f8d14c64e66cbc244cd97d0c2bc18e3561d2ab59890d508a72ed8a10aaf68c6c0bf3125ccf5d88933d7e2be3ad34244cd20b5a224eb3125d5e1f4d907557a26610ca428fa62a456725) (br 163 (k 0 0 0x0) (k 7 15 0x296aeab2a0a9ab993bb39291276fa1a467f9411ba45cee6eaf18a9b91d86913255baa923a6695e7faec4492a2ecb12a4cf509312252b38ccf628506869ba62af38ccf272bb6e898a6eaf2c4cf68833d6966a627f92e4893111a3aa5d36bb15f5d98a9f12eb103f7f9224c499b0cff639b2b314542ca2d05af684ff59827d135f25c7b30ed23fd3b9889128b416e86893e27a744db1cff2e31ba6abe4a85)))))))
(br 108
(br 102 (k 6 11 0x5449d18e5f9465dcbc27c955a97658898aeca92c54268c6ca694a2357d2765299444ad66226abea97319eadc27d1d5094a13e8b26ca346d6a5896ed50b19588da6ea10f467a2b415da1f25) (br 127 (k 7 14 0x2d4bb22a5ace45f92a5394a5a95658976a323c9e8b52c4a1546625355747539689314358e4c4a1256a75dadc4c576639a295a271b13a5295258ac25a9a663a7a4ab5429ca5988fa2634d5d5795b53517643d85424ada2c1) (br 137 (k 6 11 0x1270834ed4b398fa4d867cec9b33d1c60a2a6e8b12dd4a2fcd237536988d5304a734cfb2b0d15b92b8893d6aa371d1431f4a56090d6a9412664b0f) (br 82 (br 142 (k 5 8 0xbb262b7149a2cbc33d239ea631b0bb23cb32d5ba2dda311142d5) (br 152 (k 5 9 0x5d8f71b28cb7237b1256419769912b509a2c117725) (br 147 (k 4 7 0x10f1a23e942c12c4b522251982bb) (k 7 15 0x2ed4707637a46449455092a43d1b689ba26f2b92cec514a2cac9f43e4a4492a4ad0f689bb77276182c74dc9bd1656b893e87db448e763051b51447a86b72c5a24492a5086acee9246d116ed8c9294d224d125725376775924a6a895c95113568b4f)))) (k 7 15 0x558f669ce50f075455324f5aa688dd548d14e859b4ccf34459b1c889156aafd0f1d1f643cbb598b72cd122cca72dcf63552e6e91b91831d7695cbca32571b16a589a242e2b391769cc9662534dd13e959373eca35dcc6b24bc7b354a34469e3752329a689629ca4b31a2891adb0d3452b1ab491a33d2369ccc63a1aa51afcb534c5497e51b1c51aee4e9b)))))
(br 104
(br 135
(br 161 (k 6 12 0x53e2ce35bd6106a9cd4f5491231d6f5f4d5b4a94294ab51d5e5b94e44ccd3d91349d46699473352771b04638e32955e53962dd) (br 146 (k 5 12 0x12d51527183b3867d3aaeaf8d55154247a4e95d04a794995a4e96c150b) (br 137 (k 4 8 0x9dabea3ab2a0ad6c118a5196ed5) (k 7 15 0x584514c55669f3909d16b3155e8eb8ca598ac762c9cd169eb0c444ef165098a23cc59e85aca31ee9eafbcae607b57d3d1db394fb0b54b722a23a91d05454a52788aae315459c94b4ed6f4911155d392dd869399b2b))))
(br 142
(k 7 14 0x8d8872be224c91514947a86a9275aa2648a99ea9518d54ed1b12d889326aaa54a28a9c8bb1b4442a54a106916792e8ab5433e8693a36a355b1c33d3148e3697a2248ccf6ab14a28a3978c59c84ea64718886d2949d31daabf0a39788aaac8a92a8788b0c2ac754ec99529498a8469429918cfb1467daad3b4b662b7)
(br 149
(br 105 (k 4 6 0x4d95663a64618a963a3ca39567194ec1) (br 102 (k 5 10 0x29c990c53ee9a8aa62b70a55bd0c5b9c65f94ec12922dd828ac9429e9a989831b) (br 99 (k 6 15 0x5ba3731254873fd2715693b14c315647932c1274bf2ca989315657944932274c112e92a50ab26c935288326c91939fe1f6b744586a91fe6194ab1) (k 7 13 0x23c872accf2fcb70ff5ba64619fea726e8d932296ab06499a4a945f92614a47bfd6e67887538a72853614ec14bc509f6b761aa430c61a94469f6b729d824da4438ca54cc935b9365392744c8767a5c25c8f22693b3ca76088aaca48ab29294ac1619629d))))
(br 156
(br 72 (k 5 7 0xa928694d14a7b5461a9e7da6315262b4a82bcd9450e7650e8325) (br 97 (k 4 7 0x263455d47da6315494c51825498a75) (br 127 (k 5 6 0x609628f29a919836728ab0a9e9ede4579a629d8331) (br 77 (k 4 8 0x13b2fd3128ca71564cabc6aac4b7) (br 87 (br 58 (k 3 4 0x2a49d264c5) (br 51 (k 3 4 0x29b4f4c527) (k 7 15 0x5196e791aaa92142c9528910ac10f232b141ba835897e9d24a990a3314b73545521562608c52fca7225522fd3a4c84c6093224cb726722266fa356d23547b24dba2a682210a725cb721562449521958a28c7b4e8bc28c85588c544982314bf225524b))) (k 1 1 0xa3))))))
(br 72
(k 8 15 0x2b24dd1353d0b506aec10a99dab285a82a2d0c9ba9ea1cbc4b70a4dcff3ef2aa2c6c2be6e49e8689b5426ec1182b7b093153e5e28b31ab8bcab35d5f4a7a632da1d1c91a4eaba5e55d279b9f619f3b5ad5f4bc98c2e868992f25f3744c2ad0bae93196d0e8e92e6c53cacd1c82d0d295ad825651351cafa825ed0ba3a8b435ad6e58451d5e7fcdc89a4ea2d0daa44ccd5b5458da4b8d236aba8a2776757d2fa19237da9e8993155d1325aacabb43a3a4b7f)
(br 58
(k 7 14 0xc52549d16e97b32892f23c8ca8291a50b129914346d2f2deda3ed27bca7aa91824c91e6a8b7a1653d0d135bd24099a6af2a0a7a7d4c4cd13254a95822872744d458881f55ec126cc733daa27682a24a5455312625d51453676a2ded6f47)
(br 65
(br 191
(k 6 11 0x14d2df43276d54449dabf1b44c67c8d4f49d2f05babe76a29434be62938b7217434bd9a0f6ab4ee261f52f285314d9ff47)
(br 198 (k 6 13 0xaf9d94166d0ca1cc51144d1b27682a227fcdd2349d4f0539a6cd2bca56094544d376a93b4c52744c9db350ba1a2347) (br 205 (k 6 12 0x1aabbced1b3fd5f23688cdd1349c678ca69d0ca1cbc4be6264d432de7650e4e16eab4ec9b899ff47) (br 212 (br 163 (k 5 6 0x1431ff0b48c4787344d6f3b145a78a53fd136b25e9b93b49ccd33e877b) (br 167 (k 2 2 0x50d2f) (k 6 15 0xdd33c89a928aa177b226a4e4419f3b33686b0a6288a268d9fe9ba4e7314d5ba5e60a22cb91b446168aa2523))) (br 219 (k 5 13 0xd55dd5f50d3144d1b3fc7fcdc8da232349d2f286bdad61135bd3494a6f431fed59d9434461747) (br 226 (k 6 12 0x98a4ea299a7fdad2326d7b19a4d9ff0b0b7a6a866acec50d6ea69828891146cc1356d20bf5290ec1334d34c8593c92724f433ed1325f4f29ea1a8bc929ea1ee58954863adcc118aa1b569363) (k 8 15 0x2867d8d5a48ab416f2c4aa454a62391fe53d649d8c6a6a0a6916e889828927a46a4e7da64cf22a9e885274f24451b44893a951333497274c734d323551528693a5eb0de5b926f895497958531ac964a184cd945d2934f1fe89b58cd49ef6334ff858d52de764bd3650c89a8698a9f6b26c93dec5657ba68c5356873b19a7fa630b2cd1c24e89a6291a9ea560897adc9b2fd9a639a629f6b26d3b42c471747348c9da4e4ddee8e3d)))))))
(k 5 9 0xa333cd330c5198a6196e7b16e8b16ed5a629b113514ff9ea629bd2ca79ff0b))))))))
(br 96
(br 110
(br 137 (k 6 12 0x51c9f30cbf12b5593e5997e618c334d644792e4f8e65f93a58d2b51d5628cbf7192b8da242fdaa71a36791aa27d4762a2aa9) (k 8 15 0x4ac9f4e50f28c5d98e4d5474e55638c438ea6918e7924739988695e47920b391394ac975598f279da444f81ee77472ec9f348bb43ca7ce4fa29e791569da2435537a7ce52229e9bce458aed0f27eda29d4743cbb245390fba1a1e9bd3ec64cd4743d37147a1ac27da924e64a2ee6f3bac98b2ecb78a6aadc65dd0cfb2ea27d6a6ad249cc943ed4334adb3d4de4e2733b5c505534751ec45672872ac9f98abc53898a468e0b148a7a89122791d6e218f4f4953d878ab275761427d8fa44a743d90f3731ca4912abaae562744f51eaf28cab29e72c3))
(br 98
(br 102 (br 93 (k 5 8 0x1fe40a3671a6471d241c76da194d266c253656a4a7b29) (k 6 15 0x12b46d0b11e4ae522dcaf9ba368b15e6797e4b2367f94c6797e5b2528d9027f98c6797e6b13226f634188ba39222fe567316e579ec9bbece3083a391b2959e46d4ed3)) (br 127 (k 5 8 0x19ca716e699635994e9127c4dd6e55cac2fac2488912bdc6bb) (br 87 (k 6 10 0x7d13e54a944fa73591169129e4c559a388f2a6725d96d8788d4a522e3106719662cd1e5495652b1ca7) (k 7 15 0x125256a3d656d28f310bf719aa7d1aa7184ed6e3d8ee408ea468774cb8c448e64c8f66996a59b1c5393e44942cf9889f31cbb93a4455a364dd1b6989ed351116e5fced276a8d32fcb709795a1e46aad8ea5))))
(br 80
(br 146 (k 7 12 0x27ca313aa485fa9eff46d32bb0ff46c9d5d97f2b43c4f8a4994775da5687b4c2b2cca92cd958ea565491e57687b0c16f2b2870f27eb24eef2b492ba4b545c6b234932a484ed1f61354ab46e5646d76cf) (br 152 (k 6 9 0x161294b526e97c544ad86529595249929556294998db3ce310a32a0a8a8a5456b2226d2455054ca92cd) (k 7 15 0x6aa2a34c4cff2bccf30c6a986354c32ecab67a9420daa7d12b6a98d33ac8d362acd22abaa6a4d4d222b595799e2565dd65fe6145a88a9aa0b596186549ace949c2c555d5348ab0aae994acb124ca5305214c2cd59a13589ca4ca9379aafa82d656948d8411294c149499444cd485668b56988aa6a82b34a7b0d9e2d46194acf38c257298ab36936d)))
(br 146 (br 68 (k 6 11 0x96d6466da44cd0b38d8e274b330d9729da667ce43fd4e5f8e35b9632b0a7669666995e9f0e3669616998f0f) (br 56 (br 156 (k 3 4 0x3fd2733cc3) (k 6 15 0x33c0ea3ca0b8cb317e539e429e5653e1e4f9a44b9567185e1e94e5d92b3a92b418bb14866a9c8f2ccb23c8d54f8cd42e1f49)) (k 7 13 0x1614c479131aca6433a8f29cbf50cfb958cd34ca72cd7687d247f9aa539a7392d29894bbc92b2ee922ed79177310a79597749ac8bf29c53c3cbb3c8c3354aca9f2b348ff49d311a4d330e727d14d3e885cad0f18669ce4aca1e3c90fa4a726547887c4d310d2d653d32b353930ccf5385fccaff2bd1330d6659))) (br 152 (br 62 (k 5 8 0x29c21a16455355997ec726a8a8911d5154d52763b8c8aa6acd) (k 7 15 0x6a791a43ca93852733d22a25a7520a42a0cc4962acae29116253cac9fc28671d49f1a88d20a851d4959a648ad6da1d4b59ea2422a5aa24e3639156988929cc367882a259a529341a8b0a3ce32cc9a9e8c738c6d34c96b3512591fe28d7e528b329ca5699154d4c7718896788aaca895259a65)) (k 7 14 0x4e48ae443d1f68899e8ad04795a52d5d4156ea96b2a469d457ad42d52730d8e30da666857986c734ccd59444a53351752162623e4e66b546994ea53e8cd292d4a527d4e4cb3d0899f4cd2967a489c442e2ac8aeab4a5a3a96a5b4d344ccd9e92361))))))
(br 88
(br 105 (k 7 14 0x49cc31671311b4e4557f90e1649f1252549f98a2abb13eb34d8c7578e33fd1b2759a166c50da4bc952299166262cd31c82d84b544a7a224794e47f98f052d58a1a433a252a0c533a25425646922461abe62ce4e2224b5254a14f4c54cbf42849b5289591848b152e8a8ff44d66d5) (br 110 (k 5 15 0x9b11649956c56aa4a8d8ceaf29ca32cc5784d9129ec3d46c32ec2868319d5e5d952bf) (br 106 (k 5 11 0xb30bf8a94a4b96638c944555e5198e5a97f0d17e38d9aa113a54a54488291455e32942c5) (br 113 (k 6 11 0x2dc6db486da68b723e62af2627d2cc0fa2196621d13314889da244357b1c9b14912245a572546d1218a9912fa3a568952662cd) (k 7 15 0x1fb4743c28d1e7f84fafa4ccc4a548e36a712b43e4ab094d9e84dcdc95c6d4598adc256569c92212a51454972250625c957d8af62d2751956123313fd66c7095488fa9394a4c5152959abb08aaedfe2cd4a57afc5b9492264a7e8919124ac2b48e764ad397da3c55acd8ec3131225232cd2212647a25232ad5e5284793e51d0f23d5e459868916e97d247ea36a913e53a659ac5)))))
(br 84
(br 110 (k 7 13 0x31ca72d4c512f5358e9c96a5d97e4d98722e4e89a8c8ea7226ca112d8ea1eb35a90f4e52b20c559224da571d49d8e0f2a52458a1ed4b24cab26c3d922c557b5412c5f1a63a398fa23ac729ccf4393d4de76276c728ca72ed36474bb57895b3e271b) (br 98 (k 7 15 0x52926294585394150d20a4452a46cd4c8cf429872f0ff4dd3e4893d50e3a33e565da731b12227295b0ca52459e0fa5d415a61231311e5992eaf71c4452926294937f9639395e2bc8b46d9a3fd3b49c91335c627d1d4e4c32459efd19e5989f2cdfe25d232cd5e0ee9ea932d5a43d2563b9067952857a5522d5) (k 7 14 0x11b8ea564fa266190d52922cf16e10cb746e1a46d2d2452a5d52da4b1c88a365092a2e932d307ea9aa52d45b8a51d4b57e94749448b746cfd4a88aa925abf4a346d42cd1665199e669563355e15f8528a578d56e28438da6b32bc08435104911c53626c7159b1c50b3cb7868b51c47720ce326c4d9667a2464b9566796e475673d08523aacdd58d6396e67c352ad5)))
(br 76
(br 80 (br 98 (k 4 6 0x5f9315db3411e611e5a62fd9aa5) (br 91 (k 0 0 0x0) (br 102 (k 6 13 0x27d0f494b0a620e9373fe9e4d94971aec5d93e4bca33f51622ae34de629295ebf17628eaca9ea195f9d8ea1e4f87ac28bb43d1d2be92b5) (k 5 15 0x4ba924750f1d4b327d6a92b4c30850e3a8793ed54451b5aabca329cab2fcbb03aa956a51976cf)))) (k 5 8 0x3aa1e894f49534c50d3949d222929ea4ec724ed352a26c5))
(br 80 (br 110 (k 6 10 0x8546c49586a32acb324aaf0a48d23c9ec8528d86bb10a29271c447923d1b5796ac50af26ca32cc695a98ad5) (br 106 (k 7 14 0x679e49da6e6912e679a7290a35b97e678b5a169dc745bb3b2b2864796e9f5a89593e51afc204b2b566d24488f22d45a9e69249e538517e678cec756a66de45a97e2dca32448aa7659ad4bf33c57b36b213b8ea564fad4cea745797ecda489d26cb733cbf15ecd94d842cd2b2feb23ca93250559e54a948528c64b8ea919e5295255ec5) (br 102 (k 6 11 0x18a45a9cb507240a8214a5ad24d22bca72d4bf4492b50d4994bf494a14a4a262d4afa1a62a310f4ad12ac8a3a4c94146895a97634a531b) (k 6 15 0xb23b9132f61a8649a3d1b214a30794348f8888f8d9fa2eb4c0da949124896b110f244a52fd112948f28f69b14b704494d5647946e624babc98a458a5999ee3)))) (k 6 11 0x15914e7912730d8e67a2467ad29483aa52af3f4d3448b287b6923467b75059cb146199e938a3b0d2733d129ca269d18e5b98ad50f2328d219edd4490d4a8479aaddb098ab5)))))))))
(br 148
(br 92
(br 134
(br 114 (k 5 10 0xb72b5394bc488e24be82d52ecbf25e4c976c930cc5) (k 7 15 0x2454115118a799cb1c13683abd22d533c5d451d45aa3a8a154488dd52a829765e97e62986444a110e8997f5167aa4245111233ab0a9ad458e64a74598a144426d6691d55313ab0a25f75555112b52a444612849117e4d886a5d44a8a233f6a95750d394c66ad9))
(br 145
(k 6 11 0x13d2de95a928dd2c41d1b4a8d541d1b9ea96264ad3057f3b1fa237553158272cc45d5461373946e7a1329b24ca35fc9c31cc97ea728dbfc838479330728afd355362569fbf4a32ce9fc6d26cd)
(br 136
(br 152 (k 4 9 0x18efd2558d57555514d128ad9) (br 147 (k 4 7 0x15644977166b743183494dd3f) (br 137 (k 5 9 0x59b544f5aac12fc9d30c24582a2b3cd1191aa9a2a2a7ad9) (k 7 15 0x18541d5b52d3f0cf9fa0e730914adaa8292a871616a97e539396898eaf0d9546b683a6c26eb66789b83a7f452ba96aaaa2e2cb0a8b812724e6aa4dd0796aa2ae8c527f49a2ddc0f3a556d91234ada85aac2895ba98a82aaa4bcaf43d4346e8b6d1825159e6398ac3))))
(br 155
(k 0 0 0x0)
(br 135
(k 7 14 0x3354b1aa9cd64adadac2a7f451416153f1c4d16a8a91e4d99c859a053f2769fab3617e8314b330d12bdced2760cf4b0a7230657552b66086ca5c891519daae99acc669b33f1ca62b05fb4919a15ba5cf468987616095a56c55c9f559c6c11412a4d9b0aaeb36ac4c51a7a334d930cd14f52a28c4da7a95c28ca44c50b34c130e6a0bacd2ccc3a2854982ab156b36a9133358b07)
(br 137
(br 68 (k 6 11 0x488c39593e56b041d51d2b4916a9a2a31699ea3a4765aa92745f85e29ccf0fabf2d9924eb34334b360986629922d2ab2cdaa07f6898aab8d9319795ae5) (br 79 (k 6 11 0xa3608da83966d538c9d05e228b64e8da98982cd0da989664b93a72b2450aa224d9a969224b93a60966cf) (br 57 (k 6 15 0x57ce34bd3b2ac9b8ea8e959930719aaeac2c48e24ccc426d6e40956364e56a97a62992b30438eaaaa3992cf26a10d4b5853519eaa3ec67a38ab72a56c1) (br 189 (k 7 13 0x50cd5192b325e970b36a932cf23a95993070c372a56c128628e0e1aa4ca4ce32fcc36784396ea33ecc360891394af325661b2ae2be8628cc530e0e264da2aa7295aa33ecc36084c95a932fc8f30d9e41cc9598143d8c125d07519f63550725d3626c3c9224e99acf25d26474c5244cf325665d28a186c133cb3aa8e330ca341caf2ce3a27ab37299247) (k 8 15 0x5147dc7460a6259b94c91f6559362c9453163a488d9306564155a354c525a75335ca648d519551514953146095e5f966e51ca9127aad166c9266a2caf4e5453118259b94912b4c94ac41d574be926292d516f2516629eef7a65d0718da869797551a0e11a71c4907b0859b950533cc54c90733cb36a89b28ce3192a718a979b33125c6a9566ca5a4e99acf0d9b0a7a4dacca2a6a6498b072e8992b56114743354a2a6a62c1c839326d0ad549229693a66b3c9eacc4d73ac493331028bbc6d6150c62c1c48a5a4e99acf2365ba5e839333115eb30d9454154719e59a635528a62c74c93948f91)))))
(br 130 (k 0 0 0x0) (br 131 (k 7 14 0x13d17664a56ae92b9fa5a9ca7b591463459a9ed14ac92a66a7b3b12ab49b2a2a833118618664a836108e3e91ed14c53d25ab49527e937854a8fd334ca25a59ea2a925c4a8f297a449eb64cd6a8cd1674bea257a7e96d24bb8b2d14f68a0b2794bd3d3358b1d) (br 141 (br 152 (k 5 9 0x334669ca6cd8472e249ea3a62a8a729c43695e62a3a4749517648b15cafd18a27eaac112a99) (br 125 (k 5 10 0x15b54d5f4fccf2be9fadf591372f2ceafa5e67935acdb44e5415beb695a5f1d2b6aaa5f27) (k 7 15 0x141126358af29ce33da962bc8762d27519775b1b44a90e34546586ce66a973f1593252a438c55b4bb66a96cf176629ca66a5ab3a96c117158457b446d506b6c28d53152e504d16796152e7e18f271773b60cf452ce53feee2ea953354b6798256c66b3cc19ed5463853d6c53cfcaf8a653b3d26344d9304cf5593919b7727a9fa5eff5d95757d2f225372b))) (k 7 15 0xb4cd31c25a63b1b43ce866a7b434fd2bc4adc638d1284715bdd4638cd2756e9909b66a7a5f8a8a6259d0d476113f22686ad0bf95a7aa48bb97e57a7e2cd6c66b3c51ace8650d474cd2bb0b54c2a7a31465514ad3559eb48e598a7f2f0a8d0eda50ef21663559f43b093b0e26a9ca62d446113f6ab0a62a8481586921133f958c733497b14c897e619f6e598bf45e4c51aa62db68619ebf316c297a7b39))))))))))
(br 97
(br 104
(br 156 (k 6 11 0xaa9f6494fb4dece9e97397a96870fbb3a969ea5e6b0fba28fb8ea4ea3057aa4a724cab8396e2f546bf) (br 145 (k 6 10 0x13db09ca42a2ac110f4ad9aa59459e97e4c547250bfa2a4f11045abca912295a9d9a335314a8cd5192b28d7f07) (br 57 (k 6 13 0x28c478a6338f63896e55947255345494e5b8a94e95e55947071313fe2a83a4ec125687adaa2a4f11) (br 68 (br 136 (k 4 9 0x23eb23e8d298a4ee522a63cacb4a4f0f) (br 131 (k 4 8 0x14789a3a98c5498a5454b14b4a2b25) (k 6 15 0x2929eaaee58989ec4d3fbfa8e95913baa4e4f5854ad494561ec112b89a4e8e9932f0ea729934d1cabaad243c754ace5608ff1648f4c62b25))) (k 8 14 0x59d8357d77131abcac5b1ac7b49d533ed3b1ca6495a2dd2f16e47c95118a9254459e2ad2b838a32568aa1f1113a5795651c1c6228cad24a7d8620e56e88c555b14656b3c5595e51c1c3791125a68ad49450add118a88eaaead143116789794687142bcaaa7d8fa9113a55a358215e8728c8d15e95838518fb5ba2315177ac9fe3ed2b89a4ec1226a692788b3c2ad52608ce4ccab5195f072394d0a13ed5a928a15ba23150a188b3c5794707055a1c8d508fa7db044bd254462a564ff1f71349d8244d4d4459e28caf8391c0a2234d1523395e51c1c5b9f688c5483a22cf2ce10e5b9572b51d427db04637b)))))
(br 136
(k 6 10 0xa49a74522444c4c20a9169b14a2a4e414bf2558aa90c5515524e9131234556b94176a16794e569ca59b04c7)
(br 96 (br 86 (k 5 8 0x4f4e552e473b0c733e7ac1a5e82c9c678a332512729a713) (br 89 (k 3 4 0x20e9788941e26c9) (br 80 (br 103 (k 4 6 0x2f691a454712b91d54bb) (br 105 (k 4 7 0x26aaaaf713454730a766a9723) (k 6 15 0x9290b7b06d89a5e43a247348c8a952ae90a9a92b3250f2ee4a12b2ecfd5e90a228da9ac96f24dc9ac96da41d474acc92ee6243d4712cc91169aaee92455051cc95c8eaacd))) (k 6 11 0x855248f1565b8c9539c4539dc3344890ec9539f453a46579573118e679a65e96e122d35593a2963da56559f43ecf455a3c3e9561da57313ed4e89)))) (br 71 (k 0 0 0x0) (k 8 15 0x314af29c5d94e96a0e950c29d10a639514eab42c29d2048a88e28e46c7394aaa3ac2a8a42b24d35684755ac734ca0cbcc92dd07868cd15a51984ac9c42dc71aaa1b514a961204852c2fd19a7ea558aa919238907494a3408baa0a8aab4c93368298a2444d0f435395b8cd839fa0af639ca69a0ead434c53f5529118a5d886cbd5741cbb5694626c35095314af3d92453692fd28d9a6996e514bb34c4295aa2aa45fa9697bf43292a4bd0a7eb3592a1)))))
(br 102
(br 104 (k 8 14 0x20c7543c48a1ea326cd304cb950f4764a1327b4ec8b83a36af236a928e23683106399ec87a6243a8c8b2563aaf54e22c832f55e43d2b69b0424683a647b22c4c92293538339171b23cc141d5257b1483982518c1728a38eafc50d526297ec717e24545458c7518914d841aa4af1068995e25a8c98a2a9b1785d6457b1ec7324c43ce6a32629b2d8752fe4189630a7b2b16989d1c28e3698a8ae5a68a3a571541e6eb7) (br 108 (k 7 15 0x1224e8913e8b3250bb1229f9925ea9c45afc63a3cfb310bf518a311c7fa7d764c4915393d54a542049995ae2266aa8e899499460492f91b5853fbb936938767fd34a4915375d88b24c83a1ebb11b41d275db3c3d932a7648a335552a1) (br 100 (br 74 (k 5 11 0x354639072649b27d7b5d94e5bc94a6a46838814c9aa5356f55083e448927d6e27d7731) (k 7 15 0x3954516e579264c8912654e719312827d4d8a72649a0fa9b29cb3250a738d82308a2409220d62cc96c2305253966289286a68f68daa27e8bf3f45eb04e497ab4aa2359281f46d609fa8d8f735ba89989212c96aa20f2524ac122891b047e8bd60c959532a8a2864d5765f983255b49aaa2aea8b314283fa6c8b11649afce334c5fb0457aa5aaa1)) (br 96 (br 98 (k 6 12 0x7743da61cc2f1ad4241a6e9f08b4f9327188b50afc1fb1b41d0f4f932bb08b1ecbb20ca9214ff4f8831ecbb4ca9c1fa8da2c834fabc8da0e89a1eb7) (k 8 15 0x14359cb71e4852929d2bc51a3ce3292a727ab69350a72bcf3250c473176f229779132549cc2917523aa92555523d485ed23aa8f2a0c96927d1c65385e93243a9cbf69c8f48cfb3115e21ea7519432d331418969161da9c9d2a5a627c27c8d72906a35f90f4ac4c97e57c953171a24bda4633caf34ca7a3892aaacf34c1ad0ebfa8ea7488bf9591b4ac36ad2999227ea6e43a2c8da56834f8a38790524ba722b7b0be5785a9390a7fa7d76a1)) (k 6 14 0x5167a81134512822698447d845955551244aa9120b247923aad84c222b61165911cd23506a248a54519faa2a0a1364ac1d433f51b578fd28d7ea10a1246364c8a1245fa2fca72be0ec5)))))
(br 142
(br 108 (k 8 14 0x45542a91644c865165aa19475454e6bd93e1477b27d5b55282a884dab4fd136398fad519dace14a8abb5545543490873249ba887116522a095919e9fd245917e5da0422ab2a4e15425044dd24899655b250d0b546521f25554856454228c872fd13a8859ea3435250f4e527b8c3454902a0cf428c995f95627ea15b9a60e259a857646897aecb74898e494e564cc425d155695613639956a35f89717e5b0fa4695a549c56ed1) (br 104 (k 7 15 0xa938c83a26af0974aa7a22a3ac4d3d112955488da7e7b2ac3492c38af313156730e22da6d4628c954f4c957adc28aaea5b7b2ba5d4e489ada2a98b1c244a928cab63b3c699565095a5798e16196a54e54f5454e552c50af26d46638b726ca354857936a32ddcabf) (br 80 (k 5 10 0x33caf2ecbf34cc5122545815153a1aa4ea545d4d5616c2853146290b4554854afcb4cbdfac9) (br 100 (k 7 10 0x10d524729fa214fd4e4e2434e32b4c3612aa8692a554c5496c20f289b14b09aa95c0a44329aa4e8af15291628585535527f254a8548e28717eaf56d44a1892b952d4a8ad2257e5152d89d044a8daae85fadd2f46dcb31) (k 6 15 0x41936c18f251a5e9eb1cbb2dcbf3944e55a86b4c2ea9ed04b0a93512458e2bd6e0ada08c238a1c9167b5440971545fe578fa25522c5)))))
(br 127
(br 100 (k 7 13 0x9b27cc72ec72aba60a9aa2cc441d0c3656e2dcd934c96abe3613ea9274d92255a2aa4fab465224853958313256439754a85797e53a36e52749da568db06272549c3da364a92b5269624b7f5fc8c38aea1ca6cadec22769aa1a724fd39929811f55b0d) (br 108 (k 7 14 0x27e98aecd112a98b1cbd142569a2c12c2256da52d474fcfd5fca5a7f1b4be624dd474fe93152b297a7b270539422455abb97a864bd3d52ca350d6e2b5a62b58e263155fc341a256aad82156c15f9552b49d5bc4c5e9465398219c9ca8d7f23) (br 104 (br 145 (k 3 6 0x27a53af4c7304bf) (k 6 15 0x6097a57c145ba552f2fe6e4be624ce4b154f428e95aacd36092b2bd6e56c4d270e59e92b9792b1a64db962616e56b952b1b)) (k 6 12 0xad15172b14a31a651aec69af4b7226a5a5e5da464948928ec518abb176349fa48ab5a6c12fc0ab62c4d2760b8ca4a1a254c58da2a48d1b4ad82c704fa8e5db05a6a1))))
(br 137
(br 100
(br 87 (k 6 11 0xd1314629691b6eaaaa1aa92748da9a929252b52e2146d2456623693a8e8598d14194bf41d423e975495121748943d5ac12626a859a24bf60b94354e56154568872b44faaa9073558b2d) (br 96 (k 7 14 0x5393a38c942764ab689627cb72a8be27e628908b21eda0ea9aae375208655b7022d3350e75598a840cab3929c64496d08a5ec94b4d54d550a444c93a11644a9c9733cbf2cc9d9286cc95424d4e59885990d4b4d44717531aa9f44d70216689174faad) (br 114 (k 4 9 0x1f4ca4daccbf274112b392a6454c6cd5) (br 105 (k 5 7 0x895994f251526294f1b0f64b54559b545992ead) (k 7 15 0x2b45a6ea3ca365b559a8a8a20cb33e8a8accbf4daa426d661aa5b95ab34c5b28b0faa28133254c566679cc4a975b2851072b4cf2ddb22a68a42a5c265075999e5397a46d813654543552911453556168a924f98b2d28a17e29d9ea1204916ca5a9d)))))
(br 108
(k 8 14 0x9ea1f254bcad24a97b2e0fa5d4355a9e93b83b3c7293a284ad69b54194792e75543d2b9290d569319793128cab15a53a56cf8d8a325c9b2ce0ebd1166155b45531434ea444d57295520ebba855b33d319585d166444e52e9f45f1a50d56afc17a5f9a3150e648937074c4e24b9662ccbf2f4974eadc72a1e5990e43c6895a912629e9f4ba394ad166419467d0fa6895a550fa6906d495423e9a256a46f60b7a9cb32fcab72a57250b3988e2a4a7a7d256d108d4e8bf598d143a84e6c1)
(br 104
(br 86 (k 4 6 0x9334caf26cb70fa306da304e50b75d4893a5d) (br 114 (k 5 9 0xab2a420c7d5197e1cd4e122519cc4890f6155b0454887264ab60abc538c15595ec5) (br 163 (k 5 9 0x2449d54498c5545045536d24882f536ba534712f62a4ea24245512bd6e6798b91) (br 149 (k 4 9 0x15133cc508322d6e5f94e1cd56c1274d3) (br 135 (k 4 7 0xd61a891508fac131456d834ccfa62942b7) (k 5 15 0x57c6cfb182929264b9a64d94e579526296f7b0af8ae4429d82699526296e7330ab6a0a92a2a89))))))
(br 96 (br 105 (k 5 10 0x12b4f8cf575ed690a72cd6992912555422cd8a56a4428489495222dad24961e87) (k 8 15 0x5795a9f204a92fca713d24566990e657a1eab16e5695e54956e309f4ac87292af21e959a4b88ca91508a1244e2394fa5d55d27eaa43d2b554b0943691615988727d7ee5928429f67a13e959075915487a56691327d2458ad50a73d8d611c894194b12c2b6967b15aaac6da71237b5186d1251b512915593e2ac8f27cbe20ca327cd22f695a0c9f0e58dab63955527e96a34385598a9151c55952479255f55151b946714e62a7ce6cf)) (k 7 13 0x8948acc2ccad2bd22c52dcbf3541c6ad09156b4d0d5e821c9167ab4a341d663ed2b2ad7e20a96c44516237129259d44af11b41c824aa458a5b8b716eaf33c48b15aaa90732455204893aad54acd9e6990534cbf5e848aa58aa1)))))
(br 147
(br 72 (k 5 10 0xa1a77554c63686a1f5926e63a623961a879a30513186a372f) (br 77 (k 5 14 0xd927aada6ea4a1a53532449a25262298b1c5fcfd28e4698afc5ea624baec919fa8da1ec9) (br 62 (k 5 9 0xcf3249317a3051b56b1c9f2ac97afc4451b43da26a84195b1b4149ec3d0d63992af) (br 57 (k 4 6 0xc128c7db1cab2fc889325091b60992af) (br 52 (k 5 8 0x56b3c9327cd30adaaa7287b1cbf152449423558243da2af) (br 47 (k 5 6 0xbd2b456b1cab28633ab691afc4aa0a3467a6497eaf) (br 42 (k 5 6 0xad43c989a2bd14356a62c115ac90d5549a2314ad60992af) (k 7 15 0xd12548692aaf0ad28d8e4f5823457a5f9114342f4d554982689936d579494f7022d292a198a9ed14648c95785b310c72fc5a50d3da28c9988dc3959e459264f89f22c93698d1558ad1573943d8e649434bd7e1aaa9284629aac124698b44c957904324d323697946c72fcabb68bf2aca3286b24f68a988bf344894c4a10c79e97e828c7aca62c13255e4b))))))))
(br 152 (br 77 (k 6 13 0x3e9151d4851950d4c92243485468bb236bd4a90d21a4faecd350b648aa8a6c9cad105dc6cb76c87a3caba3650a48e8a2dc5dc6dcac9) (br 67 (k 5 12 0x38912c14ace3394609ca4ab3c6caf4d131c83b24689a64f9ca39592af) (k 8 15 0x324829469f19282e450d48c6292a305425e8a34bdb248da2254794bd925e45b2b26c926714dcc9cf92c32244b25798da0a86a473b0c76092a699424c97a51d550ab3151291b95a22fd92af166285673c883b25113452a304c73450d828992ce5e246d13255e5f1a2284bd364d1258bd364d12f8d19d8bf34ca1264bd1cad1579a4a189f2aca13c8bd2acc74a8c12f4d131d461f69daccbd1cab731ca3979251cb114360a2774727ce53255e730b72f5b272883a567369d2322582305c66398a604e55159222aaab049948da222aa29caa6b44c73255e7d))) (br 157 (br 72 (k 5 10 0x5695268a552f1765595a509e50504495b1b43d0d4392a272a2c6cfb43537a5a0aaf) (br 67 (k 6 11 0x5994ec9354929aa47a5e8db1c3560ebf3446497e729c6699aa4c8a2a96acb24bf508ad22c55b1ce538cd5608d521f0750da2af) (k 8 15 0x1b2d11a264abc6a9924c94224686a73816c9a25b46ab049928441d434957ec93455e4113d8da1a2c2d95446c952a1345375920a5f9a2649254f48297ed14dd146092a4c93a689922964952a97b24d50814a8f2d9246d14d954435926a9124c9422970d43d1b48d396c90543da2354bf314d11a29928441d7ec93055e5f0d95e91a6a8614c912509a2314c122499284d1579a45de1a8d8b329cbf91864afe0e2545ba6ed1264a1236c116d50d0d565455fb255e73192b897e4c856d05b26a8d5509a230499284d117e3cb255e7d))) (k 5 12 0x31431cd52fd5a62aa46a98aa10558f6bd24cb751a7a286c74397e82b441e4874fe369197ec9))))))))))
(br 136
(br 97
(br 99
(br 149 (k 6 12 0xcf1315c9bb0513687336ad53456b445295a5bb044aa0a1f8fb23d0eb115951d9bab8f6ab12a238872ddf6a9) (br 145 (k 4 7 0x32e52da7b79268714ba3d34cf) (k 6 15 0x245392ec5b9772d2b4aac948e91d4e5472b5733d86b18c962db164146351d364e4ad51e9615a51952cf5dcbc568b5a451d358ad559363752526cad5dc9c2ee9e2cd5592a728e88f93a970f)))
(br 110 (k 7 12 0x2729121456a1e2ad471517262cb4224f61d9f65594755448ce50f2b5469d0694889d3c90222a9d508c541572bb0ad23d0d448f29c89123cad5ca9a15b5d29b692b31550962b5246525392936f4e836902914acad2ee6e227714154da98276b25915a8925696ce5561542444b2b467b299498c1572c1) (br 104 (k 8 15 0x5690f4dd234c51d57c5462ce4b4a723ccb45694b3ecab57a7448d2787aaa1e63a23a9d9c89c9e46956a8c4e8731e6d21a6b21cc569627914a4e98a49a484793b6f20a55d4c4ed8455cdd122aca3cdd53263459cb944e9314e49ccb4acb172b49d561f771535052aea65a5572b45b9bb0493893d348725697c14ad9b873a99551643ca5a7d3eca11b50f4e92b49cc128d56a91274b539548a5254b890ea34e846994a541582b9) (br 105 (k 6 8 0x2d52515e8eab482b144795a62a844bd056289d4dc879e48156aa48693a31a0a284894388955ac42ed4e29d1252d2f44d4262d5ac1) (br 77 (k 0 0 0x0) (br 103 (k 7 15 0x2d4c5093c3549729052942ea0a93254916290d44d394549cc75274ac3b10797a4693a569d56aa4316ab2b49d22691a4f0d54a241e5464489d2455222cfb274912b4bb4ad6a4acab2d49162a84a4a4e4752b12a9117e4399c93a3a4aab5522448f1263b95647ab56a2849527576b90a1276fa23ede13a5095665414b529572c1) (k 4 6 0x1132ac328b355ac4635c491)))))))
(br 137
(br 105
(k 7 14 0x12b2b47289196949a2896a3a9ea56978cc97974b154b1426662539315098a25a97b94752451256ad45088ea5e95aa4a528491628a556b3c5a8e615b1b1625b1ad4e458abcad4726292a44ad55848b148924aa12b53e06f57244d94bb0498a7a8ea5aa396107ca39edbb22d9b26e5eb3)
(br 108
(br 147 (k 5 11 0xad2a46d2642b57260962ab1564395a7b25c8326c58972a31564da56bf) (br 149 (k 5 9 0x262b9354c12b6abaa2a5a8eb7172a717255906cf2aa3ea62bf) (br 146 (k 5 8 0x434953459b0992b57e5b983550b1a2a6297b951d) (br 151 (k 5 7 0x5c9824cacc8d97b3dadc56a3a72afc28ab3304f6132ad18291133477d8c128e36cf) (k 6 15 0x15750d5116f2dcb35dd071825bd1ec6adaaa5bd07ae947ab8bf2dea621ae524697310c12aab733e631b)))))
(br 104 (k 6 11 0x9e95ac118297d1ca327497a369eaa51d152153435645f98b4f5163b2d05fd5d7b60a5a3fcac55ca35592d5e455902a2cc4b0a96add0d7e568ab588559cc696292d47547156b0a8b3149d5ee5) (br 110 (k 6 14 0xf2b996a7a92abca12c45cacc9d16a58afc244ab1ccb328d6acf16aa8b145681dd72e30bd6f15d475584c527cb9ad474f8aaae32d46d3d49531578ad4ad7e49566c1) (br 106 (k 7 11 0x55d1c67d147290733e8b2f2c6a395593d04a0a86a5c6c2e56a4e95272c74a28a397a36ae9833d14528cb5b08a5ae6aa2a58a27c839ecb450dcaa2a5b2516e559572d5824590a4893a968b54b5522fdcb2b) (k 7 15 0x36b0499214e6ab182389025893254a9c98a5ea2acc691669123a93a5a54abc25e9eacd5a2cc7329451966a115a915a85165a9794a95aa4a1244b5628a2a4c732ac5694b558e6b52cc59a75720ad2e59f48927b48855aaac55a0c2ad2d46e96bba8d82cf2dc2b4895d456c95824b452b057217f2d4bc5586d5ed6920d6e5fb0452c9722d82a293e9112254abd8ae3))))))
(br 142
(br 158
(k 7 15 0xdd31d7231cd534c819c86aa3653ce46144ad433cbb34d6a62a145c92a5d97e639a65b8d59c98aa913954e042b4c5548bab4a5f98a63aa46d5cd445a8da33cd3172d5315534528a3144dac34550552d11325c94a46ce6e38ab0b263ae47328acc9f69e4ad2329e919ad2f2be4c95641236a32fd36176b90fa2ac45529e6c627e7b58c87a875b22c97a6c5ac7b28e7eab1a663c6d0ed9)
(br 151
(br 67 (k 6 12 0x2849549936519a6b511b4ad4363ab46ca9c364c7499314d9c65194eb90d3b5ac6c59164d9f6b31062be71edc6749d1653d5f5cd364553f959f6bf) (br 103 (k 7 13 0x1529129e08b4892ec693a4c418892d4a9498c65f29ec19263ea64a7a4e7b0c5c690a6e8499338b1c74f0f24ad8d27489a48d9cc50d4f12c95a376349d26399667194f1cc71c9cf6b91267190627576459457da36a5) (br 76 (k 5 10 0xc53ed3c37237271a25f1cc86a36d3a944c58e6e9a2b9236918d3388d3b19669b) (br 175 (br 31 (k 4 9 0x4da9e6b0bc5765cbb38c53f0631b2e2b9c6d5) (br 49 (k 4 7 0x95a8693286b727e9d137a51a763) (k 7 15 0x31d1b25aec34c96e305d9c6a53a95c7197633176b58bb19e0c139c638caed50fb50d2b18f8b6949634ec6116bf2f869cad1b28cfb398d32fd369309b49b9671976b70661760366c71976331435d92d4a5b8242ccd6718ae12d6317c731f49b49826d262b9c6756a93f5b86ccb88671b06198b91724b0eab1a44731a65fa6d262e4692447326d02137076153f4556e2d))) (k 7 14 0x344a296a4a98ab91225ca045d9ec719a6d50bf4d9225c88d9cc9b1764b5b8f62e50229e9b2a2c6ae47d27eb3a86b198cb1a9e3ea4f6b49886d5479284b53752d0d9314d1a7a8a1cd279fa9293172549b2a4a3448972d5c18c5344cb9c6d5142449524898d5c8fa931726c952a483ed3d455253f4987da574f5253f6ae0f72751c64fc63c19494fd1a58d4ba7)))))
(br 95
(k 7 12 0x29e67d04a2cb4a7a93314e4b5ab63647eae55b988bb22cafd6d0b968aaa930b22e463659b2ee4b3f156aa8bba798b9194f49555b59414e6ae51555adc9c93872d75575469296a62176b92ae7f2b15e56cdd938e59c927a2a5a49d0757d3f514c5a567daa2b2d5d61ac84cce581141c6aa285ab759d6857dadb31564b16d7766ca7c2d5b3eecf43)
(br 81
(br 186 (k 5 9 0xcf1a2a2c9d3f1a32d0c7869ba68ce50713991bed25) (br 193 (k 5 9 0x354c7344cf4fc5c98e68cc41bb4f6a8c7395a32d292b6ab65254586c9d25) (br 200 (k 5 10 0x24f4346d4722b5f0c736686afab6a3a369199f67) (br 207 (k 4 7 0x4fd4f43d2518f270d133e7e63a465163767) (k 8 15 0x2bcb39ca46d5494b7131a1931a3aae8da46c713643854b54a5255725dcaf26d6ed133c5ca4a262b9639c6729ba49d5f4e5256a93936455adcc7688bb2d59f5916a729ba27eb72e5a26a97b46d9e286a3aae8da46c72d4b7272aba4a91b54438ad5c96ed133ecfc9055ce523495aa5b8b968892d0d2351d576399e1a29917663aac92a5b7110ecfaceec858a21c66cae4b3344c7438d14c9562d4c7678a7a8e91b1c5c96ed114346e72a3a7e92a46d533ecfad)))))
(br 74 (br 186 (k 4 7 0x83a8f2b1a327494b09baaacb53f) (br 193 (k 5 11 0x4354f55d1b4fc68cc52514795a1687a36aba4e92a62354dd3467f59) (k 7 15 0x6e94168923b0aab2d19e68cc5250992ad8e719ba1724faac6321daa5554f4ad414b4a1cc46ecfd25678e568d6498ab687a36aba7e17bb2abb2da1a829284d9ba6898e4faac9912ba3a36a0a8618e7e92b3eb3bb28e98a369f8cf91a4a3446eaac872aa95a82968dd9fa6292b3eb3ad0bb374d53467e2ecc7344b9a0e7c4ca826897391))) (br 67 (br 186 (k 4 5 0x4b5255153913991a3767) (k 8 15 0x2acb313659a4ad50ab3ee868da46c7131a1ab691a7ed127ecf172579c66c8d9689a650d1b4b4a1c9d2b638b531c50d6a6398c7b6794319e69cfd6759139495aa2634346d23639436899e1728595e71966d5256c734cd120e3db4e31b3eb3ad09338c7b679566893f6995e638cf34cc75986899f3f18f2346ecf9f18e6899e4e52d4c52b5c966354a1b1cd133d5b2732346ecf9108b679a23d936719566995e4c5456393f495662932319f3f46ecf83)) (k 6 9 0xd3344b731c9fa4a9686316d7c5c8f6529445d9a6688b934cb23458eab18e68a64528b26e96a63976cf)))))))
(br 147
(br 151
(br 67 (k 4 8 0x698f76b62d6322c9b2631b) (k 7 15 0x1465f98f6b16c609ed7b14a67a8a58d754b58e4e9c6414e3258b136456a44aa274e32f8c7274e33489d38cfabb262aac6c126cf5d84caece31b2a33da36b917e5da6258cadc1892a62c734cbf1a6bb4c892b1cd134e0a9b))
(br 95
(br 67 (k 5 6 0x1c75b4ac4990622ccf6b1c641936531c65650555ab743) (br 77 (k 4 6 0x15b1aa6e99c555ba98d5c95aaf7f176a3) (k 7 15 0x6ea82bb12641cac3594637506498a33faac3f8ee364b531cbb499c6518c12a556b90a527c6f1dd762a43fa95562e453499065f09d5d8839585da4c9f38ca35c9a437576958608ac60d24995c9f4419567322c20d37559caad95a45976af)))
(br 130
(k 7 13 0xad15ac718ebb14a2be62b91125c9cac128486aa66393e5d9563e95e5cb149c97210eab2e4bb176af6098add0ab4dd822a58e304a9628c15cb44489a2b495244a725150d348e63e90e12b3d9fa56aed72cf)
(br 88
(br 193 (k 6 9 0x2bcbb34cc7176488fa4d972991a61f8bb578d3374d14ad374d1ca87a568708f488fa2ed5e5c936ab) (br 186 (k 5 11 0xbca1a62d643c9563190f6d5145518a5d9f45da6c62ae44794262a4aa5) (br 207 (k 4 6 0xb91a64d8c74d18e871365c922ab) (br 214 (k 6 11 0x63a4c69dad232624c52e2e4bb315ba15a87245824ae7e21c9b2e796ab18e0f2af2e49b5598c5793608f55d65b31a76b5dd0e15e43b675966d4731e545966262a92a89fa86a4a99) (k 7 15 0x8b182d328c56656c726e4e88dd944bdad0e514fa4d97218add25d6918ac14feb2ab1729ca4a314953955152498c96b299176519531f8719a2a7ad6c5aad5b22c4fc6cbb57855a56d131d0e1c6bb28cdd146d14dd3495ad69186898f3125c5d98add0ad438fa48b053f10e5c937cb55821eb2a388f48936ab2b2beb36a398f2a2635d435494953234c3f16f55ab645a365dabcb7a1c5da6e9bbb)))))
(br 172 (br 67 (k 6 13 0x8f2549722c9b27cdd28c4b9164f9466eb04306dd60aac364d15599eb91aa7296a689a6af0a4966564acab4886892aab2bca9418b5d0e1ec7) (br 81 (k 4 5 0x631a299534345ba63aac5d96acf) (br 53 (k 4 5 0x6eaec6ead467956b918e2e59e95) (br 46 (k 3 4 0x2644aaad4d172cf) (br 39 (k 2 2 0x15e95) (k 7 15 0xe533c4dd3463aac2accf26522958a1514b55da1e2edcb8315e364d1a68c6558bb2d4b967a54528bb4d97231c7293a5cb3d2b9f182489724e4bb578b92449b2bd2a170a9354d131cab2d52a398fa33d712ac995c89553cd157894528af4a8bb18ccf3492b398c53e8955c8cc5d8a13756a33cab5c8d1314b52bc3193255ae52a41)))))) (k 6 12 0xd121aa9224b90a393f7b62cbba48d1ad8dd344d533eaa33e1a34545928ad8c798a934719e671b2a498e67aeca495ead43f06a3))))))
(br 152
(br 92
(br 108 (k 6 10 0x79154670f65bcfcc116e478ce9f9822445fa7c60aed2b158bb0ae2c1d57643a96958871d537070b15590e434ea6d) (br 104 (k 3 5 0x12b1d4295c655946c1) (k 7 15 0x2bd454b4c10a32c50518a8292b2d48aba06da292a912ed2b574f22aa3a98a82a44799c8aba8f2b4e4a78929caedfa26c933f49911b4caed6a38c3592eb320aa360b1c7e91b132751323c91f7d127672856a10740b0aaea922caacbb60b3c264c54088a368479465dad6ba2aa9110d3a8e248ad46d1e67213257aba36ad448d94a53165add)))
(br 77
(k 6 12 0x58c345725e2c4a12656a4bd055db4ce32dc459cabf17e48942dd16346cd36c95e1e4414ea48a6448a256ac70955b946559a61cab1578af28d7e2bcab2958ed1)
(br 87 (k 7 13 0x1c69e97ec12eca29222442254955ac5ca6eb1424a8937582628ab12d6a4e54758b1c6296ad31491e485418b28aabaa2aaa555453a955514b1162c59c84143744da4b4d2432d653911234a72a31fc9cd15cad1) (br 67 (k 6 15 0x50b04d12fc95b1c304e52c5a608b539625092e51956e31dd2b6e89c912d3265075a89ba5eb31dc36a24832558e12a4490247932b5374d931c50b059e91) (br 62 (k 6 12 0xf2a49a6c126489176d91565fb44dd13244b1482ac4234cf34d822cdca6e9624a942414b1224953958a91) (br 57 (k 6 11 0xd3112c10b527cab6092a67b74a1089564d64ae0a4ab146092ad91b26e98e5b9a2344a160891514c12558a2857ea5) (br 52 (k 7 13 0x1b34d17686a6468c144fa1acf2ee2ee452cc71678d1224d95269a394a1304d18292c6e98a609a223db238d0dc08bb19f77d9a8a18f2bcf97c366aa5168e72a574f0bb828c74a8b731cf2415636329e1026b174951e4a3678251e49528cea434c54c8e543471da48916b392660a91) (br 47 (k 5 9 0x374952840e60a979324492ac53646890534692304d1374b54c8c734cc13c912255b2a5) (br 37 (k 6 11 0x34cdda4a84728b2d12c4609e45aa242ecb331d45679565ba4a3ab64142c1679a6628c59c86098a8d9c6cf4492f2c5b291) (k 8 15 0x5852b18ae341c4a8f258a943c9b25886cd852b18ee341d22410a1828ba6c8f24a8ab41d62304d920a4ab14b1bb8689cb4918a891e441a565da6463b642260a6c8c74a8f241563630bb1ecb74c92b828b36787f19ec7b3528bb4ac9f19e639c669956598e34ad07bba473e22c83176771766b0ea4de0a60d9e9116e7198e5d956599062ccab52d8f16371a2588c76c89cb3c7536499488d92c4c5254419562c47911a96c655182589ba265a2375256c899629120836e942c1364c70b14c92ac52252214672b44dd01d55a6e6391ad9314609ca6c9625a98e5d98a911b84cb44dd0c155a6e63b64c526e2ad4538d9e6c8892558e62a4482304c52923c8b54c8c5448c76ca94ab4f))))))))))
(br 92 (br 162 (k 7 12 0xbb9fcdc19c9d59887838bf344c59fa0a51d632ec8db1c59d2d9f2f13faa82cd6d3f9e99e5d97e2e25292f8533d8e4bca9629a32d13e1d5664f486d2ca3cbcb1639395f90f1d5a2628af2c4bf6a8bf52d9f23) (br 167 (br 145 (k 6 15 0x5556351d2b051abdaa5397e24d8e629a217f51435b243d2bd39d4639a2304c7346aa95a1c6397e629a2990d13167aa3a6e95a93710913f4c7498e6cf) (k 8 13 0xa5cad5741d0b1825496a31cd57eaa3491055456752e5b432a22b66898f0f2872b96d04a8aaaa090f2ee5b3f30a58c9b83ab69fa973d18e6e9a2aa89fde50b56e5739165ab859b54bf374d131e5b371665397e51976256aad74aad44af9325e60aa3ce49ccb4a8a5bcb6e8d92d4155a7a8a929ea73a1678a3d7433ef339179be9f6dca6eaf98b4deab511372dc98aad455758ca3ac72dc284c99ebb16a51ab53951e0f2f)) (k 7 14 0x2ec19cbb9fcf45da8f0752c50551c2ab6c993950eee284c5838b5414a942d3954462cf6ae10eab1ac6093a5a9cc7b2ee7e5dc9b5868f2b2726c96d58d3da886096ad516a36b74d131e5b372824de7a5dccf4fe7256ccf64e5b1b18e6893958d2b14a58932bbaf8bb2cc63151c591bb1a4c731ed9e1832b1aa5ace50f2f))) (k 8 14 0x35463a1a6acf54708952706a6d04156c12ecbf6e9aa629473950f68cb4315baaace41a3071ee5b3718ea38d196a6e9cc546298e68887a5aa8a2b696658934863c3cad2ec9edc4f24b58939512304b331cbf2ed324f693250c518aa918ab12cad115a68b665e4bc3465e50db5498a8a91e4a12c4d991843ac4851e4a13664a1a262aa479968d12c5391a25094d4e48758c8c2c66e31cb191c54344d22c94927cbb58ab23cc943149d68cb55e434c525e96d64a91e539365223451b4353d1b3231b3254b4344b191a4a96abd3745)))))))
(br 108
(br 134
(br 152
(br 92 (k 4 7 0x236594e55ba0f9d0fa588ea28d6aa2aa339) (br 137 (k 4 6 0x9917aa31625e9931b14564add25) (br 127 (k 4 11 0x9c97a63c54b56142f65ea35354323cb7) (k 7 15 0xc72acbf051aed4b4e65e51e0e56d3729672a733b2969dd4cb198e64a730b4d49cac664cbe3646ca351ca3cbe4e41ca34be46264bd31aa29a6c92ac429124a9929da46e51579dce64a9b10e2fc8734d6a2fcd317e871cd4264846e4a428ea99132c93ec7413658966995d92a508b131d6e5a4956442c536599125110620a9e4cb74795e853c1cc70f258a3ab72659223da691))))
(br 156
(k 6 13 0x6497f1d53d273fc87ae4939275191597a969108dcf4a32fc918ea4e8adc42ccdd92a5ea3ab6878dd939720998acbdfeb10654d4dd8e959375554d64e17f1d92d44bba16087cab4e5ecbdfe8da1f61)
(br 168
(k 6 11 0x1431ff3f0b99ecec9dac283a9b231598ecd5371595c93d4ee3b1b13d566360839eab4ffa693da1c9c8da6a93c4c21c9b8e91d50e2725)
(br 176
(k 5 9 0xa2c951528b2328a5daaa8dab68793b46d4351d2f4f6275905365f598aa869ea7651646ff)
(br 180
(k 5 10 0x99135455aa4ca4aa6a844753d6a86aa6e0450dc44756d24abad1456b3a92a9b812e54248ee349)
(br 184 (k 5 7 0x4f53b286a28d5acc9c9ea8a83a9b1b4544760f23) (br 188 (k 4 6 0x3552528ab68fa5cac46a93246d6359) (br 192 (br 72 (k 3 4 0x8ec959d22ad5) (br 64 (k 3 5 0x22ad54bd0717725) (k 7 15 0x44cfa5cd240723d992871ce3a4bc7d1ce26564939f51d51536354ad7f972a10e6438723e9924bd25ac9721f4692e5624112f8e92f898bb939fe5c84dab5072dd921f4b95894d496b2512925c85fa3a872365191e56c4cff11e9b2e542611362b4c94389b49d133e97249d451a47d44cff2e56271))) (br 88 (k 5 9 0x10f49d13244ff2e4454faa2973490ff44d153e9720db1b49515ace44a2a267f8d248d7389) (br 64 (k 2 3 0x1455d515) (k 6 15 0x145495152baa2a2a4d49aaaa72a5f1d535255748ea9a92d1515ac9133fcb924732474bad14b922a8e91592d67223431d3429b26b1322691bfc35742b923a5cec712a1)))))))))))
(br 126
(br 142 (k 8 15 0x50471159488489023c8b39132569a88a3334bfa0c944cd54a2a6a574a94d6aac2955bc951336e2496d22ba54ad355b683fe5643a6a93a7ebf28c83a7e9acbc5f976cda4a8431d46545399797ead09b4ed2b4d6929c99d5b4369ab55a88c25256d4e502194e51ab6d4e5222aac6a6b496141749da8db5792946a9ca52da542b908f46cfa448b3388b32dcbb528455febf34d422ecbf31d9a28d2f2ee4d8b214421286d291b94aca5eb4cd453d2332d557331) (br 138 (k 7 15 0x254b1b1aeea789528c9917e69a84b14d8a3a6cbe1764f96e58a6cd22fcc7244e64bcfa245394d50e5c52f26f4752cc4988c24890228e9acc4e2283313e91250523929314d525a48a721ca92c542cd0bf23c369f45ea54899885896e5fcc542569334fe92ff) (br 135 (k 4 7 0x66cf4b948d3927a9c9772724725) (br 131 (k 6 13 0x53a6c7b5ad3b5ca6f3113798d0539176a287323e625299b2513191cac33e621773151676b28aacc4b9516b2afaa691898cee4a17a5d99f31516831b) (br 164 (k 0 0 0x0) (k 8 15 0x2aa9ed649eced2f27aff535455042e94d276a9a6a65c28a52e67a255453945c9cc5354136aa64c9069f4d87327ec21065c9236339513312aa9e866cf68218259d54b91625ca445ca362fcd37fa6e9f1a15ca6e26cb95f9a667b9463d1e620b97fcf4fb4c53b9cc8c9ea823fd412aaabad72f4fc5f96260972639a7234ce622e53b9ccac106bf33e629c82ecb96696297cc4a0cf498a8aa0ae63067a4c5455cd6637270c1a0ad2b0872aaa44d0662a8898a6e6a3353b091306aa7294b314e64725))))))
(br 138
(br 156
(k 6 9 0x4dd1cbf1075e99e689cb2f21c1f55a47aaa2ceaac8d35a494b59d912e25e9cb5951c4ccbe62ff0d198a931d)
(br 152 (br 146 (k 4 7 0x27f55296aba6e9fb9472cbcaaaff0b) (br 131 (k 5 10 0x2ee8f372c3455655346ca38b8adcb12f4bb4885db054a4dd051d) (k 7 15 0x58c95b947fcfc5f8a352cb1488ff348a32fce63e90b4d50e2c34754d414d5938994ac12169fdfc5196243a568993f2c6d153d2babdac177832f56e3953f47546296ff23cc72baa5cdd322565de2c9960cbcc2a82b495352d556c4e24fc4fa574b54c68d144fa57d9428dd16a4495cb29138b2569ba0ec219e519a6295778b20d8221cfb5544fa574b4dd331b))) (br 172 (br 146 (k 3 3 0x282cd28313) (br 110 (k 2 3 0x12b47507) (k 6 15 0x13551d4125e32b34ff1135096a668ff99a8aa0a7e28ea698ecd516564ae3b4929a2568ea86936d28a9fa828e9f4a6a3a8da5f5511318f2b97a0e95))) (br 176 (k 6 12 0x1354ad2509f28ca931cb16a9a25ba4acd14797a365564a9991b4cd353491b58c8f354aaa4ab766d045166e4be26aa99a335455053f4dd2359e92ff) (k 7 15 0x12f19b37226226ada2a3b5537419b552ee8a55626879cb250d541d25669355162629b334fd372ff237f9078ed24535354fd234dd42929ba4df2268982335353fd13476837910799a469a9ba4d495a3ad5305072669a9234d59b4da4dc46ea4a0e599b554d41d3748d254769369)))))
(br 152
(br 146
(br 156
(k 3 7 0x91595535650b49d1d)
(br 142 (k 4 6 0x2a269b1d3f27eab2b31b) (br 114 (k 5 9 0x4ee6e9b13628c95398fa304b143c6c8dc8d27296aaa4ea191b55676c8a5f13) (br 93 (k 4 7 0x2ad452c24dc6c2b31b9da9a97a8b07) (br 100 (k 4 6 0xc134c5ec6c5996e5ecdc58b1c5ea9345) (br 170 (br 79 (k 1 1 0xab) (br 58 (k 2 3 0x16f53d23) (k 6 15 0x41cbf20e41ac27311cc6ad2a8d946097f2353c5292a508bd144935652213095b288e91a9e211825b8bc91a9e1f6ca3d17e2ad224b1224a99a591825b97e67))) (k 2 2 0x23d27)))))))
(k 6 12 0x5c99a6496b1b4bd070a12d556b725e565435f523555518da0e710c75ba5e2d35750d518da0e851fe3fe86654855948f2d65e1b4d18d868c6e0e991fe5ca365a8751f485234d1325cb39))
(br 154
(k 8 15 0x14911b26eb25fa5f2714258872d64acb52911a6a2544b1c485deb36f46caab5702395750e62ed46f22446911359b48a7d44aaa9f3346d69b08ad1aaa9ac30f4ad55a08aae0455702bad669313151a691b67a7e91b344bd42169d391b495b155569678ddafa86b24f45256d554614f49d245aabad66e229292cbc92a37130a12b64b7524a6ed6466cf6a227a27eabb5aaed519e6ed0cac99a5562649d579ec6c4899266c96825d5594be731d)
(br 156
(br 142 (br 151 (k 3 4 0x6ed4483b4491) (k 6 15 0x374d1494a79367f85cd3d5b41ca7a0edd525253450f671726ea4aa49a25d1726ea4a689ac244d1b694f6ea4b5918e16b7d5c8d15068a545416a9437fafc5591a5a8b92fa48e8a71b8aa2495a33d)) (k 4 8 0x5f9665b977072cf23166abc2d27))
(br 142
(br 160
(br 146 (k 6 10 0x16e3557e5da8433d766396ecd0d3599a26696e5da945f9765396ec909ede4a150d6753f0a68a92ad) (k 7 15 0x4cd270dd5deea69975a8ab450d5b3467a95a7eb715956c529ba67ab7579e93b55d3d89c6c324d18d975146b50bae55c93b48e8b07143ae8b2245524ad232576d18db6937855c88126c115852a4ea48902a115d3358520542cc9945f9645b9025c8da7d2265fab6aa5ad2750d57a482d5665f95a8915a5f9f42cae67ad5))
(br 164 (br 104 (k 4 5 0x1ba5bcbc5bc945cadf07) (br 184 (k 4 6 0x3568ab7c1ca8a569fa4f430acd165757) (k 8 15 0x2d5aa8917e669772537442e8a7f89949497afaaca77a1c6895d5d07382b487325bb9254bd366e81bd77c0b54b91bb6f286ffd889da566ed0d2328abeadf0728a729bb2f28ab4a1f25c8a84928b5554b1e44e51434bf2255523d0d15427107f9bcbe90c592ce89ddc3d9929b50a7a6e86498e872955a1aa515c989494ad374928e4990a5569aa929448209b5f9565da84594f4dd2e50220e91ab69b2465156592ddc3264a5ce34e351))) (br 180 (k 5 8 0x20f55224dd4953d1453959992a7a2aa9eb557210a2a952592849edc55b51) (br 184 (k 6 9 0x1454ccaadb4d137468cf424ea32cebca7aada19232ab3d8d9231733d838baacf552cf6d2cead4f5ab51) (br 168 (k 7 15 0x674388926a8d510264eb4451655d1aa668daa950d542ce97b1ab96a8ae8ab55ba90b6d17d5beaa557322265fd5552294bb8c4297325914264aa6daad0a55151b32865568f250d07aa8a12aa3d1e6f22b45db6b445191e2a55a8d8bf3260edd0bf33459af2c7408b22fda25e47125e669645fb47320a123c8559956872449b72c945d94a5c8a53964a144dd6655a15b5514add1e5a33d) (k 5 10 0x1552aa2aad5c8db489374395a1a2c946e8a2e1497b964b814f45f92f41d7227ed3a64632ad6ed1))))))
(br 137 (k 7 13 0x5a68a3eb95554ac649454cdcaaaa573b13372a565145e962688b160b94afa9f554ae7687d642ab599dd4c5560e6e989654adb496b5552ba292bc5aa75130a4aa926894523751aa8cd1222a8d2b699aa2a938d649515142fed72795860aac59b5455d4e1f41) (br 147 (k 5 10 0x282b128243cf45057658b3433e56aaad255543a6d64acd4c5669a43b0621c9b9e99b0f4ed2f) (k 7 15 0x97a97552ed2b5fd6921691d2559199acaeabd8839baa6d66c2b7941586d2a29a61765bc1c73224dd8da465552b0b156a5eaaa57415a54a60559247452ecaa97695a96933b2169190e48eee4ad072ed0ba7850992aad3495aaa649770754d2f1130b43eb213faa99295c6c95c8c9fc3e8217e63c8cbb43e92cd))))))))))
(br 104
(br 130
(br 146 (k 6 12 0x2d30f066c3ed2794b4ad4ac183695d52d87d655510f5c555b4a5a5c59a43d71334f21323ca47124b4a5a4e9ea8696c3eb35125aac860da5592d2ccab2cdaacc4878ea9595b49) (br 135 (k 4 10 0x60ab651d054996a5693d0d57) (k 7 15 0x2932f29aa38fb22c9b58e5e9dd041837120ed25352f5970251ea2a28b92a6aba7ab09592969ac12152f72cc4a6982306625e44c9136129755312bcac3371634caf33197c5429ae52de26978c12dd154bd22a3cb4a48b7304ad89cac60a8a4bd4656c9c524ad55e570b)))
(br 138
(br 156 (k 7 13 0x49497947504ab54c97a5779554fba7b0c2c4bf4952351d5f4529699a9e52d4f5565e8d843d9d552fe4aff17e2dcb197899a0f4b31ea34be8e28eb5d2cb185cc41568da8c6b136b733ece48d075f94f2dd312fe5f1d) (br 152 (k 7 14 0x2e2b2e9461522a39078ed049292563a66519711f7652cb7d1e44becb55c4a648e9634768228a5a17a5d09120e8297a162822ea452f51b0485514f23fca7c7533792162bcd342ec6596aa236a7d05654bdca41d2fa3da483a4b49) (k 8 15 0x5155728d0f14d42e569195f6e4cf0b27910e67a84dd2c65e5365aa90afa79257fa264fd2d2ab478ea647fa162274d42e569fa8a51485cae6e2274d42e5a55e3a1fe66d3646285455548f3fd0b92d2444ca3d3c72cdd55978a7cbe463fd135150f92913968a6a0f3349489cb6936926e968969bab4e8433d424765a69145aa9bb892c55210b51d9b4f28f1328eff25b1d4c8899fe66ccd3749489cad2d2474547693610cdb09bac2847c3ce59290f34ccd51ce558c97a3a91a6f793c84bec658f129114f92af291a66c4ac70f2274747512aa89bb3497d3d1d26e55bfc51e668ea3697c4d5214247aab2528f2d4dc555ff334769341)))
(br 142
(br 152
(k 7 15 0xaa8943d2ca5264a2aa50a64b9a8b3455184295329284ca4b51669b42aa468a250a65795259b81125a89e455450b35323cd744ca0e6c6361470712a62d0ec32d25e2bd8a3a8bf48e4b3916e7fa5e8d90746c4f58d204952ea9f4148f12324a7ab32d1a753d725099341b094f5052392896ae48d31672e5)
(br 156
(br 158 (br 114 (k 2 2 0x6457d) (k 6 15 0xdd4fd450568eadd372c8d6d3fbaa8ad559491c94c51ba4918a550ba9e772c8a7e2a5ba6128ab2a4a6d)) (br 151 (k 3 4 0x375234fd07) (br 95 (k 4 9 0xab33c99315251465f52d4e99262972d541cb7) (br 81 (k 6 13 0x18e559235799e5bb5456d613edab750cb6509b5c99e5bb945bc947da0ea4a4b9f12333cb76a84eb56ea2464dae4cf2ddca92e44355615d54539686cea9e929f759) (br 186 (k 4 8 0x2674fb391e2b499a18e583a4a87) (br 67 (k 5 15 0x24b433eca7a6615e4b936b9184fb274c733daab2a4a30dcb6724aca8ab33daa699cb91) (k 4 7 0x50d4f41cb6b15451ca6ee7525)))))))
(br 160
(k 7 13 0x49c5c8d267912a3125aca8ac72b35d34c9e96d1bb3dba8ea48d3dd28bddd53d59cbfaa859528b0a0e871e4bfa2aa412263953436a8a1b5636c2a8a236a1b0aa91e6ea664898e215edd195224ab544add545b0cb45adaabaac2294cfa1895d64bf28d23838a34f4cf3263692b944fca58d95b4fd6ecd)
(br 172 (k 7 14 0x4bd6f49d3f0e2b0d158d0d55868aa920eada7ecd1326ad745560e97cb46294a72895baa8a56d075df2212fceb52bcb545e5aa2a94b75595454b5ba1a5574f24e9cad55946e8aa529cb75b68e59e97741e4b51) (br 176 (k 7 13 0x4caab995e44b5555cb33b90ca50e243957296af25e59a35684335326918950a5aaa869594a16e57d4b742a924667a0e96922728cf41d2d1ab240c3754b43d2b44d1154515552dd1aa3aa4aa2945594c554aba1aa9d614c5968a34bd3d7284b68ab2a4b0748d9b49) (br 184 (k 6 10 0x666aa6eaf29ea64a1a0e296364f4a36aaa46eaaab6a7ab90dd2a9134f68a4953ac685bafca3645134f5ca49471c1d9a41cb720e93a56c1b565b49) (br 188 (k 7 14 0x354452944f6faaaaa4da93a52b0aaaa8a62cb45f96e519369eb949798983b344c9aa37a36aa499508a9694b90ab2219e83b2375694135a53696d4e922d53142b4cd1b435124d3453c838b34668542e59a35aa8728bbb112faa98ad518aca9ca1ce765a51491274728d42bdaa72a8a6d64889a4431cb9325aa22a8a52aa5bb51) (br 192 (k 6 11 0x4f4dd13d4cb4234aa44bd75aa9559e9ba264255533d3ce24274e5c8975aaadac91920e6919e4c9a289eb54c55544f6f639a4745548adae8b7147771478d26dca41cafa7725669072dcd54be5b49) (br 196 (k 7 11 0xa2936e528aa928a63b358d286b3a2626e5e66d744cd2fc8a4a9e97d2645915a57b2483a92b94e891a0f253c897a67913226e99325555220c7314bfaa8f250a6491a0eb9668ba97e66a5eb3d554906d3caaa255496ecf55351) (br 200 (k 6 12 0x95968ad244e5329ba9919a3c95a6968481099de925528996ee645696e5f95e6990733dcac914a6a8799289b72b1a4bd072b6ba1925ca768a2fb4351d834be5a4959b49) (k 7 15 0x13d374baacaa2b322fdba2eb55d08d21a6da3767aa9051a5a48a64cd0da529a5a120599aa869b68cd394dd9eae44bca7a8abddd6aa3964a4ecdd33edac9136c6872cbcb741f3a50c7198e4d9bb2f0de6ec1d321b49786a9d2a2aad158d57428eee37936e52865565f2d6a8a8b34a8b964a37451a274525e89a7489d755b49)))))))))))
(br 152
(k 8 15 0x147051d84b95160ea68629cb6741e7323276a18aca8b635355529a91b94c94e6ce29ae558d5532451e36de394a6a54cd9bc6c4f636a3a72a1c9cb3ade5169ab28c6a674d596b2a98c94ad27a0c4cb4923596ce89912c4ab228a96c8d3b42c28ccd4bda948a644ca8b892cb59526aa3a8a7a664eccf3493b4bd13691fe5460e2dcb18dd64a6d25ca033d465fd4ecea5a6f235653b0c1a7836d65ff0b9c899889a14b7a28a2c4d2748abc58b1c2c51b42a0e5bb959325)
(br 156
(k 6 11 0x46d0743d2330c97a7a4be3687c9c3161f4f169556162bd594cd0b14b57a4676282af4f68a15e51c1cc528b236193d2ab2342dfe4ee4f25)
(br 160
(br 150 (k 7 15 0x1aab0a37135152349c8da4e91a0f634942c71b4ee4e92a9e9fa462a60f2b10aa29aa9298e69b243354549d2f8d91b4960ee551c42aea585aa5651359c2970a429ab9d5d60e2ad3b4ac71d6e86156339365be2d7b4ac8f50e4b0f10f59d3f9dab30b) (br 100 (k 4 8 0x16714b44d5349d5e63a4421542aaa86e5) (br 68 (k 5 8 0x9398628cb723d9a428c349d13335230f2b2c699b2b) (br 164 (k 4 9 0x15a50c8f5a54aac942c10c349dcaac9e4cd) (k 6 15 0x23d4343b1e85c3c48a8621582ad186a1b9419f2342d4346dca23d43879a405ea459987b05073c82f58279b4aea2d2bba0f0f2ca8a668a1b04cf41dca166ab59)))))
(br 158 (k 5 8 0x46ca7aa7434bd490b6a8ae543ed243eb221e85b1472a1e6b1cb9d59e9325) (br 162 (k 7 14 0xb0a9b6929a6a872556e2a91aab0ae444d238d9aac9524aa8f28782769aa999f134bcc73950f48d9221eaaa74cd4b495a1e7908d2b52d438e2691234ea5a5ba1ec9a4c9452575584d54962693a3687acb59) (br 164 (k 6 10 0x5c55543c44f038d1fe64a17515a45892342c3c99285e54aa24ed53fc8f3490743eb2e522648dca87b3419295d3e46938e54acc94be262874787a172d) (k 7 15 0x41cd5534a7cbc335439dab295c6ca1c9c83a865ba363269a46eb2a98e597c4c18b139da8e44ca3a1c3cacc2c33e9eafaa689a4e7f8ff85a9a3fcaa9ca95b351349d3244c49d32e527449eaa5a5cacdc48ad43d2b3c8ff29a89a5e85a0f2b22630616e543eb21ca554b472d64728f2692459325))))))))))
(br 100
(br 152
(br 134 (k 6 12 0x4e44e56eb4c942545cc6c60d6992a9b2f2fd1d5bb941365c9624f94e91136bb24a8e96eaf72c1c2bd134756eb523a1231b2dd2fae8408e295c6897a96b50aac6c967299) (br 142 (k 7 13 0xe54e45398e69867a7d765784a9c64dad49f284af42c6c1728d94e952159a5751b50d6a5455996a4a18abf5667299132334b52d2cfaae5aa06c21733b4ace616ab9be8cf1cede2eccf8d8bb25cb571c1c335392d462209424885cb34e316a639c72f44cbf9db2ab7) (br 146 (k 8 15 0xcd4e44e497395024b5397f9399b8a5abc9734e8a2fcbd4bcb163a14a99fe9b89763b04ac92a2c55952c95336c219a96a729116c7f31d122dcc719a6eaec66abcb14d9415353571c6c7193b50d4b488224915392e5993ec1264b61836929b51396ae2aeff999415352f34ce5a2c4ca8a722ecb1489592c442afd5e2d2a2af4634ecb4b1aa89229916253d9d4f6685b1629131d830b1395445b2a27f55c9da6f335f56f408a8cdd393293b39872a6c972bd8d54539306a6284e52546095e67976911364993e6796c9c92e729fd578d8204bd48b045d97a5893e67b35c707) (k 7 13 0x48d271766395e2d4c52252b4c862abcbb3389c9223cad4e226c71b1caf19abb42c6caa8a72cdca1c6a72cd6ac104dd834da569552c44ade95b36365f8a6a87675de26b72761365b99e719773b8da5646eb246d33a694b5bd1b91a8f07))))
(br 156
(br 142 (br 151 (k 5 7 0x4346ea464ee0e4ed0748d0361161839f68690dc0a447298a18b933769e38e0f51) (k 7 15 0x33cc537525685815449910786adaa89ba928839674353d3f48d332c2a8b02992a286923b9125488a1de533a0cec83b3ece5b52508554a6add436ea8720e41d23b086aae4dd316a22a4e22a53b33e82bf)) (k 7 15 0x10725f1b49d0b43c16260cef2a28260ceeda26b3b21cb1488afac8b0a8258abc58a468a4ed4518ea2c8d862927d2cd4359c6093391afc166b12fe166ed65fe2c4bf93c94488638924e9233b4dd45bca165056742c59d5f4dab25ca173b0f69bd16368786395ab12fe4e1332797c34515250b192bfca5cee4693a925661efd))
(br 168
(k 8 14 0x354e3a785fabe8a4ad1b57d71535fe938af38c71b062629c9b246a6861a44fd6099ea119e9566891e550b4bcff2a697c4d271fb4533693251073f4b92b6aab68cbb06a12b459a0f5f33e4a1aaa96e843ad64fcdd9d93f374e3af99f2f25fad0a12e53a368f24bd522a4bf72e0c1ca8769c4dd7ccf97a47671cb1304eb5455aab3a328a12764acda4c74a1838a44bd928b222666c952a1ab795c83960e7e9aab92a47130525316932d)
(br 172
(k 7 15 0x1e427e662da1ec11fe43d8375107bab3545152316c222693a4a85a255524a639f4dd60cb449daa5ba8a838e592c34fd0fd3095d514a950c74a49ba0bd355832d5d555216e52d267b35459294937472c966a24a394a983d7c2e4b52cc6f2a5aa2d2c2afa36a1a4a83a1c9296acf8e91b44d1d28b2586887a3b25555fb41)
(br 176
(br 160 (k 7 14 0x6aa45451aa5bae5491695798e698915165a3fcc37282ce5a915b58213e2255e58a1443d42c1354b766c948986aae4953765b3551c1352f5424db34932fe4a4965afd20e91a66a188b153754a856ad49da5696aa6263f4e52a57e2367e8b7b4a245f1aa8dc8d9a494fd2b59f1d16a11352cb18da3a5bd15521fe61a8aa4c951b475cb0d) (br 134 (k 3 5 0x4bd3f1ab234d525) (k 6 15 0xbf16ecd0cd6a95b2328a186bb2f172183b51d4e55d5451a89ac29ba62cb4969aa56983350509847d8d54d54369668b72b68a969455d4e54b53a3ec44cfb2ae5450a1ecd60c9419ecd2fe3afd)))
(br 180
(br 160 (br 134 (k 4 12 0x6a9cb2f55d3750d072dd1b475350957295b25) (br 126 (k 4 8 0x182668825e935394bd509132521f49) (k 6 15 0x1bab6b554941d1b0aa4f94248ada35450b04b7668a16a4415e4793368a12f334fa46d0a5ea85a9105491648da55cb2511b89a4e72867b363b350ff53545224591064a374a9a4830b55732d))) (br 142 (k 3 4 0x3f4cd0d572952a1) (br 134 (k 1 1 0xa1) (k 6 15 0x4695a154253e84d4fa6e95ad8e56ea1577f98e7d4d77a2c4c16686a9fecd18542a28d51aab1515ca7ec947e95b2ed0b375832d))))
(br 184 (k 7 14 0x1bb455895749d7e2369fa4eabe34fd19f45668cd3062627eccb3466e26ea65483a463cb344ed2766ec43549d19bb1c6b94fd1fb45a4c943354592824de572354fd41c92d04669bac1a4cb47296aa0abb0d) (br 160 (br 134 (k 5 9 0xad1d4b712f56ad5252442dccf41e4a41d4591a3a8db94516468da3b5d) (br 150 (k 6 11 0x4bd1b41c30cffbcafaba8a1b36caa9acf25059e04cd475124d4e53e9ba54d245e60e97a366a9bab9) (br 126 (k 4 9 0xa2aa6a594b8da9249e1e83c948397e4959b1d) (k 7 15 0xacdd438f73b0dd43d7ed6aba86d51bb1b1cb071ca8997e668c6b711d72a9220ee5248aa142e5cc82fc812c68ad4a3ae53084a97ae53c88129697962e5488a69ec891aa53c8c5d98e5f94ecf66893aae87b94c72da63dd58325113ba92730dca33456b3e3b35)))) (k 7 14 0x72c7492a8a6ab35350cd19a618e93b5366afd1b172a8b0d1455d487a8acd3f64a86e64a2a3a7eaa43554d919452864e33456a863a2d4e53366a19a5fc75277e86ec1cfd96e040e366ccd3f49d571cb0f31cbcb7244f2a65762d490f66dd4fd928cab822e9856770266a247d18687a4edd96b043c9525a95a8396e0c23c982cd39466d164ab1)))))))))
(br 152
(br 92
(br 134
(k 4 6 0x1894e54b2725ab1c4e536a797edd16acf)
(br 130
(k 4 7 0x157395823954597860b356f1325f27)
(br 126 (br 147 (k 4 10 0x4d4ff28e499226798a61a72639cb23) (br 141 (k 5 10 0x1712f66a5563a91a76cd2765eb945a9564b9824ed76cf1438ea56c7) (k 7 15 0x26c934f922cd30c60b3c9cb1c24c9f16a4aa1cb74ec62a659a5c4995f8a8aed9e619514e4a8d0d5751cb19772f15ea8a5f3b63c746289cb1ce591cb42d74f4bd47639ca2aaa3aae99aa29fb34c530ce58ecac3159a5f99e6184d97ecd33cc391a5707))) (br 142 (br 114 (k 4 9 0x2ad611c5394bcb710e5d93e5796ecd2fcc3) (br 156 (k 3 5 0x18663ad4639d4c5) (br 150 (k 5 6 0x44ccd276a09ff1b0796397e61adc2d4c5668cd6798707) (k 6 15 0x4a942c8afaa0a6a525654d6a254732cd19ba5135669ba619b426b0718a9acbd9b691e414695194c5554628ea99668da3cd748da5e8391b41ca3b489f95e9928ebab5)))) (k 6 15 0xaa98b2344ce51632ed2b6392b5e9ca718992bd9a4ed236299f1b14131e36a3986bfa26b70ff54d4b5063693a27431599d95527a2ad94cf394c5918a3b1e1739187314b333cc391a2707)))))
(br 80
(br 96 (br 130 (k 4 8 0x22a93a4b591ca6919e896246698a99) (br 126 (k 4 8 0x2f245532b4a92cd3948da56929498ab4cc3) (k 6 15 0x91122c0dc4a4d54bb15e4899a1771b2ad9ee51465aaae33cc33746ee3483d5c67ccca317a43ad46795649ac847a8ecf34cd217acd34d1228d3228e7f9bb574969315))) (k 6 15 0x8f419ca9593e4d92671899215053f57651b34bf24a46d2b494b4a57157ea1ad3093aed2b66b0cdd))
(br 76 (k 8 15 0x11b4e5571fe55a5691a36fd244b50ff2bd2a59b1c63b8c57afc3eb148d8927198e4789f4498acd15e4896a62b7448a722fc836399e4550b15658a3c6399abf22a968a694b1b48d157ea9c4558e89accfa29ccd38c49e723aa5641b1ccf4490b44cb51574ae8e8da5e85c542bc91a44bfb8875aaa73251132c84e75b254ad0b3689140c15ba6244e64693a267edc4c4eb444d4d5664a82e65851fb4924693a9289d758ac1) (br 72 (br 96 (br 156 (k 5 12 0x5653f8dced2b49d47083d2e5a518ce58c8d0b1c651dba67c545ecbc4b54392a5693a1705) (k 7 15 0xfd123b0a367ecb444e5b4324a29ce32c4fa50591185429ca8aa4b2d2d51231240962679e58a6e8d3790792d4ddbce641c51e0f239a3cfa164191ca0cc94698c3679f54e59897ac31549d254b5ba6288f29cdd2ccc51c88f24aa72cc6791a7d25add314922768299ec522a96b74d246d134950b19b1544d64588e54d4f2085336e272c95124941e64b7133d8a1e5ba18a92a24593752742e0b69)) (k 6 9 0x93abcb31123cb945ba4a2cd464e48942b1c63946839fac311b38cc744892a3c5d3f4f2cd24a9c9fad313912546dd)) (br 68 (k 7 15 0x8b72abcb51c629cb7b193729ce3a39ca95b34578fa52afc66b0c9ca5633506c71399292b1fe63c8d1b7eb4c8a9564b98e1468a92e7fb1d0534ccf30e724550b49d23a385592f1348d2711e5894ecd2cc25b133f51b55b15ca30ca72c49795847aa69ba36cd1a4ff0cd62abd3ec1) (br 64 (k 6 12 0x304411650d254628b2518fa6e87d1065d9ca2ec9f3946333cd2c560a3b690aac952d25e96a5662a4efd60d2420aaf1f58a4d9a630d8339) (br 60 (k 6 12 0x19a639c6214c74197e711164291a5f8af2ad1e7d11a2bca74296add1565396a53d2352b1426c92b8c656687ea9c9b6997e2fd8e8692b187393958a30426cce4193e8f6eac495) (k 8 15 0x1072dcfd08997ea53e9626e96ac120e92a9a3e90b10e8d1d4469f485b14dd2d4b160d246e95d39482629151b52748d251f4b2374d331462a14629ba4958ce4429165a8854e4a3638c771885699ba2ec75394b1215390a5639a6679f4538455254ac50a725c9f4291a5a962dd609a431ce32fd995296a4950d5890708f2fcc520c5665a5a8244b90ec481229528fa19b716e58946962c1a484ed4a5a962c116a294b52358359348ff30c3fda63e98a41d864dac67271))))))))
(br 96
(br 164 (br 126 (k 3 4 0x1254b499c5507) (br 138 (k 6 10 0x61d3ca512561d645554751976a99caff18669a6a96c4c4f9421f4a11e48992b34928bf59c2dcfab3aab4b7fac61f6b152d8739) (k 7 15 0x87a16b9172ac8cd11559ba9aa892eac2a4edd1867fab25d54a2247d6692d6649de3431d4adeab244dd487976cd394e28584495e4fb355900887b1a43ed272a1d4d226b342cab252267fa4e34955ac99a43d2349cdd42e5b35069c9cff91a1e85854d3331d5f3b216baaceff49e4b39))) (br 156 (k 8 14 0x3fc7fa771b11b9d986a7c1c5198a9e93daca770f27b0b141879354dd86a9a3685a4654c913550b4ccc720ec39d86e95b1b564a72ece34cc2fd8f0b7f862aa3592b30f2fd3d93c941573d50e4e629a627ac79685eae29ad64acb325fea47fac255e04939fed33142679b4b5221e499acb1ccf92a17051356e8c8b52c0aeeb6b7561618c0adac3aa8c342e4a704fb554c3ac89bb746ed85550bbb397eacc95ff15) (br 92 (br 150 (k 6 15 0x19ebbd0c2acb348daa61c1c95c6d2f09a2a5716aaca82a6a7299a5a854a0a5aa6b0f2ef3a3555d39535564cb6113e63a0e6199f85236566c2354b263a973d2c64fa565da8edd) (k 3 6 0x5592b6e99b1331d0b)) (br 146 (k 7 15 0x10f39431d5a7294229aa5cac9f2b4bb19a4fa470f19a56b96f279332167415d1336d2cca456db89714f8cd30c699c7130d5558f645c9e1e4ecff49e56895542c98e26a59879155d6aa165ca6c57731d070a123a9f0f27cbb394f24b5995d4c72a6b098e7199a335276ac3d1359) (k 7 13 0x30ccdbcb1249d1bb4ab22bd133d153552843fd3d5855389a170519a48935ac95a123791f4a9565ba374a50bb97a3759186adaac546689395e6199a89aa48914a72da4529cb593e84bd22891f4a9217596e8b4952acb76c32d)))))
(br 130 (k 5 10 0xad93b6be5ab4966c730cdd0dd394cf93c344ad8e869ca5fa670b) (br 126 (k 6 14 0x4ec354c331d0e1376731cc35197e27f4997c746acad271c695c1c5a95949cb152d3d48d2b6a9c65d97a629870f) (br 134 (k 6 13 0x1515050b19e5d9373b1aa4c97151902354e55897e9ec9c48a7aa3962a0cbc729461d57d695353149d396a2408c54bd2228a72d6463a8c40afe831d1629e8d52ecdd30d3d3163b0f) (k 7 15 0x27a95bfc7dc9d3b2a6ac8c72ece5355fe9dc6d071469eab29dc3cacac65d97a5fa7662c2c578868d9feab9527293a152dd13a54b3ce5152b8b14e231d3d4bcbb2fcc3315021499a8ca25c616a98a791aa62acaa90ca9d1aa5f986e5a884ca0e619793edaa870d5596ce83986a31aa26e0e7dcbd221ba67d0c564bf6a8a3152bf56d3d07a0c74b1)))))))))))))
  · exact (br 133
(br 159
(br 102
(k 7 13 0x9915319242354a7c1e32952624aa2431c914748155d4d518c73fd6e2bcc723a4755ea38d8db83b444992e50c8ac7491519b65d91d8388e992af24cb0a32bb8da842bc975356e1231947d1b1aa5bc75460ea14d22a32ddb67d976b9)
(br 92
(br 136 (k 5 8 0x2a495a5d4b2ec2fcdb8ea9652e6253571acce48fa628ea8b1b) (br 134 (k 5 8 0x2731d4c51f48c5798e5b8a649a4621d9f2bd471b) (br 140 (br 109 (k 3 6 0x1763fa63394cd1b) (br 95 (k 2 2 0x4e4bb) (k 5 15 0x9ca0e4e58348d33a7ac64b5837fb3e98a8cbb6ac8d15631d665dd9cb1))) (k 5 9 0x5652b48d3b11ba88a9185a2b4868cb4ada491ba08a09a2db5646dd26731d107354974e63b31))))
(br 127 (k 6 12 0x2bc971624cd2357a2c8324c1acad60886a3aad63a8c498d190a9628546b70a1a56c72d4b7569432d52a509a228d4360aac4858283962a594623695ac4a352d5a22a8ca57074845ac6d2abb) (br 142 (k 7 15 0x57b1cb72ecd12c6a795f258be3495e2654a57c992acba31cb5324d75915659851a96c62ee9e2fa77671ba3551b508ab688d157c845db06319a2db1555195e5595a3ba0e2cc77464a8a8288ab58e4e5a287132356c64ce9e13a34533392b48c95b1115a50a2ad541d5e4e5339d850dc46357d3b258bb31c6aa0eaf2acbe15e7518d832653b3483f9171109d9c94242a2ad541d0ebf) (br 87 (br 157 (k 4 7 0x1822fd4f6a96f21243192671b) (k 7 15 0x13936ca5cd54360d234cc5092a8ca1a68c849c99299888a37552ecc9c183562ab320e9ca8d431a32d46e9646db6267474e6433109cc5662869414c6428ddb452d4190a6624cdb9194312a88b550d31e636314190aa699a6e1f48946c5da542acd58aa42a13466359121555374cca1cc5234351b41d424455b45)) (k 7 14 0x4452d3741b65b966911b859a444a97f632a94b5643057aa52585592f154cd21a788cacc486caa7912a52f8d129e5aa94d2434c7354b2a9e44a94fa107464bd59a45554e4bf43cc407f41aacc72cd4b3b))))))
(br 141
(br 93
(br 161 (k 6 11 0xd706bcc4b9c29826e9942952a6e8dd908b988a1b610a5244b998ad2a69314a9615cdae772b49da724ed3120c852b4dd8e9316149dd9d6120d553765b07) (br 155 (k 6 14 0x159334db3042630d4e56235d2a1dd9a6da0ca59b61ae9536d066319a6df0c329564091db9e8c66e4c5c9ae57ccc5ad671bd3619a9b29895336e62be6693) (k 8 15 0x276a5136af22a5054acd47441a66d70328e69cd85061d9674ed5fc5852d2a6e973612995357d4b3b8a306d294ddb789fb38a361d67afd4c59ec6264b1a99672c56f3b4dcc49c84fa736114b2c532338b152d6e54d5f51a6cafa967798d5452e620a3a592699cc44ad8420d2a3ed54dd96a724ed3159d1792a3b072ce6b857cb14d95f3159c9894aff14a6eb5ea620ecd26affab82de0ea694acd59c399e452a62a6c84b19dc64b19460a34d9ae5c8ddb7a2f311ba8acd539a98989bb632e6831bb539daaf0d)))
(br 109
(br 91 (k 5 8 0x4c4ad2bc51ae457aeeac841dbd6755ec65cb351d) (k 7 15 0x55cc6919ec9ca3a730ad338af318e6378fe15b431ccee1cca6a3246398b1a728eae4ad51a1c6692219c7f21d7a60a8a56a3a830919ad5e8b1722e5824c4b95ea3c50d0e39844ae4b53355e9307324c431fc298e6a32bd725a94d1d466a65a22e5829f))
(br 85 (k 7 14 0x17315e6391f5b15e63a6c6b843e1c7fa3a7f13c8618c95638b923c9557d0c0ffa5a436f17a6093cc7a194c0ea4f982af35cc629d4c4446896a60d648a94b753c8608f6b935ca1438bd4a8b7aae8fadcc1909cc638af31d0e4a93158a42930af6091f4dd675ba0c5c8371064fa2eaf1cc872944fae66257c832629cd0dfe24ad12b63aa3) (br 107 (k 6 12 0x3d906af2d4ad34448563418431cd7320e66b719a4651f55c98886449bb5331937079254af989bb53398671fda35cc61d9a5492a254b1338ff532bc42933374183fd9e469b) (br 99 (k 7 14 0x2629bacf3348caf8b9336c657d1f2589923a56d9c23e86add7d0e50c529126b55d5e23ab9375192b5fea30af1dc47519ec59539a9866952312250d03466353afab68fa9a8a8f73951a469b1321364aabcb12e6be334955654d9bace24331465fe93) (br 81 (k 7 14 0x39a72bd22cd14d88aa0c9127d4b311426ebfc4e63244a4a266b3a0c6568b348388299ae44cc744491e12abd2e4cd1252e50d4d91247ce4ea334d12dcc10a568ac53922f351fe83abe9b4185c9ab313fd4548889089294d69520d3e22b453fd5a262a2ddd352aeafa6e3aaf) (br 77 (br 67 (k 0 0 0x0) (k 7 15 0x19a3cd4c30a2c23ec3b3479a999d370b9a0f5347d574dd9a58e9658d57908d67326e338ea4c8e6930cd2633bb7a9652ebeab8d50fc86a4a9da5a992b48fa9ae63d9834dd4d1fe9ba6483b1e9b99c66a427b2b6462f466b551119a90a6eb72b47b418992e6b723c91efce62df5b41d5f0996692a90dad26af)) (k 6 10 0xc1224b52b495344508f64cb3423cddb98d61ae665bd5959ccd4cc33cdd06b719a3a93219a58b4466962b9254ad57a4c39883224ad5783aadd269f))))))))
(br 153
(br 142
(k 6 10 0x91d45214c45c4994ed6f572466eb0a546d260d5fac95198c949ba9e91a2a5655d53d5198ce490925598ff4dc5f97659972c724a59216622ed5150531485bb43)
(br 140
(k 7 15 0xa7972aacc459a623a866dc4bdab8485665dd5e76b72b42aa9aa92a3c4ca52e54f598cd8aa460952c55e43a2652973614e662d52be668b12dcad23dae14b8533569376761ba9d0af5e96e8f14a5b99a8aad2d589c94899625e9132c56e17a689ab135797e25b135c8af24e9e1ccaf22cb72fe76172a36686e962b94dd7707)
(br 144
(br 106 (k 6 12 0x14f33906649ca95a847d28e649ca95a54aca9a9da9e5299a6494f33672959cb2526252d2b5097f49) (k 7 15 0x49539304246cd518a13756e295829d15e13e5bb6cb32be622cca32de262de2dace45addae8f166528c9234950a32ccbba3a56a559e624399ac7053ca3454728bb59296c2a11f4a6ad73123cd160852582c9a9aa135c95346ae132b296aa7cc672ff))
(br 138
(br 152 (k 7 14 0xb3ab3476a59b2ed634aca392295b54598a32fcb3654bda388f4f8b0abeaa24cd52fec6958b351577070c2a9eb3d7c59a38bed1cea345b76a5221cd3e31d76cd9af251162d4bd36d5e524bd5f91e67d4b689af39) (br 156 (k 5 7 0xd50bdaa9a2ff0aaabd5b4516243b5c554fb689aecd) (br 160 (k 5 8 0xb8d86269bb04a2d345c54d7f8b0dc54d2f4dda2ab307) (k 7 15 0x1aea2c94dd29b5505dc1cd5535fea294b4d6266bd243356d83883bfd4544cd7a487fa8a89d25825269a6adc46e90753692929ab6929652dfe5cd4b4b5698992ba29ae11e2fcb73754d31eaaff514a50b336cb7608875fc4c6aa4a5bb34d745eb361))))
(br 152 (k 7 15 0x14a5ab04b0a8e95b54a593e64ac6a3a2e5da5707257432b25f9b68990a0b258abcbf41828b5241abc8744cea345996dda959d22247361cd3e4dd4531d9b5d866a26955259216bc2afa5bacf375148f6b8bd344c15458f5267325) (br 156 (k 4 7 0x2b553524a3a0eabcecb4a0f4f33459a46d7) (br 154 (k 4 6 0xc150cd50aaced4daca9325) (br 160 (k 3 6 0x122a49926bc4d2b) (k 7 15 0xc127644d5f48d3baad445b982a1b7489a76d114757e9e54d6b61d4759c9753dae57d5753d675acc2acf47898b78e6a592e5d99253eaaaf12a4ada2cd0e6a5873b792e2dd1f1306ea666e4e95a47b5eb3252c2a8aaa3e8aad7d234ad5317aafd1d4d3949590e35dcaccd664b4525657a46a29ae566265143954b5555f3b29e8712bb0962396971315a47b5e4b49)))))))))
(br 138
(br 99
(br 145 (k 3 5 0x296af272ff3351d) (br 149 (k 2 2 0x4c51d) (k 6 15 0x494a3ab6aaa7233977312b2baace12d9c98331a5d4c3ff162725dcc6964e726adaf661d4ba9e8c2ee6290e0d730c12bca3aaa304b19c9774b98acd1d24c2d74b98a3b37)))
(br 93
(k 7 14 0x9699b5754c4d6e6b5946a9860cd42661a55a23314b6c64b498a92b3ae763c98b317e6dd8f0e4952dbdd1c58d4f51c7dd5e8a35d3147556a9cac33a0e5b8cd36d832cd53abcdc3ec9adcce60a6b596f313fccda990d2ac96bfca53354621b3135d674b)
(br 87
(br 177
(k 7 15 0x86ce632a2a3a56521989754366a4665a435b621a98a8d075fd1c98a429a886a8cbf2ae8f4f1074d982b98fb2623f8e69b15643d6d4628c98a2f0731d2c3557f57c2668ea5c1e62968d59ac4c569614e5826aa2323)
(br 171
(k 5 10 0x1822aea67328aa9b068ea2ea7a8cb3166930aad164a8ea5b13)
(br 195
(k 6 14 0x17549626a9ad63396f4728f5f56d4f0e645b26b5c8d17159a9a465cda348d830e592c4cf64c511c9923b59394b60e15b1360d6f4b)
(br 201
(k 6 12 0xb31314d537c5ae7470c198a6b1345d5b1756ecb3a3d4d231312acff518e6b99ae4d46097e6acc498db55935d6620eaa9af314b53589a474b)
(br 207 (k 5 11 0x135599af1757d5b48d370a39c93e56913728ffbf8d53fed644e0e5b9af4b) (br 213 (br 165 (k 5 10 0xd79cc95410c6398a341c73a9907556266bcc445d663196f374d523) (k 5 15 0x1fec5a8f46318e6cd935898aca2331505354e6a65fd07b993991d1d1716b5ce8f5f24737)) (br 219 (k 4 8 0x89ae691d1d5b45d37346598c6b990789a474b) (br 225 (br 165 (k 4 5 0x505111aa1cd13a3cc4d7) (k 5 15 0x98a3a9aa5aa3d1a264d6e74760c89d4d5b45ca3c8c5b8b737)) (br 165 (k 6 12 0x1111ca48b54ad2e6d1b0691925899ec224a12b5825e9a24c5554e4ad5f99aa328a394ad6a9fe9bdac27e62a0a2e4c6729ba5b070a1518ad35e26b7) (k 6 15 0x48cb70ffd1a26af9314d513a9b3612d4d74689d1f16adb063550d3fe464d62ea34dc8bb169196e11e83dcca7b1f53a3abe9b9cc9bae6c193589a2ead91d4de468b))))))))))
(br 81 (br 171 (k 4 5 0x3351d53d1724a8e9554765b13) (br 183 (k 5 11 0x2c290ad7311fe8ece5354b52344d170869aa915553927e6213e56afcab7f8b32fe2627d9b4b) (br 189 (k 3 4 0x1391fe8999b4b) (br 201 (k 5 11 0xb72fcab98a6a9690d1bd1d2345c9c95adb8fe1ff47555393949f4b) (br 207 (k 4 9 0x3353e9aa4a1ff2d30672569cb4b27323) (br 213 (k 5 10 0x26296afcb7a3a468b99c97156304cd4b9474e4e53fc9f4b) (k 6 15 0x2f66266a3a3fd7e5bd1d7f29a5ba274f25d1714f444cf23145474bf2ae8e91a2e7f2aaa39ca44cff3352e2fcff2ac9f2b4ff4b1119890d3fcaba5a26272ff91a2fb7))))))) (k 6 14 0x2266bcad172626b9212aa6bcc53589ac627cab3196b918609aab335d2e44cfb48cb336cd72fc9e2d859b04d12f45e942cd35ce62acbf35cff4b)))))
(br 144
(br 99
(br 142 (k 4 7 0x16691c352b14388a72d119288b746aa7331) (br 127 (k 3 6 0x48d2b5fb54b7146c1) (k 7 15 0x25725049c9532469a24a98b58ca1ac691982754acbb52cc45d8bb598b716eb9b076f1666355c5bd8d373b21c58539536deafaeed1aaec1a86b184b4732acb3b7d0d2358d4b24ac94e6624950da2abc98a4a4a82ed4b51cc5195f9396892b46646cd)))
(br 93
(k 7 14 0x2c57524a6e92e98898e54e5a6add3928c4c52b5097e6eb05110a3929329ca2260a045085aadc99445ae4aa3a5f83d9065ba84bf4649557aac8e93953d63988b9a64b79d8afa1c34a5a569c851a8582ff)
(br 87
(br 171
(k 5 9 0x28d6e6a8d56696aa505ab549ca6592b311e448fa52d5d25d4227d3968b0486a4a4994659b074d)
(br 165 (k 6 11 0x16689c95435acff0a12fe8a234bf559fec1444495929c856256d636e86d514526e4a4950d9c850b04d17293ea32e635a8651a26b7) (br 189 (k 4 8 0xc2966c1a26b1cecb1d1d23) (br 195 (k 6 11 0x89ae65ad993fd41b1d1c22546529665153960b56304b6133313056d506c74345c2550d465aa888a13458323) (br 207 (k 5 10 0x326c25fe4aa6a725cd6e3047fadec73b45c9ca2323) (br 213 (k 5 9 0x2cc465aa4c9639ca4b311634d6c29894f5fd47928d19cb049a90da2a829cac6bb9fe58e8f23) (br 219 (k 5 10 0x1632cd732c686ae64351268d0c61535b7a8f1345c5dd3526cb739ac73b16f5cd495dd47b1a8723) (br 225 (k 6 10 0x51d8345c88c8c48d4de2961d7adaa0d0c506868bd7c536e631a263ee873b12d4edaa5b541a1a221fed125d8363) (k 7 15 0x48c4954d4e4b79dabe4c4ab3048329eb32eeb0b66fba1943a3a468b9cc506864e6468b94344ccdc8e8e23a66d0d8344d17afa8c89ae65cc7b6cc6ac4cb79d88f8ba468b1134ed6e2fecccc497535833fdaa224a5518c1b5646888a13453925d83631474ed2345d8353d413fec61a288c749f51d6326292b35465bd772c74744d172d63dc8d17cf)))))))))
(br 81 (k 5 8 0xc134468b34689feb7262919ba60afc506267fa3a6899b571326d93e26cb334672345cb4b) (k 6 15 0x2266bac73b1ab2b45c4b84e99254addae528b725cab182e516e4bb5e2631863b18d54e511918b72d868942b72264394ab336c5b92e92b5ce644cd73fa874b)))))
(br 150
(br 99
(br 165 (k 6 10 0x14d354b19673950c55cc1166b7a982eea731515464c53bd1a87251912253998a8b110a4cc545394ff51a8723) (k 7 15 0x1cd5754cbb24c25ece8713644a322eb434651f355398e9751f525a2a623551d44557067b7abac3d0cbbc194758c8fd6d8354d57aca8c28d4349662355577fa76951118e9924d4d549672444c1ae8992e57654afc1315563a8fac6abd0d1951848976a39295324ca360d43126b95b8af2fdaacd))
(br 93
(k 7 14 0x125446a74760c2df073717e6ea4a668dd8e9af4316f3b0c1a99665193b35c95a1d5c36e562ae992dcc1a98bfa18bf5987326cff23b4345d47932324951da1a2e95e1c41926254bf598ff51dec12eb92627fa32b0a2ea3838a39c943889325b85fae48337583632eeb1a8a264c12dcb3156a350e4a28e2f4b)
(br 87
(br 165 (k 6 11 0x14529428cb7b08b74d89b838a35fae4b0a2298a243e84093ab34497e6bc94489ca9da266bb441fea383a22334e5245aa95) (br 171 (k 6 11 0x6dd242e4c9899b666d84b0d548ea2e3949b89b4495226bb86b9949ba2a764b99a9cc941ab3b54e2719) (br 189 (k 4 6 0x1175255b2c723292b1d1d37) (br 195 (k 5 11 0x16f2dc4c6ee898732cac29a95f36ec74322698a86a9a4a7fc8ca9a46a1943b1d1d17) (br 201 (k 6 12 0x54d5f2867fd1d170d15f9ae5991e4a8bf175a1a6e9348cb3bb94345d3748ec23043ee8691c4cdb2dccd2c891967472935357d1356c3d91e5bced374d8c150e6b6f) (br 207 (k 4 8 0x125153b79ff1341d171a2a4a4a2b76fa9c8d37) (br 219 (k 5 10 0x669b6baa6b4326d23246335754d686732468b09383a8e8ba7641e8763) (k 8 15 0x1b74341cb72461358999b4351d3bdf9377da2e730729077758535a18d14c52554e4652491a6d35a3a2ea31132de76a3a468b0b7a0eb0c4d11a1889dbd7706e49916516ef0791a762fcdb5d543a3a2f6302ca6b6f41e8630743bb889dbd435dea69d97f50da366d3b58e8e54d078ba6fcf0d51254ec8b8997e2ddb62dd2522d476f3091928b491af611b6c1965352797516fa1abea9a2e9dc4cdb398952fd524c4d5495195059bc3))))))))
(br 165 (br 81 (k 6 12 0x58551444356626e9a2346aa1defeb1a4457e62bbab2b19ff471ff392626699f2fe8a2fec648dfe9f226a29fee5) (br 161 (k 0 0 0x0) (br 63 (k 2 2 0x2fcd7) (k 7 15 0x17298a5cd770da3122649ca6bc4c41d575998d8315631d8c27c7b64d7e5992f230b35b9b75306aa5d666b9135bb0621cff1ec8b319b636ea69197e4f0d789a46a996e5b226a99720b93592a43a5d66689566d9ae73)))) (k 7 15 0x5cced5359936256c1559af131ae9516ecd36c0fe4f88eb92d4c191a32a1a2e1524ba72b93449caf4b5558a69aa9cc7c5366233b0f4750d6e28aa69826a9ff2354d1944c8ed0d175f8374d1a1c75534951907fa1c4c8e99a89c5eaea3)))))
(br 165
(br 156 (br 136 (k 4 7 0xa6aaa51555b68da68cc523) (k 6 15 0x169534b9a865cc83d4d43a2841d5757acd539d98f21a5e9a3a352457aa35350e6241c2bea73150d9a2cd436bc9449535328d62c8fa4495a6897247e761ed436b99b1715e989af23)) (k 5 10 0x1826b8d7a0c952345d37056abd1335e4b5924a91c4535))
(br 156
(br 171
(k 5 9 0xaf35e4a5ca228cac42ecd18ea2223aaf92a56db23241e4acd)
(br 99 (k 6 13 0x2331d3fc28d5e45aa26092b67f0e4aec6bd93b3fc869a31d2e6eabf262465feb113192a22263474de3a95d643563248c5e9a33192972cd) (br 93 (k 6 14 0x57c95114ad1910792916bd982bf24a9a9728ca2295a3b750b1929729aa6288a568ed644c68ea1a8c5c95edb2625cb344c51da3a9e494cd474dba1a57871478ca6a95982888a1c1d694c63b63) (br 87 (br 189 (k 4 8 0x16266c94669b7194451d48c8ca3b63) (br 195 (k 4 7 0x263432872526311464669b6b1c8d17) (br 201 (k 5 10 0x9dc74a3c651148c6894992a1a9a8a1c96624de3250e228b898a6e9b3ed7350e476f) (br 207 (k 4 6 0x54cb19673b131496de83c8d37) (k 7 15 0x2c5266dd0d2321a88a3acdb662c5614d6864c646aca2ea315b4de469da2ca3a6ecda469da867305fab266c1d6925e3a98a4650d2388891abea7a2f758cd8c91a7659a8650ce648d1751911223235654345d3bb1edc45d55a9b36b9a6e9d91da197536e462871d4451948ec7ab))))) (k 5 8 0x524d14c4669b635531194e5c8c648e97a8ba3f0d16e6898311)))))
(k 5 8 0x1590a3578b121dae15ec1326272516e51a1a92c742bd1392a3a91c4535)))))))))
(br 131
(br 109
(br 141 (br 137 (k 3 6 0x5c96a2d4fe45a9c93) (k 8 15 0x1765ec952d4f427cbb258b7304bb3e8bb1b8be106bb2d4e73121c5295a5391e0e6a9a86a55b90f3b2629caa64c64645d234e65a8c837d1652504a2ca50dac88f2de76b909cadea3152a75c87328d6e14e528ea29e2e9dddc5a94b8d142855d851adda31d14e3d906438b9478e6163418a6a748cb5458ce2844890e5c96a8ea9dbf6ad9760c43ac6435182c4cec390651e0d570bca74f8a327c4fa849dac6a72e576cd)) (k 7 15 0x8eacc96c4c53e86a98cd1175ca1b1d03eae49d9191da1cb4989f2869474bd4396d16c67e8cd2c731475178aa8c6694a2724fcb44bcad5c9371145d25435463352b45dfa14731146cd8a9154351756d235cca345d2c4de62a7a76116bf2cca38e8b12d45192eb76696354c932728ea8d733f086ab4a12d63a2b719475155292928494a9d9a1956511ab528697a2e95a76949492963a8ccb48ca9e9dcfd72bb))
(br 93
(br 141 (br 81 (k 7 12 0x4a51d69c4fe875f14a5c85b93e498ff4313eade8c97770952859a52972173435cd5f8e9cc2863a528932944727ca75c8b727d9b631429f9632c333338c1a96b99fc9e58d4e5b93eff15b339a313a963b8fe6794b1dd6e1fc960e6b3ac6259fc669b) (br 102 (k 6 15 0x58c5f98aa27f92240a7c4fa7a8aad4af2529d87799919b1a86a11423b96e832769c919286c64ad634189528686a71221ed2a53ae45c92d59e762863a255f24dd3b276dd866734e5069b) (k 8 13 0xa18a65395a41ddc5c9fe432c69b15e52a86569ba2357221a9320d362e49f3d27a4d9aca08bd2b54d26441a861ec9939a94b91069b9d8552f53f0b9b08b91689320d375913657d9e624fc4ff0693277635cc4fa7a428b3337fa549d96a2843393295578a6a547d0ec5aa949198820ec640cec5fd7757e779324d36435194ed415c88aa329ca0caf932937fac40dd969f2869e4506627f839a6e761a56d29a5457972b1b1931515173e6874b))) (br 153 (k 7 14 0x4b466ce4a2cc4f928aba90b2915e585292954114a2ca97494c542598554a546bfccd5b4a39fe8ba53314a8af569bb15050b34af9493b408bf4c4cd2c4dd5cc64205295789bb3695a849dafd9a5154d4dd4b25) (br 81 (k 0 0 0x0) (br 161 (k 4 7 0x8eae48ed15291fa4752b9ca5a94a1b3b) (br 165 (k 4 7 0x14559b069ba1b25111b19ff2b) (k 7 15 0xbf254b12b249a73731ff3f051539d99fe73b9dec988a0bf53f4b5318e88ed149ccdd4d8aa23631732cd5d2328ed8dfa2cc8c9453363a95d8e722328eacc5c9ba4dcb78ca568ed8e5a23a95d8c52972b39f9174749b4ac94a1a5c9ca9fa8a5fa722e5622c4bf5166eb32b2868bf59a8a58c6b9c9ceaf3b0b9b19fe4dd2d4ad17436775b))))))
(br 89
(br 137 (k 7 14 0x4b48e812cb94bcec9b96d5c8b28c45ad76308b25e4a9e85ca4488b94c996d2c579315052da5c542be52b2a5e574a9171556ae8ba5e2e2a3e0e9e554e55c472cbef67315a1cc8f64972979d8b3cec59e4a8ad1d17a588f274b923292a2aa5abed617b9dad649afcb50ad395479d8f9b5b051733) (k 7 15 0x26c4d97b5aedeaf1453550d9884897ac194e4fa5d722e54a262cf276bf3051625aa38f69d8bdab60c6b29c538d73957d2c399464de960bf5645e9aa954f6c33b2328adac264935f9828b27aac9165f9464309521c4b10e764ed17a30bf2aac94e44ad1e4a4965a8aa2f4b57851516a78879db3cb72bc51af54a12f4f6333b13e9cca4b145d6b1228ba72a3d2d7333))
(br 81
(br 137 (k 7 14 0xa1cb45049b96a6219a54cb54745d8c22ec59ec8b26e5b572629e8678d6aaa445c9fee596d2cadaf697931b187fa8b31504ad4b697151caaa8af21cb75ec936ac4b4589158cad396b622b4728e5690f4145e97331154652d4a55548afe2628c9fe96a46c6338a1a7a92d4d9b4cc7b4182eca55a728b527ab733e3b1b) (br 153 (k 6 11 0x2e43fd16ad86b14d5ba5abccf0e6374a12e6c62e5fe1fe830b49127d3908327da250972b13755e3359f1b) (br 141 (br 103 (k 4 7 0xcd29425443a6ca766af48eab248936ad14ac1) (br 91 (k 6 10 0x163129538631dc7b17926912c626ca53fea657a7e8315e9f1224d94a7fb9461e86b9aceb18acacf43afa7f1d) (br 83 (k 5 11 0xff4c424a4a72a62bd2d4d1142b927e2de50c8d43b195e489725ab3416a32d44a1335731d) (k 6 15 0x48d4347450a625896a688b15c99a8edbc4e9fe8eeac1fd17a9aaf9715a5ca3b831394568a27d9a3349b8ed6c4184b488d14fa3a6b0611a3391cd7293)))) (k 6 13 0x19aa79375b22ca29222bccf4fa8e14957d14b953cff33dca2fca77e9434c4ff9cd2c22286d2d5e52dfe5c99a8edec4743997245cc5fa515613fcb911c5c91731968aad151d2e4ff116474c67363))))
(br 159 (k 0 0 0x0) (k 8 15 0x95ade7319ccf16e972664cc96a2a9996eb635916af039952af6490a6888eabd7223ab922ab7aa67cad59e13350db727b3e732bd6f1b15b55c4ecee5a16e4ec992dd5f2da58ff0bc9229998a4a94abe2a07153cb5152dd2e2e420d624aaf4c90d5298cd4554b898e629783919ac418e689dbc91a275b17264a4c2b4a94e5925884392a899067f2bd7a2d4912c44c962af668668f7311630d5c916a70d657d6354c898c1d8c863592787398218ae730f82595c8324cb1b79131cc1ba0d6f4595eb71135e97221d5a25498c4c9cae4c93f89543447a1a8992ab9294e645b3e369b))))))
(br 127
(br 93
(br 134 (k 5 7 0x19324d3754c51b06a9cbc9ba5ead2a64195a4853954d6f3b) (br 142 (k 5 5 0x13d1fb310b92b67b1b0cd4863629e931423ed8e5f2b) (br 138 (k 7 15 0x2b456b042b583270b7264c13f69e35d37568c1c29397d8a1556da18228dfa294cd4d69aa1a48a7a6ead16250d24fa1229ba82b6ab4fb4a8a13f428d7e146a1b0ad6c117f3998cccaaac25094d25f412a697ce53f8c89b46428d362098532a32711ae8ce3c2e2afd2d2fa989957d462f4ce631b) (br 144 (k 6 10 0x57d4b13f4ad26d9b4657c83518d74ae6731071a6a7e5353598cf41434d4fc97b192627b4d4c53f58e3646d4719) (br 141 (k 7 15 0xa5304b494b4bd3d3988e4f49bc884cd4d3328d3f31060caec2aa897a4ca34ce6227f7328e7b2915364d33095a99269994671095a9a66195e4c998828d3695cc69a4ad832d09f4d85665632451ad56527d37310b598a53614a8499069994731509393f5414a55af909354ca39887320d3128cf61276528c428f6519cc9f52a7f19) (k 5 10 0x9b28424ef693852a63535ce76296c6fd0bf9cab4a315afb))))))
(br 125
(br 96
(br 143 (k 4 6 0xa70912b54ea327c57d4658a26ab) (br 137 (k 6 9 0x46c55444b24f656abc97112569472b54ea30b12b4a7458a71cd5e234992b546bf25a90a528dac6ab) (k 6 15 0x518f297ca5314b44c54693a92ada9ea3ae6262a39f850a8c792c44f8a127cad51afe669baa71514f8aa625f96297c8c1f6922ada29ca6e4cc9f98a3721)))
(br 106 (k 6 9 0xb52b486ae4c911546d1956851ab562c727c51a5a1424e66256ccc8ca63278a849c9d158692d0ad8acce26bf) (br 151 (k 5 9 0x97192399724ba965ea9c23658a9d725ea8c5195aa591689a66bf) (br 141 (br 99 (k 6 12 0x50d330b156a0c9916c8515a5c98c6b0955693a529628b26c59d3f41ae6a1aac2c6abaeaaf90f06cb85e4c53d4fe6657d6b59d631ed2752e3ea3) (br 85 (k 4 5 0x14657af4b52ea36abe1ed5eb9) (br 107 (k 4 7 0x1ec8b26caa96213f294b5314cd72a3) (k 7 15 0x32666938fe56abc1428c912c95794a29d5a6882b50eaf295727b09929d925a9a28b0cd2455e5a95a15aaf5ca4c264ad1ed5e9b0b9344b12d4bd2655e9f05e358e55384895a4a93eaf5c96a14248a9d9aa3)))) (k 7 15 0xbf47d0d0bf57d5753d4749e3231ca72d4cd8fa1aa31468f0c72d4bf8aa462861a49e3226a42aea4eb1ca72d4589465fc6529058ccd3f48d53639ae5f96b1514649aa70d9c91944eaead05fc9ce54d54614258c9d374d55a91852d6355e5aa34ce2743)))))
(br 85
(br 137 (k 7 13 0x28ead8e54acf948529a59414aec61cb2d28eb1c86ae28f312764c6aea0ac7214aed6c12b48f9460fe852dca32b57a4981b89e57adcb168955142aab94bfcac94ab58227a9ddbc96d2c94aa5731b05fa8cb796839b23293e45cc763743) (br 141 (br 73 (k 5 9 0x12a68936c72b42bda248ac4b509ca4e8f2dc77518a53f8893755eb9) (k 7 15 0x1bb3d4849515b29c6b47ca60d6178a52563e5363893a969c9ad5e4f46b3f843cfcd09fdb70ff754755f17a6093c569a2c721d0c4846b5b95e264955a86e9a34358c7926321609cc2864dc7c7f1ad8e1ad6e831162dd0631831f0b3112a509ba77286dfd85554f5193585e4b527cb893d0d6b59c50cf64cd2d5f8f8b92dcbd11f5b9625aa3a4cb5c83b783b8d6b915e4cb04fea3)) (k 3 5 0x50c834648fc851d)))
(br 155
(k 0 0 0x0)
(br 81
(br 137 (k 7 14 0x1ae2fd2f2d6b73dcccb7a424cc5bc86d75758c6a828f6157b06665b8c12deae9792f55ef68b1220bd5397ee558c2657e3f8ee53d1cb0a44ad6085c92a57d7ee5132afd1c912b5aa1ca6bcb4f9436874b056d2c5bd5daa97a6c5e8f6669724c4b92b58215abd1ec56b0460a96b93355e2329112241d8d1d5b8872e231a524cadcad2c4b5335af1b) (br 153 (k 6 11 0x116a59af1f484a7c74cdb069a983b7b1e4b6ae4a67e4e52d11f219e8b731c50d6e58b5e6225a90b1c5bb5e66b5e3f1b) (br 161 (k 6 14 0x2de97aff4b1aca88c718f232db3f1aedd15a509bac1948d74e6620ca3bae47d25431cb7b08a6dd2626ea24a8a52a0cf65a31df31b5ac15293ae4b73344995ac78d97e47c6bb5c750d) (br 165 (k 5 11 0x5240964ba6c3b62d8e6bc7d211316ac34218f631c6ba65bb62caaa724fabd5f988992be7b1b) (br 169 (k 6 14 0x1194351f5eede93a6c17aa6ce52f4d6ce4794260d7120dae1064c9155157a7cce49f394d798979454a5139645814bd27a6cc6aa13141d3545504a0dd453d7c998f8374a55ea0c96a667b1b) (br 177 (k 5 11 0x8fb16d5f4c832469387f97abe4bcdd0fa6bc8e7a1752669b2f4e5454f5278fc6d4f) (br 141 (k 7 15 0x29aa8cfca8cbc60cb16bae25695f5757cab9573e8b72e5b34bd236b91f3d27e0c791a733f49c20cbd5f8cd54c08c72658b2aaaf1731dabb869cb66af91d9789f4e52f9392791cc4b581b98d6b60d39afa4f1f) (k 4 10 0x16766c5362d7324d4f2bc31cf6304c745cfd27))))))))
(br 77 (br 141 (br 137 (k 5 11 0x324b908d3d932455aa56abc0fc73c398365c5712d5b24c2fab8851cd153395eb7) (br 145 (k 5 9 0x132568e6bd344b90f28c92a588c934642af1799eaaa98b1c8c9a2d7) (k 6 15 0xf925479085152b9a24734e67695a4e8322a1f32b5cd675855547e968c89920e7a1ce5e1aaaf31cd74a8a72dc41abd63530b5578338e78729d6e2e4a52a58e93))) (k 4 8 0x6f242ad8992d62aaf0f6a718356d2eb72b52f)) (k 6 10 0x1331aa57a468b16e55d435792f5b4ac3984ace6d1354b91154bda25c99a675b8fe2e4cd1726a99a4c9ed5f1b)))))))
(br 125
(br 157
(br 137 (br 153 (br 87 (k 3 5 0xf9484729aeaaacf25) (k 6 15 0xce55ebe97957a3a2c161b7e4da76a91e568d52b6ae23caa9cb5716f64982679294959e5eb3030491afa9eb9d54e6a395adb35c92a5ecf24a6d9ae97)) (k 5 9 0xe560cb492a1a9a81676f72aaac196abc394d535e5b4b0c135d5e304c935e9721)) (k 8 14 0x13950c52e729fc952f48c0e6d52b6c6c189eabd2f2fcdba19254e506356472724e15f333953f267274b64a15f3925f33123a6aae92a6697c9d5a55c14f39669733f17e5cccc5f96226c976d957276a92d2cea3d8cb39622e59a3348b6da5f3f2a62bd67570dbb1ae639a47270b15792e6d99e6bccdfb19133929635cc29d6641b066bc95434be1a60c849f8d53f666908c736e4e97c7c5be724965a272c150d25909530e6a9abc5797252acc8bab864acd6354e96286b18e630506af286ab15e55b06adafe4f17))
(br 134
(br 147 (br 76 (k 6 11 0x246c18ae2aeb6a3b1cd71b6bd15e63b24a3a725790e6495a4fafc4d8aa20cbe26cfa4bce6a194357922bb) (k 7 15 0x2fd3e489065d9555167235cdb97a8caa93928d7e6b8bd5d8b16399231d1f2514d495395796a4d52363848cf6af31d92106a32e4af5dc6c6d92524abb2e52262cdb20caf14b6397691a885d9928362cdb588bb32542ad146489264f92a27d424b95a226b9558ab58839d351358c3f926870dc5095a4313c5b2c68999c20a92a35f8568da7f648ad2c58ed5)) (br 137 (k 5 9 0x52e6a3e5114c53d97c6c9714b9285ed1eae8dc5521) (br 92 (k 5 11 0x262a323d113562f390bb9ccbd3f48cb689b12289ac891a6cada2897a6d85466631b) (k 7 15 0x254a1354c92f48a8988f64c95ac931cbb8da7e9b856d16464e51548d37a7abc90a462ec5bea6446ae24e6e91cc6362731b97a6c8d8fe4ba464e51526292a6a4c4cf376a626696adc6ca99473f51c92a3656cdc29ccf1de36728e65192149cbd7615e991ecad6489b87b9aa5e4c6471b25d7ad7))))
(br 137
(br 153
(br 163 (k 6 12 0x92aae4958297accdb20c3db0637a2cd724aaba5ea1afd270bd20467318f6378c15a51519cad5f9aea3) (br 151 (k 5 9 0x25c73116b336c3da8cbf19e1cd66c935c1cd660c6b3294c1519aee5) (br 160 (k 4 5 0x14355c67b54579466ba3f1b) (br 154 (k 4 8 0x2fccf15152ebe8fa4f2550c4555e6ba3f1b) (k 6 15 0x46c2cccf2fcc935e4a52d5a6a8a5abca3a18b0abca335e3655457a3637b957135ece9385799f4328cd5a7ca565)))))
(br 141 (br 103 (k 5 10 0x26cab0930f9575f03f2f136558dc127434f4e6a5dbc499564f1fc5bd2667) (br 107 (k 5 10 0x11f294d51120c874bc8b252a311e4c8e651916ab) (br 85 (k 5 9 0xb51a2589355c991aaa4458d55609626a9a2830b93f89e45ab456d274566ae5) (k 7 15 0x54b24b92b47f0398dea627ace57e86b78fe83127608ce2236f55cf6af16f55d5e0adafa3ea741a3c4a46321cb5335831ed4e8b17214e56b24b1264b5344cd57a4c5e9625a972569163f87b19d6326511244832b55e9b172609ca2e4cdba93230522418b51269119c83126ad58d5ea3)))) (k 8 15 0x24a8fa634b55d3558ca7a22a19711fc8b394d7556ae07b5c96a6b9a241c4448aaa72a86556aec14955e2457745d5358c94a6ae535e972d26294a4652e869286099e66a3f6350d25419256b8af2972564c842b593252a2a8d6ba5af648d21b19314b451a3347ab8918ada5a8ca0a628ca5aa9d5dab150b9a0a8e12241a8ea32148f26436c93579ae51956ada189d5154b1574710e35cbf55d05359289b24c8f28e56a8c6096a27946ab6a89b21c5fa4c9723ca395aa335e5f27)))
(br 136
(br 107 (k 6 14 0x95236afa2ea30a39fa372f09350d834a8d6464dd2b67a46d255191b97a42bb1022b4a38d972b114613251a54b92b576b52369c93f48451c6d6245b44b1a7ea1a4624d6350c835d92f59d72cf) (br 152 (k 7 15 0x2fc46d2f28d2a92aec10a951c4a35d97eb53445fac413251a54dd5d96a6096658a94146a2a95766a962689825f9f48708328b3927d825996a6397e136995dabc558a737525225826a89552cb1638c167a445d8892d67255d4b4fc3468b392971b2f8bb4e49591b4f977932482c92a36cb4ae8b2369a3393a8bb13faea96b89a3394b6fab9) (br 92 (k 7 15 0x1362fafaa8dd49ca7e439375f36c96a528babc33cb356d234feaac291b4b491abec3450a396a7e555174dd1fa287328d238de2c9c93f4a454eab39a2e049693f95a3e2469bd549ba8f6147e8b7723e94a56166ada9b459cdb4a58f26d8b0aab2d4ad1facd8c5bd6391a6e979635c52ba59234dd2fa2a7e4aca5aaea9cbe734f) (k 5 13 0xb5aaf3750d3f05763c8c1e418f2346eaac2adab0abd5a31c52b04bf688e22949d1c4ad4864b45))))
(br 138
(br 102 (br 106 (k 4 8 0x5392e5094663ac450afc3aa724ad42b5) (br 126 (k 6 15 0x2844d95e92932529314dd6146d4150a3246d372052abb29c50aa429d124c52a23e32bd14a578a35db1c53942b10bda298ebf) (k 7 14 0x13155458b4429d1e3da472526251d1e8ba8a51d2345e4a18ea2c969aa30e62bca74193649850d845dd353917b2551829d76a32489c9aeaf256c733cbb2989cabcb533cc724cbb2e89cabccf31cb52ecce22e7ca62a3388a14c5321ae9cabccf31cf71b))) (br 107 (k 6 10 0x8f12aa5bf4ad055c6d469c894956a356898a548da8dfabb15a91ad45d96acf0ab2b5371175195e4d9571b588a5c6d7ad1) (br 147 (k 7 14 0xa495ea32c59f52c58a4249555374ad57b0456a4a60b6cb50ab609628db4456b5460d4615e832ad6228d33a5a42c709b295462e8d6253594a91b4dcc75884ca92a358d33a58af30642bb16361dfa928ad578d54950ebf) (k 8 15 0x509a255b04919ec536669fa46a314d55e668ba6ead13394a7e63a2e9bbf44854228da253d5a4949c9faa6a4b334fc5f9b690c8c36d4b6095a7ecdc49546a5c6d5e2b4af3450e284d11675191ba5925acabcdb488bb284ad344af4dd14a59662969aa368b9cd4f5192a374a725562345b64dca5a7ebfca52529694c6d3913754e7251a4a8dc5d35578929ab414d5174393355c9bb55252b31b4ac8dc5d4a273372732b14658a6a94c6d3731))))
(br 140
(br 107 (k 6 12 0x39a6641852a729faec5daad0a3dc6c22cafbb8f693c943c90e58ab446cb96692946d534ce5e9ebf42948d90d8d5dcb14d5722465291e4bac4a92e59a25d76a3) (br 147 (br 146 (k 4 5 0x46c97e4ca3e0c8bad297dcd33) (br 151 (k 3 4 0x2e52915a51afcbb) (br 141 (k 4 11 0xaf2eca39e99a49b2620ca3c1d349fc8d29) (k 6 15 0x13d5545d98e505555f95558a7a6d8b966bf445d470ec491954641a464093a47dac498e699947572fa5c94daa9cb390ad24c9f22f6b5c92e48c7324d3328e9c93e56a8d7e6385c94aa34f4b131d56d5)))) (br 152 (k 6 11 0x535234d59a5885d2a34d4e67a5352390c6ca38a3a54752172a51c99ca4a3c8c65087c1b229ea170a29f8336d3daa93d72bf42c4cd36d7233ccd5291b4db542eca38da7f2f) (br 167 (k 6 15 0xd51474fe721352c48751ccc7b4b65e2ae51cbd394a5474ad2312991ab658ccd3f31dfa1664d5464b963334fdaab926656a7e29a94a7aa0bf646af) (k 6 9 0x1339f9ec9fa6690a5cb087b48a4250b3c26ef6c892139a9431d3323cb97e9336a85d95e51d355b073b795f238dd8c4f636a8a7e90a5b77)))))
(br 163
(k 0 0 0x0)
(br 126
(br 143 (k 4 12 0xc74194699cc5454b53554d2f4a4b199b17) (br 145 (k 4 6 0x58d2728a5ca524be6218f314a64f1b) (br 146 (k 4 9 0x875299e60a7e98d0498ca466939939af17) (br 141 (br 152 (k 6 15 0x354589415567aa5d34a2a96aaaaeb0caca5b0ebfaeeabdc45354593a6e2e52651daca6d7c729aaaaae2a0d653f2aea6abe9fd4c225bb6b59a58a969ecd44d953a5a7b291766b91eaf8b1499472f) (k 5 11 0x2b3555a4ad284892a244cf45c94361044b35279e94341161aca7aa0cb45cac329)) (k 5 9 0xb0ae4a6ce5292544adb46690e529ae3364f3d06acb5294d57244d243369256ac258652a1)))))
(br 143
(k 5 10 0x669734b24a28cc7136ab21ca598839a9ca333d9a25298a8d335c841a8d631ce4f1b)
(br 144
(br 141 (br 107 (k 7 15 0x50c834cd294bd23246649622ecb155a144e5766495e490fa6e9a25313133cdd5d84caecb52bcd15597426d766495e670b198a4a6e9a2711174bd335a95e58a8633537419568f162928a52ad7668a8c48d92689567b) (br 102 (k 6 15 0x5053525aa893f546ca52a6b310c94acbb98e15792ca9aa73595144c52b6d13144d84214995d9925354195a845899e264a35da7295c94d1) (k 6 14 0x146bb33c8f2acd131c106a128c4d96a995d96226292a853d609a26385da4b31aca94639a21824caeca92c4d131d4a7d21c5a98e4942d6de9ca973158d596489919d76af))) (k 6 10 0xe51765997e2ed9aa315e669ae50d4b93c94a5a4e47aaf2f059a4745564a1d8d5e23cab4de620d1579b65fd145daac9d4a64ec1))
(br 141 (br 124 (k 7 13 0xd12c628d2f4d8b52f8c72d4d21465ad2d2f398fa439592ecb152d5f3124a31d2f2ee62a502ee6294a4aa3c18a114ad12b6b2136bb2be9697c9c538b12bcfa29535448265766496a57cc56d4a89cabda2cd) (k 8 15 0xaaa6aa2b4495b7491aa697cf4bcace126c8b46b625ed14aeaa45e7b5918253471ac9129e9bb6127a516c22eed749e8695d0466a7a93ab3392b29c85dd153917667d659a5654a535350e7235146697667a8b4162c51a665054533e46b4ac3812836d4e452d65ae30666b22a5d3460d6f24ca3a6d653513d4ae86b998d5ed2bc1d053993c9458d5b257836689b5852bac963a58832aea34f62e5bd17a994b1ab6f55e821825c99a67dbcadc9e461534db0ab0a735919263a72264a35db34b0936b12bea1b329fa6a304992bea74b92a5f3113992ab6b6aaa4d9a29e92b2b3552aa97a56dd5845da5e5353f306b36d5c8b7d6426cafa9a7f4b4f4a99472f9884f952bd2b4ab2964a9a2af1233da5eb91bd9893356aec375334c50e4f97668a8dae53498adf59081504c1be8bf3d4fc554e74b4be4f29)) (br 150 (br 106 (k 2 3 0x15752d27) (k 6 15 0x39498a8c7b23c5c8b94f4dd1f57f5d54da28af2ed5798939939754e52228c7952b046ba6293c946ba4f2f)) (k 6 13 0x6695e304dda28eaba8cd5156b3919a9885268695aaea5d145f686b9b16ab354b9dbe4f2528aa79ae28b4310ac1354a2ae66acbd3993ca4579226b97298ac228aaf21d2735e4ae5)))))))))))))
(br 126
(br 109
(br 142 (k 6 10 0x46c1cc8b0f6af509522bcab56afc5090a2b5194c522549776348552aec12932a3244a848f26d5e28576cd) (br 136 (k 5 8 0x1825fcc491a3658ac298d145fa569b1315f9aa15daaab58327) (br 139 (k 6 12 0x2868abb0ceb31455da72af3542ecad28d5ea2af49ca1c2355e8ca44949766a97b2713957afc29d769c922cd) (br 138 (k 6 12 0x12a5391331233632b429d9a529372b0b32fc9b98cbd23044cc63656a935915e5899a13260962af5f8bf10294956bd4d9292ad5b270c2cc4a9524fa5255b45) (k 7 15 0x27ecd26d311565d95a58a6e949aa142d54a59a4cd7f270d59392e9fa672b02554252aecb10a550912c114ebd9881cd76a59d90e1425694ebb1764f9cca9578ad0a15295e56aecd5112bd9387d14f1949457a2427d764495e54a543224fcc4a55d95e54a859b1b25240a6e56962598a72c5aa4c57e13e53abcbd24e57b063723)))))
(br 89
(br 93 (k 6 11 0x14b3b35d3127a8c8952c677172668ba6325454464ad5cd634ce5e5fc741ae5c92f3b8ba634b09ea3b338bd0d11) (br 157 (k 5 8 0x1674f4b10b11733d52667174bc4b84f4e645cce3263c7c91a2e1731947d554965f1d) (br 161 (k 4 9 0x4746b61d3f52d1f45c8fcccab) (k 7 15 0x57a8c734d8af2e531475673ddbc4be3b7b1361bc5f97257b169b5ed6b518e623211a6d8e45d8c53cf645cfc2631991812eae973514e632a7cbe3a1ac7323a8b172399ee3e0d65eb5cb94762f33051c5dae5ca9e98848983312b463ae517456474b))))
(br 145
(k 7 13 0x61c7f23a39dbd2f13d4c432906671ec9913353668ad5c8cd2c57aaf17256b3c4beaab38ad1c4fa2be62c709ca6c8b46e329e8cd294b9a29552d6ada67190d71145e9e143195554319b3d938b12e46a96212aaf4cca75c98f1947c509825cace638c16794f1b98863ab456a4a98afc0a3714994a4f8a743ae63aa3)
(br 141
(br 93
(br 79 (k 6 12 0x334b11152959ab396233632a104c926a12059a5ca7a35a6c668d6a7098cad1924d421983ba32b9238af55a54a3) (br 178 (k 5 8 0xa32c47ca847d1113e8e33d2a288ae44f5462e562ad27719) (br 46 (k 6 10 0xa2aa23b9bd95cc45892b610cf306c2b68551954539662b908d5ccf4a88ee25656b9ac29e8469429511465395739127ba7) (br 57 (k 7 12 0xd729c999339e86b97353a59ac465366b8f91ecc150972a30a58c840a6c93264e226caf26292902993e94e2347b204c92654d29aa55093133c815cb344f4aba096126e5a1648526e322645214b3d4ac42c649b199311367118491294ca264612044d956714688d264f9295422945f1b50695) (br 200 (k 7 15 0x1825e93331171204cab92b4a11148c95a751469e99a58c9426d4697a7a58b94244f62ad9e95282a6a971509131cb94aa9629caf24ca12e59a33432a443db5cb95191c2e6c22c98e29ca12659aa5a7a142cd244d72e546979621b) (k 4 5 0x50972cd26641a549ea32a3))))))
(br 77
(br 57 (br 100 (k 2 2 0x33479) (br 103 (k 3 5 0xa32544f8b28eae4ab) (br 92 (k 3 6 0xb7262cd254a32acaf) (br 94 (k 4 8 0x15e53b357552d2f1aca3) (k 5 15 0x2f4dd831ac931314951913e95c7c4324d9a508d651adca70a310c6b5b94ed72a4ab))))) (k 7 14 0xcd1846797a97c542be62679f3530a7668ad8a95250a4c4c47b669527ca2a832de93952679f2a30afc193d336c6b993d336a63353d21d06465476514e7c8f652a2a30ec719caf49aa64f51f495477b0b9254ce4585b99c7f264af16e2b90ea617254b1c672bd2626e2868226a6acc5412869acd4f457a54874191d51a24458ce5787f19cafa987529ccf498a71fc812ad069f))
(br 73 (k 5 9 0x952b6b29e962b92dcc70b733cb94893e72892e15738e95aa3) (br 69 (k 4 7 0x1cc4fd5e6384493ad75b99e18582a3) (br 65 (k 5 12 0x2bcb1354b731c529225895e539aa8e8af6696e2669faddae47d8ea3) (br 61 (k 6 13 0x12a2b375475726a99e6095e63d0c4d481254ad334cf6b8cd0e68a95a6699ed7ba8a1b2e2f1ac7f29d5e4ca662e5254c63aa3) (br 57 (k 6 11 0x1314941cab929cd735d2c224a55c95e22475395828713e6bcf42957267a548b96e5597a224a55c8b92947549caf27d8267a8cc9) (br 81 (k 5 15 0x2c78558489989728ca4a2e531aaa449f15e93ab45cb945b9525595a2957267b5c2b2aae16631d) (k 5 9 0xad4f4b10fec133cc7172608c15799e6394c4f495b18be8e9ae5798e63)))))))))
(k 8 15 0x2c72f25f330a6418e6b19354f467ab7190a633cde67171294de4e8bc542e5354c6671d09bcce2f4b149584544f9a2cf4b0a6f3b8bd0d112229e92a25cc122d625f98e14ab92546bab4a4922b0a52a11312959a29531588d74c65e1cab95fc64294c18bc94161b1a84bf29d9a33531528c19389bb354b4bdaf1512a5f9722fe4e12a35cf52f6bc4449b0663a86b18d6262b931d9a223153e57f1d5d8bf1fcb14f44558f4b1629715a5c863a525cd355b17294cc4978ca4a26e329036325263dd441a2e2a2e47cafc5fcbc6b8eaed372b)))))
(br 134
(br 109
(br 144 (k 5 7 0x1134d91d25d4259ad419c732764e50c7b4753957afcbb) (br 138 (k 5 8 0x9b44cad11b98a26bd2ccb71252b64e4e55ebf24ebb) (br 141 (k 6 10 0x2bc8c89c9ec89a689ea7d1d4e66227cad28ca791ae498a9a7cadc5791289a6229e46bd0f6474b9989f2bb) (br 147 (k 7 15 0x98a464ba6cad2244e49f98a464483bd1d3921c8327d32428a13d8af56afc9109c8be28cc4896a8d550e4648d1350d393d87b9789c93e8e9228901bd3793adb66c1a867b14351d2297c8d46010d364aa8c79244afa88be7b22248a255ab9146122a32fe5e92851912559c4b156af41f24bab4a14884a942992b55e28c49ab572bb) (k 4 6 0x4744c546b92aeb9a86a5c5d1f)))))
(br 93
(br 141 (br 92 (k 4 6 0x13d2c42bd264f6867b1364692258ab46ea62a3) (br 107 (k 6 11 0xb71ec9912a0bf31136cf4c95b6327e38899909314566e93899b1a0c13641a6495988455367e218b76e99f530a92b491254824bd35c5a3a41842936cf1ed32a3) (k 7 15 0x4bd114e51914bb0a32c293331263452633b131245975094e9e851a455b1d2729e888a6b630b12547324d335320c33d154c906a3989151634454d4c96e2648351cc6b214731a28990cf6d4e4ad2dc4c4cf4cb43531ba7ca0e764f52116e4c99ea31ae3a9b1525093f454f922aa72853229c834f4933d93d2555aaf))) (k 5 14 0x9c8b1b5d5349d431cc9b2465e994dc2af5350c8393a6ead2dc8c9199ca8b17))
(br 137
(k 8 15 0x4452f04dc8da14c5aa92a2226cdd28f31262729aea325eae5145f95e9192ee512948daaa18b39292ec91295bb5e960ab98a96d550ec721136ada4a2f45f97b2928e6b9cb314d696bd8af47d2148ec628e4896f31142c0a63250b54968f2126290d14f9ab872ac6bda8e5f150a32bcf633c97222afad8bf35e961ed062e40cf47324e592aae3265e26622bf0b9516225e94b92abd362b45f96a2b573110737295a4894657b54394ad5f99f2555c9c8a97a5c8b93555e23a732bd6e2e48e9ca7f678b12dc2a56edd454f92f4b7a3e9795293a2a5eb3d4613b1d5924cabc57af4b733c5b97a4c99ea33d8a3354b735d060e642a2ab72bca34586ba3eb72c46ea763951d98ae49aa62554ad7caf45cb3d561ba98ae454a4e5bb240de735b4a74556a5cb3d271b)
(br 89
(k 5 12 0x9dcfc31c9728d114d85fd439dac65fd4398a3ad54455e6bc84929af15)
(br 157
(k 7 15 0x2e4b731caf35cc62987f33cd72ac56abc6715e7cb06218ce638afb998c35485b38af33ede93c8d36354a733cb719eab398b715f4316f91a6cf62a46390e39aac8f2bca735cd514ec92dd0616e7320c67c8d171b)
(br 85
(k 7 14 0x26257a3a9b2b44a8a6a0c9956a8a2b63a5788fa0c4ca4d36c72dc20da11ce4e4d8a32dd5ebd15e2a67320ca35bb5c484a36bb3cb2ab25156527359ba9655655e58d4336931af91f15eacc9ea60a7a58e7592b29e95b2716339465319a898a24774f4ad8b93f4c439a1d3d1ba98a8e3ab9)
(br 161
(k 6 12 0x5456f2fccf61ed6ad8c7a5c9ca5cfd21089578af6a820d5b56c9d1d2e48fd8caf638b92bd6e16a53a625ea1d9f1b)
(br 165 (k 7 15 0x131123272e4d715e4c4af35ca2a9c4391840ae4bd31cb72bd2735d4616e4298e244e527d473114727318af2dc938a6904af265176ba8d23358bd2e435c9fa9adc6ba4e5e97291a8ce71b16e5797a63aea4c8c7394d70bd579ae2bc9b5f91f63a8e461aeb731ee67b0c72de360af26546b758dae8b) (br 169 (k 6 13 0x25f274553f1ae5b86aac4954f55e27aaf2dcce5d55f21927918af15eb713127254a64af5bb5cba8faafb3d4649d595d45c9ae93cbc97a54ba95f3d3984dcc45eb5d27354c94189b2e4cf49d271b) (br 141 (br 73 (k 6 9 0x2e44ab5646b1cb715a3eb3c5c84c8eac92e55e2e4ad6789092aaf2e58e22a538e7312bd1d5cd6e9b) (br 69 (k 5 9 0xb73248eb1ccf0549224e932a31cd6e22a44ad59ed7) (br 65 (k 4 11 0x30635c9c93a6c35abd1d29cd735453b24b7) (br 61 (k 6 12 0x4bc6b945ba8cf2de3a4c89ca7eb70d6c7579274bd3155d3d51535d98d749d1d264178feafb98c791a8c25467a8eae73) (k 8 15 0xbd33ca72bedfab6c194eaf15a5e95e90b1ca6ac22a527a891daa92fa2c8c6396e26aa2c8d5f7312219e8708954b1cb78e8b115f9ca9cb75c84f95acf11163c74b9939754749910eb92c44d877c1ae6b76b8b717559eb6dd17a5a96ef922491a7bab0f92258fadabf9760c7f29d5ea322a4289b60c58972d749c6e9f244abc8ac8d466b12a908951e6c615e5ca54c64be462e41aeae8fabeb9add232ae8eabe5eb3d4673))))) (k 6 11 0xada6835e0c5ee8ebf8887ca745ead76361e5f270f645cfc14ebf2c4af31d364589b21ca72bcd73dc844895e6bc5525)))))))))))
(br 137 (br 141 (k 7 11 0x3990a8aa96b71a295935aa9611572b928ab56b04b5099ab546398ad2ad2b5a936cf2aab1a56568ab23caf2dd0624a989235558cad51af426ab72a4b12552216e93a6c9536ccf95a3a2c6951c579aab3457892abe9395aaf215361535a6beb398d7125ebd24d6e26d9ec9) (k 8 15 0xa5a8c972bc52d9267c945f99f1112b50a4ac10bd2fccf324c1928cf2fc6baacdba18d733cb515ac18886b26cdb97c9c3049d9d96ea592f47d6f52c6b1833b3995e23a6b28e8e8af569ec2de8eaa9ae56d2d462876b24b3b4ad062dc2b5925a8ad60acd161ec57d6c8b4ad2615e5bb04cd6dccc99a4211ead15a38d84b0b4582514a5d1c6baaabdd052b28f271b695abeb5aca516b333928a3a9f5728b3349e5f15)) (br 139 (k 7 13 0x334d72c25691d92c6c66a8ab0a52254dd2b66654d45304ad9d848662a54ec959bb27474ad2bccd8daec15aa5162a5c9c5ac745a97660abc5698249a1e36254b14c44aa951d35e56ab08ecbcad306662c6af35ca54ce46b3) (k 8 15 0xb1a8c4c672c718e68a8aa7d2d3f48527056c9d2f5f892c9d82db2ec14b2735c8b5592e35ea691893a969cd4c815dac32b18e36d825a92a5d9a216a52aeccf18ed19885d96b31578aaa62c72ecd18e8d1a2c6c8e95e24b2747db6558584cd97ccd760ab4cd2951576d726c55c9d1d3344dd4593a3a66b6e562bd1d35c6ba52a286bd164a93a8c66a4edb918296aa5da73254ac95a6e2ed595fd2b92c9d1d2565e98e57aaa9bb363715)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, true), (132, false), (129, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, true), (132, false), (129, false), (135, false), (105, false), (108, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3.main
