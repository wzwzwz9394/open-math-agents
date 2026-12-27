import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3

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
    (hsym : ∀ z : ℕ, 112 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 112 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 112 238 f := by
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
  have hn : ¬ Goal 112 238 f := by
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
    ClosedState 112 238 (0x80008000020000000000000000000000, 0x20022840282220000000000000000000000000) ∧
    ClosedState 112 238 (0x80028000000000000000000000000000, 0x20022840282220020000000000000000000000) ∧
    ClosedState 112 238 (0x80008800000000000000000000000000, 0x200228402a2220020000000000000000000000) ∧
    ClosedState 112 238 (0x80108000000000000000000000000000, 0x200228402a2a20020000000000000000000000) ∧
    ClosedState 112 238 (0x80008000000800000000000000000000, 0x200228403a2a20020000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 116
(k 0 0 0x0)
(br 112
(br 144
(br 156 (k 5 9 0x6796299b34c149414ecf57a225da76465116094705) (br 93 (k 7 17 0x56d2f54d234cd7f15a2b60a5449f2bd2517c56a7a57628abab4b56785ec3535293054457f688bd2d49697aabab53d26c2f370692f66e270c196c6294aaf1a42b52d84af45aa0b119b91c82a7b6718a13e4892641b155eaba924657a348c51a50560c9c62a9d1b) (br 79 (k 7 14 0xa492a5696a53963334a49290626896c1488a2488a5b0926496c66e24f55b2d73754c9bd3c57cbd274ceaa16e23ccd6729c9994f371272746efec505b2bc4d6294e58ae49485892a9728c915558abd2922d58a44a7a224c5244b594962d1) (br 86 (k 7 13 0xb9abc49aff570e6bfcec48af4518a513c8d28d136520a415825aa365b9a25e8895a49962ccc5eaca4b51b99ac4494835c5556297a68cf49da36c6ca44cc99d5cee23ace5952d033aaa4d3b2777f9b96ecf) (br 65 (k 5 11 0x88a66c52b693a4699d54aacf4246c54ceaa5c97aa74a4aaa6620a92a23559bb3c49d33aadfd1b) (br 170 (k 8 19 0x5954154caba9b2327a67a473f27a94c9c94cbd331092e49bd6d656288cb154e9e90d94a66334b54fd234cd9e1327a67a1a27ac5434cd84a0a245534be22210629cc8bad886c1ade3f891b1526b293748d9e94a679b2f6c1aa691a6624cbd93dfc48d274bea2ad8cd9ea5248d9e416662f07b6748d54d6549a5a26667b3a9318a99963494897a4b53f33d3d888f4425274bc48c4533629a2868b13060a4656a2459a2d59e4b0916299a4f4cf8c9498289eb152933e2259) (k 5 10 0x4ceae9da2257b1482ac462af43358a58b048ca7acf)))))))
(br 134
(br 132 (k 7 14 0x15ec5344a92f4a128e5d94e636524b5492ecd5286032f0c5a395ab1a02aa99f3d18a3157a609429511928e97a7e2b6e691cb5492bd8a28e53b15232757a17b270dd3729d7650a8c29cc533d25a38cfaa9472852533d5a4dd270a55d4c5969ab2f49602cd) (br 150 (k 8 15 0x14a4bd522668295c3736aeca7025105462dc4195aa34eaea51eb2274419e8b4aa28929269146998289fd1c2bcae2394ebb404f2c50796295abd2aa5d8a9cdd3348e7a61ca72dc99cdd2382b3c9ea6691a4e26683267b905c8c9066f12d35a389d296aa2fec8a4b612a5594655a0b4b02a5aaa4a5a551b0a2444ac24914a629427913f4dd1399157bb85a4bcde49ec2a92e69eaeab0d2602cd0f2948ba4cd455a4a9829295699ac1) (k 8 15 0x1113449499e2edaaa9244809490898095b3f92815b4155525c4a9333919238cb342792a123112be0a2b59ac1048c14a3202a3906cd136c2cdd5992854a0c06f7155666912ee4694d445d901998a92ec5697773564bd1774955e464f52f28e622a58952559929318cd14314a12f49504aa4c994058a9da884eb168a5494758c75554a48d3012b44515e2757b2f149809ec404ad28a92526ab65049d1e7a8095b89668a4c04ad314bb27daa28f2f09f24527053358327)))
(br 130
(br 104 (k 6 10 0x2b641a6f3d18a679625dc8c2ee1249d6aa2c6493ace2ed7f20d4249c97578a9336931b2ba13da3ace4bad6362354d1368a66a1311) (br 154 (k 6 13 0xad53d335444fe328d88d9e5094655e42523466764253326519889514cd01a490196b1484aba5aa5abb4c488a5a8da9ea38a4ddca751d114b54f99a6e4de46cf) (br 164 (k 6 11 0x42448d11495194890680b3c48d2f4b66e53aeca885dcbd3b4dd238492396b144cd064e53749523544a3c6d4524a8dccd224cd374b49da8a8dc6602cd) (br 174 (k 6 11 0x4de724dd4799c945dcef1b26f23099c951b48d9e5d85aa67256698248d1b18d84a0325628629764e59a60abc9797660c46333f) (br 179 (k 6 16 0x9cc95472122ed0996cdc4f4ef1b14e0889deb61dc36a8a6f2bd269b94f0151d9a27696a4d3751c48a9d8a31547609773f24a8cb3cb7) (br 184 (k 7 14 0xac92553666a3cb5692d3314bc92ce54542496ae72319a5d982678c13bc6c808deb12b7aab012c4aaccd9a1518496b2548d196294729d7646d234452d609255b50125a84a473761c4cd2280a9c92a328dd1d9f3f) (k 8 18 0x46d2748cacc950920319089265899ba129189eddd878d898da467c6509092a630156d3d9392e9b9b67fad1094ce7e4ed2d5650928a51a673f409642c58227f092d5516296e67a541399fc950946d236789333d765b84fd5b2553d9a2b582a924a97899c965aa2a12918778d89d29c84a5ac525a9394e9baec9db02b295e88b046291249c7725d372a5264e96225a5953b349bb76a392353b3e7f9919a629824cd6f56c4bd5b4ce02aa9deeed38c53070e4c5254e49dcb50948cb4c654e5453d9396f8f1395d58164d63544919ba7684a4624b475dc778d8c53046697667982409524a9271dc973684b9b4b78d0bb334c19c859466b24c952b50eeb692e2a54f6910151d9a48d8a5da8e7f8527e8d9479396e404cf5782eccd3167f251479fc6d19b284dd27808b18cb34cf2dcbb509371dc6698246d8a972de237b)))))))
(br 136 (k 8 16 0x314629aaa785e5759c5da7a96a73371aa5e9dcb70bb1533d6a97a4f4bd689825a55146cc16290120c914e51bb38d5494bd316b25d16a0754ecf48dabb0126ebb27b676a8d54b59e608aab5525ac9e4274aac258a5c9195a879212912d57a46d9e26e8da5ec560a542bab52dd498089d24509091538a7a3cfd6721349629370b911ac52bcfd762129693ac55ea8c97a6e99a5a4be32dea764952f4651b41846aa2998fe6299f2518aa28ea3f93b2f1499aa5f1b48897a5b3d27b19346721529ccb454ab3250a5257129c8f2accf4a6a5b1926e92dec5664ab09895667a53633711474de7e9ca376713f96a4a99a775d14597a6f492729baca8cabaa6b4602cd) (br 132 (k 8 17 0x28ec54a4bb2321aa7d574a527494ab4a12f66a0da468489f48da4b14bb15a4996e50976a50da56b5448aaebd9288ca4b471776518a4e977014a65ab101fd634faaa5694948ac58a18ab15e8ab95b25274c567cf42369fd74b693b71162489324ecd448976245354b4925baf58a23291b15a21b48d2752346d194954d176a6af52d2025dcbdaa791498094e4f51948c6913a9327aaf6295a508d52b57a3158295147147a4c9ca4c952948c53cfd8a5243f25a5b2857627a5693d1dcad92a324953594a46c55ea8c2729dd253f5067aa68b9a8e28e7f0127eaeab48392841a7256c9e6a28e9ccf4d55344fe0256c965e55cbd5253f27ab293f80c9e5a18a751255898aad14e8325e127575eca3a8d695ae7eae9a3011255553951ca79fb3e322de1b88e5396ecf28d519188098a678b7cf9b636cd) (br 145 (k 4 7 0xa4c9caa95b3f1626ace4bb14e5ba36cf18329) (br 140 (k 8 19 0x4054733426a98a4aae88227cf4a32556a4f4aca7a58b14cf968b12558256d47141536025555767a7a6368e24cb133d5b2528e9ecb59b3f09127a98a545bca751d8a5e976a314d25d5d8099e9ea8e2ad5a2b65a9ab367f450cd33e6a4969225d570b9304bb33d4e344cf3bd9c4bdd46ce8ea6ac73d9fce45095e9d97aae892a9b012b547668bb6094f53416e8e569762aea3b14b92ee0294cfc5da52314bb1b6034920266cd53b9694d574a495f3d0c19fcb466cd6732f13db9ace59eb6a79671fe5e252834e501cb85ed6d2f5b94f58d5b4b84b8aebd24d654b54958e8f1b0a72c59a16aa2a7696b14b915e50aec62af427696c04b1498aec05392454e6293ba39474eeb6cd28e94b067e4b4c1354929064e92a6a98a809634fe7acda481d4c566a724056b3d16ad5515a327) (k 6 15 0x51ca2a669c97761d4749d6750897578a92d54596b34b92ecc52e62d542d51333152d5159a679766ad24a2a7257a52d1))))))))
(br 113
(br 114 (k 5 10 0x2f47b26cbb0972c4ab9ba8250e46c11374b52748cfe6b92e5ab0c2ae3add) (br 110 (br 97 (k 7 19 0x5ad5b1428b24e2b92e5b893a477f65c8f4df3e247394b509c8a544a85bad896b58975585c458f62d5394b5094a9044dad6558cc2464e5b8f24f07b22d2d2152a5d2f6566d64d9566b24e56e2f83232948ab93d9c8c909ad91711d3725d56b5cf44e91924d22b1) (k 8 19 0x232a2c04a922eadab497a3281a2eb522c56c8cced6b0fe48a6c8b21286a328ee7c8ca22244f6245364f4a92d917910914d9178312d8b90188a1a8ca3b7512d8ba2294a328ed9cf2206b1a4e9ba773d35896c5d0307593a670d4651d4a81e6769491e4ec6f27116b5a6e5729cb7519454b48ca74a958b3c27555475625a9092a5aab909daa3270aa57ccd223c8bda46ad9569dc9c51d0c6313d28d162d923ad9567f2de7221428cf28b16c1e6333b2ae5a2aca35aaf4a29119c92784892a1a91a3a9ace551206b524a5b9ab092725aaa284a07832064749f24cb72f4d52667284dd48ea33673c8246b235ce5034cc852d4ba575512225a92294a3a91ce54540e5e24e91a068ca748b16d5151562d1)) (br 104 (k 7 15 0x8aa846f18247672a891d4d4d599a068485eaac8d2d697273235048ac667a22aa125c8a93d91aad1922e86aaa8ca06b5c190d50519ba8d54748d22b192d6ce791513054524f158c93324e9ccf6466b0ad5591a1371540d1d49d6a13bd0ab65793255c55254766e49d3929257c7646574558bb5ac548aa3b518ccbc5592e50a32b1) (br 106 (k 8 19 0x3041eed64da76d71649f12a4f52f4cd1792a1286aec408a238ab5210a355e5a8aa064ed0390a8a524a240d4745ca3c9c51af86325a9097b485aea3a02799b83f9e54527693a6f214bc8e17a5cb5ca1c042364e6b94e0f33ba395b97a2ebb2d88aa42d72428aa4eb1aec3ca2a9f3295b45cb1c9c93d0c4fc0cdf191aeaa90916d3328a93a66950e2a0cf48ccbc9ea332146a73231359b9154d65e98915938a31e4958b8459833790a1a4850daa8a1a6c81a2a86a5e90a876b1529aa8698a4e8ba433b9683ca5e90b5c90d544be2aa2a430127e3222f39276d715e9f2b48b91a844f95a3a881b5c752b5362d884a7c1d52a90a02c12b676304d7404ad45a5c5d84faaa809771948d0dac880c651748eea2332740c80c5ece25b254c496aaa5dc644ee6e56a33019082dced6b26e93a6c53aee5eb5) (k 8 17 0x8d5589d67c54bb02455650a562ac308ecbd23254b16b94251a948a8909fc3711c3fc9d5650915275454bc952c4389632d07f96922a28918aa43190e237a32469265393e234894e89f2dc9348916ab07f5ecb78aa428c895274bb2ac8b96a85ae22d2d23b1967af42451d2559e156b5b0d7a51a5e5dad4809424944d22a71524a15e85ec5501568a125cb51427b20450a4c569768d0a125e2a5eadc5ea652a2b49697a8e95a5aa56ce23ab52749ba32465425aaf4b726e2f56e53aae5e474ad2e4a0a5b2508d4956d5aa3a56a5b0115551d2d5e90351d015ac66424cc911334865a91ab4486322765da365a4951929d56bd5892d4645a9192d57a4996e2dca755cbe1ac1)))))
(br 128
(br 141
(br 107
(br 114 (k 4 6 0x3445da6c969ba55942a91325898743) (br 104 (k 7 14 0x4150f0b543ede2b96f59cfe998a71846a9ac7f07b53886359b450e0a8c95c2c59a52a2a6ad25332dcec1fc9d9de0a414ab5a9494961e4d0d5264b12960a55a1e19b054552529682691053c82646f9da4b05469062c5054b905286d54961e294a95aa143353d4a60a3361e5a8b55a5521625b93ecd2d4b8b563311) (k 8 18 0x3ba2296a6c3f93b5150d67464a493b5d45c23aa928a999e853aa473275539789d8289d58adc52a868c95226d194c91961b1c5e539a88b0d44a11423ccf55618c9eaae8627aab5483ab74ab113054b455d0c879ba55aa56206b8295696a353e4f488a770f554dd4152d20a87906489dc41a0a46a256e43c4fcbd6313f4750cb722ab1292888ab444b1bd997a2cfd5d22258b1d218cb344c9564a9394a48d27688aa4ab27d9ab51218c9524656e2dd62b92ec828dd26ca913b19588a9a928bac51a20a4ba3ab14c826e7626d4288c1490cb4b9a22a4a43194f86edcc4d94296a325b24282c3d6ec12926684d96f2f505394ed43494b498f3d828a1136a8a873b4456a25e9b06b97962771633d6e95b2b6b9d4d43223672775d31c9dc861e25e92a9a5cd679dcfc16c979d85b31cc397d245268e534cd4f5679dc8632d5)))
(br 173
(br 87
(k 6 9 0x1aa4cdcc95444418c3af897c86ee6bd5fb3a8e4bc64a38eebb8cd1ae2f410cf30e7ab38cf66a5edd)
(br 136
(br 114 (k 4 7 0x93a5f0525d3118266aacb5) (br 110 (k 6 12 0x774f4972dccbabec3a8e93d24a3aef7127b6724e988b79fd744cd2782abeb8a9b53252b3a7b17272c08d22359a5296ad1) (k 7 19 0x2fa346926d525354a3ca2a2a65167ea8a7299d7497e357d5b54d6084fb44a55a8b12d4a55d98667c144bca2aa3274e60a4f56a45e1e4fe32d5127544688eeb714568aa60a4e4a95056a27305af8cbadc471c5895ed5f0ee68aa61e524a4ce45268a6ac9d2f31a51e7aae9294f541a2cfe32cd0974bd2949e0a415065f49f92e97b354d8c96ac5)))
(br 164
(k 8 16 0x2aa3556555506a0ad23352f4b894c9f0e4bee615a68d9d73af83dac5cadd19a29499505292c5ba72aaca8abe57d5150d865b939679732b55f22f51267430eeb7669762dd5127ea0d7d436a8b1abea1ca5414f55312e63ccca8cbda212f332a32f1a58a57d4372c144192e558c1374b6305424a5212d6af98e93a0c973b9275ac4c93e61a0c6890a5baad8725cc392e55982a12ce9396b4fd274192e77d18a2ca56f50527b18c761c97abf27b992949e871927aae95a5588b98749956a9adc8292a5baab7b57d4328b19668b7262cf25ea9b1cd16e8cd609055158b0f)
(br 80 (k 8 17 0x22b7348446a7ab99739397354b34b99734f59b552ac4293a2e68d2e6a966c3c5067eb2c6445ee6909291c4b9aa51966ad45a90f4659ab918b16f5f25cab25f7382898a677387a32c11971deca65d7f5cea6b882a6cb3d4162e2dc54ab477b3b7482a825a96e5c9764c982e51058baa6b39cb8f0f2b892a9090a54d17609622a4ad669ca51c4ce0a61e9b535c494aca39c5c6a99a2a53f568ef6726266b95ba19a6ac5c354cd9ca5f5319b21878d52e44a67ec119a5cc863381) (br 192 (k 6 13 0x45cc8927bd93f0525cab464dd153469aa6098a4a539152cd354c54f60a4f505aa9ca15aafaaacd2e4e55589133459e7294a4cc6a7e77395ba4863365) (br 59 (k 7 15 0x57d3f3946eaea62906afa7e729ec6ea1f532336b05ba2e2f5fe0aa09ba8c905464dd355061ab7f20c9f4b85153dd9c855d45d5387892a9a99a5e2dcc733e7b0519a978afc952f82d04972ba5067f1913d90aa68bc3c98a5eddb98af9065153db9c145ce0b412e6dd2a6b9c3f3a59d532a6b3d7caeaa69f9318bdcf1e93) (br 178 (br 52 (k 5 10 0xcd19a5495f6098a72c1445c97a172ebf89347ace72b745b98e5d9826a98b0f1aa5c98b19) (br 114 (k 0 0 0x0) (br 45 (k 6 14 0x10525d12b9a7acd504ab0a92dd9b0f2e4273612ad7382a1ec120a54e1ec527ab09314bd7fb9b74b38d53164319) (k 8 19 0x879174fee67b2aaa0a336b19a60aac6ed4c8bacea9e3ca289488325d1256ae7050cf31e7e9ea2f4116f0f668b75cd0f25c82a2aab20aaaad5196089745d7f59c8f6e88c913051d4cf6aa4c238638aebadccde2dc9f30d2e45c49b1c972de1e152cd2e417e0a94b042b5d5560711759ca2a8f214fcf6414dda9919b58c133ca52e4cd5585b8ad54b348cb1484a32dd1192260a67b55261503cb34b52a4b9b04c582866aea41c155f558c13161e4fc6ac5e82485153555d316322a4b16e88c465aa9299a6e8b9bab16374cdaf9066285ccad82a7a2de1e57682cd20a4ba325596ac122ebface47b748792ed5498c430cab8296a465aa4644759d8a4bd676e8fc2a6c5878cd45556242a2a7294b049396ecd3160a23c5ba8e93d4d17575676e8b72d317576824d)))) (k 6 10 0x639aa832ec90a7e65e2e3055f4664e2f25c19a60c5e0a4b9278c84cc5c975aa1e5f0de2a52e2b9414cd3d8ba4f7f))))))))
(br 179
(br 135
(k 7 13 0x4e46a89329e9a29eb2c734449c5c68d439c862c454994a4a1ba62b1e5b4706ad7d5150e7262849adf434f565928a1adaafb34a39764cb165b53262aaab29c866ceec52ecc3a4aa231551a98a7525a2344cd294d530c8e2a3533468e0478c98a54a9c31af6a898b472ed8f2f)
(br 110 (k 8 15 0x22eb1264a519ab72d494a0a889325bb1c52b1445d26b7a8ec30fe469529396e51d8ead02b1bd26b794e292d518ea530e0a358a530d9a24c431ac275c4609396a986330f66196c6f589dc555225a92d444a130e55a869328693a644cadd8e51d86264b16acf433556499325b96a2c58a27693b049fadcb56a9476191125e96a052926482b0c97a4e9eb558f191559782eae6a9cbd432bb292a7274e6922e6af8b155a9c2a54e8b96e932a6a1dbd479d8a6a92c12743ece4cd294b58889357b446898ae5) (br 150 (k 7 15 0x58ab4a998f05454525512935357d3b51d1990965465392254d6f5af233854558ecd2a660aba4c956618cd63976b5242484c76694ab9119418b751c7770543494ad4655d5251a5ab1428eb52c48d2ad8666976e5) (br 140 (br 98 (k 6 9 0x5b8cc4c95e6191c4853e4c9256a986831119fa765b1212c6764565e929112773f22ab2d264e16f3b4bf1e8d186b5) (br 106 (k 7 12 0x2d33b51d3d081a6ad32f49c2d4ee16c832229dad54e5b93bb7976a3cfc1e6e6af8b6445473792f4194729d6ad103bd34a797973606be14e5bdcd5f9d8cd91c6f57e8f2112f49e925aaca20a4ca4c3372cc35092757e22c7) (k 7 19 0x1114ee7e57c1549088a928d0b727d1b4d1533d1b4939f423ab4af8293ad12ec82b1ca4905274b1688b15d8d163c54345212ae0a949325d98eb530cb91898884451638a9c4f23d1abb853c444f1be5e4464e4458e2e6a1dd58f2232751d3e18549c153b445295b9862849da239f19353b2ea3dad62cd))) (br 85 (k 6 13 0x8e92289277612b4524d245ca72dd2688b4468b1c486ca9da220833b6898eb530cb909396f611499da22d124ead82b34e5276729875f) (br 80 (k 5 15 0x7f0895cd851272730a712b4a9669215b8cd6397605b66a4d86615436a4a1dcc6194cad60c14e5) (k 8 19 0x1394f44a9ca9ec44af1591d64e62a2eaf9337324eaf98b3b1322d4ad0fea394ea51112a48952a34488912d54a54a4c9916ad524222552b168894ac6afa860f29117d2657e7688b456e276b295f2729ca95d91115a4cb54b5639861dd172dc298e65cd9350cb62949f5a8b7238b727cd541a9c5ba4e4a457c9d0650c8e37efca4a529cb0e13ae3ab2225b9aa5893f5254349e5c50f5650c83539ac97a2e5bae2c3dbcafd1d9a2d45b11c6f28b872a693a8a97dcc378b6af96f3b1a24f986af30ab99a3116089513b594af3c93e3361c3ba225791c54d432937361ec25870a1e5a21fcee5b186b51112be5e348fe4aa0d8a4f5cb05)))))))
(br 191
(k 8 16 0x1510e55493662aa32d28296a8b254847298aa8cc418aa8b1e82334c1315cabb8b4a6351314b0dde2e485178eccc5166654d524c53345ea24cd2d4c43362daca095599a8aa4ab35f282bbabf630dda4abe62952292b8aa654a9f0e3b9212b290b14a918a1a33d82a2b518bcec8b9ca96a9222e72d052d51549afad627aac97749415179dc9c6e8b5141a4aa654ee6ddba85d69254a13731654ee2e57d0f4b69251ea643d2d54f3ead21e43f3e896689c90a93ae65ce771757451d9ab49865cca76e98b49828ab276b9a9294c155519e6a94f0fac9530a98bae2cd21e6ea5ac7574b92e2aeb567a1338ba4f053746accf8bade53a8ebdaa73b6044ed1d4a60aacd24a392e5aabda2162529326788f730a12d4ee53d7c969365a93261a5dcb43)
(br 197
(k 8 19 0x115534ac984cfa3d2421ecd3051268a7aa72deafadc5ed9fa38cd566bec749d7715ec78d6cf997af965bba771719ba4b033f126cdb946796a107052d50f8b85096c8343d2f5b93f6cd9b5ad8e71d87264cf07b9fa92b193f5253d5d882d7d43d5c9cc3a7eb730e9716f33e0a4b99f5a94357e1f17239175dd2757c08eb79fa424f0b5c5e6693e7c2f6b2ad7494fd6e15e4f2fcb8bbcfc50e2e5bced27087c5e76a19175dd7b5be669082dadc475ee7e6b27ebb90690a1e5ad8e4f162cda765ed915dcbdcfd6e5264f2f2f897ad4973750f0b2cbd6350f2ed3abe5ad63c3a4f4924e5bd895455f49e93850cd3750543e937b127a4b1c274a92c4d5334c18292e6457b6e96b3f12f4ee0a9ea5a87c849098e344348f2534f4832cadd25d2d2670f35d754e1baafa5a9366dcb73)
(br 203
(br 185 (br 114 (k 5 7 0xcd2e4bb20a96942b71ba5092eb10fea1a7a93b3c6699eab) (br 151 (k 7 19 0x53561232952a43356e589766a9824c92e3349755a4f49156cd899304d566cab5ae93a314566a92d39326ae64a686aade9293e3c2dcab35497a6931a2dec414b516acd9f9725d8419773f2aab6e6daab5dc49f955a28bba696143ef62d37b2250f25d27a4b448c8b6963199fac296a62b5a664b4a6ad305a49054b50fa2c843146aa0c4c8eb9b6e96a49e0b53) (k 8 16 0x4144cda33d08393abe99a5acd05eb192e5dac45260a8ca5b2111719a58cfd5f17ac65decc4fd7745e6698a439b26290a5b53066a4d115266696a6293aac2871d9eac619a9ed4e5a0dd4b48366a0b539385cc5ca70935ae2e53d257b9985acce439f0b59fad6b1a862aa8c96155682bbcfc6a963175248a941b0a32aaaa29e93da4d8d6b28aa4d4e4e20aaaa7b535265a143534fc52686354b59fdd4849ab3d9885260a354b18ccfe4233055943334c450c867e4c4a0a3298cfd5d3448cc86ee87b0e4c52126690c3d876382e29368d0cb1d243d88d284835dd2655cfd6b1ba5860a41d4e4e4f))) (k 7 13 0xdd535154b51d2d4b9354509153556fa4a5ab11aaa08b5466522bd0f2df4999919939495bd7754e5acd19e938cf3148baf73927e27d755349eca67d6f514aea8a51d3f669bb3947529a48c196c142cb17bbac66bea66896f57a5b3d2923165ab7a4ee5))
(br 209
(k 7 16 0x1172dc41c9ce530e4fd634bd536389dc14c543e2e2edab939ca470694695e335424fd6a969ca2a4c549c692bca11aab54b493c6506394b74b497a7719558b12d52d2ad2e0d64865e61f3f3b66d5387a9c11967cfd2f58c9fb12cdcceee19f3f67d0f58d334ef6ed39a7b793f58d334ee2e29d3b939ca7709db4433d6382ab34945d53a3a7e71f1e2bd2dbb868ddd47b79cb43)
(br 215
(br 185 (br 114 (k 4 8 0x5498b2f57d6f1b32ae82a2a7a97c9c93adf43) (br 110 (k 6 12 0x525435456315149e92bcad29ed551919f57e2ec3aee19f054f64e979cc99a4e97e9c9fb5621f050ccc3e7e769988ce1d274ce5f7b12a9799ab5) (k 8 19 0x662389f2dd070543c3693f2d1275ed214b50fd5823c14972ac90c652d30f0f5398d67d7b484c3c64a1c3d2db79175de66cd1195ed9ad38b7238b129512c70a1a4f4945c969435ee1f5366b3cbb19e11da9a2ecf27cbca959ab525a2248ba7cb72accf66ae4a2a2a5693d2a4cd52a4a4cd2f0698b96f3b2768514e418de558a745cbe9319b112be0a4b91111154972a52bc5ca7ccf5a8c3ae29fcec888b766b12bb99958c9c9d95f2116a9ea2b2f8c89da43052d4c54961ed110543e2e29a8d4449da5ab891750c1496c756e43c37a1e198a246c156214288c155f52488c6556c119aa28ac9e57557ccd4852f5a945335212672522ebbd0cacb12b4cf45398f498292f1595d64e4eccd5ae7a97d24c70a7939629eaea5365f3f30e63a5ebbc86322333b495634bd3350e1ed5))) (k 6 12 0x10f25c96d4d5f63d3f149afac6c9af6cfa7ec71bf2aef6c9906b1c9cafc5c3353da9af6c0a2f77066dc52796a92e5))
(br 221
(br 185 (br 59 (k 7 17 0xcf5bc5160a6ecfc6eaaaa0ac699abe36705374b571e7e66c6aa0d0fc7c5d2f25c3767ea736ec724263a2e97e9c9fb0a908cf985b3a9887d4c92a633f67896d4d5fd5ddc12d5b8375327c631054bea6a4a0d4f2719ee5) (k 8 17 0x17b63d536accf27e5dac77743d2f1ab15d6f2ee7eb1a778769c526de48676b18b59fa862a38f99c5c9fac699b1c505b34ed7720a39d4d43678a120d77271064bb94afa6688a1e97a76c392f50cd3a875f10f9da5b871baafa5f27a4927bd98e4ed334f497ddcc7097979569de1c5588299bb757e77279f93f4b53d30f3b4ce422226ea5b7743d6f4bc4f8be3f97627d0727a990525cdd4b449e7cb52adcaa70ae4bb0e4be4e0b6418cd2e4cf55a9c979f93f17d8e4bd3314e4b98f3f68af623b3f4cc4b54f3b909338b9cbc72a624cb54cca4aca5adbda75dc9fe1e2e6393b9395f10f9da5b870c5334b641c9c5593d4beee93cfcc72669d95721067ddcb731cb649d0687d4d4e2c4ab33dca2f)) (k 6 12 0x16ed5adebb96f5de8e93d4d7b2de5ed5357cbadbe8e58e4f490b71deca57a9257d7763a4f3f2becfb1e0bf471dd9fb1aef172deafb02a4af6e5))
(br 185 (br 83 (br 114 (k 4 7 0x18305374974b4b519aab) (br 151 (k 6 11 0x127276998abb7af6cd9192a74e93d24d3a629998eb5a76bba8b2104f96c8325cabc38975acab2dd936cd9bbb949585d36cd9393cfcbd8dd4157b4fdb393b3753) (br 207 (k 7 19 0x4ed8749c968a0a76a2c1466a852d374839392d5b85aae6beb78969ba0b8fe41c9f0e25b2723a1f5303fa84dd5dc8343d87a9b1c69d0f9da5a99a7a63b0e276a1b35754f64f4924a9e945afa5aa998e4ef0ebb8a4c152d5de6721) (k 7 14 0x13331ca9ac6a1ddc346bea9a932724f87242a9b0f6f06eccd3b43d6f49c9de1cafa678524ec3deda2105b7ab29eced4331c9dd7d27a48dd13eb296288a3acd2545176ec3a4a2ed9b9da670515f5ee4ec3dd46ea0b3d9f96f30ed98b1d3abf3b07782cfe426b)))) (br 47 (k 8 18 0xa4a132771cb1e1c93a1ec3e9cb1b4ec383715d179f8c3a7f179defc5dd2749a86d3eaca48498ae3b96fb761dbf16a87ddea649d776fe864f4779db3c8bb0e45cb79fa5ab19b72ad179da876f052ad4832864ebb19e5da5a2ee9212d90add0f0b9316de4999e3171f1715967b4e5dc9e761512eb2298c5c908e7775ec96a428bdbe6619f1749d775be86145dbaddc728282ddc5c98b1717bd5c9cbdb56c72ee7e6b2664fd6350d5316e73596ee87b4e4fd634ef0e2393354d876392d1414b6929dad6a1896a0a498e7b7a9b3cbba7ea1b4fab9393c19154c5ebdac6b715c93c3aee5d8bb93cbc54d434ceee97893af753c3adee5) (br 59 (k 8 19 0xafa43336aca9b3c9dad6b190543cdd2d6661ba5accebf172be182a299f0536edd242a299f195bcfc97098d7ea60f6b1999214cc6b9fb1c9993325ebed599fa72624c59e13d92a62cf9fad613167cfebeb191754d314b68621ed14fc60c5d2199ddcbbcbc4158234a324c43750fd9b1ec98ddcfced6357c635693058f6ae0a6e96b3f4ce2e4ed33e388296a6e907170cf4e27c994ba5f6f2869e882a7b3f50cd6063cfd15afc148286b46f4d2d19a6aa84b50b5d59bc8349c9c4993e5299ee5) (k 6 10 0x4cd2106b9f8b0ccd1997b1c559a29dad663e1c5243db34d16788ccfd495dc9cc3a5c43f5663d3f9990f67c5ce5)))) (k 8 18 0x21ecd2c45b94a58a92679865ac1482b549fa2eb78a4d05692a65be93054ecbbcb48bc3c5dd568793cbe24e8baa69da930520ab52ef2d2a68badf0f3b92731e9faee3b92e332ef9f47ab46a9ba45d778285597d2a9b21e57d6f51d275dd3f668cd5a9724b50f62849d75a4aba9fb34a4a5ab127e8ea5293c15bb6115f63ca3dbd27a4aee2b381525279fc649ca4e20a56692b8d1d170d2c7b3f279db02414cd57b449f9172acd1bb9535dcab4fedeb1cf44f6ca57d6f5765a5ee92e5)))))))))))
(br 97
(br 169 (k 7 15 0xa3a729ba4aaca0b0f45c25a56cdd2f4588b8790fd5b2672e2c731125692724d364dccdab897a0a58a6d424dd2f3b9cb7b5ac595099ba2e4de4ec7a9272d6cc5b2e6a890ac35157cc1e5c6e98a31551cbe2c26d21a4a237b3956b9b91545d2126ea0ad224faf16c9766c44a7b3782a9a8bc458f39445d7782ad2aaa8272d26b733) (br 173 (k 8 17 0x22aa8a932f11782a32a4c9ce566c65eca8ba6a72aaf3757ca4893a529cd259a5a972ab19a5897228373282af24294a2f574456a2bf152be28c9d2913d2d8c157c9d4d88357cd71725e66c35ba45d21097a7b2786aba8a8bbd454d9097f1ae2f732e78f06f20eee9792e4d539938419ae2f1116ea1aa216cad66889265aa1071725cad62d260a3353d2e694c855d45caf27a8bc45579b81dc9b88a43057284dd828b97266937505cb1113a6099a5ca855733) (br 177 (k 6 10 0xc751d37394434d672dacd7111b9a5a509ae72aac9791543e2e4dd2f25caba930fbd94931ce5b5893a52b7b34c112f609724359b2d0fc46517669ba5ca855743) (br 181 (k 7 17 0x12d2d50521a90a92524b6375367739472aac90aaed396ec7921bba5e5f25a57a222c256b144874ebbb6f7ba49cb3710590a1a72eec4366e4bd8e4dcab72ebc4be9241642728e59b95797121a3b1e31eeeab96e728e59be2c4dc4b49d2b60a6b254ab4f61a72dfc6aa528ea1a72b5c49d2927a4dcc582cb61ab384e66f7b6ad6f20aaca5e94cce924dd33579cb43) (br 161 (k 8 15 0x9cb2657eae8ac5d2f1ab0f394414d5315ab4ce922849386905354c1182a1266d5a7284aaeafa4e2e5249692695099354c5a4a5b05292499423ba2e5c98ab1cd9ca9b14920aaea5f154e482c366e938a155d49878c725e2b6b25898a6a8973560b490c1a49dc5261e24d623bd5c8694982962a14d9cb7b08ca743cac3336ad9a84916a884e69286b365a334b65a89acb5824249122c568c745e329eb348b98ec150972ab) (k 8 16 0x111394af1425896a5c9aa72a243064e639219b9ca771baa0abe8790525c49c3d2d10d879558290596b04b905d58a0a43499bdb746ea0ad5b99ca4b4a498ab160ca4c14e54f6fe2dc9720ac13544ba2edd1176e96a22edd2d5aad75fce5c585152d589aaaca7a82d2443e935d15f5560a9ec3462d8262c84e5242a4a2272dee6e9b1376097266951306923357731cdd4de5a25b731052c52fb9b04b93362204ddccff11729aeab))))))
(br 161
(k 8 18 0xd505c9ca60cb5573c8d535cb9304e5508eeb70a19ba1e9f0ee509726b9aa6f0913056e292c1589ca2c4e55c9ae43caf689812b258a7b5721a97a4f496a92c359ca15f60922b73948bb5cb6182b716a509dc3fb5e6e378c735e1e9325a6e90528e6e378af524b72352e5661e631154fee6729394c54119a689ca62c152f43529a4917414a557882d253f20a52c365a09b9fcb63b6b1058aa5e9392f535058785b9aea398e9ba4ce50c7395279bb9882b04e55091d434935789bd26d77b06b8b88ab742fe2271e6b8ba1abba530529a82c3e9245d274dd6b579ca4a5414dce5abd6c8ba3a25a87cbca4a1e96ac48b9172dca74990d2b53596c158225ac15a9ae5c917435495ec2c4a54a493a48c14fc71509494a65aad27e436936114296cf59a49d154346120a93dfc1ff566bc5c49c618ad25a2ab)
(br 153
(br 107
(k 8 15 0x9d2944fa4255ad44bd114952150897c44a14ed6a25f3b87b54444852848ad253b5589f2ad6a56c2354962d3d2dca6445a2ab9b89d9ac4b16cab5d61ecd10d264d587942484955ab04979769da425889eaad3b66cb45baa29b89d10f58a5ec12d4c74d81bc9743eda5490fa8a6f162228aa3a9bbd91143466a5f29454b98d6a4c5eb64b5354a42dd3da4a6b1527b179d88ea2b2f5645322a8ecf4b52c454a7acd55b7492a42e5)
(br 155
(br 85 (k 7 15 0x12d46aba4462e56c1549484292b0d44a4a5ab749ca6504a54767a2dd2756b3488a5a5493693ac460a5ab520a222aea3b614f4ad66b743362290a929696ae505ba4e532859a72ae4cc8c2bfa2e24ecd4f4aca4f052c6224552754692d1) (br 93 (k 6 10 0x26d2d4f95b052a6a4a1b0f20a4aa8421b110474dabd4982a1ed508bc150f2d53656b14909115260a87962d1) (br 77 (k 8 14 0xd1528d158c144f946589a30f0d182a5ab71a24b56297094a7da251ad487862add2eb9394a1151252c54f97b57d514994a5a89d4e56edd13e8eab21ed2d4745095e21a8be7c6b88a5a9f82896c164222edd495052a68bc3cbd96e8892d446a697589cac117f50a924f44e62242a9305182a120a2847f90ad48e23caf56d5129257972c58b86ea1445d42469ba9d08697d426e8a13747ea35b8b7222abab64b17b3055b88a92abd4ca4a225798d2ed5) (k 8 19 0x57d7b2852725a50adc9927c5b9324fa4edd2e4e516e93b545b93eb095ac51525b98a104772a4b7314d1278b749cdd3154672811a772259b0519a549623ba844f9aab52e4dd13fb9ac2c1057ae705234b53bb143cb0257a925256290b44e5bd82550f6696a5ca24e5374cf9cac13140afbd96edd394d25c9827724e6e9cb3d2f672982d1d58279dc6696a5c982893446e9aa44a8ce5282a38a89dd61224d139622579214a692334a92dc89355437bcd8bd96a5c9ca6aa24c50b1486f672b445ba4e72cf7167b10520b112359a43d62445572856e5c93f6e9115ad572bda23370d5ed5d1ec57aaf21082932a6a7d9b88d4f3e1625cc44d5314af55c9655dca49cad0c188aae5095ab7264508cd88aaeb122edd19ab93949ea428bb548baba86a42b0aae7295e56b14d75b))))
(br 191
(br 173 (k 8 14 0x2a6dd55497284b52ac4a5156e8a5235538790f6a855d8caf5459fa0b348ba224a535c890f54eeacf942558b1b3682b11278796a5d98e24e9dc3daa49d176ecf4a98a92a266a2b895a6e62537726a94adc3473244b12bcad31726a68a7327888669a32918f150c5346a22a4cd34563c4b2e9ac5e92494344b5336a26098a334ddd28c19ac5ca2a7a9ac9e77050336765093b54e935118b75276c182c8482a826ea4ae5) (k 8 15 0xa4dd4a322ea398e45c5b4fc1496c844fe0c43d6ea398e9339415ed52aab115cb70cd31d4a6f8286098e66c1541395421cb9918a5baa3492a55f6e81bcc74da2257b54e527d6b6b14982946589ca51d4925ca190a1e394c7cd89396ca491c4158e6f29266a34a112a51ad4a6c3c3368ea6942a4c84f77b26a43d05a486299b511aa62a0b99292b0d8cc18b92d90cec21a8ba6a54c15492aaa4c85825c89dcf4bd8f25c9219d94cad6692545d2166c13b3d585358ba433b1bb1122e90d25a272aac1a262c154143ca193aee2d4a163aaebb))
(br 197
(br 173 (k 6 11 0x19a45e922ad2745e2249e770522a156b788a2f4109dd5e2a938ab6bcd188a2e47b744bcb7454c749e928b92745e222e39f45d6f25cb79dc3c44521829bae5) (k 8 17 0x87c9ce52a21763db549f5a85b98f415591769c9d93f272dd472be0a38f7b4ecbb8785b8cda3f1e5a7291c9689f46a1e305173792e22e6edacfe4985a91d1725c66adcb9374e51bac7345560634f87e3f91cb725ce524c45d9a6e9ca68aacb62dd5751d2715c50a5a878b7344c555d27979274b557cf91cf621e50c9c87942c75de5c0be7a569a2344b52d8b92d4d10c6379ba2d92ed522e9392eb11054b48e4badc934d843e8e6396f1128493bd84715c971831725ab79d92d27a1794225ca656b34b90dd126b54d9492e4a656b046ea7612705a4893aab4556354b155d767297c27eae98f054b64a938c5293278a855a4d2d8e89395244c1454cb642524c7879caa7))
(br 203
(br 173 (k 8 17 0x12731e0a4bc851712e8b8955b9726397649d0f1ed176aa848aad22a29fc8515828bac162e129baac654b355120a8ab44bb21a8ab0497b161e45e8349093a2f05d78bba2f05cd82de0a9b4b92f49d17558b725d17b992f4a4a135eb9c9cab0ccc151597a5d17b482256f052d482a5d9f16e4faf89faa32f57d315dd17a089eaee97a4f49574a8a7b1787c449392127c9924d2eaf24294a2a2d32f5352949d156e929a0d5c41482b455f31622909bae5) (k 8 18 0x57c154119a5a97260a84a498e60cb4a4b746298e8ba8c90a932f07731c9e25cc7518b741497978972dd2d4170616c6f43d4731d267281427745d3e079aa0b9175b87e5b20a27ca531d173956a395424716a609ba375aa6fb582dc3fb59265b20a5094731e5a7291c629ba609bc9743f569b1265ba8e4b98e7290521eb725cc73973624e51b3e97c1460a84a3adecfa5edd33e97c3cf77b2beaa9554c57729aaaad71729d82335775aca79696a23a8bb356e2922caf2ac952cd6e9ca3957222a5893d833058e0b1b0a929e935294b56ea0b115548ea4e8ba4da2ab14e63a4e31ef6bb))
(br 209 (k 8 16 0x2f72731ce51112be0a5087bcd89ff1e761cb0555855a77c796896cee1e55d764704be1e82d253f4847b9d9ca2dc68cd55643d76a71426e92743c9731ce51cb9b4db5614b2725c87a4a9088eb729ab0c5c238de509ba969ee767722a8b9ca0d69d9dc3049b3b9bc8b96e638d65d9aa831369da5c6a98e5ce4e8b91c2775f93b3641a2e4ba3ce58290531cd123d5f5597731d572eeabca49d911afae72711f0d2e64ba7611caf96e7735c5ce56e8471268b917cdaa645e767713b9392e8ba3e1f5b) (br 215 (k 8 19 0x1052c46e97268936a508343e2257977a4a76345572715fbbb77a7121358d554d365595e972d6c996bc78b1afa4e344b9314bb43c12c6f4b95ed524cbba7cab35c5c6e8b13552f6ed27a4b1c90b9445cb52ee8ba1ecd3d8b66e9721a27b16d0f628dd4d8dd2b70f2858e5d86f31caf24e470dd9395d770ddb596bad85f9dc5c319269da5c48676b590f5da9daa2422262e63aee53c14972768bc3c9394ebdb75622b653ad65dddc97276bb87b26c47adad7174f85567a56b34223991864e8b8a49a49d4448ed12e445cb16e91729e0ac155863dacbb4ee5a2adcb73) (br 221 (br 185 (br 83 (k 5 9 0x284dd43ca4a7e90cedab34f9b394486c2a4a776b13ebb) (k 8 19 0x23b3f45d2110fadb5634676b597449ed651d279dab6879cc1427b26c934edaab505b2dcf6509277b39437451284b5264b127cf62c49f3786ed5d1749ce52d81828b9429f18ed65b1bc9743cc74d9052d4dd24e5b98e8324e6f25c93c3c4ba1e4fa6c112b127d6b8ba4e5b396b649c970f64db1ce516e63bd92143c90c9ca4e9cb0ad71725e767705b2d6d672af624d0fad82dade7656d3b16d2715a419ba60adcb939449af69db34c73b85c93a2e4f9820eea13750f20d6e5c9ca16e49d6d3b6698e43cb56a8bc93aaebb)) (k 7 13 0xb78f69dc355ce549cc7941ab9ca1ec8ba7c7f49c50add067707731f366f11788a76d38505938ba4e72c44af4ecef5f2ae1379b6ad9363ccdd5d5f31cee9731e639114ed4993c3c45cc716d273946f828e5a0a1e5f)) (br 185 (br 59 (k 8 19 0x5dd272d6e3a4f9f16e3793ce50dd4b50f2848d24c48ac49f6696a5c89d374af2352d2d58a3744fad50f6888d24c992c5d7609ec4baae728f6469322847b5b8b7498dd2846e942b705b96dba239429fb59ac5264e2d58e29297c9eb62d9cb7b1772c60a2756e55e5a4b9425a82d8de9f5ecb52ddba7290f3957243c878b75365b2f16e4ec15213944ba5a87ac5820f70f11c9763a6c90a1e5c492b133525f494864e24f05504dd25c6eadf4e20ac550497284b52e4dd27e9ea9ab58b6cd3062f3b) (k 8 19 0x334b731c4ec7b6a976b5054aa2cd2e68260aac2968e558cd304ab2ecde1fcae276529567f8b868937112858e5bd2f5b95f050cf9ec63bd8639eeb65d8cd546770f16e6387f31c972dd565d8b72ad9a9dcb457b94668ad9769da2249b556a12766a5e5b96a5cd04c73055622a2145b9d8794562249b4445daab52ecc715611cb731d1760d2f4d9832995ac10b78891749cb79d926c505b8890a489262995acd8286698ea89114f4a15de4eab0ae5ba4ea8dac4b98e93dec9389ab062f3b6e89b22e4ba4e97cec93d6c63aee1e16d4708e6392e9b08e6ad6e3758eab2ed3b969ca5f126578cd3754267c93cbc6bb58b89259a9115869327336c9b074725e92e9c495318292f219d8b533466b1cdd13d496222d46149b44e55585ab44c111aa096ad529576a7)) (k 8 17 0xcd2dcb92ecc7304638de33f9b4ba1e304b955a6c5050fa4a76ab95ead28287d84e5105374b58895e07ca149e7627c45f369da93052848aa2e72b74b63754145cc71828b98f5f378c5394829ba729721ed8aa5142b716f5f418c73353b284bbb751713b6ea8241541bba2e9f4b95371d5d2a2cda4f492853b16f49e92c731f17879dc8788795f88a939f58d7b105376be41afa57a937764da7938ab4baae8b9ca8f13b4444726c5b9265b4bc8ba4e5a9276698eab24e4f126c9f0e0a4552945cb7a5ebb98eaba08c731f1749c9db276f879ca5f))))))))))
(k 8 19 0xad23440ad49e9626bc8f12a3cd9d57af9ae27c5f29c444939395cd7b989ac24a4c541e55e42c866e1e5212146d13946a546ba6f4d5b53d2c4b609fb994e6b89a1f9262da6497a426d14f5f87893a6e6ba2eb39e42b932a327f2f27f215ab545151a5456a2144cad4d12249f95e4a96c56d694fe4e4dcae43d378b9e5aa0aa548fe852342ba6ed558846936d56b94b054b414cad12f93a2e46a6e0a11c3745ca78784a97351c6490a5f0f0914b51a4e93268c142992d8c8914d9a2b54f92125f0f0f22a93b056ab1415c9bc9ca78289ba4e8ba363245ca78784b50f93a2e8d214f21ae4dca98bc1488c648b95b0f1448b92a5b1e5620aeab9af5f22e5b20b3713f0f29daac12324d92aa1)))))
(br 134
(br 129
(br 114 (k 6 11 0x11d45498a4aaa8a196898dcd4f56e8e18b314b66e09961aa4c12dcc597c4413ec135ccd9ba8667ca48e94a94ae48a9ba6796ed1) (br 106 (k 7 14 0x6b90d6c9b1193a9321161dcb74d9d490af499225725644dcbccd849375ad234cc48e325b9371ad364ccff211394dcbda2335831525e99a8627c9ad1cad43eb64fca3d6d7b3d856cea63d1c68a12ad2331d4db144cd474fc6bad90f3d94348d0f246b751d16cf) (br 110 (k 6 12 0x24c9919a3cb44a9099274a982a5e66b04b914a3d9163451955a9c2349555932564d128d2f5ec5488a125c882d6cad9ec9b4f94a425115eb14adae63468699a462ac8b8ea1ecf) (br 102 (k 8 17 0x28e998a391e86bd33cc3152889a2346ea20cc32449f5fcd7a88a7454893158228612111416323f98a9f21ecf28e63b0cd620a8790662a7c91b3c2e511344f22dd828496c27cf2b5158cf294b730c7630c8ca2282a7c2b9aebd13eb725d6c314a9444a14254a464449d5054f882a1f5b27e835b899d6d0f6789135c62a7cc3232b733ed67b19e275151bc7b24ccf30e3226e6b969adca4cf828a5244ad50a2c488ea4e99e19e8ad3d8e12968a1260d0d351294f52da1a1e91c644a4c1a1adb8b5389d29ccf5b854ccd4348efe13e48a74b70dc8c9524553d5ba5e9329e5ba7a9a96353d2360d7b8ca9e6e4249ac54c70dcb733ee6ab) (k 8 18 0xc333c5a95290c6427f512d5214893f110891a47316e4b0ee5ba6c7b4fb044e59e9298a48d43165c1d6c4b6ac7b26c3ca2a60f1611c792fec72dc9e48f76ab286476465aa836b9e8594ad515159eaac4e5159eaeabd359112a2baaba35c852b5825a8ff290a5215226096a54a9c136915b94a5496ac50a1c3d1d2b552ae96acf82882d6c32ea6aaebbd54d7adc8cab5cc5560a56cd791a734f1af4705e94b5ba393655a9f0f0a52acbd49a7a294992f62a6287b2ad4f379084c54582ab2496822f6ab5661f432da62af74f13dc58f66293614a9bbdcde5ed111d9ea6e91853cde4209e3ccde5f09)))))
(br 145
(br 93
(k 7 17 0xa52f4529169692f578b0a7e6baa456c7d5253d6553321243158c854c866244898af4932bd6f4b51502091a3cb5d26a494a9695ea925e89849655dd2729d1722f574b424f738cabd722347911b212330560b54a12129f8d55351d4a4992bca126e539aebd18ecf90890a528caf46ba4c46952a123250abe7a29c9f264a12bcbd978932f44995e5eb573711e5786e24337238932b98f7335e0ad1)
(br 85
(k 7 16 0xcf4cd2905693f0946542232a723acf5c9292e509464cf54b35051294544b133a7a870f09394a0aad4759ac119e8a89d45456b3c84ac6bfa424beaa295ae58d06485194263a56a4eca4f467917ada9ea1c784bd214c5273312149c54cfb99152745052690ab32933eae2749893a34973332125a94e4e927294557ad1)
(br 69 (k 7 13 0x305290bd294b74192256a3acd19b0512f5ea824c94a908b72f52141652d11a23455a87b5468875264b92f5053745764282b46aa53e3a1ab5b20ad187b3c5c84754e8ac85316aa0a19a90a8abd1155eeacaf10f474915499a2b55547642a2a7f650915e955b2dada33d) (br 61 (k 8 19 0x1719ba7c9ba445266f55197a4c745266f7f133b8aaa8edcc4572e53b5c5496a5c98268a5e335050756694a68c56c658d2f1ad4e294d14167a1ae87a43156a893a8a84d8d8a33494a93051a33d2aab8c843468290cbe663152f2bce75b0a7a7afe99933b983a9865b94acd41466a0ac125e8293e24d6ed114e6b8d743e2ad520a4a505b1860ccd2142563b8b16b7bb2e6a7ae21ba84cdec65263a27a6b1fca76b95749d214244259a6e933425a371090ccd27b8e349e8d130666354c193a1363094a42b71d4a54159a55da26ac3c9eb5eb7ab1a2414a398a4220aa2a435b145426b77f4758a3549945e2a0cd28d0562a6a8ca7cc394e6c243659bb1e4ce929691db99094fdae1833316d63424669aaa163c4a59a829ab490d6af4beb78b1aa3346e99ac318a66add22354961a3334a61e283332af6f5463a345af7b) (br 189 (k 7 15 0xb76697a6a9a2ad18691474334d18ab5c485636892a8299a6a92119f091096a9ba669d4a0a66d1266948c7678ac4987e6796e3b19a688be1e4142136555daa5ec3c964a466dfc66a126ec3c61a1e6b19a6192d2216ecd304bd212aab543b96ed15693148468c55af5b) (br 173 (br 37 (k 7 11 0x374cd30c62b54669316a9ba13abd2bd5f595a33333c5ca12909214cd5a2b543cd8d1376e26ba1fab19a465299ea0a9785eb352f4148f631a2484cd8aa7a948cd414d54485eb3460c154e484205054fb347517aa4aae66c3d8a1aaa0c3d9e5b) (br 29 (k 7 14 0x90c548acf45eb14cf0fe9e98a27d4e679cc4f8364284c669a23458a53a7a0ea5e986cd4153d94d8c485316a9ba27da33321e3453e346aa0f30fc38dd35461a442e521b8b8a0fb363171a9f1a26ec3ea219b7143c689aa67d56120bd4259a97a4282dc499d5482a5299c3d82194d14f5ae5b) (br 21 (k 7 14 0x18a9fb0a6ad124294c2497a0add1191fcc54fb345499a43cc56093ab7127334d72b5594850f8a90f9eaaa62b54578fe418e6cf0c168884a32cd56463c862a1ab159e84f97a5bb350530482b765219a9ea0a9f09366c3d8a4cc66c3d9e5b) (k 8 17 0x1a31522a7f1a29d29d3d15a2bd3ec543c66b3c18266aab15316322af51505a23353d41652a2a1e1aa5eb34953032f84d8c3f9126187e5789792a669a315b194e2aea4d8d0f62a7a67f0c33522b48fe0b73562a67b36ae8286a97a2b53e6bb3491256125fd7135e424f61fab0549732915f21668aac85316a8c14a5ba07ed509c570a79391a62a7c2a50fa8982b768ccc6892157862a8acd41521608cd4861215ed11a3154843352f6899f090bd66a5e4a60a90a12c1b8921242cd3748a921a89354655ed11ab09252c1aa854642d5374cd157a8b445c8bd55da38719b7518a41652335054be66c125297c261e046a4da3331bb291a315425ae5b15a489ae878c322a9ea4ed543ec658d9e3547315ccf098cd2f4c33566637457aa2d1424c11a26e8c166a44908d5376a22e70ebaa122f5830f1726898284b5cb61b)))) (k 7 13 0x3a90a409428ea0a465094757a61b3484905336524753758d154a632dd05393a8a9cc8aa43ab58d335e848ac6a7225734cc9d5088ad3eaed116328268b5c68ab62a58d1d2b58ad52aa1aa5ea84993455acf)))))))
(br 93
(k 7 12 0x25b214c49b8b508d20d72792265b1143c549aa5ec1412d9bab6892641329b2266e87857262adaab27b9b54bd82b04a11214bd6a0af20e4e2398f738285ac84909364f1745095e5ea222a703059b9054bcd526494a7297af61ed1)
(br 153 (br 85 (k 8 16 0x4dd2294a5b110d7968652754f9b99e4bd6133e525052d90aa414d4e8aae6b92525fd6967cb922e8ecf5112232f2a321a09514448897b2105a5951121b366e17acd4be1ed128287888a82690e4a921e56a4c5ec5488a3aa766b040e2c1284a933e9e284a933d21b98c156824d9a56d9445cbfb1d277312694a6abd2c6b89824fc45a3050c735d2631d2725cb735d3a3454e3453952460ca433e9e209a2b912667aa59a30529264d113aa98292add2225097223499415490a79babea0c4453932aa9ba82a845ed9b4783e1f8fe53a4d82283491373fa83114b58608f1ee22a928521679aee5) (br 77 (k 7 13 0x111272aa93e56a8497126b52224c8914458a4744955b9492a449329f355830505b129928be478292114257b0288c166e27ca55a92e4bd7387b44378d1b992e87831d264eb044293a48c443a922d1828b9518265266293ac1244a94ab74126c1294a933cd182849b0c57a2249a5a9f5a9294944f88eafb04912e4a96e87b24c9f2dcb930542e5) (br 61 (k 8 17 0x4454943caa8471dd278e8b748a1f730a2a7311344c18291159573346eac892a244b51be42245473710aa49bae5094a22b5668cd9b8d187848c45212ca88b44b58288294261b35825cc4f92287a055d30c619ac689830520b7518254a54418de456e687cbdba06f82d8c82a7d3715220a4aa5e9f60b758a13e9cc15372d4dd142b2c3daa5dcb5584dd72d6c3968220d2f254e56e8e582b5e27cde39555af889394774f4d11aa68ddc4193e6f20a729a2dd9b84c5ba909aa68a0a96b15150d1a3b3ee76b) (br 173 (br 37 (k 7 12 0x334b66098a335a34113d316835f1292d59a68cdc33cd52f59b0f0c533cb5549aa224d553cc52b58233b294849f8d7651538113f1168c14506e2c6ac69caaad7a1e0eec12a54f0ea67b460a2c268952b730ccf66b7444549829bae5) (br 29 (k 6 12 0x5510c4f9e4af20aafa6e97b04a0a0a93abe67e6f3913e27dfc24d9b54da230d722a67f60d54d70c149c3c13e935ae0a618bd30cc59b865345ba879ac6199ee5) (k 8 18 0x19add09745d2749aa70513c67e6e4bdba284d1828cd253054852f60dc40879f1be6e6e9213060b391ba594baa7e57a4d536888929d835512f335bad70c149c3c5aa0a4bd25cd8faa1986e505ea52cd9b9ca2f4c1334d50de9f3960a584d15cc60ae668c1495126cd395ba3061e1214459a629cb0527298a525cb75866b05bb8e93a2f0509f372d497b74d743d2609f3743cdd8a90f679050cd2553edd43d8a1a23a9aa3f8c1628c14ec14628cd3160b372c268ae62a4d1828629269f30d9a4ab7419ac149c3cd620a5a9ba5150ca97286c25290a4cf23343e374625dcdd586d6446a63744d5a305172a9a233d2c321a8894c14b0c849caab2f25f0f35d82243559f96b54dca13a6393531d27050b7668936a887371270f2e6688b990687a4e5e66b74e5041ae72f395ba82dacd62b))) (k 6 9 0x2e7050ad6aa0b2d09d688d1456e6dd047b9986e509727cb7668c16a9ca19a829dd73395bb371ba729a2d7))))) (k 6 14 0x1394b4ab54ca4cf454dd2829491566c241ae2ab925212e6e957296692d82b048799a9e89b67b546ea0a16d05ad897b753d41536c516a60972e5)))))
(br 110
(br 141
(br 140
(br 107 (k 7 13 0x30a828892254cf44467acd0a99e9fc5493a3fca44c866c1525516920fe53adf4f50d3b81a6a1aca75be7e5ac4b9e53fa38a2d253f2f652b113a66861a5c4bb34a2a749b5885c9865eac522848754bc58d9c428ef053358315) (br 185 (k 7 13 0x2f466ac4c389963b3c6692e939aa5b97a2458a14ebd3562a49c8f58d8c5897ac3ace4b8a749c972dcc526491b19d44887715d2731e2a59d272dd6231c57a5b2766d9ead0a2b567a5e87923cd158aa2ad93b50d9f0f) (br 179 (k 7 13 0xb113d5445597a61ca497c5507630ee5b8a1aadaf61d4e498d531cb78a95f122c3abea749cb758ce42f4d58aa52628832445c982a49322650648aad5f53841aacc32458f4722aa3a522dd47498379dcb751d62ad27a889a25e87b26a9350d47589870f) (br 167 (k 7 14 0x13b444b198691d2488a8219c0c9ccfd5d0919ea54a28819fd7b5155a51c4b94e9feed22187493461e2b5632450fbaac4b8a9a21f494b6524b622cd24a4ed5f25c4b8ce72b1939a396351d39418a3c0d5d2773f3a8971dcb731d5a5c58f5ed4929d3f2dfaf0518a668ae4f505335293158e4fd03314c73b866c3c4dab4752b73f5b93c5a4b55e9a22f53bbd9a348e932f) (br 197 (k 5 9 0x57cb75dcc749c345629ed1d0f1155c52931506b184733e8fa3a1f5b) (k 8 18 0x33d1505fa396e93ac49ca1e9a96294b34a3867d1d715396e93c142f36fa3b3e9fb1e93aef3d28e9c8978bc55d1c17a8f7158c4c952978f28299a8315651d9e9153861849953872ae7a5960a15d63475dca3ac6c3a5ca4a7f274784be46378bc830b731c5e41dc46051140eeeb78de9397731d494bd8cee2f4c75261f5b097a4f63adb364553d11140c5eb1d6e7249c40ec62dee35b3a9270af40c5eb8927b1d6d5a56d3587ebc40ca767dc7a3b5e9fb1e51daf48ede29c5fbb9632068ace4bbdc4286ab5392e37b0f4743eb7a315a4a5064f5152b491a07af4c481a0e7262881ddcc561d27b1868cf4b14bc4b906afb168e5261e2529ea5a93d8c2dcc78a9232dcc749d9e9ece440cb54b97758e4e63ab496896e459f589394a527828ab207635de7b4727a66c3e8797))))))
(br 146 (k 8 18 0x139345291a294c740d78acc5895e5622068aac6725088ab12b15a5a222ab194953910d12925eca5475898a0d731662608ad688d794ac62b670b8a83315885055ab12f5a2345414c63b75058b2287a721e4a92c4cfa4b463a4768294cf4b28cf8e94a9486798b1d4a59b090b19c952b4a666284d61e9d9ae56b34a78ca9e93656aa4a127e5797a9aabac19486197b3d13da894ea396e93b3d290a3d4522c5306122a4849533d4cc5eca421f51505295494749e12cf21e568eab168c140b1a0d24bd6085568291a6ab1476620f6a492691a8eb1535356892350d454cc5caf652e5) (br 161 (k 7 15 0x12dba88ea731729cb72725cb5e2a93ac424e6bac62a62d9c6ba3b2942494b941a25c90a5ea07518e8d12d25cc5682344b91a2b297a5ca1f1d9ca5a949ca15e5ea069dd44e54a53982862c74a74ed414a4b4a8a879cc9da064723a98a8294d3c30cd72f522548c32ad736520a87ce6133d) (br 158 (br 132 (k 7 17 0x1392a4c5544b2a932709b544c517a992a24da452614e67add511d8a751cb728969b78c75155254d4987d3cb2a1e13d0fa7e2c62aa29396f21ea9a7dfc31d452445bd79512deaa70d4fb4882ce569554912b70e544bd30e1f6723a8797a1678ea1f895b52fa7848c3d552231db28cd33cc514e5ba4e511a2509236f45ce77313a948b753952d7) (k 8 18 0x2725ccc4173154e4b52a6631d52449e2b41152668a93356a5268a9c8a296b7343d55b392723aa3922b4d2423b739a96ea7d04b4926c29ab5116e5ea3b398ab44e54b4689af290c5549ca51589574914553514e23a87aa549679628ad45613942c55272d04549cb29688b1394af2f6730522e499aa20d0f21f4f595395b8b74a49d33c8e344b93185bc3c9cccce209d5bce48516f152a658cb4fe13a67ae4a116eb1c492d2da75474d74d96a488cd126c2a44b10b72d526c2a5a990cd274a24e4b5969aab9126c29ab49a8858d1d556e6bfde5a928ebfe248b9aab92a3494a4a3929aad6c5c9624ca52d79a8b527466ae4912c4489628aaa3494a58b11)) (k 7 15 0x2659130458622a12a5092128e8d72728e95aad9aeb71af511af3549e2a43cb9c758b2f09cb052d2a50f14eb3a46a26792d99899127488b3550ab45ece5bc74524abb3a4e5b8973c932ad1174daa259d5b5bce44fe6a4d96ed78a8b3a3a45daf159489c8b78e9ae49d23153145b98b331af2988ac44b493588cf35c24d6ec18ea52e5)))))
(br 153
(br 114 (k 5 9 0x4d45ee6e4c6e62f731a79291ee4a9e89ccded71d262b99312f63a9ea8705) (br 142 (k 8 16 0x14e5ba6a93dcd370254a3baa0b3f40e6226353614b9a4b3f40d35a79316b89f98e24caf8ba0731a18c118b114a433eb35316254a53ad253832a6d6aebab3444ac5c4995f059b8d1505514fd119e8b749cd713188ae74f2069ad0c58a0a68cdef69b2722e622948a92e6a7c1495988baa52ac911c192a82cfc595265ea5b179b89ad4462e62546233f1567aab2624fd175a44febe4fea33158498d56e650457a5a8192d55cc68660c4c5119f9ae6f6b) (br 136 (br 155 (k 7 17 0x20b53c5b264f6feb9a9f0f08e4b8eb472a293a444153d62ada526a293a7cafb5c818cf8790316f174f8a8a7ccf489ae9feac416a654606415a213eb112260a73054ddec35c9f4d84d98b494fcd693dac4fcd182a6217b4faca6bac73f22aafad317358ac9314f6726bd4d03cfd6c30692969514b6062752d57cb78ba7e525aeab) (k 8 15 0x17f14727d3625eb95655656677731aeb18d7559179d90f58cd7c58b95cefe9ccf43faee16c9720d6e4bd695f6aebda4eaf9535361e4d55f5649b6b915151c29aab9173172a266ea462adab1aa3592bf399ed6c4d55fadb164bcd79daa2968cd28d3d4bcae9a29fca44bd7251e645dcd7bdabea8da443cd7819a21af7ba9d664b4f15658d0f35d39b690f628ab4ee6aa88b8dcc2aee763151166e74720c454c14dc3cb9906b8951cd89f2460abe8c13352787d6ca8a6abeb5e4b4915d5b4ab4f95f9c8c55ed5f49e1e4f50522a60a9a96a7a45e770f18a5589731c4ba449f4d9495ee4f47b997313e879229ca5ab11829c95f054f6fe28cab18e5ba7e43f7651dec60a5ac52a6a3d7e9e24c24d82b728d3d16d6096e38ac4a71fdaf31)) (br 146 (k 7 11 0xc150c5899aa1a92d11655c559589466acc4a48c162a8729272549432a2af9533f54c2c5354d95aa1a9f396093b4e4bd15aa915266a84b4aa2a39439aabac19483c953514a4b12523f8a1d25512a562cd09b2ac49a895294b05a305) (br 158 (k 6 11 0x1a35122f495053917aa995335440d3abaa7eb1988b92be82a497109d4c9734116ed2a829aa4f4916e5ea873968c54ac9732d) (k 8 19 0x3450f49c668b1504cd2730560949504cd2930568c545653918a45ccf2f4fe796ac9398a910d54d8e25ba4e9d0bd49d53ac927a4a72c116eaf98b3f1594e4b9525365b98a93e45620b29c932b14a8ba93a9fac45ee45464e4a9304d127e2dd8212eb5abe9b2dda315062d262a63860c555168c3c2ff152a6da628c560c5c56e2ec7af72782cc42eb6d1626ae955f316632d13f82949334d1574b5a73059b833707378bca4aca9aa2ad6688d6ad8b5b34b919b394142ad9a82b462a515390bd575494fd625c965504a3c15a31598a5e96882a6f1594841556b5af7474e537938828b11a281c1537314b61f43))))))
(br 129
(br 114
(k 4 8 0x3048a94ad10cf2ad6252cc52d183052631d)
(br 140
(br 103
(br 135 (k 4 6 0x56d8b22d4322eabab668b173b) (br 142 (k 4 11 0xa1abeaba7ea7b16c1a46ab5ec7b) (br 86 (k 4 7 0x919dcc72be35b5e31d4fc3a473b2ce2398eab) (k 7 19 0xcdd9cee5395659cc728e76d7ce4ade5ccde2d730ee16cab57e774f2b655cee63b1631ee72327317157432b69da9e2b98e56cc791a2ea192ca78a762e76a1aeeb388e48cee425398b9d4538eeb9a468b95b22e86832e6558ab9a97b4ec9dd6d4f9c95b50c2d48eb9cfcb9c5cea2ad73156ad917432b71731d0747))))
(br 98 (k 7 14 0x12d4fcb528e35b164dad6544a8a7f47588a3d6c25c8f24e8f3b5ea448493fa38cd29e4b98756e6f479d847cdd2328eb7ab73b5acf627f5b5ed6b358b151c8f4da7c6053f4893f48d3e053a3d3e3c88f48cdd233d981354a1a7d3f9dad7630d54b68e4f8f68319a1ae7a2f66228ccd2f429d625e9e44994ec58a7a1ab61da3e760ee4bac49f4dc3ca392da1a4621f8b50d7b4d8f71d) (br 138 (k 8 15 0x3f926bd5049d1234dc95415865397a9931ccd1ae3b94e1223b91e93274c729e0a4a8ab4159ac106e9f8bd3c89931cbd518ab66ae44ed6b48daa55a822f4d548e0a66b4457cf651d235593750d2320a4c9ec62e8691a2c9b0b19b58b57c995e90f55d825c459525354159b3b3c89c95c9329c5e9328296c91a869da2c4ca0a336767b1869b1373f92e53aad1e04ab048bc6a449d93badd5d4528e7e2f4c130c2cebd304d7a1ce46099b3b2769fcb44edaf23b582cce43686e25c773fab45eacaafc3da2b1) (br 88 (br 158 (k 6 14 0xadce4ab5ad22a288f5ad3f5454543d3a96b0cd52a4514b94e952d128214eab1ed5b4ee4a2c75b4ee6aa2b3420a799c9392aa76c696b2acdaa28929e65abd) (k 8 19 0x1369da7e479a2935ac55916b5a76a71434d9165589cc15514b5459d9a29f8a2af76753d73b5d1c919256156947495488bd519374ee1e4b4306730521e952ba9ca7f35a3eacbda864d956415459d905273354b545a393b51ed668e844de464fd23356bdd1d56c598b459475053153d5728b23b5e5c558f643d43346f64d89cc8d3fb592d9d9395149c99aa2c755d4b68f8d04ba6cab9fa8a96845a449f35c9b9ba1e9d96753d7328a68cde8f8315f9b8a391a1e9d8ab28687dec82dac9aa8b3ba3de49fa769192d3453f5ae8f6f08b9ba8691a7624ca747847b04424ecaba393b2ac6e2af2e50d574ec9ca5a9dd1cc3b5951514a968d9492afabaadaaea8a878c11546d274a9414cd5749fd168f5b)) (k 6 11 0x3345ca12b5b0c992aca93546a99ad113d4ed724c982276993057a31ccd13a4296a6397a122cd174bd5c9333d25556a7)))))
(br 146 (k 8 13 0x2a29a937112a53926a54c74a8a5ea1a77090a9334d1a8897a7f518884592f50cd74d957518eac42d4b168850ea2aeb460a88a762ad3b84b3c2ae222e67248cab157374fd2fa889ba468ba2c346be6b1ec91abeab26e91a5f7b3f8b1564d51a284af484a3686445592ad410794e5826a9720f2ad43da2b12f6a1cbca34dc54151a4ab291888336b6bda771147572549054ed1514fada764dc45821729ed6c4fa7b3b26ca913e8eb0612c5) (br 155 (k 8 17 0x147a89a251eaa4ee7b1109b8ace427a978ab4fafe54569a38ea6bc462b350a88fa2f5354ee8662ac4a31565ea869dcbe2b31165444446764dcd62a2f6a1a6d8b2233b97c3c4e4609a375163671a2cd8a9392a5359e89fc458b17141306726898b2304dc47164455614f62a6a60d37119dcb445c55cbe8e13a3fc44bd354cd272c13462a3467a444c12a58b0514128d678a93d2723cb163d97a9d95668c565e969432a458d22a2b162e544ad8eac52a64709) (br 161 (k 7 17 0x18b16253dac9b43e722a2ab26d6ba0c75352e66798aa08ab19e62ac51d26458a5ea11377318f411565eae6c123aa0a5e4db462a2644598268af4cf4761e0d726cc5589821629b68c562f31028d631d43d3d98cb4a8a2e19e62c54d71a24e98b17474a9988cf35e7218a4b5a583050a0c56629ca5a2ac9b31462dae3b09) (k 8 18 0x12f43d1748d5b4b44b49b3167e51e2e1578b5ccc526e5e53d0f2cf2d45cd79d93b9a8a4c5eb711071456462a2ab1ec8adac9b8ea22d122eada762e6a7dacab4ee5f092762b630677355b430cee4b9ae63a6c679fc27c9dc3d62c512f9a8fe29f3b6289731d36b90b14db462a4e42c4b9628515625cd6cab4ee6b158b8c1316463165a66cab1524fd4f62daca78c553d7397deca79af238e87f2f4c510562c5c97c8e1212f8aded3b56d3d1024893b9fad25784f6b6b5cfd2f4ecb9848b16093b96b144ed7b8aad25a8c54152f60cd62331))))))
(br 136 (k 0 0 0x0) (br 157 (k 7 14 0x287154a52d0a1ca4a1ce4d13162b250a4a82d18a8b13350594a4a8bcdca8a2e9ccc453d359482c66a53e7e68dc45266eb9d8cb1b5e2a524535af3fa893fa297b58d3f938b8d6cd79cc646798a344a8d25179b89fc54c58c9054a66309) (br 145 (br 85 (k 7 14 0x17ab13442b652c12924c866a0b37948c19c9395c90568a7b150a94e8aa4588351458ce4ad2f6d74981a692abce47535c9f2d8358fe49a4494b04b55e90b19058a8a939e88567a5a8ac7449e0a2859a97893c1541254cd8ca4a1868ec159e4fd374c51794c2456a7ae5) (br 69 (k 8 19 0x465312328ba2a84ae2aa9158ed0c8ca124f5198a88343d9e94863cfd2d43c4993e9f8b27a98a5284dfc1879cc55292c751c698d4a551ce98d54527b28a8a447f28cafd8b3e306a494627305254a33368b150bd5963268cf529b58c1c5529ab8d8a73632a6b5c9c9ea4f4567d57e58911224b17aab9d455e73b75fc9e9263fab48a99f1dd5cdc454cf4a6324a55798afe415092c6c3c55295959f08cdd451c162a94dae6f9b07558e32a2a3a879192a3376782b519504d16b562519092c4b2c64d18299b374962a2b44155b3726f3943e522ea68b22acc5529bfdec609a2938cd5d482aeb374f62a2af155144d62aad10553692638cd689059ace49e95731e2b718c892a6e8ac15292aa56b349584d6c94a4a98a3ae5) (k 8 17 0x4e4525353466e92c54465258ab152911d9bb9450a5a253374f4a4c64fe454a495e93c654eb79194a52d4550909bcf63298a3a282d719ad6a0b3750d3d8aa5a26ea1c555133e1349082aeac1c55659b88ac650933d65b9919a18488c23895258c65299ecfc48b3eab92928515424e6b1c5c9ea625dcb745e86d13591d72dac87a8a54898a8b0f9488799b5119a79689824a4c0acac19c89ba82c8ab282ca49ace42de6ed153c15a68ca5395059abaab3491399bd0c2dda33d8a9451a2454c5a9cdc6b45d4950c97a53318485066aa4a4ea2a2f634241419aa9315b1e6c50549654a0eac9bcf62b7105b94f3d454cfa498e33eba2dccd33e6b390918a867a2b4931c9ed75359c96e32272a2a9331495cb5b))) (k 8 15 0x27f1558cc45899a9ecb48aa8b2f49c25f1598c941599fa6ab13352f8aca449895334bab3e66cdd2f8ab043362a22a50aac459428e9269b26f5b589155cc5c62e2a1173c92b15292b8abb8b9884be2b31bd84dc55830f0919fad293a1ea8a8a4e854d3598c55822ca57cfd4994c1425d8a4e866ab50f35d2d24c21e8b56c973caf562314cf1364582b88e8b1ad7a1f8b622d26b14892d1162c5159ca5a55af4855c85e95e49c549d04ba2c93aac6b5e926b160c649695e26f5b25e66d1c5727e639378ba926b8a82ac815e90a96973153f845937154989e89b49cfd179489b2e58b09)))))))
(br 140
(br 130
(br 104 (br 129 (k 7 15 0x1ae8e9231ae56d951d498ff292ca8e93d2cb474754ebd129489024c906b895a8e97ac52ca6695a62824e865395b655ec549b888d1d3d09946a449ea471d5383a94f411ee2aab26e35e46908ae48cd63f8832b58a8eb5498a6e36a42284971519da4c9911a9b6b88dda59942479485250b74591ecd5693f575453363ab113f48d1750d2246d5a46d21a38a3a46ab5ee3acf) (br 141 (br 87 (k 4 4 0x14929c53aef731764994f67) (br 61 (k 6 11 0xcd122418934f915b19766bdcc2accf4894ea38774f9761fcbb6bd24b3a7a29daeb18a727d761bcaba3ceca398a334b59499e2d67b11) (k 8 19 0x3993f81675114ed492b7a348c314ba9196b9762c53976d727633e934312f48d21ad855a9c5c5634bd224f95a5da4ee635c711ae48d76a75e89edcd4f50e7627cbb35e23b3222a48c727e97a4e775dc4ed3d4beaa5da9c4453b93aee3ba3ee612fb9a77552ed47e392316f57cbb53a4f7323f7613e55a9d252e6d5b1e5ea235b155b9ac749d791125f734ef4625f734445da8f49cb92523c4458f5252691d6f1624abd5cd11524b1cec538deafd1ece63d735253ba189ea22a70be9194eb1162bb6be644f9563a8d7454aacf4319564facea1d1d4e2235558d476282b57a88b554127d7628f4f50d9e47))) (k 8 17 0x1754bd111494d4294f62a2db952ea97a364259d4d58e4f3715a9ea226a8b1cdcd74bd115e97c8493e568c55e8a958a529ec9435d1a2345718d7a2f5321ac732453ea70ad485624dd6f56d8a5c51d5388b9aed50d76aa3a991219ba2e6bac5762ec71555716786ac54a495ec526e6baeccf4769a56d9762c9db5d4fdd855dcd3b52433d794553bb9a9e337154a66f6bd886b9ad5b242a70d76aa3a58aeccf1496aa3b4dd391533ca2cf52927a94b5f3a17693ad31533cc54f458850ac5766299e57daf122ecc529ea6a6abdc55212e7272a33f9789bd6d5133c2eea294a7b3f92c8c2c4bda4d4933d5633d0945516ada7743))) (br 98 (br 141 (k 7 18 0x20c1629159d4353b46304b297ab1928cf50d11a4ab63292e11d2314e7749c974f95b568994450755135cbb0e40eee2b683b3a4e2b691354ad63d8ca4aba8189f49cc71aa5e93e9711c8317b5fad89da5d5f20e8611d5f56ecf472225e93ebb) (k 8 17 0x16f4956ca4a6c495615351148aaa4454da38c189fadcfd4312256cdc4fd1d364fd434dcc0aaa6267e618fe28f3f30d4fb4a4263d6cd626e44569a3aaa244b59fd6cf61224f95b51ec656cdef60b52b6b73f53c98d0ed703171424c1488ea424993053e23a56af4772bc4f69eb1c0c40d49a8ad240d498aa4e5554990d6cd64556f4a56540c4893eaaaca486935b5acaf3dc8c9f93faa949455274fec64dc4454dada86b3a6f4728e5ed9f2d66e4de864dc6fb3d8c5b9aa4f967c5a9ea1d56073b08930444a42409829f0fe764eeca276c712260a7d2630491b555e8884951a41a445188348a42994457abb)) (k 8 14 0x94a2aa3cec8b5ac1564f912a130425ef6cf9223e8a2a1ac51a2c46b3b8b188c6c65d8d40d6229281ac4bdb58a89fc9d22a93634818b151a9e768d853926b12855626e8acec5ed4eabc18b1cecab46e532310348d1b509824dd3f2476b2a2b5a7eaaced4326c2d315a4ada92c6d622773f46d4e304b1182b491158c6c4192ea7a384e8ea4492653a85414c51122a9ca8ab19e91113d4ca2260cec0933ea64c1226a2bc8b1306ca2c5319ec8d76d5)))
(br 136 (k 7 15 0x4f468af26b99ea8a7a5ab545196ac509c96b3d5e9354b4a3a8a678c72d5459eb4427296cf551538bd58b5daa20c5167a58b458a27a96a6ad72cea797353e7a51d0fadaf22a4939489ea534531d754e9454d56221e9f2c58ad166c6c9130c4a91e4e56221e8eaa4c12c58a137a39732d47535495654f5ae23aa2867972d547672aecf4515aa92a3a62ac42acb1a3ae2879ae43eba5069a35e4a8eb35a303) (br 104 (br 132 (k 8 17 0xa74dcaf92af5151255eb1463893dcd3790a5e2756287b546789099b771359e99a90a7c9a8a72e62a4f51562cbd7a090d664a978cf9aaf453b341e52f5eb151a22b2f4086297b5917b712e73558921314cf4541e62a62a6b2f12643c5b59e76b16ac6c315452bd7a56cab9a9352c68e4d67651ee24569a6ad0d1d0da2f62a5686d25daa6295133e3a18b651ab5b546b218e8eaec1b58b2bd7a589ab15236c59785d99ed535cad316421253148558d454d162a697b1566c8c28ec6ac69c9394eecb3d484cd5e902494cd31412f15b8ab56227b434fccd31467c95238e856a3ab1485ab03) (k 7 14 0x4f54727aa3c3c4ba733b276a3879ad84db5ca2c3d4750563370c74b8b6378a2d1d0620cba278611ec5cda45b2d4f21fc8b2149d0f62d8da7913eb59269758c6c16aab9ae879e67610f35e767958aec5c8ad4b9422d4d72ed634e67b23049dccb496abd16a2dabd3b8d94f4fe46a1cbc1f4b93c85d93dadce4d7918bd5344ba6ead13b51e7a5697aa6b5c831af231414c94256c3e0721)) (br 106 (k 8 17 0x28e8ea1eb121e41b3c0aa42a352d9da36bb056afb5b5ed6b81955164792b676274bd155adab51d919491d5652bd172f45c9353ca1e30e34a34b632ced7617a8d2745e8b23093256953214bcb11947917a838db145ad1b50d2358890c8d76d709930a6248e42409822764da36ad43d622869fa824dd3fa3906b18cad0cbd4fc0c509322653e4fceb1b09b92f47819039ccec47906bda069f8ea0eb5b62d439cc8c26f5b135214f247cee070f15e08d4f6425891c4d51a5729d0f2d6768daed720a2af53b9f8cd4f44b8deb1a492f4f4b19ac6c9aa7f43236c32369d8508f33b27a63a491b4fcbb5e8b1639411819da36a12c66b230a39d8b95d987212768d8c1162609025c8da909d54d2768daf4f23033b46c6ecb89b1ed3b46e7e05b3b2f475b5c0daf15) (k 6 10 0x11b2dd823c8d33515a4fa1eb14745599e9a97a1d56233cb12f64633cb726a9f5c4bd2c60648e3ab92d6234bd2249aac429aa13698f158d85ec5646d7)))))
(br 98
(br 146 (br 114 (k 4 5 0x16254cb498c8c4f99eb5) (br 136 (k 7 14 0x6f99c1427b053466eaa94f87866c7b4f93749ec7051a30f9996a2d482ccd875b13330e0a4ccc34261e30cd54b9335050fad96a9b0d54d937add4c8789b4f60a6896abb091169ad8c1bca52bb4f60a4b46f9989ec14d14b5335052e1825ca7d6b3b) (br 138 (k 3 6 0x306464861ed5334b5) (br 130 (br 96 (k 7 15 0x263550debb43d1d06f449413496551e124dd3b61d6751ca79490323894a34a22249514784a2e448d28d2d86909f295a889424594ba7c25e36a19339d92954531919295855115aa8a3b31486062a50996ac41e5299991ba1a4611a8e93e7b21e8e93e9b26b1b8192e213551649f9da5ab7) (br 104 (k 8 16 0x524bd2aa87c0c4cd524ce42246125aa6cad84cd26c1d6e066b0b729cb13ca921235b4748edee0657aa67b1092a4b54853f56aaa2a4b599cec4893e5458758c6695440eeec398e9bc248493e7bad95d4cd3f9dc8c109aeb1a8d18d4696c5ba5d222a846a447f2bc973685e8ea498f65896f093c93327c99ab50f15f4790816eb6c38d34928f3b163032bd9a294972c4cf5489d95e24a529f5ac6c4491a9093e46d3b4cc6d08d2267699c857abb) (k 8 18 0x8eaa53b2069d9532d0ada4843cf31b5e91b3365a25a895e54946e06292ad51e7609199a6d5356c87a8f1b4ecbb54c8440d1a8e97a4cd0f50c2449f2b52634c6c9fa36a195b0311b56ced9a123a4a774f4f4ad54ca450e061299ba9e9fc0eb65ed2f3daa612243e9eb083a549374495b5b91858ac238a42ad58c592429f2c6912a5479d84495a0bd2ce454946a4450c8925522ada5c51d4924e834892f611492252210691b09a41a48d1d4931ecb730d22790ad22497488f2226a2716049dc846aa4267aa487a8e8e8ea5693e2b52eb18d8296764fa44a948d7709))) (k 6 14 0xada7a94c0c306b29796216e792c5a23451d20cb1668d53344a55a4faea4a946669233b2524aaea66c6d2f232ea978bd484d5335298d9865d9370f1772d))))) (k 7 17 0x43c7948446d4387c244893e3793f4cd4f4ded61264c963335ac971bd364fd0f0c15691187cceb656d4fa995b0a581a6e862be87d6c488b14bd5a244a93061f039d93751d2f29c44b553327d7705242be8f2aa955589212bc5513d2f52254a9b5117a4ecbb56c24c18287b2ee3b23394123348929f829cab5))
(br 146
(br 114
(k 6 13 0x4f53350e4696c6c60c551d48499c4458926678a10a948e828d5345899e3acd5292d636909298aa22d1)
(br 104 (br 136 (k 7 14 0xbd50490ad45e9629fa1294a7b05058b35153c8bb26cab56d3a609714853d2c427d3f485563db366e16a79335212c6a39773f16e4f97a66b04af82ccc26eab55d4f4cc9b1524d9335bd6d5f2677b878a0a1eb129d154cc99a137b6b8b1a2aab4cc5bd6d065153d33d555063b03) (br 138 (k 5 7 0x3c9630317a3894a58c8c97a6650542207214bd6a0f7032ee1e16f3d4be46d5) (br 130 (br 129 (k 8 18 0xc74749b96e26d8731cd708d48a3a22dae4295ab74982b56e37a4c9731d5611d49adc4725cd75e8a52f51d17a52b5cae2944d9128d2acea2f4d60cd5b92e639ae933fca44854955ab69d95123a6bd0c8e9ae932f42259a2e8eab794952294bd2d4a99ea9c8e8d71659a9995a87a4247552b1046aa4d52b71a24848d44545312b5538d1e93315946a7a912a8da46c8b42aea23475214bdae819d05315aa42525312dc5bcfe12cf) (br 145 (k 7 13 0x2bc2ed1d498bb3354257aa44cd7a57acb691439f8afa893b2be3687ca494a1f611632529f2ec1bee71d35d65a894387d6443c832ed1d50ebac08cf2c53d294d5176bd476a22ee63ccd9b494c466a3a5e8bd4ecaf9495b2a57631cb74dd9f09) (br 141 (k 7 17 0xa93029d953a4d1c2f4a9294a4ac612a08b12a6a22a4a548854d45696753b5acf4a99519fa765471a29ede6b8afd9e8e354a9926bdadaec54ea284a9a9aa92af9519fb42c6ade524891ccb5ad93d2f456d2547a785790b5152686cf151548c7b484997757d4f5e95ea3d46b22a3a731d47a4ccc6685bddda761d6735f1e2bf4f2a5355fd4328658b16af93f679d95e5ec48a3b5115dadb369329) (k 8 17 0xa91492be6a54c2451e13271625e93e4d527a3c8425fa731d47b98974d894a849aaa2bdd245dd4e49a6a58af463a4faf17ba3558b9d1d639d9475dcc75d85eaad3b2eea3dcc5de944ba6c4b93626d8f892a24ed9a4a582b72a290a8f6d2629dc9f16625992a3692d2a9cc46f55d4f6a34927729bf81e5594a53e5b20cab0c1aa99b70c832ad3e5da9c4f922af95a419dccf94e97242a8a52a4b1cb2a524f57a5457b4d692a9ddc90982b1aa327ad965285712a3312ba576cb592bb29176af252bd2a261521ac95198e066f33126579515a529093a8a529a962bd285560bfa9d472dc9366952aba4951526b743)))) (k 6 9 0xb124ebd2bc2c4cd94a7b030cf2ec36ca56227cbd2f623cda2498f29668ab2f4bb97c8c4d4b75e8bdb9a92252adac52f3364628f1b4f6870f)))) (k 7 14 0xbb30460ac458a5f310b543e0699c842c5292b6468d858c8d2d43dab0902ecbd4ee5a87cccc30b9424c18a90f58c0dab1112354d9aa19568d9824d8cd30521a389d956a78ee2de36b1424b0a86c1276328ee81a863fa84ad949235da7b05)))
(br 152 (br 114 (k 6 11 0x156b12a455ae48294249962c12ec4460a5aa4e9498720c974a5372d6065d9218d82a6b645977054a646d1) (br 130 (br 104 (k 8 19 0x5aa7cb110faf94d4f6a27f1626aa6ca91592b36b53511b69214fd4e4551153692554a92ed714552927aa8c9d4d177112eb0fad8b72f65aaca5f29c835243056ea8a4ecfd6f1616e9396a549e49e97a93a5287a3b511528bab6c12befe2b4d52d460aecbbaac90a8a44582536a257e7c90a8a578a94467ea893e6e57ca90d6c12233f5469f331374d917546b6bda7e21f15a4d0c6096a43ea22ed294f68a2c5294f487d464e2b6bb33e42152c129aa4a6ea7d44af99c8c4593d84885a88a2a133d5347d47415eca97a3abd2125899ead5b90f474b52b55224c8912644a9456926b707922c4d56ac53703) (k 4 6 0x27ab10c1445093faecc3)) (k 7 13 0x4e4c107d4bd3d43d3b1526a93af44d67a97ad44dd0f2ed626089ea2b1b30c285624b546284b54fe7b338884be2aa122a8325d372d5a24cd1b2d63a91b542dd2799987211358da062c4c14a6461365bc0d438a841a5abb51d1530c91b45ab09))) (k 8 16 0x528ab66ccd032064bcb1609234d49c92e87ac5674bda262c935ec3362b3354c45e073b4be2220661aa699c465a40ca730c9eaf73315ba896e9a9361835b91976284c126a5b976b9526762de6715909238eb549696a90853a52a8c84525798ac5c14f498aa532368891b44b160854643495653927f291429488d12c7b22da22dd5b03668889627f2349b136d55d9870519a459aa358d53d936bd8d12aa68d6d6b11568ab6ab2aa68ca646292d55d987091214a4a94764648e0648e86e5)))))))))))
  · exact (br 114
(k 8 19 0x5ca7a6b987375352d02854ec12f4c39b81f54d2b5825ecdc93b0d5630c619af3d2be5bc9461d0e462e45d91ad52dcbd30e5a235272a2b696e9391e50cf44bed6bdab6306774364c545a95a2d52d5b8b55d8b525cab4b58650d7a50d4128501608ab2ddba2676b22d532ed3b1565da773159d612628ad6c9ea7755234b9a774364c5c2f45c936d796a6a0b798b24d53062e948c12c4bd374d792c0d4b0b7559829297a4949d9864b96f019688d5b54d13aa6a5ac324aa8af66e0b729cfa4794244a9b315448d5549514d98d2593111366092726cd75ca6a14b2ed7aa4b267a11653af48f4dc9b6e8c92ecd79892358cdd40e4b1d)
(br 140
(br 144
(k 8 15 0x27681b247d264c311a3eb04664afb296548e8a4fd23aa89fa6e9ec8d2f5345459267ced038a85367653697651572bd4d9da97454bc60afe81d565a4f53f4bd3719e64ced0392af43265ea0a9a304bd1f67681868575648ae51d833b2769bc0e5a28a9baf55d53462d756499ebcced0392896abb0120d4727cc3534bb9aad450b1eabaca51c9f2ed7a27f1751d274de7a49e9a55d610aae5559a6cfc5e94735d57a6a6a5e53796cbd27a588acfd414dd2f25f4bb58c93045399e5788d35cc925d825c4c95ad344f9926bcb45c9933d14e1ad3e6baf40d2939af3f27ee61af73278b94c4d7a5aee7631a8d35caaaf4649ae4feab3d9194713e6b9933b0b76b906ad9454f68e64cde06d5)
(br 138
(br 81 (k 6 13 0x25e94dac2dc874ea1aab2bc992024f84164ad41b55528592b913f13e765096a5c93ebb038d444110a9128592bd17a5a9aacf0d52dc9f2ad72d7) (k 8 16 0x5d982d528660ad493a4a9da5abd246a1a8292a5a60e7648d3b4b4fe80a6a40c4dd0c30537a68fa4eada5ecec9dac6a1cb4689825dcd6ce4ed254b43f922c113e91ae493a6ad1baa540d727cbb9aa4ad51a2952cebd9d864a021aa5ed9d8f5dcec1373b516cebdd6c2ad9280d0e4e2f4d191a1c5d96e1ae67a44991c43790a2447fcaa8ad12857a4ed2d284509228512a8d2e2a889d48942bd648bb55cb6ab36910f456a9274fc5ee45bd09d354d69f192aac8c4fa55733d12a6a97a25ad52f44f9779f3f8ab2ec2ed0655a6f5b156addccb1dac5dc8c5dceeae27642b244e90ad10db9b483559323455e5b89549576bd48850af413a792850abba6a4db445d9235cb56d212aab156c12e4bd2ec5e8bac90b64dac65db556b2f))
(br 129 (k 8 17 0x92b24af344c126e9488329cb71464ab24aab3cc1969431af4b4fe3a5ed5b1833b92af4589460892a662309624ab2464b065a1624aaac7b51ca3d2e3a9aad40c0a7f7950e6e1ae4a98a7c9695e53d8c8316a4465a98d1c8bc757a25a9ad1d1d67898a7e9dd15754752524b5d12a92a8a3fcb592dd0b7a2ad25a9823c9459e84f8dab92bc5cb3c36952c90f6b72d264b0415e8e41b22b899260ad65a20c60a8a5bb5d3d9a896a87594f64ad5) (br 150 (br 157 (k 7 13 0x52c36b172f80ae22bf2509b752156298aa2c90ab25e02a3992c114db2aaa92a8a13a54d7c412aa6d2d592578a129caf2ad823048bd1cc967af42857a51d825c8bd6b8af142b94f88164471544c114679195315d84aaa4a70dab9305922049bcc55152cc11925dcbd6ad51114c57a2a56227d7245cb96795711ea3515922d602dd) (br 161 (k 7 16 0x1274dd5f0c3324d733c27b38c6c793e2d50d9f8c12f4c94349f35f9659c8ec9d8f4bd3fddaacaba5e939378b1718ea9a5954d60e6e97abe58d6f57d6735d559fd2c9f8a2cfece4b9aecba8e4fd456c5692d66f6b) (k 8 17 0x4fd2f49c2ce53b24d730cc19f8c130e4e1836717d8b17ad7978d7304b59baac978b3cdd274bd579b29a4f64ea38356ea58b22aceed3d59d8b6be7e2ac6f61d9b6edaf97aec2029497649de5494c71e319752db45354b563c77d18c958ca8c746ec06ce2b28e9fd654d4a351451a8a2856b7f2535714555d833594694d366e09fab96e7717c8697ad76edaf1af3797867a8c5b262aa96e57eceb553451a92aa96b2f9fd2c4bd754f67e8ba4e9b92fcd8bca029ecfd4749d7651d1d4bcab28b8f1769f59c98af23194d55ecf3729a51cfe97730ee539ae35f5e3229ede45896aa117ad79b8d52d455d455e8a2d9d316e9656a8ab5acde964f4a4e0d3f28a5196a9faaf4ba3aaa61d3716d566aec3b5e9bd2d6797983565555d62f6b))) (br 162 (k 8 16 0x17f123689530d304b54945aa62d5159ad975a18a72acbb9d84aab2d1d6d734eece2548d374bd2d4d5a59519e9435448b51962c9086d66b69e861c34dd356974713a3698214ec92bccf354b730dba3556a92c04558c15d6f6182ab4dd162c2a4aca9ec3494a7b671824eaeb43a58acaea57a6f7b52cbb91c7491a86adad69d9355751d24aa8942bd24aa1931bab756258d6b56c5356b2f6e73bb385255763f0680a6a9da56b25648b12c7b26d6b1aa5ececba1bab15d5590dd58aeb2321abb0cf6ececd65ac25daa6e97b3b2d7435196b4345255132773b5c8d4356e7b3f) (br 165 (k 7 16 0xbaa1a9d2544995e86ad45a9514aaf45196e61951a3a0264a3add2ea4a8bd436a33d28e9ea02d511ead89aa9a5dad4954f45a95264c3433d6a4aa6add182a8976d5b98609931d4345a8afbaa6add2aad5c08b9ad4d54f5552daaae049b9baa6976aaa7b5d5e8aaa1ab52f43061b81509553544e9aac1a494d4d6773f) (k 8 17 0x27ad54d50d17a67a02dd21a6ea3a284af24a4ea9a6ea6b3b9f8a12bd654eec64fc555254d5a228f3f58cbb6acbc1a33f92a6a8eac4285016a99ea3b489fcbca312a3265e51dd49aac6aeb5169664b15d64a48d758e949535478686aa4a8edd55913b2f71a2acbd4ed6b2f086a6a8edcc8151e5e2d69dcbcd76917a9aac67e25eacaeb255353524f0dabb044eaeaa697950d5b929238ea1a4750d608a0a8e5dcbca1a62a3ac4a35a837526a489e94725655555e95eab1462c4a35ad8c7b26cb1aec16b7592a1a55e6a4d50d9ed6c5adae7f5d30ab296a6a9175d91d10d55ad4d50d5458c6b98ef8ba18bb9193d436b6375659d891aaf8b1ad731ec9b1438ea9b7b2ecabdacaaa1b5b4ee7f51)))))))
(br 145
(br 134
(br 158 (k 7 15 0x24e4c66aa8aec5d55550ea2b0a625451a132baac3514c5ae50af497083244a949d432857a56b0caa8b72b4976b8d755497618aad453549d76d52e2c89430b5714892d98945b0a82c924e365454556e579274d5515d992d1) (br 151 (k 6 18 0xc68ae5d4f68d3f2ec5b1334b487b89ed8b27eab56d4b16ac6ade3fa2aaddb41826bcb6dac4a62a90cbeed4f5d9164b736a58d752d55adcd45d916cdb46c5a96adc9ca5a4e8aab743) (br 165 (k 8 19 0x5fd5b5d9264fc8f22d57271dc5d93e55adc5b90697176d716e579ae1fcd719caf23c9f5d893cfc4b98c9f55828c9c671dc9745a544991e4b95eab9ae4fca798c9f5d8bb35c965ed8f27d56170ab9389f5b8ee6b92e2bcbda7e5793ebb1768b0e2b095aab4a8942dc4aafeadc9cd75d8963313f5b9ae57893cfc6327d562dc6735caf2ac8f27d7619c7725d161764988557c9c7709f5d956b725cd73c9045b88e338ee5ed356b84a9169faacaf30e4e4f0bfc9d764f9ae16d6e4b8a935caf15e4793ebb1768b4a974bfadea7a7e968ee2f77f53d3f6b84fdfeee4d56d5ed3353eae55e8618261ab51d17b63c8bbf9aabb939ac5ed5fab9571dd534b56e57d51c3851535a4adb7f9384f346631dc8bd3855b04bd3248e99327376ea5b5511768e99327b08c12de8687) (br 67 (k 5 10 0x4bb04a4a86c9374424c48fa56e3561649314b57a2ddba4d531505a359) (br 53 (k 6 13 0x5497b6b17a68992ab22caf27ebb081246fe508c2284c14696b3b8dd938b7374bdb24d5ac95149ca4a4b334d543cf860a35272d6579df2224ebb1ba5b992ab22f0695) (k 8 19 0x2a44c57a8bae2bb1925a9a2a8aac8b2135b1926b9414fc23ea64fe6c47dec8b8a25ed6c9a96e4f24e96a7e9a93f4d6b3bb17ab893f8beb5764fd2d28359b586bc5c5d9d571264f62f4dd15293b25562ecaf4587763c6b992ab24e9aaec96a2f3e494a8d250949d432672d4d4a1a829ad6722952b22848d17ab8d657623559b589619260a54f62bc9f0bb4ae7d165d1495567ead88ba1a6a25a9397549e7ebb127649aeab093aad9260a2d2a1824fa2d6b12c9a8c94aaecbb83))))))
(br 132 (k 7 19 0x324bb19268aea30ca72a4ad1ba9695ad935cd53446bb044fae41aed6b7a1a54a2afab6aba9aa4a8ecdc5b9766b972689ba192ab12a9f35cd12e4b7a1a1d311b29885bd0d3b6a955087ab96f4349dba2dcc335e3b4b0609b3432ec499225bc955a4c8d12e5252b4c1993372963ab126296942b6a3b21) (br 138 (k 8 14 0x9f85ba56eb5511635d845e992870ab22d2a254d6b93445592745ab72f1272e2bd6c85eb652d5b895142bd2b5862b6b72edaa286b6a845090a91505516488e9932750d3514a2857ab768842b242ad5e96a766b16199a55733d15a5093f2ae6cdd52a26ab0d650e30c68a3c9391a5bada9aa8454d334eefe55ad77913fafadaa8a6ad79ed24649615c97a5849527699a8a8d2ee42ac2b75b42ac6b60a8343ac8c12f45c50adcb24d14386aac25cd7cd12dd439e8b750e5f251aeaaad6979255ac4f116d1cbc5ae7ac19ad569daf7370d75caa2b693b324d92a2bd9e8b6cf69e15eb7544b9cf6ab21) (br 144 (k 6 9 0x1552b45d9729393949d555457a3555556cf49eaa2aacb46baaacd8f6b585e972b71c4ad4d66217ac2b2456b667b1d) (br 142 (k 7 19 0x28697aead92d4a496e0dd5e96a6cd64b15bd3da19499ace49ca7b691434de7f5d0b5a182b37b559775ed17439fd449c87727e4fadcd7a194998d2c0dda8cf55f0d645d0ed6566f6296a4d0d359cd14a58fe2bed94e47f2e657d45359e8bdaf5352be4a4f66f332962dcc1b26cbb16bba965dd3f65d7f5e6f6ab085559262ad868ba197b66d3d9bc9c2dcc32ac8b52e872d) (k 7 13 0x4e5414a4988b2a92ab5acbb9ccf44f5519c9835513950d3b56e7a9b93d98d14b52ea16ec92ecc32a2bd2e427ed69db767b2d2763065da764eedf591525bac6724b67a4f52da28b71769ddd5831565da8b3d9fc941ac8b4ecbb56e7ad5))))))
(br 90
(br 134 (k 8 17 0x1254552d1ba96c9c319554b4c9a99731be86127cdb5e5b1bd73ad8c93d89b29ed616e9ad552d5057616eabcfc64a82a749c9f1b759cad5bb0eab92d9393d563369b1ec29d376b27e4f88326c9eab1aa64a5aa0aec662aa64a8296a6d6b16e9ca5aaba4eab0a120d415ba4ebb20cbc5b5532fa863ba9e2ec1576d4d67f2d50c5b8ee2de66a3c74a3a5a94a872f09326f46288512157620251215561bc9cf34b1064991e4b95e538c336496922c9234bd558a0a5a93b0461b64c95652f3d8af4b4c336496922c94d8a5b64c950576951564f896aaabda669b15350e5a99a5f6b11796a82bb52daa4949f1edba282b88a2276628087b45cef2d117808a798902d9648831dc8f254a112a52942bb16e4a8faab5e8c92acaf2f59ea3) (br 138 (k 8 18 0x505212664cd51908b797d545751daad845c8faaa8bd508366ce7d27655e0caa964a14a82855540d5b90a6d6b2d64b0b690cec820b64da556d284ad344ba055a767d47643015b44756d54643553442f642a13c856b54bd0b256b2464ae546276ada6c56d363d956b7277514d65f3715197a425b53554440eda9aaa32f9bd3c4b666a7a769388f1f4bd33d462767d3254116eb6d564215ab71f5891652797c942e4915591d364c94b53657c99a4a9dd5535506b226e9b276a72dc81a7e4f88d4a8d1304bd27aae5e2ac5b2dc6ca6d4743) (br 139 (k 7 12 0x26f1d5044ee72ab95b81c9436575989baaa9413064b2d1032ed3b263375564a2a449cf6b728a50a7681a6dba4c49d9565dc965ab11aa5e89db24d59282ed069bcc4277316aae45cd5460d926ac965aa31375547b2ee3aa091d8085867e9cd557311ea1d049ccde4a554dd28460a832596a544766eb48b6cc55596a8220632565b6a6ca92ca58a62b749e4a5146cc760321) (br 129 (k 6 13 0xcbb132d064cdd2d3e85597b3753d2faa91f251929a9b33119252d6e9a89757c1fcb15388eb396eab12caa9ba96acea3af65b16f4ba184a9475557cdd1eca1dee4b1d) (br 142 (br 93 (k 4 7 0x10159c98a9d474bd272aab18d325) (k 8 16 0x63c3bcb53954c3652d3b95ed195fa9ccc585019b937aaa9e49d1e13f49d27651baaacb44d96e61946d92f686545434d45c98664a6e634b14b9fa662eea3a6e860a36c9269b80a4e92e2c52d212c4a36c8d216290cdc9bb754b49937495312e55f7b26e30cb123ca3a18a5a8a9c84ccc56251a42d918616f012e4ad609932d0b99ba62af4ddac93b1eb38d92bc93bd93349d25c586f25d5f66ca31266c9477ba189f8fe9a8b75cd4797cc45ba5f4f2024b53faaa63371374d92e2556e2e54743a596c9ba4aa78b72344c5365ba6b37a589bd2e5e16f4b1265ea5a9511ab128cb3aee5393ea5a6f2fa184a96290a5ea75dca5a429789e4bd31484a39fadc50e969094b37998365265e9922e4dd96d0ca1a662c3674fe97374964eab266a2a7e938ab5ac30ed7374c65a5ed2609f2f49d21174a34c5b27b)) (k 6 10 0x29f674c4609866ccdcae92fb6d5452e6e54535999355456d1b3319dcb4910ad9d8c133cc92b5319b96daa8b6cee5b250aaa4b713e8b74d5255a555ae95ad5))))))
(br 110
(br 132 (k 8 16 0x49d2524aa5925435464f48ea5493a6e4ba8d56263252ad4e14653c9d254755a27b274dd254751145d6ec915a2ae4e8b9275bb65290955587921c955bb448ea4a49d2545d52538a3558a5c9d175bb3c10b274352947525679b2af14b988d59b927476ea9294f27c48aae5d0ba928b7b293e6b0ba35b267a27a9b9ab271554ff069ec9496c752951ae416593a729ba5288a4b5b5ae7a558b5cf4d60d72747529444514d737222939e6964455125a9b94b9ec9c2454a5595e56c752ac3) (br 134 (k 8 16 0x27c284f3392a49683da55254e8c1a2f2d22ea154b244bca7a2aaa4a8ead904f97848c9d114a8ad96713b6e1daf645c9d174381b94a479169fc9cb725d46ab04cb64855bb4492a5a26d6b56d335b8c928d56cf14a548a56889b2ac4ad6d3367922af13e4799e2dd464b45baaea3ccd2f0c94796f27a583ba8c8f24c93abcb650d4f25458e4ea32872f5ac93a5f4b29697947335585791e5399e4996c4aaaeb652c9514e559835ed432ad4628caba5c9d1745af41565b9448593a3a1014764f4b51c9396ea3d0cd64b62e51c8ba5a8ea5666c3) (br 136 (k 7 16 0x24e8ba77314d54f4bd3d10193d444bea2b4c0c1fcea5292a6a92f4ed17aaa6a535354e9553553526a9d2a9314cd2747535274c21d495355554d4da15e6a9869b5452748ce44dcb2cc6669d93397a2e4dd31939314d606d913355a7628464de696b58b749e62135546969dad737aa94b4c69e17261a6c5e93a5899e6497351296b79e8c32bcb12dccf80cb49aa4ea3a0626c9dc9cb727e5b25) (k 8 18 0x2673d4ec99a92a6aaa54e7b391599ca7b3727ab396243a4e2873d4ee7227b3f27b3349d4d6c93da2cc49eca4b59314f6662ab5959ec626ea949e772d192388c9809434f5554c52f2f62974354e4f4517a57ccd224cd2f49cf224c4a94a50d5149d22bd2be722b5590851e6024cea298b2449caf6196eb1186b92a24ce6258af480a622e4b155b3e5a22c7949c4294a294512155510a7156962c90754d8e293abc3f9273c901545312b4b164adca1a4e28caf27cd652f16bd8af2d8579ac8728cb15591745af449c5b9926ba58c92945d9e8a294a3aa6caa9f562c36cc742f4af5267242854a8a2a49d938b796ac455a8a4fa5a872869dab73d8bc94649aa4c57a5c99e33e5a0afaaa9694653aac8b52e8629d3345cfe4694b4b5951fd5598af44bd454e52d52e86c92d2b98e8558d19e99f174d64b03))))
(br 100
(br 134
(br 147 (k 8 15 0xa1d64adcf45d9164cd56ad899aac9f2f0a7285335da862a4ad50d334d91650d3355a8cb3aeabd8a3a1c84a7e45cf4cf9114d90267a5461917a3adac64f6675f09fa0d731bd76425561712f6e6c799babaec55d77ab2ce5c4bd978f78b2628ba9897a8e9b2ae872d0c1a29aa16c8f076278c69faacc311eb3afe426f6bb1b9161765ed4c834fc2b0ec6322c285769b12ab730f46212950fa4454d4e9a34517661b54a34b) (k 8 16 0x9ca8b1727e09b5b9171727f6d57ea6a78a926d5fa393da1cb49c959969759fc943667e84c74365439692d98d2c2a5362d8f65d88f35cad55925554c0b53154752d4a92d56d552fe45c4f4fd564feb75f22e96aaeadd0e7a16f1d4b543a5ccc0cd6b56ee62b69fb47335585ecb4304bd2dcab96d2c17ac1cb552b0a976356cadac7392c715b68bd2ac55ae65c4bd2ae5ab70ab2f65aa9c4915504558df2d52e872f))
(br 138 (br 155 (k 7 15 0x5ba876b16eb5a6c4593e81aad3b13e13b84ae2954dab62aab5cec962dcc13d8910fe939ae5ba8d565ac9dcb4a1c74d6156a0a54ad11d4a95b55404d13cd9cb585596e9fdaec6a9ab659e764ed5bb6aa256e4f3d1562ad6e2d2a09b45747686206a9a0ea32f2aa92a7a4f71223a9b236da93aa321) (br 128 (k 7 12 0xa4a229d1274e8daa108f285765ca344769222db250ab4b395197a944cd3b4be86bd93d59e4ea8d049f94399a762a7439793f4cd4349e7a4fd6b50d3bb3cb493a4a56d4f4951d49eb2c18654b999a4e8ee449fe9d4f9e89ec9d1db3d7c979469e9596f4b94f4529732d2231d4a943369791255148479364c117660a951b55) (k 8 19 0x604a123a505519694197ae49996997b449d92727e66a1a720d74e8f29fa873349ebe11a4d96e93a86a12e45bc4551968afced334852f1679da67270e743a0cf499a429ca82506864f57949ebf5b05ccb51daf93b4fea227a42ab3334eca8a7b2d2ee5bcbe87552b6a9a769993358d1daf92d206b1cbc4ff16cdaf733a1d3c5553f4ed394b6ea137414752db394157d1dac89dab727475339ed2448902888b92b44e54960ae2888b92768248a56ea45d27095c8aaa911848112a4cd5aaab0541ac93b1432dd275f57745d4db4a929cb44afa4f7122f11222a1cb493d067a554d70d6b72d2b9a5aa0ab69dd0ca1c9e5e2da8f35cb6d564325))) (br 106 (k 7 14 0x13b2775149c99a5e93a6eb71464ee7a1b57298a4a1d53b9093d4c525486664b551296b7979494c5254b64f1125a54a6690a9a92c0d4313193a422b496d6481a772192c2449d2d20375645461369dcdcaacc498cb6ce15f99a876b28693a2c99aec93d6c99a8693a6f3b9e8b724aa917298a035149e4317) (br 94 (k 8 16 0x15f5cd694ed37262c094260cb4988428b72149d4a9433d2e4b696f3196c452727293a5a2be5b9532d25f2788c942a4a2d467a98a4e4ed3392c84aa95a98a2e2d296aa55f2de4aa1c0c235466b91e4f84fd1799adc5ba9f035b49eac6a4d4481aaab9a5a9bd0d27558a1a6eabbd896d0d032d9510a7afa6e96d0c9e91ea1c9d1649cb38a35b90e6b94933ca35853d93d0c555335ed6e4b533a1a4f3714aaacc696255250e25ba4a68cc5771d) (br 142 (k 8 15 0x2cb315b5494f455345011854f50a68dd480b0abc8fa9e9a345109888a381a6f2524e30ca72eca32965da4e81a8687af8a3206872ef06116792ce99a0645a1ca3558b14f62e4c488cf45da1cc6a528ab6a7a68972baa4a13645a1c7b304bb18c4b4634d92e4f9771752a341a485a4a2214592d7e06163492a301969091e43190e8b976c12454a95127909435e53155422eb798a6e938a34cd854268650eaa85968852aab4cb69222c9b93f4dd2198a92852435520298962a56c8979654ce97432aab4b0697c9606ad) (k 7 12 0xc129345277391769e9565d6772d2ea97a7a2bf3365d2f0a957e76b1db65a28c954be4f11117bab0697c0c2347d60c5d95d6241851cb48dba93749d439ec24296622772d4e4216769fc2458a6703928254d32593a02978b4a6f3b0752c5365496f031254c565406da5bcb6422a71725aa0c950124a93c867aad))))))
(br 150
(br 85
(k 8 17 0x16ed70714a51145d252a5aea512a8d2426ba06ad26e2564e8b9254fd0d45c45c635babea8ccc54ced4b50daebd0a9152d75e93ab12123f8958ab3c9da2e8188a8d656c048eca52749492c453928699c365e24e9fa670d40c99c7509a5925ac8ad4451d405622b55190b04518c654853c348925498ab5215e895578ad255622b48ec0456a670d27652cc5761430d455212c44aaf4a561893a1290a2ead22a90c04469394e95a84c3582d9)
(br 75 (k 7 15 0x276ad4542963a1014959f2145d5a2dd598aa1ac122a8ea962b49da3a45a96a55c962d710d4a8f29085cc7562c321a0d26b20c4f9067b16c8b1063595a9b15588a934b50d724f54b485861ad4b0a156a6d6e52d211d582d514b1ec9b14a579e521619620ad484c69b1ac9f2d67b45d6ed9) (br 65 (k 6 13 0x5ba850316e5395f6b1ec8b52c1aaa12a56ed705461ad52dcad46aec45daac32d6a595acf1114957238a421bc5b15293a2c90d2d42bd14235d6e619114857ad9) (br 60 (k 6 12 0x7f434ad21a2ed4a56a3488a426098d1bd4b50af42f51ab111d4c54a8696e4e962142a52c582242951d5155e986d913e212952248b8eb0d5d8712b5215e99e6093d45d270b79ec445e9830d48542d5) (br 55 (k 6 11 0x30c56b3cbb2c4b913b93a86bd0cf5e94a5d842ae4bd2edaa2f4b16c85295a3596267a6c9320292a1aaf24a86aed828d) (br 50 (k 6 12 0xc32962b65e90b045b99e5689561b548ba4e908a38aae4b1121a5962bd16e6797622ca5b5d7a08b4f936b933cad2dcbb6a8bb2c458af5b217647a95212c4bd33c4357680add828d) (br 45 (k 6 11 0x60a94b933cb10d74d8f6a5a76d50b258af415e494a15db048eb654a2eca514b60b5e1a35d1d2ed7a678609d452c7b5b97a44972d713f147174ce1a92aedaa8d) (br 40 (k 6 13 0x21a56b045b98660b54b11aa4eae4a5962bd176b5a069d85ca6c2b62d3b1627b0bd86aeee61729b1ec8b2033b2eebe1830d4069606d6a95a4eae4b716e56b5cb116ec1364a1a969daf66e8d) (k 8 16 0x8999a2f6b62c28666bb1aa8a97b3b1335d9099d8f44f8fe47986578f64fca9a4ea7a8e9fdcd6b26a4f5254c54fafccd76176579464fae4b12f4569aa9897ad933ca1b067615fa9a345652199a4e97e6cb9afea9dac50b374317260cec30677874d8cc2673d406220755dabe50b54d70bb528a15bb04c3182a8942bd868d54c6421b267c063b4b11aa18cf35cb130c46b04d94d88d354f611a54abea1dad1614280c445ec76962be57b54d930480b3e7650c90a3b4b2bea191da5a2c6c97260cec7b1ecdc5c98252d3b438b9978d59096252c592c57a0d64e9169f26c6aadc5cabc485aabb2c45d8d690962bd1215d9622c57ad914b5b9164789b57976c12969d8d65eb3d1a47)))))))))
(br 85 (k 8 17 0x2671150d3f4a5271825b867b386897267982b71825c92a52a5c2b4a5405b23657b5a5215e972d79f8d79985d972d7304b79785e9b34318525545a1d24b3cf64f1d266c3a3ab39452ec635ed3f2be4e10656af56e4b8bd4bdae16ead2bc50a74a512221d3a3caf5a227e4a94b2735cad25d864a4288ad2947629535514b8a02b1e3c9e09c852dcc6459359f8bd294853cc9d3924e9fcbc21ef73360c34609a230cb10af4449f58858a5ed91a55ad107d5555ac110ab98e8d12e4c15284a85b91a95242ad6b986b9274978f2d13062a267114a48bc945baaa92aa32149c49e7a5453b49e42979471504eb5cc15b858ccebe27ed9305454e515a188ab4a92a7a792356993c757b3715a2b429576d930c4aa42cf25ea68954bcdac6afaaea7a2e4af52b444dd2f568ad46b049d8a8b72bc50e5ea5b049530e1b41) (k 8 18 0x4e95a5c9871513349d358aa5288a4284cf42ec4d56ed51aac38a9155ca2294c053111a4e92945d82619174c5ab0d0c133cd13663a3448b1ae499b2689171d5682dd1a56a7b2109dc86f7252429ec5daa172aa9b33b0ad6a9af211725699e6ca8e2a3049f35cc316ed136427e8d90a5e93a2a8b9174c527b6917485279e91549e9ad518297a4e30cc13462a9d0d52bcd12e53b9ea9697a9430d0345daa68982ad2c498a524f6429394349cb78aaf54337)))))))))
  · exact (br 116
(k 0 0 0x0)
(br 112
(br 134 (br 153 (k 8 12 0x548ee4f83295b2343c2a53656c952b7513f275755493f2768a48d0f6c841ae45cd4f55af451adc494bd9faee5a2daa494e4a8bb92a6d832f0ea1d55a1bc9baa8932eca70925b982ad42a4a2eca724c5dcb41e52653b054a524ad2f460b6424a791bd825ea4d2a25a649464527e26d8296cbca4a5b412a24fe5a60a7d8b2112aa4a0248d51274bba632d58ea626ca32ac9e2c32355d2f535313184bd3554aecd112e4a92f55af4c99f9214bd632745bcb53f3d2a2306529692d43ea627af74b) (br 135 (k 5 8 0x16722d5b5ecbdcdc4866ea6a6a92d4cb1ae651aa74b0ee30460b655ba9873b98bb4a5472f) (k 8 16 0x306bd95b2ed3da9947210bd2ecc1b1926545054053da9cb48c9254a6b612655977214d480a7b2d466e61364f54d539575dc85352ca828a79ea032d24280a0b25a989ecb43667aacca5251765327a92d4ec6484b9af6b5ae4a72a4ad2ac559294951aa0aecb5ae6c951cfc9f849ac6b58b951cfe5a989574fe428cd2c05ea7d2e60d8c9327ab4d4e5abd8c4aea172a358ed6a5aa72d146a9cc5514944f559b1ab6a5927299fd1c5d8f62f4bb1165e976a72ace608b4967e22c5dd5d9f9683292ed990d4cc64b54b485069485710ca5a8a2b42baec62ade5a90dcc62911425925be8d4612944c25535dd5b294c1c1cbc62a9a9485dd4d4d9ea829789aaa2d92925eb144857a64cf5299f9511515dcfeae1d55160c9fcf55ba285e97664982d956d29848a48bd53cf5a34a65b23))) (br 94 (k 8 14 0x9da532d49436492ac5560dea52a68f5d9171b09497e7e29c831b24eaac4fe4aa5a5290a4d2e485295352d35512608978f2bb4845d956b13652d4a647091762b29eae73f55d0f4bce6364b1237471a157d4f3d316862ae92a873f2530f4992f64d2117c539b249a5d3141892a8a90cf52991c6427d8a479b2295192243ca5d4e27a6a9e44fc8460a546a8ae8749812a9f13e5b9dc68cfe66bdb069335825cc12553e93284b539887a9c94a8ec1a1e9307320d4e548972a52624d3ed94589e98a44a94b523c8d24493112a925e3ca857626698ae72f14e92a7d5711) (br 104 (k 6 10 0x10113e225235b88948d355d93d58b14909269195645a944658aad22249a62849318c9194cd3191b544264698a222ecb54463617656b1551909235053146c62aa32158a0305) (k 8 17 0x294ab2c4ad202b52e456d8a539565888dc65115c96e5cd1b3d851a7a4ac45054954a9886495628d335c98249c4426d8a60927290c5324c1398b9298c52226cae44ecda4495c6b5181b4d9225465729e8649c6456a3253a224a58264c242b8d6a3b2629a671b9f8304b99fc450911641ae696c6ea62c4ab324b94d492a549d2942c52d9fc16929f1094658a3150a15ac54a68a9ea6a92851b14932b54a1731114641c656a12620eb6c518a8cb660a1364489da671146e7ac52b44993d62c942258a5895b054a84b982588c14650946d3ec512aad03cb152a948a358ad44ed1b48d8a294b52c5b3053b862a329892b35294ad12651a66a8c9456d8a31555525b21f6a256c15024f52928d252550545c848091146d2192a8a469114867a918a52856916a499833f48d1b17244c854996a124e91b4255a27a5dc45aaa9))))
(br 129
(br 134
(br 69
(k 8 15 0x13556c4c49790a6a14dc1e2e33370234dd9be0f1626ec94d4ddadad71509bc652d417164dab73d09724d5f30d57192468afcfd5782e0f1619b0526ec9ad8a760d6756ed729262ad8b2cd66e9089bc152d20ab2aab1957c3366f35949191b3053352d3567b4b394619ca0829a3a1264834e63296a4337a5864ca4e545521ad95bb5d1c4853d4c53526a98c75b26a9834dd5b66d3526d6b8a86493661b644d919a5b46530f)
(br 77
(br 135 (k 5 9 0x4a53d26e9995a4dd534cd6e548b52dd86d915220b374cd6e4c9214950552b442a5924994add) (br 153 (k 6 11 0x44592c524ca59211823a9134b648c94bb64354995d45ab05519086aad67a49b44e50d95192da59cadd) (br 163 (k 6 10 0x1cb7325ab3d2d5309f324c394d6c6487e27929485114b4afaf7930e91956d2944464ce4922daa5af69add5113a8a5354d12326eb0ea337) (k 8 19 0x90a528acdd871bd973942428ae0ce59ba3acddcd6f05b94f3f70ca2e6e6ec38c19cb37b98de4185959bc1cdf5767037527375bf067291d484a886711c872de7f83c5d7c0b7c5b475f61d732ca6a893cd9cb37c1d5c2d66ea0898b0521252d14f4d525253b660a2beb6ca48aa5337649156e9cb5b1513f93a48526486b653a2a72dec4c52d9bade4153516b21ad9376ca7b5326e30672cdee64f6a62e3374e4e5ad951454e5bdd3cb2ade4e6a29e86196a9b92ed9424a6a729bb24d1396524f4e5969514f4e53154d8ea434b))))
(br 61 (k 8 15 0x146930c935448d0f51b0cc1d59ac6caca465514d6521069f1ae7a51a9c949614b5295367f6f12db99194f529273219bd1ce50a562abe2d4a53566a4689f244955b834582a513a87add26294b52dce561d6c48efea394759441ca45355e6e72929324c314e5b92661c8ce526a90d2d47112b9cdd0fade6c1fca71ae462dc59e7e27e9ea75bc6a98e6b41851c8c37546238de6b618c3304b3a46a71fd6fa59ca16d9b23d5f30c96dcd5ba39293661f6b2629ba9ea590924eb61739ba8cc353e2a6cade13aa324ca7a39ca30e1f7b) (br 173 (k 7 15 0x13d5045b93ea8a6b294c449c84e52a29fa8e9b8791b3511b24ba2a53dd5099182b94f234fd474ced611262a7c972dc96728c717aa717a6a94a549056698e60a7c6898282a1eb74996c364c93053e5b93f5a9ca7313a0d95ec8d6b324b94f90f638653454e1ba8d15c3745617b2351d3fcba7c992468a95ad543d266b24222a5b92688a4a951925b96b2119260c14b6728a92dc7636505374c9394d6c3) (br 53 (br 189 (k 5 8 0x91a8da359d4f51c9188ccdd23355264cd23619cb4b) (k 8 19 0xa927453f56b7a8e4f6669f31c246511b49751d0fa7acea72824ccd2374e5334c931cad4f902468b94c8e56aa8c4fd4f51d3343d465d5594f53e72b0c6297a17d5e8feb7b64dd3549f8da6eb34c927e91ae4e54f98e3446d3749717268992bfc8ce55384df6615a9cad274c7015c8efe6ce6e9f394991329e95a72b55261a5411ba829929f2048d2649312362b554624687b64d5306b7a8e999825eb74a3a52999294653ec9395874b0a760ce59fabea7aae28e66879234cce524672cfd861333253e5c8c5344b93256d53c8ca093e4091a4c9aaa33949b84f8ae46b684fcdd238c9326aabe931b2609aa27d924b5836eade998de18a54a8cee3f854b64d53752672b0e978b)) (k 8 17 0xc9264d52dc3b0fe2f92f8b316b2a7a94ace9b8a311c7f235514d4bfd7cb79992d43d3fb793fa3a0ce5094ccd8a2ddb2539374cc59d7f538fea397f99dac2de664dd67a392c69d775ad4e2daa6a9f1613d5b8362ba9eff23419ca5b24625a8e9fa6ea79ca4f52d5042b0dd3063290a5b370b72dcfc53e46969bb33397164152909f5394a5196e53397762df46152bd0dd2257a9f0893448d5ea9ca508d5492a4f9314fc96b714ec739506294a3394569464b2dc769313748652a386e9829fe0d6f4cce5c590f5bd3351c2327e9b93f4868e99dcce52db0d63))))))
(br 140
(br 108
(br 97 (k 7 13 0x48d1751c5ee6e9fa6c4e70660e6e87e2c4dc07c4b9ba8d2143d17c5a2c43d173589c9af164fee64fd3629a94a6b372a462a3aafa6a94cfcb9c5f061ba2f9ac9b316458b12a4d64de0d264de8f4b29ec184f53e549ae4687a8f6b0fec1a8f1b) (br 94 (k 8 16 0x5ac912a49748c4f96eb792cb5a46c5a2e9b9ac21c8d539224798e54531485234f866a7d3b1b0dd0fa43a42712e438a42834f9522429f5686f0868347879324414f264e84444d136a34cda6e87edc4a6d631a0c0cd8351e96cda1f1d538a5d1c57e7652e6ecb9aca74ba2c878d62d84f96e838daf6732c42b96e09f25e96cd94c5be9666a7b4316e83306438b127ccd2dcc7a5e2c484b14b98f7b2583894e9f2dd930538978f5fe9743376a1b263b112468cd4f92e54a0c27ca6a19079b13e5b9538b08d5393e54decb636615cdd5f2bea8c8d1704bac76612fb34f891468c61bd234dc5627d8a2babf3b1ba419374ecb14b98f8b046a9d6717e761e48f18e6e27e2f7b35823696a72b4b715a14d4e38a3aa1a7c5395a4fe6c1c53e5b9538b2751693) (br 88 (k 7 12 0xd72315127479a5b745aa5d150c96e92f3b27e91af69d9ec235454d53d4756a4153a07925ca168c54c9305355693f26ac12d5ba9b097274c70e2c182860cec9b8a95a48d7b0e2d895b150e27b6683da7ca91dc8ab05ba93) (k 8 18 0xcd296518e6459362d46b16a9b28c8b4fc1414e9f28c731ae0a52e3a13a56add11459742a25bd2d1b419362449d82916691bc1ad3e5093a478ad2a5162e4c52d445add464b93675129475115c88326d6a60852d4e21a0c8b14e9b5b9ec26c8b828b9358dd2dcc751a42810ad45572828835a9366389d26d8220a40a2227f4b43d238ea9c7f5ba1cb59725496a5188a92eb9305164d88a9828b1ec7307b539163fa0c1ed4e9b5ba34508cd485525195a14279485820e22f838d2d37c58764192c46851c17168ea2a6696c1b8864eace1d906cb9ec1dc3da9d1a3c8768b0794693a9090e56a6d6e9314e2589faa5174dcd6544a7b173f276762961d546dd45454b352116f05458e60d6a33d93f48c4b0dd33552639ac53ade35a96a39ec548cd5b98f1b22d0623aa322a8723b0548536c9))))
(br 148 (k 7 14 0xcd16e61962568246ba8ed446d5a458c558a1428326cc35a845a22c95e84dd36c5608c9314c7132b7062454aa4ea8c24ab1266468a89dac4b73da4c265155b97ab4a2c52d3e538b4a6e88922a745b059a11652d2624d154dadc8eb242d5514dac5a305) (br 138 (br 110 (k 7 14 0x30ccd314a72f4c10369d4875195a1419da2c834f8a36189f2b56730d7ab90b5a2c9b1726295953ced4630460ab4bd828b92b4c166b241463fc8d8361a8e8785190e4f94e49c8d9b51c40cdcf627d3f23c9693a3c9679fa8c3c879275467b9da361273f0c59f9868113c9f1b4245826196a4fa3d36b1) (k 8 18 0x9b27cc314e9bac42849b5b94e5896a4e5314dd3a26c8b30d5ac9192bd18617d8ac10ad40a82a8a4226ca324cc9314c7126ad126c32f48b508871ad05485822429f284ad276969169aa8d720f29311e3b1ad3f1ec4b5736b46c6096a9f91e9b58b54485922f48b6093b5ad1b58827ca345cec51dec45dad1b6ab3426d6e4997a1c4ad11b5696a9b58846c971b49d589924298e2747f5a9825ba6c5ba2c17a60a5cc79d93645a4daad128651d71595594d7064e53d5052d1263f87f4da8337c58a326cd63d85198628d3737bd896adf3f1ed31b58504d76b62e461a26a9725ba0cb118a9b30e3709)) (br 98 (br 110 (br 163 (k 6 11 0x444c12d65ae7e8d8b128c9353d679dea44d6f64dd3fa58c31eed630a5ecb53d4d5459da363d0a899b37a59069fa861acc31eed61ac7b9da3657) (k 8 19 0x11b0c626e91a7e6b5187b46c9b4193f61eac4ef561fd363d9ab618bc6385aa6d1b3f90c27e6b31c9d8e69f30f565707b18d3651a9c2f4a891eb1258a928c589065ea9cb62768ba477f68d671519dacf7b26e8ea4a96a7f8b358f615d4b4f21fd1e9fac42356288932a74da4c9b84fcd6a30d68330f56356a30fe9b178832186393b4f987ab2b89f2c4bd5385892c8299aa596c47ace4b7164ec6ec08c69f9ac7b1629b49e35970536a2a2cdd35a594528c1ae6f519d9375154b45c2d64b3b475354da37830c1a58c19e49365cc35ad62444914249d51a0a2c5715748114666962a910682af6a37906b62d430ee761e46328d364ecf68ddbc45f06a18988a6a1a4c918ec4b20c9b30e963d95f1873f45d43b586b5bca7034922669e562931ec58a6e763549b30e373d)) (k 7 18 0x48c28cc75d4a1494524a791a629ba4a30e9a91a89374c48dad698cf56f51d65849755a8b15d51b4248dd1d519082366e2f94e935bd4760c149e8a3932932dc8382b3452537a5a764144b95298ac499325362dca92f506d118e90849543591551d6092125b655bc9fd1e12d527e9e98213546afac18299a335a311)) (k 8 14 0x1bac94450510564ab4b52e44760a4cb048e90688a124cb34374a16095a9314b0923fa8a8b6e83766f4b4ed26bd17ad12a2246d59d9824ed476693b0a2ced123ba5c60a9ccd6e8d52dcc1276a3b3466b74f6545054246ea0ab52dc4fea2c9262d14d85bb55112d4b912d276a224a40a77515c96add296b59054b6763746d4fe8e4fedecd51824d7a304915151b4b4eedd42586b1099234a93544ed7246c7b28d8630c6d4dac5ba2f458b560a2e6120ad495624198edd444d5669a20bd6e99a68a12b11ec9b0b16ea0b3b4984ed725896a6384ccc5112c57add4142d60a5951b84b454f3d)))))
(br 146
(br 114 (k 5 8 0xc320c61a6e91b0426d825c94d61cc491ca417ab52866ea0854cecc396c4449916d1) (br 130 (br 158 (k 5 10 0x56cb11ed4346e12424b54b53b88b14d50a1a36b12de129d9294456ad1) (br 148 (k 7 17 0xb51825aab4bd07d2853656a745a68632e5aac6d4cfd4943d434deb6526362d5695767611aaea3ab5263091355c6daaea3ac1b088dc253b14a8db055ac50bd27e51a36b1424c9306c222d1b56b344d9166485aa9d3b5e89b295261fcc74ec5aa6d62d1) (br 69 (k 0 0 0x0) (br 168 (k 7 14 0x68a4c0ca93589a26b18aa720c2c4a527cb714c629a26b4993a4fd4e519067b0245ba3eac6b627e8bac4d61bab1344c730cfe2c4a52dd260a558b24b730cc131d3a1a33716e609a3434fd4e9b0d1419371b) (k 8 19 0x2868ba6ec5af69b18264cec90c6ca48d13590953cb64849d2b2c126ea7a7e8dc25361dc84b44afa6e8b8b59fa369b3d92142506445492750961d6c49986263434852d4d5170b5adcfd3627f5b358f6304d1486379705ada52d98a4209f3454e6a9865895a98a6aa7935918b2abe9b20e875b46e138d2424fe1224288ced1b4253f4dd364fd1b619478328650f524254d4c52d4d6c250f2f7906196b3f43d43ad8a39da376f))))) (k 8 17 0xb73248d27b3f16a793042dd363595b3da0c8b26e9309b4ee664fe7a4b4c943d8a1ac35a4cc314d9bb368ba469f9ec9c8a3222b14855964951b49434dd3fa0a5a9b2a28ba7e5ba862dcc14da2c57d365185b0cc4725e82137415a8a7c454196860c85419ba473b16268c6e2ad513645c745245958852536b1146b99c93b1629b29343314a0ab3512925ece5920a3648c34fd629b0b19d97a51b15519895f16a162c131c58b26a29b1ec4da2c49cec4daa37b0cd99a7b352b6518a39d8a4ac4a34d992c58889fa87510b13359ba89ed334f51b22e3add09bc55929e8b611529d16c9358f616c7b5085691ab1316aaacead8ad9ba9e27e31b16a6c90c59ba2ad54d8c529b15bd8cd22b370c55ecf5ba26cdd5544a537372be26e6eaa9bb5b5ee86252c52c466b76362b25e9aa6eaea3759a335063d9875b19a58c6ca391a5b09)))
(br 152
(br 114 (k 5 8 0xc5146b91154451d31536b10dd48d8256a4c8da528aa464460ac3) (br 130 (br 110 (k 6 12 0x4dab592889266087f619355ec544d9434d5826183fa4d7ab14f40c958dd45894e5e8bb89585118a93a48d178484cac582c5) (k 8 19 0x23a26d3b150b784a222449714ea364b14c722a192a31929d2444ea64a5ab648c8511136ada858ac30369224eb14c764a9426cb784830d1d4d96f1522a4eca451936c564ab42dd4612a9d2453615aa5c253f27e55171b689e2298e409e4910794255ac6c85510449b4959dad6a5cb44acf51d62ac44b4994f51d58a224ec9daf29b52c4e9635b2f6b6a87474a592b522a4e96e13e6b16c9725284a22931cc648b6b5a2235a0d8abd11d26536618449224a94e9f2045694e4a4895092d474f29329a4ea6416d26b713248e52a562b0462897a18c72585896d3b5b86f2644b24cb72a28494f224f24756ab14d849a6d6b318933584996e9b12c6b5ace604aac4a5265366d1744dc754d3d88510aa531c5baea52ad435af50623a9eadc9726d16d1)) (br 110 (k 8 16 0x5cb15392d42ce51b1592a930412c7ba58d629e3632536136791ad860b2a8a92791544dcfd46d90d9266a8b0460b14c94d8871729951ac452ca36c8bd27c9930e7a8b0bd2b4c117ab1a584b1629bbd8b3d2cd63d916932765e8c51925a98acf91e9b1261d536c3588a0dac50eea43dec5898a4dced46136a8a6a628c79528e9fa6b712b6b5c5cbd09b5897b3bac95131423d36b124cbdb3862ac51d162b99ec546198a17aa0cf62e968a324cc32f53d8aa470918230cc124cb1bdb1216a539925e8d952a546b1226096ab125a84a8d8a16262a2a5c8b12e56b7528c57515ad95b9dcf66b11) (k 7 14 0x2f54d4748e97ab156487a833d26a87a829b8b1648a32525e9334ed6e50d54a79168b89ba19654f44d8d63dac6770f16756a3a9e8b52b56e9ad04484da0c93056290a6ca322d5a5ecde2ad94b49ba462ba26b149d09b2dcc58aab4bd4b54d648137375892aaac554d4f5a309))))
(br 155 (br 114 (k 4 10 0x1114d8d7291ec94a5b3b5ed5b48d4b) (br 132 (k 8 17 0x414953358a5ca7b5b136addec136c59165ec5461d34c115a589375b82845c54c1648629526b1cc5b13e54a2c7b27a9b6ec5c314b9ad95b2e6f626c4dac58b4f4619064dd6cd91368b8bc4427d2661905345354f516334c9358f60c14fc8962955a1aa3055348299b35a5882b14b718ac110558b4462a9ac94dca41626197a56d6c2dd8ac18286097a9ab15516aa8a9ec8494b164853da5cb40e25498a3fa7c588dd35b0ca7162619ec5c95253a0eb723) (br 136 (k 8 18 0x12d1a32928e5b54d4f517354be951b6e6cddc192da9896a7ad5364afaa2dd998c5524d9374d127a6a89329e0a968b56ee2f569b08296a609a26a9bb831aa6c9bb334d96c54abe375366b173a392653a527b18a6e972b485ba4c6b0d63db0c9ea2c4fe8ab4aa29b8b860db435d7d51998314c182a6b6d172aa9a2bd0a15458a5a8b94e5ab3d182cd9093d26c1836d2f60a3667ac5324cd12e459054554d4d905afb46535b02da7ca743cafa5cddadb462dca629cb71d8a8c5cb6a7b211a29eca46ecb5361265389fa3a6cc616260a7ca72a4314dd364c9589529b2e4d6304b716a0d6c552582648b5325ba305a29b3d8669ba68c548bb6468ca51622ad93354d5a422d2d8ab5426d3596b75473b1b25c86ea4ccd28d512a2a299a51b1451b662e1b2315a36d1a29d8d6bd336420a34853715516677b) (br 110 (k 6 10 0x2b2d93253922a62a7a9b13b56e2a87ab2a8cd45053d4dccc9c94ea08f65189ea2ad91ed419dc8d2d) (br 106 (k 6 13 0x649829e89b68c5464ac4c50c14dccd0f2b628e77234d52d182316b656cc1a389c8835c993751369e9614f6be575612f53d629e4ae89a5e99a64d44324fe49a2c5cb062b21) (k 8 18 0x19a96b14584ad8aa5a2c2526ea6d634ad4b64214bb095b2966ac40124dab14dca58a56a7aacad54116241916bd1164696e54c3506327d3626d1a398f72962b053928e16e61d2430c8ba4ab5398a83e95aa897b214b58a524b0b14afab54394b249e8ada773d524c58b94117256ca4a4a72414a394a6c9aa2c20b35a489b94cee2a1064f4b135c152928a9ea9216e51d262a94cee4619aa113660b145f54a66a474916e6196d574ad28d3d4d89b55c316eaa39d89ed6c5eced8b4588b2e5831590b645897a30417a6112d7f82c5422e2acd5353d9483d9152c537054e5298b8aba76bd856418963dc16462c5410fe5ba9616a4bdd48a92e79544c14d8c626c4b398609b47d3d8bd419170520a45b345d60b454f642d1)))))) (k 7 17 0x17b2346c26d625eb64588a529d352a4cd0f2bd2e48d936b1185b31d0b930c8d952b18ed04e52469a9234e50f45d1d5054a27d4e23751584615e9392f563054b4afa764d98a9faa218aa89ad3b22c9b9696b1373351e3a3144b8deb9d46364cd49544990c7418de4b8c7b9c6c56e2a8dcee6b110c327c53953414463a969cb09))))))
(br 141
(br 93
(br 140 (k 7 15 0x27ed12962f4d53667e8a896a22d52ac6a9a2bd17ad9b9a0c18c7368982ae8c19a8c1548bd2c58f6324258a0a80b0c0bd3060a344c72a4bd2c5b26acfee6454d59dac6a5862a2ad9a78d929e63356ff23) (k 7 19 0x15568add355aa1e62a5b1148d2118a8ac2420cc54d45896e9aad62290a46106bd4451584b5462b94276a4b460a5485597ad13561272c94242a50894e54a9b8295646a2a5b8c7628c5548d9285112549698aa931d6a15246c751531572589172a5824150f22254aac992c5a243d3b20b112d5aa4b4b526ca9315cb01))
(br 97
(br 140 (k 7 13 0x59d7f2eebfa7f4b58c43c9ad2efebba42b5ac650d4b68daf9fb0e2f4a92c521cb95c53d2350c9fa49673074b414b163882d0d8759d4b9a94f60d23909fc315156c95a25f15485aa4860218e9aa7f3d0feb122dbb47) (k 8 17 0x2d49d4551d26a9493a21e55c45094752a1fd3352d233bc5c8ea5a8a9154d46cb16225b672948c584af48897226d42365150ecd54b6a2a18b2b65299ab1c314bd4b4a0aaa5ea5b15485096c91550d1d18a8a8c588a12bd23a0abada7ea9c451d9e91d5895b54ecf1712ab3a9697b1dba25a8eb1533485156a92d50dcb31096b1529242bd3060a425474cdaa8a85ea0a2f63ab16e9232d52d72c941dd8a292889b27114a4b56a589fc25d4b43d4a5a956aea6c5a9b2a9638c5355050b72a67aa163c374b12e4c13154365106a59dc266b75b5ba6a98a82c443767a4a8c587a9682b662e156d90b54d96eb6cb464c94529564b56a589925bc1450854edf4f4cd4759e5ac5142d590825d5252d4da198b2d04bcb55262c45cb01))
(br 69 (k 8 18 0x4351c8792ea708653843878de4052da5d0c538c15293e3249f3555a531cc29d6e63a0ce514e178374955388d25d1b1e4d4d131c113194c4dd5e9726498ea70712359a278bc36a1e6392540515414d23652dbb90f31e8210aa49b31949505404a94f8b72a63a4308e91c5b1b280a3c86330d1449b2344b931e021b244c652522e6898f01a38dd23280a62e3b643659a3c92b8127eaea6b6533ec1d252d20a80ced4e63a184953137446bd023a18bd27d218cb24224862f52153adce6152286474bd6e2a4b721d6c6e92f8c90192adf831a26689e10d1e24a6f5e98f47068a35414752f17a63c1521239210f8f2a7419caab) (br 65 (k 8 18 0x9d04b1bb331fd92295324f8c54cdaaa913a46552d10795483cb15a2a715227c6d2a5aa0f69f45c6aaa59223311365a2b51115a89f998fe2048d264790f29f12e4f9ed4ec70f625b014248b8da40b76a6454dd999b248888b443ca7d4eb70f6e50a110946d444c94294cd5434b58e5c96e8b8852d4a12457a2752d548225235ea5a2f62ad913a42992908c95a96e274431b2895ec14242d94a4da4e8f614ed9426464246cb1e2acd091b3505455b22349f1457a19aa72f54236622d1122091424c92659a82a9c6b638bd408d927552dd8c826cb76c993151b31948459d596cc448c93ad126a8ac266219add344949a3059284da2e38a743653695234a52a4b71b296ad454a42b90f62673f2955218ca96391990b3426d1910aa96396a1433f5b95b51c6b4ce2edd11d455056c866adca946622d1809caab) (br 61 (k 7 12 0x404334b568c6525068dce326e9216496e730d614e6ec6531b98a7bfb2e1a3254c6b7233944052568a2e21ea714ec951d8e2029291c6f4f8218cea743c3325c4bd1cc631460a6a5a95695125a9b44adaa71705ead8fe2b697dccde345569f25ea9850dce7f93399ca9b) (br 57 (k 7 12 0x90a2e274d968ac4444d9688994aad48ba425096a689bc30481648812654e631424650f6886ea1f331ae2e45f0eb711512d80b04648f2969428ccc6e60feada677361cde9f39488a12334b536488b44b9c84224e2364d153af6321930520a3a9424eb4515928c9484b52dc5bb646cb460216f170c65b8b79ea4a29e32bd6e9caab) (br 53 (k 6 12 0xa74554718e68cbd4f22e63c0525394889aa2224d63b3d6e9ca2f6c93746f25d0f0971b4b766a2a2dcc76e9caab809013964b3305ea4268c144849fc298533952d90b148952dd8c9093764a989cb23) (br 77 (k 8 17 0x1013443389752d0f4393d29d92c71733f91e37a7c29c7f51da229e7e8b8558fe87638c194eb7cec80d4c63c3c1df0625a5c527068ba5ad9d2c9fa2e2ce9eb758e5b93b68aac8625c6f326a5a1e4b9fd6f0fe43d6753d475be7621f3b3b8b752c31cb74391eab43db231d054d65a43199cb4312f25d8780a4a374404d55a9ba4b9018790c6e9d480a126ea26de2e6436c85b98eab15a52956bba5c809b243dbe864149a98eb7acf3b20a43a1ed94b441597808d9c39014961e222c94bd4d4e25a88a5c6f18e9a9a2558df43a39ca631a243d2d888aca5b15475aa9086ca22c92349da22972e6a122a4bcc61991ab59422a52f41152a09bc324b18a9b25aaac3164225cab63cb50f80837956b150d832023bcf45592a5cc971de5ec74d44f4b180a52a96e896c04dd4764a1bb732adcb33) (br 153 (k 6 14 0x4452111d4b5119eb744b4dd54af64b68627d1a5b8a9234a4a5b432dcc625b43234b7d18dd50d15234b7ad943234a701494e5) (k 8 17 0x4d51739429c4672a4ba314e1a2a780a9ecb9cb732ce8b9191c46f6393e1ba19c9768cfc33b1c43a7d4e17aa73746717c6f17819c8117c8753cfc438da4ba7ede202989c43658e14e47b6498a7d7a365a3191925c99a5e9a256d294c5196ca12a92828e89f8b6bd3445f53adc862a42a49e9fa2e8731c4788e5b98e5b1474794c3767e6892a63a9c1b33f45cc72197c40517202c7219bc31c8697118972028f27c68a2e0b6434f92f47147478bc4fdbc5ed6c66276a4a5b011ba68a24218432253f4f89f17a62b7b644eda296a7e1e4975e8b52453e0facd1e58ea731d0c1a305374d98c9294f4dd4564a2332909db35498cc5494a2ad14f42f4c718c433389f43b653118edd5389e94e8ac9531ad9cb23))))))))))
(br 97
(br 145
(br 114 (k 3 4 0x4c52948505) (br 110 (k 7 13 0x7727c83266264bd97a0b0d2673f1295e8bd16e0a4a98e28294c562e32559266b1cbd058682355312d3ebd274b92b6135b22e6390d426b631ed67b1298ca1a3252d4e5314a5199e8f627e8bc6494c34466529edfcd6ad8ada9f0d4f6674b0d945c8513d48af632365293889d4b54b9a90d426b64351532666ab) (k 8 17 0xa14b49ea528a84aa33212969f25a49c358a2125093a8ad6c86a334b1294851e498de3faed7a60c1417abb5acab8aa3a2ecab56c9f82849cfd2f13f4bf56cba676b2123da5e16c7b90a0b5b29e68ec2bf94f998954bd21426b74b16a4852f548b9ad46b23546bb0952e6a222465548952e4539aaae1a454c0a5257d3556cb7b088914d35a0a51a88c52de430d9ea864b46292dacae2b28b53169a5b9929aa530d2431d4e66245cc710d2a5052f4d63fdac6397abb1720bd82a9e6ba484613e6b41b46a1afe5dd2ca58a91bd1221572224b95d942ab8cb6446490886d9537524bd84d45055d8a8aec869aed6176a1a62c5a5884982bb4e8988ada4a8692c25212430dad8152bb90a3264c367a21a92d6d6b2ee2a494c70972b64264c3666d5)))
(br 61 (k 0 0 0x0) (br 165 (k 8 19 0x9ac651d20a9ca132927f3721287c049aa6e94a028b1199f81baa4dde329bcff06465378ba1e376123064f6333f21f3545e0a6a862c5e02931294062e9b9fc1318eb75059fa1f6f1099ba7280a6297d6ce516a9a95f1266cc75359092162a523651d314935262e8792d2ad4912945d3a54c861134d2a98296b6457e5a2752d305b2c98690f2d4c91428692687a3b016a9354dc9a8a13649ba87498ba5e96c05314a41b31780a6294c3c18e5ed45b296a62546522249d5c89d4b5921ad830d6e9cb33) (br 169 (k 7 16 0x27e8b8ba1f8b27e4de2e22e1f7b5ad5b394b8a2e4988bb151d21e88a2e62ad490a2e8eb0488b560248498c450f6c8c74d50f23b17495ba1d74ba1f8b1b290a7a51cdd9724251e6e1a16b0d18a5896a5c9aa60c048ed5d7626c63c044dc350fb58325b25da8252603213749ba9a5ec4517ad9cb33) (br 153 (br 114 (k 4 5 0xa0c4536b526ea0a7e2253eab) (br 110 (k 8 18 0x1571560c157318aaf44567ea4cf52f4b4524b99e93d88b1d2915b88cd40b70ec8f26e2ab12b7592ae62292a093f505378893b5b2ae7a27a9b96a53170a1a7b174a5354dc3c25f15638ab5ea6a87c949684d8fe9ac458e9484f49528c6b63a6e1e2ea9526c183114dac43643bad93b3d12c4e9b26b2ae2f011365589b8b93f638ab5e855c05259ac745e9514448d55852a6c6b2da9aaae5e27e4e899baa6c87cbc9aaad470d) (br 106 (k 6 11 0x2229f4fd1704fb24c18a8938084b6e28bb150112e7f24e229b08ac450164a1e6b09ba83114056a4061ebb) (k 8 19 0x26e5ec54c722a0d7152ed8a96c5d0f4d52906297b154b66f21262a1a7b1d25228d3d2229cc866e2ac9b4a535968275462564297a7a9b24297d6cab6492f45c559773d87c344850d45eaaafa6ea0892a5a44a2a3ab24a123460a74b126a8893596942b5121bd9114353e63b644853519c79276f621e86d25118b93ec54d84f946bdc3460b1ed64d48a93a1b58ac943cd61b2abad4a14b4c131d764549d1174e94a8ab646c8c74d65ab52c4485176cae55701)))) (k 8 15 0x1174fc4fcb65498ebbb269317a43d8e20a9ea2acd93d4161e8b8b827a570bf075f3073709f2db269ba6d6f9fe2c5498e8b89ba4c979f88ca5e82a4b0f25c2d89792ad9355263fcdc9b92f470571fc9387854a4c7f51e6ec99054bc05177b13743d7a43d8e26e7f6b22ae505eabf9b3966292858c54e59b81b2bd9fa930540652454e54a65e4fd6330ab0905b19839f95a4dcdc5a62a4a68a22c9b9fd7e2f5b22a92a0287894c5d014bc57c1b64d3646c5525ad93749463a93154e46ec2501324809baa885f9cc5e8eab))))))
(br 93
(br 153 (k 8 15 0xb58e9822ae2a62cdc2f4c59891260c3c18b3196858947378aa6a18b171a2a0c548acc67a0b7314c18acde422631127ea8cf63ad928a90a2a87983251295e84a8bd183514a51b236c8bd2a260a5a9792ad98784854ebd4442a4a3469022557a0a2bd1b532d92229692ac52e56a11abd4442229acf496d2d1a2dca94fd514d63a4fcc797b655652c3413f4b553212e61a17a96c356a1825cc361e3451a25a15258cb662929214f45ca8cb19bad49ea630f52622d521a54972589156890d609b245443e2248676d53148aa6252b656a24286d4c6292a46cfcc7304b1968c52d4b9304a92c5424ed4925a344c78e91d86b655701) (br 145 (br 114 (k 3 6 0x262a4c753d494c5) (br 108 (k 8 17 0x4d4c52c52a4bd7a68c551d292508c545ca12551227e8d54da30513f2ada28b952638ad2a4b5589052929bcbd2112654922b15ec64545359fa724e6a694a428e9521625ecfd352a5212971731e333d0bd4b6128e94b3113d345652b51d9a8968a351468ad8c844a3446c75521320f88a9e86d469473f45c5696a46d4c4f1642d5a26318a5a91a559468112f5a848cfd2d46aa56e2aca72555115a5a8c119d4c205124f505289828d0added3f5b9499a98a8ccbc2a692c8863d3d4e9bc757b0d) (k 8 17 0x242a5a2b19137525194957a4ac24c112960a7aa518a60a3214d9bd45254f5299f8c187898c14a7c951d24a9bb143148d5ea6f5b4a6124642ae6ebf86b56cc525ad29ec162a11aab2649fa524be124bcc5466428aaf42357a234bd4ca161ad1090a2f19233492429ccdd25a8868957525414dc5ed3e4235d454b0a5cc541a8c3c486a25ccb61a3444654b2d64287a5b0d9e94117b31e1b2149539ad88bc3441a0b312332512553d0653cd6292c0a0cbd9ae6e29b37126a497b0d20b31b9d445ea92a8a6a20d0598953929179bd6e12464b1485171265893ad131c63cf48bc9460c362ad5))) (k 8 16 0x1054bc22b055666fa3394b38c13966e6b25e9693f345158cdcc464c11159ba7a5ce629fa4ad1829154a49ec844f62f1117a9b8be28a9aaf4e31921e8ba428ccc5b24551149517484812c4a93442a54ac58083cd7d2d52d3718e4fc952f4c78296d0f22a87a35aa145b9cb52913582a8255c853d495ca930d182a6a909114f65a2b7219895b92905314d135492a0a5aa2e6a8b55b98c355166894e0225a90a63114155b72d4c2350122e54ad5aa12ad531e0a13655a542ad5a8298a52b1c8ca2e5698aa96c91145458c14a12adcaa3)))
(br 73
(br 85 (k 8 18 0x4641e51d2659a4549d2358ed10b7275a2ad08d68af44953745d9a4650d1190ad6958b462a456b62b4b122f371a290962bd4c6530918e5e81a3518cb35620a1638c71916e8cb462a9ec148c85691a4ec3420499668cd1e51ad113aa95b9594fc467469da7e12c615fef64527ebd88426aa8cbd379f919bdddc224d182a7a978f24659a4aa349e93f8ca962b54327f19bda631d346978adbda3a3b2325491abbc5d7a344952a44fd7a68953194f4828ad8cc5d31588632a48d4bd1d11219d4b21d065ed0d4153b52d4f194c58ed90c78e9428aa128c820c9586a6ed94242658e54c659a5688ca0a1ac95468c78eb64a111a5092254c25295e8bd2a49558b74e5) (k 7 14 0x5bc24d94644f9328bac4c5ae6c716e4fc5b2989f4fcd616e529aa4159a5698f0d21a6a93f4858a27c6d66af62c58f19c586cc3519bf8c527e5b45cc7a1d2c2625b8f29f2056263863c65316c8829424cc64a96a8a91738ccfcc76ecece5))
(br 65
(br 85 (br 114 (k 0 0 0x0) (k 8 19 0x44af468a748aa1454a326aecabb83890e63eae3a35663c749e356510d11ce33435648ca1aa2a42a94fb644fc54a7db21b2a49a6534b0a5cfc23a7c630a7b46c5c353720b199f93e31eac21f0d548a38cefc2a5178ca63976c846b346ca2e912144f96e7328e2a27ed90da9f13ec945d3a6b1b26e8d98493a234b78a94b31c375b0358f2d91846c9c4a15e88ea5ebd166420b786892d928521408bd2a29aa3210e6ed9285a2356a5c644291c0f9c45aa353e434d110a23a7c761c48aac6a5c643d8968d638d127cc718e4884cc6a722e099476a2af95157d1a45d6e52e6ad90d945d6ec922e4f531485b2d186826ac72f4b76c97264c353d4951545dbb33)) (k 7 16 0xab89f1dd1731c1b6c93a94c6455ca7b657f2dc34a1a9e7f10d9f90250c3363a9c2ae5b45e1b3314f86a321ba84aa46ca0495b5815d6f0d1b296cfc435312ff196c8d9ab8bfc353d96d2d3e064c3505a5a7f1e52c9e3550552e2e6b10227864ae6c753b2e4f9ece5))
(br 85 (br 114 (k 0 0 0x0) (br 153 (k 6 13 0x46a3b5111a3693294a3ab72a4b094b56ea294cd5b2364a964854a6ad945433a9c9d68c349a951325414a531868d94e5314b63add) (br 173 (k 7 15 0x4d43464a98992949316cc2494a631720a66a7a6cc3c82a529ec842350f6c89f53a8a9e8b790c343466a1b250af4b12d4b93351a5bc546cb2a5c8d14f4a7364dd4349bc566a36515bd935b6935af8d9274a7469521322e2e4d13766a4d6be1c6865496e43) (br 83 (k 8 14 0x9908aa52bd8c91990a1a0bd8aa52bfa7b192dd4364c144859a4fc9531d0d3262a2f52d31e53092529e9194762a143154c52984a1ad10b54f97a63a1add16e96a528e8bda6a9098c204a621895318d73f0c635a7e6e1720a631af4b931d1b513465fef6a5cd40ed4b16c539f846398c6b7868b79888ed553545490835cdcbde5e7e4f98f852e6bff1c3583c5fd37c28f23b2f6218e6244c60877314d8e670d127f564382990e3193f3f20a8a8dad131ef6575452f73fc988731c5fa5d0e32d9) (br 203 (k 7 14 0xb6b990a1bb19435b33f67d0f12f9f93f2c531ab88ac64345725e9930d27b25b188c92da7a62d92c45255f8ca4b15d195f068da4afaa2d943f1e1fd8c10e1a4563292eac14e7e4fa2e5b21a4353ea3c58b1a7c7313ea30d98694663146b1c5ed61619fa5e2a5178ca62d917a5252f6892f5061a92c56f66b) (k 8 16 0xdd8aaf45ea74828d14f57a6eac4324b98a93d455628516e42433a5f3fb98429131926b37a195f2865b9432f88f3f58d0fc5b6455d634fe3227e6e92cec3653f27f3d4a6324fd8b86d2c6893a1bab916e4850d8cb24d18a8bd17b050bd4a53184b4434972465ab4c4a94a57a96b75622f4a93244366eb91729516ead3442dca9448a62dd5a68d245b8cf55086d44a94d67e234a94fd3c4d4c92de1a4552d4a5ba82cf44e99a5b8811026897a510ec670859fa42a945d7248464a7d172a51219d1756c648ccc5b2495314dcdd2323749fac6a2c36a2121d5b768ba77519ba62d91a24850527e90c65b2415633d16ea8892a778b8cca77e6b)))))) (k 8 19 0xc518a8aa142c4d75705bc54d67722ea116e4c89f8ca62d93943661a8ba320bc3b45cfe3170d5cd4e424365bb1905699b3f3563294a6296a1e84aa42045ca65ba4ba0a18ab7469294cc56952d92c34927f2d6492d5453d4cca76ac34828ee43515415b21925cc365b17359cb6b50c66a7a3644f98f194962a2a294cfc4f98f1543dba48427d17484d61ae6ec5a87ab18b9f92a3653712e4383242a703da9c2bb9b1e0a72cec5fd4e9984a5334fc353d46454a125ae1b3f0ee252c1c35312433d13586ccd3ebddfcd64fd3d31d7f29c13ea9dfe1b3329864a124fd5f9497b2dc9f6cc340ee54b029d9ae7e90965868febd98f19c582933f45cc78ce0c63a9e874b))))))))))
  · exact (k 0 0 0x0)
  · exact (br 112
(br 134 (br 145 (k 8 18 0x35433ccd9f84e334cf4592a33cc13b877c787722f56ceabc19b6199aa2948a30d297c8533c7864aa28d3578e1a4d5dc951d58ad3273abd1265195626684a55853149796156cf64c6a78d28a98a539b6488b54efe15645b26e2326c62ac305265595327516ad63eaa17a679aa7768c43d4c8b418d53344ab052222487232811aaa90ae579068b5db6419505b08ee4bd2715f51592b1cfd219e96356d298cd2469d3349cac97251d8d0618a5bcf4cf263331832956894a7b3f27b531b26aa2d772d) (br 153 (k 8 19 0x9f2a4b743cc113ac9182931cc3d92ea304eb04cf3260a2a4bd3c92a2ec83979214389320d9a1dd465eca3d4c9fa5851a14afac65952f768918210d92319263989320c58f2e6327d3f0c649907bb4499496a1e304a94b48728e4a9494d5a4a1a4b772dcaaaf292e9e5e192b8ddd554de420334fb047b2d2a525daf64c97a433f33f7643c9b8c15349728eda98c445ba4ca98b72ee0a43955909472d12a3babf2e9b10a18c989dc9f9693f153531dc95578cd6c8a329b214c57aad2f6a983bb045f1ec2f5b296952799792d54c96cbccf4393f5183ba7f2d27f111472f12fbb98d4749cab192bd66d84355b22c353595435065a4057156ccd4b65e09fbaa9b71635559087756c97a7e4f3d) (br 81 (k 6 12 0x13d245552ecb5e4c93192aad0c648bb3367e49a2480aaa5c9762ecd524d134d26e87ac62e4af173635567e7b0ee5490220d7a5ca5c2e4bb264931edb22edab31) (br 73 (k 6 12 0x13e3baf72713e3b8ad1def7372aa4fa033f0cd295313064e49d414dd314d51919b2d87866957019fd0c6694a2acad6099f830305b33796af648a4a19e66d5492aff37908b74dd4b4861f53) (k 8 18 0x21e8b2d245294943d94a60c9c93d2c96a5292a4e5dd1d0f0f24acdcc3982a296d90a6a5866292899cb865d1666b6496c0496cf65eb3822e5a92cfc9faee8e25a92a6c7b9b8c2cdd4787d4c9b8ee2ed4733c90a2d0fa9e0c4fe5aa3a1e3064e2ef214d5314b4889b2eb90196a42486cf2f0f73727e9bd1c9ba8f0fa99cc9fa8a87867d14d906625aa70f4586dd5387a2cb64fc8b35854a8ad921ea5cb44a57a1592f43d296c8892531926e928b318d533cc92bc249b248a1e8b3984a91ad9214a12f49f5249921f5f245574315307f668f2829dc9f9688ca5298a1c98d2c5ea32cd8784f6a7379086299b0f51428f53b4aef2d48494a7a1dc8622c9fc9aee486b63569b83978d9414793346286366a95311ee4e83))))) (br 94 (k 8 17 0x1975cca31822eca32e656a7e5ce8a51d1d29929422a725286c23649528492ac347a486495b2314641a5c4993e4aa958a27cbb58ccd14aa2946a9b25254867b090bb32546c9926a193f12f51926752b43b9a152516adc3c97a0d2e28eb2cb53d27b254ec41cbc49cfd214a51224297b64c99886c99a5aa8a90cf490d6d299192d28f3f575234a5212ed83194cc4f91a4f41e4c639a25195d8ee43c4be7ab0a1f53092979b290a1e734589fa6e99d1c46c3c6098a9f498772ac2966690cbd0f4646aa2499a1e97cc506324b58c6bb4cc9fa5e9aa933153441a5d4711) (br 144 (k 8 14 0x4d55a4c94a4a8ad82856a729343c7b54916cf20abb16a99a4624a8cd345d916ad266a89b32d82b044a8fa468a8c95192bd6a56919195b294a7ac910f3e891a6a324689124e7a1cc554c94d95b3348c9192e8315a46a4c7b408854247f122a514d2ee324ccca56b053ec5246a894628d2354e7a46488cf4ad4589ec8d5328c832c8ad2dcb5544c133cc662a664cc8b3b8649069ca1287c94892b419ec94e6229191256cf552cd) (k 8 17 0x11149c3d9831925a94a4a49623630898cd0c49439a8f2f1e4958892584d4c1e4ad60a4c2947b224c12349d88a533324a4c923213194f58a23299a1e93a46c52ac67ad4b12b5b218b1926d3d33c652c4ad6a8a2a731949d2543d334459a13f8ca1252b14ab0a5629b2b12b4b7232b90ca828f2bb4c53f35096aa2a4ccca39fa6a07b99ac6519273f064923259fb3433e0a9ea6a9292566d262204cc8b57c459b3f2ec4953188b24cf526029493f9389fc95354b460c9d298482b4d52c4cf9ea4a2724e99ac9a4a6b054a6464d61ea9))))
(br 129
(br 110
(br 155
(br 81 (k 7 17 0xc515c2a53635a9616c6b25e764ec8b2bac41fd163308aa08ae6308cae4af5ec8b4ec18d3a4492a58a6c4da66a939592669ec276b91ec730c69b648fa5aa04277432a59272a34296bda774717b3dc55330f699a2ac595ce5649b266a6493232868979626b15e762d8ad2e4b12bc7d459cabd) (br 85 (br 114 (k 2 2 0x2f48d) (k 7 19 0x8292a116b1a5aa8a5eb11accd0c3053fa7a17419eeaa8a7eb1193052553d4d8bd468d92f4c19ac548292f0d7513348d8aa129ea6b2519a5e8c11d4c93453619a5ecbd254696a334bd9ac445ca7a469319ac8c1624a945669b4668ac649729920b49a38829b54920b652ea64d4436856b4de5b226a64ad246b3436ae36725446c162a2d4b919a6b2e6bd16a5ede67b19)) (br 77 (k 7 15 0x19c25255224295245511589cac50b13958ab525e45462c9448c660a21e6cc152f0e6792550224a8aa321387e43cf7051113c89b3b58896a128c92f8aa7d3272b044e579394f619e8649b446c9caa5079554a59d8061fcc12a48b1cc530693f91ea627f19c18589527f22b4522b0f2228acccf6124d95148ca5a92a6783296999ec48a8a6ccec7e1b282c65334b499a76a2c9482c54c6c9) (k 8 18 0x2b4af187878ee2995ab1294464d1a1816c58a6314b50f2448fa9dac499344a52f6b65b0c52f4a52d8ac1326897a5b8ca6697a5b4b0338b6c52a5223e95a23288b14d9588a92b46ca2a88ac4996685f1f49f5e9ac8ca6a88931a98465b22da8b75919262b95326b2324cda48c935786897a2f53e4998264c648ca4a91a3482a7a6301f325714f63291a4a84aa4e59d82bd3b8ca5b4713b8c95b91b649d97a8295bb3c54e5cd846d44a950ce5c582f5b22f4cd3046891eb11a2c9162afa3a7b193949e9cb2da5a2c16e3203eaad6c488ed8a31858b3423d3e5eb562c6f6c535849c6463458fe730a5ac59a57864b35726088c96ab12a48d2944246b4faaa3a93252876c5345267b))))
(br 173
(br 77 (k 7 14 0x9543d4b24a568fc7b21c5692550e1ed12d4b928e3aa1ec53949d8464b79b5cc65e6292a670f52d8221f31434c0c653321eaac94e56289da1f194958e9f22287aa6c19153d98725d11115446630f9d94343c7b12f3b92843cc53f4958350e364450d54d4b4ee66c924a878c58896a869caa5) (br 69 (k 7 16 0x86b65450836c89250cb6488bda29434f53b4961e16282a9ac1246cd10e1993e16d4543cae444814195ebd123b58b99fb248f1939443e4a9a92546e86729238682cce5434ec929f53548d0d8ca3412e9ed14492eaa4b649120e3228a6caeebcc66464661e33d052333d9290f48d2586a1272aa45e9924f9351cb25cda964c53d65d2587836906bd0a56cae45ec3c5edde467f) (k 8 17 0x4c47290e64d4d23246572f6a198a5491a15a4c9aa224fe4a4fd474d51143ccbccc6690f1ba9887335054351143d1b4ced627c3f21d4b13e7f919ca2c491222c11626898e6797a3ec645e962c519e689625ea348c9429aa6287a6691a4a86a12a94996c27e32a1a1e4ba473b21a88a1e8da6611d412339717f6c9238743c4fddc43d3e7f918c52b4af4448c9524458a6c99a68ac40b691a458a568a91a582638fa9f0fa4f91abd499ca6b0ea569067288353d0f32ebd8772346c43c573b8c94343d3310f49c8c3b4ed1b3958a2386b394fe730cf296723a8828eaa6c8d474ed3e878c524aa38e52a666c9294cf418fe7b)))
(br 161
(br 114 (k 3 4 0x17b1546d25) (br 134 (k 7 15 0x43d7b1064993f9b336470c6cda5c6ca66345354659a26c8d4a915544218bee5a9eddaf747439334d52f4960aab33659c552357f22abfe2d56066c24c18aaa299aaca3bd96c30497a2ad12729fa6a96c6425b47456cec7aee9b1a2b09378b55a1e6b232b09334bd314b49fa5a66c655643d476b12a43817b479cc7452a832db5936579154b7168b2ca96aa213950585bbc752d99acf4b) (br 140 (br 157 (k 6 12 0x55b377f53d635bc45ac64f4cd5661e238b621e51ded6fe196f1593689248a2cd95249955905544cd5656158f374719219ecdb24bd264a3a7a67ac456a728d5055767) (k 8 18 0x4724c5c5399ab964fe3a5bcc7d8d73a0963ac88edc54d56492a7298d04b1a7296e3ece4c458a7a82ce45e969b9cd52da391d3344b46e68a558e282b8ab22a3398ea4a96d9c96a8f6363ca3dfc2c8fb7726b3fcdaac3257f5c54714182ce484c7467a8f3522b25559477b1394f5412ee9fcd54d31d6720a2ba559aa5b47558a3aad36282bbaaee6595415dd060daa4932334c7baaaca396c834993510696d1cbbd07371b0a0a8f63545562e28eaeea3aad0f9882ae3b679f882aae724f65a27d0f2ea9fa7a96aacb62a25ea62ab4fca0ce52d0ec4f5565b5dce628e6d5c44c60b391719cc753f11d4e5475592ed7cf433eceba99a9ecb51619e4ba1e6b058af4cd4596d476b09eaa2cdad71d0b558e7b415942d6d5b46a6cf63b3f46ca2aa233ecaa0ce4a8a7b2db389aac76f2829aa5a62d945967296d46ef4b)) (br 146 (k 6 14 0x33cc52733310f9ca833d08718d36bda364993e4bd594f4cd15923cfeb12355646d9e5e8ab25e77150cf2bac50cd55ccd926884e55733315830509f4da7646d3b59e7a5662b09) (br 132 (k 5 10 0x54d655cd412964ed399ec6c28f3d55b16cda76b1cbc9ecb42e71b5e93e2f4c755a971d) (br 130 (k 6 13 0x23a99a368ad444cd2f68d053928e9e827536558aa3fb249aaf49ab3cc51165598ac18a8c92f4cf314851625e90aa91536499f39156458c2a9b063b31) (k 8 17 0x555b22eaa8aac9b2a2b1e2e831d2ce1b367a0ac34b4ec8ea83332b28ea76a5cd433c31ccfb3d2e3b39060d4539558abbd83faaf362aca3b5916364c533ca8ccd3d14d63db21b2b519ed2ce67a536a367a58c14ce8222c9b17d31591b5b364da0c688ca648c931a6a4d4c94d88b546d2ab276318ab2748b3f8ab66e6b4104aa7aab62d7b16cc61a263992a893aab3f98a518b118263992ab4ddce2b3109b2ac4dd9d3b52d3d98cb454d6731c5cd5320ccfb798ea3d063a9a8bec76729684ee2a62d9c5063b3d1414ed35558689fc9bb992eb11679ed2e631b23a97a769a821c632a5176b24d7b10eb8851b24a5319269b16bb3a674b28f3b9881831d459076b26d3b4f65b0f)))))))
(br 185
(k 8 16 0x315094552d18aa28c59fa5b1b2a296d4ca59574727aa5c3c212a4a0d0f629572f0c58aa1e8da9672dec246a098f515b4a98d899d45564754b9a946314d14d9ca544a89eca8c6d7b14b1631b6291b43ef646ea29b09b8aa4688aacbda973598d3c4bd9b13f3f2f7334d8631ec64a2a72a0e361459fac691a675155a6b251414f52da7ac69a84b556237360d73d4b6968d94650537679f9314b68e5acaca8ab3a6b4b4961e2376b28e4719)
(br 191 (k 7 16 0x19e8b23246aace52965584f58a8ceed4b4c4e58da8e8791d4c5232ae668307b99a1e2328b28d479d9bb52ce58d893bd94c9d9518d956bd88dad68362e2c82962519ca27c99d2ca339662162c53467a0a39898b3b1630f8ca6c8a9534ec4993662953a8cf498aae3620a5e963474f5311ad55867aac9ed2cd62c4a296296a7aab4dcee3213655cee4a8688eaa73d434b5cc61f67) (br 197 (k 8 18 0xa89ca82a2a4daad2d2d73154c32ac4afad39573d8ea5b4b13d3148d8acec499164194d595774ee96cdc6d0f276b1a36a98c3a6ca3979065455687c944b67ea9a5f0d2664750943696c189eaae46b5a1e8d86327b2346d16518a322d3b46c8ec3d2d395090b133d1672a77254355211552d3348d569d9168d899aad1b929cb510b922ea30d46899a36c3a1e0a38eacb3346d0f4ed15424e5988ab27d312c67a1733343e1b514d851d2c8ea5e46aac999cb2543c8aa1f3b46ef64b53d13328d064ba9687a6d6b10f4d9273b27a92963499371b3958b4f) (br 203 (k 8 16 0x2ad3d2d61988da7a9b2355664d2541cbd631052f52518b8766e36a389ec6d476eed753232a38932ada3cd99bc1892a7b19b1cfc10719475314bed625e49a4a9bbdac70f1a391a8e97a664d8a39ca18b3d51d67396c63975620a669cac55b6a6830c546547396c6262398f672b148ba994da31062392e55b469b8d886a6ca325c4daac629cb2524a8cc6c21a989ca9b55ccc4da32c1c3ef643c5b46cab24696a2a88897d45315594725e3287a0ed74f) (br 209 (k 8 16 0x12f4ed1b4b53111b4da1e7f12fb39374f26214b98c751bb3a5a72a12a913ba5a3687887a6d6b07b4dc6e9ec50b3c750943d1b4d9537b08eae287b12829ca97d2ca5a772398cd426cab97a6296a7e4b6961ca4e66b4b18b6b23a87dee9f0d18764d8f9daf691a3630f6fa587951cbdb3d152ef6b4fcfa2d747365152f65ad7b46d0e2d73d33e97312390f11629cf547454ce9f4b25dd6560c8dad73d4575e43d1551e1a1ed1b6284748b23b676b58daf61c55b079b23aa6d2ca5a6c046459a34736556c39654b4c5a5a7a9fa631b08d158c93daf65182b5948d558ab3247d315360d158b5a3d91ab2aac64a6c8e4fc8a98a9bcd93d11f0f3b28e4e53da5af64dc3ecf19) (br 167 (br 65 (k 7 15 0x4d5194b4364cf9885eb643b86a7b23246b3ac70f135d39314e6ef334bce50d3aef194b69697a8e58d875de46c98bbd44e564d355be66ab10d2eec3c652da5b2619e9ed2e46a3a1ea9a2c0e58ea5ab7ccd2f43e96c9aa69b12f4693d5493d1ec9cdddb727a8ad9d4743e3227d0f1ed8b6b066aa36723d55469362f4e5629520878ea2b5198a4a1647d23d3131443af6331b) (k 8 15 0x4347f4948d942b39ca96a1292a1aa911b1ec8bc3a8e52d7b4ed1bbc96b64d634ed4746d0fb391551d775951d3e89d98e91a8eab1cc8e5ee1b1914b5dd7b2d82b18c8d8d8f64d498a97191fc8cc6d163993b5194c8a9ca43ece14a72c251143d8a2f6a8a6b151a252c7472c6c456f68d96272a5c476f6545893963699aac9ca2282967415254eef699c3c1b262d463a84a22999cb4b988276b13251d98b644ee634709cd9d93496768dc54649f487a36c58c9510d1588d15a93e47262c72a2b696a3511ba8d54446968d9cac59e94b544e54559351c4d5514b49ae3d6f39696ddccd0f54c456663249387dee1a9b)) (br 65 (k 7 17 0x9ecbd4b51d0f1518da2a8796b97a34639929b19272a0aa4a1ea9136594bd2963db3e7ac511d4b696a9a5f0d4944f45bd385acab8e93946aeea0e9e96264cf1934b24cb596aabd596b24f0e2d4c53248b2af364db2652d9bb18c54b53d0bd828f243a5a9ed1ca3cfe3652c8b64c9b58e1f19) (k 8 16 0x147a59ad8324a35ced2f0634bd8335c3c08f1908f259da363f84723284a2286a62969318d91942511236774b358b5b06b19ae1e8b03b39676c99bbbdaa623b3d435314b496cec358c698c6e960918ca3a86d2c164c52d4ec6623719437362634b87a4c9e82d66b9ea632f52d3fa889ed1c51e72928acc5446d953d33c18c474735cec16c6722c8e11c72158c61548ea8209a8e4718cd73f8caac5b48a98a9eab2a6c6676c9aa624b2f46ef622a6c9cb3b0b686d4c9dd1c8c9199d83649cff3625a86a4b83105c1a4a86cbc92e6c4965f7b3948a9151b3478ca2292a7a72ced560c55463aaecc498c6d2d064d1cc58ca233b5549dd24e516a2958e62cf498a5b0da5810e7b6494a498c72f54c8ed2e1e9b)))))))))))
(br 134
(br 98 (k 8 16 0x43c63a1f4330e67a1f6717f20a834f860a329387860a129320b3fa390548d87424796490f0cdc3b4ebb8ff2309f2666e91a1e9335947324649ac7672d6c2ddec3c905198ba4aa12688c12b72366879649ca14246923419ca9f13ec935d2c1f99eb399a324d92342e5929924cb73369672a8c4ca0a52992106c3a7d63324e59b8b733493264a5b39234dc91dfc294cf41d8c4dd4a67d1cc9396b628e64a4b5b65c64c8c64ccce54bc28b1941cdf3628e67d3d7f59ed6bd867af649d3c4259764cdce5519ec246e24155b8791943e3a4c4b756cc3a978354c47662632a6234c71511d31a5c9ba7ea5a6652e9e4dca5cceb67b64856b04c93454a2623d98252c1464907094f9ca9b) (br 104 (br 85 (k 8 17 0x2432f49533456f6c1a969b08d35b0a49925ac8fe118764dd4498a4663a1ea3c644f52f2f74f25f9321e8cd8e8e4fd6e25ec9505192a2a2c14474a5a0a0a8cb3464652a888d5a6674bbbd0c4d84b85bc999f7b0cda3915a7a5f6b4fc3ab2617b377727b63a1e5c8aab24758524d59a889986b948d94cd9a4ce5e8addc87edc4be4a43f8f97a1e2ca8a3226692a53052529ed2c5950952b36865b53391dfc5467e679199ca228a864a829ea0b43105a1d1c30489a1a8f4b94828d2c8ca0a4f551a5a8343988cf92a4251ca8ab36b66d8b60d632d298b3628d2c9891d506728aa4b4387843d05bda6d3d2dc4f6834397d9c26c8a963a3a534322a94adc8a9b2259784a6872fa5a664be7a223855664220da14cc66294ad242bd3249ea52b58284895a87adc94d0c5062a7f444a0c659b37) (k 8 18 0xa098ebbd0d4f4cd0f4dcc3d4d2308daaa729339433d8743ed656e46499ac4e4b77b10e4691d2f5263348d4c893529ca649231b472a5c9335d2c5b94a728d64fd534bc52d2d4f1196494a294cd3956f5b419ec388fe2bd4b4763212f5ea3a9490f0f15b053956e25d2321cb73951a16f0516d23234972852624329414bd25e9d13b15395920c74323423a46ca60a72add4a66c9750cc5c3c61d4f19397adc8d9e8b12e728829ec5b60d534650f2a7430c6c1aa697d9c3ca0b375b841905adadd37465262dcc74c8d626f7b60d4352ca5a6ea1ccd5b14343a428294335ca41ee5e90c55929b)) (br 114 (k 3 6 0x568f6c116ec923511) (br 130 (k 6 15 0x26329a19524c54d4fca54dab6c9136b71475bd5b64ad4c7152bd09b6491926d3555926c1050cc69b286ab2dd93330c9464b74d48d55b3d3d) (k 8 19 0x2b456c54bd8ad55a97435bd6556c4d855d0ca92dd5b2933c1e4a928c352a288a366a4d4da2f46d8a8a33e8ab116438d651af4cf4284f90e50a2ca326d3a112ab11a9b33ca35a8a1ad6c596e109c9d0d9b9790e2f4c92452a90aac4d459d1ea2d0d574b56cada4c4692667a8c1929f186328e9529aac246a421cd2121d6e488874848d5c93560a2c558c94393e498c95ba6a192ab21c9327cb78e91a4ca6d5ad916b29643c8eb617a67c64a1325161928b2d4c6042dad4b41c6477358465352dca9ad9192dca9b5a0cf621eb751852e6b3d1fd672dd4321ea391533cc1a1a22bf8c2aab3f305154852db391122cbd9bc655613591a2a67a0c949b28489bd051d8c8a548cfe28248c64d942452b057f12b379a84acdd6eab28c2acea213154a51950ca93059252a2d5acd)))))
(br 104
(br 140 (k 8 18 0x8da3a7256af456ac48ab2491c746292e678b51ad1b2368322a9ea52b2afeab16e58a6c8b0a0ca5654de96ada939b0bd34a8258dc55a2869fcc48dab6bf951a1ca49dc8537a394b46c7b22c9daca91adc9913b6396e60a86ab15abdaa8a6ad436b14ad2f5925ac9ead5450cf94a8e9ea634348e3b050458794d9264bab4b558a9a9488795a235073d5e816a42a0c91a6a341b52341a1ebd15a87a46b1668bd62894a6f474ec67a460a2aa82a9b4b66c5a96f6b4e5975cc2d4655567e9c8c5988b14b9822ac8b67d0c5a9826285e98b31a7c3c9898b238eb645898a4ed373260a193374ee4a4fc9ba4a833050f668576634f58c14da5ab2b5cf5475a8c56ca8b3f4963b11) (br 155 (k 7 12 0x2120bb094465e444f2156ad2f56290c554d0fe1624996e9b22cab569432dcc55ea9b0518a26cab9985e993514fd5d94a7a1363da76c5534a693f8296266ca53d848790ad64ac455a553d3362a1925b96249a6c326b67b27a8b266ab4ee232516292932e5) (br 158 (k 6 13 0x2d2c4af3154a52322a5496b1d091476a25aabb250a3d051da198ab6b652111d5b95262a9e92c444fd2f27f1d25f3182ac69cc24e5) (br 161 (k 7 16 0x4a55a4692f5657a62aaaa5b24106635569fae71556afa0c556c557a116ad25ebd87a9a21e3faf7154cd3f244b552ca914a5ed463a2d2b7a7e246a32943c2c4b74da7620daf25d26c5085488da5496acf1295672e19acdaaeeeadcce4b0523a4755d4be8284b64e5) (k 8 18 0x18a5a51197aa69fa770516e6294754d3b82a8287c5443e2ad929709236e5055cfe0a87af6b1aa68d9059da2a1165b20aaaa6c83849cb2513b52d4743d3f18b234460a6ca1220a9b282938a92329a8d9292a3539fa8248e77054549fa6687c464a4453b46d2572d6c84a9a43cada7ead24288d360a4bd3f46cd98e89091da8c151520a55c264a4152572d24979a34da36728e546d7b4bd0f9284450f99a8ea9a7e91c1491c951536491c24e5ad92f16b99d6c92ab70f48e92445577320a849230f68da0c87a6d8a18a6093642c14d9a88679630536509549ca48cab5540c155936add456d2a666324bd628ab46d9f0529b152b655a77113964b4f)))))
(br 114 (k 0 0 0x0) (br 98 (br 108 (k 7 13 0x2228ea0a9f13e9b20411b889022760a335214169e834f9ec2d8d64d92e3da3448a1e56a3a2a4854149b1023d982b5284244da91a353e9328c829369092a234971ed46c911a243314546d25d06485114ed46bd) (br 102 (k 6 15 0x1214cd65065091a2b5628ec64878ee568ada84792a506246a7d6c2477f4f95aa5cec94d1cadcfd670b49333f4f99e838c919a1820d3e7b17f4fa8e56923284992dc9141c666f05143264b74de0aa3) (br 130 (k 8 19 0x21eb2a6d3b2a31b2eec387b4b92691a1e1373346d35212198d73f41d6c5557153eb65ad1b26d151559ad6e7e4fe524fd4fa3955126cda9747324a39d8ad9473fcb8a7a964da8f5b29a6092e27cad49bae24f5ecda4651a973bbfc641375b9aa8e27f5b21e99a6d2f28e4b7314b9da3a2ca5aab73f5354f54d2d43d2f1373b92d9c5195b84a766084ba6cad9494b2962d97b29474adc953b8cd0c474a184a22147ada765b50d4b2b723222831629b28e333d27a569292a4c942452c853624284992aad6c94decf69d89f2b45b93e64a6c4f9927b09d2f54d6492256a8ca5ab691a0e3337056a4cd632441a7cb71069306925d1d649264f94a5479623ac924f56634d93753c64aab5b3d8ad1374db25559d89f474a1a469b9439da8c519ec9191da5b361a565476d63da0c3d9264c9113494d4f53e8e98d4f51d58a6e3331) (k 5 10 0x12d90c648aa3a276952a4b727c9098d2992a6c8aa3a22a94a6c9bcee4aa3)))) (k 7 16 0x991219aa342ad3e56946b12f51d10a4186d43c9f15c90a0e6a518a1cd555669290349b46525d6222c9b20d1aad2045692e485062c52155946bd8a88d2056a28765103552869891f350815591a67ad63ad91566c93a4db0427d672c4a35e922668bd2d4cd8ec443362a92a3ac9))))))
(br 141
(br 93
(k 8 15 0xd51aa99c45294851d27a97c5464a1e55d9ce50c92a6b19065ca84ab48e12214bd13e6397ac52a654484cf6e767829cb252b6bf91206aced2768d9cb3cfc9f2cec1915318f66393f31c631eda28318f5bb989f31d5d106d1b18d93546c95e63868abb8749d3f5b91818d3f6a9926891663a0d235cc64639ca13db3857e7693d9c3b688ab3467e344ab4f9cb73399733941a373b39cb5f26d0f0c734446a4e9f4ec2712ece3547e5309696a87dcc3f0edbbb398ea615ed131ce5294689526394a72e0c459a27298f5313f6c86c95f67688ab6385ab2499549cb7341864942a9a5a832ad5f43e6701)
(br 128 (br 179 (k 8 18 0x304c91196c98c5a99a7319a232d9285928325e16350e3aacc9c50c538ecfd2f4e5b224e9ca5ed964d731f8b158c3f50e760e69ca5ed908ea72d9a198c13f9f2d6873b2d91d13d39dcc29ae641d8e222dcc10c688a5246a5eb52c4a1a2d26d11191c43588e8e88c9ea92589fc1e4cd6c98e8622a828ea3c90a691f44452f1ed4db9ac6a1869318e2cd41834963190c72719a6c9827149b1c9e8cd345060d6d13048b204c749c84e5) (br 185 (k 8 16 0x61cc72a654927495a254d8ed99ca344e59dd0cc3aee27657b444fcfc9eb1ce5a198c63aee72a86c1ccd6b0c7344e59989fb1c9faf6a4a76d1a1aac0b623a1eb728627376c198c9f222ab6889f18c609a2ab909ca7310f2ad3f4be66a98e643a967b2426895218d531ed8e5255321ca931e8672850a22c931d4948450db288b44e555a0c0b6d3a867982a5a31c314b6d15a82db449f468c7345ba728a1a4f3f484a1b1ce554e96286d1314873950631d218785dd4b9f8a5a0a58abf3fa1b44a1a8297962c73955693) (k 8 15 0x27e639cb3368c6387e72d8c4645bc1aee18d190c638a32d923a4f9634912696d758e9d89f22d3f27f275ed3924e94a7349139a4a4d25063bdb464fceda3430c7356426889ed2c872ae7e729494b463aace50e5366f663d7c63c3e6643d5d13e9fccce5398e52929f9cb335ad0625a972ad0fd18c527ca91f4908c51cc7d4b8c541a1fbb4c42ab052d4c920d0f9096d4f841e1e7e8718a2d4c9bd9064bcbea652daf2acb29926c8b13052752e92a923249d294e692156d7abe87a9333296a9c9d396c84fd1d279db4427c96aac87a4d2a0c9a9a532d9e89fe0d5f0d99fa5b77a5b1c96b96869b))) (br 110 (br 73 (k 7 14 0xa91525b1530f20c464836a833a3a82b654ac7025d9d4b98a8635898a4b1d4e4911acb641b44e5099949a1858d0ee619ab72c48d26e9f3f24a254b15a92246583676888ca6b2f26b1d2c48d5e8d123a5891abd459432873526c304d62c8fb1920a66c941552b31639caab) (br 69 (k 7 14 0x43e7b671f4b3cc42bda21a2c92e4cf2c5522966363d0c297436894363a9e5316e730f263952833943242851a535e8811627f0ea4488e536884a94d8e1a22545d5e98f4305ec14cd2568767318474b15e8a1688b1505359dd0c4fe874f13ba194c5bd6ce61494d4c7c18bd43d0c9adfc84a9643d6e46142bd23ac91316c95a648695e974c718ecd419caab) (k 8 16 0x13146492a929985310fb39cc3ca0d33988579b241525a9d9c8e358c1106af08357dcc8514a58b6418c43b3cee86d125a98a4a4f5319990f52c9da56864147920a4b41b1c4f64a6783fb24812e687a64a5a0acf2c686998871e506a914ae511d0e65aac48d11d2c48da1919236e652d192c48d4ce9e10a7320ecf3f07d358ba4a98d7a11d0e6ad245b29dd0c5cd33ad95120a8ea4a544d9b98a283b38bd10644902d9286873f11d5dd7ba185cd054c5b25ea0caaae6a7a929da4b6306ccf5258e91aa4a7743b398da22849b1055099294a135b4b435c64096aaaa488e228ee0c9edcd0767068cf6321a264c659a0d2a093268c648d4a93d848b3a6ad92f63b4308566a0b251234aa5f31639caab))) (br 140 (k 8 17 0x27c3ca0c6c8adb9a126a90687a4c13f5551d7f4989741e0c54aba9f98f4310629a9aa528d2c59a0ad4591e4a96a3fac4818a898c8c4092b1519a348ca8a9b4c15e8bd284608bd2b549adafea78912b6e693126b9a2a3da0c5dc8f9fa42aea92adaff230ad46aee58a824fd0e0a48d4958c6c97aa4d6d7f09363af6138c7730c14f8bd12ecd5891b4384820d26b9b34bd107058891136464a1f6720a8a9566ca0c419575b15641967a3ae298afe446b616a912b456a0c9f13e41a637113f7fb9827cb7732e74b18e98aaf66930ab315263549741e0c356122ceaf9824bced49829052c5b3434db442a49d438f2344c525f061026ab64b1a1822a5aa34b16ca7c8113f27c4593e831128a98c3593e98c8db2bd17a17b1511a40ad5b2d13246890a5ac4556b9) (k 7 16 0x4a509504c154a6a59d5b9098f050b1324c182b55153944d6226aa422f521559338e94333eb3a5eb52842ae7a5891697b262a7290f0bd87aac4190948551a4893c097325e765794914247dcd3b2929dd0ca18b149b26b9d9d5705055a66a4c1526c0882a4cee305814a5494257a57c741a4932bd3b3060a5ab54919ab153964ad105eaac87a465ab649991711395a2b9)))))
(br 145
(br 93
(br 134 (br 155 (k 6 10 0x234d5304a53242f632242a8b65059e885364ca57b144c5b26090a8295ead03308c835085ac1481234ab15a46a65b21e5054852f5e95ed1) (k 8 17 0x5ba3262972d91464ab546c97a20c8543b4420da26a88d2d44f98ec52b44f9aab96c8234994f95682b64d53269211ad930505177a998e4fb14a9b1e1393e45b457a4644152139922d12e5425ed8f57d6c5dc6a917274bc45b0fa75bef6c785bb446546468c9d3e15cb76dc2f5a33f17a64e3c285a25ca7c63a79acbbb0e8794d5ae4e1539aa324fc9f31d8a5cb64d51aa509596c9615ad7ad1a7e8c6edb26a96168ad625ed11d84646562b643b2b4aca5ed135456b368b18cd6355412832f0d5416323286ca1c91689729f02321fab4fe8c4cd632e53f8f0bd36466344262d4e7531a28b0e64d706c7ade5c39886d182f118d55048c8ca26533689729f13352dc74fe3cafad9061228d15cb912ad5324d597a57b45162de4f505c3aef5ba98c77f)) (k 7 14 0x355291aaa6d2c13e27d3756d925bb15b2474409564dd7a8eb6515688b91728356cc92d48ab45ab1913e9398e22c2717a9f31c1b542a495a2a327464b73157a9dcc5a29e8a8ccd454bdd708b5091e9891549c9f4fd8b199b94b0509f97263b26122b694a5e9bc25a24fd091336895a87d6c9fc65394b60b25))
(br 85 (br 110 (br 155 (k 6 11 0x18c9eaf41ce7ed18c6bdb448aa3b352328491d4a525465099fa6b830d94f9169fa66464d16692b0d13f4f8855ea1a6b2a28e89f84a732f) (k 8 17 0x58c1324c86a628ce8c86a329ea5e4bd4b6ed6b828bd27d0e8308d4f69653086dae7ec1b26bd9bb60d5952d2f254b7b76a7edd8e13f8ca1ad92732921a97a3b152528a9294b51586a4bbb4f44667e4761b6bbb89cc75294b5152724e693194c484a2a9da96bdaab5d2aa8ec364f43106d189fd7d2726a63dbc9fade9793f27e8ac35274bc9618c734fb6f7ba1893ae2b7d0ed79710d4688b5b89fa5aaecf5254251524a84a62c71274fe5267a2b0da1e2c9394949e3a96a9e84894d0ccf86a677f27e50d414c54592a5a4f4d18a85ee873f23abfc9e324c4cf84dcc8697a5b8d125446499354a49ac953124f194241a3276ca2a4d5279991b0d4f91949c68c554b42482c35164950d4253330e82a7a938d197c558f5b)) (br 104 (k 8 16 0x2a96f054f4d94740daad27c835e89fa734316b9d2859a13f9a9275ad0d555fd734dd318e9513046c99e9ea529bcfd2182943284664da4ca93058a882943555378eb6482a5f1533e13191829b96e2853b58529525379fa1e2f45e9424de772933e128ac946694a46860933274648d2dd42545354645567eb70ca9a8cda2a2a828874bd053356b436c82253e46a5e831432b4c1535b31d4cd7a36467a5343284934cefe2948d2dc4158e459334fb6445a4c2253ec7a66bdabebdad890a0a66b72d924cbd27a21a6b654be6f0d) (k 7 19 0x33c2dd3d0bd191720c66393ea29a692305094986924e5aad66c3464c148a93f4e4b1585512049f8c64f9ad315ea425a85453d4651b3545440ac61d916852d44849f5eb344fd31555299aa3211a8b5b9091773493e46a5f612e2311448ea524696e5ca4494cc4c1a188b12260d0efe0cd17d0f639a5774bc8d22c8799a9fad93d254cd22c9f4bc4581c45a4e6ead86a0ad9))) (br 134 (k 7 14 0x14f031e5c3f6496e5c9dcdd2873f07520506509aa4259224f4321f971ac4492d43c66c569f8b3177f6e905354cd56a2ca2aa29f893b74ad45deca8a525856b0c7c79f83598c770ec5b063afb271e18cd5325c76393d544c7926468d2bfca4649aac72de874b05cb271631e966293f2dd534193f359ec568ee318c93767e17a831e4c9115649228eb744259266ab516212c920cf737) (k 8 18 0x4ec07741af5216c99a6399284890cec9dcfc1aed77b1ec5e89fdde86bfd2cc762c6442519a5a764fd4954d7b05ec667e232bdbdaa77708ccfed6a9c9c465099fabb4b4ec4b515bba7735276b592943e96c7a184d632524c7b5d0f2e06ccfe3b4343d2d415290b123a84aa516638f72523b31c5883293432975314ba1cd6fe2329fced5327e24ec79dd0ee622a8eaf48ca1223ac1ded7a8b286c597a4648eaf6d73f26292a2a84d4c7b22b3b2763dcd66edd))))
(br 153 (k 8 16 0x314d54543055387c962224298c466e263112be3ad122a90942d91365ecc74fd295449d9534fd7a2853b4469b31263496895a3467a17a57ae6889654454954d514fcaf2a74b98b466e6cc143669618ad98795656841956c91834b43da22540cc7349da2c7aa70507b5ae7e63a0c18ed182992a0aac5b5514a521366234fb8e336bfa7da39398e41d2c49d3ed1b1ee384e63aa70fad8d5324325369e8d932b142f4d94442582a963064266ca93cb44ad0a58299250abe6f0d0a136555418c955911af99b57cc7314c19684d61a8ea7d7b21a5a94255b1e9632e9f5ec11b1d538796b5ec3555927db242a9250c844f876bd8d931c3460aa4304b54a98a6a85b890a96a2c12d4b9314d54f9525b13e558c543622a4b444fdaa52abe6e4851d554a4a7e63cb496a3b4b1353453ebd98f0f09f9f95f5664215ec568cdee701) (k 8 16 0x19255c25013951116a5e93e4048e504d5a5956344899bc646a860c1515354e51599298ea791549cd9426ce72888cc67ad1109444e5495a337b9859d56d157d373544f97a4fd9231e126a82517a4e945591925ab55a2364d556dce320c52d44a8d297b24c135642314b5304d525a36c853e24284a4f672cf7b27da21274f9a2344c2346d3674467e72dce02732229c8a1396124bd3d484e51e4b3c14a18a83562ad10b3a6ec556d3d64943091275752124263cfeb69ea73051a284942b99285361c4b5214c5b2234c9349212a4d12d860c8464b44a6314ad2d44c96ec1324d139cdc9bb16e52bea5852e6b214555f49ee612790a128adccc62427294c634252d49f46484a9397176780d4c2f5156489095263b14ad1212a58b378ca0a7282d46d649ab211672de433f1254148d6495aa939602a3))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, false), (105, false), (109, false), (133, false), (101, false), (149, false), (89, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, false), (105, false), (109, false), (133, false), (101, false), (149, false), (89, false), (113, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, false), (105, false), (109, false), (133, false), (101, false), (149, false), (89, false), (113, false), (107, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, false), (105, false), (109, false), (133, false), (101, false), (149, false), (89, false), (113, false), (107, false), (116, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, false), (105, false), (109, false), (133, false), (101, false), (149, false), (89, false), (113, false), (107, false), (116, false), (83, true)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 150 = 1 := hmem (150, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 84 = 0 := hmem (84, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3.main
