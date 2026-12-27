import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3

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
    ClosedState 113 238 (0x200410000000000000000000000000000, 0x8020140000000000000000000000000000) ∧
    ClosedState 113 238 (0x214000000000000000000000000000, 0x20500000000000000000000000000000) ∧
    ClosedState 113 238 (0x1100010004000000000000000000000000, 0x20504000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 145
(br 89
(br 86
(k 8 17 0x2a4b5304a7ac6d92c630d5e555052a69280a9e33ccb28b2f2ac8f438c158c9b4ec2e25f554a44f470a928c47a3673c3e5c2a48dad4c12f4cb222d928d0f771052d46491e67aa4444ea58b04d943d9c32d5e23d2f32d0e3048713cdc8da5247905374c13249db3cc3a388f4a51bb38dd364bd30460b266e67037c353746c9d3fcab24e7e11f3fc93bbacf3fb588721b7724cab274ff25f3759eaa5554518a8d1a65247a5c504a58684e98232a8a52c36929aa7233cc18889d296022554519e3da8c9acf65307)
(br 131 (k 7 13 0x4b9427515260a0c5098667142912722e4a1ba9399a8b92856a292a1a2855a853d1322ad524ea547daa897ad5514e4cd62c744bc8d9927123a97a64a35aaa22d4b930cc95493a2373b4c4b4a925acf59b010b94e9452acc3294b933d52474911628325db210648d54c5608d92bcc164c34528a9364555b3394aa8a14daaa54c52849111a8dc046191a60b259a2ce871964dd1d5f33c7b518b6ce54546e7b29) (br 77 (k 6 13 0x42c19d2963a6e528cd5fd1f1b25c6c8dd25d8e66a8c16a47c6d4d28ca52a32f639b22bca35ca64234b525cab6397a61c4426e85a8f054d497338dd489052d592c1) (br 68 (k 7 17 0x1152950511b444dfcb887b5b022654a09657b2ca337d2fa388fdad8129494b0347c68bba7657d1c97bf865a35412c4c0d1ee28332eb594a15260a368e15347829424b9d44a54a3aa6a8692a8292e25d29629114b5294d505435429112d4fd8a8a93a334d932ccf3150632cc54b8df22d5632d1b4449950c74489326590560b2431d4a4aa6b01) (br 158 (k 8 18 0x6fd2499164a9504b14bc37ccb535114bd8e25ec71650e4454d4bd4e445054a6ce415299b854a0d05374cf551725496a829ba2ad4b25f6317c8753caf4ed0612d85cbcb23750533d1caa8c329cbdb1ada7fa8a17a61ad5211f4968a23eb04a93a99f58c6394ec33fc42314951f52d24c5e4153118b214b47a194bd1ed6d4a5453fc25c7d6095275258b525a288fac13644a9b2a94196d515632bcc333ce4c48c5134951f579b487fa8b054852d9c94746d39948dd30ccd54911505296ca4424d6f5a9694e522514b92d497b74c3549b266c748d9462bd8e5e9866591b2d59b01) (br 50 (k 8 20 0xd95246c90755132b3a3688a5f1d25f472d26ca448d996c90872c5826f9b25a99a4c50d4a5112884ca74910961aad25cb0497915b3b644ab3494a624a61a6eec4ce21a9aa0acb1ec8f2654d474df46ede2c5053352621c509baa4cbd053365b612ce6692a37d4223d2998935415294469219e67144938696b6ad15244b5a7f1d126c951e9fbb0bbdadbe9796d8da9a2d52d889150c92e60a58b044565e58b644aa9262b34b5b0ea412f6b6f92d888d92e4c98d9474b65e22aa2a6a5aa1cb7926950ce96cbcb125a48a224e4c92e5826fc146591e6098a4ab36c39721a4a482ae4dd2846392f0d2171f13f658f685cdd1bcd9211b290a1cb1414cd3e8df46ede10e82ae4dd96dcc6c9ba5856b4452f46cea19688d24993652941869364cd8e899365294891b32d9385) (br 167 (k 7 14 0xdf1ecc10fa50b645928e8ed2432cdf1bf473a8d92d63ab93246e862a5cb53763a338992a4d9488cba391b304cb6494c66982285b22c85ac75726483152e5a9bb1d1526ca449dd1c60996c9298746c8b15052f2956b1826fd55060cb28d114bed64449aaab1c65a1ca78e8df4bc6fa95c35568e0f71b11ac132d9241) (br 176 (k 8 19 0x19e3050e53a6e8d12a62a3a48a02971722ca3a4758a4a92228e02b50d95351b4c99660b2430511a4aaa4be629bb742ad0519cc95c942474c9628c13349ccb5113649a98b29988aac55310c9659bf294466e47482935855b4b69646c9c460b769220a47907475c441d5475182c94761a146b5274cd2365aaa6024127e579be57d8e31ece244c94066e33ccb22d0ba38af338af0809ed41456ce7fade8f98f57da797b1d872de49a17771865de169d957471421ba831d51d3266228471182dda48995351180a9c8aa6288a5280cdc820b0c95c9ba1d4673251d98848992953045920a64b163e28cb1414c5868c980864ae4a131447459374c5638d93050e2f571a3cc45562a98a5288cdc418ea64a3b0d08d519328899701208742e4d95188731d9619ca76f98214e8d126972d4c9374a62f) (k 5 11 0x1113aad497474c925edd0c9a38c96392f0d13f4a67248993372531f26e4b89928ccd5a99301)))))))))
(br 87
(br 156
(k 8 15 0x1054c5214f45eab49090a8ab44a2a6a8a9628e9459e8952b60a4c53d909054f482a42ad22ab9d899caaa3e838c332e7a988b92f52a5545923d1f56915325a211f3dbfc8ad1c8715cc333e6c8a8b92b4c3314d14a85cc1cd12b5463449b455622d462986688db1d1a291187299e894b149930c8892a519328ab44ad26e422b49b82a4c6497a555a21d5055c93d52d114850556883b1cad37cb930d2aa91a2a5946316ea374bd30c6edd555344b1a4ec59e8c55853182cb42b54b61a5a28d4b5352d629ad1e4952cea3aab2a9a856b14cb15ac3ba82b58653ad67b01)
(br 136
(k 8 17 0x10b14282b2c9b0a33d8962b96f4b4930af9b318a324d0e8588d1975316a50c2c85a1e8e10e85b2c9b18a93b19d424d1a2ad5f20a93a9aee28c6b24cf685851a0b5542f1a5df365bc932ac7b42efe524a9b88692948d2f50b21687216aba3a0c165ba4a942254a1b493d5e512304c5224a5a86524c95291122374d14e952608c3344c1314dd9096aad04cb2cb9214bd344c33165a1a27519485294954e9525ac048a93f4c59f51915c88f24c52a32eea9e862cf5454b6431d)
(br 131
(k 7 13 0x244a92a29d1492a6aacaaea4298ac12926692a335515267a33583525674f64e2d545a0c74648b15d53d18acd8ecd429264b3466ad63b310a2a3487a392e5586695242b44c730493418a38c1a0a77674f52228c954f55a214cd31593291752554b2c53ab48c921c64b0d6a2c5294f5522c242a9b2924f1d0925acf59b01)
(br 111
(k 8 18 0x12256c1479484952c4245424a97242d5a871213ba3a4892657094ab51d43e1c569229099c43b1eaf88720c7bbb956315269706b49a76484f65192128cb12e4c133516a710614e830ac4b28c731ad4b28a96afeb9a2d3b318631ad3b1ccce0ce018a296adecb1cc1b6c28b28c6596a6697a589934d4388d284c924248a2c732b8672849e99479242c92d5863248355d1c244776592e3990649a7655890b25553d8ada6a3737)
(br 141 (k 7 12 0x334cb3251512da7a1a988659076f24c98d6ece8718342e965890d9095f56c5697a5c96a64a4ece9718a6095a809dca7a5a6493d80a82948c998c9c5853b126add3d2757e3a26ccb2aec62ae0214d57e02b0a1a4054d3d91e9341886c848733592c7141515354895a64a624c53d80a2b37) (br 101 (br 181 (k 6 11 0x14953e42a299a8ae144c6b68591525e3f9b11f4cece4b8ee47d5f53d8e9399c53e4e49eee5556363dbc4d54b2c53ab492731c792859b01) (br 186 (k 5 11 0x10d4b50525cab25244a0d1d182ad12f0128a82b24418c550592324a125d5a336034d) (br 191 (k 5 13 0x1fcff2bf1f4cc1828aa8a63b088d1e4c9619574716d4568e57116416c2775dcbba5c6196327) (br 196 (k 6 13 0x5c563094c95548a99a29685d1d0558d71326de1936fcdd84aaa8e435556490d45494994a1414a2a5cc9b099c64aaa28ccd416c29ecb44e99b01) (br 201 (k 6 8 0x1291623da0d012b466e0ac1b24405624b8c1267154b6ce515154b60a305454052d9e94940459203292659b61) (k 8 18 0x56da4b9324488b2569928e8945c99225ca331c4b9b1453351a4a50659c82a53474dd424b9056499c334c1b49292ad0563a66512aa59e3a64cb451a7a5899b01163292bca534741845b0d535059218721568cd80d344cd7231d8d4cd45a498d2b5012ac979490564f3c42c692acb11ed0633602568c35059222a8ea5a56a036916456a0299182b9183494a4c9b0f148a99aa68a398283244ad3251d2888598694d1cad324828b94a62aa2d84ce1929ed865a29603bb25280932569216488090144da4592029922a60ae44551a5592f2928a82b26c3b12f24ca522855a80905485416488e92241a02b125c58d1d8a98a4ad9c6491ea395b054f4a38998ea02cdb0e9c41a02569923242e5424a5064692e6499c4f4ad94a9264944aaa3a64cb466c06c39d)))))) (k 7 15 0x90b24dd242d12f4c52d461882b25553d8629ba831d494a45552b51e20c75244ad5183d90e832529132482ab726324649732d2a43197b6acf685a9667c483da0cc92b428cb553aaa16aa725d154cece4c515a3aef61bf96118a44a0c7520a5aa42ad21ac9ba85567aa7d85294c521456d6c1)))))))
(br 111
(br 85 (k 7 14 0x13d41c32c7d2267a4a9465889590cac16a8f21d86639971d0a94a89ba0ea56590d225825a8539ed0b5e882b2d42830d918e6caa52a44853d445f22e1a41542910b94b50d2569628460994898289543642c9121649625a9865c97a43535525394a52128905486de484c13e926ad) (br 97 (k 8 19 0x1554a4791fc50a3cc90b59588fb1885d2d634ff36122a11e456ad45c96ac9a38794a490d1f6e2524724c6b15a8f11e508f2648ad5ad1f4e28c931ec6b13c7323c3991e508f22e5920eca95ad1f2e8712b58c56d1d0e4989c518dc5091e570d68584c52ba599a5891ea11e4a7b268e4999c1e529db92995b3677162254594e494a42ad0da914392651887138a31b88724cae0daa4a1ca3a3ddc518a166a7a588cd5a9930712a519124991ec70b1415425a95a1933b12c6b1ed2737) (k 8 17 0x242c12d4be942c5152cd14f62d1f858b6959534a50d41c6e63083cecc618ce68b2562f4d6858c92c4a5304cd45a1c41e763050e2564ed3c4ea1d067b27e9d93ba789ea225b22d0b43a4c20e53e2d9f5dd4f6297221d0766a8c21e72258ce0ec538e8b529d2227685a9cb52a59207b1bd2b24d1b4a912a9304c52d44be9e037bb9eed695b1649ac639a9d060f7554e5474752b12c2eea712c5f3d90e8351972c711a5e9062746f17282a842f50648a942f4952750e37ab52e0de2b8c7630dc5897a509728717d1e1625c95a8717a5895a6f18d4665d5b41d7725c3a946569922b58258a1c4f4a35c94721c635697d16cb)))
(br 101
(br 102 (k 6 12 0x95922215353163a8aa024ae0ab1115404794156220a47ac5464db1c4e88710e8f1bd463ca0ac327a6294ac12024189d12295a02a1948f2bd) (br 108 (k 7 16 0x5553d3ea6b312250d0874592a418a521a4aa354628a650873d9230d19e9d4b8a34d51d21a52a8aa0a6b2f50ab4434954e5354bd1d4855ac931c04d1fd0ead4593a358ba5084e92a97a34414d846a6c8b3c94621aad22a51c752eb92624d61a8ea2a3c9470cb1d45542b124e3b98e456c2a68a54549588a360cb3521aa4a1455242a5454a244495a23314d515486deab) (br 99 (k 7 15 0x225464db04d125411e75438c11e5364c94a4aae44ad0e3b8f63f92224546b10914054a1bc875184ec744ec0572971393051511e9d2549928c975c98a1d52b5285f59343caca358c145892a4c92e4d8455626897a873fd468314923ea39f48fa920f4b506554b78fa96cacb20b27d1a32d9c8d122495435226152d3163a28d3d2c602ab) (k 8 17 0x948f2a541489264c31475552b52a6cc92f44dab4b924248849244b61228f41c839bc86ab0c122c792858611e8d20cab161536de3f94b9fd1c55906508569fc8f4fe8f9711a508ad82e1c5ad568d97377438959365c8be61a9f471152551a50d9cce143350fe238be4391e8515b5bd1e3fac4559ff779388310b1fd0d4195a80aacee474a8a44405565cce43151a55b060ea30cf90aaa4892f48505568915597229f5f15b2f21a4091e6f0a15e912569728709556b3c404d612d2767a16ab51a5c21d2f414b1998ad90922091112ad2e42faf4b15091a2b5565bd0687085438ff2459e478912f48f2720a21ccf242c3a384a962a11e48db39352c48d9399c2c54246986558ad294c12ad9f070b1559dd469d))))
(br 103
(br 97 (k 7 13 0x7721c932852f12a9ea5f072b429d8a41d2a2451541d424fc675683cc1c875aa8c4ad4b22cab51a7488a5e5848519e0e56d2b4ed5aa920e9784b2ad4612d1ec7296256a32a4b583b34558f22b4914696ac1) (k 8 17 0x2b4336765bc6795886b04b535a9ca5a5c4ed4ec70c741a0ea3896131cba0eb3e2dbb53cff1d85396a56a9a889825bad850ad45a93252b14c73063629d1b11e8dad4a918a44b04d618263a1c3717c4ea5a9fe7c6393b4f3fe56a311b5a9526085a98a6699271214a0a0e49d0d97b054e0ea90883a9b8b49d4546e5e29682b533446c80a5aa2cbd6a528d2c516aa0b051e14e7f90eb5315468b047ad4a1294b98d8b551893c6d2b5694116b3d59c5aa1c45a56a38391b2b46495b4123753a68c50a15a95a629731d88a4c4f54b83a36257391465aa6a9898286c1c35ae71ba091b23652e0f412b8ad28c2a60307202569231b4685a95a8f24ea341c51a4263c6e3aab))
(br 85 (k 8 15 0x912b51ec9ad7111474ac3b43a9a2b5013b94d93a8c3f84b2454642aa4244f615927122a7b58912b51e51b042c48f28edeb3b2e2eab3dbe8e53c1c4748ea66224b46dd4b80a3a4896f29d069592bb5c44f618a95a7222592489ed8218b474e49342cc151860cf4b7b0653967428e229d329520286982b1126a383895344c512a6898b736ec9e8c6c19378582f3fa6c9898a3f87f4075621a0c4ca0e4849b1250a51a4e36c7) (br 83 (br 69 (k 0 0 0x0) (br 99 (k 8 17 0x1ed0b16c11d4069e4053993a9b6b5ecf695a7623e7b0f63194a1ecf32f4d91f49d269913651e96859555ce561ed4b42c9b4ae7220286a6d0b56eea1014e506dd9ed5b4ad0bb58a5a56859372fb090112b53cf683a6a8c216992f5ba4b92241491325862aa97a727b0f72b418ff5443f30c531927b106a35f4072c29cced36c125620e7620d3908c7330c4069e49a4e61dac8ea733b25ea6cacf6126676ec7b0ea61aa32f21aa34d81ed674d9872f16a4794639d1e17111462ea95334b120e7630e56a5945574cd365392726c99a4361c2c50664d44a7a766718651a74f663c53d2b3dcbd770c65a8fc3d95c4bd926eb0c9ea4d3707) (k 7 13 0xa14043383faa5393aa02a310a8f040a228d1bc5cc15526eab4284c95490b0720e41d46910c9568411a349142569729cc75462b64da56a383a7451a6a909226489128e0ac1169245013260e23d0551982cd))) (br 81 (br 99 (k 7 18 0x49ce41d536ad92f56e17472449898b2b17262c7429ae631656332564718a4492a2570b479368d23a1129c926dd3a90b24cce5b11e4e57926449aa5ba6f0ce3a9224752123a95c4499a8f396e9e44bcea4f67242d5b2234724e564e523054045dcf613abe2590e3783b9ec60a6e66179673fd2f8588949a5c3fc6f21c549829b9984d9a247a1cbbcae8e83) (k 8 15 0x2034d445394bca4ac256982a6a72444ad22ac14e51a444b1334bd876a7a56b9cbd4223cad25edd962baa42775ad1c19d3f2564d91f87438fe4e49c96a3c943473be5c142a3cbd39142ad40491438a12b491404734a4ef77075614a1214b543897a727533d9c1bc8fad96b35847d6c6b459820f65ea8229ab69a22d4797c9c438c109535a750d3791e2583753a3cd6c17dcc9985e8719c773d82f6ad470d6a3926d59bc949dc6723c21c6fada66a391f9b458b515a33a1c4e8ce6f23d3628aa8cf4cd4be5707)) (br 97 (k 7 15 0x2344d9263ba8407f1ce728724d11468671dd6120b396487541542ad12a4bc95509674bd930712f26e9392c249d44be72911654d4792d1231142847a1d3749d5a23cad4751111e2e5364995256cf4276ea42ac422d1e37d9ca3a672f83ad42d536414952f4b52a6222153d2f4b516a4ea3cb14be0ec70b5324a915242ca60ecd05911e9d5c8b95a83ea44c74349d5888d2749b23cb55689b32552c1) (k 8 20 0x18283a36b109543a228d90546d822c60e4294765c43c7c7f47aa447a7683a36b511f33f0b4390b318f620c792d4a52e5320f21ec8f4ea2a6cae421a479ed2ea908718d1eb588880a1a47aa48d139405313d91e4cae42666221c7f47ad4a58d87b23d1b14a5cd9c5494a5cd448dced823644359240aa4a53049799abd2d60e9b12a80962628829629d5c96a0c53450646ac49b18ab52a4a512a5a9525c94a990688b283235624d9525a9725d1625c99c5e972649c42028356d624d97226c64c3552529ec4dd015af1e438de54f0eafa4e8f8d82554545636a9314b1236b52969a414972640f68aa569521d064360a4baa480922a53144f5059898a42c8d4752747ad4bd8884ecf68d936b6b0695aa4c52f4b529416d4ad066ea55526297a529315acf40773b0ad271ed2b12e3a80ac60e93))))))))))
(br 150
(br 104
(br 81 (k 7 17 0x14521463a36448e6c52946788310699204890e24cac29ca445dae494a74bd8a9115368a20d012454a2248d2644697a7962aac2ee5eaf9964395f222bb32d562accb2ed9e46d4b1773f4cc8d9732f5ba5c17648da49d19aa9227298a8916284c93abb4ac9142a8429f2f50c33d4752e86aaa6295ce62a106c730cbd2ed0aa28c72bc832f54add296204b95d8ab287474196150cb99592305) (br 102 (k 4 8 0xc70a52bd4261b2c8aa26b746c8d) (br 99 (k 7 14 0x4f442d155d9864d94a2ecc32950b2f10b2aece18abb555474ad39476762ecc51868f14c672f915414c5bec4462b2aba8ab20e9633d0b1baaf2acc5296425167a26cb9314a597c6c43a5e156c5214f231433215062e9214c4875951f51555649155851182adc5b9724e94aa98a545556294bb4688d2e60acb) (k 8 19 0x22a629e43d20a89a14610851e51541542559724548d415366d20a4bd138a8aa30913429fc2de278d08ea92a129e5e9ea0b451965bccc21533212428aa3ab0905486220c342d0ac92e4a56587913252c853d8d915314859cabc46d39559961748f32c85509365385ba534327b1b4e55e9113b2de969e899474cb446428290e1452e69eaa9114a5159ba932f4f44c9232118d484858d8ab5ba2313196938b988c1576970c3a5885b2c8523c99438c344642111a2a672f44c428cab2c85769d111264a2a2b1b5d888a36bb5593946d724448a94b1b57889a5e3cc5545132a0a5ea6c1444d2f8a96f4dd2f2e60a5d10682a1443a0aa55b8852525cadd86a9))))
(br 110
(br 96 (k 7 12 0xc90f643a16a30f6a390e830c921cf644dfe51cc98581ba1ca3485134facc2450e9ea26909430f6aa98b3d21d2128d8eab26e5049f55aa6296aba391b4867647d1b7fabc28d02648c9584dea3851a04c9858794f4a324f134853e26b2128d3d55aec6156542a6aaa851a7d6a23f534de5e2bc4e91242a7d2b2ec918891f456722cf13526c2c3) (br 136 (k 7 14 0x28cb92421ec9f5e972af1212ac8f206123c8d22ae725caec9d122448a3508791957214647a6f15214654e84bd3e48a3c9ca149390ea35a94b4853d57b0c1476123cab5a98a1a5668d88f5c91b2e44bd8576cf0a1a37675d50e23d1b19c7b2643da36871395aab25d9e87921c85c6d43a595d61591584a7d54a7ab29dcf45997743979316fc9ea63a92728ed9c27572b0d4546615914f642c7) (k 8 16 0x27b1f4551d23a22690b3c9088953d3db3921a8b1e864ad39a6a8c52536a79419e8a5a8d0b44ec224285aecc9a69155251d4f51f9c8c328c9226cb9284a90bb42d4b619666399ea32e850aec67aa431cb95da16a5a8cce2cc5eaec63a8ce20cabb06392f4f1dd3d5d936a5a16a33d8bb30c619dc8926ca5a92b0a8689a8d0a2969da4e85a3ec7324a5a76cf4ccbc4e4b94755e4e9522e5391529caf57614f51d9c51dd44e5fea9a174b4f4a5cec9c8bba7a6e8fcbc449452d55321638b531463ae44f6728eaeeb312754a725caed9e1134ad424daeccf08763aacb310e4ee42af2a47126262a65931b)))
(br 80
(br 98 (k 7 14 0x88a5685a3637cf237c794b9225ad2c2d31b44576428822ecf24889733d6b2f12f37d1b5353125cee4c482245124451d46dad67d4b95a8c6591e5ba664cdbe519764ad6a3c91148c1432b2e98a5628c9144c4c51986579474dd27659136fa36cd) (br 100 (k 6 10 0xc2a02aacbccd0af3346b3505d5d53a54922752ea4d533136c2a292f21ccdc284d9132f3360298a141f4c6af648e163e89a4e5ca6305) (k 8 17 0x156b74bc8b2cc97a364296eb511d88a5e8d92b5a9564048ecad6ea313e8092b47432d55852e48e93f314062221480a3c80a8e5e2a498d1d492269f16ea3a6f2b22285c05bec322a10aa344d05889152933f4065e04f1dd3165d2b89a0a51adc5853189a0b110b0a3c8aadcca208b73bcbc5192e98a031b67aec5494619dbebd0874bd334e8da5a5333c90a2acc38296153c4e90a48a1d755649b155a597298ab27930aa7a921373690a9fb0c155e15551e9e9ba924dcb7b093620cbc1b6c2a4a4f055d895a1c2f4b385a5e3f99f772228ad1c9591c44c9c9751b2c26d760b58eae295d845ad5501518c32bd0a988a529caf4c92b0c34ae3e8ed2442c05311294ae6e2bcbd43d859622a89a169f51c3f99d2b23e9da5685c05be2ce9bd85854c636cd)))
(br 128
(br 100 (k 6 13 0x8519632ca733c5aacd4d2991f42cee32d1b5369e1f4b3535364d5132f12f50e3e95a162629b2cc7d316362bd974b16a5391b2d566cd) (k 8 20 0xc519a46d462e50f7328e43d7c8fa1688a374b18737099598b923ca72e6b3238599372f33488a133daf8264df46d672f9b86798b114251f46e96b5186679965d9724298a0a34794e5cb3d3f2cd6a5b08dabca76694a5c8a514ecf30cc53356a650df66996618cd28d8a37cc730cc529c51a36c285e9eacc9b5a9bc6598628c996299a1865398a66cc44ad1e3b94e5cb3c5ca956a791665d932585526299e14643b3ca52cd6a830f63793e5b97a2e5465793347c29244a9f772cd4db3985536a22cceb2f06f97a7a2150f5f2a285d4c2d31f15d332ee5e9e946b717253a4d8e10e4fae4b314a439265bb1dbe0f251a3c5dae4cb6794f0bb32b2e3bae6a78771996a6fcbc2de5e7929e3ba8d8a972868d9be51d960a5b3972cb30d0e18a5cd3c8f4ac5c96a5b97663986772254642453b1cbb2e4bd11152972cb30e7aab))
(br 98
(br 176
(k 7 13 0x13f52c9ba7b1b4ad294246fa3695c2d1d097325665b96a2d4b74890b47d4e4f8832f067cac896394e46d095c5554451d4b8892f4c12e499235564751b5aa8c2568dcdd3e4c90b4ad1b5194e2650946d6acd0b716ac6a7c4fdc4b8a4465cacc937e3ea8a9e0e2b891aac91245204592d2ac9b62305)
(br 158 (br 85 (k 5 8 0x18e5ac444794613ea7a1b04a9adc5193e31e56cb17695c6c54d493d94e9597b39) (k 8 20 0x334a344c4251fa396a3b8959227fa358e5bd7c53a8e6396f4b176609326193e5c95e2ccc15acdc27d665d986499461fe9f24caf29ca5a8d1a471474acbb1651a48944889825b9966fa3628d299c96c4244cad4d64451b90a261c4c166994294b59b911a289f29d39948cb7f9bc5792651d275194e4c9313056a7911b668a79789f29cd68992731d46146c105eb325e7fb3d6a8354489a3e858b89ad212531328e222275527dbe564b927ca30b9638b2bb8d867a5e51c450947d2715e93ca672970ff2e5534dd51979be5c481889275267305)) (br 170 (k 6 11 0x6fc4ca4cbc3054d42692cd23e85a3a4bcdf899435188d5359a28d132acc920dcc97946669dc8899a8e8ff89d3c9ba22a1a732b) (br 164 (k 7 15 0x4ba8ccd41454d5d4cd4f4ae269398544ccd4ae3e85d3437ee6cb8c944a9f7516a84a26a599a828ff1ecab415122999228eafc84cd414eeb98a2c850552e57432428fa1693882946c6dcc772274f5d90b2d68e2ccb58e8a764cbc95a0aa5a3f39) (br 200 (k 7 17 0x1434ed474748da4e88921575118ed3c28c8552d138891d8de5c468a3b529aa641e68f69099b4e349ba9f09089b48f284dc529418908bd28cda4299a896655114d5c5696e5999083aaea64a2b52c693552d45b8c24b94a53e1e41954f5a5b9666429aa6488c24b94a5761e509242aea14cd8e8a2e257118265da490aba9928b1b0294ca0b514a52385) (br 206 (k 6 12 0x1094a4c92645c51db4b326492f84a52122a7ab69bda622891896369a9ab02ba95d94ae284a2271222b9) (br 194 (k 8 20 0xa1c24694a4c9264329935b29a4cc7c64d3ca8cac416124ca5264904195832452b604da5e855d1d435d57112f4509f5592f4d28ea79228eda4b88ea95a3ab4f245a48d104751f5824299a9914fb4ea64251575537324ac4fa3a972ae1251c914765229a82abc9964a2451d435d5715146691224d3712624f2d482298e9a8da90d0d996257d575455d4a2cbe12515a1605a9664692654d88864d348ed155d949c4aea225951d1d57128e958ea8e8bdb88cda2a271250d1d46d11b48bb2d4df64cc48da52a886d2f622b9) (k 6 11 0x4e482ab23690b11075a394765d3e8e992892b2649be88a369c91bcb8c75bd4546eb6336872b28652d3b8d89daa71b50d398ea4e416234f))))))))
(br 92 (br 100 (k 5 9 0x4bd3a7544c6123e8da26550df32eaa7941426d613fd8597a866fa36b5) (br 90 (k 7 14 0xa68d9365188f0d6815994e6fa7c3b8875994e519be7526f2b13695a3a1d52b0bd0e7f926c713224d1ebb05191e8715c8fd1c6fcdd274fa3a152df29223e6a40b0493a8cea28d2f5db0c2ed3b52e5e2833d615318d8bb0ea4fa3e222364ba2c4f85e25aad82cf) (k 8 18 0x898898d5851373d368b2aa8c146c63b7d52755942a87554d1452cd626f2b43a26a50a9206aa0e854d5487268fa52f0a21e6230627151826794928c60c4d3d5d82f4a38ad5531524519553d9c851a27155163a9713e4083a31cbb1764c94ac12bcda2bcaa5244a70aa49b53a2aa8f90ba4cbd3d13e339825e99e63a3a8744c5d9825d4b99430ccf306aac285dd548a8ca9ace51d4b8756154518267a942aa72979e9e4475be51836a1c794f4a3659766793d5a5554d51560851b2d7a52aac264af154a988a1693a3e22281164a78b267d0d8598816cc760a349aaba9db0a9305))) (br 68 (k 8 14 0x37cc728ea092b5969a2230546d15ac8a99ff05b4b04a191acd12ebd14d32d0a5360a6154da2b2466992514a56f8558486878946a94c965935609452a7052acc913e44d92dfba935294659870525c42a0ac9a68a3dd5454149714e65966c94765f49085c28caa292f28ccd4a51d9a8c9828b2a56acad2c12f482acaa2b2663610b327c9929d2b1692452160aacca2a857b2ccf4acc707148aad4a0f6c13a8755152e0df55a6eb0ad2c12960b3d) (k 8 15 0x8da9a88a948d29a1c92ba1d2432d4fa68bd889158d9e4a19a46197128dad1b55d525823053a4f57b3908720cb35a8b566a645a93246882aaac111a7920b394d9962648d59b24235216099a18267a0c55aed2b27c5d93e97528aa2a4a53a8a92660a0bb215825e99a34da4656368aaca5962282867a94c12f69b5911a4ea0b3911b535394da0a539663ab26621663aa564894ea919e63b6a948b2389fe970aaab1692f6226669a2f599234992767331326aa4746099a64d35434e497a7282cf6927d))))))))
(br 110
(br 87
(br 141 (k 7 14 0x8fa0d4b23e6b29e8fdcc8f8bba7a6f5f12e2c53d11d244a1429329523aa3558c716251aacf7530bbe5c3f4dd5f1564b60cd62866b09cc612e9b957214f5764dc5daacae25d77504ab41c5dd06c72ee4b9635f4dd273b24e9da6a9ea62ff) (k 8 17 0x474b9415153448ea6698a0a84a1a30d1d4d5314150d93868d0e42a32129a8c92ecc390a3aad13d4e53b4dd3384a6a98a1a47d352a444a9f438a81134355d1ca1cec9b956c39088fa6299c55094ec84a6a98c9c2fb43558c363c86d6c10bb5694613b53d434f556c12b6429aa620c590a62c12661a139b9b0a9eb0490ab63f4d0914cd8250d3351851d0d3b2b63b61276a18bb9b9379ca920f242ce55d13eb516a6193e5da76624dd438a89bb7e7b5dcafaac55d1c9f08f1ee6ec3908558f64fb14b92ecd1156c38ec449d93d30ca9cfc55936ada7b474ee3a2772752e22869114ee6e4754b9a86198f354de2a4566707))
(br 99
(br 81 (k 8 17 0xa1ccd310bb90f47a1c842a576a5a86988bb52ca397743297318acbc4c65e4e55b90a929ec1497826d76a1cbe430925f072622ec9190c2c2972fa392f5d8ac93a60a832faac3451d3d2a3559789ecbd432ac939c8a1a0f2f8a8a5a873998c449c8d61ad22c5a8e107474e55651eb60a52f4df2f2354154c7b30c68aad7727026e5eada869ea4f092a4b95d906156cf13d5599ebb24d5b9cc6c4d6be93a5e99a9627315425053e8a3c554d42d352a251cd711aa9095153928b210e21ec5535a18a4c254525e85b27215458a25e7fce549264b998cac4c4f244939156a3a7a99a5697d84256c242a73a90952e9459c90b7910a895255212a42a92a94c8bac84916145055244933155942a62aa4d5545689152a5731d) (br 131 (k 6 17 0x84a229aa2a26cc32d421592ab8e9274551b4cece445414cd0d4d515aca5416a5c98a4cced438ea7295a6e9988ea72ab30e4e9a92b4de233d1569dd2c17a99a0cf629d9e2e69da9c4dad5872f) (br 96 (k 7 12 0x9d9ed4742cff21c909554c65646d924dd229b08923c95a454e4690e1229d21d665a890a5667244c94db0c2433b26d5353915215525983da9c8f57d3337a8e47c5497a4d9674743a0c46d1f4c5359e859244838289ca16a398c4692e1ed236b9096b5550eab) (br 136 (br 66 (k 4 7 0xab244c513a48aecbd2943c9329ca92b5) (k 8 20 0x932ccc316491136bb16a5e93a68a0c4557618b9b536562e4bd254799c8a51669cb15228e9ec529124894d95a3a0d166618b2489764ad392ec91474f61717a435265289d2f4d1122a522ab93d88453966529361b4910d25c9129d3d8ac26d76258b2418a5274f63516616d365d91b4752723b6717663534f63f1065994a122619129d314b92f4a72cca53d9244d98649882aec41a9c9b2cc48a94f65313659840de5615256a689725d13a6283da75761513da746d1e5725e8489ed4a672124bebac09099589ecbd1b49e724ae9a2d6624ad374c62a4248921244cf54d27b39909c42458a2454a36a2a5c8872556a4bc874e8f299)) (k 8 20 0xd4a7aa4aac95c5484c7c4252a3c87b2ac9b9ec740cccf5d9219d854aec96858c6274f6438e616a9d29d86529734756123a98a0a85cf566448912a298c551d4d89112aa9314b516b23d558aa768eacc9b4c8b5274c31cc9b20c9942cbc5da3a64854cbd4b23a9591e9521ec24ec26e5e5594ba0a769aa624bd418ea427b9c84a94a629ed354c50da688318a5e97259952529ec9226c9320c45552629725e976529eca62a4972cc9b20c32556455522a4c5599727b2e8b92744748f4a8aa8aaa4a5338bb20c296129aa628a8a5909ece225f392ed2b15620d1f97a1629b4f4de77210ab90993311225dc345492e6296a4855643a5f1d428535915494a5ab069552c8593641cbc959698ea6a98cf426d5d535354c56a529e5331b)))))
(br 103 (br 93 (k 7 13 0x86a423cc9d5724e3719d490a98693a584d119493cf47747cbc4e9614f47747ce497a269a85d28d138e8a1d156f212ab90ab428d13455314852f4e89595b2729284dbd8b5592f4551d4c6c22d5155ca1b112269dac628d87a796156ebe214b7ae67b2b52f28eee15264c844babf2f28eae44d3d27a98cbe4f1b) (k 8 15 0x10d3fc9592b97a9a2748f43622254c523e72c346c45a568da942453a5091d27c8362aac426aa5091ead04ea1a8dd3c7344d47338a14394eb329a9cab297a3e4be365362610735cbd1b28697cae2a4e5599a91b9882aebb2b1592e657150b94f6573908b4e85755973271732f25f1b8882c88dce5694aa6aa4cf423e3646c6b39956a327655d9c98a22a1c4ca1cbe3a2129cab44e957114bc1e50e2baae4bc6e42b50a1516364750d83a5e46c9911eab1421e94ea311b28d2f4794f094856a25505204b392a51849c6e42b5568a346c338b248a3c255053391b1ed0ead5992f435052b572a9)) (br 97 (br 96 (k 8 17 0x59d3741dcf13c8aa2290d5c9bc9c41d555c52249d375d935484b356a56648a6aaa8693b092429ea229ad24c91e48aa1ab912893a2a8fa5e95c2495ae4c91e41f8512b8492b5c8f26490d21b2144d152ae9cc7d2b4cf364150d17648a57091e4c9d8944a4a72648bb274b1256ad2ce6e2629cc552726f115c92126eafa972f2631141e1a1355ca7244c5498caec2672669ba4e2b49f8f8b8a8e95c8498c4d0b25689c24bca1315ab9154c52b889334f50b4ed314aec24ae0f6f2aaa6a0a9c91f9aa622449a86248a748d08d5c97a479e4898a86d2f4b50da9d2448988882a6a5aafaab26b3790d6413b552a8ca1723c912a31129ca45338a8ab274a7273151d49ba7335908bb164913261a7d) (k 8 19 0x26d850878e8ea4fa6e99a5e95a269aa2b070855bc934f89f47c4449e9a9ca6a97a2290ab42ad510c67212b2ac557245587485121729cc54ce1154ad05445279c96ab94854522290a0485a3cf20a2498ce8129a9cd148aa2690a4e8f13e56aad0d84a8c559454e4b92d55a1122caac98d848aae50d888589471d44d1112b4cd47154360e8b2223ca726165e18b11ac88695688c247911e55ce5469122283913485355684394e93cbc95a2a908ad97a631126695a4e90a133909ccd62a9392b4be2286c1d469d22a908424593261a4ea8a6f09d584de53dcc478fa29ee62d8cc486aeb3d7c2c47d8acde5e49c23c9d9cc851347424e8fc2cbd5a15ca71724ea1a5b13a86e1c4e8ae47a1a47242b0a1a6f13b938ae4868e53aac9e95a48515468a12b4b2bbcde22bb)) (br 68 (k 0 0 0x0) (br 93 (br 96 (k 8 19 0x17c8b2ee5729c259475cc66b5aee5396c8aa57872564725cc18673722297a42c3aee4ba6f5f1374c62a99a2625e4f5309ba368686e5e49c6605f0cd6786a372f258978670d1338ad8419cde8e6f1369394e2e52e09b86ac28dcbcde631114264e8aa2615788a2b534842f8ca2091317cef0d4ac8aa1295a1b6112f1b0be11a9f37979ec86a5693ac28d85895a770ee4796c8319c56a5c90a9cf649c97242a719854ab26f19ca716d5f1f8b0a366f25d5f2591b5845383e2d92e2a5559b9ecae1ecc73b13189a72246124c5372b53d889139589595b054f4a7a7b75102c54d6422163624277212654ae2aab2624cd374c62a292549930d2ad6f4f642172a719d37958589461e4a33ea5e370b) (k 8 17 0x8f2a62a93a268e83da168f9090b2f5348aa6695a4e9090a4552b235274765f3928a42c58cbe2a214651d6431b24282ab40f25cac32f4162a90c4493a569aa621e5092ac26e5e68a3e2a9c92f44c9ba5715127479473d25e55a77394d41e539b4cc44de1254c36361598a9e4a6a7b0923655ce62204bc6d1149e5e89c253556af44fa162422845547c246d11e91126b524289a16220bd27e5e49c251113e498ee8f142ab2e5462273b12ec3a6f2f1434de12349730b137286125caae36c521212e7b42e5e19e42c9)) (k 7 17 0x45a651b0ba8992ab9ac229a3c3d9fea312212c4d8a6570ae6fa388f9b8375bcab95d374f90b1ec8591e4d8f69ba7cce1223a95aff15aab1569f20d0b4b9114c53d07b9da5f2147d4e27ea1a729b9231525f134d51f27256c6c47a272111b1f8532b49b47b022b67e26cad89aaa1515a26e5e4fa8e51e166943b048a89ccbd3384915124695a50d425824251b28d115aaf4569054c93147d2146d82c9)))))))
(br 130
(br 147
(k 8 19 0x61c3555324d13144f54f11f578693d4495917663d5d9d629354253d50555569315c89eb3cc324298d3726225412b4b92e33dc48b931cff21b3b30efe55490a6aaac34b9ba84899256aac9721a9895962d36d6c104354754d8a569722e53ebb60831576499a2ab3fd462249eaaa62972c114d5154190ab59f431165c9534f50d14598c85095d94f5553d4258e2e76b4ed872f1866292a304ad3fd379e895a9f312b6425cce4579824e4a7a6f5164555628c56382255256b0c3295a44b04c729a60b161a31cb51826398b395c8b52faa78cf30cc795ce545989454c5a31129a56a7aa2ad2ac89d2158d5166221a9898e9d0b263b0622262c12763e31d2f3fd3730a3fd4531cbb95a9f312b463976d105da6469c28c1b995b0d909434453915a4a943551fe6199e97cf612263214259acb)
(br 136
(k 8 17 0xc515d54576569574fe8eaad242c36384844b056152491426ba54ccf586a29fcf42929eb3cdf344c75493d554d14df62346874515aaaa8a3066e33d3f9ece41776f20465cdd6131e12586baa685d98a6598f09a48c50a9aaab45d99e3dab69f98ab92b74918e97a6f3d9ccac2a61ab0a92a88b7972b0abb3d16a5c98b49959a3131796a5892a569aaaa21b1548c31e4ab5c8ca388fa32d4231da3559581575556656b99cc54a5aa64192f4faaa5d96a4ad712256155497a8e4acbbc5b4257ae4aaa64abac6a7a7ea1d65698a82553a3c96ab933295b14a1ab2228da2cb067213a5aae4aad25694e68b310b7bb986a794954545292a8a8b4f978c53452fa18a92b2b2932c518a89254ad3454528f499b844db4d109d67ab7495355d958c52567321)
(br 138 (br 104 (k 7 15 0x1554accf0b9a08b9266624c6a22e6c2b712b5bd341fe9baa699132a15d823d32bb25ca7588bb22c9726ca7549722dd4667986262a7a8f5163cbc5d99a1219ba8699aec98abaa89d52b4c947448a1aaa31e5e99a0ca1a66bbb4972cb) (k 8 15 0x48b1ccf16e2dd86a91555291a564f24c8d2121beacaa1ab2aab04b59c89d31cc32d44ca952b310b730d522642ee724e586b109b4cb36627d0b72bd9a132cd20d62958b8a7cacd1d2b60986890ab4ad965896a5b92f1619ba6aaca6695b2d762b3616192f12b84d859e33a389e4b0d645996a5d96e9998a844df0a4a9025484ce62acb044c65e5bb1c98b3e8e264cb2c947b18af266ac8af4ce62c12c2c3196cf4f9434dd331323c9822c903315d8639825ad85451766399e1332f51d35a595731958a7d55434d432cfa5588d194abaa9552af6a4bd594d7532b12a4ae6b6118231d2a22b5a40cc672b9)) (br 137 (k 8 19 0x2e4c1424df28e30460bfcae96ab9a0cbc37cc3a095d0c2a9b696092261abb4197867ac6a9546924be770d21a7f8b515d60d854954461c265f3d1be58cb992e41aa6618b75dca7c5963d5aec30d765b0a74f96f9b1aca9a66a19ecb0a1aa9dac669869b97cd41bf3f4ce821475c682aaaeac12761a5d5331826fda4cd9a8c137cb519e619526fc267b1f1416099a27b2f84cacb093228eb1a64c5564c9046d2daf25cab4faaa224c5418b32e4c55d99369608c55a961106a5d4c9d6359b31) (br 149 (k 8 15 0x2a65ea6d158128b43264ad32c50702c12625486fa6833d35434e4cb10cadb1897a72ff15a9caac3295b4545858e9acab0aa2cc56d224a68bb98b44f229c891949894a7d25467ab53a6644e58b315e5915b4b79fe9ba24ad60c8465a5ea18c56095b55caba5ea1b14add26430915a608ad4c4c1618c3972c3518c3538c1324d1182c355939424bb334bbaae33a6ec1658c3ac64ed34659325195642a949ccc42ad8a5cb058f0b) (br 134 (k 8 19 0xada28aa36b2692a0aa43268a9115a44936acac29d0b76066aaab1a2b547556829eaeac125e2d24bd57bc952c112f41b1441b3ca2b2c60952590b2cc57753d822bd8a67a7c6299e75a38c526f7911262da559b884f94d33d06c12e64db2ec6089646d2c130d222dd432bc97a6e98b7ccb136c16486486d4c9538518a418fa4796773196324a96092fc4aea5a4a3a6a6d7619e62a8a89112a2aa3791646299e4ed24679be61aa44895299181549be60b255b21) (br 133 (k 6 11 0x9b989a2c72969caaeab12f9895a9d5155b0ab206debe93aa2d0c4ed314e5564c68b4f18612255b1cc530c90b25be30cb9314d156921274c728aa1a829bb35962a6b0ad29bcf42e6d331485831f) (br 132 (k 7 10 0x28ead554a694399a8e2b5479f96931d4797d245496a488c12bca94f9a52d55a31ccf3068eaacf4619965559263d149b9372de9bd0d1f62862cdd1fbc89b92f5958b4718a65986ad09bcbd4362aec9bd8e9321) (k 8 14 0x9fae4ad4cc9f91227eb37505bb05552e6c36908b62b342c2ad173556099b4128eaa99a2677516b699ad2497972584204ceaca24b960860a64a3a24c91064f9936966cc40ad54da77ad2969368c148856973695acf44fd3d0d16696a54af72f1525a99b435356e33ca92bd5a2aa56a62c9262cd31dbe37d4325c9d31c989a2cd65d1497a862aee0d65516666e27256cdd43bc84f9228932433ccb7f956a7a6ead13756a56da2729b9dc2a85966994531962bca33d976619372d58a4bd9e16485514cf2654aad28e5ac63135924dec689a48c14bcdf0993258a4a8e21a4c92746d334cb8513963ade7fa6ea2d3c1346524e724f8cd294fa13ac932cb12952a9b25e3fd375168e2d6a6d1ee25bd37516c62d6d6aac97bfd3751592899885b9973315a98a9f3b4dc4c556c5a8a2ecad9bd0c1933147d8e47a86a28a59bcbda321)))))))))
(br 100
(br 144
(br 152 (k 8 19 0xd7c6d6f18a5abfd0d0b51df0a32cc14e69e2bcb54d9a2ab089346362d58e7fa1a971452d4854345b9be5ab144c9be9532ca294f0a5353543486d153651535a792f51e562bda34b11b26cff4370acba566886296aff5bd0d0af44c6cd1b4e6c44d896e549c2945cba9e51e5618a2152a2ef14b2adb8916b9d2bab698565e6a5ab043698a4ac36d39119a42842b1ccd4a98a5aa6a1a34d5750d4d6978711b4e52a869a25355d3450da5a8b7d1861e43718abb3465e4bcdf1352d536c19d93b32d2f4e5fe4bd4337e8f37) (k 8 18 0x2aca0a7697aae9cbfc506ea9aca4a1b2295d157d1578fa26a7a8659dcc5587d7fa8b4b2527f9136911a225294e6d33716a579be19e85234950e4812444c95a2916a579be41c894d2cccf2c8ad37d69d489f2da24686a7a6eaf44b142b44d8f8d64dd69ba8274ab5689a8999b1f25e591aeca275375a859a3ead15ac4a96594de8a2b51d1ac6165e33cb356d94a6acb951d4b526f453294d29a4291356d959515b751d4fa272a68d6af2ec9bad58b49152a695a4ed371292091369ba92949d37ca8a6abe2ed4d6c65e9da6e304ada0ab3650da4ee14ca16667dd5955254b504ea25c892d65dacccf5368a11256abc4c96ebb2458b0d14d0af534ee46d047fa7737175a692a62da4f626e8fadc5b94f2f23e89a6f1b2b4cb4b8b729c5a52625556a92ed9e2ac99274a693250d1f4de36af29d12d1))
(br 142
(br 102 (k 6 11 0x9d18e61899539529526c0d4b74a8e28daccb2a8a42a24b0b12428e24cd242a4cf10238a6ab383a36a12a21334ab1d29b4a8331) (br 137 (k 6 12 0xdf2a22dc68a1b1b37c992b52a2b54942aa4a4aaa9d0b92b4c5b4ad4276aaba88dab66a292ad284bb4c50a13a8dab56ad9) (br 151 (k 8 16 0x5150d31d1b1766f9525aa0c5c98e53c7726d766c96a2d5529718e5d87320cad176cb679122d585598b30df3bbb8b5d25434ae7e2cc5731cb733ccb83d7c435499a98ac2aea33d831bd1f287332eebf9b212489b25a8b92b4b398ecf61433e7777224b341ebf911499fb0abba0e2928fa9f6527233b623ecd486dd49ae16d3872aec98c32ee7e4fd66bba0e434a2aa71f41c9cacaaed3c9fd26d3731612c381264ad5d53ab485ba74c51e4c737cada28c715a31d2b6915b45548cf2cd075a53f525315a82b4999fd25514c5b355) (k 8 18 0x286b0a734509733d5a988a950936852daa4a0298ad46fa0f55272a8898e5585b4a821c4992b498b7ccbaa8a72dc9937c9da869fa4e9991b4ed274ce12a9202aaada4cec2b51be555525aa7431c9d68ce6ea2e4b337d692729aa62b52a2a9161346ea9aa1a98d079216a5cdd44c72ac296125301436eb69dd93350d314e46f9274fd335493a49d6a5a67375d685b8da3fb1c8b1e4852445b9be8d9014e4c0d856d556eab52729d2dab0aca94ad29caa73e0556769aa4f752660e8d93b47d2b6fc243c92284ad298ad4ba8ba4295ab996a84a7722109ba9ec6393a5a8d454a147126499ab51b32f0695))))
(br 134 (br 137 (k 7 12 0x39ab652a0a54aaa523a92f4fdbe46d7709067accbb9793f4cd4b5baae2d2b752d278d9be2aeb72346796f2f37e5298b641293a06aad2744e8946d9a84e95a36cd48a29ea722455a6aad2a8b32d236cd6eac1) (k 8 16 0x566bf4d4ed41075304f24fd0e52d573298a1dd072b4558ab65b640f661a83079da86a5b1d2b290849b2a09831b3c8b099f1b4388db64df2449d4acd4a588a32a6a6285d60ea92449d2b55d364cb4accc595b2a2983312d2ae89f9128396654a13753ab0a274ca5a4ad196d931d2a628952ecc52d2bfaf2a78b1da479b9a969bd144a95341165506c3354c4c18dcbcaab0a52d2f1e4b0a468a14ba0cfd334bcaa92f4ccc74ad35298494d4a4a29454a4ca3acbc94a542ab615265f356c8a0cbd4916397d5479236b1cd44a549aad2d831f0eaa290746eb233c71152992b454b0ccb4a8c3106c72ec2a692a2dce5f27)) (br 132 (br 98 (k 4 6 0x4a53925f4511b9aa8ab512e59a26bb0f2af) (k 8 20 0x30a8da274d2db7513f9793343a574506543a6a95a4e252754d6266689326cc312761a9cb51371c5394d58e5aa96ab4ad1319c0f6354e47194acc2764db1c9d1071ab36522ae2695adc9932cdf4ad544be8a5a8b6a8b2949eea28b1f4ad29a5894db55d4aa6a16965465b692b2925335898a3a7e9da676709594a8b4b4d50b4ac4ac9c2a495948b59ac4eaaad2eaac975ae96a4ad2731eca1751c60ea1a966f9972942c539569d9964cc9eaaa8894e142b656a545594dd5650956165355a689ba1c794bc4d8ca56c6d2ba28ac95b2752d2b4be6b01)) (k 8 17 0x2caa2ad22caa2b34b299aa2aa4aea8a5c95a59ad49bac2a1dd6831b0a956683071072b4cba0a8f27159a29524e88546d9ac0c7c8fcd4a28d131468d1535a19854d4c5515419594b4d4c518ab4d154198860da4cd15a66d1435a8a3cada6691466a8a75614a28f229256d1539a599a850ad6ca722deaa66a549c92a3051b66cd4c58f8a9272389835904e4716392eab30ccb4ad9c639966797467a1c6598b2f276cd26aa099b1b838b69790b76895a4adb549156ea2db515270a3a83aad2ad09db0aeaa695a95aaaa40ca1d53aadaaa62156caab531428aa89756accab46d2a9ab64048d856ea6a542ea84dfaab3417a5514e751b3352155a2247198b062729)))))
(br 90
(br 155
(k 8 17 0x5049fcd49799a9d98b1b41c5689b2ccc31ae5e2c69cb14a14063709066c05398d95a60880c6c59ad2a69833997a670b2372b0c79d9fe276a9a9a9aa7307305865da3e8dc9c5163693cc4a2a9a42cb79e8d90ada291e5dacaaaacd07294c1979af30d5760cc12f4d96654d29697d166225f3912a50c265621e4f1112f46d394d9662123ce1459dcc9cd3d2b628c19e93125d2b4a84bb14c30593651ec156c846698e599392169f97a619b3554a888a62c337c2872f5db654228654cbc9552d7315)
(br 160
(br 144 (k 5 12 0x53416e4392f1b4f5096798616582ad1c43655749) (k 8 20 0x12b4cd1f2363063e89ab52711356d544ad65b095663d2446cab609525b976679b33d11e5598e669b295056a3cab5149fabaa2ae60e9c822cad5cc1c5ca7b1b179baa934315b39678b95a4b36f8ad172a32c53d172a16c99a0d45d4e49eae5492158f1d2d2669b3310ab54d4583a5e0f254a549312aa328451956ad2aeb38d84aadcad8f8b4aeaa2c1c9ec6d438e84bc5f47c6c67a5f072624b9063995647536b76389ca3e97b3cad174a35c897c6c59c751f6f89e8ba5694658c6d1d42d764257a47d0713b4ae0e5bc748395a97a63276191f4cd314aca34bd0942d270b38485d1254554c6d9b0127231e5e8e81768f46ec27fcbd1d4d533508d955495069b09959d6246cde46c9245910a32b1279564c11593c892349c66246d074e445a3657a8c839be519c4c289f2ca6a9cb057315))
(br 175
(k 7 14 0x266a9c4c4ac7c4fdb2aea8a06a28c1d43849094cec31d10726483a7edf29250adc518ec049e8679be6397a62d156154e5e898ae952a2a9284b3cdf152d93163b1125eccb0a54ab288a7250d074fd2f4751f5e50927e8ec4497acf394a895a3f595e5714251150c544be7299a9aa4a56899019e9019a89ecacbaabb2f888ff29e5bd473fcc795b149b12eaba8e5b9864e58aad5264219d5b672a2ae62b4b)
(br 180 (k 7 14 0x2aea4a7b2742c9ea8b1f25e20e8b25e54954afb08146769fc1e131d132c4ac25c9be97cc53913d2669edd5890ba249025ca13618ea629ca4f0114593a765d6724fd4549e3a18b45305530f260b1e5f1120e6f88b1e65e9c88b665632be62264a32bd731525e9aa364e622576622e2a38f29cb1462a44ad9089cd548da73318a97231d1b4253d2225ccc53347e034b) (br 185 (k 7 13 0x4e53f4cd4d524b1a8e99a033d4ad1327aa1a9280cd4314a19593997c444f4b325d4d4e58a30d5aa4c844d5731511f42e729e860cf5274e5354ac93a6b1342e12159a2a932f14554e5f39272a2c9e2225ea9cfd7718a9728697b3c4f52788d6c4bd165854595957078e8a3664a956440aba54a3b114e499a7e849634253f4762218f2f42d539ca54979be83ae2848df88a862b55) (br 190 (k 7 12 0x57539514bb8de63c9caecacaeaeaa291333692b095d98c744ae2228cd93044ce929eb0b135694962c248ea729989dc1d392eb1193a3f0121288a3a5ca3e216df41d119891f217319cc54808ad9da669594989a622aa566724fa03310c3bbcae2218f2b47c638c33652a51cc342d673116e5e986a12629fa8e9ca3e95ae62a6155b11b4db2e9ca7a51e573127b6d524a496e61ab6434b) (br 195 (k 8 14 0x7fc9d0b44d2b14962e5ea6a7254c6f93c449393695cd45cabad8a733124e8fc04a98cd364c783ab6172bb2ad7b56d9e3652e98c7466a5e28ab2c4a72204ff31cbd30cd933d2a25e8f25e84a6753274ff50856732d6a86aeb0a54cbc9523e99d9c609bf135cc5495a26a492b4be229a95d9892b212a7a8e9ca56c518aad236639ff3d5264231c63a6c9c93eb31324296e9519e5796e5e986a11bf26d4f4ad6760a0e4cae62a4c5334ad1f4d6034b) (br 200 (k 8 13 0x11d4f535222b35353130498c548091d3054d45535b09014268a7f9bc4ae2298a6a808cf5dda106a6c98f074c63a4bd594c62a2dd0b54d61166a6982c7454ffcda0c84a628e89395e84d156188a2a97256525618ea3e98a6a2561247e02515438aaac8fa7aa48a4cbe229a945988a394795cc54916e61ab4bcb32848913ca92c59092f22284a551b47c4accd214d4305b2c4859accc460a2251ae62a4c52b4cd1f4d6034b) (br 205 (k 8 17 0x25f5d3355319b810cd1a9525cd841235331d6f3fd3d93a5685943305398f86398b0750c518ec246c5614bebb3115d8ea6a9c883a66a1c761285a4f011362566f4249b55909a992b6391d53531b0841cad274c6df110d95993666895b3cc3334b3a5ec74a837ec281274ff5089528d13226ab226975cc5447d1b4ad2f84a9a47d334bd2b9ca6a988a19432b4ec9e955aecc4aaaeb2f88884b1549254639ff3d0c762cac7f98ea4a6cb6a7aa4ab64217a66acc66a6c2dd676799a6198e950a36795e5b97a61a8459d822ad35838ab26caf31d3251ae62b4b) (br 165 (k 8 14 0x4f53927b3b4cd2f4ad1328ebb95357561286acd165e8dc444e5718daaaa4a6697cd49e955ae89cd0e8b31146425492933d4e54f2367f98f2b629311956d52437e8a8dcf5665bd594d895a8e9ccc47fcf52a276cf2dcc33154956c84669366393927d6619a63952831649f2452a09d46e5e4faa6cf2bcb72f45b946c35084face2cceac14ac45a0e4c966cf31cc35cc5415acf37cc331e8a4ed2f8d945574cd98a569aa664c63f01) (k 8 15 0x4551d47c525618ea72988d9196228aa13452c26f97a6c9829d256c722aff25685a264ae229a9134bd5998898c450942d1f80897b3c22d9e6f9b263c1d318e897a54a15662a83226254a12e62a386daaa72f44d1549e22172932a63a54cc719e63c752747e0222a8e94485a3a3b22651a4ca919e93a3f01d7a5c4193e5753995a4e2e561227494c63a1e443a3a51ab45992e5b98e6ca56122b29ec9d1f80889cad674c5392ce89ae62aab)))))))))))
(br 85
(br 155
(br 144 (k 6 14 0x4ed35091afc458330d773fcad1fe9f15a688ada18c557cd18d8a545622bb0c72ecc3869119e88d1e58a98dc48a8ad254c5345314d515a19655a51588d1c88a36bba2b2b166315828aa6339) (br 88 (k 6 11 0x628a18fa6b0941d0b14347d416099683c3531060c36e24f541b1a629c884b16031b4ac68a36364c14f9225d9319ca5715) (br 158 (k 6 11 0x629b29cc45010a515a953161214a62c260e3653988ca429aabc24d994cd458d4784a6a5361b1f20e65a727fc9cb8a225c61680a6a5956f1b) (br 74 (k 6 13 0x9c98a8330c9f40468a44344919c93a2952b8a855672c584b1c244b350a724e95a5c96e5e98edf2021ec852658e579be59972214df61aa456a5625d96599724ad8ed9) (k 8 18 0xa7b2ca3aeedf50d0746c94cec809294ad019a89daa9014e511a28bb3058a21680cc480c7c8593f1b27280ca52ba5901203353143462a808d1a29019a98b4be4894a3f4721a914e52b40480a6a3058aa2d67763fd0b4ec86a6280a5288a7359d688fd4cff42d3b202276aa4468a3066a4e4c162d673e20e68d556351c68a4468c052b111a2a6a6298359c8868a449f4044066aaa98a4468b59c1862c25074350b4444d511aca169dc6c9c9a280c9c9cc56ea792c2449364c529405154e4896a448a6c8ab44f36708aa1a88b2cb7a39862ddfe859394044e62a88ca51f49d1bb394b46d07c19094351113f154d463c6d27ba8c313a68b1ca917a5b972d9306b287)))))
(br 170
(k 7 15 0x8ea9b2b42d3f24e9da7e9ca028ea160d1a1ca62a8fdd498a7294a4e244d94a883ad72751d9c4e4c193a3e5d54580a624e62a86d646caa2424d942d1f476ea43494a4f07aea633d0fe56851917072ed86244a3608c16cc4ca3885c24848b7aca8b294fc84a169fce5018fa2214d50d57609525196f29898a1ca53f41e2a23e89a168308b286b23ea7d019884a511c4a26b29874729b773fe56227294c66b4b)
(br 175 (k 8 15 0x22aa7aa2a4a033523688a93394f42dd5a2a4c780a72a3ca4b196f33cb75693e4f6722773d44e8f2128e67b2e2baee51d9733eae37e0e5f5155458e5956f2b0c7203672859622d676095a3fd534a56f1f0a2ce60295a7a9a82be03394f5358fa264051f8695d434654f44895a5da02a52725da0242dd545949750c33453957509bab6a9519431e125c93d6ca733523ea7947458e94353d1f2c3391138e9765854f9ca3ed12530d8a9670896c9226fadc8da9a9c99656b4448ac64fa3a56a9b0d14d5770a5a54dba94db2a6b3d10ab2d264341) (br 180 (k 8 16 0x12126a9fa7693d8d291be215823446cac2cb286c4aeab0b0490b7d06263154d60f4716346d21868c1625619e90d286e268a44a49a2306128697230545949296f9356cab486a6251652346424c5354862abb152909b23656132aea4c74a5d5215866a227318a90da2c748aab2909455b5a22b6c3390a6acaa94e5094a8ad564a3a294d244ad52898a72b1162c72f4bb146cf42c045390e8393b4d49fb1832c59b7e3e85a6a9da0c98a7e9ea7707a3894b44c52ae8389245a7e722954525494a6b0d5849aa844e62a94b452243444e1aa1ca53944460c7c4b8c36f96f2156859e37391be56c7c2168aa8cc6034b) (br 185 (k 8 15 0x4050d25290d444392a90a268b21ab72436726a94b0a5d5454d67a6892b4d509629475c5638691f809e495a0e4ad29458a1caea25dd6554d6eb3e4486a228aa264f642203473fd1195895a26a4a1a80a8f7715a80b0c9f94df451e5289a2a4fd158f9394564251d113fe568d23628cd92be5285a3ea115a42490c3484943492ce86a3f0142886a9280a14ca2ed631a33947447d279cc0521ba92b2ec5697668982bbc849ec250d4054a4f5212168fc050db29274e495a73092968fca5214368a22686977292ce83a3e28cd1b0ce432cbb86c862a5253d172b0a929ec74425458ea3f0123a89a3f0d182b0b0a44d615661b154866b41) (br 190 (k 8 14 0x10114556a8e80ca480a1294ce51525253672245399fa2b1f09fb1a8e21683a8e4fc55453151f9ca03312764fa860cb8598a72a4895295459e88351c91689855954556c84bbb062537760d6eb28cb2dcdf41e8e56565535477f853a0e5be0e232b2429890d4a5314054a42565429654a86c90136a94355740c4bd5e55ab08a986a62850ad909b295c2921345011b290a544869285ba907344b940531a28772b28e9726ccc44c68e46d3f5dca48da3e152d1b0ce44e51f68c862b41) (br 195 (k 8 15 0x58c61cad0112e8392b4a6a2314d133cc34590b54d29b387b5b89fa8683d446798683a2d672df726512b6392e839114ad29a8868a0351248c345901b387b5b9e46386ea392e838d13155725ccf29d074596554cff42ece8d2363fe568fa62a1242569b24255129321428a89b2853296d5755115aa4c8489a368fc353127aa4c250152a72405494849ca126ca42951094a95484ae25da02a5ba89e9a25d6932123f0143531b28d94e4a4c2450e1295a7263a3f014c4c1435219a8364892bcb9b0cd50d34431d0683a3a5dcc489acea5ca468c84838bd20eb9b0ce62b41) (br 200 (k 8 15 0x29a94a769a9974f66283d1c26d3d53e629dd8c3151641ea24c53550a7c90a869a8a351e52ad2629a8a1d163f011163654241d4fa887b5b8b731d477fcac94886d15815752208580d153d43552294b116252b1cbd2ec49e0ec30a15198e214a52cd52cf8496155d0d44d1b52d3547c6598663977318a93d5245494aa6b464252442a9b314f4952e5b24249118690b7c2dcbb90a3ad956965575754d490a6a52cf56108d0a5b244a129aab4b923e9ac35314558341) (br 160 (k 8 17 0x56c25212a456b642eccf44cc184b1a475b249ea215b0d254568e23ed2642851b252d13485513650a6516d52642526ba0db85535079e92144c5d95b2947e1a98895a8eb1cf5498490980a946167a4a8bccf458d2ba69bf499089cc6d2747e02236a3c851347e1a98d944855a28f21a48c780880ce44f51f5b56163c24d91a3214a8952a842c848fc06ca28f2115a5c942bb177092530152dd498a1a47ece4e4d942562405094a6ea4c53b4a50da5909436b253d0d90d1468a3a51c44e8eb8a7c6cc745baee622f259ec298a271d2f286a44a5a7c68aee5232d4d29f0d9085d5a3432970717568d8673151825c9766c99e24501254b92b56e2925ba14912bcbb109455464ab3c5ca3a84b654227b094e7524353da8a4335) (k 8 16 0x28b314853d4d5292c29ece4bb9872b0fa4a61a68a446cab445a7c4ec045dc4b30cb19593d9c90d345224e5755453580883d448b4f87d25483c34c534490a6b7120e98a7b3925268a448fa529ac04bb9872b107a89169fd290b5dca79459ea0f391be9ca0f472ee6189658cac5167ab69a29110d4f6a245a7c4592b4d6a29dc079a7918ea3a0e51ca399f5725ca741d16455212033128e9ca0329b392944ca3a73214c6768d1964ca368396e5c9a261898a6b4755d072dd4623e95b0dbe30cbd3455251c8729cb72e5b2a1))))))))))
(br 155
(br 70 (k 7 16 0x2449f598f6c12a4599365c85d48479628629752156962bb37c3a92218c7b24d76c70ad2e50b5d8e64993e6fb644a5115d952d122260c4b0cc571d47b27e5e27ea64451f45616cb15e46d66163075d55723d2f12b112b5865c8cd5d8af2149d244cd658cd2458a32ccd24c8d95a133154c65ebb6c9a2a1) (br 65 (k 8 20 0x2e6a9b3ebb13d8f86623eb3c6d4b258f61971fa991f32d1b1ec9509b8fac7561ed5321911163531ed764552948666b705d8968fcbd6e632ee23ec72ce5e871b254cb74bd969f0875b8bb1aea69307b5d936639662ee5e484932c4955bcec2731b2b55e2bd9654933609b30b15e9398a6cbfc3c90a4b8af4893a23c83a36af2ec8aa168fa36b3669524bcbd54c7b24cb76f90915e9113197acebb3358a11b1dd76548bb5b90746d5f151965dc45a237cb32dc588d666aedb2a1) (br 60 (k 8 17 0x21451d635562a1966f96f5584a025c98a455a2af11157a44137474055e4897a68a742f59649a026298627d0157b340ea4ac1cb737c85619a2a9086b2d6e32d4737d2b5892666b6486a165b8c5344cd8d9292a24c8f7150992f62a80a5331978c32b2d188aec314b9639b2314b95793e3049e8ca3ba3c909219ea9e3bb14a103dcbe2a99a629e93b90a4e48622d15d8c56f810a68add0b80a7254922c730460aec2dca92058e608dedf1fe60a16af4d8b1a72096b726c7b5dcbc48682bb8bb978bb2b8692732f43d7c4a51f5bd4c52d3da9b06978af2e4a12dc5bcbc962189ed4d2f3da7c455769cc2d9697) (br 55 (k 8 18 0x8f60a02629554a50163acc7b16e609526fa0268a6c2cc6398a5d18a688ce5e3449b314b3176423148f26cd62b50131c8ab4562bb05d8d156d8cb4a8339115306c65d4d951515c1d565e09b5da3f2f2545b9746b21ebe254b74fa16cb19a33497252bb2a42c4ad6596e548a95988dc55014a577ab2585559a4292e6c95242c4caaa3dcbc68936b75d8bb48c55011476690a4b9b2549225697680a7f291765e9a280c6ed20d66299abb37c5492266976c33b8912149d1a2a92548788a4ea1) (br 50 (k 7 16 0x10909f57a56809365696e629a28510e6192a5b9be629a29122a8497a68a744252f1acc38aaec8da8a9891f949290bbb0a9b091c62acd1666f9262949337d9a4bc6b33576d91be364af306244b11acad9da16c159891638c1cbc4bd6e4b15c979ed532728ac2d9627a97a42cb30442d2f65a1cb124d3e31c9f2bcd18082962a9496e3d93f2f49c5ba5e8da72319263d93f2112168982b10c14fa767f9ad7697) (br 45 (k 7 11 0x2c46b21c5693e2c46b5d9159ca03691211acb15d95a31cdf32cb39c8df8094449d215dae222ab6a8aacae67280d041765e24cd64a8c724d0f55095619725e96630cc56f856b2ca9196b724cb36c8cb22a8fa36b3669270d930e2a5988597b15446632f33576a1) (br 40 (k 7 13 0x3141b2b742d9659927551964a6aaad0aaade5e1cc6bafaa62be167f8ff59927390b73fc7b9789317539908d1588d6bb03d96e43a6cb324d8e579be68c04549b230cbd364c5335221bec32dc244d98aa1a88b2c88ace8e2c55a0778aa165ca4ec34465630ccd2f6023447b30c6ccc4411a261ac46b33576a1) (k 8 16 0x4ecff27a909ac4890ab1101296167fa1c6292a688cb568cb1ec934f92f1acb15d8c5215454567231cdf346036925e58a422d29ec8527b1921b88d10952c62aa2ae6721078da5293b1e034124e2ec3da16cb2cc6598a5d196339786598a59a7d3b42cff24cd65dc31d36398d63d9972f27cff42c93438c7344c525e5bb2cba95231d3aaea4e154ad542c4d14255e4b8af2b457ac4b7314d125d0a254ac96e4a98a68abd222024dabcad24cb12ccb92f4d14e897875438b737d2ac31bebd54823c9b2752b588b156b2c2c596b72cc936c8b727c6b2f4d130c659a2619ec529662d0bd8a9b24ecc44c5b25e89d68986b15d827c91659322aa9f245bf1540427c948e2918ac1c619965dcac659326f92280c7c256cb8a90a8fa030b20f2746d9aa1))))))))
(br 102 (k 6 13 0x3fc5151e7fcbc0af154051d42e8e47d0b4acce23d293fd0e4d5454764ecb08f8aa568091345652df176519662eca96781947d57eae41aecdf2a4af3b8a92f4af439314d64f1b) (br 108 (k 6 9 0x4a51d46ca316651adcad25243a3a58509475624a51b598a32c5354755acb2168da6a9894f0b789947615562a5151b8eaec8ea629a83a91a3297636d8423465b09262ab9) (k 8 19 0x3689242b0c42a9cad085c2596af186161a3ac68eaaacb57c542551561841cad23b2c8357a444550e4a946b3036c25152459623a7351adc42d5e972268a9152171f46d5e528a330c915694e58848b0ca3599155bb7caaa028ea1a1cd0d4a90d5362aa90b09d48396f15548af65ae44a5154c65ea695a131b49729391b2f25e6b212b128d96bb0a384889424f24b96954c6195aa349d2207984a2acb5d952bd061a16123c91d5562a1fea306aa6892b32b456b0c1a892b95496123cad21424aaa479fe8aa8d224b88695550e2a98cbc2e65ea186d2a4918d9092a55b1310aaaa6a3aa2aa35db3c2ed472552b1d545555522ab29176b8c6d3347e2a11394b53158e8b490a3cc5662d1)))))))))))
  · exact (br 135
(br 133
(k 7 13 0x2366acc42434d3566288a9d5b27ea2a3a9da424bc9928d6110e9fc6cc198afc5391e8484ccc5115f986abd0c236b9aa6bf24d7a50d1924e7e8b88baf58623c772fd536d8a7aecc329c6094f1749e07372229097e6da371f)
(br 143
(k 8 15 0x22d2681a8631abc304b92f68e5da7c2569350d5e6688318cbb1cd3f3b0c1206d52b5114955f231825c906458a940d2b22d2640c43c8c6fb5abe3d9766693ea7206898538fec993e9340d1350e8e13f6b4254f9d87b16237926a723e46cb063b18a64d50db9a26a18b14546350c7314cbb31676bf18256a4a8890344d7249487425474dcb55da365e85691e932ecb12d45dae4bd18d035791b15a92a228da0c5884c49d062328e9b8cc4314c6344d7edb)
(br 138
(k 8 16 0x484b5409074ad162430729c51cad3e4ac836db0c36e229d90a579574ecaf548af2a5324892a222db29ca92ed6a58afc8b92b48491c5d76484a145d135b828e569f484909171761b548cace988a744c5b94e8b116b11de422bcb12652a48d2f26297a8683cd4aac955250892cbc9313e5fb0ca748e564ad455e4b5aba61cec61cd61acb1610d632948cb3545788b65c1c774bc8190a4a2565632c65cd483996abcee1a24294c953b3552f8bb149ba261245d1c485a1a5e174715d4a79376b4bd964dc95a4f3b51d751476196a3fcbcbaa5238cd60e4dd430b153a872b252bcc1d136a93b2962eca19dcad3550e22bd)
(br 148
(br 137 (k 6 11 0xb716e932c4aeaec58afd1d2aab2a3a24e4ac294d4e52524d1b2fcbdaeb6c36d7f2b05ea2ccb9ca9a95a6ea59555369f21) (br 146 (k 6 13 0x176bf4bc29acd21d3e5fa5f3f14a2fd533519a978ff30d7e40cac2bd82619374acc3182a766a5f170b55fa2e8b08f1f5825299a509862fd2b5d92b3f89b4ad26db25e4597ec5) (br 131 (k 7 16 0x90adc4985b9654e508fabd162958a71bd4f15d15c3c8922cb551653962b790a5ec52b297b0490b3422ca724e8e3d8af9d893424735ba5ecb1625aa12146b720d4753afc17f2b4589d16a5751ca724c4bd3b214f8aa8faa72849f1463e96290a4c5897e97b157ac3) (k 8 15 0x11b4bca316e61a9a519aa8dd3c519aa53e9aa713fa78ee4db2c539766dafcae9966a95358cc397865aaf559c92f0cb5265f5d3546d94661ae665ce70a4e4d5b68a9b2e49986a7c5d491aa9cd76ca2cb2f5b4cb2cab6ce49fd5e3a186c11c4cb2d6d59a92f565494d53f186dba6cdc5798a33884aeccb2bcee3f860a36af8b8cb9b85d9dc46cd645d06af26d0e314cd32dfe11684a1d574dcc35f94d13e7fb2c9193e618aad2d59abb542f48b518c34dd9660ce4ae8b2a694245cc3aac454f2b1aa8da221319ad3c29e6aaea92cb25f5b4f897a7c8b958d54452f8b91146db719))))
(br 98 (br 173 (k 5 8 0x1165aadd2f26e959374b936538b6b066324d6f1722e84a4aff) (k 8 20 0xc308198735536329ca9c8b2f50949461a4ab4a76a6c3424cbb40cc39b8bba7c5c556924e4b945e625754353d5583a2648d355a517869352e53945e4a45e134725e819165ea129293b5361a207375cd678b8a197f3141d1326a53a468bc348bc948bc268f9721286a4a8b9072470d425253fc6ac5e8f8d1355353b4be3284a4a4ed254261a8b92543489227694268f830a2cdd55525314254f8b97a42517869034fcaac850d425253fca790717a3de45aa9e8197a84a4a23284ced4d868c38b865a929dc85091392e54990a12bd2d291a770d40d17a3dbc23665c8e1a30d4f4c66a9c8a2a92b6cad554361244d354acff4be4b51)) (br 93 (br 163 (k 6 13 0x15b12651a76486e6818a340d4f3712353d3c54a074308745cc353a0c928fa53b2c4f9b6bf1394bd239296a84a9f13) (k 8 19 0x51448676afab2a6a2297a2fb52128b853cae2286a748bac432e4a98a0624b5721cacacea5a9c6dade464c5394d450a9265c965e4ae761b72517a9ca07434c432d3992c4e3a17eab94f2b88d448496a9294e28a92d4c8f20d038b897a77314d49ac351d444445376da6a86c96a3a112b9d92550e2236d1397a2e29eb5a4a61d5d7719689adc89a5caf8b75197ea725e9dcdea3972ae97ace2752e53cb55b94e8b888aaf2b4ed3147453db688a5725262aca770da8e34bbb0eb3aae8886f9796e53a2e2fc4464b4f50c50ccb91986a9a768ec34919258ec4c61ca34389f53caea383125424a78e92597892d4d038b8a1c962248d1d4344ddb6a492f4fa1b25446a37923a2d5454267644e5e8b92f25f350a736cb798c8d131352964689c351d13932e6aa4c9495c46a36f2129da5e54d038ba2221281cbc89c753b446a365)) (k 7 16 0x1234dd2ba28a5a696b48d4f4acb5c6e6a665798ec3539236a2a46898c34ed239088da9f0d9aa7244c61c363a8b903484b3a43353fcb3ac26aaaf1748c21cbf53d86418bf54a4230e2f2526a81a4b4328628d43b3ab6194772fd970d146379964d4cb2bd26435867fa06354c38bcdc9ac1d4e485352b448ca35b95e45c9f61a9d3b47)))))))
(br 93
(br 139 (br 91 (k 6 11 0x11e4993b91a673726ca72431314e48c6354c9ba79334966e48d374b53389c34a5a5e4a626a794ea4a3286c24a7a2a99a1aa392d4854b4a539273474ce264354f11) (br 126 (k 8 17 0x478fedb242d533407e812cc7743b044ac6f57d8733aea23d753d83a91acd21cb144d821dcb14ad6753d136a9869f242589152532d19c86a75b62c4674cd9a61a5c8fa262269b9069196c5093c5c9b4610894ad4f8fac2a3a166714a5c96a548a53087c51e9e95936b08c6c627c446f294d8caa22565334a11d4b51425a99d15115509aa5296a55ba894a84b93565ac713e4996248c5340cb324db64bc874acb16a986af) (k 8 19 0x358ba47d2b439374ad1f97a26d525e89ab46d93e53b045e6b69995b5993f1cd5311548d1f4f22a91a6c486b652e528aace4a31c5e98e8324c73121564cd36e9e56a32b326b3348e3e07b4fa3e3f87b6395f4b174abafe8707b5398edb3344f91f63cbe5626ca125e339823da7c9494fada3c56e5a92a8e99a5e27114c48f92f36c8f2bc43a9d5aad846c7d5b23e5993689a7cc529d8221d2f0923aafa58840cbd6b21c8fb3c7c25c8f27d624d643191474fc4daa25aa4a6a90d6d5551e230318626d8e4f88fa5ca76a92f29d5a10e66a9d1360c2c334b144d3e3155e27caf2925c9528fa2a8f182711ee4a4ad35595470c1ad8f72d4ce230d))) (br 91 (k 7 15 0x25e9e4fc4c17b1150626ad92330e1a222a09371399a773f1461462bea7514cd1d51e1a2468ca5a94c2626ad8acc353944dfb3714a4257a6d95204f455425296ac72a44b90e6288125d3656af45097adb0ad334c1275552d5b60ea5aa8489354cd2958e295552d57b1189a6a90850a2296aa61dd3e54c4dfb2f) (br 99 (br 126 (k 8 20 0x13d1d4894549489f14e9e354cda0a4a36d4e6191f44d1142d6a44d0b27848511448729ca5249a94b9308a1354da2e4509726927a92d2450a25292a8accf5a12e5794a44acbf9792fa7a6e2d4a753e3e5b136448890e5494a54a5c9848fa2686a16a90f8a122292a168989eb522685a5286aa46d125a48d2949546363085ca45962579565495a885a254556529529132fd72284d5252a525685a6e89ad48fae6c62e428489b48b2bcab294972a4d5d0331ac1af2b2a7a94a1763e7844892a52e4a1113a5ad77a112aca52a5354b90d689a844ad2388a3e899592e62ab5d588fa256542d2916a4694a44973694545a9395297363cc91144d6516b1f42d15ba99c4952922539509aa24a668ea444aac6a25594a53952929223494e56a1372f1ad132fd735112550a826a9394a54b2d) (k 8 17 0x21c9f47440d3f4a56aa7c4d19454c3115508db1bc8727d5262c249ea2a6552f4d51599a3e29475554c225e8f93f63106674fd6a555152d61261889a332f2131f47c445493e2fca54ac529224697a42cb55cc7e22246a99b9ec43a468aa5e8c92f899474cd295dcdb28e8ccacaaa572f48d1f25e9189f21e3e8f8892f0a52d63f114acf7250a990a3a16a9b2cca714e3c9131f85881ad6321194a56b0b8992f4862a256c1aea871ac5494a5593e48d372f09f5ea3e81927138484f94e8113653a944d94e89a244256a91234538f2bd88b541be468ea3e3d93e439030bd2849b9790f238490927e328a89f54c870879792691c26265541bd094955389a069da3e31a4649a84d514e50b362248c7b21c9f4ee1acb)) (br 95 (k 7 15 0x60b6cad32d474ed0d0ab54c8788a823ba8e65c4d3725a3ba764b4774ec53c467f0b06094a96bf44bc45b6659521b70913e6dc465636d3b2a52185cbc27d825699636c21ca73988631a7c5694ab388859c45218c9118a93f4862627c2bc912c5b69da3c4894b1132e1a2cc53c44c12cf2f859114d52b2170d2cdfb1f) (k 8 16 0x17a6d93f093f44f612a092b61a630315648c932acdba38c132c472ac6a86b608d5305665052565d1ca395623ddd3e12646912239969fab8b340d411b6b3967090db558c1238d5378f69f3b8cb2b515152869b63b94759997093f5251111f4b332e1244d731ccb3928b35aa7d0e10e979fb250ef091252d6ae2aece1ccb343a7d1f1f0b1225aa388f624d1340d9648459a8227cb34361292c7d5e971394d5215953d81a3a8a9fa8c93f43448e13033f63f3707388a12355113f4ad32c6a982849c33f6069fa38f621c4f3355f55832ecea5a1d3d1033d9e4cd918b589ed53f51104f9d5456098a4fca5485aa8733488a4279858cd454b9286dbaaec59232251947c453940c5562228e48a5b4385ab5b6a7)))))
(br 98
(br 156
(k 8 17 0x57af4bf2dc8b12f9589528f2f91b1c8facc29f19c78e24393b4be5622c4a5354f448d1d16af16e4ab2d1f4be424fd191273b57c6f276a9aac55cbc6655d4d65292a3290add8e46d2f47ca794e0e6ba99a824a541bc973210aea7aa11a6528fc257b071294ce6e9594b3052f8f846afe5c8ee932ae306caa3d4c9b4cc31d2699a9c4a526a38934ecc64be66b72ae2f6caa3a66c383a4f1728e91a7e31c954fe5e8f97e958a3ade2e15348652b751c4253f5ecbc5e8a12f56f1783c4d3121289a329fa4e51c9348e3e23e97cd5474ee0e23e51c8d4e4c51320e6a9831f24260a9c25daab330d7913583a63474ce2f03)
(br 149
(k 8 16 0xd532d1548d3b22a5ea8a9ea4b2f49c8d8d54bd1b84c5c608d560d434f52f494cb84b1c17b2f51982bf25e8ba4f130a0a4a8757d3f47e8e97a7614e6f13d2f6193b45c8494e2ce938b86f5cd3761af44be1253a2e951474ecde8b99b45cb6b9a2d5e4bc518e645cec2bd165e96a5894e40b0d7e19a89c5c49a865fced2f63c1c919962425aabd3d4d50944e5e8fa0e9394f0314e588a75ea82232aaa7a96c2446e127740c4a8eeb5237175055e92845d5e5294ed514e4db04539365e942cb14e50d5e4da97076389b2bca52c4a32f57e2745793acb28cc124a8ca3e8b92c8fa668ba4566ff)
(br 163
(br 65
(k 6 10 0x10d3fc5794e859252ccc729dfed51fe6aa2f1b2128b8a763a5e22f094355e5fb0440dfea31fe4ba1acb)
(br 72 (k 6 16 0x2132514e5fa26a3090a6a710d4496254d4955e2bcb54289aabcff25d4628d4e30c8528d7f0710747d5e14cc724d4e51822d5e4ec1ca761b548f88983a26819fecb) (br 44 (k 7 15 0x26b074bd1b32c83a5e65a14b71454f52daca6aa0af284a527126a9ea5296d3445d1331d7234912a4a527fa1259c942cd5e45946d514e5192ac11135b9962ab214b529428c730c63a9ccb21a7fa8e4a254b7284b128daa2558275) (br 37 (k 7 14 0x29c4ba0624aaf3fd5f49946539034bd870712e2f94f1f1471321acb182bf1122c292a5e5bb1cbd2268dc5e129a845c845ccd461a6689c5e0e31d177f8859e463a2f6b146a544e1a41ccb3fc89a5e65b1e0667) (br 30 (k 6 12 0x86a26859fe81a8c86a065e98ea70da5ea8444a54a510d8fa6697a4e24a8dc362e899214353545e0e2fc8745d0731e16196c745dfe196a731c8babe0667) (br 23 (k 7 15 0x5fc7d2f49ca726e8fc5c86997130af9083cc85095e852d053586a2f0722e8398f0b27e63a2eff226a1946978a78399703236b994e29892a9e9ea182555e5094a9325c86a06a316ea725e94b0e0e46c60c2cff5fa3e28cbf8983cc359675) (br 16 (k 7 15 0xff5ccee9ecdd4f16f43116439034b89540d4e4a54656c531a52f40d87070c71f14713252cb0bd254f2948d2bf24292917434148a2309835d0f260dc61248460c247243509ac892126922fc5f90b491e4d229c8b14e37b0cb331cb75c890a2f072cd134265267) (br 9 (k 8 17 0x59a6e8fa2665d3c81cf5611aa609466596e77224559962f55f0721244afc2ac97b0e0e29d73a78a330d7e18d038f88d9470d42d0359903659072fe27a9103435178492f3fd7240d1245d2f3fcf38d081a2712b490daca925a4d24bd1557559545494b52584857c1cff5cdc48aa2e59a268594945e12254852249381d547f92555d4e2de8614c8b28c81a9c348a681a5ec383863a4e3e28e2640cff6590d3fd7e75) (k 8 19 0x4956635a8665a3e8994c84cf465a6f610933fe6e2bd668f99677224559462ad4e40d864350365c1c584898396e60946bf29e55d1b3553d495675990b3fd7e4952f46c8540c638f8c72dcbf898ff44d0365857c8490a6abd1830d45c84c0e0fa929214e8b8fe57c1cff5c8ff4483563f3b505334bd2d4961222683c5d213ce344852583a4e8aa2e59a264c606859030ef17526135524224289c4ad2436b2a49495a47934857c1cff5c91347d2f4b52584dc4236979fe779ba9e2de8622c2555e50a4c9740c90a4a86a06a325292a9cad8d281a5ec383863a4c638f8a541c9728e2624b0747d0b44cff5f907494a4c359675)))))))))
(br 170
(br 65 (k 4 8 0x92bfd174551322f0930d0b) (br 162 (k 0 0 0x0) (br 51 (k 5 10 0x31cbd41d2120f1740d1320f0b12a8bc2442d2f45e429aa2a9289545e1291) (k 8 20 0x1793c913214d45e90abec552512b0917a8b8bca3eb4a8263d7347e53214d4bca5325839294f521899218192f35507858c740c95849d490a9234a2a92a122530725e8fc8483c5d132430318e3ba064ac2483c2cea1317a8ba0689a162ba2c642a8ca4696255983a121a5494252221089526422f4895f62a92a12057ca53d47e429aa4b0744c90c0d0b12b093a8bc5ea2e25244a3f214d52583a268190785895849210695ec5525425223d17990a2ac4a4a4d51234a9284897c7c94a6a97c84485354955752e0f172431342c4ac2465c0cea4b21645e529a84492a8fc1d03909174a6124bca752d0944c8b28d2192890a829aa7b592b31549469225491aa92c252259))))
(br 72 (br 191 (k 6 13 0x31d3f83a073b21cc32072f18e8fc2d2318e59a06ff0a520c9b2d58e53967172c251a0e41f1241d0a465214369a484a32ce4a1168bc5525485ab71) (br 198 (k 6 13 0x41c59a2e90c954d232349128522a92a42d512f54d3b42da1564a524e0e48d0b8f88cb1cb340dfe12f83a3eaf29cc32ce2f63) (br 205 (k 6 16 0x31ca728c29c9728dfe63a2eb330c8ba0686abc97afc8ca2a8ba1aa093d90a9a4864b0709ed860e519616592f42890c1e9a41d2148d1747d156246922513435494264a242af30dab71) (k 8 17 0x32d4d2147fa8caca12509354f6c2c490a46521a6c1c45e0ee4b32c48d244a2686a9284c9447d3545e2a89a4a90b545791f3fd134264a2cc8530caf8d8af29cc36a863a060fa8d599625ebfd961665ebfd1342d2f5193d4550d5049ec854d0da40a4286a132583d8c22c93529364296a28649c1d0324aff5788f4954e518af29d9613b2061a5ea070714f176187f986cb28d664bcff4d57e2b284942b0b13071ec4860f4d14d83a14434ffa6b1210907436c242b2c8394e5f9fea30d244a2686a9284c944d5178aa2692a42d5b8a4fb71092158983869226c2464591a48944d0d5250992921495136a85997a81bfcbf31c6397a90a072f25f3f237172824f642224694650992c1ec7a9)))) (k 5 9 0x85afccb4bcaf21ac707132ca35997a63a06ff1fe3555e61a4a97a3717))))))
(br 138
(br 142
(k 6 13 0x97a3eaada58950d794f40fe3a98f2f9591b9b8d519629dab2b36e3e4bd2b46d4147d558bc24b14c449d3d6aaaaa193e88c2d13)
(br 149
(k 8 20 0x61973174dd2f49c0d21c8a2af544595a91a509324496732c2f20c9f5492f5cb1c429478f99694afc5a972378f66d94f618b930cdb8ba5e34ccb8f9571ed1b0b55e98665cbc5aa2f1f579554846ad658916690a5eb9172992245a94297ca58e29c8122491252b4a549917294ad57f110bd578afa396a599869b8d546e2e355174dd4e0f65ec452f25ecb3558e32cbd264b55fc249793e93c4c9aac2a19469291f91a2e8dc3413d4ce229f4d6a635494b2cd34d465a4e8e17a6998e5fc246393ab54965e2f4b12d4b9162bf306a9a8649b1e761094a57a8324c63126d32e454a9634e5ec78b84597aaf31d5f2b29ea429f18757d3e63cbc539325c91258afd8707)
(br 79
(br 163 (k 7 13 0x1b6ff45c65935889174d5fa84c7c1faa0da5098fa5e93cf48f95336d357fa2f3128299a2f0d1670b23e84a4286a5285c4c9487d17b5590a2e2d4bd2fcb99a9175093549521868b92fd6317f7324e3f07) (br 177 (k 6 11 0x10b2c65e9490b52d2f444af90a1b0712d4a57a6da6aff0fd32d3b5d52f5ad119a865cee1b1f17a538bd29c932cd315b9722bf0753cb34c50d619a717) (br 184 (k 7 13 0x2c46b24c5b9a9531cca317a9aa42c397a164d5211527931ea7a2d0999c1c27ac754cdb97c4c4867644e5ea08fd4466a4961a6dc7ca9946699072ce664ccb39aa5a2ce329286b21c26666adcd63e6dbfc31cb12dcc383a1a4864b17) (br 154 (k 0 0 0x0) (br 198 (k 7 16 0x47c8fa7699aaea5a8b6753cb32f44bd257fa264ce0f5325e99a2652d3383d7497a7694a1688c848fa4e89a170d14f639666998717142449324896231d0d2c52a4350a262855488ba2d99424af30d6a2167110e854457b55) (br 205 (k 6 12 0x23edb2ccbd2168993383d748391692c8483a5e89d4c85c348fa0e61c5c4ce0e98a2634c9344c9ea275363899c1d0b3feba5991347db65050b444874f64249d0b868a72dcb34c4d330e2f55) (br 212 (k 7 13 0x496764f666ff53c6dc4d210bdde4a163ace90c1c6d97a44643272431f23e89a170d24a8fc5c98a6642682276769e86de149518f5d18e61c5d212830d3a9074bd254453dd693b4c53dbe84a952c736c61c5c4ac36ca3fd1f45d1342c8ba4294c1c89a172f4457b55) (k 8 18 0x24d33297132164bd338394f89d74b320e97a16899675312f7fa2693a3edb1671f60e8f92597c848fa2685c3453d8e5992547da620e98cbd87171172275d12b0d486fa2e4b12742a2ae97a1442924449c5894452522985109509335d254b924a89a3edb09521d8e61c5ca0c35213a88522295614a92830db2899a3e90a530728c8f9297fb2c7f96289a172f25296a7b115ed54266c744ece567324f70aa79665e90b44c99c1eba47d2f9092742e1a514a7cee2e16e49a224cd13aeb1cb325e89a3edb0b730e0e92a631721692a232128285c36abc51a699a1649a2647db65997a42d1326707ae897bfd131865ec1ea641d1f29d259092744d0b868639870747e2e1325aa54b9057c1d314f6a6bd2a489e3d7b25f852cc4260e92a6224e267f9675d2268fb6c85a2243a7b212170d23e242c72dcc383c5eabb7))))))))
(br 72
(br 177 (k 5 9 0x2430715247caf3f50758afc90a1a59b2cd50ea2bd261f4591a4795a562bd) (br 163 (k 6 12 0x355162f4d53f55e32cd58daa412afd589aa5a9173c93222c97abd535910d65a2242912225136a8a122492ac8a3355524347120533690855e98e1e5ab09) (br 191 (k 5 9 0x4bca731c59d8e86a430717a6dbfc6dc7d170a1639623fd96618bc8fa79624695a451aa57b55) (br 198 (k 5 10 0xaf21b1f13d5050b6391190a1b071195052d6397a6dbfc92a1b17196485861a4792a57b55) (k 8 18 0x10d4845a93254b1c7fb2c90b0c5e47d3cb12349074bd65b4952bd08588745a12b51592c8d2b4a8484aa58e589664345794ec72cd96243076184494ea915e65a0e7eac57e0b3592f279624695a4436c2acb22bcc257b7126a5664296a4a15e4ea5a3cd65694667a16b7942569a0857966a92c49d2d4c332c1f4f2c4952b48d2bdaaf1444e5e53911638bd2fe3e216c7434a0c8535838bca1643966c736cbd7f92516a58b562e3fd11152c7242c324286b2c1f4f2c48d215f07b4952bdaaedc22caf594b3549624e96a3fd96485861523cc1ccb4457a2466dc7c2a4a163cbc9daa685ab2979218893b21cc34be6b070b32d66a6d98e6a9095ebfc9298e6ac5ee3a912336e3e47d1342d8e31e5e26e85b1d212b30d18735838b3354bd36c268dbb5b1dfe30e2e4bcff36d11152c71fecb22ec30b49a4798399688af6ab9b)))))
(br 163
(br 51 (k 7 20 0x109565290a12aca72fcb52e6ba2d52a2dd7a25e55d9f3247cbd4450bc79233fd1342f0a47d3d4dd0b44ee2c718e93acc2fcb730d624e9725e9434c51347f32c78a32dcfdc28b344ebadb23e91a26274b983a172116641cfd5c92741cff446d294cd4838fe91a4e2c4955f89ac1d1b2dd7a44cb742cbd639970d2623551b2ce6e2f4d58f85794ebd274d52d457b0e0f17) (br 44 (k 7 17 0x2d49ea6a8690d5756d55535ccb42c8955909555b662496a2a91114850a518e2b924241e1a6da2f59227291b68ba1b0917e5a911254fd264b1354b5ac8d2354f2448d53f511948bf25ec75c8bd2d61275) (br 37 (k 6 12 0x27b3756c53dcc4454f4f50c8b8bd2c52a2e6429aa1b0747d1317a29d72bf17a4ca1a2658e44b2c4d50d8390b5f9b697a4e2ce59a533536dfe2d4db30cb38b8853551112653dac53d5d2f32d8e83) (br 30 (k 6 13 0x434224eeb9a7b3714f4f1ff4322e869725aa422e4a15e9ab071ab1f0bd5ba0f1321acb16a589324aafc45dfe30d4e4d55e264a728d7e444fd132d532d8e83) (br 23 (k 7 17 0xff07186918b38babd271668b9b665bfc83a469395e7fa9c2e512358cb4994ec70fe4494e58afc2553122471285321425abf471444d5214d4a62869429917a5f8e449226d245c98a66b222e90a869ac1cfd44d254c65231cd3354bd8491b42d1123f074bd7275) (br 16 (k 6 15 0x6598655c1c5c95665bfc588b349abc6d9a661a9cbf14e3599697b1c1869d2d4d21a712588a10c8a11c8b124ab2564f212a9aa4a86ea531285322dc9928d2f5c8b5264a11c61275) (br 9 (k 7 11 0x19655c1d27166519b655996ff11249abc599325c9b669986a711258afc538d665926c716e28ca736cc4a22b75e917485aa132b5254bd2e4b76393726a8ba43074bd862f50d658792c495224992d451ae57e75) (k 8 16 0x5a52921a89a7a92d8442e4432d525e96b310614cae486a0ea120e8bace2e63e50a2449d665092145cdb8f91742e624864a28ccb868c7898bd2436745ca117b0d83ea425e99a4689d9d8e2e4952c64228db62231f2cd4f46d074c62e17250a145d196bd2546586e34265fa88a5e838e25199612a9928c711690d45eca2e9074bccb4457b551250da40b54a3215521c811ac8f2356124c9254d53db091245d0d50dc42cea7a4b1736d135b85d2147107183ae7890a32d4af8394e8fc457a29c2f69e5785337a5f0761861a6317485aa132b5254bd132b9226b763888ab23caf45eb1d0d658792c49522499132b513251ae57e75))))))))
(br 170 (br 51 (k 6 10 0x20ec3242bf099a4d2f5ab1ccb05914e691e60e1e54665af45c81d254bd2e58e2f497a275d6d8b930c8396e98af62e2523496ebd2e49d9088fa668ba4f3b22f4142e1a75) (br 44 (k 6 11 0x5c96a589142850a5896b651295896a5d1298399688af45195e5083caf52a449322827e9335922529588db4a55945cbd5a92f495115ca1275) (br 37 (k 6 13 0xb8b6d5d2fa2ec850d1871720e88996bd0bf2deba61ae218899574b90d2428758e4a8b531cb90c463a562e42c5cc5e1a2c6420ba3890a5b9972910a659a4b94457a75) (br 30 (k 6 12 0x6da1a909145d21b650f234972bd1b614245074b9638c74a883a63291a4b944d0b4457a4b5254ed411fb0b868b92549d2c64275) (br 23 (k 7 11 0x18e619977d12145cde889fe30db64509336c9586d9486a425d0a983a5e658b988af40e9726d85cb1c8b0c6ba4a822b1c3118e8fa62958b8c332cc72fcb12e61a90839284b110a2e9e4388f2492eac49b6692e57a75) (br 16 (k 6 14 0x1525a97aa71865e996930c2b11969d1726d8848923e9325cb1c31ae92a575850c4958b91742d41868b9254b1908b106479124c49b6692e57a75) (k 8 16 0x31c3122c9518e5c9871728285c35210cb94af2ac8f25ca22bd2e2172c722c31ae92a31cdb0c4958b94186849ae4952c6420e4492c4a1092790e242b126d9a4b95eedc31c8bae862575710c70a4a8c736c312562e42e1a2e4952c64231288ca5591e4b95e80e972c722c9517261c5c3c97285a22bd1632122e85c3737d31b631c8b0c6ba4a8c70c4958b8a797f3b5050b868b1908b1285111e4692e57b7f1b690a1a2fd2a20eb720e8fc457a43597631261532fae92549d1347db60bb2f36c9ec450b9089d9b71f4852d4cd1349d0b8691141cc30795a4692a60e86a62bd8ba0c47cff45efa2e4b530ccb31c8a45d0db2917435212e865ac57a0c496a26575b631d16b89149523e96a4e89a170d18f171632116a1c942588853c8712c479248855d58936cd25caf4ea13))))))) (k 6 11 0x5fc7ca714f9a853a9f3559a868ca4a2fcbd29db6ff2369490b24cc39090b86c1c21a98abd7a5c94f26c8729cb3699b641d4f4bd8717)))))))
(br 133
(br 142
(k 7 15 0x4355302563244a133d486229697a9dcfc599828da7a434db2fe6f27157434d315adb1676b608d32f50d556226a92e2869da7b115fc7c2c9128c9364f5511298ca7a89d5c47e7a449376b6a8d54f44f5aa6dcdc86c9ec2252855149ba7e93b569a1d48fb54672147b27a46a3c99a194344d3d0d59ead296c649fa96a8a464667b1f49e22c721a89ac211959a9c9b22690b1cc36aa3717)
(br 86
(k 8 19 0x29a7e9ab314852d1fb374445e9aa484a92f5a6478b927c933048f34d1b6d9664bc7d2f11944d316da4212d9eac6aaa8698d9c90a62872428ca62a79f898d9ca4a429729e9e4853b4c513a38a48fe58acca72a488af429e5a98a22db12d555415151627f43444d353c863e10ab991b5ea3f311b6a9a925997b2d485119382e5b65ecb49fc2496a3e59c666ebf07ea5e6ac9d1b48e62266a0d258928299ae4992265a25a9eaaa81c7d238492d47c998884fd165a94edb2863faae4fa22609726ac0cb8ace32ff17a6693e459261fa9f5991e6d9863f4db53c5c292c3354bf33429d7e6a99b1f02ed14a55357254af6424c85cc84bd8888fae72145e3307)
(br 79
(br 131 (k 8 16 0x2f449cfd0de21d2f2d957299fa2e868b933642c312949d139f92786a4210b47295294450d5e8c1a0e3ebf127546527ea1a336420d62198c35c4cc30c6899867523e9091e4da4ca7b189ee1d7522c97a3e90a9763db92948490a5e99c4490c3519d491330c1bcd6c3ae6afa964d92e5f89353d8f364f48b6657554431a266192123c9b4994f63c685e952609ac359cc8fa429305b2ae5ec3bf91147d454654145d0d486e2c7) (k 8 16 0x47d2d4641cd03639a661a3c8b92d43469957638f9fe9388fcf52d5165e4f49ed940f61a8551449e1a9ea1296ea6c249cffa6897c5cbf3fc86c7f1a4c4bf4f5134251f4b49ea275723e89cbe8e4f50db8b0444cc15fa8c89a8e0ce47cfd7ea793d44cc79781677f9fa66a3a9d131332d62653b1caad264e465fe0752f5823da9d092128b2926da7eb517a2ccbd69d549ea776d0a3d2d571ee7b6514f5ae7e9dc363f110cd2e4c12fd47939fe2fe5e2fd8e8b9310a71d4b15f9672745cc786898a5ac745e2615566accb922421aa760942529563b966d314e5a8498e669a9cb59eb1c459323596a53afe3efd))
(br 163
(br 65
(k 6 10 0x4353d1327e9aa699b71f29290a228d9113f63e4b5112f52197afc60a37170bd2e642549fa485114ed1f86a2f071fa93a2283a62ff)
(br 58 (k 6 12 0x1113fe7a86a6ea722e30e1a88a6e979ff4f50c22d8e4b8be1fa4c86b609236aa86c7539b71f0b52e4c1639471314a5c9623f49934cc35390d51982bf0bf28cc324c3caf4b990a222fe1b07) (br 44 (k 6 13 0x17a85194b110a7ea545e962d52d498a4210abd10ac1284b12d6922c4d22c4d528ca144832c352d4453220ea7304a32cc59b5459a844a9aab12d6b247c8dcf51345e1267) (br 37 (k 6 12 0xd329c51afcb530c47daa4297e4ca5ec72cc8f8b1294b52cca314634af57e30cfd3051b8b860a7b1f23e97cdd1327e37accbf639fe17e61c850d45e0e67) (br 30 (k 6 15 0x8f91f57ee6b08c12567a44b1d274bc7e9828dc5c598be35912871a65e94ebf0bd40d498fa6eff17a8bc1c1c4a3264b15f8b32fdfe8b8d5539113558e91) (br 23 (k 6 13 0x5a9624c946bf3fd1716aa70a76a90a4cb1cb30771ac88932b34dd434bc896394f59d3f31d3750d4e7f8a7838a315661966519fc93a9c892427eac57e67) (br 16 (k 6 11 0x107186a72aacaaeab2a7a4a96a58afcc718699a9e8b890a94a12c6f22c49dc4863c35314c8b1a49490e44d4f49d348a72fe1267) (br 9 (k 7 20 0x4fc2558e6d96231926598de558ef1f2e68fa7f271263ba37174bc8725ca1a6eff22e86c1c5294642499538a3448bd58afc5a9aa41d7a45d2f4dcb3618872d48b2cca31353d29c4c984892c57e16a853552f2658e91) (k 7 15 0x9ed3d3f1a66dc7c93aba978b39f92f305b69097abf0a12fcc6a94b57e85390e7914a509868942896c4532212b5c7d3744daa17ea72f4b52ad8297b1c4b9867eaae262a721d1360a371714940cdb8fa629bbfc484795e91f86a2f07086a5a88a1454bf496a229928d7e8b85f98666c851119b0d839077f890a5ad52152f2658e91)))))))))
(br 72 (br 177 (k 5 11 0x10723c993554e55b1c48d2f50509639aab520ebd12183a2ec312d7e9468d9414f4fd4860ebf) (k 8 19 0xb12f45095285154a49fa334c72f67ab2a548ca929e9faa0a12b51119ea128ba5a90b543545899a619265ec1d134f6426c57555d6153543264a38684ec8493d353d8890d57521225892f5499691184d5425a7eaaedb5897a5950a2a87ecf5654a8fd505095a854b1cb12d4c36a864d673360e89a7b212d6d8aeaaba86a693251c3490a7b1131244a932d426abb717a284a9428aa4f5654a9095a92d6a89e9466aa5f214b490a5b0d25a4cc4509aaea45e965428aa4f5654a88ccf5413f5095a93d5350945d2d485aa27e9ea9a6a94697c84a69470d24297a7b112932d426ab9b165428fd695654a8fd5049d4256a2d4c36a8548f321133114352d426ab8d17a15365428aa3f53d5952a3f5414256a2233d4252d535216a851a9b0d23f11152ccab2a4949b9abb212932d426ab7f)) (br 170 (br 51 (k 6 13 0xbf4bd1721a8bc1ca4a06ff1a64d94e4446aa8688a0e3ba9d8e6696214a4cb1c9729ca35a886c1d8620ea528cb12d4248f234af57e75) (br 44 (k 5 9 0x8892197afc98bfd1721a90a2f070955399a36d6a5f8a336c953556241d115e851c457275) (br 37 (k 6 11 0x172d30bd83b0c5090a66932424995a97a41d2f52972c70b588a86979fa51afc5fa5e40dfe8b8bd45e0e83) (k 8 18 0x614a99a1a4712656a29d42222a74bd4a1a4795e8995cb1ca30c7539465e972d314e83b0c4ca1a2e4992d57f888bd434c725499838b17eafc8f93d2871f0776dcbd7e17266b6cbd40dfe8b85f9aaa9222bd2670d45e0e831a64d94e132a74bca56399a31ca728d6a5897241d431b6a76185a9331117a869126392a4cc1cfd5f855bfc8f9fea71fe8f8bd83afd06132221c832249214352d445894c44aca4f22849d2d4d24c9115c8a3848ff45c29d7a5a99b07242549666d91128e1abf41884978bd2c4ab354cd2d4c383a2e2fd4e41dfe2f4a528ccd0994258e53946b52c410ec7529b65896a093292c4791a57abf25eabae483b0cea2f0a7294bd2e58e41d86254a712a86a8c995f84f60ebf45c42932519aaa717a81bfd063d)))) (k 5 7 0x48490a1a81c7c6da06ff2424457a4ed1f86c1c6994e4798717)))))))
(br 143
(br 78
(k 8 18 0x2b48f1faa0a664c88cc0c4aa5e58caca94855a2a49527d5e445033f47d2650912aff13f3b18c9359b2cdb1fe2bca129ca9266b113e29dfeb365b545986b112991570922d3e32ca924cab4384ca1245a7cad47858a7c8f36c878b8ab34c8f8383d8ea9513e3dcf4ab1568753b0434cab608c1265622528cb047150c2354ecb46d6656b342556627cb3578506124ca5298a6a9f6dad420689a5a86b6d3e53a0e14eaaa0c53d1cad4ada6b9)
(br 88
(k 8 17 0x1474bd3b059a9c7b6993e4b4d534d5f17236ca89cb6d2ba29359e849cb99aacc55692bd18fa0a9e53a66db2672b17f9c973179684bd3e9ca56c123c9ab2e524e4a7a669f2672b13353cb99aacca90ad5994e57c5dfaff47422d0613215d17474bd9626b231ec9f2ad4e244a714f475995723cb929db62ce2e2cc56a3c931969f196a736cab12d4d5966a96a5c98255bf5fe474fd4b4a0a9e2548b1ed4ecb36cd51aa6dad453af4b957855af4a72e52f0306dc75214f9fa5fc4c5794e2333519495ab8c12e4cd2fd217e8a0a574724d3b48d9636d7f51d414ae370d22e27c9dcfc5aa832b05395f6369c5e522aa9c8d345c32eaa457ee3c3f52fb5a2ea0a1e6a4d5038c8ab4ac5599657a9f3b14f9ad1ca2d0469c5e1a0d59aa52ab2d62f4bf32cd5a084a9aaaba7d1c555453f4de3ea672f45e4307)
(br 83
(br 145 (k 7 15 0x1965495a23ac72acad6a9a621237c7582295295e96a9512b888c77fa073d19660a6a5e96363c5b9592b1e9772c85ea3577a39064893d1bcd32f63a792ee8ea8246b344962281a12db0a91dc952ad826d895b0481ab4bd658ab36d9a87) (br 109 (k 6 13 0x1314245e91a3f92a57893254815a9421a7554750a47933112827f85324cb334e8e94a2e8e955476222d4c784c94a1a66499725e85c90230a2caf244b5334bd888b92d606ad) (br 127 (k 8 17 0x2f2c78b6c732c1335528698bf454cd58e266a1b1daa569662cd2b40cc3cd5960f6c15a9554d57a9518e2f2c72b5aa5997a5a9733d05091b5912d8b8aad8e574b107674f58e598c72cd3d5c860c0d352a596304854449ac1d7a79093608c15995615b652351127cd52cd7a17b030ad819ccb324d968701cd033387ea18a6fd41ca0a658e2069f2b59613ecb30566cd2c641a86548cb4d57a16cb1cd58e1fb7350d3358e5658ecebf) (br 139 (k 7 14 0x107444a592ac1182b52e4d511a1829fde58f12681d8d37a5aea4a44652681a674b126399129bdd52a4d51128b3915325354fd40e4227c4adfa88a4d3340d9ac713e5c90221d592ce45a54cd609192e4c747865234a52546b2e532255216aacc27c4fd2c49d9cf21fa86a7c6f2b4af2cd2a24c851faad22c9541d0d2cd9a3f466c1c5335642d3) (br 163 (k 8 19 0xcd916c3b2c83a0c0cc198be2d9076b889a781a12b3196c19fad304ad253513e5b0ce299972118265932b34ae221dd2b869392b4fd819571e61234ccb83a4c18233599a6418d341ccb21a81c8479206cd498933354320c4ca1a60aced65f8fcab85669a0e16d214dd2613f1142566a192c4345355ccb41d2641da652ccb4ad0d599573f4cb41e06a195c24cd34a9113f50940e7a2e64234cb32d59a5f9bc24d4320d824c8bd5a9aa1170350d9609560c45091830318299212d55984ca0ccb5fa1c69907434b3668fd2b4d59083e912c13f4d5244cd2b50e21d2118f4358d7eab) (k 7 12 0x4d46581948526398c12d4915984f48a90ccd7e5e53369c442433358c93266d32ce224ae52fd252a090f091414d5270717a9f8d56255990a1a21c271bc90a1b5fc19392444490298a7c83b566a2430743509a08833f5194265210f3528692c35034263a3f5034a51d426eeab))))))
(br 73
(br 87 (k 7 18 0x2cc8f2a454a6436c874289e9644593f493a8759a86108f2cdb7171bcaa27d1d2eaab91e83a370913f792aeb6dac8b2652ac127a4a895439b6b527a45c6f22cf2908b317d0d40db6b925c2229529491234a984a4a31cb34c95a27cb321d6ad51172658ed3046c1c9a91b118b90da08872b5371222529560ace122cd6abd) (k 8 16 0x6a97a871fc41a3d662ccb52e4bd6d88346c7b25c54a3da6256b32b4bd2a48f65bfc1bcb5609725e9aa45c774790922c7d65890af44a916c1335a612a5a95245b04ad2e4d36da7c206873fd7a5c8876089ea5cc123da64f85e95256a7c9721d97071aa3347b4f64a6583ab052532c4ab56124f52b36e3a197098c9258b91732e2608d448ee32c94cb8683aaa24f6d6c128e9a9fe91ad6d5819171ab475c48bd548bce4750fa5aa7a9f0cd2ce2e90cadfa1aab30d52349159912a527c495664490ac124a84916ab0c12156b1ed16b908f1ad136a8ae4663a23d3e16cf6b50b32ae3a348f699888b90a9358bb4b16a52952952969db06b5871afcf4ab15255c860ec7))
(br 90
(k 0 0 0x0)
(br 58
(k 7 15 0x182832958e3b9b69f21c8f1424197a27cbd5c982af04aa8441174873055e5689f48cad5eb2c2b47b5e99a65a5c4c8f68990e6dafc13e43932ad5f8bf6d84bab5966a8459b69f13e4a8fabf265822647d6389512346d3222e954390646837a0d3ec15787727c4c8fabf2b4cd5285791e99234ad18e41a94608f2819031a58e57a7d7231d4289)
(br 53
(k 7 13 0x89b2caf2cc31cbf998c72e6068986f69cbc2cccb25d072fd0e40d7344cb34fd1c40d8e28303658c74d5a659bfc4ce2244e4a2fe5e2be36db15217b035795a6d8af264ad22da65c99a13e6d99d671710922d414951757c8c9fa429a8469024faa457916a5638af22c8ea6420c5557a7c579a6ad6081f53ec75c99a18e1f5b6a51524b95e56a1c5494a8121a990ad2049718e66b98a541a7d7e89)
(br 48
(k 7 15 0x1ec832ac204995f95e4b996ad15ad533436cd348a56569aa66a945594ab908b23cff609226a841b055e27248aad7e1aa9123445a54cb5e92e31cbf3fcdb23cab25c8d2456625c41a652b5c8ab22cb35547b17e6697a59a4459cad4a16695bfd1727a3da42af25e95afd5a7f)
(br 43 (k 8 19 0x28a869458ed9c19a377d17c8eb34a2a92a58adaac945e94a148822a51d3295a5c8914749f2e4ad1291d27cb920cad08d948b0a0ce68a24e88d1d4b92a1a2fcadaaa3a11152d543365f4528246a4e88c94d54771a5150d2ab25474c2a1a8e941929594768b8dda92d4c55525a869fa6ad656928aaaa1a5564a8ede74219c831525ea451d22eadb29346084b95f474e49f474adbc87723ccb2ff1e27c832b4b6438ff2acdb598ad9bd4454448924cd37916a095159e4a10659aa22f9169551555496133d166548ab418cb4647741d3e42513aa8bf25ea9336568eca4549320835491a4a93233b1cff23c36c4f21d569f6094a5688f40cd3578ab20c57a7d2b31d7227cab25caf244951064a8ce20d3e57b044fa5637ae46da121bab42961a995f99a2a4cd08d54b04992bc90ab59689) (br 38 (k 7 12 0x40906488ad2455652952bf17e6aa1ccb1565f9a65c996af122418ab22e8e4ac91b9902c70d530566699964bd2136c87578af32d3749d1e2bcd38b8af21ccb83897cc42cccf4708b559322aa0c468f69111a97cac5795659c758e28288a3aab1ec69a272f21288b6d7e7f) (br 33 (k 8 18 0x41ccb0ad92cbc86d047b47489b545c9426a99a5e8815288f328993055a27d1d22e559ff73167474c51b132ad12d942bcad2953223569548af508bf5c85796667554838ee9f1672b2571d28e55a46ad12859a7cbf2bca521c8395ea123c735105fa4f4f3796527d1d45907a09495e4792e51d4e64a1fe4fa5497d1454d552584cf444cce3fcab36d0629698ae6832ccd344d3e41d0944eaa42459c5d419592b8eca41166dabc8f34cab6091d24aa787e8d9bd330dc5494a609f42a68eb9c248486ead09f608fe5594a5695e990ab51cff8386e3ba2d7e2ac4f9228e8a448a3a3f13e958b248a3a550e214c8b2ad834714a8163863aacad6a852afca136cc7668bf264a117ead06737abd9689) (br 28 (br 68 (k 6 13 0x9f6992e4885d214fd548a94ac9936d5abf15e27d07214fd5493252972c710e4793320c5490ad31ed3e5688357851c3f429022aa7c5d2b556c115244d5656b54cd1524b90e60932508975695ecb) (br 148 (k 4 7 0x1665faa4cd15ea122e84af44f90ec1) (k 8 20 0x20f17444aa94b4c54592cbc509ec92a265ad7f46e1a98d0490a26d52325697f1d04f90e7f91eb32bcdb31c6097a298b91753d414cca62e4871b4d5334a52b532244a1378912a4995fd114957d84d944bd235068a86a3a5153115b559286995e6dc5c2e50a9a9aa5694a991426f262a0939aaa9f252fa20a3309b2ed427e2eaca8e88a4624345555259792144daa8e8304d55998e579b71717e6f2649ca9e5cc94bec26cba122e88925978f6496821e5136a9458e9091bd170b9428ca5696c84e94329aa52acc50a1ecb8d12f9c86656a562b4994f8ad3d979a09034263a182599e45d6ad44284dea09392e64a304bd246133d))) (br 68 (k 8 17 0x4792e0ca8b4f8af2454a1064893e850f6fd1748f47552117214fc88a26db4ac9fc249956afc5c8875682aa0c9fa2f1340d3e08f91b6d0327c8b0694f916835781ed2f5f9529f13e8f698bf0ee93903428aa46a0e43a7cad20d56c10bf4f89f20d5623a4f906c120e48a4a5d23cfd215522bd3208a9919c8f2a48550845a44319169f5283da7c458654ca0d72c704fb1d521064fb1d5656b5444c418aaaf4f90310e42cad2156863a7c8113e97549aa116af50b2c20e86a269f5f9b65091a5298e08344d7e9f36d82cd) (k 8 15 0xb314a59ce49c99a52d54298de4ca4465a0e9f4748b8b92fd32ad08f354ad549315e44aa6a92965321b48d2b455508db44cbf5c84395e6597e5999c9cd54b988e3fd2f3ba0e9f282c790e5f9672b17e95c74a395691ab44b511072bcbf378655152308b350f6952231d45907a0891a367f9fb494e4b9928db0bd88d1c4aa8a92cbc6997aff506133d24a8ba1245a56426969892e8d8db2bc41afc53b98a5334bf304ab6981f48d88b04d523ccb4651b3fcfd599474ae4645d214762729))))))))))))))
(br 148
(br 142 (k 2 3 0x97cad17) (br 156 (k 7 13 0x4ad3745d21256fd13f95c4428aaaa84a5352c1ac861aa73f51d1b24b2b9e83eaf45923e43070b7c462e9b8cb63d6f23e0f130ff95a6691a2e938accdd4f15f2b7e8bf45c4aa6acd084d554d5754260d6495cf60e17a2f54b079095d2ab174fcb2959486aa1666b0720e95a473d88a9c838cb254bd90a4616954eaa9ac1cb31826acae2e45e2641dfab1) (br 149 (k 8 20 0x166a19af2cd439f93f1ecfe44c454f4dc52a124e9632f27e97a6e58afca1a7e4ea5f214651b25e8d86aa6adaa32c2d756d49469d2fa5d5623172864bcb532a5aa9f4b095166aab4abb094fd33889331825fc264a58a4652d458c8bf61d778d955515258bbfc65943674b3639432cd7e9786199a63a84639f4a593a58ace2e909172fe36fd0936397e58c4c45cc35396238858b0cc714e3fafc53926588b112693a915258a247117faf3e8891865bcff49a6624d6f2189a2b8c23a8933f8c34e96355238b117a24d523f91258d54aaebcb230c45d8f5792145e92485135e9514262213a61c25259dd54d6226c7294b521cc334ca30c32d59a425559ea9c6999a579fc28d5e892748dac54214ebd304a1162448ee2855e27d4153b0c378fe9f95ed32225797a3f85d3f4c158aff162c49d29e8707) (br 79 (br 137 (k 5 11 0x45d071795565e93a8e4bd276d8b734cc13362e90a2441e42599074962e6da4cb1) (k 8 20 0x4cd3f0cd8890e97c5cfd27f0916a4996256c49c94fa2b6bdaa6afada9dde449c94d630c93d78a6d6c7d5b525c5845d9a4392aa724cb1509332ba90a9b5b2f250d245f94649c96c614247d249ddb463a2e49c971a5b5335ccadae6beadaa49faa695d45c9392de458a42979f42d59a97962a1a38c74d49316b4be664bea7274450929e61857986d553511a393354e4e30e5f211862dcc799aae55e8a84c5eab070b1c467e16e61aa6af97f6313f4d54954cd642543475553b8384ec1d552c65e93cf531053cfd7f4bd277fa66166c6c462e2e73f4d440b324ff0a4cc59ae8b18bde59d29a9a9f48f6360f19)) (br 163 (k 8 19 0x83cf484cdc8bc9497c4c83a4a899f444e2e9fa8489acd434c490a26839138ba638d12145e0e45cdb89a13551254462e8485b97e6196321284a1aaa9aaf43588e3e943178382c56f1736cc72fd3d49626989d49896689850a87074254e2bc2560e7fa12a73a9521dccb2cd3144d3a24254c1d273fd23145839fa59c5d13588842f4a911e0e93a267f91731ca98490732c5e997132fcd641d3744cfa22e54c1ccb5089097a54c1d0944e8659a622f14e6587ec5d2f3fccb2fe6e27f2145c54509aa9fa9aa7a929d60e36d0717e63c8453d6d5b98e92c5e26988f48490744cd644cfa44d424d6869896617e9ba4a899ac928ff36d09aa91c899f483a26a117a9ad0d313a92c659665a909243072132349cff53829d8e459b6a12fccd4495245cff53513589644d5fe84a2e2f43ea87214d517838c749d0736d1789a6283) (k 7 17 0xbd36d3524a98c5d1322e90cbc6397a90889a5f798bc1c50c61ccc934ec63cbc31e4eae866a74bd2c4c324e4219ac7a89d44598e678385255397a9e9a92f99aae55e8b072cd374c62e24c97aa68bc1e262ba5ec1c92c5dfe54c88c5e1355))))))
(br 88
(br 158 (k 6 12 0x152bc9731b1554d60e9dc85234652d20f1313b8395e48d1397c0c659569a895aa5692e49ccb6364ae0e2066da6a8b574a72d632ff13536e4f1d) (br 168 (k 6 12 0x12d525270a0a72ff49e571b2071341c4b5135f85153b5568230f0e99cae0e27ca1d1d2b29e95aab3593a470d025553275e61a89a5f1d) (br 173 (k 6 13 0x45d351553f6f2a4d1e430744d194744f92e4756e2bc7ea371725690c1e8f0d22e4795e51e0f03232ff) (br 178 (k 6 11 0x89c5d2746d350bf32d1d4d64e2cd134dd1b8bc350321a8c89d9ac1cff14d5049ac5d0326b272831386a7246d0d96a3b47) (br 183 (k 6 11 0x45cbf49d4316e4ad3746e2f0d44d2f1865ba2e97c1c83a5f033fc1965ea932183a067fa2613f451d44fa9290a54a52c2b8a933586a3b47) (k 8 19 0x11749d431195264e4ad3746e2f0d0fd8ba4ea697e8ec4d2f26a2f49794b4990890d2499664b9869358cc1c272ab30e0f0312b46e5a91bfc23abf48c9aa9aa2b1253e9290ab32716f1786a2649d3744d178185ca865a5990b359aa85aeea56a9b55a4c8414b495854d506365154d95a430d8392b46d077fd1c4de1a91a569790d8ba3a8991781886c5cb524289a5f6b839fe17e5bc3446e1b1744d2f06597b354be428692f8cc1c9ba2f0325a91bfe67972068c91d09f60a9e8d91e7ec5caf2fe1a0cb2bcbdaaadaa6c854524293c3519839197fe348985ba370d8ba5e818aaadaa6c8490a4e8da57352fd0d4660e7f90d4852347459c5d2f44d0326a2d2ccab35512faad26422831b5652b4861b073fe8f83097d9d37273555b60e8992120665a7341535457e899c5d1b49d2148e1a12a3ac35438ea3379))))))
(br 153
(br 78
(k 7 16 0x1114643f8de9fc5c2cf35536221973586a829ea628c866acc3c99a90b0e2e0cf139fa7d2f0ad28596334796181f50d4fb0d4f071826a99aff07983a124dc59a2637adf174fc90c1d2fa3897d1ee241d2fb19fe44d3d4c45353586c451912189a921ad0d5fe3253a63174bc07d4b5cece426aa4861b073fd3e45d2f132549665c997133352136d5ab7)
(br 151
(k 0 0 0x0)
(br 68
(k 7 14 0x9f152529565c89eaf84aa970744c8326ccb4fb1c32c9b41e7e44c23a97074fadc95bfc81921475092128ca4a8ea226ade4b213593c45173f49fc0ece41d0320effa18b9264c1334a5354fa31cb7334c319a3cb0493a6e9fa824454183afe1a33542a7)
(br 63 (br 83 (br 127 (k 4 5 0x1e53d18e59a5496a4a91b34db) (k 7 20 0x51cad4e52b93a7b11504a3a732324f1d46453ea245a5b0321a81bf5092473f4dc4364e7ea7e84adc88a063f5039b9112cd3786a6244657171114654193a6e9f9fa84afc4d50d285555ad415b8b74ae8e2fca155856add9f27c90cfe2f07)) (k 6 16 0xa982cccb88a8281dfe8e40f1eaf91348d6b9f9118bb1c2ce2e9f0fd9ba4644e2eb71174fcab638a15553f2b50d5b8b74fc1c1ecb346e569b8792560eff)) (br 58 (k 7 13 0x659a66da7c22e89b1f0751d3e29469a7e7e26ccbafb1c41d1307c4f9f8cb12f074fadc4951b83a6e24ac746e56ff2564650d3f64e9ba7e5b8959bc95a7d3f8b8b722ea3a829ab5ec7a7c90a7b3f53e0e0b793a7f113f45ba8e61c1d7e4f49518ecd36c50e2298afdfea7) (br 53 (k 7 13 0x20e32d079fb1c186ad22e88c767eb720e117075b83dd962e9f16631cdb45d0946e569b91746d2583bfca3a3a4f6564890649c88c5ebe16ea0c1cc7222b0c5e7e21a8c9fb2740d3d4fca9a8f072cb174f88ea2327464fd425374fc4f8de3d987075f82355335657114b45f9b7254c436cd592c2495a631748dfea7) (br 48 (k 6 10 0x659074ae7e0fabe27b1c63bfc7fadc334b248906444fd426be49cb74dd07a7895b1cfd40d071b690c5e7e36dfe445411865bc1d2b24a96a1298bfd7ea7) (br 83 (k 8 17 0x15f41d4f3fc88a3a445febf125909173fdb60fa32cfcd3154c11e59a44509474ff5f8379fedb132cd10648aaa7923a7fafc9a22e7fb6c7fafc4cb34950888e922db1e44cb34bf122264c166aceaca9627925908ff5f911474913c8e44b792b29cace27cff41a3a489033fdb616a9f19691474ad6690d464a53f486a7e6397b073fd7e2335913ea79fe27d2c8ba4e7fb6c2650a488a2348ca468f64b4e6cd21a8c9fa839febf128732cc598e4939fe45afc3fd0a49cf645b6c8ea542246456a3acd59d4b13f8ba9e939fedb26e8c9fa839febf26d941ff2b24b270f29a92b0788a06a089ac9c4fc1c5c9532b20d4186a1249d3f3fe461529ca07278ed44919fa8196e938bc9666ac453148d277f9414d5552860f3d) (k 6 11 0x1132be23b4727b2b27b239fb1c9727c5b92e2dc8ca42c34fc1c20f654f8de4dd0720ec79f8b726c5c1371b48e7a3364a4951b83a6e31e56ff)))))))))
(br 83
(br 168 (k 7 16 0x84a6a09f30e5711a3a624ad318e8cb8682ae65c368f237eb1c95a87032dc3f68e81cdc8ea6e4ad4f50d23868a7c3543169a5ab32b88c9c54cd59589ccad2d9e93d40d3784a6291bfc17e66a97479284368f2b4d53988a4f07) (br 173 (k 7 17 0x41d1942483c444fd4341e32819fa84a622e29ccfd074962241d3195bfd1d23b27060c362e45dfa0bcb364a95c5d3950d3d8894f4fc9096627c7520ca3868c395c4457d3f86a569cc7543222abc5c8ba86fd4f64e1b7274dd1750e062f23eaaaa1c85354350927a81a869aa73114ac33587178394f495374e50920f1750d274c5ff47) (br 178 (k 6 18 0x2229aa6281bfc92a83074dd272071d14f5fd7b8689aa1b11a58a7c3559a1a8250e3a98a7a435fa4c5432bd3f81a129b9117f8a7c950d207378b86190686a2f2550e0f47) (br 183 (k 7 19 0x93a969cc45414753f48caf24efd0c795a8657a7f03425372dc6d937435315bad619aac9b72babc5c257115051d4c64e9f9417ea129bafc92a969ca2e84bfc17e5c9865ed053590a72187174d66e2829ac3511282aec8656484a145d0d52c81083bcaa64b0712b1ee2284a0627f194ad251494e65692c45097f96e5fa6e23a8cc0cff939432aa2e6229ac85092f25091f2549c9ac660f3d) (br 188 (k 7 15 0x2731949430e07230d5839fe1ff3f92a471124a98a474124e5b97e9ba131d21a8492553d314262e524934251d4366e5f8b0c4448d96a7c353d938b9c9d434fd3745e0628725425374c5fe0c39ba722a4bd4f5392e545a0c8509434ff44414a5cc850da09fe8bc960f47) (br 193 (k 8 19 0x424794e45921ab94c491a4e5b97e4c52b8b9174c5fe4953983e349592b55e2e5ba4e5f92550d317f9258392347517425033fc92c1f9217284ab32b2132524b074c7427517e9385b484a332e56a192b50cbf86840c952b25690c35432860e8912b5ad3155e2e45d317f92b83a7451c458f72b53d5788a1281854c7f1a48d356569aa4b1140d311439fc65237f9235b97e2cf033fe4e49c8f50ca127290d560f3d) (br 198 (k 7 14 0x10391a4e95a4a24b2b4662284bfc2be6b50ca195a4f070af36c88a3a9f57d4f9595f63c6a9974f9191d4464e5b9672232b53d090fd95a9f0d40d318b893c451d4257e16952e2281cad274c498c5dfe2aaa2a1b214f5093fd1145d3914286c960f47) (k 8 19 0x5a5091e5390f290a72594c4839feb926e7e9fea1b22848cb3f61a4e60e23b394264a98828d23889fe81aae7ecad434dc45e9e9597f0d24a50c1c7e9ff31da8b94e5695653127296a8298ab3b5e49d414767958b22ce669b690cad6baa9423fd03a19094766e444c145cb749cbf86921435432860e45d2748d030c340cfb2b1650720f4322283a845c9465b99a5f93f61c37922a5912e589604c4c8425521c4932dcc4449e6aa2a3b6928a96c274289206a191786861a9e8ba7f2b50e225790d5ba129b911425317f8619732183a748489330c5f9866dcfe22286aa96a575876a97f2b29284c95354dc9b93759a8719505317f84ad439f94dafa9f113fe462568492b88bfe060b5da53936e3a8ca47033fe4e554659729ca22a4c84aac25272725091f254660f3d))))))))
(k 6 13 0x2068496f2f15d525552545c96b2b88a6a8d9552553590a330712f4d51983c9c2dcab2cca92e516a09558496aff)))))))))))
  · exact (br 114
(k 0 0 0x0)
(br 103
(br 102 (k 8 16 0x11746497a368cc0c214a1624adaea530742c26f194695a3890adf0a11f5750ee45a06850ff4694b612b5be2b463903b0a6f712c25918e9bd265e1e469284a52b427cdb8598e87d7428485c2964216ba2ce65499ccb46fa72a489da529bc1d0b37e3b551b45d6a238a8237d2d272b0850b7e826d2df3217f0737ee22067fa870b1521e6d98e9f8b336cc71142ac456d86d2153f4f98ea112b2ab3f36d1a234e23e90a569873220e85a1f2b3fc23c9b5896e53b6c146479a4b1468e256accc7ae8b327d0f4fc87b6cc7b8c948da4a968db30c216831b4961e12d97c3d518986dc95fe14189a367f9b6a14b489a568d9870f6f84b5492cd2b979268dc8c8daae070d) (br 111 (br 100 (k 6 12 0x23689a070d079b08771e53292cb47d0a342c9aa1b134f91b42da224c86a8e0626c9f21ceead046932a36d8e6688ee4f88d1e47d1cca545a9c15a6b1e60649929435373fd4643abc89942b7) (k 8 20 0x2bca54548d146368995bcf242c34ad10b7f98e1fca32bcc7238ff44ebe28d4555cffa592747d0b126ff25693a167fa268d2d849a147322c7f1273fc4cc7328ff47d1331cde4a50d3fc2571340d0b639fe86a84f23fd131b64be0661a56938c789a167fa85072d21a568a74ed5b32c9492f5fe1a479534a52f26d8f1347c6dc2cff96a5c18f131dcc320ea5a76a350863c4cc33fd2f3712d154faae89a574ba8e8ca3784a1e84d174c24944ca4a12c746d488a32bc9710341a4459a655a264915895d4752d12d4766a4748a9923a913c90346c958d581a16899bc5d23689a4c8db6c6d9a28bbfd1a4d442d8ea2a6e7fcb4911b48d146ad50c647fa1a398d14bcd50854da97354ec86a4ccb898cb1cc9344e3626ca729641c7ccb8590d18451e1a791f43ca349119695a0e8fa26b1236436268faddb61168dc35870f)) (br 99 (k 7 14 0x6aa2b231ab41149be889a466da4c8cc0e6a3fd572ab038aa4a7d29210f531a58942d42285035256221c51aacb3236928976aac4da26a48a4cb122b03524fb5d3061568dc0d194de5eb390e8592558491505b71d2364bd1b81a4a7f91346cd587a6f0d25e2172f19c7b6d92b36d4621636cab2cd4981cbca3899352169b94ea35fc9bcbc8fa8e9799e1e12b2ac43ac6db9cc4cb340d6eab9fe4ac8f42e4b2d) (br 90 (k 8 14 0x91ce44a63632547978b330d0383d141930383cd4589429fa6a4f967250b1272aab45415c6fa21e1c6fb0710f5591e94ce455aa72f9a86d5c53f4d64a7d264b0a5e9c92f68961266e2a484f9b5712168db453f92aaa40cff20e7fa066d1ff6d11492dc62a8d10fa485d1d481a84da28c87688af22697c0d0f3fe6a4d438922d192ab485a3e4a447cbe0640cd744d321465152997c0d5a3452b87894a5f03b09135baae2570b929ff2d0a596297adeab30c3b9a3231a31b83851535a5ace94c1cb10a9c8d2d51692b892b9acbca4c6e06496171d) (k 8 18 0x16126a8ec1c9727e9d8adced2b4fd2f5263aaca529c92f565398a8839e59121aa12ce6b230d532d4f41cab91943550a5a7f5d8eab2a88ab4362a4368a2ad454a50d9a8ab236aac91568da2a28eaec546acd4b342cfa51515469394fd2b1573526ad5568d58ec6428e918e753585292cd0b9c96e29e89b250b97cb49198643d455750b45430e8a8ac5d1d21e559af354b5164948529426e1e7fa16ad12256c752d6888d08d83a1635aac55a168315a5191ac31466ba4d3e28d2b0c3236a3c190e46cc329d374ae5eba8cb24cc3b3c3c8d95665b5e1a1aa8d0a3295064690ead2444190e48895a8c95d9d1a3ca36ff15a5291b075990d0d5ae8a18e95a46d2d2d14b45447465238d8599ae8d6a88d558a186a5aa308d47515435356491d4d49ac364653ca329d0b2ce5b2f10d23483c76468c90d96ac606af)))))
(br 109
(br 102
(br 135 (k 7 13 0x2949f28c85284c34bb2c9c92eb72261654965cbc1c589584c2a93391a369528be2c294a96b6df12b4cf2a60f12b88aace4d2cfd3394929a3923859474cd2d979ff2514aaea929285859651a9494a92df496b632d494b5332c2a4a5aa5b48c4ac24bd0452ab73b5770a2d2b2a956121529575253685256f57282a4cbd2546e470d) (k 8 15 0x19d6251b5291b3fd2e42c35555d53911d4bd5911d9da87554e525839fe3fd8523689c557d5d56d06b3890b655755547682ab0a4aa32f4e51b42d036391a32c854e4b74963e2dd1b4e5552362e12e4ab4571214a12575d18e8dc955523f392772983c8cbcae224ac2b4ab25d54b4cc4918d9d9966cd8539928953fc3fd712dcdf9da4699a1725aaabaa496120e97aacc78ec642cb13226b797a8e9589f4e4852de3e9285296251b1c8d8583ca9447a35190715d463ce48523626976f8a7a3295a8d7555d610ae9268d285472508ad0d4f5391e59a56df1464eaae6f942cb092a9c8f4ba15ff2d))
(br 111
(br 135 (k 7 14 0xd89b3350979cb12baac32d312b0c3421aa56597e11aaba772d46d2f436268f889a951f30cbf28cdb77051d4938ac2a596adaae92daa82ea961b691625193a4fa1a0e24ad499c879366c25c5332d25a94c3496c954b5b17e58a4b07) (br 140 (k 7 15 0x44d7d514ff9aa369593f4ae2a9287fcd5693ed749c9fe12ba4a645d5f4beaf339a297d4aecaaaaba46d714ac9da868da5650ae2b2e355d42d2f92a34454bb132b37f93b40d1fb092b2cb0b47e8a4553f5a4a163cb483a7e5998f1d) (k 8 20 0x5b49d5748ba5f3519d624995292f0d022a1a368f26ce14a7ddc3503d2a9b2775a54a44cff47d252ba1a90aa4da4a39f85385f5193e5dcfc6d2267fc5414a8e6ca943b92b26c777fa26b3469294554753d1d4ec2c4a7a7ec9a8735328824d9a223e7653e531314e4d996a7842a6c94d3cd189cbd2530ab98a5b08ef0b115a1966ff4bcb450a6a92a2a59929455550ee89cd485c96ba505515b4a0afab4abf455755525685a3697c951a2152524ab32ecb729c8fa17558e88aa3a92c6c4a6d259aee8ac7c2cd1597a529ac4e1a2b7294752b1414d61a63a531318e94c2e5abf21a1b5614e8d9275361c49d4f844e1a365fe97312b0a6a4ca748f88397a2685a2c9584ec1ea64192f4a5354ed07819fd4e1ed154ac9493b0742c95a168ba0683a95462530742d8627e83a843fa957e2fc7fa1c570d952a2aa71dc52c5d76c9)))
(br 108 (k 8 20 0x17521a8ad841672d596924b66a4a92356d152ce1a9921a2750da2974b089d294ba274924352d43d326747496ab29aa2a8e9c47fa06639231fe85cb5327b26a8693fa2a3a850a125cc7465238b91945c4bd334ee87154ad577fa8c4550d978bfab9234bcbf4662e47d354660623d2f4361eb712d4550d40e5e40e3e858c948d198b9fe04ba64351cc617056952cb50d87b2c5f6822768a4561a454712ce3b1b23e4fcaeaa2aac8d35878a548cb385c946757da0aaaaea56214718e85ea768ea3d1b31e4a5c55d474b32768b07) (br 93 (k 8 18 0xa7a7f1735c9f21a14a3e93aa323a49b08911e4a1296ea5d53f4d545454a52e88d294ce27cc92ac8d2464ba84a5388ff31ca72cc9f206a33d82a91320d034b8be4fa3d0a16652b5a2291aa4cb51510f25e5a4294281cd48f8a55089d42a070d4ccbc25e5e8b891cbd198992d514d787adc43d4140d3a13a488b2a1214654657a2647b25ca521e9f92eb721e85a8cb39691347d178a88f3449d5768b390505398ca44c95e9a2ae8454b20eaba68a34a49669da28d72fd3b45cc914aaeaa2b4a930f25e40dae5f966a1c8e1a12f5754391a82d72fcc7454a497e4f96e63cfcb345e3b1b2321425ec655514a59a2b2d7f8ff8fa4648c5fa5ca58792327ca52ce1725) (br 89 (k 0 0 0x0) (br 99 (br 95 (k 5 11 0x9f079184ba27c9238ac25752d9c91b20c9392a3c22b2f4961a4e65a99093aea3a19d7b07) (br 135 (k 7 12 0x9cac4499134c9464a88f58a5c285968d9394951b58c8c9c89c8ce51cb65e86a362847d2548f1864abd27226d134badc5852f694e612f3b93532a32cb2c29b44d2e21a96a8b2f25b61b794947c51cb4bd9ca949ca5e5b4246f2bd2e65ea766a275354be8b07) (k 8 17 0x2f51d4346d2944bd3981a268d92f13940ee657d4f4febb3555525475424d55547515329130e6819359ca84de10d1b543354951d294f3230ff9a8ff2661a8e9415452922e3ba06504b14be0f350ee81c551d20e85c964607d9aa4a8ec8eaa971464be368993547d1d83883c4cff17aaec544eabb452bb0d4768245507282b0c74bad16d245535081cd60f23af9155151d496aaab1064b852a522db4f4e5495be468acbc4be469cc7c97d1e062dc2bab2ce589505579fa3e1944126d4f97d4c97aeb69898658ee714e525264a311397a4a4c89b51a5e172d13549596c0a06495424aa923686d268fa56414739508fa488933507fa16a13692b255e93f51ca32168fcbc54e2695cd4ff4965a0924aa5f8912b614963b19))) (k 6 11 0x233392334346c4667615664c666a94846d1e9ac748dd3e470727e91a5a4fadc48e0f2f42c4d54f91a3317)))))))
(br 111
(br 135
(k 8 14 0x25b2b2e649ac69db2c639a2b29aa4be1aaac4c5252f969732b49da2c2d1b2549da365d88da269f6598646c86962cb30cdb7725a6598607196b1c9599a9f34565354955291b32c30d4597a3e96a5c4bca54712eff86913346ab6918e68a1a9da266592b50c524d196a8a92c2c86c6c96a4a4be1a8bb2c97a76aac4d4a09b859fec74343fe1a5898ecb44cbb2f824aa585b1c9f45d0d14686cac4950d24f1752b2c97a766ac4cdb5b1863b99626ac326a95334d549656639a307)
(br 95
(k 8 18 0x5fd2f9bac2329ab172828e9165989bc550701fd1b459da926c88f4a4c74368211a52abcd9a58c78cace2f2b4b44769228a63a522bcc76aa9666acc52d670d4552d95c7c2cca54562eafa7e24cad0d55994b174b676bb0bb51d065b91718e9b4988a99b3b4950d24f1d4a56b08d2767749d26a5c5d2f07749d2624e2eb590d52a5e7b1418e9415699a8cadd6622b1714b8bacc47566add24505668ac35871b08b96a5e9485ba5eb39a929355356885bcd52f3352a157a0a6e96cbd6b57c9312f59a2ac386856a53353345994a9fc362e1626f18c8721a9363c4c638a324c5f44e7e0cd1e58f2d4954a514cd47451d174fd264d94689b1d2f0b)
(br 100
(br 131 (k 5 10 0x13b3fd4127695a96898baa8c36c4d4b819a24acd44ac4ec0d4646e9646da24ac7525) (k 8 18 0x46abc3baeca5a26126cb2bca74597616d373b90b46d136890b46d2a52d2f12f81a16a326b133d865c0c4295ad12546a236d115f032545d9135b95e519ec8621b8912b61494a33f15e4a456cb56515b45227359f9b444c9d45c8f47e766192f4ed1347d968da161970347c4fc2cff26e86c4d1b9f824d4f0347cc31759aacaaaa1b133fc4fa2f0b46f0a44d0b2267fa168fa364d996ad2aea290eafad88fa37034749511d819968991d8d9ff0d236d1b4a5c56ac21549d12f659466da0acac690d27485a52a311f4a5968da1c95a2aaa0ff6592989c344be1a4ec0c89b465a4a481cacbb49c6c93b139a93592a949285796f0330cbb49ca0c5ca09a2a8a3b1b978c346d0e09d5bc0ca530d2a32d2b26e214994e9455755986c0d275190d254d146dfe27ea9cd569565515542646d4e91b3b06d86d062715))
(br 140
(br 75 (k 6 14 0x9d33676ada97174bc3362f1f18e97a3ecb09327e764ed1f6193b5b856a5b3ba3965574ae9aa5693b358b96732cb0d2e3b033fc4e52d8191d8b92f63a4b0b18e9bc4c818b121c95a2acaaea4b1b) (br 65 (k 6 16 0x16f17959178192d899fe8d89d2b43240d133fd1bde81dc514ecd54549481c774213a3ecd451d15253352dad84bd4b95a071d4b4cdc2acc24a8d245662455a6d2aa8ea17691a2819139a9ff15) (br 80 (k 6 9 0x12d49481a2e4a93e7b046cfd62569b4aeaaa63da4ae9139a84ecd54781c542de4ecd6062baaac0ccb44ccd8b98f07) (br 55 (k 6 11 0x1633f5a46d0bea3ad54ea4a5883acd4954cacc899a24a93b819ff15135476069d9fe65987070af3d8da1ff2b45cc32768ec0d13598a2a3b0344e0e26f3b5055d3fe2a8d) (k 8 20 0x16e2ea7485bfcc746c8d8ba2ed1742dfe8d04ad15254b6768ea5e163458b896926b3455437f8675ad4eaea9f975aecd52528e97cb51d3c92d22f2b46c8bc0c8bb0cbb1ecdc3fd1f46d0359ab6369038aa0e23492a5a3fd1ab31768d97c8b9ff5b08ba35666d1ff3f1ff079be1cb491a234ff28f038a8da83d7c3648d0f57b245699f93f5a4ad368932074746d355990346cff32e0f4b0d54951d9f8da26a6aa75251b4cd475663451b47ca3c0cff8a8b12ccaf3fe0e41d1509ca7f1781a568da174715a539744ad665da16ff4691c929aa4e925488773450a214d54a89527c6d20661a270711d4b6c2929aab34551a5105893283df4fa1f4953699a2648596a3a35440d3f5267661a8e8ea168ba4c45d6683a2a4b17425ab39597685bfd1a5b196639864c93a4f90342ccb539155d95a65)))))
(br 150 (br 80 (k 6 14 0x9aa7c595264d90e94a5e5bb1c9798526cad9495b4fe262eaaeb23358ac0c5053589cac63a9e56a57271865b8c797a8f1f0529777326d8e47e0611ea2a96570b18e3b9494ae16ff) (br 65 (k 5 10 0x10351d0b24cff113334e22c9b2a51532dcc34be26658932de06859fe97) (k 8 18 0x1669f8f652d2652c0d272529794b1314b0b04dcb15199ab352e5685bfc4ec9b32d46a591523cc7589353449aa4c49cec9acbcc32764dade2616f0332e3e14a4c962c7859fe9710ba394a7f94730cb71865bc4d1f42cff4b91c2de061dd265999661a3e136c751c9f859fe22693a3e85a4c85d1c42cbb334e292a942cd4b95a16ff46944baa96358a9a4d3b30e2644e3e31d03859fe0b268966931b22ca9481a174728252a8f0d166a5a1686bfd1a5b1268aa8e2c54a7f89aa529da5e4dc4cc309326cc7588d7030a52c58e81c2cff4b99486a2a8e9ae4ed414a62695a4e30d2b8f8a5859fe28f2f2528e98eb109f9da5e5b9871320665c7c8198f0b3fd2e6f0d1899864bcc32960685895acdfe24cb72073b206b332c5a606c3206659871f18f0b3fd2e79))) (br 80 (br 165 (k 5 12 0x15d2267fcd45693a4d6bb37254cd051abcad4fca53692f818974592b0d55525) (k 8 20 0x6d2544fe575d13f95c34aea1b1510d8990795cd425d158b93e86a4e8f894d748d2b52f4ad1f2ba46c54cd25f0d819154963641d3f10d9aa829cc562631c9f5dcdca2a521b48ad752ba0a9244c27d5a4ecde6a2949726f1586a4b7d21a2dd4745e065748d3350d4a98e09d6392b355144be3695c3683732824a81e4958da8689d05293fe1aba90d526da33b0db2aba504ff66847c8586a77418ada444c8393a56cde6a66adab2937a29134ad1b3fc9792a95a2661cde1a92d7c2ee6e44c3362e8998f418aa529aa4b55)) (k 6 15 0x4dc5c4f9670717da2a72274ad9a97d4ed6726ab12349d8aa5e86856cd497c36524a63f030a4ac52f16e52a568a4ed2f476d240d8f1b3fc8da2aaa88552c6ccee6b13)))))))
(br 107
(br 131 (k 6 10 0x2851f45cd115622ca38d92f284b12f5961965ecd51589b1c4d4c755a2e45d232ae3648d96af24a659869198e5ea26d904ecd626ba935476321539aad51da593545592163354764703) (br 138 (k 7 16 0x16e6ac8c324b7519165eb0216264abcc72f6e6515b31b12352d5550992cb12f659aa8d8b52ed7e1aac727cca3649f31e324b45acd5a31309babaa8a6ad512a58a969cc6e464f89ba3f2361891b56be1aa20cc38d96f23a385894246c8c5b9398dad4c98b8d546e3b0349431cb545d255191e5b9aa2f54b5d95d45e36142ada36c72ed96ff) (br 145 (k 8 15 0x26ac71dd17254a59172bd039caae43cff40e5aa31034b672b0aaeb709cac51321e7f90e89cd58e162c78b8c75eb2c5e8af226289fec79a8a998f2d688ff4acbc44d7a2ed390dc975758e5791981840cffac903a5a269d18e4a93444cb163a067d0bb6892a8daab551b0651627726c51ab2a5d85961624d94e55b1c308e23c97a46932bb206baa92a8a6aa0a2eababdaa4d541326c7096dc595236921dc9531e829ac3d1f44e5e27f0f17ab995e4a98f4127f038dc345d9465a8a32ec6aa5e58b1c9525aaba3ed11b2bd878bb3645fa5ec725425b5d57b46172518e4a9a22aeb5906d52dc2dd499fac31b81a5f1d) (k 8 20 0x15e2fd8f0b28264a1b1b25b033fc8d9ab132668d8cb5550d46e268191b50dfe2265f8a2c725465c0e1614496c0c85c3cff23713ad91346d031aa92c2cff3684c996aaa1b1346c8dbfc5e91d22c9527e930b2b2a9a6aa392685c0fb221a8dc4d033fc31eba4aa924752d32e070b2a6a492d8190b879fe89d6f964d496c4c9a91ba3927032a6a492a4f92d81c2c51a36ffde88dc4cff09344d8e4fc2c8dc0f5e23b0318e4a93e256070b0bf9a9a286c4c8d946ffd091b30ccb0ae93b454758e4592a4fc2d1321a8ec0f2642c6ac0c97a1b1321a8ec6cffc2a5c35616899fe345031ff0d55465cb51d4b863a1a81d1465cb4db691fe5b8ab2dc5dbfd968fa4e192cb8b92f2dc8e9aa36a8a459365d8f7173fe3616e659aaa1cd50d0b8cbd399a99249a832d8989c9ab351aa9347547236b0a726ac5c6496a8eade073f))))
(br 127
(br 101 (k 8 17 0x11943cc93343b8a12955e2468328522294cd4e836a2a52abd4643c559b5b30d2ec3fa1e518439074328d5e28d769f25a6689328c7d26c1c73a25f0d4b7129d25e51a644c93eb155836a468acb45d25a928f2cd3129d04b49ca39193617723296570d50857682a8a922c297d045dd254396aaa6aa4a1475d2ed273666b23058dccd9576829a8a15552d46686466371541849d629789d66c8c9f9b45d9273c9561f65e5899aa587b1c969465d93a6684e9dcad15a4e99b1921a9aa8b4155448d8e579772d41863a0cde12641932c71fc66a755610d528f2af64acc285462de5e3250e13b23246a1246ab2ea92ac32d292ada7e58c3d8ebd) (k 8 17 0x4352b45c97a4a83af45195e3449f83aac29d335ecbf41d36b5883d74cd958a3247250bd47e470755b1c5fa82254d131e8a1072fd2351b1e4a31c63c55571b1a212d336869597eaba8c91ab72546c87b558f0b1275bc6b2ae9b0f683a4f2b08d255aa38a5a56ccc6a91e97c2d5e5745ec549da47258d88d2f4912b48f2d52e22a1ee4eaba36af518ad41d1b668d110da099abf246972ac4cad428d07266ba4bd3a66c6451a164e99b550bf5189997cb58eb30a3919364b96a20e9b5ec66cac4ad2541e46ab638bf50448d0f4cd8f2518e56d16362328da6647c934b5564bb1cc959adc4355d6a92626e9392f2f59896acd351670d929454963611b2511a2eb551b6888693a42e5b2f12f5fa1695966a3136b3a56b707991a1e5fb5492acaaea92a2c6d8ebb))
(br 129
(br 101 (br 100 (k 6 12 0xd945c93a269f25a3ca26b741c0daa11d461214a51063f90a9d978ad208f2af15e2751b8b84ea53354760ea3) (k 8 20 0x4d50712f52c611dc7d4e95a4294a589325191e47d1741c48b1c86962b75084e89a368fb353351518f0d3c84d65ec747d1716266add06434525618e835d261a5266b2f0b357d2c83a8d2f2302f5aa63cd4aea7e9cd14cd4762e1136395f350a39ac8d1d838cd8f91d5664f1914a59c91ad69acbd5e17689cbcb11568cb356e50c26d4a296d259a2a526472f08aa95232473597d3d8e2c54b0c3215568c942cd1e413656a946f2de5e9744e3f2d)) (br 66 (k 0 0 0x0) (br 93 (k 6 10 0x28d1314e4bccd8fa4e8bc8c44d6e4763e8bc544ba7257d6c8685ad1b91d3c9f51a26668b4cb47b25a50a94b3292a9a4e23e9e4dc8e5ec7) (br 91 (k 7 15 0x12f3566b3725e8cc7d1709b8f93795c8c9199a475455a8af64c1cb30714752d5a95e51a5c4bd1b1459797d5566aab21a5292ea12d66e2ab152530d20f1d20e95cd6461e51f51d1744ca33351d26a66a3aab26a8ea2f8b4ad1b8c9130b348d36b594755cbe5ac7) (k 8 19 0x2d4cd28c25e4fa26a33662e9711f4ad374d6468a94548d1d4563646e722472f56ccd5692f5188d232972adaaaf0d92be5e49d4656a9c9ca324dc4bd425794e4f92ea33251957cb59a82d4af4ecd6aa6688cabdaa0af27d9a57ecf3b4a491cacb14bd358e8baab3192eb374be8b070d54bc918f64da169728823a835899b233289aa73233c91547545b48bd13697af89f20e9320c4da6491a2e2ba164c94f49a8d4221a66cbd2942c58951334a197a728d9462bab6a57354a53983c8c8ea8b6921691850a1b23979235899b5f55935574a1334acaae28daa8aa3a66c8eaa28aaaa470746c995a89aa169199a8aa3aa31454553ac697a8eb542f6a613735335458b858cd4cd91a3b0746e3244c4fa9eb5ac291a8c859365589b4ccbe5ac7)))))
(br 97 (k 4 7 0x45c2cd5e66c1d0f434bd) (br 95 (k 5 11 0x24ca3135ae97a66a3a47d572323aae99ab317b3315f8ba471b15d2f66a8a99b13) (k 8 17 0x3351d292b385254a2ae46b5cb5454767e0a5a0a7eb5cb455a3b232864e292b8aceb5cb525978a1ab6aa9711b67eae8b1a4cb5454961ec712552896a3b2306d5265a6aa4aa51ed8f2b0c957897aac6f1324ea5d8eb3051abcbb31cb3a299a8ec5c12550b1e5a6aa3abd1665162e19250c5c4e962324ab51a7cb35789caaa8eabb192852b45d2343d9a5e8ab12f26a8ed04b5334ae99a8fa8b0f55cac4d96a4b895936a143c3da5d462ba66abcae99aa126aaeaf51d13392a731f55c8c668a9abb15a0a3a284b58b89bc96471b162978f24b9390a34bcd45199b5d4764616266c8eaa4d497b325e99b3346e324bccd87b2c8c895c3d3f0975743cc8d5648d2f8795d8cb2c4b96a8cabb650da2684dadc45aad3aa1048aca58c66724e55d25db1a085b5e6ea9b9aabd9a99a2d44dcab2d6a74116b6b4be2b136391b07))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, true), (114, false), (116, false), (135, false), (129, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, true), (98, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3.main
