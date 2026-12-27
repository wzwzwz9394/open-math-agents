import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H1.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3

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
    ClosedState 113 238 (0x140010000000000000000000000000000, 0x10205c6800000000000000000000000000) := by
  exact (br 111
(br 95
(br 133
(br 84
(k 8 15 0x16727e89aaa99a3f0711a58c5cc708b19d2a3a99a5a857a3e95186651d4b53788fa923c95e952b4b51c86f1d5252b4b525df45d916518a35bcde2265d31d0e435071bcc74c9622e50d6183aa7e8d2b4b525daca094e83863234b10c6ab32ea620f635cd0620eab20ccb9989723cc72e4ab51917524a6c3587472922e516999065d94543d551d441a2ca32ed1a434c723c974c83d912953345790e85559871113328c2fa14cd2b4559b67e55475495758392523cc74bb244365a9f887cb489946771564191e4db2ca4aeb1110689c7e622228f90765cc73e25a3d8ae077a9cb513638cebb19642a3eab22e37a6ee610b534cc83222a310647b2e8e0aecb2c52e4cd5ea5)
(br 104
(k 7 14 0x4ad1f14142cb48b9274951f4b5124953d50539288be5d495354db5b0a332caa4988ea5a93112a34ccd31445fa385ca1475334b5358a4c9d2b4cebb3f2568e93f4ae3e97a5b4d0cb9ca9aa4a3a16a58b1ccb2ae8307)
(br 99
(br 137 (k 6 12 0x292a5254d9334b12d45267ead94113ca793a2e4e63e4fe3a25e5f5510a52b24a4a7eb79765053f22cbb93a728b931435274e63e8ed2c499622b7274fd2f5296b2d) (k 8 17 0x87529923da6c57162ab162cb0ab22d0a47936bb044a6c7f2ad4a4592e29576538a54c8cb588a55c89b25d6a264ab29ccb22e97a6c4d99a8b25ee6633169391f62d0710dab2ed364fd7b10c8bad99615398a9a9fc7caea2f5b21aa9a7e8b93f45d4b7f1495a9925894b07b189fa6c9fc9ccb27e4e732b694e3d8551a4a526e0f63e192d153a5b0ebea5a87c7ccb24ea3dfc8fe2c9fa2f07d98b14b4ada254d144ad9367b24aa3a94972968fc1f4613fbfa0eadc9d0f45c58c74b8aba4aa1b2514943e6292893d2e7f1fc98b1b322d4f654c694e68253c9c29d0d93a2e8f8dca3a3e8ba6ee6931425581646d44b24cd1564da84b942849a84cd26cb94a8a1265aa10a49d2486b2d115284bb24a110d44976a5132b89b2509d65aa3))
(br 134 (br 69 (k 6 13 0xd354c3a8d6499b26d15e24cd93689c95a9eb390c49a226ca3e511264c8a755a246495d365179f9ec9691f53d679fa5c88b3a5797da495fb98b9b491169a8296cc44fd2b8fa534d) (br 74 (k 6 11 0x20c93a2e9330c5367eb1aa2445493651fbaa8b4b2268ba7a99a4f5523ed315e49a26a4d043666252a3f25) (br 49 (k 5 11 0x53467b18f2baa7f4b09924d0a1d52552cb4d319252a4b411726499a4fd5a2a32d5054a77) (br 44 (k 5 7 0x21475334d51aa66cc4a590aa0aab4d25aa8a8a4c4af5473a44c8326ca3c3a5ea5) (br 39 (k 5 7 0x67186570dc28e7e9889352c9c9f94b170bb509465794e6254a77) (k 8 19 0x262a6d1d27097c4c9b4b8ce938cd438d3b3cfc356d25291f9fc5cb48ad28ccb24e7e2b4b92658d214d5988b93569a192bb28ca2a4d4a7728e28f6d60c91504d3a989fa5f1e25d27bd8a334d3fb38a6a7f4727f2795969154a525f3f8b8578aa69a5bb91455565a9f95e69e148f8939fd446199c4d3b84cb18aabaa5a69875294d59f861d1d279593f2962e3549fab44ca14a53b87412d42d945d15475515753567e11a755d4852e4d5b4a62a68a12447927e3cae54a15a57946515273f0969710a5ccc442d3449946a53b89c4b702bca825cab2a48f2948a528a9695d516826d9f8c92e6a3a96d2284351042ed4b29d4a6aae4ad988c46a9323a9922459a2155a0fea2a4c831eccb528559875f2c69fd2cb2a8a92d044cd1306e9320d4a2949942cb4d3368ec2b50a6a8ea9299a2ec7f52852a9abb34c9930cee45)))))) (k 7 13 0x19241d31569940df453291e553341a79f4be8e3362251d928511e329d430ebe87b54a39932527e458a52d529354479aa8ba48a0cfc92c1c97b888f15c45b56ba2833f294328aa3a90a669aa8b2c8a54fc23cb93560e3d92e47e7e8b318792bcd34fd1f042a84ca23455494855c91e6aa2cdb17131534835598636549a09112961e51c5d698ad29454d61838f64b94a8f15c4763e579b2b93562e95)))))
(br 137 (br 139 (k 8 18 0x136b31ed07266b9a94354c7a0d6c32d2e27ab931d53ad8d1838b52ed6625cc7254b35284a8c668c1c5aacc8692a5995aa5188b525d072cca5166528c43f511974cd1fa5ad6ad9766589ba826392aa5296b5a56c2acc95ad6bd997072a75ba88a0a9425976b5a56b341d5bd58979a351505552a2aecdd39cc89347d5b4ac5454abb32f0e4348f94b4acd9c2acc354a55dad6a5ddd072ab5bb195412c8328e966195b24c446ba6cacc54b0cf62ae88d74addcc3494242a5cc34d9331b2b326cc39589ca82a5225071a5967926a505124b9414d46aa6b5f0bb6ad556624e0e8b133ad95b49868a4e962a663d6d6626b5b47c86a4cb928d162d456c2773296ad85e99a5d5d24d3621a934749caaa9ac7d3365cfc5896e23eb31173f41daab093f41c895c895da53f2ce1ad3) (k 8 16 0x12b1422faa2bb0e65c98e51a2c9b2a64ae6e4acd15d9165dd2754d37518e61dd37599ec4dd2b26eb356cf631c7b5d95c1a29b2ccf62ce564598c95aa63292b869aa47cb55545515286cc4d92b5768714eb586aa676b54e561d8961aa9535699cad662ceb647d6b4ad5b6986aacca345829e1a95a548f8cd86b44b34dadc8f1660f77b62d6b8690d4595715c9f8cb93b1d494f53918f3727f0d3452d136295766587341d5b52c6ca6d2a458b11165bb545723d662b4a5284c98689568cd456c9b4a9162dc5725d661a457639a3110b16385ab545723d6668c76a69308b52d2b3552a47d1d4456f12b3c8ce28516d55995216b364a141e6a8ea22952a5724b5334ad4f5351f4448fade99a5b2f22a97c9e1ac3)) (br 105 (k 8 18 0x4a95b5bd4d4b51c2566ac311fc59152cd7647d9626e9ea828e90d94da48fcfc4466e4da3eb3a593711fb4a7f4bbd88fe2d7b32cbb9674bb98b34fed64fcaca6a5b9423b95eb327ea0a72c0c56c632c5ca6e6aa1a4ac545da9623e7b4a536b31374d95fb59973f99c5c61885354950de589324cd6eb32669ca7aa3a8b158bcac54cc386ab62dda22de5611199996b1c552b8bc3c6886f26f4b1324b2968715c59cce2e12a871bd5baf91f524cb15c1473553517cfe8b50a1ea62548b2d7533d88ba54d149850a3e57cad3345d8707) (br 149 (k 8 15 0x29506a9aacbb30c2ce5e2ae8749d862acc3aa2c3a3a7f4b0a59a96e61854d571d2dcc3a3cb44cd0ecdb4ec18aec78cd254d122d6e62c9b1b363979572dcb3a5f3124eaba5e88c55864bd765ad970f1465787bad93757d0f8a83b95f9f31ca92b54a25f8327b690d7154cc93adb5b0a1366c62d66f4d5112955e3ccdc12d531ed426ca234b2926c95e52545add056611e8fa24578f2a521f156585ba6a88acc162a1364afafa1f1561c5c28f73127b9d7ca8b0f532a733559475191f598af964a147c63d6bb1a8a579b28face2e22ea1364cb23a9288b93d0449e83691170f3258707) (k 8 16 0x12faa8ab5acaf4766ea5c7d5f0ab47547a5854a1a9495310c8324e8f4b8fb2c1fc959baaa4dd531554dcf6b5aa6d54a6b622b371159ba1b7315e49d0536546962ce50d6d3f25286d057321a54d54a390e3d8ae07b52962c71628b345264185751a674b65c5c2a3338b852962c72a5513453355c3c9aa2e434a6cd486cb486d2c1aeb665936aa857a555f8a84cb55454a49b59951a5c5c8aa6254a2f0f0953262e59a1f0799b0c166a5cbc56c8acdc4466f5f5555e26eafc54a556ec616a6aacc9b8ad59ab6a5a8c5c6895296c3e66bb)))))
(br 89
(br 139
(br 105 (br 91 (k 5 11 0x23a474992863e1dca13d8ad334973b0d59d96c8fa2cb59ac444d68fa672b) (br 64 (k 7 15 0x4dd678196326e3e3c9426589b25cbb4b167b5a864597f50d679da562869665a8c514d59c84696a48ce5592c9114351d564f2154754485d6d2be82aad22479234a1154b594b3413eb51d495a96d59c9851aa22ac2acd957555455a4a1a1ecb0a929cb549f9a8b9525698ec4c112568b638cec86d2d2b8f87b27ccf8189b18c5b1ad2b5794295) (br 136 (k 6 13 0x6b9ea9651a268d08d4e92e4898c5a9bc1368d3586b574f22d491276261fd71515467b05d8d7879b93a81a8a9933c518f29f059515294692223542cd) (k 8 17 0x3f8ee4ba349512e3b996631d451b3c992565d894c7e96658aaae2b95167627495b54a2a2ab9435254a6fa27444cee57996b917695a96d52930d4a78a1974b4fc2c57239cef66256d51aa4eac4991125c9aa4cdf7426f15e2ecf6338774c93e678a4a8abedbcbb4cc95c750d0ff293787740ccb284990fc3392c28cee6598ccf2edaca58b53997286a520ee57996b92750d4a4de44d8b1ac8b2ed4b1769f176a598cb2a826f21a4e9d40f29d334af28d1a7b33c52e6e8fa6496176770c625a763d8b65dc7c9ba53030c6378ea3db2cbb5913a4a835b54570c2b95144ee06a2a7457aed32274ea4a425daa3a93a7919755504d48923c87b9ca52a15885c95aa2ced372ed4152d9e272a4b55452750d4a53f35)))) (br 90 (br 155 (k 6 13 0x28c792924cd2b9c849b4939264f294b5407a6b1fdaab923e28da2bb254a5ab666c7b27b4b818792a6764f51d5062695b348997695b1c544551e53f8995ecf) (k 8 17 0x2566f564ad9773527697276958d59ae6ccfa941552b222948c6c644d3b4cd2b339074ecc34ad753c894cf51d253355d53a274b9276d52776f586a219b039fd2c5da769594a0ad59e5297a3f034ecbb2daabc4c52a228fcae9787129496b63567644d7695892d6d85139ceadac2a4ad123e99a4b070aa9493aad0c3508b656e232ba5df4525aa4e98e13abaa7eb1c0d3b161a8aea66ccc16f2683a3f2ba5dcc58e065d9033d8ad1cadaab91116e560f254a526f24d5929683692a2959762273d3444e9a25dab5070fe3d8de88cae975f0b096d639d943a59432c29ed2d8b27b6b26a97ced5b8184bb0a9b58454a4e9acf5078989d2e4a4a72d5336664f54b18f134cd7755)) (k 8 17 0xc5a069b0964dd2d3b297131769d8cd44c954995b4accb2ee6a18ed967cad20d4a1075b4553f364c75b93344d2b4ec44ed64ed2b88b3466b644b8fe295b2b92ec56d412c55395a8681b1e6e354bb31ccb13b4ae6ecd18e868d54d5039bc4c95b0a95be8b7334cb54cc7196a9a570d276a1a061ed7263cdee621a94a94932dc23f034ad9a6c8d95c858cad4340d8e5dcded217663a9499a269321aa2cd4b719a5c98e5dcdebe197732249aa4a8aa6d074f45c98e5dcdeaa14a4aa4acd0f69593ad52ecc70cb2ecde255074990d2b529528c75bcd55150d9ad0696a1)))
(br 131 (k 8 14 0x11561a756f54c8aa4c9f4a489a2a94b54618dec7029e6b276589daa2cb92a3aa193147e06958659aa68ccc28586454a565c9c509972b4a44d606499971d14a4a98725a0aac19b3349e264d63e8aa4a3357528c9aa7f138e9274a52513b6a9a26399f1309d6199e9528e8224ccf4ed33475254ac4ed358ea6695c0d1fa5ad4256cd2e4d93467628533a992e4cd034a4d1364c74993b3449340d5667cdc26e6a6597732e3a94a4a8f89aa531f4dd4b44d9ed3) (br 129 (k 8 17 0x1334ad2f03fcad2f4c58ebba7e53c3419f2f6392e53c7c97a6a5863a62d6156e224be3e27f6756d2f4ad1347e96be92f4cc61c752b23a9ac7d15b99114751f2c629e7f4bb492f4d51144d4bafad44f477455356aa8a63830e26b9cbe1a5f50d95a524bd2b4a4b3a569fc756a25e99a769fc55290955bc7557412ce4b96e6394318f1397a56948aaa272f888639a267a272f868b51565bb3ccb9f91353535143546d64da972f8fcb45586f142b717b5a9427b1364a511bd929bbaac455295644dc45564fa278b0f6445564696b2b22296a521ee3f4b9785bcad8b25699a5abba8294a2aab56ebe1b2b7294c18d653c452b4d5314b52925b139dcdc9d867a9e7e56c9fc4c89a7acb95bafadf2b5b8b74b85ba2698a5711456ce0f73b2dccfab95f2beab25696a524d62b3b9b87b474ab0ab9ab3e3ed3) (br 147 (k 6 10 0x95334a9ad667a523453f9d9434b4dd2d09f30ccf093a4aae96d056a27a56b0cb725656d4d4215acf30c9f2564de7a56a866a16b2d5065f13) (br 149 (k 6 13 0x14d9b8f6a9851b54c75b93e6189f30e5aa5a844de5e4f986b52ae0a19aa3aaba5a88adc6faf8458feb79db4c156c755c6f979862dd4b69a5b1f) (br 151 (k 6 14 0x30e5aa5ccca5ced370c71369d95a4f8f64ed9a5d98f37555422b4a12365a274d52b65db1c6799a6388337505971864b98e9b1369d9395454931e5a4b6d2af9354b682d12b56b13) (k 8 16 0x133334998979dd2c2c6bbc447ba991d5aca15b97667cdc58aee4a89de9c5760d7759ca707e975591d1ec571dcde4d459e7ea4cec5899a4ad4cab94f4b6784a6b645d4cb399a999374764b3b5bb4c4a5399acb44993e11a7514f3527688a965a16eb3cc44d95b3f4ed394cc9da6b2d07ba993e9d95b37508539064b8bb9fd87255a79ba7e930936899b5f1bc9e95a4b51fc39371dcc73f92aadb3c3b92e4ed1d4ceae8fb0c3366e5392eb3949ab92a9f5a8b3a3e9f87a7755c4acdc1e6be9f9374d50d3f8a14aa7c3b91f13e4a9427b9d9872595b35896ced8347d164eca1b5adc4d63e88a5a2dee20913b95b35b393f4deba35495a491186b3da713)))))))
(br 80
(br 84
(br 131 (k 7 15 0x4ad1f40d0b334b911328d1f9aa4a94b24226c329d3a948c35591e15694b0d5e18653a74af23db24959210649956952158f410a344f0eb194b255134e9170f1174c52b818c73362737063d0463d5586b5) (br 68 (k 5 10 0xcabb274ad214752bcb7081b28ea9285f4293ac709babccacd) (br 75 (k 6 11 0x2d4b732485936c718e5a92a5b9165695e28d93030b5328a641a7a3b89d33475254b5898338f275081084ba32a7536c31039e8d613a651d626518899aca35699acb) (br 61 (k 8 18 0x55adcb525e9e94689a2e5aaec4b54152e268ba3e4db0c57b34cb16e3a91f43d1326d864f5969b99b310cb3361e234752165a194856496a9be845d9565796e5a9726691f6199627acb98937931766199693a4a868cb8fa17851565a97625a4ec4d1f6199a65889a3ec332ccd98ddc8ba62a2aca226c92e4cb428c93a9374a8c35ada432eaa3c99a3370a47eeaa291f44ca318630cba3c9966a14689b24b932d0a2263bb0ccd4dd2b4d0a3649565796e5a8ab2bd9a45d973f) (k 7 14 0x3c9f48d27487a1a89a3f3525e51a264fa5a57a14108d246926950c9369565796e5a8ab255252d59a28c932ad8e1bc9f192932ad973f10f28a92cb489ad58623ec32dd0b63893669960d22ea5556214950934e90a6c93e5695e659d4da226c73348fa868992a5ab0ccb138932ec21e3e898eec32269eb2ccd1a89aa53414dd114b4978db1349d2526e96c7ca0a965ac2c8731)))))
(br 99
(br 133 (br 131 (k 5 8 0x24d6b4a90a2554952d0445d2547d294994b25d36b524ac9) (k 7 19 0x8924a4ca6ca713d21b95529394a527b2881cac9b24eaddce8aaaa4b4119647d436a51232ee63b8654d5b5cc5111965da96560ef2f28ccd4dc3c334851d51236a4a4b8cd44d4ac9132a483c8564cc3497e1497a2681524b15294d265415952525e89962a5368ea099364caca8ea2650a92a621e54b0d2d2a6f043124a18dc442a4a6d2ab493e93d22465102851d53b2d1264d89b4ba7e24c9b2054ab5)) (br 137 (k 8 18 0x93912bb25a98a6c95a0e4c52d49eee4ad1f4b497b2b0c95912529354c51f41d876b2562570f52d414b58630eef4d1964d57614c7732c1dd4a4eaec4d976b54985e5763b9062da4cae2d4b94392d4ac49d075dd4d25e1e64aaa96a97356185062a52912bb1764b26b2b5bd4c5a90e2ed2b5bad625d871103ba65363f84da5aa88d6bb4f94e4b90645a062d66b4acbb5188b2b89b1cc8b28d0e5cc358ee25aed0337864a8287c5487cc49761cbc9a8a52dcbba08a54ac95c1d6a52d2b2ee6f17) (k 8 16 0x12f52c734b497abe4bd27a1aa651c3c94c1c4be1e25e5892f98c3c132b13352f87c565643e4e21e5acae2e2574125651a5266c3cc983898a3f2b56c5f25d17a5b0c2d61e4bcb1186a31378a94b1795897cae3ebb256948ab50c9f4ae1e8f8b12e62ecb026e1f371dd6753ca79795f51c3691252cbe5632aa52153514a4bb549bace29656539970f94a0e52cb10ab4dd633516e224a5559872f8f8a32c53d256618a7559375ccc35550f2d5372f1373393aa8a7297d062a0ab2e4a3146b724d37371dd6723ca6a62455872b29ccb8886196c839126b12e3694a8391251a6d6b32e2f03)))
(br 139
(br 74 (k 6 12 0x2049d2e489a56b726a13a5cc1c45a5da641d2ba0897a5858cae1ec317258986d5049ce4795ab346695ed9) (br 69 (k 6 11 0x26a52b2caf2524ea6ab13543560e4bad28ab0c8aaec579124b897b48bb8a8bb52b2441d723f9264481cd1ca2a533524d6222707224975a55a5db4c32d4a4b84d8ca41b0cbb32e2a2eeb70f) (k 8 17 0x324992eca525e3cabcb914a3db3434d418ab0c3254649841ef6b3a3e899ec4ce6eb3893a1a276b26e8fa269fcec449364556f2b698a324c49b4e160aec91aca32dc9344c7b1b2569372e50d89a94b134d762e49a96f4112ec91068f8938392ed3619dc1b266993374a6ba2d4a52dcc3a48a32dcd3324d930e6a364a532cb11b2b910747e6a8ab0cda0c99ba535d16e61d24699b261cd469992499866d278b124cc319a6c99241d1525d86224a55b9dcb30320e4b8a321ccd8a88a94abb2de1e296c32bcb743ccd2ed6a15aa32bc5b94a5697266a6c934acbb9b85c96e9716a5bcfc5c8b52bcb99ca530714666c55a6810b16550a3a9aa32d376152e26c931623c95e5c992cb2ed4a16243906d330c4dd369dad70332e2a34c5cb2c89cde7e2525cad42b4b93253649cde0e9f)))
(br 129
(br 74 (k 6 12 0x5cc550d42d1322685c7c15c932992b358ee10e3bcad1e4ac3baab354be3e4545cc4d1f83b0c294975bb545796acd095a0ec35c94a9b9566694ed9) (br 54 (k 6 11 0x20d0755b2442d46224a566abc0d6cd57b4c52ac464b64698d38593e529b2b92a655a221571147e8e55c9729616cb20e568ea24cca1dd572268fc1c97a26651d4ad9a91f17264a74cd1f62ac3) (br 69 (k 6 13 0x2a90a4e94a6a9b2b9146ad06b28d92af2c45795a58b3427cb1a3aa654cae378f6cb12b4bd1f8a8ad9a957252aaa3f0725caa4bdaac3) (br 79 (k 7 12 0x2d4ad324c322a83a5a948c388a173d25a53d4343d0b41e9641d15baa1c8592b87a0e88a2acd0d65396a5b9726c8af13639addaa559872f16e5c99a65a5283a16b109fb556a335625b9729699229da641c976199713) (br 44 (k 6 11 0xb929cd932cb73548d294cd1866999ab516e52962579a65c843a147529575649b266898b4c46d04c925d8677) (br 39 (k 6 12 0x216a323c9b29cd316a569929305b1eda6499366c87f6aadc8a8be83b0c3da2a838429ec8941c5c65e9aad315648c36c8b76a913699962acad2d59a81) (k 8 15 0xaf90e61cad114a50b1926996a6686b365874916e6995e6c95a1d465454a56499a61c3426d6e9d93d28c875ca5e5552f5052d61887adca72b4c36c861c4c8713aa364cd4619b2649aa30cb516a5d18679a5907324cb354d95189f875235698ab24b5136d523e95b0e5e0979ab0c4dadd5f11f6196f535346495a6a96a25d872f444cb898c94a43f9e456a4c893659a8104dc4cb159d295b9334b52b47d29618c9334d530e5e30ccd325074a497c3e7624cc92961642d1535494d2c4fd925a9866acbc61aa6a6a5f130d53d95351d2983a8ccd408c44bd2b47d6e5797215aa316e529724bc4d9225eb729cb942db26690b11f58a26b76987b45497618d9354c928c6595a5ad2c4ad6ea68ad2de7713085154651d47d2b5926a90f4b5872f186569155ab35023b)))))))
(br 134 (k 8 16 0xc32dd472549bcd432556136ab5c9965d88725d8628d415b91f52ccba3c3ca596e2de1e9f8ad4ac95a9696c7d8621f2b5d896a971f99cbca190f9597688a5f270bb56e6a34cd9326d6294b2c19024a8b5b1626ad3206b695adebe283155a493a5b3125d862ee52ab69fb2298a82a4cd6a64c4a9cd69a09f69992b72ecc38883d90a4aa8cb727c4d45b93f1529592bb22a93a1ea0a5ac313645986d53365f131862269eb2cbb30e5a15653ae4cd224af2b4c32eda630cd32eccba0897514cd27ec2aaa650da7549466a95930b) (br 79 (k 7 15 0x1aab121c95332649866a8cb34d373262a9693754ccb354b998c4c356272f0892c567698b15d9962dd86187511aa8b1872d1159bb4e272b2262269dc55319ac9c23cd54c62644e5694a2293d242e5294ed5324d964f4baa54cd61865cd4c94dd4189c1c65475988852569a36495334b53254a83c2c173711a4954be26156cb2e435b265244e222e4cb8aa4a939372d60f3f) (br 149 (br 64 (k 5 11 0x53a8c6acbccd25e66c2c1947d5c93a6ac4d070a3294ab29cb73361e5aa6e42da695) (br 59 (k 5 8 0x34ca0b0c6a99a1ec6b2c57669935444bb504c94b5868b) (k 8 19 0xd920ea59a6b9216c920e89d744be8a33513529ab490f68a94a89887b0e0e2c52f8fcd45ba1649458c2c29307615315366a21d27b5a225bc3d4b618ab42cc329caf6c8b52959a0bf0b13583a2aa3b0c8fadda69522a8fa168390744eba51465a94853569210e5d94f0f47d079a8ab2bcb524e92a262633528a6f4461ea5b0ccd2169d956d31a6b74a93c334911e4b52bd4b6190b4ecb7698b9334cb2bcbb12a669151edaac34596466986658c3338cb2b8c342d2fab92d1865cc2d15a3861956d329444d8655c3d4b8388996b4461ea5b0c51d86d33352a6d))) (k 6 13 0x4ba0e2e70744d4322c58cee1e55a82a5b0c1569dc561e1ec8b2ad3b8f84bb0c8729c1dcf635a7ab789b4c2ad1f6195ed9))))))))
(br 101
(br 105
(k 8 16 0xcd55a5e763d8651d485496162571d47c8ea570b83883aad0b87a26d1056cfd49346162b4b123e269f16241d0f15e4d4da6893540d1c26a6d34481a3e0c879675663f7755825e3a87aaebe4f4cd23a96a528fac4ada98f6274c92b5134f8b9334c92b43aac6170321e89a3e4b499ca5314952b47e1642d2b47ea70d0a19ad0d47d3a4692211ad10ec7722c9e91aaf2049b1123e90e4ea8d726694b5041dd264593e97192349726d1264b8db6924a89129358fa8fc1d5a10a93136b926a2e9269d059c2aba9aca56212b4396235c557717)
(br 100
(br 137 (k 8 17 0x22a9d1619a91a8e849a1649d033d8db3f137071179aa5d3a09c692753529a8547867cd47586aa4a310b45e1a14d03312c3b3a81c355239813b649aa5d1ea526a8a94a85a1a5850d1414d61a7527685a7552a71354086d28c8b26a97116a5868972156941c894eab44e84ec1d5256b0c4351740d4a20e9d2eccf23c358f227c5730d1721d3a9726ca32042752e8387d21d9ead176a59a9351948daa89ac5d0a10b355a51d5562ab9) (br 158 (k 6 14 0x13f51d490ab9fca49f4ecd14949fa96a294128b4b92a76aa94b6053b9ac5c9f935515554fe2e88a2a92cccada7e57d694562f2b1a22b6a533d3f8b851c2e1a5162b27534b4a9659ca3548d6c5aab07) (br 81 (k 7 12 0x24b434ec8a94b4ee4a52e6a94c5c3b8894553f5554b8bccc282a5a9487c562e9fcac9583462aa0d0d3352d2b8bc9c87a2250d554d62e266854d63a4d62a2974730e5703086ab49d3aaaa33c975650a25e4a40d0d11e55aa54b0b06ba0ad2a58b22aeab07) (k 8 16 0x11a47abc7d2169d24c4a6069f2064fa94a713a5ca4a4294aab156c321e99a7651d3b30e3e275774ec8f27c4fae4bb30e2e8389d11a4e90a9f10db992e27d72a529c9aaaa9290a40ca952aacc33c90d3451f4cd031725d9871741c4e867aa54a5392512e6ca9556619e48257455364c314e839ac9e2ad3b45cbb30cbb4b2962671d50535435114560630d152971f9594b93875494b4a5c4f8b92ee96a52ab154fe2e4cc8ea6aa0d2e0e27e9ad2ca7a6b0322a9fa9b332ce8ba2b2b20641aaa99868c751145e971f266a5c1f064451d4545d94b1749c45e9707ba8a0a662994130eb6b5aa6504bb30e971729694c1c8ba2aa0c0eb287))))
(br 135 (br 137 (k 5 11 0xb94ba4f3502e52e51a74b12b66ac324c49d4b9ab3c29ca99a9a24c6573b) (br 102 (k 6 10 0x2acb130c8ba22ad8d145e1681a77871865695488a161a2aba390d499869dd8c529128b9171555a619292ad6375) (br 88 (k 7 15 0x5a422d0a56d045ca5263cb5551729498e368ea2166192c5d24d3a22f031723d529e44a4c73c87a489854d54a368ea225294295a27cc73453a510f231c8b3e90a5696c6946d9aa2a928894ad0a3455aab052ca456d0515819872762e224cf41da28d) (k 8 16 0x47d2981a6a86ae4d109f5cb1c639a2a717248b0c40d3b45d0d56834ab5a25d5632ac9d5c8c326a9d58d5214aab33d3b45cd12aa33d3bb1916a9206a1906b90754eb0cf22629d0a6cd5554e9e4295565c98656977511223a95a52dd466344b91164d53aa90a52248d345562c6ab54972619e4822a45389d63aac6f1562757216755a77634cc8b5498679278b9244d129cbb1355153aa911aa52ed2c6395611a810ec732ad0d5693a2b5a212e379a30b1a43e8de3c89a294da568529e53a9f13eab13ac35c87514a468ea429e4b3d8c4ee5ab187c294cf96ac63122cb1d2d52a3)))) (br 150 (k 8 18 0x1655154927f294d4a58deba946588ab41c7455c44548ee8198e688ab0c3af88531d5637d9d0e2793d51cd614aaa8ea92cf4f2294adba852c0cd12ad6251c295255d68eab5194755d070b0c39e8ab5193d41c9c94a6a4fe2217251d3556a1ca38e8ad1111ad52435255c95b3d28ea094ea385a5c34495906c7558ad2950b30d354ba6654c94d1c79a592924aab58c7c5693b528ea428b1aa8854d4a504f8f6cf9a8cf888d19d97d85ae44994ec717251b0d2e2b49fa56b921667986a0a6b0d31cde13b52aaa42a6ab930ca72c4f313) (k 7 13 0x9acfd111472cea92a6c794852b1d0d344c388c7ca99873b23f3327e28b5330e3f2b23a31e529dc9c5157d93a562154549535146b98e9334c52547d519dc1c4ce1a4cd3d4e5358aa4a0a986a94655151d4d5259589f3464e5c49a8a342aa45493e8d1154ad3ad11354c53e68ab481a960f41)))))
(br 104
(br 137 (br 105 (k 6 11 0x1f459434888bbbba825de3a476d6b70a3334b12dd2e26d8b52e7e28e0f1722a2d51517ca4a6647b383ed9585454a7c58b5455372c93715c8b25cb7177178fa873b16a4f9770b) (k 8 17 0x5ca92852a4ad2c42e4b131c254ad2163e3ea1ab74d926c5a9626c9d9d88d16e88a15751373596a5c4ed1d40d1f6787b26e7e42eb68385c9522ca86a347c8fa869da4c8aa6ca8a2abb9b84be734954454c4515b48a92ed03af881a76b391526e8679524a18f2b39244e60642aae9db12ac96426cbb63aa6822dd3f1464da5c5d91f49946cf96ad4a8a1aa095a274b928c451546514645ab66a1323c87dd6cb45495b4115a5c8a92b543518cf5dcd414685977676751f9691f9ae150a4351154428917353a8a926cb715b4993651a5c97a0651cfc2053749a165d946cf2069ac1d6a505351369aae421d76819464f92653a744ea7a6d1d4276829ead62ac91155b99e292c7274d52caba8b95acb53925aacc34a0a73159789b23e9692d5d946a5b3c8fc55079a86a92dc5a8cbb26d4316e45c7e770f)) (br 133 (k 8 18 0x9b28cab59cc745caaa7a3a92a6a89698e58aacaf156c934eb64352d19269d6f424ad1f23e4dd6f260d38f9064dd6f0a56eee8908ea72aca771f49d2f5052d35556194854f4756484b55e55c7ca7a668ea9d2b6991f53d2b5acfc43aae8bad228c8325a92a3b4362d7f11655dcd4e15743478ab4d90f445171065acbcab49eb64b496c3c23d56b529697b263e146c95069ecf23a9992b69a824bc8596d349c93929651a73494956a24c93a4a95aae824cd2b535495051d698930af92a56a3147490b54ad2551c759307) (br 93 (k 6 10 0x53515192a5cec96a3e99c3c2dc6b8fa7ad31a696a964bd113549dd6c9da3e88c561f2b0bbcce1e67c9c4da3e2d4b19ba962d51a87892b24b515f64a1f15958c91ec8d2d666455a717) (br 129 (k 8 17 0xd32dcc9156afa1f339dc5451e5667c3457d472dd3b95c449d8428fa468cf5aa8d7529aad99f4b4f622515555d54b4f61b2d15f2aaa4a9e4dd2e762964da873b649a62ad3b2dd4d324d352e564ed4328c9b4acb196c744fd6a649a69594b2c65b1f0af4da0e1552c47d5b8c649a6c41ef6ad9eca191e83cec9e9a74b9ba3a234bdb16a5b4cc94763f1717731cb1558b145a7620c5ac544ec9753a2b0f45e8629cee4550f1bd174d911454b526e9e2dcab20c7b14bb4c351710d555434d8b6c583fa6c5f29d5650e77151473262b4d9b864c351d193152d4545398ac3e5617c6496a96a6c4d92c5b0ab5648d2d4c99b89b96e2c4e5499bded6b0b1a699f4b4ac4b515559ac67cbe5794d455367b187648de4ba9655a2e3f2f) (k 8 17 0xa3d2c734cd2d276495124462b0f0c91465b9da3e24b414dccd57c1c9d87d4342e62a4492f434d8d6419371aece32535444d3ace33567bba6e3b89b8eeb1334ae08f55a5d67378589dcf73b04b9269b2d29fa2aa79da86a9d1c2c4cd9da8e12a5899a5f11ea6b70f63f87b4b85f498b1335364ccd62e4b5a5c5e3e3354b1673353d8ac5e5616f5b276889118fc561e15e4d63eab23a9ca6692a3e930a325cb12e696b58af95c5e0ed3)))))
(br 83
(br 129 (br 105 (k 7 13 0x435114ad6743c26c87a1e0e2545718c864492f4728e93111475573b1129f08b222a3cacab47d1216c864acbeb71832236b358cd324b7458a19cca18dc5f5594f44e76cf1299fa7696a1ea394752e3ea7a570b) (br 100 (k 8 18 0x14b256459528714a9fa0e8aab29f09b62c875de96ac87d2b59aab14a449415a48fa6ea7a6ca0a1e9fcac26d8e40d2c63daca315e8b3d852d06459ec332b83da6c52a9a8a8f654a2d3e113692048b27c40912569164feac4093e3513eb913f1155cbc26cab4485bbb93f3d83dcd4cda689d112b8b362ab712f25a93358e6518a35ecf60b76b52d162b4cd55b3c55a8a52cf65a5121572f1e4a34b9294751f53d9e27c793354b0b0cf25d6a3aa8a8a8a54d4fa2e561514ab4dd07aa95908122d569bcbe8652d872dd3723a88a2a95aaecf3b) (k 8 19 0x4a48d23c4692aab04d8fa798787b27c87a4d4a4e9629b89526e83a5621e0ea229b97a7a23e839e4894aa944d8be9d55906c72b44568e25d1597858902a525e1652c7b4ed29046dad2f358873da1683252a31074f4f2baa7e4f65aab67ad44a56aaf0f685821d3b45c3c8790f419cc4191a7b0f62d94f85ad4408b14593eab67ae455a1e89adc31cb3a3e95a0eaba5895a3a8aaae824fd1f41d1513d0e51f565494a93eab9b8ab1564699c5add44695498a2a88a1a448952248d2c6d2548a9949e61ecd18e156b915649b1c56b361e2568eaae821155594649aeec79b8cf4184bd1187a6eb94684e97256aac9333d2ed9))) (br 133 (k 8 14 0xb52ec899264a51d44da60eaaaa8a51b24b12d4b9252cd54cfc41ca5649625a82ca95075c97625507698956acac49946b9ace59c935242b9472b878931469d112cd2ce9f913a4926a5648971ec2c51327f4b8392e52a4c52aed6a0fc6912d428c9348b6730812950b431125292e9355b1c10689a2c9324e92a67555f49fd2ca29458fa569493d4ac9752da59259494a5692b268214a4e95a4f9562d2679d552c919255946b92ec528a34b8a555b1e5a2624bae49f92e92b244b67e4fd254b63ecf2eda70d) (k 8 16 0x5ac7d334acd50d52d070c651d33a5a5a149978cd9dd0c8fa0c66cce1e3356728ea5c7da65251f4ecd383caca312f9596e27cab2de1e4d53d28e7669aec679aa6c8c924cd511a45b34679124d916d32ed3e24c8ea6e24c8b4793ac9364b12dcb911298aec24c9b9f91ecd5484f9526c9a75f1925a92a4f93617da73b0a964cbe561a634eee88adc9aa82cf192679aa6696f2f052b24d597aee1a2d483454878c92d6ee20cb5b594b0fa8e99ac925f0f4db3d8f13)))
(br 77
(br 92 (br 105 (k 7 15 0xc31574deb25893730c8789a5683867ad69dcd54787a5419e999dc852be861454d525c787a958f83d23e42b02953584ba0f8f0854a8f4b20ee4295f4362ca5c7c6b36858c7d134ad074588f8d699d2cc791713565031722687a5247d134ae2e47ea64b58655c341114eeee7751c89a5d0761a2e21f4728f5345d0e2b4952055703) (br 135 (k 7 15 0x13747d2b5596f0342d13143a9af64588ac7d13277078193e5488741cb79592d86a2ec30c343a6e8baec265162b5022d4ad4fb244b52945d2f8197654d294b52f45e162b72f9585ab0c9f89b1c6192d47d3b89a16cf) (k 8 19 0x12e33c7d5b4ad072164fa56818959448b9ed6913a3395246a5d1541d865d8bb6aad42b502b8aba454ad4a4a58697923d432e31f26a92c36964354bbe91f474bca8686a3f4bb98868659aa7497a6692a6a63a14456064fad6aac91354459e97a2e6493e1aa4e96257adc51b64c90a5649ec9f819039d91a27cc73556a16f03366669583f9624551f6c9930333d5623ec95dcdc61a565892b1948d2d6260975296ac70c75290b0d4ae16294b50854b91252b24c32c6072d))) (k 7 14 0x2ac5194a4b89f55b2425d92af1521134fc1ca925d92b52c46492e9894ab704ab349f559468995e5bb6410e1b97cde5a91f43c67558c92ac8193e54a570f83b0c96a1e27ea8b250f4b62655986cf11a5aaec8ba76559293691f44c99988819418b92ac324c4aaae0e1023e8d686c5c2562e86c7c4362f131024ac1d9e4348b255032ad2ed3))
(br 74
(k 8 19 0x43c973491254b34b106925c89265a655adc235265186b69a1614b8fc0d56cf0ca5a95636a6215ecf15f07282559b53241c5b21a51194cf26283282ab234d254b0c8795ed908ec0d0d8fa5683883a7c8b3544fa0ecf2dd1313b074652b63e1062f9943d0572de62795a48d4565623f355353b89a0ec323e47ab659cc321cb795a0eab0d525cab819076192b88a8e1e44ca594b4455f8b91347e0683a5625683a2a9cc0d174461ec307b16e069590f89a16c75a8819134ba8cd92d423e0693a3e83aaccf9b8c32dc16e479ec5b22d4730c5691e83aae6a42c8b2de2e45d4b95c7c4ae2e85abc5b8870833d916b5adc1acb18faae6a959754f52b5554b116a5a7e9596f1d43e8e8b84c68f1f45d394f52b85c0c454892b453cadac963354fd4b4ae3e12e518b645cd53f117034ae2640d2b47ceda6b9)
(br 71
(k 8 17 0x9f90d5292e2a48183c2d46279a61ad0b22e52e16a320c8b25c4fb4e2643b24519a681864ada48a8c4de9696ab64191a9334e2624ca342d0ecf08ea7687a82ab2d60621a47546c943c9720c8b8984993ea092234913034ad0d69b3467ac49a9255596a22c89a3a8fc0d1783885957034351767b0c09bad62685aa59e33c6d8baec8b9b20a551b2463c3c8d2d61611b0f22e9d99e85b248a91342d1767ad576444d920cad13a3b95ac92349704bc3cad9aa4b2d13eb561887a0e47c6741d172b4fc95a6e87c34a95592b50d0703dd2c976195651ad48ba3e41d3125d866c98f0f19e4d5872d08fb5556399063da2e63cde062ac9e90e33e27031864ae1667c35a6b9)
(br 68
(k 8 15 0x1572f21c86a8e061472b47d0785852c349d20626c910b41d4689b4c559a6b715634d6eb114640c86c4c816490b4b823f6528b0a64a14868db256557d2568f864ca50b545455061a75205a6cd1a68b952bb0cf4b4c94f98e5b95e43c8fb251610d81b25372350f8982946d2b61aae902c925cd912ed55188b8ca46c3c6393e8b86b5570a455251f43b8b688a961a40abac95d92b10395cdc9fa564091654c7d0755892a7b1722f8503bced112be2f5d204ae8cf21c8b2acda40c0c4e95e5694655c35a6b9)
(br 65
(k 8 18 0x1461e55b0c54b34b50af34cab649b244d862acc342d9b070d328c876496e66a5c28cab649225b9325d902a50d32ac8fc2e1a15e51a049f1de2e47c436d66b52c51c2c83aae06cf052b250f8b86ccac5692f95c7d17618c327d1799a0e09964c34c72a5170c74c94acf23ea5a226c88d26a548f695ad65a3655787b0e261ab133654644454c7d0755887c5ca9055b3cc396888a95930d8584e91b15156a51568bc1c3c8ba2b585564d643a969e93dad8c94b69e838972de26cf0b744c898fea38787958caf5a92b2acaf1ae6ed50491ed3e5b8da549324285ba5a8551883a7d3ac712b44e1e51a6ed98184acbb3b8cf45c5c45d152153a5795a51c3421d0b4b95e46c0da6b9)
(br 62 (br 92 (br 131 (k 4 6 0x58aac6ca8c30ca344e1e8b12e55946d3) (br 137 (k 7 19 0x9f1dc5a91a64aed0b12e5aa1e64c0c8b12e5aa8c28cad86a06d3176818b6318e64594640c9722da61713e3b9764594640c8b6988c3250f5d92e5b89743d1651897264a3698bc1bd3b8790318c731eca35a99225c9928da63b09f21d7685a062d8c63d8e613ec9458b55190d6991c27681a7d6a3c85da74c756d3f33c872d4852dcad64932469165192e14656c351740da66b) (k 6 14 0x10326252a2a25a8715cc74dcb74ec7787a4e24b0f2d4ab324d3858d3294c98bcac3c89e264972acd64386b15687566c25882ae966b156872c55a18eb12ca8b94a6ad2d2f958bb25cb740cc334cef1f))) (k 6 11 0x1030619774b358bb2ad0e3256940cb52a59a58c7c2d66252cac98864b3c6d25eca4350a4c445946979a867a624f92e49186c92a56a52c4c334cf558872770f2ad86458ab22da707)) (br 59 (k 8 16 0xcd2c4434a5649624ba8c8b10328d92af0974c546b508d22c974ed9223e98b353d41d264f96227d6ad314ab72264390d2dc9327da6cf107699075a91f64b0c4359e52aec64a7695a0e89844d0a569134dc7f52a0e85b2463a1656a5cd912ed513e95a2e85952b55184f9525193b0f25e85a2e22c8521d4a5793e51b248b99e5498eb55d80f313aaad46d354ad09ac4d2b5a95b2d618b717635a26a1a568384c91ab119eb4c4e3f1711a4ba0467a164590e2b5862569d5bc0c2dd0b4e95a51c35a6b9) (br 56 (k 6 12 0x13145c24cc381a6a30e561865d9b62e2acaf24c873350234cb14c49745c7c9f0972961a988bb8f8854d49d2d4d7130d69890f23a3e2289e44ccd28d0224cd930d3e09d3786b46956c33651707) (br 53 (k 8 17 0x12e8a90ac9234d507945d3e9fa065493a639464bad432ac2a7a9a9dc3c81b4c648f240c798a8bb3650a6a9314553f5a8bb4695640da72b0cf27cc72dc9789a0640da60a381c554d4fd573714b44e069fa2e63822d2e61c0cab204a931ec21925ab0cbb1865bb4e9e18eb152d2f95c7c15e55a1c67818649a7034b91611a458da64b0cbb54830c7fa597645b4e2e33c4ba744b9b264a1e69ae4a085ca5cd39a90b0d899032a49f8fe4b96e4fa0669c4cbb9b85190e89b24d93350b11aa29032a61ec311d47e0685aac1fcc32bc9781b4c34c8d6192e8b8389f2dc8b34c618c93355669917071866696a22cb769cc656ad) (k 8 14 0x5597695cbc2acf359186859765594b4be56872c429685a4c972ac8b30d9a192ab33c5599e64b0cbb43962ad0871fe1e5a9926a91a5d9166985aaed0316aa330cd32c84fb3c2e5466991697176a513e4592e69cc44b8cac28d325e6a42851b24b72eccd52c345b9166998645d771f56c4c2c90f618972bca36995630c8b12e5790251b4cab2994b1862a4b15594663c3d3734cbe34ca922c8110f61a1640d564588b698d33291c40ca911e1ea0a6e5a92e69cc433d593361ea59a658c7d5b07))))))))))))))))
(br 129
(br 105
(br 83
(br 155 (k 7 12 0x1132acbb09741d56a590795d1c438b123ca0adcc711ebdb1f07559635dd4f959772310e2250749a4650d760d63fc1d43a5c5c1a4bb5bafe559174f94147a9e2ccbb5792d4554d282a7cc45f87cec4f9771ccaf8f97f8b93f535312c61f0b) (br 159 (k 8 17 0x12b1969590d2e69f2328aaaa6b3116d53e469da8f1512d858cb91a269d97c4ed414e50d16b2ae530f4545b8abb185ca1a8b52d0e554999dc8d2d2bece21a57c8d394c52d4769e2536ba189db26a1aac6b2774b89b3c95a16564cd12e57936b11371352ef22bc9b44f0e23b2351d0b6890b24d3527ccfa7c7c4e94f1ce464d63e8e93d44d9b52c9b4ed0b5c93d4ee8a32ca5c7cb4ae74394c5c4d46f8791326ca5a1eaaa1e8e297474988edad835b89b32d6b52e2f07) (br 131 (k 7 17 0x52c8ea5287a1c899478787e2f92b62d733fafe47913bb895a730f4748f4a68651c8fa5a3eab0a3cd62a4d53955e1e8f8ab16c8b8ea52cf1835cc8edac8edec9ba38cd4f656a7b0c504c394a568ea268fadca594b9a8a2cd6829e94350653170aacc53923b35506962bb414a535ac93531c5aaacb95884aedec799ebfd8d472c2bfd2c5cd3e7a4f49eca59b23) (br 135 (k 8 17 0x42d3b2528f91142d3b4d6628ba242c495335134d14f5fd6732eb235855b3767234894a8952b3355d4b558895224593459a25487334bf2326aa1a7219747a78cd9d85362666ced1195a3e28e8fd65675d4cd91858997358b9414ec32e829cc8c9da472b47c3251c66c8d1722666cec4e2dd3b4ad1f28295a772345d1245d3b2fc5415741446629ca5a94a2e8f96b918762daae2c4372545f21d1655d6b45e1626296c4e76cf) (k 8 16 0x95a3b1542ca7c8c9723a66d4b4ed1d89a4608f5acd74b31c8ecec4ee2a8ed0d1313d91c2e9e2274716b434d6459572342c57a76a1ca6cecf24621686d3d9f572dc51c5f42e3a448bba8e5bc754d56662a1a5a2c6a3d6459d2e72095436aea4a86a3a97792178712e5bb0e5251c51d56cf4b66a4e5352ea5a9398ad2c8a9329495ebaa6a8ea5442aea3aa2a5aa6aa7ac494a1acd91c7ca7a8653caf2aaa1a26cf296b30b5d0ee6b0c566a2e5619e8af33ca5acca5c56725a4cf162a5c54a5acd358f857acc970b3aba8e52e3ea1b3e521ad6b22cbb2bccb0b19aa8e9ea834f296aaaa28aa9e9ac7e4717)))))
(br 86
(br 102 (k 7 18 0x28a5aa048b8650f4b5308b5008e441102149445ae6436e041ca84b113d5aaca2d54514a444a96a429264788f1485aa8a294896219041eca50ad45a94285514c340a1a2631d45d290f4a12eb41a492447e7e67a0e9190745c67d0652509a45096e1ec7f2cd3e8399ec90a0993656550a27c8f3a92a89) (k 8 17 0x2fa46ce5312e5292ba98af2b0aa215d91ca50b45e8395129ae95d98aa3850c322d910f48d94a834528b0d094ae7024d53130aa2187292529bad6d2a0a921449d13a15194d247498ad5414c94169569449b3750b367a6e236a29bd8d4d60e33cb5abea3aa6a09369ac1d174acf40fe9ba9e6b8b9178f891a3a8fc1c59987171263f9565993c97679174fd2c59a629f8a096ab759c972628dd1d4f679374c498cd52b879374d5391475bcac4ad3f4c56e6199f1d8394f344c326b478f8b31729741c9b8b34ea7ccf8bc4c9186f24e2e12691a6b178f89c9720a86b35142868624e9d43e91668a14955b8459330f47c4ec5d3e22e61c7c55a3686c4d070bb4cacd9eb1))
(br 101
(k 8 17 0x4596e6895eb159c6b0faa79a2cd28f131662acb33e843c815089889e59cd53a7d5b89b2ccde0deb126cb92ccb7459a251d231bc8b3452e2c69e57c1c51d0f5e94743cb313eb12e54f3e94f2c4de42cab2ccb72c5a2c72160b19ca3a95a5b2342da31f1365989e90e58a7458902a126ccd57a1e2cc5997657a9e4a6ce87176598df3d05751d1f4e94215d1f59d2c599425cc4d2e28437accaf2c58e21e9d2bc579768fa5c89a856e1925e963354751b19a58ca53f17)
(br 104
(k 8 15 0x13b5054705991e3bd06bea3a771b15347a7e95967234b44b56e4e4b13350d4752d52e462c4cd85c7c26572649861bd1f589765993720c59e728ec7cb3579134751f3f91d438b344d1f5bc5c52e56a1a2642c5655eb7963239b88da5a91cdebe48d37ab92324747a782c67286a5b2325ac1aeb1d44e3e136899673722b1f475238bb1c4451595a5a8f9592c5671599c96286a5a66c7c66cae470f14b5045b113a0c6e6e59d4744d4b959398f91719aa5cad418e859d2a58a97391d4579664e556a3a6ea599b5512a959629b99ab54764707)
(br 89
(br 143 (k 6 8 0xb733c8aa63234750b15e1dd076793e4ae16b50bbc8d6a4fa1645e1c8993722697112cf27e9648d765dd9f2be1717) (br 131 (k 8 17 0xb7a371763d2306b2ac9bb7a1c4d957835fc972dc10f6f9186f2d6ee21ed64b88b44d1b4dd6e2449d0ec972469ec6c8b26d6b26e91e7e2e22cb5bf9fc0ff6f1ae46c7afec193c198963d8de1ed6ec18b760ed61fc6b25d9760d573f0ae10e572df062275f558863fa3c3791b26e2eaf02ac8f22e87159a8a5cd63a9482e4892c48b24697354a62e4a56b57e362baa0a2e52edeb3ad67371c09e7322c7f23e979f22e3721c1ac5ca2d7b4a91e48d8caf91862e2f354c52948c91c6eaecf) (k 8 14 0xa1d7d3f27a669624d53989858aee869f0b99deee11e899dc91256ce2389e912951dc48e7a44a649f4391b2973f58c4f4894a9224d51d4cd0c50c9dc8d2a4cd9c5ca3b138bb3c163414a9224c8afd9d138ba56b72ce2372317743287738babc8dabe236cfa1a46c70872be16259561fca5a7a52e264a8671ed9a58a7c8592a26e36d3a86af2168da96c78b91548c13c5f61c8f27cae257232ad3b3f9f4a094c2b8864aa641fe76c1c5d6f37)))
(br 77 (k 7 14 0xc3147899630f1631708b5e99258986558b530cab47c1c2271730d7a5da5ca09862649f21d135a8b55eb1c2d4ab66abc61a2611eb522c47b0e0e8f9438b817c839fd0e1fcf71730c8f08995cc38b9571f4b81ec871fd1523d3a5a9071ed2ac312a9916948e9e83a26a189544e3e87c5d8e2153b45c4aad55eb9) (br 74 (k 8 17 0x2dccd2c49ca52bd19a22f674f54b44e7227493a484795f072570f45cbcb2b1f948b71d4b12c847adc772ac6b24cf2c30c754c9318eb19c93a4e4910f68387b498e65224c5b93e7b3cad42ac699c8b72d4f27d3645a9865595e44d6e2dcab838b1368f69911e3f92e8b1262d45aa3c6111e9922cab8383649383a3c8397c479dc7f618c31570720c678f8838ee33a3c1e87741c875aa4c2371f50cee2f91e3398f83aacb167883b0d370b167c7d2e30ccf23e95c8c8fa1e91d1c8f94791a571d08f61ca49bc2d8e4ed1d20e67a2d1f08f8384e60f5b4ad1b8f91f4ae1ec319e44a656e2168f47442e3e8391e995784b99e830c7a5c7c4551d8d887a598b52d170727645c4e2eb9) (br 71 (k 7 14 0x132579568715e48d158396f3d52c61a3e6399e5b817aac83a392e20cbb4ea2233e771319a8989f41f0e44c66a271f43c66a268d8f655c1d8652ccd18688c4ef243c49c1c3360e87b0eba31c61c1e9e4f47741ca599a9ead68220e3dad46d235321570743d16a1) (br 68 (k 7 19 0x2d28318e5796f0747c589768fc4c1fd8e4fa3e10d4d68288a76c3ad68fa2f134f56e668cd1ad76575627d03493f135b9065d8d65790ea599958a648b06d5596233d0747d322469da1699a78b747ccf4588a99e832863ec1d1f0c92766a9ec4e2eb9) (br 65 (k 6 11 0x5ba642f562214d54ca5c20f174ba1e45d8e9d13a469265aabc5c96a44d6e2dcb5878b721e9383a3e25c7b41d3222b3d0b18a90e7726f4f47d1311fa5c1e2e27d16a1) (br 62 (k 7 17 0x970972ed0f31cb74c91a5a962459174e846b3d0f55c4c638c72dcb13b8bf1f16f2b02fa2c8d5592e4c85a8f258cd53b0714f44d176392e44e1e22b131ed7325c9ba2e5f5b889b1c4fa7e878beb79588ba9f130dab13363e21c9325cd621ec32c4ab1263fa2ec707f89a7a58adc3f96e35a5e0ea1) (k 8 19 0xa13344ba1e6396e4e9170978ba1e45d8f4f4f463cad431310ea5a7a898992bc22d0a61a5cb22bc98a869d2995952d3d2f85b98e4bb0c408fe578af63ad43a87b5a8da9912e878ce2fa3e3fa2c5b8e68f8ce3f8da5798e46d5b22ea3d2d2e4594d430719e8798e25d0f1fcc72be3e958ab1fc83a3eaf31c83a7a8991697509ac3363e25e2624cc725e0e7116e4e81568fa72853559e4398e2756f134f4b14c83252d42a7a991329d308af2dc5796e9d24e2e20e8d619594f46798e4e917135a8cd10e49ae4bb2dc9e99a4f5139c863a1e5893e873365215f151263595f0717cf25cad43a9622e8970bab1428da46a648f91a6693ec320e8fa1e3fa2d4277))))))))))))
(br 103
(br 100
(br 101 (k 7 13 0x234ad14a294812e494a36b22b4d6af14a3edd44faeca90ea8a8a92ad0a246754d485568ab4346f22d4f52a8c4f8d1458ad4b88b294824a4ba205292ad464d51f6cd2c45e6a8d88dd051743511938a52154f28ca734468aee5b13) (br 92 (k 7 14 0x294538fa4391a24c8d5688d294c72acba4d51d46d2d4cad463a14428d64ca2c1744ed4b96a7e55a371321d6a9710e04922d1735876418ab2fcbc97957678f84fcbd6612da7cbd1149c5acd4a7ace87ced1789aec4393221c7946855cbc4f21d074295aaf) (br 104 (k 6 12 0x13245952651d4579528514e428b344d0729c852a5468d15e51ab425c5f49cb72cd0747e3628c9325d5625c93638b4adaaacb591625615255d56502b5) (k 8 16 0x2959a831270712d47e3640a1b13226839412959aab0b545e0ea78b514c6f46c8153d178991386a8c25caf31c89a0e93359295145b9d8cd44c297295a8b52658e833d8b58590d205292d4c751846c34734a48110d11529549f4892941947d1dd8594a9eb54588b25c1e4493ea6489112d92b4cd55a9c4694e22d4a1ad324f9175185a93e46cbc8722a8eb3513132538ab5ac7c9aa8a89c5cee4bd17132548da4351346917669df0a1d54507da4a1aa50fb35051c3517529411f66ba9117528da66e151226a7d0ea8d0e23d94628d1f29ad6c225255ad48992643aa48babc5a8ea4494acd0818ba8d5a0a8cd6963db1c5a95266aac4567691a3f1b0a34bd6a9aca60eb3))))
(br 135
(br 101 (k 6 11 0x8b92ea5244d113f54d2cbb129434ab569a249c896a8569aa86d051752a8c30ca7345464f8af4592214b291a30d2ad525dac42b4d5619274e5514fcbecc52d434d5a097713) (br 83 (br 137 (k 6 14 0x18326b474fc696d72f16325a93d0451cbed66b25f9b0a8aae5eb1a3e93a7e147434fe838b11fb5a5ec5a7e5b2827b07b30d839aa3ea6a5e2ddec51e6a8fd2c9fa5a5cac33b) (br 143 (k 5 8 0xf76b2ad7b52c4995661c8ca1a8a1736b1eda798a5b0b0ab58887b298735) (br 131 (k 6 11 0x4d54d51d394ec98a86aa98e5a8c35c8cd2448b2d5572f2729aa772717255a82296ab63c8c5ad9b5ec7b2ad3b98ac329) (k 8 19 0x49cd76b06bb5b779360c28ed7ab58c94a46978d12b42385b0cb5ac67b127b5a46b1a2c459863de6c85aae4bcf77b2634b12f52d6b35b464187b5ac3e346e291aac5c94b42d452ad5a2f69dc9d154b6c2505174553910e51962bacb5a343216a58b12bd0d4595619a499eca352c5ca968b42c4b472b8aae879710e2c4b52e51661af630e16a5868cbd234fd4b55825da256cbc45c5d3949c56cc6878b33eb19235ed5e6193f52d5615689156ad22a9ca2ed1a1dfc61946a68b945b364bd3f534f6bd92f55d1748e164fe9615e66d156f29658ae4c728e8773)))) (k 8 16 0x2c37942c871395164e96a2ead0b38b76b62d3b56e525594b1325a8ab61cbcb15cc1c55a1a9aa8e9d90d5065e98898a5ab526496aa298a96c3296add1c5aced72504ab204992e513132964c95a2e7591771352d07226a599aad5a82ad9aa59629aa26ad61c7c98a4e44ac22655a0d63dca4ab11655986b98383da0eb518e9907b51cd611e0ec3055cd56a2ad86ad8f8b530c4bd6a619329dae6269514b2bd8b58e5e9da722d6205565db425bcbc86d1d3b899138aa2e1565d96f4151d0d055e5c8bd9c47419af2236735d0e4e9182ad62518af31eb25bd041635951cb7a0cbc5596e97a8e9dc4c5498e2e90251b425bc542da5ab56824bd474ed4baa8c7a8c8e0e5654b4b44567286a5b235163ed1)))
(br 145
(br 101 (k 7 15 0xa723c97172568ad2dcc34b8975d95f3d15f5913c579a2294b32bd728714a56a8c528ea4e4b98aac42bd535296e6c9522dcb32a4af5c875589e42c47921d4a2c5224792ea590d3548ab44ad51852966b92b5b2831071464b9f461a08ad618a9454ad6894eab) (br 89 (br 85 (k 6 10 0x4bcad34497adc7714a5a99aa72ce4a9a244b1cb1ad6afa7e2a4c7294b5b3c9c4a94a54916489754bd4b46d6a4a59b0716b31d87b1907cf8962f9871f) (br 70 (k 7 14 0x49d3f11c7729d172d68586a95ea31768f55e4e20caf8b8b92c65f6708f46f1a24e47d9d17b0962a5e2c4fececbabeaba2f7f155a0a5213d552455793d6c43868ad4ae2bc8f539298bc7c2be66aaeb59491e5c8cd2bdaa4f5735863707) (br 60 (k 6 13 0x35441d1f6aa168eb64912bc4ab1caea82cd08f28e4eab8ee8ba5e236a593251d049ac744f52647932d54be0e4bc97dad7b46d0bb98c323b27ad94b2ab354fe3eb5) (k 8 19 0x4892a66d5459e2eada0f4123f2d2ae8b87746e7e1179e8ee689644fd0f6152cc7b39674d56152d5f55d17bf85ca2d752aaaf27b1b8393530648aaf27ad92f52d354fe3eb5172638d531cadc6cad5a8f43395e9691c28d415751622d2d3e8b18b9a218f395a44912a40927292e56a51127ada0e8f8a325e6694628e37072af5b47d6a5b0c756e4e16f27b993b83a3e2cea355d1b2af5b2529cc1d174fc6ac7d6a6f)))) (br 83 (k 8 14 0x3b20e8328cc314641851a3d292e4935a92e6b05b0ee525c88330d0d204b9a786b5358f58cc3b3cec46843962852dd7207558a8231ad4812dcb94782c56a6551b673177315e5bc7e5215e8d5ac5ca0d1f86a2c5790620cb95869e618832d5470b2768f8cd359635bd47217274ed064ef460ec83cb830eceb5a972f5bd3b07347d6a4b9b29dcfd27c58b525e8f916cdbf8aa96fa6cbd474fcc58be61c7ee624eb531e0eab) (k 8 16 0x264a92245d8b56186b498f210eb531d0646ae4d19065ac97ad6abad51730ee612da9a3a6aad45dc5c6ab0ec20caabcc56d4550d2a25aac656eaf3551d3f2d658ab6a5cb69e11a9945d122dcaf2ec930af5ab0cab56c7c4b845e2d1d5a8a5a5ea6b2ac5955536b3394750d21a8ecfca594b5a90b2d8f8a32b506d10932bca35a9065584a90e97ad48d15eab5c8245414aaacd502a58d4e74b4ba0aba9792f52eaab5162a5a4e97c75a307))))
(br 150
(br 90 (k 7 13 0xb942c53e5e1ec42eea5bcbd5a2b69658c7c4093147e365597d59d3b5cc4c97a969e8a98988742d462c29e8e444cb68590e7b5b5728f11e8ea4e28f4f8da1625e9dd0cc7d9e265252f42e3ed111d53ec6555638991352e3e47455c4d1fc78a31ec8b4388fca52724e51df4c785a9c51a7a292bed053589863c4d1d4452946e5ea5888a3b295867e2372f52e3eb3) (k 8 19 0x4994a27a82a3d7c49a44af28c47e8f4b10ea694e658cba08b92c58610e85155a29715a3a893214754691c11d76578b930cd14b94442916488b730cb94b847a3e65a5d763458e5b2264994a2e92f5d95e0b6a6a166b29b1314e172a92ed865d0d1358c365a1d2e6511f5ad76519862bcb72c4c72954e22651aa4a52c59611a855d555515a2554a51dca747d666f1525890a52972488b12e55e29491264b12e4d14b9e4438b932cd14b88d2c4b93455e345462c47563a0c0fa3095a58b2e822948d14a992c4ad245665c916152cb23cb12ccad61842a954e0d665a2646a8a56995a2ab))
(br 160
(br 75 (k 5 7 0x47b45130d28e2ad89aac638c72d556a72ceaf8a52de4ecb) (br 70 (k 6 12 0x1aa49a52b320c345524c8d149ab28f08f24d669551c379269c8931bd3f5491b54d32ad0839be5249a9c5c4b254a946894e32c8529cad528216268ec9c7751c57c1d26ab) (br 65 (k 6 11 0xaea0f290f657b1c4d51d6a8992bd8e94acc9524e8aa3ad125257932ad24e978b58384f6268e913270795ac1d6649d0b43515475a20b393c4c89d1d075455a36596ab) (br 60 (k 7 17 0x85a0f295bcc705341c549333d7147737837c1c531defa2970714c7722f3d49895ac84cdc4a9528a59167d9aacca1a769c82658f139788993a5285a3a27294ad4992c60e8688916e9a9132f16a42d672c67a44c9c4d56a459225889aa543524c6d2d4a554c1d66ab05195d554a95ac9d47838255572789a1686a2a8b9555167211bac90729e8e2cd6eab978b54ee3ad1085548da689aa224a752922579b2cb) (k 8 17 0x4c57950e3647a7ea909ea5f1b4fd5239176994e483ca422c2a48a8ea54993784a9524c9befa2970745d3f499392a49952961ac8d531e6ab30dec9d2f5492fb4ab218f279cb4442d0794ade2158ea728e93858c9d154e52f2b60e19454922952d449cbeb191e97aa29face5b8ee83ab6260d133c4d2946c254b18d91b89c9c9396bb3cfc2546d2955222d6b0759886ca4d941c4752f3388683a4ec7116b5538a527c8910489a14b123642aa29fa8c23e269e946d92bd96ab)))))
(br 90 (br 175 (k 6 13 0x11d49d5b2ce9fa771323a8ac7c47535b991d4d63e93b0ab0935839359eacc9aac29ca52273074fd669ed2c8ea2a49e729eb4441ec69fa36ad) (br 180 (k 7 17 0x44d071726395694946a72eab1a0c54a729ea5241d728f1529488d5f51d2145d5ca544e60e9fa7ab32229ea524a4aa9cab4d10da98f7135553585c123b9957420a04f223a469e5534aa92584c75bd53548c5aa6b0ce53d4551f68897c5d1347d3114797a63154757355) (br 185 (k 7 12 0x47c6a95663acc2ad669544c4d51556483ce54955a9c9a84f9e56717c5d9795947cb34a9174567a89ae41e53f2c639a9e8b28d4e29c8b58d0641c4f50755946a74a88ea37074f56623e8b9673f20f1b569394f5a34b) (br 190 (k 6 10 0x16131cab2628ea6ab92c247d635d69e61d7558e0e8dd2c8ea629a89ac1d29a5acc41c31b1a36ad272d1) (br 195 (k 7 10 0x49d6756d0747c47d276a9314d58e4d50bb7ac2b318b52556b08abb7a9c4d53188a2e8aa3a29f995863e89ae44791d53e3e898ab22e0e31c51dbd614a54e27689a370747c94d8566525594e53d6889fa0e43252329325c954989325caf294c6d5b4b) (k 8 17 0x3129cd84d520e9eac22bc9edd56322d7227645ae56f31d4e475a2831154754e31d27599618f8774f6268395eab15e8fa2631d4e9723a9e93d9491751d2f41c9d93c9d8dc839fc4ec86948c494b1ec617c94946a71614a54e8f0a353a54b3344f247d0713d94a9cb33451647cd1173132de94ac2a72c256ace7e47d073448fa0eb38dd2c83a3e2232f47d31598c75856f5391f59d3f2b68fa2c9ea26b0ced721298fa5f630ad94a7b75286ada3e898ad59cfc4c60f1ba5e6c4f5314d4d1acb1209f24cf2832ce93aac97604615c9895e55227ab94c89ea62b913d4c5729923a97e249ade4b09a35915a9eca69791)))))) (k 5 8 0x66a9c4c63a94a374723a94c7c31e3e31e872f0d197a6a8e91d89a3e4ee3707)))))))
(br 101
(br 135
(br 137 (k 8 17 0x4ad7b3d9573358d4155c54555595592fe66d356347c58682acc9d575b8ab6389d334c755c83ab2a6aad3f6b24e9984b8df774fd079a85ba0f35a6893d04a6cccd155d7c29e5de3e93a5d9b63d4b4c66ab289ac1cb7b593114e6c92e25e9ea5cd6b217293cd50723ebe1aa5bcd4cda6b0c4fca5434d59990d31e6214eaee6c459223f9b25194e639436b60c25cfa4b1924598c519bc27cbba96afa5e6649cb153aac518d93262aa68d52e60e98b0e6b47) (br 102 (k 7 14 0x93d04a08b69f30c50656999868fd7c95a628fd344cd3f8aa4e8fd1c2eaac9e46aa24d914aa9a08b6aab41a6a2210247a1aa56148555663230c798923a0c2c5166691c5ca5a7e83844a9aaf2828bcfd63a28a4a9c614cd17528b195f5d434bd6a851912ad2f4a122ea0a96eb29) (br 88 (k 8 19 0xa908f54867639764355e2a5592272214d04c4a1a94a732d14e224751b444a955e4a50d23d5229ca32dc44a7c8f6384fa2e9196e4d91e7d30cd14e9e429c9b2955e549765b8a32dd8e3d0bb2be821ea5a1b47b10cf247185528da3a97a4293a15e6f274d130c6a1e4d52f49d268a322c9b2449d2ecfa8695a5108f52d522249f6397615248a3c52adc3e9a26193e9d0b72babe36b1cf25b0de4d8ee3fa0e578a95b8f616b45b76cfa97471175f4fa1624f415a62e8318e538a727cb730e5627cc3838c722caf28d124d95aa10454fa86b1e823f91e5784350aaf999a26194eab0d145d524e97651d2745d5e156af3b861abd4b3fa0e1470d2ad4e8d) (br 81 (k 7 14 0x6f32469234d50af3792c3795c37ad631c8f3e86ac8da2ab2628a8ae9394e29e0e29e4dd1d274784d64698d452d4bb0c2674f41d4328683a539f20e94e0d4ba38ad4ac95c1d869f0bdbcb1e578e2648ada979b26a99e0c4694b232b82bc8d9b5ac7e2bc3ca5c52b1c96234c9318bcaaa93d3d434f88f27c9761c5c8b98e49d1725a9731c4490aa7b38a5554d5c892349d294c6b2514a7a2ea5356eb0b) (k 8 17 0x15e9d23c4e902a72341ecc32ad3ad109f184c33453a3e9aa42956b922e3550d578af5589f5ca948b10d529126a9a25c9355c45c9aa3e94a559b4a74347720491a3ed14ea5c21aaf2ad4a2bda2910a0a1ab74e91a559aa529355cb645054f45d4a6a9a234572c714e1e461a7d3a0f2a73fa0e478794887b2ac5594e27586794b86927c8f29ca7b3ebb86e618ab3c8a723c1f22c4bab29f3f58d5205741d4e68972549e4559369d28f63638b91725297a5594e47a746aca723d3a9faa4529525e93ac71983ca9c344bd53aac6f14e7f41c559865ea5c9195661aa4529aa6892345d7f5497a5cb1c8230c29ca53cafe5ca748ba46c7278b918cbd30cab41cd91bc7f0a91d47d6197a55a9c51cf28bb1cbb4b)))))
(br 150
(k 7 12 0x2c4bb0a9a374f30d2e93c4c55a969ea2651d0b48cc95492e42c9730d465da9c5294e13943973234a6ce2c456e4655d9c9194b3d93abc5d91eb794e30c5ca931d4a63e29c9ac7e2644e7ea3a7a58adcb795e49ebe2bca651d2325d4e688c2aaa54b125cc8d531ec9fa794f3463ec7)
(br 100
(br 165 (k 6 14 0x5154f1d4a41869d3644e93d1328d3e4a51b3789d11f27ca11f4a52b4c34ea5cd94389aa3a99a3eb0a75454a54f172569196f28cb954e6b07) (br 81 (k 6 10 0xc34ac20529919063793f1727e4fa5c5e8754ea2aa709f2acc3a091547527aa8a72528d9725594aaf1fe4707) (br 137 (k 6 10 0x9fadc95a36506664fd5f939274b84ea2b358e9b3070a52673f4eadea9827cc39aa3a9d5cc5c998bdade93b0eb1cd6be4d53f8bad31f) (br 53 (k 6 10 0xaf48c6f5bd4f41ca74fc4a6468a9b257cafa8261cd51b26b23177298bd64a2a9294a7e2eeb2986a9aab354a6b31f) (br 46 (k 4 6 0x1274a42763e1429d8388b5397687) (br 186 (k 5 8 0x20e8b85c591bc0f3174e9b257886a74b92f56e2aa9d3660f59) (k 8 19 0x10745ca52e44553a3a94aaf0814eadc46956528af4fa148b1125294e2ab354550d21b414ea5c5ba0ed914a61d4e48d2908161cd423b234a63f674e8b3a74fe0fa68a750a2dc9f04753abd161d46757950e6aa2a1a8aacec3afaa0886a8a8ad66aa2dd07c8a752e2dca522ea727c8ac1db215e53c5d5327cb7246b3c7d768726691a9e95a7e4cd4f4fd4742d0d20f2346c5dca6b25552325cd906cd7d239a96994d663f83)))))))
(br 145 (br 131 (k 8 18 0x6ad548f94e6396e21555294d55787d29c8b3fa843555e4d4d53fd045290a9aaaa6a8f431e3e344c3578873f91c2863e1031722cd130d5e3b8fe5b98e5110e5b94e1f8a13fa3e5b0a14399a650cd28e5210a57a8ca563885296362bcd931daa6f06aa9f1722cd1578fe17240a9485146579233555440b5542791aa2bcc72ccb7a0854e3eb3abe3fa74af438aa9ab4f0ff5f2be7a10f4f67d1f5fe961734f51a5c6396f1bca72379f3fabe344c38f8a530cd157aac475554285799b55328ea57c94c7c58abd4a2bdaa8d) (br 99 (k 6 12 0x2528ba749b19aa90af43a8ca789ad3c5f57a3e4794f26c7f47cfa18d0b53a8454895d04bc9b254d3ca71474453da7c5d426f2bea7a96345174389ac5ca73463e0df4f51a5c29cd1a395eafa3eab) (k 8 15 0x8722c1c4b321d16a12ac9a956c334494a1a19a9ea1b552951a214a523d56a7068a7a795790e51a5c22cc33450e30cd1bb8c33468e2743a8ab8a91552a1a94a344753595a9ea1538acb44c30f2a74bc7c5288f67d7f2be7a438af5fd9a285624e415e4893a799994e619a3592c4cd8f8acc7ccd4f4a12c67eb713d112b15093630c8d5193d2348fac4a3418b32953d23e9fd2ca59aca34b879142aaa3ebc966af37841abca32c4ee26a9d62c9ea6b4f1bd3f27294a6b1f139506ce2cc6b3b8b9a79298fabd0e30c2731529555229868d0f6830c31be7aa594697478972be9f95f3d1bc831279e9e4c498759142b13356e2344f51a9d26a9ca049717a23d1a4d503614a54f17))) (k 8 16 0xd10a794c7d3f23b072169ea368994f1bd3f0debe94a9aabc8f26694915a3afa9aa7c4ea52a2a9e2e24f132c53d5b861b554527a89aa430d0e5396e3fa749eabc57ac44eaa661a8e0e20e9f2bc8f0b745d0baf8b74f8b12a69e7d112329469ea5646c8dc5e9e15f175acb7839bc4fad685a9d8e1621cc7f0f258a7d3a28f3f63d5f344c31bd2e4fc439fc2f62a9f214a55184eb455f072168e89f83a9c15cd129d3389a3a5783fa74af83adc455311bca7a392757ade49d77536be24f5f09eace7f93dbcaf83b1d5741)))))
(br 93
(br 99 (br 89 (k 7 13 0x28c96a82bfa860679b16a4b91f838988f5ac972f0a5335922949926d6a4ba1c48c4b246879795c5a90e21c5294e89334a3649ec9313d2cf2f3356a2d54249ccd28d930b17d3356a1bc9b1fd1f5087f47d9247e4717) (br 104 (k 7 15 0x14e8343c6f9192e9d13a2a8a0a752e4bd1f559512829d878a1d554164c545062aada9b4507723d0e13b2f2e84bd9296a1ebea74973589daca266509345d4148d2e0ba19cbc6b0de1f8bea35648bc4d921725521691a7491cb61e851624d89955a1e224514eb54cd2264d94e2e6d2ad9414e51f476461115049214ce4c946e2ab5) (br 92 (k 7 14 0x456465566a7d12e107555f53b0f12f2d1864c8fac9055454faa125a888515f50f4b4288bea19a845a29744b4c948e5e48cc9aca7a45e26651864c9352849ac3d2d32464d94fa6d12685aba43ca18b94e8513244d4e5455f48d0f8b92f1ad132c542a503b9373526a88dc53a8dace04943ca19aae29d2472d46e5e4dc4ea3697c8d2d9e89f22ac345e26b5) (br 77 (k 6 12 0x19a51b24b520c4ae82a796a25d1b8b87d2f4b54ad862d49316ac345e2645cc335845d4a5acbc61a2f131ae7a48c7d30cb56690f21546a1) (k 8 17 0x30c9ba1e97923a78b72a56a619dc61a2e4cc7c1dd4f4f6a649c7747d8688a3a2d54130c14cde518fe61d3c3fcf455cac4b9563f8ec619de5e27a4ea5e2f130971fc7719c0fa552752e204863d9765e24e1bcbd1730cd610a4b8fe3306c2654a4baac529569f07d4ba2a5eb0c30d1f4bc5e266687b324428fa9751a9c456822d698a466f24e9e5a851954b521532162ad9469ea474f44e2e1bcab16b1ee9e91ac71744d4e43a0c43d2f3b81de5f4189906b5a3e1bca324c898d69fa791320e2e12655a5e8bc4c832953206e1ec6fa7cbc97c9c5f0de8ba6e91a1e41b34294853249d97a5a4192e8793e55c4c4e8fa42a8d4e8925e3da46859324f9862c494a2ac329c9c9522a9159591232af4a28898ab34588b1336462f8651dd2e8aad42c4893793e5ba15428f))))) (k 8 16 0xb499a2ded395586cbd673364612f2f44e5aa711e4bc872f4cd5395aaf19a0fb2f2b54247c9b5a88993647a852eb709aae47123c135a794c8f89a84899469b47d2e23c23d729b43858a856e5684d4f74d14666c8c57a5aa2cc428d3a4bea257c554f0f0d11de264793d28d4e4d5554b456ad6622bcc9ad81d9af5ed7768cd6bfae69a92ea791c9c4556a26d1312ea71b59225caf1ad672cea70b19c99b1f9184ee474f26e1f17))
(br 91
(br 97 (br 90 (k 6 13 0x19b0719b1f44c4f52f28c5707940a74b183a3e2c43ca7626a104c8642f58a264393a4a49956a3c3c9072d8995893a264a956a54649321d44d15cc724c9d27d429b) (br 135 (k 7 14 0x41cad11c2b4a1839136bdbb3dcec56a2ccb8a1334ad83b1641efeb9a6c1ed4789b46cb89645936c5afe8f22624eabc4d733d936a705899b234a53631cf6226a7b5c7c44c3b5081ee0e8f876a14a95a5c8791fc8b244af4bd133351e1461daa24ec1d231466c99a7b539134bd372b) (br 100 (k 5 10 0x28421cea3294e50aa4d9113508fa285362044f18c9f53a74548b389ab448d075694653936cd) (k 7 19 0x2bc97acc8f26c3d92f2c5371f08dc1d5b534b34570e15e4fc1d5749d17cd897cac6626d2e4bd5b2d846eb659a564dc1d5749d2f23cb39631f2368fabe4625f2b56c8f95f232b65b26ee612e5195e950f23992e5195e49b54adb490720f3b46d5b23c93a5f2b13b1347ebe20e8995e2bc8f44eb68f8afbd9ec28e0e9ea473b25e8fa6eaaa11a2154655089e93695a84ea2a4912bd5b2d)))) (k 8 15 0x4b9ed1b2ac3d8cd55a370713249cac28e5e87c4c49c7c21e4fc4c58a7a2d65e89a0e560b15a9073e9328ba0e3620e24d153e9332b46d46256b990628e0e89d041fd4a9955a845aa269b86f4bc7f43cfa56eaa8f8830a22f94b2b26e49a471b0ae49a8cab50a5434450a4e560b52648949a849ba26974b5238d89325cf68f083a7ca9a8f0f47d178990e5043aad48fc5e5e45d4614689a14308fa48c933cad4810fa950fa9968a6ca0a2e689524c91b12c57c8dcbe8224d328fcac9b508afa5e8fc6c4b26d2e48c456be60c7f44e0e5bc4313a509fe5f4112a4cd74d1559413465a12d3a9139a9f592b30c995a364d897246879f4c92f6ba19250a6d231ed0f8b82c72a22aca851746512e87a55a2b9))
(br 89
(br 99 (br 139 (k 7 11 0x21c932164d89649a2a539076cc9b4d57d24e82a12d685ab62bd1b42cb7d6e82af90b46e6e4a4cd892d59e4b0d8c8fa5e9d46e96b52be56d3757c974789b579394de3f231125085555244932754744dcd4fa2372f42d4a25c932656ac9) (br 151 (k 8 15 0x7b21d1b2823448aac7412ab23b38d929cc31553ca829913ad1a884c9364391258b549214e9514ea52c59aab0a555cb45bcde112419be461bd0e1bc873fa162964de0d0b298a0dbcaf5aca0c2d1f4c857a4f0b14a8a92a668fe4eaad4e12a3b93243dad3514e21c9b8fc8d4b0fb2d61a844b5862278342e82157836890b1acab53a5c4490d5b5514b4a6a0ea0a3b552f2a0cd4fa21a575ad1f42c448fa508fe1fd0e42d33411123d8fa508fea752b2425885a648f3783ca6c812749925d8626c9d20c993d8a92469b25d0e41cd123e53dac1acf64b62c9eb0a68a0eab12d55e7ac29a30b4ad1bb3893a72b1a5689a2a8dd04558f64da17550f6c18968595737c983ca3657a6c8120c3fa3c9529d9a204a523695b0a4d8fe8709b1c4ea4eb0c3ca6542b5) (k 8 15 0x23a86d7cc95cc971555a931a09924bc2c3dafe8da86ab15f0b53dd6e7a14f3daa9552965a63e621ed8b2ae6aa0c8c479434a6d6aca9a4a6be1a25ad2ca59632d326164b66a29731435154a4ac8b95a69658ce458cb4ac9633591c7c6495b91885d2c5656752e728e8b598a6b238fd5c46c8f2bc97a09920bbaaf2b52ede6f24c2968da4cdeb7d7c499fc5dd5949abca5c7e4650c7312c57e8264a468dc9d1312ec363c3354baf9fd7f2971f55c1c0ff1b49d15a0a5288a3e504a70af9488f274af939774c63695a3eb54b446cde3fa3eab18747d9aa5946c911b4b6be8fa5e1655d0710e4192e8f0964990eaf2ae83a36b7ab63fd7cabc7e4737))) (k 8 15 0x3f9dc918fe872824be5a27ab515aa127b73506464bd932725e49a5c4b8aaa932f5bd632d685957670ab4d53b919937f44d2b93a9d5719249e5a25eb3b2443c8c97cb52725d5e2c23b9a295a6b2315f2d3254f1f15e11e792751b13a8da5caf5a87f23d1f0cd284f68dae68fabca79191b2e593170de9793e2de97d04a091e4592b57e1d6a504a7b98a0a7cb614147a5e8f91b4fad6be26d1b4b83c92a9f23c8d9164ead5561ad2f12f1f25e8fa9c2764d916b519c972ba3e539268f23e4a49d3594e4986b13b3347c935a92eaf9189f29c97564af3648ab359307))
(br 99
(br 104
(br 90 (k 7 14 0x4751713646d0b1268e9ec5117c439263aa6d1e1a89b2be9ea9658a4cb25f52d4763f2327a8e8b124e5a2e443b253a2aa5c12aab24693324a9a092fa49174be73071924bd41444b928289b253a4f63715) (k 8 15 0xa928ca714e9b093544f6518a94da3619a3ec542c51e3ea545395f5508f41d62d541c8c2c50a1947d91cb441d2b356468a9231531522491c1d464b92322496a5d3620e6b10c5729c88a7296c8c97d7d532b691d1cada471741c3c4c84c9e45d1ac8744cca2a5790ca9931254b52898a8a714e4bd5f2bd0f11d0c93853d9d519791c57abeaaa0e9391549e1e6b25e8aa92a2a3b1f4a951554aa97d1f43ca087a28c5565132653e91f48d0712a388a93eaa315204b16687924d491a4a6a7248c9741cf29d1494ea244192644cfe44a6450d1347cee11c7d435065050f35ac5aaab127514ca89946514aa4bca5c752312f44553a6cdc2e35159e5ea1d549bd14ce913418a88aa6caf24c1ad5ea314649aa50a21c4552325d3641aa4c3246a73a8b2aac75154852e4fac9))
(br 92
(br 97 (k 7 12 0x195072ce95256839f43d887a753643e1613a9b44e968da5c2fabe8f89d1b51e1ad0b4ad0726e1ea12aa36a8a136979a84bcd4509957b2d10f1ec999888f85e8f0993d8f23fa6e4626d2e136978989d8a897c8e0eb524621d2b24c7f8aa0e4d4653e96ac9) (k 8 19 0x14b46c43cc94c91b4ae9e0978ea4d6a53d1c5713216299498935a895a4c418ee5b2b94f234bc5a94e2553233a7c4789d2275158d064dd43127078dc5c45c894794f0b126919234bc9192e969925a92e9648d2f20f178da166316a5393e4545aa948921e4fa5d266b13e16a8f2146711e9912e91a9d17499cc1549d46d2a124f29e96229d2e6482d63e2c51e2248f15cbe57c8c1ad6a4ca7c2d4af8f8d72f16249a96b593ea70b19192f5a95b87c5d067b13a8d8a8a1592215422553d9195b48d292162bcbe1e1742f8d68aa3c931061e4954f5267b3241e52d878792f942a50a53c92a50a7d6a1264f9e45e94a4296a1ec9f87cbd3d44d4e1428520c6d2369695eb516a954ca6c21d0624d0b50835aaac920e3ea85230af4d9063ec3e2e0b28694ac90fa9728532204a1126851f4418f250a754ea3))
(br 77 (k 8 18 0x1d48525e66a26bd28ca50a64fabc2a4794393e2bcae164793f8794e907454a514526b50923c85d2149f3248154946529f421c795aa6450d1397a0e41e1e4f85290a79175321f6baab1466697a1f4408faa315234a52bd3a8a32adaa13b2314491a1f07454975ab0c1ee5e85a8e8b9266193e10d528a53e9e4184774454f3da2e4f9872f0ea6150d5287b1fd512bd7a20e149d5523eb348ba5e61c4ca36489f18b4f4aac8d13a899b2f050f0ea55e4d2a22891ee5e61a8e91c3c294bd3365e61c1c50e8e9185a716bfb2a918ef513365e61c7d5621e8f9ec9799aab24c9f1563193f4745d0627c548f22c8fa6692a7b0f683a2a5d0f257a156a22e85986558f61950a9d07b41d4a649527925e9ea2651cb52ea7) (br 74 (br 80 (k 8 17 0x9191f87a3c5a9dc4ea1c9f2d6a3a468fc6d4b2570b226378ee8393e5b29685a9c30e2a288da5292b89889c54512393d44d4b01b12ca6a1a271b4ac95a3e0e43cb542ca53b8a542d4e9314a36856e8223c9387c1c1760e5f4546d6192e6b07952a0e218da0d63bc7d5b05f918da8acac2c70f358b707619cc5797a54883c6c5e9525b20e4b9ae2e3e8812a479174855a9328312b49d07619aa5e815ca74565683b0e1e9b82f15ca79189748c8dc1e2e2565f4f46d25e1623695c1c43d866d1865149a8c1ca2a4f43bdcc6512f9194b2b13f131355f4a53596249c1e821267720d072c5322566b1dd1305d359624cc1d860432b9e415c6f204f22f8d26707927c723385f1ea6436462839749d2154eab) (k 7 17 0x42c358562da9685b0c175b3a9a8393279275867b1523ca8c2e8f617aa2295550f6d94a4693390a3345f1ed072245d46b19da141c99978be2661e8f8f6a53c8a6a46d94eaac8589d14a3d90a790f55651a5c8a83d9e556b5)) (br 71 (k 8 19 0x9312b4987e31c8c23e95c8d2d43c9306ec7a5ecf9274b27d0629e8795e93a0e2e7b42c45cf69712e41a8c35a164bb0c5a93a369231b5151d94757d0719b2327d2605aa6b2317d0745656c325848d2d52d872b0aeb644d0704325d6d1f28296a6e3134f62d0791a2e1da4e364f54b06ac8c5f5146d9594ec385852ac4a92d49929cb614e5b0ed1b296c342cc602783a2a52ad4a70da8aa0ec33588396c6b4ad0b058a6b2317c6d4565653a0ec3398a94bd0b093958768d8d685b0c44a17170852d8d685a9d4652c50e2e4cc6c6b2964bcd68dc1c9785a9328791cad06a1) (br 68 (k 7 12 0x42ac4991f4a50d5418e6bd06f42abc4c95ea30548da5da0889a0e41d050a0ef0f17d4617c834caac85848d5e4fc2d2624687a4e5645cc9192a33d87313f2b064a1f2f578de4993e8b9ed061274ecbc43c50cbd074ec4c4d50d5287d64942ae9e43cac556a7) (br 65 (k 8 17 0xa321c9327c1ab4195a372f0a29e8be839ac3c857a470745443a4631a5ce217d07454ba42ad46a8ea42a2a13a494e424e0e795a94627d527d11b8aa7a52e462d66b16c58a7a51c6e0f170864b8be51a648a85d48cbd3543bc54838ee85a0932ab19b9591527499558838a6354f9274989d67d4f2be8e226b1d2e2e2ae4648c9f03cc9cb583a2aab16c8b93e6b2188788c3706f50d6941ed695c9c1f47c2f4b151abc87a4e9ba3e57a4c9f13eab45cf61ed2ea7) (br 83 (k 8 18 0x29507226b1a8f4b2972b10f4f65657c8c9e92f0b13226ea5a64932141432f89a168fdcd97039886992765f2b12d97cf54a1dc4c926429cc26485978dd2717e46264850be9d8a887b17434f57748c2746513a21e4ee62d67b2f4b92b4752947d4b0a525e272f2ea9bc9c10c9d49e5f77097e2d373986ebba4f2383aaca7a3e4fa2e12f4f64e2f8ce9d0f2992ee9719a58a7a9f559ec4d4555153a113328fa9d648c941d154b52325d5220e4b84e99c998a9f54213264c550725c4c9ecea588ab1024ba857a0f6932ad9ac317a409324e84296c3b1ac5f42d421029d3359216c7b42d2ea3) (k 8 14 0x812c49d1329f0958cb1517e263ba468711b898ee83a5c2946d95a7a06bb5a968d96b52d171d88f4f4ae2615279236b121ea9a2f132262e9ae0e48c8fd4ca930c37986339ac66a7b0b3ba4c549151f45f266564dd174bc95c3c5f8989915c8db0d531ac35a3657c5c95cbc87a4e0ea310a8a80cea595b2eb98a51b515a19dc5f13d4ae5e4fc4c46caf35835962519f4af4e88544cb11bcfe49c1e821133f926a508e2e94658c1c5f4c88a9aa6b1dd131aa588ee4cc1d86ab)))))))))
(br 131 (br 100 (k 6 14 0x40952234ca8f840a1ca725d429d3341ec8127c9953935549b2669f429d3a5192e4fa6cb50af575415a9415754959477544a73a857cbc50c4e6aad075aaaca8ab4413e508c7354e96ab9) (br 135 (k 8 19 0x21c5a4a3439bc8d1465aaac5a99a6c91308b2056a549ad9b1eca29ab2b162ab43a842859b1ed2b2ad0e51a54359264e96a468a693a10e95558995a5aa6b10e51a763d9d4b150abc22c995a91a559352572324c8b51cb193b3b2ad428f1169da5c5aa7234932548651d4b55093e4ba6c4cd1fc58f69d9354a52b4bc974d887298d92f83ccd4d53383c91a9d116b53651e4ed2f4fae491a5e47d2faaaca555755942655e5eb5682a492b47e8a4bd418ab4494a5e25e89a744ea3494a84b9b58276267b2d96b60f36c589aa27614a4b0d14a2ae6762829aacaa4a9b2f2c4a6a83133365610c972e5361e48992a9d13a9125d56a7) (br 145 (k 8 19 0x924bd3254ad45a932ab0d63d9169586f47e528d895558398f2baa36b506b5aa2c51a44348da4a8f29d162cd4793b21d1b16c7b24ca31aa8b14649a44a9364ee32ac2941baa6aa6ca44a4995e4d6d512a6aaad1b12a54a749aac55e151ad95e7b27a58a2d3b1ab1b4bd2ea1022d1e8d93ab54d475355424ba6c4d49b4b9339781ec994b91a9d36497ad4d58f82553a972ac8d10e979464e916b53551eb90af25d2a328ea2e63a25f39c28af6ab449d89d2ea8fca4b9509552e51a344bd12a9d25d56a7) (k 7 16 0x2744e5292ad1e11f394a53a6c86f548a94f86aa366f1aa4edcc58aad5ea107b4ed2b378b655a9c5791e53b441b4a915e4fa547d3554229da2790a2aaa6a9bc4b0ab5391e5d24d42569a28d11b0de49cec9b509a2970929c9329a95213c9d2a5391ab5513a4d5554793f8713e5b13a8da5c13ca94e4b195f8716c97a0da45793f7328eb5a6a58cd55bc9daad7d4213e4389f2d92ea14d972b5)))) (br 139 (k 7 16 0x973250f48c4d826d3a5cd3d73918a5a76a7c8cf6297354bcc948d3b8aa9c4ee468584d49350d054b0a129d3b8ac3c2655925ca7a0a8e93a2229e7a9ac8e9e8f2162d6963d8a5b17394a5352be471f0a59a264d3c919a264c7d2f5b0c92d52f13) (br 135 (br 137 (k 6 12 0x1555ccd197a3e958a729eb0d1c53e1e6aa0c549d9569593628ca591f4dae4a7936a14bddc55c4bd465e4beb25552fa38ad2aaa725e76436833112e12a9aa75754b54f4d) (k 8 19 0x14d4c42aa55a9723537767b14e2b266cec8b13148d1f0b5ac761234ef2e85a5a9761d5721c4ba16a7c58a719b3b0f69d94f4b2470b2993112f8b216a595f5df17234cd2d2fd3ca38af4e5154d52d61d0e42dab9382774f4a94b53eaa9ac8c2774f3d8bf312f6a5c548ae8d4e34ea712353d9d77c58b3a2aa7bf9ac27323536d6c5a965ad4ba789753e177328e88a769c89727e6610bbaa5c218b1d2cf6a791a5a9b057ab49b9892e62c47b4ebfd2d5707b61d5753dae4614f3114e94a5b2325e165acab15a539629b13655ad653d666b1f095344d613591ad2874794b4f88fab93593842e8a9528a6510ba29d497962a5cd415f2f9ac8d4e3352f61d7725e66a97578a88f27d5728a13a954d4f626535919578aa9e9b2b)) (k 8 16 0x123324d6a1246951675092e8f2b44ad6b42e46a706b334b15082c4cd9192ea147855885a3c5350c8d2a48c7b56856a74cd06a5c8ee244a9254cd2bd1a42d2e12a79274ad2449723c8ab35572315e918516569aa74d92bccd8a9294d5134bb245553591a622c52e4895f2d538a3aaf4b29d2d25a6d324539929ac54974fc7c257419892e89855a5c55b254e26479564d10953d8d6859564bb2a3a8abba8869ed0ba7a9e4727)))))))))))
(br 131
(br 105
(br 89
(br 103
(k 6 16 0x10b46d532168dd5c4a543a989cd2d0b8ba929ac7c3c9551e4ca91f414a891a648121c8922c8f26ca76a972489924949556b6445d41495363d9494de3619b175243262ebd939a4cdd1f48e16af)
(br 133
(br 87 (k 6 10 0x4f53928298a5292ccd1f48c639a264d835cd6b28ab592cc98bcdc575454cd3955e7a205233259b2b282c7aaa164c7585695550250555379933f) (br 143 (k 3 5 0x6cc4a62e8148d77) (br 95 (k 4 7 0x2b446e46b5af41745748d0ebba26a1) (br 71 (k 3 3 0x1cc92b64bd) (br 55 (k 4 6 0x1135dc25cadafa7ecb226bb90ed9) (k 7 19 0xd91b35963c1b23f32d0e3b98f6b156c908b94e5a9a299a050e2fe81398cb3671652d5f89881d995fb58d9ac84bd4cc74ae461b2816cd6b56523cf8344b55ea926c9428731c98a3a91c4ede1b23d62c732b559174c58bb6b9f9927f))))))
(br 85 (k 6 13 0x15f15f9a96a8dddc92a2b53192a48f31d23699ca422cb55e99723089af6ca67d8f6587f1dcbdb991d60e933f045a1cb748c9b5dd7a659bc5e94e8f14b60d2367d77399371f) (br 145 (k 8 15 0x5bc6a9724e95ad915acb1130bede4396ebd0872dc7b50887136975e95329cc745daf4adb24d43721d2565865a1cc71ecb7cf87b1168da56d916c8d8b75710e4baf45b9dc43a26cbaf9fc0ea951fc278e64b9e4cd6a92b46a3a32d1b438998d79d5c43999a7f3dabc0954ca7244a87020fe44a86ae26643a54912b5b21b2d510f1b5eafc5797a8f1434cd393d95345d36659399584cea637a573125739476971f) (k 8 18 0x1138ea6a94853a276bc7aef2b05fdad8f5de563dcdd1f28257e2639aee94a3f1b16ba0a528fccc2f6968d88db645baf4cbb7845a1d1326f5e2568ddbf1e4cefe2e24aa8b6f60c4bccca5996a70de3b92e638be7e4d4c95ac631ecb708da26331224ddac7b4391306d2ebd16c89a56d91dcfe2b45acba9a96ea12566aa5226e36bd5f9331414de669b32c1934199c6c4f4cd9bae6a09674f4df2b578b9abf2b32c9c963be9454cd25ac9934b8fc5c25e3e25cfe3b87b12c635ad7e08d1f66d7b32c8ba3e8ea52731298f92d350e625e2d775b8324b75eb56b2aaea4b5e324b7afa7e6c9967f13c2f4baac96ebf23d0f53)))))
(br 104
(br 154 (k 8 18 0x29d968fa749123e89ad41f5133c90a4e94b6846244cc22d551b88b5c084e95a651f44e8fa7915e91a3eb5bcae44e858aee7d274951264295e8fad4295cea42bd6547c751f4adbca642cb8154479dca249191747d456054fb3861aa6a0d9d2a59c2896b816554f514a0b0a5aeb5622eea6d9d455f8a2c5cab54d2b49523a585caf48ba46cb89ce418658a82bd162a0b2c9bd5e462af238794352e2e2df9112a4ee053913955e47a5266a9d563e32c1653932a82bd89d64c0a9e48d1f45eb22f55714ecb2b24113c79a5842abc42a3a56d94cb09d23d0a34902bd51853b2d4316ebd89b242be5fd2d438ba568797959d4389a3f49) (k 8 19 0xcd52d438b943a3acf1f1558bccc8bc4d0f2ca4996ea9cac2ce8baa77d575895a97d06b47efb85113be91a4ce552a45d6723f4b312a9a2f59aac8cac8724ca72324bd124592e6795a91746cbd5ceda2baa5cceea2f264a72acc8d33aa82d58e9b9572bb2d042fb23c2aaab2a834d14b8ba5646d2ba0d24a59795a54b9582c4b92fd41a5c5d0f9cd14a59453594baa8389934b8f88fae4b3c6c23589b3a2ea9ce4a3cad37918a9abb394acaacde1631d452ac24ee632f3a5eaca6b31eabaca8f22eb8a7ea9d5683250bd99a7292aca5ac9997a8fd2c99b2d1b0b2da4994de8a9ca4b2b8ba9b1522615e7927f1f48ef244f1214d69545a5a272b4dd2333a8fc95720cba897ac0a834b5d513648a5a3c7d50d5547e931d))
(br 99
(br 95 (k 8 18 0x12347f164dac7531fa4c2469b58caf49e3c246b50769929d277704ca46b529d2657057c8c7e48cae0b29a88f234fd1b59c8f47f1e2d499c18b3e3ed6246b5266ee7b15765d6f98aaab391e6f0b15dd714d448f1622ec6bbd4d2617cf75f13225c995897a2e4750732c656a5a36a112a3f916bd0ba10d32b549891a975515f1f1ad1b3d8933186b37c5c5c89350845255620f642a4c9944d6a126a12c43ca52b56a85ac8d6b16a1baee57a4d7b0b) (br 101 (k 6 13 0x1255595e5ba849ea2624d4e5595ed51795347d9a88a2c879368ea24caf29cab6a89ca53351b53ab11428aad21e4a142913328da22f351b53ab922624d0b2ad6245cab42d46bd) (br 92 (k 8 18 0x16d496b224ccfa5ace79146c928485c4c2866ab488a1eac48f95e0f633a6ca32bcf21868e96285df45b9e47a1169336542951253c992508ab984b38f4853656910a6ca852a5d14eb3a2626445e3e98a6cd92bca14a9945199e58832a64a14a9b45192a2dcc312a42c8d1742d4232975456d2649f42e6a155caf47e6a15f35454da1ecb742c4ae3e509b2c3143174aa7430d2342eea30d0bb38618f695ac8a342e9625565455252156242d1789af43da1655d815951f28696254a12bece254509767a28626b5) (br 77 (k 4 8 0xc327e0f4d94ab549d13ac92d45598689946a1) (br 74 (k 7 15 0x21529504948f42be822bc7ab1274790b2a48f2b512b61b6430d0b2c5410c48516e429667221431b493d5a463e7a58acf39948ab2c423ca2268bad4b12a4a529d0932ded20c954d21d42790ab72ac931279914bb9aae8fce4f244d5b22d4b2ac8595643126479b5322bdb2a1) (k 8 19 0x4cb54c926a2cac44990a8993ab50932656a1e4ea3693a4fcba0973c8ea349329ccd4590995a50a6d272bd588b521631a9c45c8c358fe9323ebb86e2faae962dc5bd3c3f9565bcfc45c3e2624c8b16e852f546a11b24e899649135a89326459588878fe27c4c9e974188da792164985d47d565ad2c9fa1ea314b13b392666a36ac5427d11fa58b645a564998616251a26b711b2bd1f8baa66309ca2b2b56c8b46d6289b0c9ea969350a0c19f131e54e5189a9f5172656e578286523a8faaccd46d5897a890935a9324e9860ee9e946c313d5a97a51a4c89add428f))))))
(br 94
(br 86 (k 7 12 0x2ad37117228ab458deb131e9ba16950ae558dea322e98a46559728dc4c85869328972489acc461c7d728d9312866ebf116498aea6b232acde61a3c48d171aca337986af08a34a3aa0847d8d3717d775f93128626b7) (br 101 (k 7 15 0x55c4ccd0dea312642c5313d7156e9e55917b78a3a175b5c4ab9f8ab37a1c10eab28cc226ca626ca325cde48d47459fc24d624892e12e48c5c24daa24d728b50946bf1171bc8b098c6d154cf72cfa24752052e488ab4988bc4d3a2fc5fa264ea3f1749542b7) (br 95 (k 8 15 0xb54944bd9ca110b2996e228c24e56a26ca9d6c54e2e619265bcad0b9495c4a5b1508932556a579945a8b59894755d3f52d49535154c6ce2632952513225428fc6c4992e42922565295896e24c612c56a2569fa8298a6b492ba668751952f2922542d51254ccc38f8972bc462bc6a4c46d2148e2caf22c4afb3885518299167f24d42b90b72983aa8c57364932e5862dd16378752544e549adae24a8fe712456a8f) (k 8 17 0x8d2c44a962468bead3394fcaf23d9c21d565196e57a6b310abaf8a3a7a7e8795f4308dd3d8b30d2ea595f1f1861125145a3c22a9d19c8b244959170f618812e5464fcc35bc4599b0f558b522c1176744e728a89ca3f234751566b0c33586ab2249ca9693478c31ac248da4899a4593a8f224ab1629ca4cee1725317c5aa4c6b23cab3f93307f47cf63261662e37170391ad2a66a26a5a7e8f91e8b13a498be2c4cd8f91ec34b939454972368fc5d250929ca2ab55ba841150a58957676624fd0fa192352e3e30c3f87f4fd0f299864fd0f25d161256a87508618935a916a14791728d5e9b))))
(br 139
(br 74 (k 8 15 0x46d86af2c495a366a8854eadc57986cd1626c8c326ecd2524ead4b18585788d66962a11865899a7d50d1f959162d49da5a9c5893a5aa6c27f4333c7f2dd263bace25cb750861a849328ccf6c89b42c85a855e22d0b26d2b12e49d2e3eb92926c91b5793754c9ab544adab2916249c6c30ca646d35b988b29c7f3548595a267310b3f88d6c92b49ae54222a92a3a9aae44d6472929621656d28b6733563e14258d145086b37356aabf1b2364afa1949364d62d3454d448913292048ea6ab92763ead) (br 59 (k 8 18 0x3c9621022990a6b66abc8b13a588aea324c7f27a46d2b519621fd4f4fc7b89adc97226588a1264c9274b8ad4b185810acd2c55ea10de3f9f54347e5633c9d2dc9745a9c2363da84cd5b99e649628915e09699a56af30d4e9b1424ba866c89b22ca125d9a25d465c5622873789ab4214d52d4b259d594f51311e863655724cfa2873d59d135087b42c9b5663eb90de1ac7d5569e4cd135567e246859ac91d555ecb) (br 54 (k 5 13 0x398ca5c9aabf1265f15c6711f5f9bc6a9fc4d8fe6197e8733c47d725098628c7f44d5a81) (br 49 (k 6 14 0x16f3f12e569865f1bc7f17261c7c3347521489264b72b4ca24ca7398852b572216a12c4972dca76aafccf0a12151f5b99e668a720d5e65842a848d47c7d5c91f334652155a81) (br 44 (k 6 16 0x246d51947324d42bf12ecb33ca728c51b0cb714eb511a2fd1f17ccf428fa5aae45a8429ad5e2e2b5538b5389063e9124d843942b394689a14b5312d51f5722e59681) (k 8 17 0x2e49f90a4da9ea10b7a2ac24e9aa2d57d50653492262c47d1d4adbc8b92d4751f50e29cb71bd1f1fd3a354b73523e0feb55392e6698610a8f9ac5f256a7579124d83250a4696b430af28d0a5a91aa11f51f5c8b747c6f28ca72bd9652ccd085578fe53a8d1356a04378732e4d55f8613f8a35b82f97e3fa1c5717233a4cb7538a726ca367835abca720c7d26c5088eb3a3e3eae457b2c5199aad408c4354b9ae8b52de922745b9a94b28ca18faad26ccb22651ae5023b15a4c9625a93a30cad2d6522c4992d5aa50c6932c7d47d722dc2be868f8fab92d466ab502451292763e1b24c9cd7d58492ae499a3ad5b89293649332c42936a1ae94b44c6197ea132d1f9a895d1d135869216a3d99a6195a5ba845a95a930cd5086ab3aaa35abc648854d54b508fa419124d94b44d5b4914e5695ecb1962347d5cb6466c7d024f))))))
(br 149 (br 64 (k 5 11 0x10e8ab0cb744d4b16a3eb349b19a5b89947ab4366265ba96a71724d91e6596e224a352d4e8b) (br 59 (k 6 11 0x8729c8f11e55a1661c4cafa7e8acf46190e85b34b4a2a4894936581515434c67a2bc7f21c50a3eb72ae6cab6ce55d493662621d0b2dd9a95) (br 54 (k 6 12 0x73574ad45586af1fccd0a123d261b8de186162b499284b92c44728c9b61afca493a55a1c2849926cb128c8590eb93557e5588f9426cb0cd52ad1e8b) (br 49 (k 7 16 0x146bf1568f21691a8e9fa1ec7a3e52e9243d1f9a89c43a16559864797c2ca6aa4a2411e8fc8c6f21cb71b2c342d7e519815cd5730e91c7cd9b3957524d99e8b9aaea1524d9898a3afcb129c2feaea4a1caba5929225395259a95) (br 44 (k 6 14 0x5cabea3a4617e1643afc6f1fc8f29cb70de5ba24a488d5a932265aa589b2079619164cafca32bc61b34b52c46aadd423029ca7aa5a4c8f984b13657295) (br 39 (k 6 13 0x509b2c324d0b29265a1c43926a714eb716e8f10e6182c49a16891863f91e30d0e5f0cd47acea19234dc3493230d72a1c08a59a5292165ba648950e9217eb399ac34ce3e1bcaf42cad2e5b295) (k 8 16 0x2d5aa5cafc8999a9ea974916ea4dc4878de354732b4b95f91e8f85f95a53a4c6f2acc323cbe2dd133522a668690694e66a1a652a14770242c4e55ec319f5f8bfa5a4ee615e50c8d5f54c5fa969ea4c588bf4f5394993d3355ec32cf0bab8c3143134f4cd50d4ba485ae449196e5ab34c3d9d4b4ce3e26f23274a32bd0b2b4b96ca5457cc32fa1e8f8de3f85699453962d523eb91cd7e1bc75478cd5b8ab2b4439564796f3529749288c32dcb1334538b59e99b2915a6aa52669a46a9429c9e424d0b26cc3ab8bfb995e4ce3eb927a34a734917285b652a648c44f54b336922dcc39a851afcb729c6255d1f364af26c66a96a7126429b25790b48e6242d23c596eb3839b0d338fafd2a3b149428cd52e3e6c8668cd5397e5cabc348faa1d243356761935c3a671f186d94a8b76599245))))))) (k 7 14 0x11d13a48d1dd48f211655a4b81cc9255ce72123aea8a9ca6692a878194a84136bbc8ca1a97315ca72246b929cb130eb256c91a6e5250e1e142b952e3b572b62e55633cab4dabcaba9e136a7a4ab94a559a997b2aee627323ad8c32d49fca4994e46457258aaa56d66860b1aca73232b37754e671f13389a3e8ea9749)))))))
(br 103
(br 99 (k 7 14 0x2555eb315e47c4aabd668dc8c8da4c11db2a934b56d1b49a171304aabc89a4d66c315e48d5b8993651847cd92bd16539372361a0c4dab614e5c9674b56c9b89849a2657a3eb326cb98d889a648f26c851a253a8e16c911b8f91b48d262468da3e952d55e23661c7c2468ec9e3689a4d664d84752f338f31330d2353aac5588fb455361936a597229ca4aacc324cd926cb989a370f) (br 139 (k 7 12 0x11f42ccb25291a6e668498f25faa485335920d63c99ab3166770959da4cc32156b1b113a5a46324bf48d1e2d5022d5632fcb348e6ea2a5248ccbb78b319632d665bb249b91e59afc61d666890a49ad636a3129354b946e46aa90b9b88da8ccd4bd92af) (br 154 (k 7 10 0x899860facb18649997871968b54c3c1273b55c859188797f871937522d965d5490676054949ad6272714b2ae269d9669195122d0a1a2ab4a596a321ea0ab6558b7acc9b28c254b568936ab91851c3d96af) (br 104 (k 7 17 0x2466726e919925fc6c7f22665c3c11b414e446d9255cee4aa28fa8a926a48932fd2aa312646d2542d2f48d46850bf19651c3cab54a2c2555646e1e1f5152548524d4951a441ab0b4592655a265249351a1e26e54e7664d040c6baa88ef1d0b12e6772555c49a8e858ee9dd251f8dad464a1e9185599292d6575ae95d516f64e692146355572332eceaf) (br 164 (br 79 (k 5 9 0xbf2ad6aa2c6d7522caf0e63f922a89b25195eb3) (k 7 19 0x61cab55d6343cbaa8a54d6b1b2bc2d5598d91b8f83389eb5499960b58dceccb3f8b54882d6768e9871b1fd9a46db246cd932d463255eb302bd552a6828ec9d1f4a5921671b2be6e878a730d515f98c14aa9a0a6e14666acd9257a1e6d066ad636879dc0b38dad52fa582d5671b4be6e9492964a1e81047d0b4be96aaad5664d94b5fa1e65a2c2d6822d6969b95d5ac59a3f1b30d135fa1e95)) (k 6 11 0x9347ccb33464b6491a163ba76659b28b13b4749dd056a55ccb9192947d7e226b547ccb648bf48c776694d5153d14192b25b31b04c95abf15a4cb25b22349eb2596a3))))))
(br 97
(br 99 (br 135 (br 104 (k 3 5 0x9aa468dabd1f) (k 7 19 0xbd2d695a371f3652f15e129505622838319367519636ae5e66cac28e56a0e2d7b262a4a9ab5a8313358a48a39a949a08d59acb790e5f2b1062191e57b5649a3f23258b61ad1f226934589d10640992899ad5624d8347ccd48e36a123e26291c4ccd5086b2e65e9b26a9191f5592f4dac6a48a4a82b29b25e95f2f28ab1336565ad2326d2b53e26a7)) (br 100 (k 6 10 0x11e4d9a29925e46e2635a84b926a8a85d28d4247936689729d1154a52550b343595e1e51349972b5) (br 145 (k 8 19 0xaf4bc2751e578cd4e65e4bd6785a9e26a92ac49d15c934595f2be364bccd4da84365294e542688955c9441365393e9e1f88599a53a855e14ea19796c4f56713a53cbd133354268972651b25e95e4994e22c2b08fb3c2c54a6a459572f70a929ab2b46d426f0a75092624d5e284a72e49d6c9e45388f67d4f57eae53d2fb9822d435b26d1b42ca75e92f6c94f49a5c46c45a36b11630b15c3ca74935092f4d972b51272c4b7a9ca8cbd420bc4342d5eab095adb2f59ede4d525c0b26496b26687316d8764e7249539b184a6eb354ad314e4cd12b42caf67566af1f) (k 7 16 0x11713944eb62592f45a8497935a1a6c4be72a1a7a4dc2c26aab26c5aece58a7a97cad5b2575312b93aaf1308b2f49db588fbe9270b2a685945549538a95faec6d422bda213657e3624e16a129cd14b92f2bc459279596b24e162c636a11665265e4aa6d6b41)))) (k 8 17 0x1174d69e5793e4951752535344bd3557f412c61526cafe375f09721ca346c6f2fcafa0abeab1336689754843a7a89a5d5f4e86f2fd3333b0e335513649db7ac626b2927466b54ab579172bd8758d462fc9aabe4e27a99a76a0c5cb334468b5637231465784dd546b2849aa2a8dc7d3a2bc5493e8fa755a2369d236a91ccfac909d0ab8997ea928c51952899633b48e6a2dcaf1465799a9f1b48115e5fa2e5644d154e4899473549427cfa8fcad1b2aa8fcec2e64a95a6a6ac8da23349d14666a5c4ea9d7b0f))
(br 95
(br 101
(br 84 (br 145 (k 5 8 0x4d4a998e8bdd493a1ec9a66af256a99a22f4a563d8c495355ca9a8b22f1b) (br 133 (k 5 9 0x1252b662b38bcace65134b251543412275f0af5598f55) (k 6 19 0x99a26afaacbcb1e6493e2ba529aa569993f1b8c624aab3d941309a245d4c4daee898af1bc5328261345574727e43d5599a261434147636b70b94fe665198e45a560e79f59d8b26e3657a2717))) (k 8 14 0xab2e48d925558de5caf4aa8e71729c5e972d11728b2169186aa4694a368b8b91521f2922f1b2ad7a29cab68b348ba462accd68abc5ba462831b42cb94f8568595c86f44c9348d428fa2e2ed90d245cb245c9f2ad121564fa9d174943793e8b215422165593ea1669a2224551311ae6ab89a2851264f9426d1d445a2ebd588a121572216794a4b12e4524795c682610b922473929144f9126f21691a9c91839a4c852254252cd68fc5d4ac7))
(br 133
(br 81 (k 6 11 0x992e4a92846ca9295174549424a9b4565323d93e54941495927533447916164a12e52629e464752529d92bd29245d252249957a4645d7aa5) (br 89 (k 6 15 0x132688e244875508da6699224d4b65049e651b5d44d4be4ebbdcc5088da4d4b4909ca4e954c9425499a64b644969621a364592b4e53f93c7c5bd9f63d179ba5e28245aaa6f69d2f45e7eaf) (br 85 (k 5 8 0xc9282a517a57a3f230bd324a593899494a74d93f57a4c354a5509492f66313) (br 77 (k 6 11 0xc63d93ec1dad5906342b24318669ba9458eba9c9414dd554285d14f61a5a4c97a568e8a598c4ca9ae258d81ae91647d2fa5a3723) (br 61 (k 5 12 0x5f2bc27b3952d5d216c6117535252b4fd6348e4e5d59f52d51bb91b4dd3f57a4c63) (br 53 (k 4 7 0x14a284b52972a29469112528dd7712cba93) (k 8 19 0x5ac9637ab3132c247f4647c76b9ab6958526e6a9a575f09922c433fe9c9f149b9ab69589ea848fd19be4e56d2b23fa3175af93f732ba9c82e8875f93a97632584f8df27d992b0ff732568ba368fa9763cf8850b5ae92e9c92c9fa729ec9f1658d4b546ee11f4127f554dd5e29731525514fd4d4f539153bab0ea8a7f372971713fa0a6f2b26e95c7626931625e9774dd2752cd147ca0dc52b49c8c5f55989a46b195e2c4d1142448c2bd2145ea929fa952663)))))))
(br 137 (k 7 17 0x93a6f4163c2cf0eaaa6e87a4e43f1f3513545ad6ad97f95a364de9cad9414d65668ddc4dc9ba7e9ac744d8ccaa942692c527171368d8a68e9a213659cd4b1cae2e571666f043ec693958931fd661631cd0f21a96931e4674d95749cc79bd17231a22574b8b89329d3626d061a2938d91624d469f1164f93659cbc4586a29c254f29931e91a5e8b50a36284a9aee8ea46932f66214a91a4d66ab) (k 8 13 0x3245e88e9894e7b31eb995c95a969329457d29b990f4749fc9a5e22d87a990651849ee6a11123f926af11657af45af16cf9254d95f1f91aac2932f379b23da3e4e515498319fc95936570f631c7c576c645a724ba4e939189347d23558b1a4e45a4d2f2ac3fa3e49c8ea622ebba4c7b1bc8faad2f08b6c8d949aae4ad398fc8e96b32828e96608aa9a9ba0a529349ea609320cb34a51f93aaebe504afcdd3d09bababe93ab69ed4cd159e4624ca357d3e26c63ca34fd368f137af13e49a858b024a4d3657ace2f1b))))
(br 101
(br 135 (k 8 19 0x58a965e953335355b4accd15952e4f13226b184f92f139ad7c4ac4e92e63cd44d549b5d3d3f256989b35f8989d26695cd56266adc9fa92689314fed6b1ab6a5a369ca4a59c4f9654b9265b89d2e56f54a63132aa98a4b4b9ad1c9fa922ac7720451cd48b524a396ebd998cd57d6728e5729066d248aaaaa2aa4899134f9145a53e5193c4f9465923e6323e579b47720489ab2a5a2e7e29c89a96a92bca322e6a274a32c48db357a282b11431314ecd9588d9aa7d26b5547da33b0a99aace4d4cd5b95e575254a456eced5d04aea4b710b147e9eaf8b9a5cd58e574a8dac519629ad0466c9656226a594658cd4b3a56504b19ace463c95a323) (br 100 (k 8 14 0x1131e48709d1e53e43c6c5b8de439cc27d0e3ca7a2dc9f549fc398fe850ad2ad3e4094e12399a2e8726650c4ca75e8ab15691a1c7904fcd557136884fd3a9489db02a7d2e36399ac4d4fa688b27909f5bd3a409568dc4d529728e43a2e548932ac879f9134ed0b2ac87378571bcb317a5695691966873f859102559acb30b38ada5554f89d53a8c408a92de36475554eb644f966167415a51b1a323438b3204ab27c4eb45462cd695567aaf) (br 145 (br 143 (k 5 8 0x166959a2af17299a2c624d599887ab95366a5c45d2e3fd2c256cd2c6629ca6ac7) (k 8 15 0x106c74cc4d6264da5d1b02acbe9721e96b18d1939318d96312e49d065f63d7c5ba366388b28c12ec61ba264bb1cde1bd064f2522a66aa99254d5a227659e7a5bc6d578b96f6fdab11750a9c9326a9e8b2c5d6d8e4d43463624ca763dc48b98e531425b8a11658ec5d6c1e56c2757a9722ea72b6c70f817331aeb1c252a15558f350b13354235aab172aad1178d14d48dc5c7e284a998e68e1cb4af2ac9b3710b731d35508d6bcd6c7915b6390e8327d3c6aa4aaf8ab20cb723697116b7abe9d5e925214a7548b30cea922c4b94ea39a8611bca724ebbac75f28245e7c9e8b19aaa6b3d3d8e04b26e4a9ab1ca35fe567f09762c54a848daa29cb0e999ad558b93559852a165ba84ab6381f14159dbc50b1cb3d5cab95887334a32c4d51aa66aada2af)) (br 160 (k 8 19 0x28caf0c7275622e9477315246d8f5f1663f9524f89f63d2c4fd8e5b90e18e5e9a29d3f90a48889b1d525193527489b1c54e6a4d50aa34f85498e533455eab0ba43a965189b1fc8727c852448993ea913ea32bd565b16e9e8ba18f134f49f55839aacd94395e65089c5d0b2dd8e4895e5494628cc714652abd566f14617c93a2a30a7d3a28d2213ea92750a13b4ada29aa7485245aa02f9f8dec72cd4a3455e07f1cd664c53d49569638b357947711aa42d746395e5193a6d12b49517639225195e44cd44f94649aa5427918e2e89d58a964394621c5198e9f18eaf55a0c344a72cc51a7d562aca5549b22ad5e8d2768ba8e31d494d67a274bd4389d216c746e265184d6269eaa4a30934e946d131cb313d5498e519fc639bc6395224f339a8de9f2bd5697) (k 5 9 0xa74945ad5389a4e31ebe31ca7496de2732529e7f3511b1cca368ad649d1547d5199a4a27d4f3b)))))
(br 133 (br 100 (k 6 12 0x4fe26a70bd4a4ea9290a52a8c4ca4a4fd495752553aac3e93248d2947d1d494a353a6c97a2651ae489a5e92946d11293a92f9299916da0d24a961454c953d52889a4d1f2bd6a1433d4759ab3) (br 85 (k 6 11 0x1411399395f250fe42962990e68992691a9c2f64a1e54e891164ca4a4bc934fd4947d4e9514e9b2820fe730df2726d424fd2626d278facc9ca92a0a4ad1) (br 90 (k 7 16 0xb115c6b2744f92ea714a379dc7d0e61fc9f89962358b144d4e13c7f47d750fe91c4cee3ea4c1e4964f848e7a89962a149a3c1e4a9099258e63ea852695272b4a921252ed2c9fc4d26d1089d2d26b90735392624d2a5c9ec0de9fd5c44d424bd948f40850a06924c8a15289a3d89ec9c4b52c3fa9247c4d2624f2f254cd579272be3eb31324f93d30f130ba89d2d2646c92d2d4152866abd1f4be469b) (k 8 17 0x26c3e8ee4c94e931b2a4926b313e2cd4a4f5261bed60de278fe3355e5956b97acc4955d40a8c4a94658a4e6e44c8b94e92cdefa2274109f63e268fa4ee60fa812c41f5025ea8c9326cb2a8b41b494127a93af8992c453b06be9625ea8c9b1624f97abed044fe269ea3e93aa93f5bd2f2ca89d0696a124aa0aba53857a964b03db1a4e57a268b15c9796c5395e632a2978fe8f95e575167327aa9aba9b17aa32be8fa4d4323)))) (br 141 (k 7 14 0x8ba52c915f2343c43ea62b649d3ca7cfcaf8b90f2bc85616465dc4b0b14f4a3a0c9caf1752c53da09932948d56a102d4bd2a68264a4d0f09949add4221f6b54c8b55c4c5054b43c9ea5251add4249499558a594666a862e1fcaf43e469b0aba0a469295e2aca345e92aba3ed109b44cfe28294a7f27af9134fd8f24e9fd7c4fa995f5b93f8b85aa4cb725d1e2875f9189357a3eb3) (br 137 (k 8 17 0x1432b34437a9c91a2e68845c9f1bd42689937f05766b5350a4653c3d3f95a4c2853f2baa0c3cd1498258c658cdc5c94f50a4d2b8b8d92f55791d2c14e5292e2ebb8c6a990f5b93e2dca5a568e93eb521e4fdac6f29c2c74b56e9e47afec394b9fc5d2627e4ba4da26b117508286828bcfc9f22f4b1bc50a9e37a5c256a1a994f0f0a129e1e3fc8d268b16a2dc4ea6a519aabd2e4a50a427d6e7d13f43d264fad45b9729922d4245c9348d4e9b1924789e15cfe0a1b7d2cde326d60fea13256e141959166f18c4b8eeb79792b1dc9b4bc8f24e46b31399aa4648d2f10a419ad5b24ca593e9f9fe824bd6b1fc934583290a794c96f4f53749ca6cacb7c749aa562745299c8ba48c922481295425ecbc5ec8d4e4bc13ea49acb1a09164c94ea127e932f52a4bd23132a14d891dbca4a4f2f4fc935986911d9f8de9348da2ab) (k 8 15 0x14b7d12b691e497324a097aa584b15c939585ed6c9345a845e95e49a3c2ba6c15e2fa5e7bbd8d9a587d4d8258f66f15d0f24e56a715ed10a3579268f8af19b1f9197324ca32a2506722cf4193abb232eeb788b3351d9392f47e47532a6a8a7e97a474b15d458b14cd0d42246273232fa4f1f04724d1f91abd4913f47d26494d622d3aa14a8994d94b26d7749cb9b025ce928f9cc4593693a0c9312fb989d5e9262972b273358fc8d4eab0b1a832f52cdea99261bd2f0bc930e67f47d6e45c519bcb724d921ec2be5e6f117a5a4d6a18b5dc9b979275dd2f378fea10de9347d56256559163fa8450dcc58edebba4e4b87b26cfed963cc194e2849760ca76cb1e28527b9cbc8f0b99bd5749c4b23ebe932ae496969c95752d394d939b1c7c28c7f47cf625eab8ff2b22cde49abe46b3)))))))))
(br 133
(br 105
(br 103
(k 8 17 0x1131292ad6a64962a723c44e22b5afc224691e5794a49f589922c4a320c66c7d13568ad3551e2bcd530cd92c52a0bb23e9e61c7c8744d3707742916a75c89fa6ead35447d4eb925ab15fc348f91d89894a050d27c8b5391f0a357986588774a56aa74a8bb2aebfc7c9ea9645a9d135c84b2366f1743dc7d7f172ee4b523b38770fd4e5785ac45653652d14ea0d2494a7696a476711da4d752543448db2a4a5b539b858a9737ab85a8aeb3aaf3f5248b29d0d15752d1b9fe1c9d93ba9c963e1ec6755c59ce62c676899dc4a9aad919a9d8cd0c6959ba3eaf8bacc10a3eac54e648af21c45a9d6a28d1e0f4b127a3bad46cacd2a2cc44d0aa72bc6c95e951164795e53ad572c7)
(br 139
(br 159 (k 7 14 0x27a8ea7251652cb097292b2afccb94a769cd3cc59662b2bf28aacacc59ad4c9a48bf2cd7a43575515b2126409ac3b29cb330e531a545b2cdc9da8263a6e86a7a9cc4c54d83ab90dbf996b8a8a33559514acce6aa51cc9cdb22c3893564c99b8ac9ee971f) (br 89 (k 8 18 0xbd2966f27286a528ea8a54d2bd9a0452ebe4ad13b7aff6b276a2abeabaaaa5d6428c5d9299a5eaaa5ab245fa3e4ed4b379394353d4a45793fb3408afce55355d4b46d1d4a6d64a51fac9452d593690b5c295525369257b33791f29cbf2e889ce5454753d4a48fecd0262d3b10237abf1e47c7f31caf14689a7d93cb28aabaaaa5953256a0a528fd5d51514a9a531b23f4bb4ef452e8ab897d5ac5d5652a2968dd1440ab2955c6d3af276b78b7cdd3b54e724f53baba362fd5f47e965146c8f29523a94b54b5b4e844f98e5f829c77c7cdd5f55d5e3653b16131e6e13aaeaf2be57b2eb216a9f04925e6e65aae95abccf95e9da271f408970fea72fc32d2e6397f1f2e89ea76a5c9452d1f4695b4518eb564e4caf9964b8dec7afe57c6f32d4e2777311b69d6b3397664cdc2055f63e7a64cad5e55c972be3e47d591bd7f77) (k 8 16 0xaab2d6717737267130bb3d8ce65aaf1f2b21ed26bf095a9cbf47e8a5944f97e57cdd1b9e88fd154b0ce51cde525d682296a2ca489acf3b4e427d46d38bf8d8cf3713943529658ceabc7d2e5045f9973d46d3b4a51f0af9ba3e2bcc72f59628c9346ccb5fa5c861863ea84951aab92eacb344a2504186ba3999aa5cf450ca53b47c64ca3538d641a268f8bd6597e972f9414f53b47d2923e5f93b65a5cda5a93d44ccb47d3b23e899965fa5cf769)))
(br 135
(k 8 16 0x23c49a8ebf29c53b2c4e57e57a3e479961259ba36bf11ecbaeaf447c8f2d57b5308753d7e6499639a722fd1f32d7b491428f8b94784395e2fa149296b936056f13c4f985395f85fd04aec959624a8fa24578bf2353b1c92adec0aba5d86591e9363c448cfa4e636b05acc53f6394e9b92c6aaca5ac44bb94f235f8a0a5a88d344397f5b2d688cc464d5db5963889933f26296a4a2d68323b3856a7cbd32c4aafca766cac9595732e465955519464ad65aa48a32fd49889835667251d5932539159a0a7229e67236164ad1)
(br 143
(k 8 17 0x3447330c254f644a63131259b97c832b4cb12a4967689acc2469fd3cc3b391ba38d12d5259bafc4a89e898b1a728998677273474dd7e8f0bfa7a4a61a5c166a393eb523a96b454f9f891c9496b44c3868d12d4c353e9255e56af30e68a92928bf896d118c7722c9527d2b2267e4e444cfc96a725acae464ad49988772257325a9cb443459a58cad49598771924b6ae33895479970d5252ea7049a866288a72958b9d5c371cccb23c328eeb9a565f2cc57a254e17e5c944b31ed6a5556513264acaaaa14b527244a55a22ce73131a9d8cb9ac2a9e2cd128b712bca2c364a5cd612cea75252b34586c7)
(br 99
(br 163 (k 6 13 0x2e4d11975cd428e9a31327e4fc9fa8626cfa7a59d1368cac518951a4935093e4b562284ea12e44a2d255e8a122497265aa237235aafc2f64a68b2ca0a5698a5a9288ea5b3f2fd2ea7) (br 171 (k 6 11 0xdfdbd8f0ee47d7c598be4794eaf27c9590225696c4d5942862f0ea72c3414b9292b2949925a9e489ab29e92f691666597a61366ba2eeb1cf513566733f) (br 175 (k 6 12 0xd105391e65c46625de3696a47673375b0cb9eace58cac0e6538f77b4fc9f478a727caf23c9cedd77c992b4fc9fa56af11dc9adf8bb59935defe1811e8c35d04ca1caf5f8ee85316bba5e3737) (br 179 (k 6 14 0x11148d1ecfa1c2849743afc2aefe5ed7f771a253a7c28a85554753542b932baad6225eaca46d13a494b5bc97968aac44bd5954912f2d3b8d1505973f) (br 183 (k 6 15 0x12d474344b589c8d294ac346ba9fa5650496cfc285b268acb5d1134a6d6aca23494ad0e1ec438f68f0786728ca2a3fae34447ad44e1dc8f07eaf24713c78b51f4d14352bbb93f37) (br 187 (k 6 10 0x17e46c734e55e674ac96a568ddfc9688897b234c52d8984ea9cd1659612976b15d5963a8da5b7f5166e5753964d234b6573f) (br 191 (k 5 9 0xb5a96872968f2bc29e629f63c1cd4b44e6e297115266295a5a4ae733f) (k 7 19 0x15b0be1b92d444d14352b43a27bf33fd711e89e3c2b6b9d75395271eaf0935f91e6894e9f25a52e364b407e5fdad8356ca62f8d6191c3b5f6b56cee4787717a1c4e7164e55f8f0935f94e9f9b941344a76586cc8d314b4d390e3793e9ba3ccb898b1d7489962854e6573f))))))))
(br 163 (k 5 7 0x2669296a2d67ebd1675756f3367f2b2aa272b95855346e7ed1) (br 167 (k 6 10 0x4b90e53a4d5914eb3dacbb94e43acf2327e4352949447ad72b49853c35534fd2b344baac92b257813464737) (br 175 (k 7 11 0x65c4565197772bac9a96669965dd93334ef672669716b29894a7cd165a9c959534ae669f8d121ca70df3e0b2b09628725899344a70955397f1621ad12cd2b5795d4b5334fe262ccbd4344ab44a74ceef37) (k 8 16 0x5346ccb25c89a569192ea71c7869a2aea5634f6b56d9717a6ce1d839fafe16695c94a7166d1222a9a4695ab69f92687cf8853444fa9cb12a6216d6ad96b56c8658a1c48d312c9624bc58c7dac98d6523898a70fcadac25713fb5ab68757cdc226774accb36646c3ad24ce5aa58955392e0f65328c61e7e9592ab51465892ad1111599a29909524d2325e1a68a9e6f7712bbb92e095a1c9f63c976b252928bb5921a68c8c68a1b119bdbc4c622aca4629f3e5ad2324658cc46cd654528ac7ab291e7e6e10aae99a8727c4ce229194e5725c564d5a150e588592c49737c59294ad59266cfaf72312b3350e23ca3118a73447b2f9973fbb923b198767)))))))))
(br 99
(br 101 (br 135 (k 7 14 0x29d173444ad4392a925249d284bd4ae822f54e68d9c5c97b7514145d49529aa688d15cd645395526325549414fd170b2a7528972857acd0528da6f225461bd1e4f93a0e66f498a73455624c7d50ac48b9a2538a734453b1b06b98b3a572512ea73464614a929726145c4da9d26bf) (k 8 17 0x1311662ae63275349eaea49541939a32d03b94e49d1ebe284a31fc9329cde51ca15791f2315fa089f23c6f57e5a53a5c98a4e14d2b505550c229c8e4a5055d3792b48d67538b12e4cd689251bcd156d1b4aca3c8d53afafc5054291d5c14232b55752964615f234753161eaa17f6d4355524e8da56651e446d4a6f28ec7ab237a5c52c8ca2acaaaa8682247411436b96852c8c0be50936a8a9682ab0a559682b5cb4fa15266afda33f0972fcbb918a1a529cc8e4a27ebfb58bf49453dae5a494ab3e8bf68c7cb4ab69f93f56c9fd5424e9ca4a8fe4c5297a5c92d7349d7d7f17)) (br 89 (k 6 12 0x222b29349f8fd4919a52b64772226ccdd414b43aa4a14944936d925e9ea26770fe45abd4a0eaae8da891f4812a59ac90899499bcf62229c9557a3e0713c8f69929c55a2c61a268f3b9a2b5) (k 8 19 0x11f44cb50a53c83e188810fa9927cce0b3abf6367caf45e3f7348c588a52c6c61a43fcf8be2d4c957d0d162c44caacf625c429e4c95183baa4ab344cd2c586a712328cc353a3c47d4144c1dc991a4853c92344c68c7d7333a92a75592e3d85592e1e56aa7458af36546950a54b8a4a94cd5587d2959211f524af5052a6aaac2a4af42b25a29b0872c51e23e261931f10a3d962a745892a2e9711342b25362551743c8bad586b9)))
(br 97 (k 7 13 0x57cb4c948c64a471f086a5c9f2f55b4acd148e4ebf1312449d5ea9252552689672a52b919494bc3c495924961e2caa2da68259c5c5f9565a88b2ad1b10f445aa9292aa3125919aa55a1ebb156af68893a366c95f495992728c8fc8ca285f936a9344ca234b13a95a8fcb541868bf5050f0cb87a062ecf) (br 95 (br 103 (k 8 17 0xa344c559365d88ea5b3f4a41991692a3d1b11692aad4628d8f32d2d47e46b993f23cab2e626116c916aa548d25a9aa426e3349553a8c4ca5c59ca791aa651a2e7e29c8b1169294ea314ecb938a8c94b1a654124e8b5d92761d3724e45a8e370d1524f91658c5455543d465acfc5192a6a96a8b10d51c6e92b988b3b86aa1aa321a8b6c851ae71b43d9658d3f8fc5c21495a9896a2c9b32e4689847a146d494ab35488a55462372d47d492bb6521a9baba8da14a4a7a8ea22d55d83b90e53a2c4a91a42a8d6ad117646d6a1379f9aa8dad45cd3f9392721ece8b346228b93f24e9b9371b0b53364eb39368ba2e3e1d45549446d5a5dc5c8b2643f88f519169522ed56c88dc5c7e2ec8b46ceeb3) (k 8 16 0x1533f05499a51a7e7e93ccc10b2915d52559aaa7028d1bb3a8e53aa67e6f13f99d4d25133b3a8e5393e2666129e4e87a3f2b19a59d7749c2a67e22d1e66282548c64fd1c7721cde27e4baa46312e3194b4727d4e929258fc344b8a949e66153279287f16c3119c86aa4975382ae7e93ccd251aa2ba9d46bd23e4b5394ac2acafaa9ab2747e4614657d1c5747c87ad8f6334af28c43d46d59f88d9ab3fa6b4499a1e5783cc9d512bd0f27b1bb48af43c3c95ea8a1e8dda4afa1f85528506a6b992651c6caf43eb62a6c1941476263655f99a5ca0a8caf43e7f17)) (br 93 (k 8 17 0x24664a5a4fa3ea72bc5ea92549a2ac9630f053a8d13649772c61f1721a8791343e2e282969415591a40c345aaa55a55d6d24689a5c92cb4ab324899625aa1f175c96b5f48112f4de4a328fa4bd274deab2323e658854191f32ccb0f0a91549f594a346a26328da28d1342b2492aac4695687b5443a4647a9e2acb141a3e1dc9394e26b568925204a513711e4a23f534bd4b231235061ab3abaa49bd1704ca94ba51a2628d133685544cfa28ca566b2421d133b95d88ad566cf) (br 103 (br 104 (k 7 14 0x1568d21e75196652542c4cb19255cee4a6a92aa30a358856a2ea364972850428ea53b248d254b92acb354a2c59a449ba4e4dc88ae51b3561e9699211f20ca39ba4e9555abc49d1e3b95e49d5623e6e1aa8b53a262bc93a2d0622c97c6c4449b27122af5994916c4de72a488f29d5264c4447a263554e8514e59abd46b5) (br 139 (k 6 14 0x15aa31463651f5984cacca326d5e4284baab3d129528ea9290aaaa8d1365854a8d3d335134dd731674b56972c92525554b5c89babcad47d4b598af2cd46b50b9106b1abd36518a32c5970f) (k 8 16 0x14648ca35a96257936a90cd25cd95595e51842a9c44ca36493f4b8c9a9a6d52ad05393647aa5162d4a755ae425b278984a552a70b0aa71354d0491d3e7ecb0b512555b645ac7ccb938ee28c779b91f4b451555a094ec9137a094eab10e97a2649c7f28c40ae24aabd5a12253c44772bd579ead67e0d5558751559211b9e95b114ecbbabd6b3fae8a714657aab415749e95e8f93d44d1b3bad44a51bb5cb48d91622db2aba4acc57a4e0ad2cccb29d2791abca3196d94688da0813651c8d5e549b28d9b9572656d0afa2e7ebda4ea72b4a332c92cb541125575411847d29d37374b9255746595eb1d04a75588b264a50d666889519b2b32ac5192559aa48f0fa528ee53a6c8d92e59956898a751ab428d4e52a828fa4acb2e5930d))) (k 8 15 0x44ccd4b8a1282ab153230a99e8b314a9d89b242a6262a4b39ea5c9187f23d6653d2ea31562f50d2a4d191b364ea71a264848d663251f868c933656a73464eaf266498af518308fa53b355227c8f2bd8395854d9d2ba48855d525354cd689253344a59a55a9c9d24a6899a9f23d7a51ca72a41f5254fcacbd2829685cc8e4ad15891f222d1526b30f2d29fab62b6b8abcd914c4b835d7d9b61d3a29525b9a82aacf42a4b99e9b25d13e25d1e10a6f3455e53933aaa8c4751f4b91e4fc4d9229e99a7e4fe8256d7792a72a313e53945355295797acd14a9f929adac61f17)))))))
(br 105
(br 139
(br 137 (br 103 (k 8 18 0x4dcc95c94e59cec91dac48ed65744dae4b39d9675de1c26a86d466e4dd6b5655548d4f50e7a8e8bfa0dec21aad2fd764ddd488a7aa389acdc9b99259d46768e91191dbca0a3a88a3e918a8cecd99eda4a0a3a8fa476316a6c8b32fdaa2ec22cec63204b35c83ddac9b2ee6e63ce45c91119b1f52536c58b32b56f4342299259ae6773f187193354e6224de765ad3b2ec7b6c9113486a972d9214c7446463663a12ab89ec674763f4b) (br 145 (k 8 13 0x2cf4f50d551598fb1e555599dcfc9fd8cd5a764dcbf2dcf631d875118e5f9ab4b26e4ed379f8c7c7afe2aed5584734dd7f411411465cb574b58c61a83519ac345cad2648c317e9517e5ba7ed56c8bf53d514fd965fcb79dcf4aaab2ae969264793246497b552bf951d5752d6a31123e5f9554fd8f5fc4d92f1f2fc889964d56d8f97f8b2095527ec70698f8699fa9cbf2b831d4e5acfd1f2dcbf17eb32aa9aa5c5f9ed3339) (br 89 (k 7 17 0x25cbf2dc3190e1422d9ecbfad69aab22c8fc6a99ca34f8d528d7e4ad6e6382de763b26cbb4b9fc8f98e47f26354c75f8d528ca731c1373b51a5c9aaea6aadc6a96aaae84fe52ccb4ee7e3d2aa2e49d2b66a6245079349364b95a5ab7113f4f846a24b95e89bcec8ea1b4b8f9411edb217d1f2fd4295) (k 8 16 0x594b2aeb4150d5530e3f92aa1aab3d444a0ceca8a771f26e99a1aa09752eab2d989dcdd338882f572b098f79286d3996bfa74bfa9ea1a1d379a89d95f99cd48513eafd2d5755592187b292acaaeb37476d226aa1a769ea728ed2d5d26abaccd5727acaaea8eda7425957526e9d95fa5ade4eeba9ccd7260bfdde6f394353d474a5afe9ccd70a9721aaf8d527682111c5a2c5fee6a0a6ca0941b896fc3b2c3d996a3aded3a874b9a86ad05112aaa5cd67610451a863d95c999c84cd55955d4b5594c3985aad24aa899b2ce45fda750d364596514f559db0ec5997358f84babb552ab8b2d23d8a2a58dad514f6f23ec78e89506351b4ea18bf3dd2c259775ec9f2fcf6c1a6e6f3f)))) (k 8 18 0x8dd245965741444a0cecb394254d4186ca46fd839ba9e658cb948aadfd734dc9baaacd998cdb1899b2c32ebaa724acda1aa632ca79d9434ee733f1725668a2558b2c5595166aa09359f935565833367228b6b5ed8b9b845976a72b29b0b14f94e5bb2c86afcbbcde6659d43b193726c4dcf65b946bf1559bacf33a998319b374ce760b53254e5d93e65d9ca7aa6b39965bafc224c9a2a72cd95c545f892a669aa72bfbf8b8d053527e65b64a0a529ad5c26ccb9ae043354e5b9973ba7899aaf6b08b5fe66abb2f7b2ed4746c5da9d4f16266899a9eaf519165fb2ece2049b1aa5899a4a92661a9c53a1c65b1e86504a0ad25fe444e5415397f67336572313b2c55a15b4322cbb4ed06254b119a51962ad4d8589ab6b66d7b2728b0a39ba733b16266c8d67539792ae94c355559d634d488c8d7ecf))
(br 141
(k 8 18 0x4ca562225c9eccb99add4728e1425e9b34137e999775f60caf97ea7dad5912a55ac22f4d14b6eec1817586d74d16b1151cc3a9f3b5bcdc60c35b073f4456e27eada9b2b454a4a571da3986c716b50571575662b541444c38698e4ed1d31e9ea3b3c30d3b88911a6a2a98a8e96c7c8f8a3ab51e8991321d36505115f844add9615a4d9726f1536a90b3330c91a7e98a832505f9372950e4664ad57a29f414ec3d912262bf4fd4326e46bd4a889adcc30b766ace2de835f2cf5317f119594f54d4d4fd4309b32e66a1cb4565793255aa48c95254265d041f5aac2a8a999873b868a0adcc311292d1d3b1415ba8f5b0b7928bf5a92b236892d5a4d92225e8daa88f257d5351d1148ccf5450a44523252011ed745faf62e6ba6116ab48b144c94a46679e4678c4d95a50a32cd130e4c96a5288e058f0f)
(br 143
(br 137 (br 157 (k 7 16 0x454b558511475392a2c0a7e9ccd41dca725d474f89f1fc973d9395a56e4d50d67d3c86a925be6ab3b0c0bb4e66b4d4fd31454b357c4fd31b9ac259d556e2dc67b382e4b39aadc7b6eccb52c53d6f554b844a2a98966b76ec9ab2d4f330d12cd4e618ab18cc34b8b34359f87) (k 8 19 0x263352b612d5566b5b32cbb5b8c34f899add577718e61a1a1aa639624fad450d56bda9cad9774f21ec39ab3c196a756c4cd65a8a6e0ef5ba7a92b72de99a1e2ae2a98a7c2deb6c31565dab6cf9ad7c5cc4cd9d634dd4f2ed5b2ee63acec39a866dbb56da799b264dedeb1cd6be30d4f67d346396a6197a4e5a2594c32a29cac69faac4be6c5cd5558f369b2e6afd6c87aaacb9ad1c45467d3c5dda31dc8b455312cd6e4f98627d9e63d44a8ab6b1d1e6a1a2aacb69232ccf60d479fc7465a9e9b8a730d4f1565b996c71868b9a85a94ec3cd5662d57a0bad847753acc55996c714e8b2f455a96b52974f9f93f50c454ae4cce51115155d639fa6eb0c752d0c353865ae4ab4dd6e638a74dcc331d7f356895954555534adabf4f55d4b0ae4d5a2a7cfca79a32d4de1b23)) (br 157 (k 6 9 0x10d0cbc38b761ca751e9e29e66b1172b4a529c8a730cd11154e56f33aca54344c3c3886a9d47a7a66cd) (br 136 (k 4 9 0x2f4d130ea6ada5699afc5e9a2cd) (k 8 19 0x2eeb74fcc311564f16162acc5445936cfbd9672c5562dd77532a631d5761a7e26cad2ed9f430c35fcac9ca6245a1a8a857986b761cc755ca7156458f6679866394f672ee5be7c4d50d455725094f912ef8317b9aa9a29e669fa63754a84d9427725668996b70ee65b1c2f912a718ecf5895763c3f33cb3b1e679dc57116ada9a65a56b71aaa70932bb1e1fb1d7e54d2b4c50d66c8c55ace33e8631d531679ca5ad191d1c29e959a98e4b61a494c32d6a6334bbb982d6a7815bd93336c611753ad8b51bc33646a730e5729))))
(br 145 (br 135 (br 99 (k 7 14 0xb7d9c4ad4f50c4c458f68f12aa7a262bd11aca6c274b196a22d10d950cc32bd2a589460c9265b250aae26a79362c42bc4e56a714e498934d86ca5a98d6c5724cf656c576ac1fa4e56bf0bd2e546344bd2e62614e3e95644a8ca11ec5194e8b24c9d5897ecb) (k 8 16 0xbf0ae43abea71965390e5197eb71675393ba7936364a18988b26d7e29aa1e04354c3b3a2757226cf99b3b3665655c5fb66a62575717ed94ee7e9515e23ece4948b30c935f99e57ccf2beae55caf33c4d916abafd0e13a5692a50c4c274ad254a18999b2b16266b2c4aafd6e57caf4ccdb963b38872555959ebe2c6ea57a667715e9992a6311a4a959619aa81112af99e8b53c346692a25a8d5045cac496a22ab30d4e16a47cb495c450e22653aaa47cb51132d6e29cb12b29b15acb4ac86b355e053a1cb74296a4aae42d65aabd4c4699b0d5fb44378fe24c8919695aeeab87ea3afcce0934aeeeb3a8ebf3b8d12844d91e22d425aafd0e14768a3cad0673d896a3afc9b57868c4d2b0f695afc66b2d6ebd)) (br 103 (k 6 11 0x6a962a0c3459cfd114b44ee7e95156889925896a5c8a7254b94467e96b1cc7b46b38c69f8b729e5a63d3c5c8b6ad93747) (k 7 19 0x7f5bc4aa9c5dad6af9325a9a24ae9e9f82b96b3f9ec5a9a22b96f2b2ed7e4fcbf53cdc4a9a234495afe6f4709b4ad1e2c4a12e41bd4e59a86659725b837a9d6fe3b64bd2d45a9ab1116aaacb67e4acd111e65cfd7e5748ea62a6cac2a34795af73fab8a718cb72829ed1e9e222a3cacb75ec632ae6ec7))) (br 149 (k 8 13 0x28f3f23aad941445350fe35a66b32a254677152be5a4b363d158e96563e833f9b85862aa88aeaa315c3a6737a3adcc316e0bfa5aaf4d296a8cc455aa2a5965b4ae715a38ab1ac504da5b9128ad1e7ec72d228b9916aa29e569988b75767e535898a85f27689455535342d66229d25448db29196539a311177afa2229e76a99879f668459334d56ccfc5498b3e8a94ec332225288e46629fa2ab75f89f31ccb11599932c5a9ca0a6a8887f2ec98b02ab43d7cafe3c4fd5f5353555ddcad89f8ad4c4d57757e62c3b396b18b4c49544adcc314e1765696a811bcc94f8a7618d5255312d49ca63155bcec29ec32ad5f4ed518a8a4d35125453b98cd6270f) (br 153 (k 8 16 0x2e596ad916b70476d67b444bb5bcdc66d375fd1cab30d3b0bf5b90ea39479b8b757d474ec88a7715111ae97a40b349da567e276a3cfee22529f0cb9fd1cc3b385557e56936bda99552d6a3a7644d9b3fa49492b6a7ca4a0d7cc3292574bb216534d54c32ccd2b56e29f1553cee1a51d870c34ed4e5f8bfa3953b396f150ab4ecc353ace5f2ce6d17e8aace7b21a17acb8addcafa76a396750e2a4453baecfe6a1679a9359caa6aa8bd32e829dc55254b432d114ee2a96ddc9dd6da30f) (br 135 (k 8 18 0x51451ccf4fc9b4596a61ca496a7e67cd4adc44a7a7ea3a6a15b372fd9f2505facb4f28f7359c59cbdbc8bdcc9926ccde6a17f3788c548a99e13656b3d4f028702a0ac695ba84392b8153d63b38b94e562156a726cbdac997159a865a92ab22ac326acf0b3c55579aa93475366227f352c65a31c45547351472d88d0c1978304acd54ea3d64cd8a93f19aa75a4564bd5054998ad33721acb0de4596b5b9493f4354127ed196cec4dc27dab0d9d89d99f419f8cb26cbf638a4aae9fd068e33c6c50a67aa22fd7332edf4750c27ebb3b2773f1626483d9774f26cbf6758f508cfb98bf5e9b22ac7b2dd963455d61d772dca8a63379dc566a19f350c39ad34a0a7e68cee5b13) (k 8 16 0x4755b5bd7c4566a98d1c5da8e262c3d755155d2d0ac7b15f53ed66b17a68aec476fe2cc9758ebeab1573f5bcdc2df6b63d83559410b9a5ac735151604b9ce55d67d6f4dc56e734b9ac542aeba4555b9a94998c768e32ecb5ec2aee62838b52d5b988ada97318ed1e7ec727e4fd4e4d93f5f911365152771d4b5665744ee6296cfd021379d9b3352cd2a283311419aa23374b61a13f2e5b2a6cc52d4449fc758e03dab4b929cc32c65a4fcd5412549ab1c9a98f1da789ac5452d3f1d05cb666aa4a228eb1e8ecf))))))))
(br 101 (br 104 (k 7 13 0x5fc946544c56d3b50e1a5ca3685236751351d485456265c855cfc8ba5a367d2b44351b2050a45c40a14554690d2ad1b3e8851a489235aaa30c9a893b4963696916bb10a2b489518238a24f906852ad62af) (k 8 19 0x9fd2c58ced1b44c9f93f519292ad1b5891b5f8c5986ab2e51b898a32fd5b27f4b44ece58c58cc928cfb9922c53abe36cfcafaeaa42a54e2caaaaa5354a6822365fa96a9618bf45d24528b394ea930653ab49b5189b176549dcad58854a9c234a327cb724c6129cad26d534130c23696aa682ae97261a5cd92ee2650430c8b549772346d7f0d15e619722369faa4bba58ad2444593ea515a44a96b3aa4d55191b12244936af27c4fa8c46aa5624fd4b56c86c6d7f17)) (br 137 (k 8 18 0x4ec9b28c276b94a8a5aac8713295569861dd7e29d464d8bf1fc9726cad294b96c8bf2249b5dcd44b5634fd722fd5627e96cd66e30c99504a7b39634feba504bf12d5a9764d986b9a9a36236a9d05394b5352368fafca7a4aa425e9ad945dcb4a8cee82ae9862ac4daa47b20c9325ca348cbb13f58d3155535a4a5b41574a3a4ec35f855936cd30c4998640a5c4d986a928d4e29cc3264bb5cc34979864d825b6b29923a196116c7733a5eab12748ed622523a1a4ca35ec4fe829192d5265e51a6c9aa4e8fa474b53b1cad936939764bd3f46e7624eb1cd69210a9dd957503528cfa2e8aa328b3b82a1a1abb28d0b35286b388d2455651ad65a09125c5b12aa955986247515dcd42acc39ad1c5dcee3ed1) (k 8 16 0x2e54d11696a6c9795e4be5b3747cab98e1f96e2d62996ed1558a9569352ce5ba4f0d344cd33e939528baed7e499172b4ab058a5ea5aed06d1a184a92f63b64934b53b063a54cd6a91a58c7c22d3f6cafd4e25e7711c6397d975fd7329666c7c8bafc31d4ba196ebfab65faad360e2bc90ed1115255a29b21a6a98e10d57a5a8b52ecea725a88afd47232c2328cd5692d162af6892d4bcb9879235a36b12d2316cab0a8c455715a93366874b538689467922c979632d4d8b59773514e59da256c8c344ad91d4d4b8f822c9b6c9268fc35173457e334539c5635349b2a71f9db0c5592631c97c5cbad0c334b128e1a408d94a8cd1dc87254a325d2f5493ead24ad124aae899234c98b8b9c5d315067e255256892f5ccdd3648cad9a29f93fb9ac2918d15166e92de4ab917b9b1625aa324e6f0d21a9fcc57e44463ca63f1b))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, true), (115, false), (114, false), (109, false), (107, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3.main
