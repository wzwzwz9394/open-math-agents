import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.R1.H3.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3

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
    ClosedState 113 238 (0x110040000000000000000000000000, 0x20400000000000000000000000000000) ∧
    ClosedState 113 238 (0x280014000000000000000000000000000, 0x207a0000000000000000000000000000) ∧
    ClosedState 113 238 (0xc0014000000000000000000000000000, 0x12207a0040000000000000000000000000) ∧
    ClosedState 113 238 (0x1100010060000000000000000000000000, 0x20504404000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 113
(k 0 0 0x0)
(br 138
(br 99
(br 135 (k 7 12 0x8bcc4156cb98d3c9f95e2bc8965c9453cb0ccd25435967710d65e664364a8311119cc524c6295665abc45d0254cb64a4951724b4f86afc5d98a5b95e5592d32ca124d3b12662abd7e15e5b976cb3b84998b252c25fa1b332d507431534fc612669eb593f4b64a5ac4c5165e90a4e16e9d4fc62abe664ced62bcc52dc98a72aba796b07) (br 145 (k 7 17 0xadafc5fb2d4311145d7e65892acccb2fda361d6b2d6562ee8611b094962699cfc4fd1a6aaee8e85dadf3fb9a374f12d4cd4f8094f20e861973f53e2727266256bf32c8323eee2fcab32d1b22681e251a29eb312e8f32c84abe99a0cbf6ad1c5ccfe4e8b352d764cd4f235962d6ae2d29ec3535968a7aacbb2ce072f) (br 150 (k 8 15 0x56cbb32c4d6ca2d509b4aa2186a9a3d55ac8c398859207032b0d530e573b15995a1a9ac6c958a7da529869029accca394f2fd47326022ecab326264a569296a7d6484b1294d1cb4ab294b261a20d4332e0616fa9ab6a6c4d4f113b4d0e6b2f2fe54ab665a4a53602869395f561594ba98b4d1325a98a84cd51d89856f1ea3a6aacc24c328e64c965e4ed5b196a9435354ae673f12b4088d4fc53c29134ad529794f202692df2fa994f9ac9c9ca7a52d59544cb0bf3f98a9fc944bcc53d88859996a124a65afc34b261a1973d4d60717) (br 100 (br 180 (k 6 11 0x95a26c35e4b508924d5e41d3b3322c95d3c578af4593a5a95ba789d2ec8b99cbc2760e80a272715eaba2249a0717) (br 175 (k 5 11 0xc0acaa12bc9314754e568da9e2fe2e93c444beb290c348bc0c2ad86b595ba7a2e5a93b07) (br 185 (k 5 9 0x45d3f16a1fd5f0722ea7a0e5fc045d9565ac4d0312f2bd664191e83a2645d7f4b) (k 8 20 0x11753d2f5992b4792f418b32d60e24e274b0ee8990659aac8da5e83a2e4cd2545c8debafc5f96555f345992f4192e5f96d17c83254a6acb012772512713a5f0c5f965559072fc4696a4e924974ce97b9142499532355e81939202af24c98a9e92adb1140e97af1064b895559172357e25eb323c832fcb692aada030744e97a524e5ad3f83a262430713b9996aaba9e92cbd2745c41e66b59865996a8bc0eab9b08d2d4a157aea4eaa222e9fcad4f2670729e8bafe979114f5991e4194f4ee0e8993345d7e2fc5093a4a932770a12ea9a3a8d4499325593a5a98481d4c8daae1ca7ad62849522681d2d8649d1644d0720c955a91140e2f7d)))) (k 8 19 0x15f2bc53e273f29f2f29eb5a67072b651d2f41d065592e13f95a86a7c453b44c57c1c8dc0e962cc832ab0744f362bd3b40ca112b53e2281a2683d2f222568f20d130d657b124b8b7aac1f0e2850329e8ba7a80a068988b2bd8925e0f4bbe8af285032429312b46e22ab9424995e81d2ee61322bcc2952a4446a24bf32818992855f4bb4881acc95a3c93a0c4baab07afad4204ab5492624d221fc8928ebb24d42444a12bc8724d6a45c3f957114bd074693f53d094cccb91e9fa971729707c8883ced4f25e8babc88a0e86d2f0e4fd0915e9fa971727e84a7657c1efa297174ed1b16a46cbc57c1ee66059722e8f2ec8b96aa7b2ebaa665d8cf4bb49252d53328e8bc2521132329124989f50c342655e50c1eaabf)))))
(br 95
(br 89
(k 7 13 0x2aeaf28cafc6c84c2c50c8c29e8496aaf1dc3fa365da868e2eeae53d09b38b52243fb0c754bcbc4b511242af1fe9608957a5a88d2d4652d8b4ad5bab87b1ac9b1dd0b9f85aa5c6d2b6a3d5cada16a30b5de8b5c4b46af8dc5c9486aa1aaf2851184a2e2bd1157d8707)
(br 84 (k 8 14 0x11727e28a8dcfd070cb9fdc4d616b3f4bea64be1a28d1b4362f014d41026153d251f4c3a99251bd095851e4c51f4b5358d90f47c6ea024064a90cbc11674c186830ccd252d2a5aaac3a2a2483a6647946374809ba65d845aa9e92a3c579962dd0753d1f6f2fe51a23459fa6a2ac92a048f9085d1f4c490e5b92d145863da163510b558f66196e6525e3da961a1ed0b8b9fc1fe768d83bcfd0d45e0214c992666f1f4c32d50610f2d89b5327e88d151bad8999868bc359675) (br 79 (k 6 11 0x4bc2cabc6cb192d8da7e3992d3054624da71721a1dd2d28502378c5529093166b2f176ab92d9f92e8dc7c53d252d67e53ca524d258690d8bc3c16d6351a1f07) (br 90 (k 0 0 0x0) (br 134 (br 54 (k 6 13 0xc31846f1693247932c49b75255796e51a6451a445853548529998938b8791653284a4aa50a9cd551b699680851a4687d664aa1) (br 49 (k 6 9 0x1464d83b9fd5e5da6443ceea52a6206da565095c5519285d224b4b22b8a060265a84498f23e912c1) (br 44 (k 5 7 0x22f2d47c304a5b690680abc4c922558bb43d4a77) (k 8 20 0x11f644dd405251015090157a3e49c5c4950157a3e4950150cfc0feaf2dca33547d1d53228d824883dd7c4cd548bc3d4a176298fe498522fc9452db4528bb01509dc15f1709a50cfeda24d1f4b64a294918091f6e81a8fa6a8ea99304912da80a4a65a1ea51432fa84ee1309328cc1448fa24c77488bb224935288498640c04cb508742246526c5f404835796d21325405424983ea2f534bcd530e3e2aa87a949115e51a36990be80a84ee2705f494dd1dd7680926308a53a8c4518531bd0930d421dca3609223a8af47caaa1277528bb25a928ba2aa430f4c8ec264a3284c12442f9ba813fa021bc439367d49509265760fe9924501308ea450ab969268f899304a5578878f6a52ecb72bcab304ee4f)))) (k 7 17 0x5553321e88c94c3088a5aa3284a525a8f8895095f5314257a3e96b54376b2aaa5a495079cca50290a6a1ccaf202488c23ab544d50290ca51b228a324c9723647a649b0e69495f4b6366aabcb7278a5264315011c55e9b15e80a223ba8cb206b1e54257a04183595552d24b394088ad6a6a90ca4a9a3c509365195ed5318810814cd5eabc6c83ca457b54db17))))))
(br 131 (br 89 (k 6 10 0x129818d24b95e508578ea4bb5481a225792e8f2ae9640c69444a125ebeb510d4a5038b8af6196ac9) (br 97 (k 7 15 0x4aaa6649225a8d64f9528bc040e6952648f579224d97323cb757d462bcc110b1ed5e8faa49b28da64b881a028b9baaf27ca95091715e4b9222bd464d8af50c350325592890875cc8f136479bd464191a47d2e375555a95225c9b152b528da67518715e40dcc57a066f6e88fa3c81af881a6657b7556c5) (k 8 18 0x2ae0650a2e4aad4a925c8930457d0f1ba6493fa5a1f11a99178e9115550f4f89f1184aa1e57d0f8fd4c8bc748fa1e9f268879151d2565727cb634cc947d0f554d234c6f61d5f20cab3255543c9f3b96957d0f13f11b2852d4f65d3345946dd21b0f32676424699925596a43cee45867652964cd1f4861f531334861e6496a6927e06b719f6249951dba3752e153338796a6491704dad5098185b26d2a868d58b9fd0b12943666b58a63992954e2e47837a054725e124ca24484a19530d999013749b2562e4ca75a6af))) (br 135 (k 8 15 0x16a4e64a6d24b8513292a2771044abd9634d825a8cb1d4895baa41345f3745dc953e53d2589a044cd254a59621da695276bc9472641ec9f37cec96a771f48c61a78acd3d293e96153c58597555c48f9972d197299985b97665d65795c64b0d05bcc50d65a7691a3ebc88f32c42e629dabe9e51d4347ca1936a9adc879991f4a56b03065937552351f32464aeee611249abcc921aa9adc4c9a6bb92855c7d4344cbb5ac844957f4c49f47536a1a9613154a424aabcc12dc5b98290ca56f16e60c34d565825529494d54355e5bb2da717) (br 91 (k 8 18 0x1354844793b2b061b752d2d4c995967011a69196a4ec244d65a49997134a4409698693a478952a49723d9511265ccc9921b4f495a625465b4d565ac86b0c2259561a9ed32aefa11ed35a8814fc4fa7e90c45132664ced30d21b912428995280a1b7d6e899c0d1327ea798629eb0d4d0199a4aa3c365a16986a5681ddd1d91c7c4da3e13ec5aca9d09d3149588d4d292969fa670d6e91112b4ac7c4ea1a94b2da6224d352c47caf86a0680b0c1ac3334d4ba99144ea1a696492991895a3c81ca56b17) (br 139 (k 8 18 0x378bd2fd791b3b8be4797323f1646cb1d6efeb325e47d9c4bd674347c3bacea304951ab3304b525e5a11b54cd559ad45a9428fa584ba06b32d4a96e8b525d469f1ba4584990e44acc9b30d2e5294291b2c8f9966496ad3256a1a3e4a4d509f4eaa62d49d8da524049d86b741c50149512434fe42d26c912bb490d445314aeae27a958be92a34c9518935acb56666c4e8fe405372b14c53d365f50d1f6988f0b792ad349ed2a5a66ab9429d13355d3a809852d31596af) (k 8 15 0x2ccfe4492d628cb212b32b823e1d2d2574b13841a04a91bd1ca1a9eb389b2eeae6710d37555284ab4b59632cbb478dd4b566870c3265254cdba196a1c35034d65a77044a12b332c4386a429a8ae4ea5c5a8a32aa96ad459b24dd11b449264e91ed332e561a65ac2e422126acad3d9ac9c565356e992698d3af8b596897a5896acc599a72b1665ad0ccb93cfc3049d5d9062ed42528dd5a8bb559772ad2d51c44c0d1121a6ac04818bac511eafa5a558a127cc53049d6eaed5e4344fcb48f12a4faad96444932bc2be9e92a665ad9c405865aa4b4709f59cbb54e03276985d8af0d27493404284b546d765599630d01495a69f4ba471f)))))))
(br 133
(br 131 (k 6 12 0xab95f29297111566489faf5731459fa671147d7e1128ba1a54afc955793a12f1f2aaa58bf4c96d8b9865aabda62fc7732567210979ba964452925d216e9923249d57844abda727) (br 95 (k 8 16 0x1674a4528b5295a254cdc9724b4713f5099657c5d2f14b9f90e4fd2e344a0a7a9ccfe8e4353d4e5314a65e061c451f2f68a9e8a12f63b3f2b698a7e88b446e9824f45ea3f45475419fc366e1414deb7252e65eaca51a6731283290932054648a671d27e60c34dd8bc6c3767e34cbb1a65dcfece223431bab4a831f4b941595112831f438bb34d1b14b9ea9a5154daacfe8e545290dd8690294a36892365d9346495c649849fa664ad5b4c51fa38a0abccb47d0e4b9fcaaa8a7597847cfe3ab548fca4a0a7a98c6e2f2123646eba28e564754d3549ec849ec6e7e4965e4f45eae665cdcd58bc248ea12089928fa84a06421331d4e509157215484852765134610fa891d57a0939ba871d1318daa66aa53252ca54996dd8b91118a21d17adb0a4a51b48663255a5a30f) (k 8 18 0xa12d412544c850d5da06dd1baa0aac93a7290b2c90a9e818ad3064e25d3946d0d4dd03418344562dab5252ac68942bb3b8a52a4c165b4c0fe84a849359a3e46d03102c34f89751859a6e8fa5d0e47c6b2d5a6266dd40d3734d971709b4f94f47c44af4d140e6e2a4c12f44752526d7b1712134576609525e86755c6b4dc9755a7c81a4eab92e7f658a79dd2528ca52a4ab304b526e60a0c4fd76549568bb2da70f092a8224a893b92b56d735055a50b4cab2d44951256b245ea070f8f825da69ca071f12b69c9d0f50d0625c92c3d3628e4b9094964e8f8952262ed323eab21294855c964250d214a6063562f0f65a962064952b93b2488a5224daaa9a36495531fcd58bad566af)))
(br 98
(br 135 (br 129 (k 5 9 0x28b3148d17079aea8a5a9a28bca43458598a4647e532d176dd) (br 139 (k 6 10 0x16d3e3b8febf292928cea1888d4c7f5fa6c2948d9fe9f1b4775fa8c26c775fabc98a7e91a86c71363787fd6d3e494dd4756e4a582495114254acb) (k 8 18 0xcb10abf16a8da9a8ea124dd4d92b42bb28284eac8ea4b9708792a9b8d23b8324a84a23790ce1132d3e88d92a825aca4968de4c8ab46d539296aa0c7c1f49328d1a5954151d292227fa664de52a3cfd8523a84da42fe3a848af32e4b5b13a4896b4d2f82fd1351d2499cfc519192548c46cc511424da15e92c25292046d44857c760ec708d6595619647a0eaf2749f28c4c4ee83aacb563a54264952956e16c6b46d3e2dd36234a526483a6e2badd462fd414c5394755d55452a472516f2d5585f81d93635a1c571de7eb488723d772627fd1d370deb65f0ab5f93f59d1e9396e28c8c3490a288b6328f289222569b57611e988b6428ee4c5698897c8991f2316e891b455c1d8ed1))) (br 129 (k 7 15 0xd188a528d91631c912639f8bacd1f32cc33044d45bcc52918e5796f2d889378d85bcb529294c141d5f8faaaab13d9ba0ea2927a688fcdd4594aaa4dcada6e68c451b47e5a18e7f96f3741c565279aa56a4d5431d66adcb6124b602b525a3fd2f53d2b16a979224c93a519768f10955976cb638b383901425774d56f230af166ff15f072ee22dd) (br 132 (k 8 15 0x22a7493638a4bfc934facc599822cc7b306922cabcc31664593e9795e19689cfc5113a4aacd8e83aac2752f638a3b1d2f23cff41d5622296a3ac745d0746c8c4d847a8641b1cc33d89b28ad23689f9465da36ff12d7fa36af069235265592ac75989ab1d172de462bc9ac452383ad411a47cdd1b519075594a4fcaf28cff2ac5a9471b598c61269bacd2548cda2ccee4dcab41cff1939bc6cbb4f94b4fd333fc9b9419e95e8ec6e2e06d3496a578ee1b5264fa344995e5a91e79049d6d693d91b51e4683a6449893519324fa258ebf) (br 147 (k 7 11 0xff45d6652888a027faccc11fe8d98e8ba22af96a3459883252b348e224462e8f84cb1d17246b7496264451347d175552548e0227657a472947ca5a471183ad44451d46e564451b5988fa565995f114f89d46d2923d1d4462e2cc1fd671722e91b2d1f7f892a5ab747e262dcaf4ae0edd) (br 131 (k 0 0 0x0) (k 8 20 0x9fc45250c79f96e8ec8c31e23374bc1033f4fc7c80912297112d4dd50480c8e7e30c919665296ad1222c702cb454753557e7e52a63115fa7e6e978d18fc6c2fd375052392931504dd8e9234d4dd0ad2748127b85599375667e20662919ba3456a9acb6231730a9598e409439a8b3304b53762e80a460a38b90148d8e445a2bf0bf2acdd929259a9415f67a1462dd25574ee462932596925808d188acc28e2e688a311e4f8ee5b5985aa975b2253f63cae368fbfc639fe6e91f4bc5baaeff1471711a4be4624a689468d2acb559a6244b1e5b130c747d178d848d8f2d89ce4102a3b1c2fe7e91b4468a573788a3e0b563afd2f47caf8d8256d13753596c462e2fd1f22e8fcb5ff33))))))
(br 128
(br 147
(br 146 (k 6 14 0xcb45c9591e65cfc9b92d4492d324ee3252d959094767a4b4b5d091754c96cacb8cf7260b7c6ee6b3a7665a3b4122284cb70ab30c95996e65a9488a2f3127f1f) (k 8 17 0x113a0aa294e55a528288e153129288a62ca8ab7521441cc72ee462e2792f5491c4a15a9a619659c5d1341dbb55059e96b3297430b3294b7919ba69b2c6a9a72b8b8a4c8d294bd3b83852d37508f2b534e1209fb9ad4d52946e94b2b53d378dcf51f29e9b894c0c6ea6252cac972825069f3f8f84fd6a99a9f37166c934e2226ea5ad494b7495b4e0f451262aea4a22c747cb79b93f45d2b0872be569fc1da62d6a0cfc5bacc5ba0e57cac94c5dba27aa4a9ec741e471d13f1ad6e3258e7f8ff4ac578fac7196bd2b50a4fd2b47c5995f872268fa579d12b4de22a7a4689a3e7f0a0acd8e5bc0ca1a272f5a9472ba53e7f1d48c94c4eaa19263d3cc3222b55068b2d))
(br 129 (k 7 14 0xb396a530d166a79771b0ee33a5a2950e21ca0a6294969a6d9c6196b4719d5f1f0ab46d873716652a225aa1227b415de4626c9d25498af2d3262ab48ca52d63eb728e94a228494157d378da624dc8f4accb2675f9189fab891a628f32e9e19659c8d29166d5b0698c6e5ec726e999baa2a5231cb32de4684a3f0712946d3347d6a31cb79b93d69a46648af41dbb17) (br 132 (br 150 (k 6 10 0x92aa72b4753b0c72de7f2344c9596a89cdcb290d54e4a4f8b557cbc12f652cd551d61a2a6b32249748c9faa74d4e64aff) (br 146 (k 7 20 0x28f3f4bd4d1399fa56272a3e546128d8e5bc8c51cc791d54598aea1a63a87024b844af4813494d4fcee4295d2672b53d264cd1b31c9721493c793e48d2bb98a8b1e5e7f96e9dcdcd302d57f3fa3a9e4fe6f4b) (k 8 17 0xa4aa2a0c8c8bccd130d55d5655557e57891cdd434ad336384fed65bcdc2a656d34ec50e9323838256ba6aa92aacdd3f4ce2e3556597c74919a65a6eab6942be85ea24711e4852568227e97d053b34eca5a57d504d3b08b2d06b21ab2b4eeba2cb41a89372ae9d89ba4c8d13aa9232aa5bcdc959a7174be3b0d14134c791a68923475b291b528a11653b24d4922e3eaf56a142529570d576ab3d0aba7f3752cd383a5e2cc6ab1c6a952aa92a6396f3f91a274d))) (br 141 (br 99 (k 7 14 0x4dd2f45cff0a95f9063e92a1428f20cbf4488f16abf4ba275b25a0de61cb68e51ebeb38ffab8b53255f8b888ab6bf9b92d56cbb97acc32f4f2bd7e59a828987753cbf44ee62febe28b410bab5c745ac45139bcfc9b97e4953d64a5b3113d8bacea3a5e9f8be4bd064793d2829fc951d9b85096a54afe9f23) (k 8 18 0x30d332ec9790e27eb530d2e15b9fa573317a49ad4c3ab8abcfd2b2f69e4b54b48c91925a08bd5acfe8ebf0a5296a0cfd7e9f13137523a4923868a5376565045eccc91a82a2c94b59fcdc4896a13659e1c59d5c9bcfc5e8ee598dc54966431524f1261b92524d6a975f85a8936064a2a549b2aba86a3abf21d4629e25ebe5668243afc51cdc4be7ab54f849a66be946bf2d4c92b695a9f4128f4b2755e2fc9f2829b92a649ba8917a4f9d5861422c9025a8b55493ebf29e9b1ba4fcada7171255796a3758625a4fc34bd5d828ea95268240a6e6ecfd2b2f49f9416e9870d5fc7c9597a11f1755c7722e5aa269710e8992e8b59896a46b3518b34b53e5585a9926ea5ab347d5e292b32f576ff)) (k 8 18 0x65c5c2a6a4a57452d5255bc7c86a56af87759d2b47e2eaf1022464bab44088a61a4a36a861a4351754afc88aaa91a7a9493d8bc1c4fd8e0b34c58f3f95a760b392ac23ea9ea1cfd3307559cadfe18f3313f3756a92cae6e53ccb5052b14795b1c54d474a4c799cdc56e66a0a9e5064a4f94f3254763cbc32e7e2dcbf6e92e0aa228815ec947559bfe1a24a5bcfc3da82a39554965f0d9185558e45cfcbd5ec4deab5d1332166f2b18f2329299a7e91cbe3a32ca0aba27d6a48cb523c89a7986c70b563cdc192c3504b563a7f2f2ba5a875554b57f8b59bade260fa92a0425eca2dd47a29239296aa926e2d6a6bd0dd514af54891ad57b491864ccd326697b489fad8a290a92ad74151d299f885154756ea470d0b59f8c32d5a62a74555e672b8fcb4a5)))))
(br 93
(br 127
(br 137 (k 7 14 0x16656ad4c148c47aacc92ba5aa4a2d65232cb3cb925c1897b78b315d5f4a6ca2050d27cbd8fcb49ba4664a5b3f0d190ce44861a9ba46a6a724fd75928793065296c3c11e59d0444a530f92a226a91f3065b1b) (k 8 16 0x4a5675dcb751c31caf27e5a91888c948b5059225aa0a472524664d6d2e444506e691a132558484d6d5524a94a2281d3d6ab312143c439fad2a6921252a3c3cda2655f325122f4d113d2e43525426460a8a5ab5494c990a4f1148c1a2929aa9790a5b0d13dba942a3ab624e97c5a930959cdc346664dc92a6f332672d26f1148e12121a0a473d4a511166a4cb54f0b3a09929694a31e47258d856d2392b1d3729e9ba7c4a48948e4ad18796927b2325e91a1e999343066697a46b397c59a7691aa299c945a5774cc56cb92d4256691cde1abf17a86a821a5929189f40d0d5090d56892a6e9722523688892ac68a1a14c6b45a5d23478814e45298225cc196a729f3451b5fc7c2ae9f2bcdea39114349bc2496a1b0f508a1264a52bd7ecb))
(br 135
(br 143 (k 8 18 0x14a229ab2507d4962224a8130ad2264a6a23259091db3925132a0c86a647525132a0c86929f0fa4963a22a826a93350492c74d53b8991f422a532524b1d355024947d4ec50d04994fc34282aca9345535394b531445213790d4e531535113e89729498a42895e461928972be662856abd04ca3d33438ee3f894cb5112a64fc34a2c75254b9414351d3691d514a0a52acc95852a61a6fe30d6d122670d525394b521b49219894147646d114535682304dd90a9a50451304dd48d2196a62514b53465303) (br 153 (k 7 15 0x2f50311250b1c5283be2cb0b2a888ef7721260c9d2ecb2bc29ea19970d5b88eb38b73b8fe1dd434b90e197adacea1a5da281a6ca987b15d1d3b8761427722877278a31dcb231949284cb4ecda156912649713249956a1142b56389b21c48aac48d56a12d5a2bf) (br 148 (k 7 13 0xb55053114a5bc942472555542285135a93a44b1c4958e3ea04554d52926a9f69e356823023ca849127ea592c34a089f44c9b2b56b210b51551b2752e368a14491d15b450eb0d10f259f9494951391a62d126e4dd316896b03) (br 178 (k 7 14 0x4953725a4463a97a1292b454918c2957e2bd968993644444adda231c845b92f54c6128d3e31c3444ccb55d774b88f5b8a9a3e6ebd2622245f89a86474b79b84b91293564c95f83c83e9f274a125d96c72430324a9c93946e12141609bb0d5753f96a624dc65af6428885fa5d31146a9a258e4860612ea7cb54526f2524a8924aa0cc5a347) (br 183 (k 7 14 0x17b17f6716f5310e5b921b4b2a51a22a9921a4a7c44d254b90e23d679b96ed109b4b8cb5b88f59e6ebd09717e2635a8665cb79b9094852d5f92d4852565b1c9ba2291c0cb396753d13a98cb5e8b3a5d2548da25a489c8d4d63a0747) (br 188 (k 6 11 0x18ea497a68c7497c3426f1daa8d154d41a29ba44daa3756b21444b9913c2936196c75fc9490a824354fa2a3693a72a6a1225d4d224dd92a2347) (br 193 (k 6 11 0x21a88a9ecb1972550c32d125d4994ecdc86a6292c4c9f9a2bf14186a1288931a78cb9289f2be8617a81996891972dd1e9d9b85091268b1d6751c49adc5bd5e260ead131d7f5b) (k 8 15 0x11d15b09344424ad2fe5a6ea22a2ad4848992f64a264bd2b5aa4852d565115a890cb4dd1a30d474ea17b25354b52125a9a27526e8443531a29aa52953929214c5255368e5048eb4509171adabea9a9b25d59214948ea9b09109979ab47da89fcdd0313e51b1cb71aa34a8347cb8a6c24a9c9489a5e349ab47d0a24a2a9a53e5a9ca6284a221a30d44486d3c6998e5bcdc68d0c2258e4f97a68c4c819a29bad857a3b0911256a6425c9f4deb64da26d1da8aa9aa52c247d0896591e56a6425c9f49c776591e4da26d1d5852c249910d4c6aa3aa3ad1d0890a7284a62baa3a6ea14a0886afa9bb2c9badd549b99689b54a5cba7492a46988ae5b897c35254da864c5214941f445962cecbc84d1142c755d7e142449a2c72dd5789945282a99aaa18a4933411f50997c35310cb638cb869a3254468f8d))))))))
(br 137 (k 7 15 0x1214b5392429c89fa6335496369684b9672d2d4ab326b62775b5beae56d1ba7b1c63a73291234d45a95721638ab1dc8f53d378dd1c9b8b3545299692d4de372f1a24e8d1948a499288cd52d25f2512e4496691a63296383456a64a46c7a3c9c102974dd35968b516a34525b1c8452d5d6e2d45a9926e86d5252d9bc867e4d5219c8534a594ad4a1324dd4b5259385aa6b2d4de371f) (br 129 (k 7 14 0x4a51b197270dd284ab34e1a2aca19e94749e6a21ca0c85372aca12d53e10e91ddc6723d474dd2796a6232d41156b9abd2394c7c659a25693f48d1e504d1264a58f891a3d4326ca55a89496a9b6488f55adc44893919661b423d26b35a8b364956c7) (br 132 (k 7 14 0x2949e9474f61a4f66e8112f48e1a6315b918a12965eb303289a42a04ab50b4417b5b9b94faf8a89124ecdc349aaa0d1e46142558a15aafc50b2e66264d11379e91291a84b32ac9d97b1c9b98e12ecb10252afe5e9f0a14ce6e96a462cd6b270509562752e9ecb499a8f4b2b34134e5e4854f8da4eaf12347899cdca534d2365936b7) (br 141 (k 7 13 0x61d3116a68a673753d471495fe7e23a9acfc8ec8d319bb1caf26ea3c9c4dd3d4f95e6ec7c1acab23ca19b8973065a59cb3ccd3d28297a9f4714a6ec7c3e9666e888a3e9ea679f53e7e2ce47375f8b324a99afc0c747a0afa5dd47283574ce5b1f5785092e97a3c9ba46bf1424eacd8f0d) (k 8 19 0x51c18f3d51cb79fa3b2d050a425ab457e09796afca132d8e57ccc5f4c916a6497e52cdc2d53edd26b6990c7c4a5339b8a565a86275295994f344c71dcb34f95e23ca12d4c91292753edd2be3f27087344775fa9e9b8af48d378f8a0a471f32d6e0a12b4ab0ec5326ccb50e7ebf077344c75fcdc5995626559266891d45a541a3d94a4a833d1ab295f93f2f0cb23d5b53d8e2fe5f2326e47936b70971fd575142053565cce5e5babc1ddba608609bb5313256d04c35b8c32bd2e6a89accd4f494d51dcd15f94926e5b96cc38dca29fc379265b9329116fc32c6c3ec45ce8268d5d3f1f969671aa5053e5055e888d5296531f0778faaf3b1413763f471566ea4a52adc264bd3053e4e95a528c11b4d199865ccd6e59cdcc719659836ccd29504d15f8adcb4dd5a5375063e2953e324ab63cbc4ccd15f8d5a3a5e5bc8e430d)))))))
(br 143
(br 78
(k 8 15 0x12e4db4461878fe4f9febd081ccc7d26447536359be1e09b22eca22cffa2a5e5a2f681c3e4627e99c352149d0f6e88b10f4861ac2a544d93245d1592b703e9330f4b90e7f854916650d45512e45a06952956eab136558aa25cdd24d174a94a12a40ccc9945d96af46c2a682a7a662dc3ba6e4bccc612827d13b1cd6e8b2a69e8dd3bd3e1a68885254a58b94f4e4d145d3349e0e3753d1a32d28268c36060af86a5690cccd145e22d3)
(br 73
(k 8 17 0x10343d0d21e86a9427e2286aa4c93051725c34c5692e8ecce1a4dc4bc86224451d93a260fa4ca2ed3324b515c9f22e0627c775ecbd435038788796b0327d1d1cd334dadc25d1143c1a64660c0d135b8977faac8ba068ea225ec9f40e1e13f0f16a4ca9f034351769abc88a2e9c91799a4e8994f585294344d93321879fecb12e578af123349ab331bb1b86a3a15f0d8b857c851b8882d64288af4496429f4743093e2aceeb4c361ebf)
(br 58 (k 7 14 0x11689569525aa7d0725c9593b6990d3fc8116a52a3d16206868d390a2d5b1a73b1a664a4694cac87a064fa6d1d44adc3461a8ba0e4cd2946dfe1a73b4ac9b3fafc93a3634cbf25c5f92f3346cdd868dd4360649d314a51d83b0c25c895b9824457a12f0d3fd115494acb) (br 53 (k 7 13 0x9745e428389745d1d41e6641e4e32c7787adc1cccb26d0799838b450d8790d3fe36bf22e2fc9b2dc7787a06d31a693a0689b0c4fd2d196971baa0a5a5ac9c398cb9f8ef0f5b90f4cc23e7e95add564d84599655adc97698a09aa8e92e69c35111522c2bea5a8ecfc636893f8693b3bc3d7e2a481a4e9f1a693a3c88afd867f) (br 48 (k 7 16 0x4da7655abcc11829f2569d9294dc4b4eda6324d34588f55adc579525b97a1b53e60b2c369ba4854549c9f88a1a89b0c41d17446424345aaa4bd3461e96afc15a87b4d3e7f8d307719da70d4951d45c819a664c1d0f3fd5e5e8bd27cd11524c93e569370d45c87c1c549325693e31bfd7e2bd0345c4fbfd1365854aea65154879a69524687c7487a2e7fc956e89) (br 43 (k 7 16 0x40c91cad3b4589f698e6b725c4b9829b081a3cad20c9122d6e4b93eab21c4351769982af2622a4ab6e84aade4644d2e60b2c6992e99a068ea2e26e4adbb2149e2289b0c19695c852d86a2e486221de1ebf18210d8da4e8ba069f41d8634c86c6d3b16c7322c9b45d0f3fd5e40c87a4669ced5b12b2b24a4aa6d6e344992364dc352b45d0715eff5f8909430347493c4c4964281c3d9689) (br 38 (k 7 14 0x1825297a9f21c0ee43b0e1a45a2e34e0e2a71b4ee1eaf3fc9592345adc86a2e83a1ebf2068b9fe89b2c55a764593e34d3b133295ba6996a8b21e81aad6e1a66eadc4faac7fabcc16591144d1723c86a2e8eabd8648490c351d45d110d15591d9d8bd3452165c3c60a3a8bcb57e7f) (br 33 (k 7 15 0xb6a4aa2c844f8ef0f40c4dd9661c9c95916485354e41561b2d4c51db488b3b9253fd1d4689bc850f88d9483a2e928cb7fa26354c3243691de1a49e235125632cbf258bf468ee21f2188a4f2909bc46428ba0e9c9fe4365a32e0693cf41426ea068ba269f41d865286ec1c95a4a9db4d5e1ff1b4ad7e34cc306f11c979fa6644e5a81a468b56d6e2d293a430f4ad17253033fd9689) (br 28 (k 8 18 0xaf45d071ba4592e4f8c9579a6376228b95f3760e7f8dd89c843fd1390ce4579fe22cff8ba3a89cb469a4690a82a6941484dd9ea6a98a5a30ccb94c0c5589f12da69d8bf4d8c12fe88d9596357422ac9b222cbc68bf32e530f0c16591361c9c4b9928389b22d6e14264a2e83b0c9b43d5e26c9725625916b72571724298a530713e5b9370f495a64ad1b30c92ad286a2e838e29b5f8b4a4e90c3d17243033fd9689) (k 8 17 0x41ca0a6e41d1769c853908b27c776561a469ff2d088cfc6313c9f65a764dc3c9aa5a98c0c5b8d583a2e899fe1a657cb53f187031aa529fe9dc861a45d139286999232e6e6ec852788d4496a8a9c911475174e5079f91145d1d4e5076984fd3992a8a96b4468c84344963baff0d87898b0ccb818c332e4f29169506423565a2428690eaf24652ade068e92b8b95f48e0e9292b4eccb7f95f4dd3348e233d09722d2745d034fa0e24e9fa661965a91a068b56d2b25a87a069b5b8b726c830ee4392e25c9b4b5035bc35173fc2572140dbb070994dc3d5e09f1fc8f22ceeaba6f0d25c12a6ec352995ab69dadc95c5c4949957982ad91e4d96f0f27a8788f436429892748c9b43e53076984db449920c8da564dc351709b90a1f0712e37636ff5f8355259fa525152990c3d1721e30653033fd9689))))))))))
(br 148
(br 73
(k 8 19 0x2cccb96a429cc5c8badf1b256a195b50e2f0316645c8f27d8e27d6e8dc4c31ccb34e2e9da3699d3c2de662824fade068991356d214353311e4fc0d8f3704aace269093e5198f5bd4f27d415ba368e8306272d4f51d8b95e50d3781c9c4de428e82ccdd3061b2d485398ba36bf1ba44d2e0875a943030b63da567f0fe5ba2c495138da5ca1a6f275994640c48e068dacc4ba355625a24b1b435bab35784956750e46559435aaaa96acd4f2472b25a8dc4c6b1dd8e48cab4ed210c12ae5b0d14149535ada5a1ec8d5064611a52acc816ec6d7e31d4549d96ff12a4083dc8c974c6921ec5fa5d31ae8610c32517e6e9827d1be1a246989311b53e1d50286afc7713e1829f5f9a69b2eea7ab63d8bf31e973716e5098252b2e2e4dc7d26e8998eb51652957e56e6e65c5e4216e69cde070f)
(br 90
(k 0 0 0x0)
(br 63 (k 7 15 0x44c9b53c31ca7330a15995e1ad2b5b98f1706eacc8f3488d48992409424aa2c2556e639f4d112f15f2186a8a0b32a97e184353290a6ac365a9385b98ec9284d349c63c8d1781a3a29e45abca14ec91c0d278394b30ccb31c9aa4327898b726caf32c40a42bf16e65b461e89) (br 58 (k 7 11 0x609225f91a9f26c5ba0644d03618fa45a8c1cc975b9466186f1f57ead186a78c98b8a6206c9459a25facc3446f5fa945694a23cad26c8692ba2a3a9523a815b84b85747502b7658972dd0759846acd8e9d) (br 53 (k 6 10 0x43c2a9ab2d21e44cdd969dc8525a93a361a2bf87a843061ecb186879a64798f030ab22c8f2851765841e429759842a8a43d216aa86ab638cb4ec4359688a54908614a995452956e9d) (br 48 (k 7 13 0x17e5b982a30d35ba541546d2148f6493646893c1cff46d0343d2aaf246515256497eb30c34a9aaad0b78790d6991a9f0955793e2bc9f559821126eabcc1658dd2bd663244a9a2ab2cd8e2248f21e919a621f955f541595ba8ea544752a35514459664fb32649956e9d) (br 43 (k 7 18 0x479bc8b3441a53332491909a2650cb750d4450d22a9423c9213469abeada534c1b2860d3581d2aea1bc8b45cd1aa8b2c861a8ea545798e8526668d1491ab2d51254ae364bc2a8913290a6a98f2d2544292b21868bf2dc9531ccb484d1878ff32cb725ac749d1b43e2643d2149e0e18e4793eb3304879a6b72be0689) (br 38 (k 7 15 0xa12372d40ccb0cb8b895a0a4a41d8616edd34d16254a5688fa40d1343d070ddbc909553565a45d1d43493c1d1343edf9714581a1e1a65fb0d413447d908c35047d3465b5b1aabba5ea0a4a41d13619a23ed1c40d0f579fe5b98e2bcb72b4a55f99733121329a243d214752a32444b754a21a37c5d4114c6998e8baa8d1a2887c5c5ba8b413447dad865abcff25aa2b1cb799955a3889485aa9d) (br 33 (k 7 12 0x44c86d3c6396e65ccc65a0e4796e52982375671716e6598e99a2c639a656b444f52d63982569f48d8ad9bb2d10b21868bf12a68a42cb878c749d1b43e262856b4ac8b4ee0e116b725665b0c579aac719250ace0689) (k 8 16 0x63c5c37d042dd028b1f4d112346e068ba3a26f2d26f0386a1e1668793ec78992b43e0e8915e658c922e68c8e066991747513968ff4bd138d85fc5c469bc659f4d187840d0f46f6231ca646f2b170da4ad048da26c34942a9a68db440e16e5196663c5c4195e255b7474d58bd0459b445b9f53b5b08d4d4d58b90da0a4a40d1341d862cc812dc97a95a2355253e886d04196aa4a94a6ac5c6395ad11aa7d4ed1c5595a32d5e7f832cd2a0a551d514a55b834aaccb344a1106a32dd8e21eaf3049d936b713783b0c5796ec70c186a368ea0e87afc3461ecb448af1368eadc4589b4b9a2cb20e959a26596ec708b83a564d8c73457e65a247333))))))))))
(br 137 (k 0 0 0x0) (br 78 (br 163 (k 6 11 0x31cb70bd6396e8bc353125a8ba7293a36ff0b390c1c3a94a3468b11296908ab194b7aa92d3a94b0926ea7a564ac86a8a449bb0720e9b5b94518e5ba2e4bd174b61f0d48596445a733) (br 168 (k 6 12 0x41c41cc99ebfd1b27b171a62cb33376428ba370d26eaba2ea1a5e1ff3386cb53922e8dcc452a4296a8a4dd1741cff31e671129a2967b09) (br 173 (k 7 14 0x2469ca373713f2961b172aa9f94b2f4741d4a54862f110c990a228da72ff41c96907196aa3a94b0904aabc9321e2e3fa6e2eecb8a52a5a244ac2971fe1e2bf374bcff4ac24e3a95a4690a2e86a06cb0d590c1d8e11787a06cb21e9b41d6e0a9ad755596424294288c1d0f345a733) (br 178 (k 7 16 0x3fd3f45c12f2d7fa6e6992d34e5e90a3612e3aa832d8bc353111790c1c96a42ae9a3112369cc7441896aad2125d96a58ff41d17346aa3a94b090d12266ea793f225319592143d098390712a44cac9b21e83b756e1119badd0f22268c1da628686cb42555e9fc5d4f24281a2f3715e5b9173462284a1b0f4bd9733) (br 183 (k 6 12 0x2564250d83b1c83936b712b88a2e8792d4ae1231caf86b2c41c3ac252d142698eb0d2131d10d41e4296a3a84996aa1a70d49d0747511a29095284b95683c85ab3d) (k 8 16 0x5e9a311475270ff81a0e2354d1d6124fd21424649a6758689b957098e88bc854153d1d2430932d5445c99346429891b4862284a9488aa68eb064990da7911ae9a34509192eff41e42d50d12266ea7a56222ab2248b28cd12860e4dc8926f6753d2b41d5241d5e1baa294b2b21e9b21e2b8d3075b8af2dc5bc3c14a6aabe429890a50a23076985798243c5c869975e9176095f0f21e4ad2140d0d4455650888a6243d3f4bc375de1a97225522255ec710d4a90f1374349b1d53d4b9570940eaa40e8a52add973307fd556d2ab5d9091b141559bb219ea72a68d313f53596a7a869dc3d078e88e939a6cdc157559bb0b3d26ea11558ea9b0f8494d2133d4862379)))))) (k 8 15 0x156b70ee438fe2f9572b12e87b4caf21e7f8fe5a86b5ba56558c75790f69a0c91a369894959d2b31c6e982529a331e470d9b846d4b2aeced18a59593163cde222469bc2481212c71826e94b0d8b8579823065b0d49496c445a96e569565195e48cab63863d6d2f09246609bb1b7f88ed749892584a5a3ad243063a7fa8253e469dc3446e3a46e1b1787afc2ef5f22252afcb79ba9e2de4e2fe2e2a4bf2ac63d754923a92a46b0c351787b2c4356e3ba06548bf32d6f2de2e9b)))))))))))
  · exact (br 105
(br 103
(br 137 (k 7 13 0x31c23339246367e91956d0415ab14b98e530ab7e90a3f51e2cc8f6aa227d09cc6e2a5454d455395063e2c33946cad43e6231d415765a4e49143cad3563288a648d91b21c7b5989131d563547b21c8347ad49d89abf5314b519444c72a52f17) (k 8 17 0x28e43ad53143498a1e273318aa5a938b12bd112b632868369fab924e2b90e7ea2ab547d0c1225691f2346dfa96891ce51b8aa124ed1b56d358891b2ceab96793a2ead10953e7a1175b8288f2767bb3ce6322232d49c4553d9c88fa394745d5b19a189cc44fd46c88d1c25632359627ea0a54ab66286acc536724e6d20994aa9339a291b66866ab466c6cd584947514d54e66a3553945d099691b988d527ab8a6aa7c6e0a53d193541667519e8f1b8aa1a122569153a931b399a2c4c72ce9e59c9731f624c74648d155a5314b72a2cf0e991567d1668b1064895a9cad4a591659c5dfb1f))
(br 133
(k 8 16 0x63c8d374bc13e56b2d1b9394f979ae514cd49d2f9bc2465a129bcb44eca3a76d79699632e5ead8684cd4f6132d9bc4428e4facccb0b34fafeaa8ce87cde5e6b89f35c849ae8796b3719755968d78dc5413a9f20d0f659ae60a361666bc552d0b56bc6d237e8d11ac4f95ab322ab294acb35e233111115a55b04b9478d641859e5a98a6f4727c4792ead5984b96647c6cad27b116b835532849a33746ca2cc484cb597191966a9825166e28b2f2d2a8a8b3749c16b4d5689731cd78d89f2ccad35d973d1965a9ab558494d09731e5e4bd82659ab0925e6bd065a988d15a54f17268d44a796a68a373129f495152d7ec7cb09128c9314651fa78b0a32cb3f4c1a091f459a30d)
(br 138
(br 135
(k 7 16 0x12f1a3470d654c4be8ecbded36c592f9d8d119b1765cdc9bb5c51cd74dd3b98d6c5899a30427c8b588b13fb2e626ad3c65ab63444f9966bac4589acae93b5969e9398d0c28f9b1ecdb56c9796a5e9fccb23d3625e98d1cae96b374f85aa6c8327d8f132ba68c3453d3929f435e56b608c72bdaa51d3735caf31cc12f59719)
(br 107
(k 6 14 0x599364b9ec1fc894f88b225424d93a5484fc5d4126d62cb24c4f972a096a8f082c59092b8b327d8e2c56ac11662857227c755abf4988b59ea0b11)
(br 79
(k 8 19 0x59a6a898b39b8c18c838a653916a36996a298f192a53b4714725cea51e6a179199b91198d6c2cd96459b631d3745c971dd3b1f07745d6a6691a6598e4a9825797a082bca6460ce45999a659e4a94653a43139464a9a3a6e438cd8b98e3348c8dba3b3eaead488af4c13a9346698e5e98226d6a23cb332ccd166c131ca92bd3a5716a0f6b328650ad51f6a89b2cc7b978194f22a99a5491622ca924da41f4f25493b7b22e9bd159615c9b99666d1c8bdbd1f7e8b33f48b2d582b10a936d564a8a9579372847d47d6208b659363890b470da8f4448325caf5e8993f48f668fd60a2425e33a6c7b22daa16a63c4d1f2bcb34ddfa29f395e56b57453e8e3b8aeac5399b98e31d569914f47e8e6f26f0922d9622f37889fc4d8ee4191e93)
(br 65 (br 170 (k 4 7 0xa19669916657a3e8bbf4a1c444c97acb) (br 177 (k 4 7 0x672267f5dc7714f97a26870daa28fe88a5d17) (k 8 19 0x4916c4ba2e7f1262a476ac8de5eb1c639965895efd06db1c8745e3623f1798ad45896a4c51947c47c4f4a24c8f2d897334cb2c4af2a53a126259366da37432b74f32c31e871944d0e1679ea868987f98dad3b59d1c23e93638b63f93547dfa24d1347c7f5a881197a516c639fa5aa746d936a5ae6a79968708bb5a369dace8fb72b64be264ee3252d5b8f8cb56c98d3c9ca6a2ce5e98c4cd28b54e9671f2362cc8f6a996b5c668fa92b61dd198f91f4997332d5b15e3392e63d0c65c645a97a588fe4b967131671fa3e6c4ba0a2bcb33f8d6548b5588874991947d1323297a2698a1c478feb3a3e342746d5c9525ac6b12d665e8a9284bd126b50963dacd8e0eeb54255e51c9747dfca7ab632e3252d5b8f8b32a4c72f62632d4f4645ec7c5e91f1313d46531b58b19dace8f71))) (br 58 (br 170 (k 6 11 0x3f51156c5eb2c3f8b6bd9824e56a32cb3305fb3725e9ca2e4be6f430b3304bd10eb597c4d0d1967ea731f) (br 177 (k 5 8 0x7f16cfd2d45a58d3f4b5579262ccaf2c47f3052f47) (br 184 (k 6 10 0x2b7392123453d9cc7c25f399ed3c8497b25c6b9ccdc4e5666599a639825ec4c21636b0859ad67265c650d) (k 8 20 0xc72d2c3aee8b98f1b1542d6fd1fd665797a63982971622567a8cc1452c2bcbd2ced29cb2cdb4ee6ead95b4ec639967ecf69e236b332c5993b2d55e4bcde861426396b692e463ad27ece559898b48b55a672ace145cad29ce749cab33d8f89cad77b16658da48d959505aa60ad63347047c4d3d47e36304c74b85c917134660a2f6a59b69dcdca0dcd5b2769ed3c5a5735065e9da6e9aab31328284ab231e725a9fb1f10a6a98265ad719a3a1ba92ceb99478fac2ad87e997471662fc7e8651c18f2fa3a5a9b25e2615f478ca1b9b12d47d662d93d4b51943859d9c8cd6c54e3697a334f50c5c9425ac4ca392f1f9ce3447d13638af45cb18285995efd304c74b86716ac69faaf1667e9829729e89b1e8f7f)))) (k 8 20 0x12a65bf44b997452bcb52269884157c991dd53a78996891f53d5b23d134de7a8c9fc3b82ae6e3bad51e930cb23d0e5d5411fd7b5166e2bc57ac4c724c4226e9ea329b1ad4347c63c4ccb1e945172acbf4c72c8ab25c772bc36d564c92a26d6247d37579fc0b71f4dcd63b9674dd36939c88fa9e9b9fc2f66e9326e89a3e305fa25c87588b644ccb16c870cba5b27373f9262ce98cdd4f4644bc7ef647c9363d1f52113a3a469d9dc5f28e9b28e8fa46cb08716d7ba3d0c43a2493cd94516c65a3e899fc930b12283f912cb26247c4d0f47c69371c46395e931a2ae868cdd2eb1bf88f92eb124c47d62304bd388b644d0e1b47f5166f47b8888996ab21caf1566d9968f224444daa2a5c3ba4ec647c57a226597a7f1725097a60a26aa67))))))
(br 88 (br 134 (k 4 6 0x504fd24ed5304a09a2bfc7cd7) (br 140 (k 8 19 0x6aa367f2869b9ae930b59c9392d4cdb0aae16b394b68625a998d89d4b4cd56889a7f354152d6093d4b5456ad1c4e45fe8727aea5a32e8a1af1b286ad09f5992d2be866bb2cd59ee5c1fd966a9235f67220a6a96aa2ce531167274b68f8d14735d965689fcd52d608abacd674f4b56aa378305292287b2c7146c7b9c95a20a52a6aa2aeacb2b53a32d1b6686ba656a4e53d1858d5d5691b43ead5aa4d49aa6e93ab35d60de45d5693352d5859635e362d5aa5752d60dbc96865a447b1e6728d89d1b52d6a83eb556a524db60d949a9434c56a6694346cad32d274deba46d674c68a32d1b123393546aad67b5b09f2bcd725f2e26b393344cd14b53c91b354b55289d334b5415a31f) (k 8 16 0x504a1cf427d6b31135a095a98c6c4f93189c3c44d4fa3a8656545504c9aff3d9ba37171632b67a56cad5fe6f2314f51cd1a8a8a4f47753ca2b0a4ab44b59c94f344b598c7c2e68ec6af2b2a764bd659ca2e282a7d1ca3c6c9dc5d6f9aab6132a08992b5a31349c60c5d2398a92292a8cd51313a54923392728b9533114755e272f1af231326a95a65c9e7a3344d523a7a7a68d44345fa6095b310713568e27d824895b41182d78fc140b59ce15379ea8e2d63f2d))) (br 143 (br 134 (k 5 9 0x9aa5ac13552f35c60997090b32e555609966bd043f522d1) (br 132 (k 7 19 0x3349cd9497a829cd44569478d8db978aacdcd765cf415a9f13e7f23d964b95632d5e688d5638af2a59a5558289066a7c7723d5a5e95e638d54b5391672f46cfe4d0b38d9326a9962bcc14495c639ae2f4b3334fe6115e3b98255916354c14b98e6b8639aecb1672f2729e9af1b3f9ac9c856b2d4b36c97979398d836ab4c7354bd30512750bd4e55a4e5654b505609056a8a2a969ece63693) (br 126 (k 8 20 0x16a2453968a2f3d1321e6b25c935256722452f45c95a49a29d13a1ae4bacc9f32ccd31c5cb069e68d440823ca7532236b32acfa245396887f8b9395a8e42962d8823c9569d4c8ab3e8ab46d6a275a28b90ca796a6882ccaf4ca74b9346a229e68c4c68cf45d4be7253d173452f336924d04f1e53a2762e4589c9e52f3356a6895c5994a6095a5596a61166609426689d689162ce2e6b0305329d346a24f69231caf2d6722d65a750991f51734572579825a99a9319aa28cb31cc15669e26e96a97498b9a289) (k 8 16 0x44aeb435ce8eaad04d114727cad556832f48c93141c2ae62eaa2d055a544c2334fa45951a7a2f350935493a244c7346a33d2ca3ca0a669393567a1e5054e4c13353a36d05274c13349a20a9d334ae274c1414cd30832cc7a2a7569304cd358db4f48db35053a8d546c3b97245e7a6dce56908b2ae7aac92a6dad465b34fe13e3f99657a3660b35131911b5a93a608aa917a2aa29d24e0b312b2669b635a2f2d)))) (k 8 14 0x193aeaeb79524a894957672b9c6d37155ae99aa8a729bcbc6b94d18f5327d6512aa4b56721331b0ea59956cb12a35ab4b289f54e6ab3c46ba2acb546c4fab4d5a28af66c642b6bac6952574b2c6672a2aa3310cb3550e3599a1325adc4812324c9125cd762254a832d226a094353d375065e968cb36d3b52c5996a5c9b72d4d62e2247915ab98d891225392e4ad91bf41e427dfa36a644c916912a5660992a5674556865a64610b3b3ae6a1a631757825c834c922b32aca9638991c48f286d72b456bf57305))))))
(br 109
(br 143
(br 134 (k 6 11 0x314b10ab6499a5c91eaf14ba3ae61fb1c0da45ae4b14f98e11f4d4bd5e22495649aec12b264a125ae322bcb12f5a2cb) (br 130 (k 6 11 0x1169f08f4f92264aaca916b23d12498eeaf1095594e212c927d5e27c8326ec2b25524d5375559a2bd82cb14355c8b5d5524893a18da6d05354659a4d51960ab4a08a6d1cad35e7a15b4135e6b1b) (br 140 (k 7 15 0xc92e457d5b9cafe4e6ea4552db5a9acb0b1659725ea3c938ab52e8e64c6c2f52296ab4a3b1a56aea2b69a648ad314b12bcc98db345c4d75d539658bd2e4af8db1c20cd78d866cb56b5351b56ad49ca62ac8a3a934346cc94e65a2b6a7ce66a3169ac1) (k 8 20 0x554c951d1b4bc60ccc2d4c797d14a0a2e5a957658a1a6e64ae34128a304b9a096ab4d542368530b89264c144909cbd44a8a8229d92aab465e0afb9b0667152b2a8a1228f415642acc5344afaa9af09658b8aa448abd1e212a49974718ed78dcf42be2a6b9625e815d5e978b12762acb08a97956589729946da22651b3b828aa1a968dc2596af1a2b12e4bd9ea9e2acaf42432e1297a8e424d73d2151b08357d32429dd4f638995a83bc555553d8339065d1cc11969f35e8235eb21de73350af15ea8b1cb59793935c8f8d864b4414e35956c968aa4c765855ca94f91e5595f7360cc4c292f46ee62651b9e93d6586498a47cbc57b049c881a79552067acb84cb4ad))))
(br 140
(br 133 (k 6 16 0x11b15a88a7e8dad4a79156b996c109f09764d4b59d3f54d4663a9c6098e9b14751a3e861834343c6094f4746cc76b8ad29d0965cb4a695d53d4160a2232c8899256a9d9a3046bd0d6b37) (br 138 (k 7 17 0xb5226c71475bd3f4e46b9c45c98e4899a4f889234916ba1d793268651d399ba8c6ba96969419b8935bc4d559aea5a84d1d8d16b633268650c57687374ed09bf884b5cc758cc943eea44d3bb59412825aa12931d672c128e87a6e324d11a2d4cdd0f5790f10e9950509608a0cd53d5ad2d6698ecb1621a347478c78998731d96314c92e4bd2c5af1b) (br 103 (k 7 13 0xa34445a922ad09c99343518b926491326222d49156a9c6b1dc5590e4b98f13099444ad4b8a1a221f4c58dad42d4a596962792445a8e2569933942546d71394b56256a1246d9a5ca3c4e5270b2af488b12be5a2be12cb) (k 8 16 0x19a2e4d75a922ad1725a8991ec8563ce448a5a9e8ad6698ecb07b28d6b1128e34435b34852455a49d316592d88dbc50d3d5e9394f572648b52455a172a347896abc79424c765a23650cd568ad324bd31d9688d6c9a92e6b9726894a1168da87472f4979685150d4b55ecb35d2228f4358457c6d9a3456a31b5d2ba35e729692da1a37350fab5608cd1e45197a915851b2bcb526a4ab06de14656a44458fac12d6ca27acd0da87b04b5adac429b2d4268e23d133245a91e84b5d6f8d88da12a32128dad6caad89121517424a68a75ad4f26ea698517a3ab6cd65824e7b46ca3b2ad44b51b28d6b6956ccd8890f58c87a4c6b25ad2ac622f439b8214b54faae9b471095196a55de46b89b1ae8665a2655dbc5cd6d82c5))))
(br 132
(k 7 13 0x28f4328eb1a8653996b78a732e2b2f25aa7a92304a7a1a9a53e5f331972733c50e7232c2055daa93e29d5d2f5af114e488996a0c5e5a223632cf474e51b9795535e661469c8d74346d5b0a1aaeaa2feab61d5fb18cf9cb2e4f3d)
(br 134 (k 8 16 0xc1286878609af0f1827ec4c504d1a399343989319d87e9a3319bc5435d3758582586860c927d565e962c189ccc5c9926b86293a85aba64b04fd98c445744e9625c8cd4ed5e32cb9b1979324b960d0431cab669463349f5798361141a38c1649a3318aa920af31d9662a6e9919ad14ce1e4ce232f2c25244dd0d8544561ae9132866ba27616144ca9619686379ae89dced650cfd1438acbc8aaca64d868255425d37430caa735c889fb37998a3aaab1d0c99c44fd09d504c1a3962aaa672fa7cb48598aa89612c4c55bd514ccd1a18fd0b17ed0eb66090b1626299f6122c55a9c4c8d38515e66b4596315333466f27) (br 130 (k 7 15 0x18a19ea9314c18bcc50f17232cd70af3f6869fa9c579531750454972d198c548ba1e8a93145e8733139659726898e6b98b1b0cf3153d6593da1c9c7e857de4a92e46b8faa0cc4d1282b8a229ccce2a26a99aba68c561e0c1344cd3255e5497315183331973d3162e3153d93cdc15a3a912c1344cd182b91fc60b1e662e4c73359e344cd32465a3699b1c22552c1266639528dae62a3358b13) (br 126 (br 137 (k 7 12 0x1a2b51825a9a266ccc2668da74756499a236a95758e324a9608c1344cd5ac541fc6f27d155493326b4113f154b5825a8b516aa932da214197a669f32d9ab108f2a454aad626491721c3b906972ad6a4cd9a236b5294892a58ecf) (k 8 16 0xa92bcc18a98f314cd17324938b531d274e51145c8bcb6ce4cd2f2c456c2ca3ab685b1d2d49e62a7152ac90b46d5993a7214a50aa5559689ca163461f1549c9f98e93c451b98b2c19eb532cc18a95a88a364b50b18f1b444ad32e7ad722e99a5e85a360cf5a98e2b5831146e634f22296a4e8d86395f1746d0b9ed245a72a9a8b4933acd1cd72d3398aa5a938b1455518d90b1154466a99a5e93a245911e6b9a24459a991159aa6697a5a9391b4b52798aa48a8c72c4d197a168ba4f594e67b432162747558d0f2d498aa2a0931c4952c135c5066a99b3498aba68a72cb0af2a54e9ca66c98a8555398a94fa8a7b2f4cc4558265cc6222d4cb968cd2d42a4a0a22c95799a608a0b44c135d6b15282aca5a32cb59cac42e6af2b4a96599a5a9af3d1435fd925a982669af338b90b4f64f37)) (br 138 (br 137 (k 7 17 0x274c52a58e3156a66a64c294127eaaa8258ad5374b427cc729ccec2b585cd0423c9bb9956aaa1f314deae2ac31d71695574ca7c8f9783ba7cc72ac5a93a58a6e72c1066a44c14e4c9559ae1bc42ad4a39929963c6c07f33c89a0aa5566499a629822aed61395499b4127c9b58aba4597a335a2cb) (br 155 (k 8 16 0x5cd976146bd84890bd5782d95ea76696a19266a9c992d54151cbc324b94c96a2f499504c951ce450e66488b9214995a8b5265335199b1128eb9b1649ab650d313147d4d8af27c5e126a32c4a92acaf1d89b0b54da7caf238b155c9319248a6c99a5a989369f2984f9dc872f941222a1cccd6273411235d10f5055e2dc5d1e2229cccd5d45cb56bb0422e3e93268ac51e19d45164913254e505794f956192589123aa4444523c31115057d48e7c58aa2bed1468c3d5e27ca71394452245d5d87abd3a25e88a9d413452d45d9a45c3ea455708f8b93f0f6089aa9d5d50546cb) (k 8 15 0x13945c4c9464784e95257a6457a3c48a8e9ca8e7b2f096a4539c58a3a732f45ca3a732db388da5a9945d8a29c53a8ea0a2e9b2368b96ba39dc27d823055e6389b54d843a8a745e724fcf45891729d5221ea9458ab2bd3ad19884e99a6897b2f4e54b45c43d175798a6397a45c9b60cc6aacb272889574cd3fb091727f3355d1b446e655c9dc6d11cb83dc6d110a71bc8b54946cb9e865a73314ceaad708f053d85575493a63b2c55d614d887a6d1e65b049dce662444d7214c199d6c4b95611153996c913632b5c5ad466091e65d1ee628c970a6831ac51a9c8f1569bcb8791468d982b92a48ba66a0933bed1c96a9739b08af51cb56884d23d5725c98ad2acd1c25cacb1e5ea3aae8ba67550b496aa725d4797a3696d8c5d546478a9225962d622d715f51d5bb5af28ba3699ce67b43))) (k 8 14 0xb542d5b0c5a7d44674d750e5a8bccc9aa660b9aacbd33a89335552f9c85cd95553165a14e99ce412572aca725ecb44cc5d1b5a9496255966cf412aaaa6b5dd8b323090b0eab2cb4f2b484cec4999e4610d7ae98a9ae645c9338d1995c8d2103994ccb4264c56b93f692b56a16ad153c96a96aa99f3d2ba9ecce7212a5ac2ca6a5ac560cc463996669352d4cd27264b1cd71fe66448c12c627daeb53358a06bce579564994b956b531d9f13))))))))
(br 107
(br 84
(br 134 (k 7 16 0x2648b4cd09053afe39916c13390a19d3222ac133cc9518c133d1f61095588a322dab6b0b133e4699a628fa2624c7f2c4cf51d5c5992b59d136091e51d348f93144d1f5854da09312a32342d1547ed647d1625a98d856b4ad4e84b2c43e629da6e42e5a1e495998609925ccce262625cccd0b95a3efd) (br 132 (k 6 10 0x11552d2d45c6a916659821e5154a88b32c93a5c7c50d0e2e8d64aa9651a372b0551751525596478cb33cb3254b5569473d) (br 138 (k 8 17 0x3f4a316a8ba67611fa65a368b8cb46c633f48fb0dfc8d91f9713f5396a8ba677306fa08c18ba665a9dc19c5d7e91e2558230562651354b4b5b2e47d04bfd65516a88ba66d59c8d546d462e4439024fad4c77e85997a639364fc5c2728d15ccf2f646a722d973d2367ea7221e9fa16cb10a51c6c21d726598efd12a5894699b06634f14b1bcb31414d696879069e18241cb85196641d3ee64e4c94d8ca1fa9ccc4a093e58cd4a8ac29ccb46a8ce51cce7b4302c72ad5afe9b60a7a26daa2cec15994629c7d5e42c489b0a63171469ed0597370d529ecbac865d3d73a586b22c5a9fb1b11a5e9aa4fb2e7a16b53b2d1b305631f1734f48932c64a2e8219664d04de0a3c5aeaaf907413e8c1116a3998cf2c56b13) (k 7 13 0x25a9ca6e99cf4609334e8cb67c4d2b19632c93a58cbc192a1de262d5534d66212a98d2c658ba4a94245cf69232c930ee44a2d7dacc7c5c85c9973d67a561665c996cf9894f2d63f1b1826496a67c3c504b598a5a4c54550d374b63e99a1e4f46760ccb256570b))))
(br 90
(br 126 (k 7 13 0x1134ad1b43c9898e2e4814e8c31509d5f6b2458c31f10e4e92b0b115acad2348959e5324e9598f9d49e93d4083cae54a2082051641ae50e4a946a7177456629988acc61696a1e8b879256361331b43d46236b323cb095aa38985392f594e63ecf) (br 132 (k 6 16 0x4e93e479164d97ad54443f92d516564e8bd20d4e67a3e8717a2ce4426c8baca37830ea62dd44ad1623ed546d074b2221e636478b24097a56cf462a54a398a9b8c54ce5633e7aa3) (br 136 (k 7 16 0x204873d95b3d2543da8c336279ec9ab55659e8834393b4d51b0f6a3acb315191b4a86aacc8f28e26336afae6b328e56cf1464f4a353cccaaacabc814f43b3cb51b4ad374394d2e887c1887ba8c2cb4bd2335d9e9594ac2c2e6b24a89f5192d45d1b4cc51ae4694e67a0a35cb129ccf498d668628e6f152264d8995192ac5) (k 8 18 0x1e5390f69c902b93155713348d35ac899cf67222c9bb0845ccd23ada9e26a96a733da19395066e52d418fb544ec7b519614e53147ca745936c12822c91347d3d9c8a35cc6c6393a5399e18e4d89b47c6c43936d52b44e93e5391e568cc6a84da6672411aaa6a724f9e84b8fe42d154d99e5391e871cc25ccf29d0e4d98a7b1aa8da0e960a72751f60a1eb203ba7a9d21ca55991e4f9161b536d504ccf566a591e4dc6c5d54e4d98ac13c96f1fc8ad1c236992b5664bb3cc58984f93b1d536d51356a8b24797a67c6c1e67687b0562204408c31522a7513e1dd359eac49aa4695896a2d3b4ae864b6c24d523ab9475953da68b1082369f4b3266361c48156858933891333b9cb3c8da724553a2054eb90aea3947588b15d54ec10774c9624fb154719))))
(br 99 (br 94 (k 5 13 0x45d091e50b4f936529094352d4554ecb11388a151b2323ca121e542d512a8990e4b936c1) (k 8 18 0x10b1154b509465aa2048d659fa9d24442d094650d2d67ea368f91b436a2a3c15134ea643562a42dfa88a66848934ca84c908527c4890a8d265964189949822502fd103434e427ab9a326b65a7c1ec7f65906994e8fd64a9c03e9195d3235a661d47b26495a4699b2465a56a153a8c828998f89d85a664150d04ba4cb38fa1a87a2efd079969228290b1153a949693a1f5178ca0a889054550922b4323282d3484c454ec51132553a44e66256163f448e62a1a3e95a5486a2a18ab29e6334b28ea8a2a8fc154e1e495a55054f853a12c523289a6253a131522289a464362a84ccd46c104b7ea2214ea096d3b4ac43c2c85a651149a360ce88a4d1b358445270513c49974256fd4650d4454e792224ca1cf6216fd14f1113a53b042760a43a65664f4c52721ec9f3e94f1522a86ccd46b9)) (br 96 (br 81 (k 8 16 0x8ca1286cb52b11a0af234ad1b4b51124c25cc64f8ef475bd322654e13a4ccb51b48e12c5256b2a1e89a8e8da5a2654129e32b105c9333589a6e9894e27449a24468c2c529c6aac61a9c88d27695a6e9329e2248e133326a25aace155d11653cd4818c8ae853cd50319a7a664ceaa25aacaba354b127e6a40c6533a18a0c8ca0973332c32d14129e325ccd61a5056b21e8b1169dcce2613a4aa9ca5b5e53d6b87a2cac93a64a7227573333166315) (k 8 17 0x569131e46b4fc7d0b1fa9993f1513ebd13a5e83d9dd623074f06b2c4a73345c568b9828f235a2d094fa46932164396250c8f19d2a12a438ec1b408478a65b4f8810ea9312664c149f25429a1d1612b27cf245d6567414873186723ca589fb58ce47a2cd650c8f09fbf5532448fa592e8b3989f22a8b3da9c0c652cb6399164bd0c2b20a4adfc3f0994a97a4599c7b5392346d150da87c641ec4fa3ec246515abc356256a6c184a586e82da44492a4ad02fd10e4aa448a8f685c3d4e51d0b43d1f13e53c1487cb43a89fab89287923152824f94f0d58882aea53a271f2c50b56b2c48959274a8ac68dc15138f90525513131aca8264bf482b06b392a89897afa442551320abe4ed5e2a2aeb5a86c1a551399919454b29aa8a9228721a4cd418aa12958591312246ce485a2b192928cc34a089247d324562e53c1562b3)) (br 94 (k 0 0 0x0) (br 81 (k 8 18 0x33d09132459fa84a2a06b21ed62586b9d90d454675f61c99c8c91a1a4f626274a58ca0c4e89e489425b6789d1ed4eb308b26509678fe33c9f998fd4b523455195395ac92724caa2969fa09326ed589a1efd2caa8a6a3a92b2aa7242c4523998b0a2298a6a9ca368b11b45de42d8f68d89cc650d4c51b45d3c9a947a19359c87b8dd0422d3e319924d50d498d54f503338a93921442a73151669d21a87bf54eb90991e63698a1e9184c8fa9d51632464d54881d4d59ea64a7968cb5a4b9272a19969b9f45ca864dccca78a84c94ecb2e61ab1232a8a228a84ec644e96305445324554d446664151522a954454e2571132e12c5) (k 7 19 0x13d46c27a8727d2b45dac8f27a3cd3d170f333116cf2668b8624fa4c2e4f22660a6152b89939504e24aacc4aa26d5087458f24149559a9c2264b53342d0f44d2e53a2d72ad26c4591213e46ce44ad4e8b9e566cb13e3d99e539135055ac9)))))))
(br 103
(br 81
(br 137 (k 7 14 0x23c95a0c8715c41b1c970de1bd0e21d975dc6e2b8832cd8e4bd045314154c95a34d5638b34392e7d0a611a3d9964baacb12ce324c54d4accb8693d224537ea22991054458e299662b92f3305b8da5620d2eb5) (br 149 (br 134 (k 6 10 0x53dad415fd090d66392da3a4e9984e90a832a50f53d0c51d335453a54d3451cc749e5a84b54ac94f29d334e959a899b11) (k 8 20 0x9ea932729cd55fd230b3b07654cd3d93a97390d659c6c29c16f5eb4ae62d61f6b14e3310e1b8ce6392c6394f9b18c598d6cd94f258c657b286b29e5aa13652ceaca9751045ddd4e93ccc2d6cecb88b53cf4f62d76765c5697c3719c87166c706f22c83cda1ea78584ea12b32bcad212b56ac446a943a092729d622bacaa82a7a136714ea7d2c84d66ca52ca296a6554f96b7a84d9f7e213593376a2cebfa9e87a9cc70ce53d1f56335394274222359165a1a7288d9ccdcb92d5345754f426ceac94fa5d971a0af2731c872d66b29ca3b2f062bab5a74ae9e4915053529f815a49394eb51354b68688b34a1d16de10691a9c8731e17190a7c450f5394129d4b53d8e29c8b5051b4253f57e4e514855a48db34a942511a38c732ca3a9d4fc18a0d75815a4a9516de425419e849cf66ac442c54e2fc3e6705)) (br 101 (k 7 12 0x14e2fafe53272a3d3cad0a9226468d9552a5398a853c8d2782a2246e133d21e828a3d3d3943c9ca6aaacf62b4308b424ce4e53f42ccbd0d0f538af2b4a74394f5049929e8e2734122d8b4264f190a3a1f9717ca75fca64552d426330d) (k 8 16 0x9cc6445d1c9721c46556c73169da1a4585f27041a62972725749d6a28e93a2cad5886362a3ca390e10e63c650b43cfd1398cc5464a1f0d10e9c9928795b31139326327ea1a87c9e87670fa4c8572bd16479ac8ca0a4c52d49d4943d0d7e835907194f420e628cd3e7243d3949d472173b2174f65c2b66286e2e222b42336b3dc3c1ed8e830f69762d7b0a65694d9eb16bd9ac4189fc653b87a670b21e8b21e5692d4d5398ca7b4ba18919438ca22a7dac98a478b21e8cd2c5bb9a9ca3939919099392345662a495a42d1520d5f48e9e46ee62169da4e8dcf499a3656e6c8ddcc9ad7e8627635af63da9f3914f9c906d542d1b10e1bab493e2c6495a42d3b41887afd0c3db162b637738c94f51ca7a0c64c643ddce1ab3))))
(br 90
(br 132 (k 6 12 0x85c7daa88d648f94f4b0876a95a88a968dcac9c91e3c88fb16932ad7356cb34ae3611ec2a9e233d27a27aada6a22cd) (br 126 (k 8 15 0x3f98a2c41a3c7b11198a1e24e468bd6c41dcc455179c88f24d22569234b51741d3c438b24aa72568166b2bc972c0ad3550f685a822493254ac6912b43d956b2ce67ab31564b52743d174192743d1b298be57c9720cab24d1e127aa922569179ccf5674308f50e96b588f9da362871723c8759cf645d6731c8746d6655c4c58d559e9559a9554d4919693d4b5353aa8e2d3535dc49957472b66213d41926bd9ecbb9628b52cab2b6731f) (br 138 (k 6 12 0x58c7c55c4c4f55944f12a0acc46686499432c4a62f8ee27285cf48759863cec7b8994b8fb5462d43157132ce724e4961dd13226b348c6ca3a724a9431de1e51d3914396d9d4f29e7b11) (br 136 (k 8 20 0x13d14796a9a93d9cb1a72569074f25b552661ed478c9228795a42a9ca592a66ab22324895a4ca732d45d334d51b9ed0c5a4345899ea973951d0f3c845a376542d0e2b52b3115e3191604b57a168318cab24c41a2e86bf88b1323c8762399a489564992ac712b771424392a66c9cf68d885b1c8751cbfa8f3d2980f6a38fe379e53ab346c8b24cab2f8cd21c951ed1b28e9ccf43dd9cee087334f683087334f675244ad53cac264d55991e4b91b0fd4323d261dc8323c8709d4b56341a5cf61ed5713) (k 7 19 0x1472ad7749d1725d06334955391759a274325a22f134e95f7f2865392e335576b0eab2d8557106958c4cf5668fa765c8c49ed2b2acb94ed5b393123aa765c821d3a7b2ad0b56a3c47896277393a8932acb3a39132ce561dd2b44c4f50e66a26b356c6c4ed063ba3e52c4f56a264ed1b16e8e12d418be85d0e1e24c41abe564ac874583cce4871d4ad4ad5928e95c4d66d5)))))
(br 102
(k 8 14 0x22f4158429c99a6c653d11345e87351438cd5ca19668bcb48cc242cec54165623e4e15e529662cea756cac64c3513b283ba9c3da4c8b26a26b2b464f656acd13bb91944d3dc48a731c8722c9599256ace171108f1de9e232b3ad847c66864f5354b5154263e16f3d95b194f5354b463c4463a7b09959475ecc789c6c27b55116912b4a93256646e9248d0d43d1145517526ce27b234cd494451746e9e21b274cd1746e8628f3d4d49ed249ada49aa8ea199299d463e2373545d1f4ce26fd)
(br 99
(k 8 16 0x898ab4a8f643c5509109214d224cb3bb850e568aaccae4c8990994aa0aab1ac4e95648876298ee4cabc324f255885828d64a926a713525693a2f054e9224c8914a90eb33d8959dc9592264ace171113b1ed5b1d54e3ba1e898990cd9ed653ca0a35a9c53a3eaf4191f50ca720ca092cc9558955245927655ce427499254d13d8568332566fd1421fa95a12a19ad562acee3f455a64878988fa327b1233d5d51327a24c8744626993f5671b113548a65781f9bd7348c2347f2947d21c43a647ea54a19c9643c90544d3a629321e4fd4352a75598952448d47c0ad134e9324aacc9723e59a8506d5)
(br 84
(br 134 (k 5 7 0x5791653b2c538a7345970f0a714f41425972b10544d96c9) (br 132 (k 5 7 0x21c7941465a372b10f4f12b8290f4912b658b332d5b3d) (br 138 (k 8 16 0x14332c65a2c9321c21da2899133b84c91e8b1ed4b2ad1b9e94344c4eaac4e956cb23e3b90eaf338599971f59d4f5849ed0c2bd968dcc5131794344caf32c988d54c69e3567a5925ce452d594f672b0939a7867a18ab32cb389d8c51d962cefe2cef232ee647ccb3552db3819532368ba4ab2ec2272b3354cba793951e862ccd532e2691068899a7a733165855b2d0a32c65a1a2644e367eb241ec7f22c7765a26499ab0f) (k 8 18 0x4ac44e72535399593964868cad1387b2c4ad411fca72ad969ca14589729c9228f1164b9265c966d515e5053345c9d5988b9a2af29d96ad14550d358fa6693a36898515a2998eea7c7d314149ec5c57d7d8fa62b0c9c9e8ce3453d8fc8e7215650567234cc91a8f2742d1b0b32c67a9a8b19cc7d134891f44c8291b43a26b312a3f96689b2d5a08b6592689cc61e47d4164bf4a0a669c9398fa924e4ad9ea632d))))
(br 87 (br 101 (br 132 (k 5 10 0x51539b3939ac8f282c7c49d0ea589cc9e0b2b105295459cafeaa855c9ca795cf50d) (br 139 (k 6 14 0x1234354d3d51d1f9c9394ec648293b314b4272915a5459ea868790f54e631526296a7b11045de47135939a193959a3efd) (k 8 20 0x1514552d4342cf234391f65c6e2b891254ee8b0913b8ae4651f22b6723e8cddc9f8aea3e1e826f2629f84c5537ec7d054353f43d111fa879232322248caececb92bbb9311199ca6255c7d1b2232ba3888aa29d4e41e52a4495645bf48ca464e26286a932346ceed11224ea5a1fc48a1c572628daa69191b9e9de2a21c4eac49586a229915a5650513a4294a46a54b18791124885031d1d438fa223262a9f9bc9c91256993235cc2c6630f7e89e88b10e9658c652d0b191a1efd44522a7))) (k 8 17 0x1ec6723741425170c92454b8da2cab093b448ca6317b38d102f17cb91625d67bf88292aad22e55bf48b8fa0c55899d0d06472b6459052c52721c8bcec8b4194c2228da1c57458f655888886b45094cdaa6721288a1d0626686a1288a0c8daac8e10645d1c41c9ca72b0f62463646c416d629a670f48e563f48b1aa43b2e3568e4cd5b2b41864bf52b46d11559dc59d17919c793a628f8d5265239584e6d6a399256d6d731275dd5f88caca60a647d176bd396b15c7e24e8bdad8b5ecaf9068b24f2b2bf3ba19150a67715efe0de82a762bc5c371dc57e4e95906c3a1cf624ea3c15171475cd1737a473d8dacc4ea5a24e121a45710f419ee221ac930d14ed067b7e8691ed320f6fd598a1045588f6fd21a7ea1516a7)) (k 7 12 0x8909153aac7908f4c49209147a2cab4c8ab32cd23cac4931a221c8d368ee2367718d2621d0553847a86b121d0f45ae4565793ca921dd1749ca7418b12550544e721e4495249944d2222f392655ab323e899960ee4bc4d56c9)))))))
(br 99
(br 153
(br 136 (k 8 16 0x13125a2ac4a94696a6cb398d3c4d65e43d474e48ad2e6343096a7d594268614e9fa7a733d2a254692848ab2d63550b29e4b3786687956a3c1896a12cdc8939525512a2b5cb46296b4dac8b2d342e4f2529a24c96a9d0f624d46a70cd2686e52b16963047f3349c949436ba66a74c51655b693098290918b5f151afe5ca5abf872baa1a636f9ecac46aa24f8a32cc5996a9b1325a9a2ab4e82cd3a9b4acae2cc991329d324c2304b32b23c9729d358b31669d8d62cd369d3a8b324cfe275120d62d5369f2a2aca9a98d1c5ccad8b13) (k 8 14 0x53cacad296aff433553909d51ac24beae55d431676160947504b36a8a1a9f4725e73131829c9ab1f17f51d3955d46166a32e6b0c4d833129e4db225995f95a4e6694f26e2629ea72c2b344c89d051f9790b23f75135556568fd2c4d682b0c4c24a7687cbd82454a5aeb515048fd25ab0d2262ef13a7853c3d2795959504a78a749cb395ce489a3f576082653a3f98b131331f97859c4d494352b16695c7dab051826a859dcc50d0e5e668c120a97b563e3557f64505335434e65613e95a9aa34be7b09))
(br 138
(br 137 (k 8 20 0x4646598a599562ab2f112a38d25ccd5194b48292f393e88d1572f354499566f1488db14751b866a746f2247f3148b4f1465c982531395955d4bd3d47d35a7a329898424c7f1d4d52343faae7221c932acc12e471106b3a393eaa92f47d9219d552447532452146931d46e1b47e9466aa0c465619caab8b228c1298b332ca310636912658d63f926ab37d04b9a964692e49825e3e66a74c525a8da727f24d565089f13a870fe9b13ba3adea30d255682935c855a0c61e7665a364d9d4a09aa9331566272a3a1e93106659669d54a64325364b931499962728ca7491325661124e8d29932d56264b31fa935cb44978a64d9aa62c75315823565a505611363548530526558b31c4ab264fe4ece636b5) (br 143 (k 7 15 0x7e9826b1392da9ca58a8d2dfaaba8651d319c87b16daa3f71614e3e912fd3589cbf543356b6132429fb47382c697b3932636831430d739192fd354f6414cdad94727b3925ac98dacc5554f3448927e5e10533712998d8418d71b42844a9c7d344b57e8871ad82ab2d6ab884b465e2326b4148ccc53e29cb321c8366c3314eab52d193468e2e25ecf42f156509825397a89212d1aa8751ac5ea9caca7672cb) (br 140 (k 7 14 0x139324418d74332c32d3d9ca9c9c99218a49a0e86658a1b04cb21691d854e371aa9c9314ed395654b2733d3346ba185595e99425964f49ece561539349c9aa53c5320e862bcab2f59627b4348c82a7b395398c46e86265665399648daad1) (br 134 (k 7 14 0x2ce66a974343c3454542541659365acd128eaad0559426865054550d6612eaea9d8315747a7cbca196714f4f97cec3f4a7dad973468e566e23052f32e1e305933125e659824bd5548a1e3059323147a790fbca8335) (br 161 (k 7 14 0x65c519264bcfd3453665c3c3589b518a94a8fdacd1c0bc65538a721d172553668b24b394f51b72acad296959a5ce498a769793b9693b2d32f4b4b4a5b314445ac9b3465e9da228ba37095668e5f59b52d2d57e72545b75a56f51d59312d0cb53945eab3d) (k 8 16 0x4c52318b97a16a990ba5a764ed4759898a5e6ad1c51e5e98a463d9faa72a6a3a968dce67b670af3065e96a2eafa461473b43d572169d9695667a29d372f3045ac9b53b069da9687ce45aca3425399ecb4aca7323b3d543051b9893991931306aa3f53d53d6c4c84e65e87a2f6bb08ee3f536688539a32f4d51b45d4b56c54ab3474243465e29e468bce460d7397a7e7a07696ab29ccbd0952d170d14c8b2ac91756e73312b29cc8eaacb13ba385cad32f5650945d2daa865cbd174d53e4bd1b9c851af4ab2a443d0e8292a257b651a8a9b222609fa27c9b2ac839789b10617a964dced4732d4627d6528e1e8ba9c97a2e8d9929cace634f))))))
(br 133
(br 132 (k 7 15 0xcb09f65c9d1b18757e7a5565aa2a921673dbf8acd1d55544556baa8a8f3d526222d2b1cf55148c5ad0459d4b459792d524b5d14a2cbdaa5252f25f4160cacb1828e5aa088eafd9c5cece5a55d58ebe5a68f3d27a4c95188b36561699eac6b7aa2a2a832b97a374325a65a4619b43304d595c642cd562be91a452b12f55a7d9649a366a9831f) (k 8 16 0x549aa6099a5068b2b0306bb419592ba2cbd49282a2992183415454595c8cb5a8a68c9c32c53561ae96aa0b04d595a471919651a464f9ab3d151306564ae465754b5a5452d6328dcc4192b3ae92b3792f24655b0ecb3054e4bd6132cc1a0860a375d354b58ccb45a849a86564a350d970f0cb93d1c9f0b9b3951514ab97cac246a2a8e56b39884fa57315163e1725a8ab2a549338b32b12b53949599d465a3e9f9e84c70ea4a9d792635d0b2d9d9f646564ae5e988c95564741262d186bf428c87255664eca6a7ab1cad0d46496cc54b14d95a92a189dcad6198a7a8cd754e4647ecc6f2256a750c14a86cac96cc52753b2c25cea4e93114b2b49d4eb3b58a590e4aa756346c5c9e581167755a44daeab494252a14cd6884b51ba1a6c305694b5372b2ac559dc2e56949e568c93d4649548acd6b11))
(br 98
(br 134 (k 7 12 0x44cb356c95a8a29513ae92d5846ad3ea251d835bc43c3889a57475bc7fb5945336f2ada3e99048a5b6150d9632e9a292cb25a9947e5e24c7b27cab6092d24f5188a9ca2a9293aa297897a3f2d525516a92d545496592f2558309) (k 8 17 0xb55354725a56565a6cad490c1a3899b4a5b311815659a96cf44d54d4f5325353549ef22b25ccad4f5118227a8fcb455966cd514609869e12b49d2da389f9ea66ba16547e372d11395a1ec1354fa0a565d34a688465a645d13e41dd414e868519a96d848793ec127b11539455d50f5852d11396c4487b5489b062e54c3ba3e336567b44428f138da143ca26c15ac648c853cf44cab3134c6a2b4898a56a8a3e995ac95a4e91aa28fa32a72335d45d8247ca3a3f1966c14546225955f544a394e5655f65c9e7a28e95cf65e11150e8ea31e43238551cbd88cf65a8ba8a0adc152fa496324d5b51e7aa2cad274ed438da464ac4f712da8abcf60acb28ea2c6c96b54c18f88da475d2474519b2d11ba3cf63309))
(br 143
(br 126 (k 8 19 0xfa8727ca1132b34e95e29852eb2a1a729d5aa2e830b368b2cbc93a4c52b4e43d325a25aaac4e96a27566399963447d2d5566104e8d264aaccb689ac5a8ad8d68da561ae729d598a527cc1659d418cb64f8a7ab6959e45d3d92b27cd620c692932b12b3920a66b242648395a7d561ec6b324c3a472b0993da0cab598468d655ce43d11a409d4328a6a7a569f65a9c52cab46d064d5313a85c96a68a9f4b0eaa7d6cab9c835966d12d54f414cd95825d2c4f54e3e9ad2b4fa4c4b692a2a1a9a935bc8a4aab3d43453a2f35b492d1573d4d6b289) (k 8 18 0x2544ea5a274935ac6c8da142d4bd418b393eb54b52644b54be94b2f67296b2c1e69a9ab042ac7f2ccbaa9d96cd12b9789325e4e67aba9ee363444fd9495554a504bd5623a449f20d3a6b1d427e9a248e24ca24c395691a9d96256658ba358ea44927592b3752823468aaaa552f6a8954bd830907d1fcf60fe4faa4a110620d3a27495308beab4c820e369d59909254a92cc1565990e834c92b3ea2e9d0834ad3a1069d5494a6122e689ad962bc9727ca10feb36a982334bac255746cd52e4c13a8854d4d530526212ab4ac7b2ccc113d4fa563aad6cb53c14212a70d1669fc8928556598a72cc936092b42420a990acaf95a9c84aa2a08ead12ae3fc659621296a4c75225ab0d))
(br 158 (br 73 (k 6 13 0x6896a4cc4488cb498a5b132364cc5d2308ba22b344d314cc143393219daa4fc64446568ba32969330928c19b95a2e7b8892b53d2d45d237e946a7) (br 68 (k 6 12 0x2ac8e359429d2b32d0d623942aa8b9526564f95d4d54b4b455535102a141a572349d1753bf44aca74ed2f88a2e8dc245588e5c94f19) (br 63 (k 5 8 0x26cab2cc599ec4d966d5264848a62a532cb07b32c52cae220b241bf6468ba32a7) (br 58 (k 7 15 0xdf391a5494b41e51159a649f0f2a48d2a1166a0a8c59a944cad451ae465ae652d3b5665a9a9434be624b5318b8a4a725795a4e4e48191a9c2b2b7a654145d665440e6224ca7491538a4a6a9d5a5730516b95abea9aaea792ba39539d9734b65e196a7939278ba3709) (br 53 (k 6 12 0x54c6cb94645ca264d967171525c9228cb442aca12949b2cc53888ce2cd4627d5565c244193e2a49119d96415195192b4b51749dfaa7) (br 48 (k 7 12 0x35459a62aa8b328cb52e4ae2872bd587ea125cd0d31212b3a391913309416b68326251d114268626c8e67272a48b38c84784a0a9128e8b9679183c99a2ea6491a4e8bbf4939661aa0aa3419312cd1149e5628cab2c91941522a7) (k 8 19 0xb327ca1a264452748d05223099585ca0d09aa88c89b84d0ca12cd2205e8332d3f6f1434c54b41913958a326477558a34d9172a5960de55a0c9159d1c2cc872449f295328b9724e49f8c92b46e124ad474e5fb5b25e519962aa7b26c26ccb97a7c65936910cb97ce4659374752c50eaa96ced3525a5acc42654a51cae221671112d41966fd1094fa7248b2e2e11a558a92e656fd256a309b1fa5aaad2db3946adce4cb24646099296862ca6259c44a313e40a6248966cb8ca9c3d8b3659460f206520c15131e42d17d32b3284388dea32a4b94184c946b3488ce4f83397a5b26cb31064e4ce4bd1142527959ec16491889364e6468ca8c95a8e1e4814fb2d4e57))))))) (k 7 19 0x559464d996a5cb53556d314ec2aab9a975188a9252e822754d5468a52d0d9a90d988126b295d47119692d324c3ae696a9657294499564195f0d7ecac868cb304a360cfd95c9c3050d5165693c1488818c5744596419376750e5e21acb20d3b1975b93c3cad851c452f306570920a9ca8a96c5c4ad315e5672ce224b5312cd96b094b277679c8cd2550914c98d668719)))))))
(br 87
(br 98 (k 6 11 0x95a329e9dc27cc95562a9eab68fcdc5593e64c9c19c591d43c966914688d3d8910f28d114b31659225562a728e648952c5224d531556f6425354c52d4668a26b194b5054561f17) (br 138 (br 83 (k 7 14 0xfd50d3128d191324699f416720de99234b151ac628e8e162a3b49397e9d4a399c10f39444fe225194354647dfac925e518850d2aca5e64a7a650d6518c68f2229d438428ba3acbc694c91a22c45a1c6f58a4459c57a5a8e27f7364d8b0f7639b858cc523adaaa62dbfa194b48d5b50e1a50e330f) (br 139 (k 7 14 0x4e49f51c9ca1eae953c184899353cb8b0acf832d3535ccb3a3cdc9b92241a369193ec699287d6c245455a5095866e307379ca5b550ba99a87e5d5b2ceadae7479ba374327a4e962cb8752c5a250cfd44c7c136b18793da293b31) (br 155 (k 7 18 0x4bd432d28783aa1f194f44119448946b121e891ba5a991473250f4ce540ea50b550f6543b4b5325311f464fe4491fa09bc27369a09fa87e1c0ed2d355434cd744c8918f81d9aa99214a9244953f899244952189b244a9268992148f26c952a4ae308995fd43585114485361d3a0a2670f6289d428a330f58b444f8a8abb2f4f52250c979555864637e0dab5197f556d25068b09) (k 8 17 0x4ccf56121ea1c64515632ccc9274fd23d04379314661e2cf3150c98a7f0d4651b1931f23b449ea368ca6b5d013b47505623d9933146d1f48da22991f37a1267282ad9062d6a0c7cde5588f9bcaba1ae6ae93d28686a3e91b44969234b63ea19099e99415a8689b38832af2e0d6ada8e225358fa3286a4497ab6a9da4fdc3a1c51cd1424c5d065e50545919419a93f54d5b2ceb5ab645c3c43da245a834746e622453919cab20c8d957479e92343e3277)))) (br 88 (k 8 15 0x93a1e4dd434d6731746d511634e67a87c8d2b1396894e3468a8ba6b1f28e1064fc5d2f07f29e73239ea5627d2b0c12759fa3a8a95d063f050d187a4613b0fa8a3e2571f5051b7ecc4b5a824f51f8bcb426e6b1fca756e724fa86989615ac4ca2e539a245a3c4e836c149d2450f9ca5b4325b31a3836da495a734528a918fc642c349466ba576a22c27ed1e822a34550519688d1c184b49d23466f24ad47b79415e549466ca29cd148d2b466b63f63f0d) (br 143 (k 8 17 0x14d0d14e91253a828bd14a28c6a767b393043f945555194f4d63a8a2aaa8ca7a339ad4e4484fa7297aa73d29693ad34d27a97d155a49e370927b3522e27a449ac29e5ebaa969e99aad84cb49eab3310d14ad27a1afe8da5e3449265c793452f23ca0a92a8a7b6b36833a4e5066ea91e4979a2506d6cd0ab93a6f093f89a9a249137849fcea2641b71a9b937bdc254528b174e92f32421d5a339927f53c14baa9a51495a32a1a454e2568cd3468cbcff0d24e4484aa1c9d13a7b324ab225a20ae918f68720ac9139c3b46caa354e11a53ce62efd) (k 8 15 0x22282a867e989c1ad72b30ea5a6e4de232f28695937889fb2d49c50e1a8890d93a5b0f08d595fb172a6468649a44395d4123696264c9236b2182568ce64a8c7f82c642654113247c25518292a2644aaaa2ac6d264ca52c2427d2a9ab1b19488a1c5c4c99b194b509a2899425461acb364ca10a9bc882a4914aca9245cf654956d1505fa49c5188d48c6451c144695a1a48d48c441528d9194a23622fd5391923296a229918d93a6f090992362291a32a73fcf487a4e8c88ba12689326b2848f29e7a89)))))
(br 84
(br 83 (k 8 15 0x13d0aea4d15751633518b5d5629521427ca2a4ead3263e272675bd274f62e25e93d1d2b87c143290b2d1126889b346724be827e84dcbd6b4e44e59258b466243c9926250a7c91b08b0b17314d523ad92f4e5612cc9ca1e4bd922c53f31a7843c9ba79a3310c998e2c64a6e68912a1a1939123a7b2450a7c9109964922d12263e163472ea7ea7c992cc919ec545ad41c28b12049f51d0f326c251d3620ac92c5a261d41266570d15a4f93d458ce27cc92d91f4f49c8ce9eac24fc54fe2b5462552309) (br 63 (k 8 19 0x27ab10ab688fa98a6a51e9f1f1a23ec2c8d8ae33a6a21e771a2472ae6769c9ca1f67064a64613b91617936324b32ada243d2fa7d1e6251c9127e7a15c44a7a6899e3e13e489934115659b44288a3429474c53f4f9bc5445516454fa379329b89bc551fa7cb44c6268da562d6a7d1c6899ca0c9d378f91f48d1b5467a4d4a7cc51f13f3d1a2a0cde2a24e3b9128b11e994ec14aba5eb08772cd630bd2b196d6a09a22c659993411336b3462a3444593668c553a0a1a3a6eabd045462a939aa42b46164ae3f0d059957274de3e4dd2b4f6162724893e96cdd1f4f62b09) (k 8 17 0x23c22e2bc146b4fa729aa622465a29e9f7ea1b1f13e2123993645af58b20c7b2ad131528e1a24c9ad22879092653f0b1a213f4153cd19b89f4b50d9383da0c9143c1b9167ea7e2e24e8fa1a8310645a5a7ea1a51c3c449163e9fa86a7cae22c7d48c688fa4b2ac3f50b3e88a1ed169f33ac47e95613ebd20cab8a8832450f1378fa5687a2e9f4b427e9e68a2e0ce8f1cc9b2aca39b8674dec659c544d93f0d58898a5a86ac49f15c219ae166f0083154c8ce3ea7d3a4dd134b4fd2b6969fa8ac3c8aa925061a9119c53e2695a4e8b88bcdd3d4c62a9687d7e832a2a4ea647d86a7d6243d0913284a7e1677)))
(br 96
(br 83 (k 8 17 0x14742d314bd0d4ad1f26e96a1695a3e86edc97a3e95dbc30b2a4f90b436a78727295898df52b42c495453e1f10da88922f86a4352b3b99c2b63284a1a4589ba6a9fac719434428f2448eb2b23f390791ad3e5e96267324b76912b4650549d0da3a121364393a45912c903e9fd1c282a7a873748c6e4667f390aea0962678a85d4cd8ca550d0ce91c5616132479d46762a8c2171921711426924d50926a8ca1a8fc54854c90b2cc2159a9792a9f22ab12058a91058a5e4ccc68e262a8d1e1a958b4cc5352474962a5a04da5b7353cad98d1d5b5452b1ee2214b4fd1d5b2c47b8c9315847b56d555ad4f26343434acc65238a8ba98a42cb4586628cc56170f2469394f8f94f5847726e624550b47f164452d4352bd08c92082ca868fd64695a4ad326ea52ca32555142e92fd) (br 67 (k 7 17 0x22c4faacbd264b308cce52f4dd2b4d53147e0a2924cc66ba4e6a2969594c52d7e89f2444ccae1ab106727c495889f2ccea264ab4e9fa2de5713a2b9124cd1d4626523150912668eb19094f84f93a75254852c6564255b0b) (k 8 17 0xab43cd64786e319169f06e87979425410f6848a6318dd3f372728793714c631ad0f23ea389c85c24a322d3f27045a7e3e2c4b38a8b318d8b170ea2c4a387859912208c64da643728c5310b0923e4da2d3e5711627cae3164e3162e5f15642d1518b1714745e2a8fa2d3e67166559474e44cc3e322ccca4d9123150b47ca7a8284ab6314892c4ae8fcdc5898a849164711542e9e8f94f47eee45a126727e9ca6e978b18fa1647d2f4150d4258a44d5d3e28e8fa5a8a9fab12ccad8b9bc43c8ba7e0a969fa27e1a0c190c6b4c90f2bac4a303cac43ca8d322668284a2e9f13eab8a87519c4ca7cb313e9b0994253ea32ad8a77)))
(br 102 (br 86 (k 6 11 0x1194249e93d8ca9c4dd3550c8da873d8ca5a7eac429e9244ad224489274a71fe32968a704a33a5a7f1b6121fdfb1f12b2967a4f6aa47d6f50e9a14b4d4f5458c829546bdc265a889fb0b) (br 98 (k 7 17 0xb5a7c1dd794fb0e9591eab2945596645505264534fd3c14a998c8999aa5a2aca586d748aa9aa4a5a889f41429f5c5554ad5652c24589671710a51a8a20a8aa34a52c4ceaa83ca648f23485554ea2162ca648aa34b1488951644698e1e15d3b91e3e90c5cd154346b5750521aa25765a2aa127f12a44561535228499c444d2848691f5329d11f8ca5a84a153ea7) (k 8 18 0x9f1465091b1512b4a93e4889f50c2c3f888c25174fa74b2aa24267a2649a132489fcc2122469fc4c92a618a9092643fa0c91232489329f4eaac275668f91e44a94274a53a87f2f6c6a8a9d4f84690f494884668e670855092a215321fc99514514ea7c5452d43692454a5215329155a1ea708db3b474ad2347e8aba8a724e9ba574747d51295758688cdd51f544eab28992467a0a2d868eba8995d67b199a89aa64859328dac3199686d5d49912c5910e3f92f46cee833120b2774c8da9121a8caead8b3a2493d4dd194b6c2277125acd62aa7c8cab30f8a92b16946549515321a892ce9193891f436eb47171a0c542653ec6ae2a389920ec351829795a49592b44d048ad65fab1))) (br 81 (br 83 (k 7 14 0x10e75234c925421cf284a644ca44409329d0424f23fb2442cf24293b0f0de914c84ca44853a915114592551ac510b4ad3588a7a628105793aa1e79136c98aa32455199c8594348aa73194292b4e612bd13246672264b5a833919d0f8a90d1bd220b24495d8b5d5fab123285a12ad) (k 8 17 0x424913a9faa5254a11091f53e9d07d2653aab13a275567f13a3a94ac90284d53f89d43c2c6b84ab42327f0ea8723e12bd13a50850c248b5699289147a78aed1e5a1e4c211e8b4885721d3a28b47a087f21d32859452b3354f43ca2d412469ece445a25fa464995044ca744ca44a0c2cfd8688ca6e98d1d650fa21d329d132464391e4994ecf422c7d3c8b2a0912fd82ac41374c8fa9f1fd3a4a90e21c9950891d64369231913e43a468b2a739272610f2449359c9f42b8ee4e50e9913e4788cd1d6748d394387d4e52333dac4648fa38894653e50d674de7341588871dd921bc7d1430909f1f4ee995589194715c2b9064d9fcdf4f5e445dac612724d9f44353d3f91e859224f8d7095ec544283cc54853f8ee214911e5323083bc55053e8bd264ab3544be6eab93715c7f42e4e9f8487942c7d2aa3fc251ec5)) (k 7 16 0x19a823fa2c8932445a829f42c4553d44c9522477688fa4faac2491235247e4ea0a1686d2444ab2415d556415923ca9ca523c29c9f3c84f94a79566f2a4acc2883a4f8a2b45352481227c323449f45cf20c23ea82c6ce4d2b1)))))))))))
  · exact (br 88
(br 105
(br 134
(k 7 15 0x979aa8b51096d461e23eabafb51bc989a0a25310a38793eaa9552ba98b3a9f19f0f3c92222a96c5d41123253443213e792445227c7125c4e9e4911c91753c592486b4554b5749744d6499a5e96af2296e24561e98ae41fa9643b1235aba4cd3b878a5abb634f92f29)
(br 109
(k 7 16 0x22e8d95a9c92246e1ebf2169f1fc92aaa22a8dafc9fa18fb8f0d6b2e0443d7e43d064d917166aaa6297252989848bce4ef57332b489aa5d4bac9514953151d0f9ca532d11399a5e96a4a948a1966978ba3628e1e0d249cc5334bd2d4952943d3f3b20e899662648b4b84bc4d2943d3ea11334ee2a8ba3617f0f246b646e8627c11d3319e4b0f091a1c5d36af)
(br 104 (k 8 17 0x23f3512346ec24ecf44fa1f3125e9baaaa2a6285a3e22b3546d4523e8da1f5121e2753f313c9554c50b47c4f8ea879e4936912ea2a629e96443ea224b51b88ae92ebea8a4ecd53d26a9ed06f223f15cc89f20d1b43d41b4887c15250da4ea3f150da9598a6423f518aa4a9e847e6b5111bb0cf6f2457324d51b26aa2a7a4f4db51b49895e44193f69a0a24579261150541a1e23e9dcc55ab921e0994f95b1f3987aae849c5d2f24a9ac7c9ac4d2ea585aa6a795456998d644dd3b16b254f62a98a5e1ad5d4c4ad9192352d474cd3b8b9154d5234cd314bd3b87892b0a4ad5c23543654ec454ae1648283b2e2627aadb3b15694499324fc95655144b96948e26aca5f3512f8f664c5a0e5793224e14aca2697a9646dec9ba469da976722627e962da7665c5e3f39) (br 139 (br 74 (k 6 12 0x9aaf22771f4f76a1557928491a291f285aa142694ece483a6e9ed84a098248a242467a9c889b093b5913350d1f274c1a393e5693d9ca1f29) (br 89 (k 5 9 0x46d3344c8aa673b1394c97299a532d27299a52a1079125359c8b294b2c4ba7265a531f) (br 79 (k 5 8 0x50c92c4c89a76a1cf44e66e92c549bccc45996a58779cc7c8f83e92a7a3ba6729) (br 54 (k 5 8 0x2c9614a4a13ad1c3b89332eb2b0a52ad2449ba870f) (k 8 20 0x15a1c88250ce4996a5690f29cd6427672acae489a7665a3610e1e8c33927a7352d1525d164b51f284d9ae2609dc3a32c4d9968d9dc4e4eccb46c4e47352d151793a2da2c62143458bc89a865b276a5a87634dc773522a2268b32d1b9ae6423e8acd6724d515b094b94e1483a868f92d4eccb276b1a668d9de6a1239a9971f4df322b48343f0a4f1292dd964986b1f4ee1967727d744e5298fa7621d96196471ac339f51f3b914616cac6adad6a6a514248321896a4898385576b211345ad665ce73243f2222a9ea3ed69433916b32e7399c489151d0f2d6659654170a5166b39c0824ca14599739bc89724412f1f24d2d285169d99739b8850a2ccb46d1350d254dcbcab33da08a5a668b43e5259))))) (br 89 (k 7 20 0x5c9b585255391592e5698fa8298a5e96a7255d3792a524e64682a364de2b3509aa5d15acb1223eaba66f2b491525c913c891a4a8aa0b359c93955573712368a9359d89ca2a309dc6f24a7d16e8b0c58753e3e1e5296589922d43671133b91b4a5975d2aeb98974c6764552942d1b6589c973134a65b3f) (k 7 16 0x5bc4d4316a9b2ea57b2c5aa62608c244d1f9c83e96a59266b22646944887ad53394856663154b5294cd3d4152514296997131339d95665c7d3e15a99133594a447eb24c91fb4a529f2e4da16a30a648fce52913289089b2cab4ed338a8e62fd2e9f3b8448d294a731f4ec9eb2ca121e32e268fa7d1735))))))
(br 109
(br 104 (k 7 13 0x26c9524d3b284878451d4b5454f214865ce53b284922acb3134934ca743b92a34942498991e4932853a972242e83999c93a0c53cac9f106b1a6e9594733e270f6589746d2b20c9f49aa498a5e9388bce64a24b43338cb4fa564ae1a1972b8d95321a1de6f334ae1eaf) (br 95 (k 7 13 0x16b0f16a2d65a8b0565392cac2b52965a910e6184b5244738780f8e6b545a4c4ae3633a4e87b2c4a666ada8e4988dcc55524d6a2d6ca262b596a5c9287d4c56a528a392295c6ca992b39c9c419254dd4fb18cf89c3d96a9286999399893354c91868949d53992a56287392c649a4449cae2e4ad318d93546c4316a459cc45a4e1eaf) (br 103 (k 6 13 0x11b43d392748b244a92d459aae5b21e23d2d4e9065a9a4276668d88b879dc165291e4895193943c9d459222266708b4a86a52a450f54b2c28d96a192543451c3c914d85328c3ac354eaf) (br 90 (k 3 6 0x23a5225662a1a6c7d) (k 8 20 0xaea346c11a2e8faa992898c94c2298de07d41a569caa495a08a354507a79fc1f4ab3f9dc9383b9f4531bd469f45c49d4b45495c35463fa9c564b229cf24488323c6f4e449a270f29c9f54a2c4491e8d895295529122e1528b53cfe53d3e9d0a354c531ce2a8da1e50c538babc9495226f3322a2a92a93dc9b911e4fa4f1e46d0f0559aa4a8a92a93ce9290aa93c0854ad2b0a52931887f25c4d967571f94f4dc59a4d2b2d85555475268ab22a2aa4cd20fa92a8a8aa4eca28d0f1361dc932b56697226879132a6669f9d90f244338ea879227f127929169f65895aaa92914949d65a1cc8bb2c8f11f431229b12986a3687cad5ec1)))))
(br 103 (k 8 16 0x7965b4493a1f0d11656a1e8da271707320e66938fe8d95ab307f4cd1327e99a26679c886ae6b188b26e86cb1365b90f1387aa40d5294e610d3791b2d1342c1aa0aab2663fa4e4b4cb50d1347e36b354a4425626548a9435564191685a5c1354fe7247d221530d4c61f2312547da2548a98690f9fd8cb99cc9c906a39235308b8b9154951f6890f51c9154a1b4365a6643e36af12241845b461689a2eb50b62168dcb56626b2d41d1624f2d5550f51e1a20e9143d5321682a268dacc3c966949530d6595ea3) (br 101 (br 81 (k 7 12 0x10541d4b1159aa5a92c4d0b20e96a4e85a4b530a1448722c88b4f67246d0b94cac4fe1e9c9060ac5720d1e1f53e2354e27ea60a5859f53150e56a924e2a6168293715e268dacc4894b49d0b22b593c88322c4f1649f2ce5206b254a44fc54d5295530d) (br 87 (k 7 12 0x2568fab68792b938d1aba0c86a7e4150d47e57631160de29cad0fb9883a3e834aec71b27258c918d9399592b2568bc6ce75322a95a2e23527879298693943494cac93c3ce643c93cdc8fa369ba1e73274688ce86a1c6621e8dc5ca38b4c9c4b21b448b9bc8b41d0c9a91243552a1a729b90745c8bc9d3f46e7a27287b452b11b0da89392630f22f2b9492b5be3f23) (k 8 15 0x13916e44cad4727c5b93e9d25685913c39354a6c657d8b9fa5a13e4db453b0f25258cb723c94c3c23cce95a1f4754c6c33a8e234892550641d2b26c95d1e3644c938789fc4c934f8a92cd0d22a9390f54ab29cb453a7f21a9a92a345351167231b3943c9f3489326a41e7e93ce48fa8e2ccac54c6f50e8e9cac646eae2fcb793a0c92a6224e8e4ad631cc92a569394c3c3d91220d133e93a9f54a2c117391e6f2c887306a6a92a7f08d1345e2d9668b27e8aa5a85c3c584fe8b91747c6d5291166548acad294d2d162a429c8fa5a2ce65552b51e4e25247c5c952cca98d88ba1a95a4c95c8c8ac4e1ec1))) (k 7 11 0x236ab2d299ab2948b34d4a554cb454a562a566122b33463646e4e85c7c59a3687a4c22d2759a365493685a5c2574b45a368792e46c9f24d3626d2d85ad487a0e98a56434b791f93cac47e57330d141a5648c6d56af)))))
(br 83
(br 109 (br 99 (k 7 15 0x6727a9faf6a5a562bb4733e1a25b3d33e22838992a4c907c8314e2a2634b85d0c2852d18e96b7af64ad0725b17495077320e07b0d4e488a733d41cc645c50c349ec4507632f2a48792ca72495122f2989a4795a93218fa19aebcc5d054c457c550b548a932c53265429307d4c9029490b3c91251d0b508869ae750f299204869ae9d13aa11428d64861e5664c2d0545552a3) (k 8 16 0x1324e95248abc4ca5c1324694a75139a199c93a0a96a229157b3c4ce6e267378ba6292a0aad35cab1062989722d5a444a123488a0ead5190512e9991651ceca124b2d5498928629966236671724e9b92f1126e51a6624f3da1846aa48992c54625474a64e13b99d05298a8b34bc355ec9156299633f8ad24d162cc85a0a83ab5464ad374ed435eca1cfc9fe0d730a18de634ee2a1231559a5645623632228aa8d5ecb222509269d898c4516564a94b8b4c555e4c5370b39ea6f174450b41d9e52d1728daeb520e8ba225489699699aa64e4452d49ca94b845e8e9ea532722ea8dec2534386893d0e7a98849ca7435fda54f66f332224ce2f6b22ec1d6c99cac4552d4ad2945e67731338a9434ce1b6321a1a541234170fc7b99a56c3af6b7a4d5ebf)) (br 101 (br 87 (k 7 16 0x43c68a2e869478791fb7895545291aa31cf67e63852afd05254874314c63a8c344a99c88d64922b30c78f8d186a1e1a263cf4a09aa9528e776313db189559846a54cdabe8722e63afd3da1d6c436de4956150d3927282cde2a454c9a88d12cd3531c2d916c998e355599fc5c9a98f0541e7a27ec92b50f9489a95b6331e3f231315f8a194659c446395323246a1c5d079e94348c39a4698afd058fa8f2b) (br 99 (k 8 16 0x1274951a3790740a8d1f2f247e9a931ae55a72b315f292b3d2e3e86a4a83a1f6314b5352641d0fb19675b25296a4e928bacf62e45c4497f498f89f8691587d0ca590d51a0e5f83467294a931149d1741e7a4f6b652ca341cbf4f6a22c69350c9d20ab38f89350e8f2b1526893a2567324cb34a95d12619966a91ae73455279e842a4d7e22a93a8440aa4c1275470b11f41d5d415319c8af8ae83ca44a742af8b283aa45f94682ce65649428f1285abf294561f23) (k 8 16 0x4550b216b322b2315fa1a76c390d54515919230954563e868b7324911319ea3ead91aa48f9cc8291f5697f4324e968b17e2a6c63c8a6272a91e646324ad12bb1a8659a74e648d0a15a5590a95d8c5342cb348cfe0c6a94ac568734f57f4327a83a1a8ac8c9593ab3458ab2cc7927a4f97e4aaa5232720a5b85b2868a9aa859cca4abf6322a6aa16afc8c82a4d530f0c62991f4ad0b39a462572748cb312b48e4f634584aec659a47273f8456972956495545470ff0b9f8b1916934ac8ad0c8ac8d0b87b042348b959826492b1dcc95f90b22a83cfc254d587a0a83cad355486a926bf274c186927495054352b42c4ad399fc8c85e1d7b5bc8ad8d66a3))) (br 133 (k 8 17 0x10a4aa8d27304a4a5a8faa419d529f095454a945854cb51124d4628d274bc3424f1147ca945898aa61ed10a635ab68390f2ba429e4bf256861e46b254e64b646284b51498fa5a33a874712a51d7e9f2ba9fc3cae89f43d0a4b53f9ecad2612d4a696455254b61e9dd0c9fa1e95a4c52e5b234d826ece7511128549496cec92cf0f24698a4aa392587d0c6484b19d25327425af766055db6893284429ab111266a9532dc393b2b165526562873b2859307518174652767a97a465fb24a1a464a97e49cac4aa7d56c70f2a48548e693cf4c3a46a34be5627a5d304791164692ea364acca4946152559726493a8b26da2868a32469b2ac48ca398c3d8e49ca7a8c5192ac759b3c4c5294944aa5f492c692d9d8e25cc786858d8f3d4be564cd66d7) (k 8 18 0x10d97a8e47ece47d254467a41d0d24d2a24e0ac72dc4f9321cc8324d8e4890abf08b4ae1a969524350f4f46261a9ea7315638838c4c7d2d2157e27298c7d2d9789c97e46c7c824ad398284c9132b4ab1d565b8b50c759d354fe764355e96a8d9f2315e93822cf6469e50525666435460754c8923c9735512f82a2e96a1a8fb248fce4286b1ce4734b62293a8a919ab4b48b8b898a22a4cf469d4f9ccbd058f84e67a97c7c97a73234950da889cc7d2548ca34351794cad8e4f84bd4f8fa2e92a1a82b1c23e92b1d179ea0a8b07388a1aa30a92d497495154467a4a90d9783992f114951551ccdaeb3))))
(br 73
(br 133
(k 8 17 0x4d8ee41ad4a12b49729495a8c8d92eb305350d1b41c3721c77458b54352e26eb52952b8789522d0f28e3b92e83ac70d51afc12a1bc8b569824fafca16da1a689561e46920edb4fd6a5cb4c9593e5c9566992b5f9152a46da865fa5d6f0a6458f67f59b5c36d46aba36879a64e91b43d5234da2cb2268f8b32844a942591a5492fca32245754a6889b5a983473a91332c50e4abf41c5f9363e9165acb45496b1f23f294f95d51d8721449582c38592158727ea36f58d454b44c5114c941b497254c4cc0abe2a563546baa2a5a574a99fcf4549292a56a92b6e5647d1143495a53411664d93e5594a5090a39a2a54c942fca944c54cf65688a2a928a994d75ae17e519b7251535d096afd3f98a86b524a5acae1ec7)
(br 143
(k 8 20 0x2fccf08b5fa76af1fc96a7221539ab8a6af357cf939b1b0e0d75905b1c5374e5633dafc3da8705bd88b27cbdc5d0d9989493d4a6225948d27c959cc5c8bd244f9225698e5f8695ab4499a5a94c369635456b454b1a2a5aa6c7436b623c773446bcf4aca62304afa4a7294a545162ec3a66929a3059db4c2bd7e9d8fe4e483639771a49c9ab3515aa89235322a9ca9694a771731d0d69c8c4f58e2a296a72c72dd7e2a55f2b0ad58d2b2dd7e638c7344912b5a71b13352d2e2968b182975f87b4ed4b58d9e1ae5fded6348d8712d8b93148d2da9a1b4b2735b2a2a5867c3ced8e2a4c78dc4c35c9f2dd4d5494a5f9822849d2cca5304184b38b94727da2a92fd8e1224e97ed149636294d122c1f5426a8c24593ab722e45a4a68ab44f93ac169b2c688bfbb8d14971234468cad1aab)
(br 103
(br 70 (k 6 15 0x2264dae4a32ac912b41a2ad5493a45b2c0b2ad6d8da4a936869aa5c916519a2bf1168d98eb31661b916af) (br 106 (k 5 9 0x15268a1a2d58f13226419aeb321ad332c33a62879671b) (br 52 (k 6 15 0x4d91f1b2fc2e4b55492a245a28693920d0f1d58f1311350c4aafc8341d6a2d49b2a58e448c75791edb20a929310595755a4092ab52749b2acaf6d98e86b4c061569231b54a1e434d12fd16cb) (k 8 19 0x21ad320e96a1e86b6cb3059d25694c55a2cd2287c6c43e76c0a5b1332c5692a6b882c95139cad2a48b59484799c83a264960a0a85aad1669135d5220d5512a54ab4d1448b51846396646eae12b79647022954d9d95e96a1a9924a86d242b532688d19ca9259095569a28915a2c9666ba1aa94a442227395a54916b29224489ae5296a45aa465899165292a62a28d814b4cb898b324636344a9868841f4112d6d90f8996665a36344912954922696a4a82a2a8da1aa94a42fd223a9066baaa2a55a68a26836517b8b98e8689b92e87ad4d126c9d2a4c72bdb64340f2b53457e4e93657b6ca99990d9d94622caf31d661fc36d6a54a5c6dc3ca3898a91225493a38966ad07789d8d0f8d9967b))))
(br 153 (br 109 (k 7 15 0x2a646a82d751a265995628cab2cd2e2a48b4fb042a4994d93725d1759abc2bcf21c8d24ca524e49b1e4692a5a2b5085298de949124588952529608af22c854a857956c14c8956894a22287a2f390b23cd6498ca44c6eea9a82995aafc9bab6a195e3591726ea3d0c3f07f7f22f5746d7ed3) (k 8 19 0xa58c12dd1b2be2e86c1c83a1b5b20e86d3d4327c52e0e83172869824fa6c4c50d04acdd3152535434f77b1378b8d686d2c3692a23a0e9b083245a287d6da6958d122e3645d2b08b26d3e22c9746da29588b25e2eb52564aa1aa3898c15585ba2c8da5c2b88e8b91b4babd66bf14b5193e8b93b152609324ea2d6e4349945c9f285a65289513a9b9831328d5a43427298a2c6f5488b2261a8bc4d7222c6b11639a1f1756d7e13e4eae539244a0a629caa4ad304bf959360615491651adcd3234bf5591515637902a9274972564d9fd66d7)) (br 138 (k 8 19 0x18ea911663adcbf11662d7b4d8c16590f4dc41b450dad84c972accd44fa6b394a49fcc696d319617ecba5a8ca1a6e146b96b84eadca3152c165cec35da6ab129638feb313a4c88f27c6b925478eea36087741da611a5493e4db049d65854b1c9934cc1559a226c5f1dc9aa530712f375a860a6cc73455e43c15cf24cad49f2ad7e1224f9375fabc7f59b6c264a9639565b9666d9ae302a8b1d422b34f505692a46f345960bfaba7d0f17e51957471565997e68b6cd728268b2e6251cdb35ccb0d7b9b03359e898b1cab2dcb336cd79d8a3b4425c6b51eca345969dcd67221ecb36cd79b8cb36cb525c5048d556726ad066b8714fb1c6d9970f1965fa8e4b1315e8794643ca365899625592e4a1a4a94c3c89a7a82ce58e26f3943da72319627b35495291d68e24a44a8ebf32ca948a631b) (br 148 (k 8 18 0x87a96bf1075aa1e3e97e2e5465695e28cad5b94b2b5831b05acad474e58eab0075309531b48d1195cf5834e58e60ab2b32861848b2b4a52acc1116a9a588da0ea922ea0a767a14ac727cad22d7e4947d27c86d0546cb02b93ea0a8d5950c86a82304c78bd2d964ec9759b5c43d8e28f4358d1b0b74ddae9cac6a3d2e2e14b32e7ab1c5d254ed0f4f8a58ded727d0f86b4c5f982285315aa8a928c72bcd32d4b315e5aafcc11a65798e15ead1f49b5f9431f4a15a9a446e4a45a9e43d6a9da2e34caf31cbf142b5348ceca2a4ad35c4b9164d95e5756abf32cb330486a0e43e379b196609664a93a508c154859afcc73056bad21a83a2e2be56446968de24f62d55d4ed0f1f48b4950d41d3e524a58af95c5c34d5a338ad2bcb52ccbf306564f52ba3c6c2caca92c3682db) (k 6 14 0x11789996292612a6564ae7241ca8d0caae448d41879295492646928caf3a89532d3ec704fb1e2e4596a4c9726aadc63956579665a932265a2db0b73ca924c972d308b172c734e2ed7)))))))
(br 103
(br 160
(br 87 (k 7 13 0x12336d3b26d3324a9ad0c599a29a9336dcdd3114332d376d947197374ac5c51894a4a96b25b70d117a19a699c14585491d4c959936ad851b25470a9b267a829469ba189b98c6c5190e435a612abaa7a51c8d960d73d21d0528e3707) (br 101 (k 7 18 0xb328ea922e8524444c8736e7e4893fa59fc5984aaac9b23c872dce62748d224876481bd52ab21c23d525b90ec9338ea234875685590e67a385589d26d92a93f8a1a2698aa50a13f558ee3f93659aa5231b1074355317f4348c82acd528b1074153f54d355491620eab10e37ab5b635c3715d371bc87598bf2ce1aa3) (br 150 (k 6 12 0x2a6638d5a4c6d270db8d8b336cd3a498e9fc942cea69fa6b2309eb6cc78da4e91a8f310b56da6a3249eaa5395998f1305493a63a4eb334e7a4f627171ae64a8f0d) (k 8 18 0x1a64e8a95ab6c5ac5cc71b685b450d18e698d756d4f41cdcb3a54cc6364cc95858bf91893a669ba1adb1336d98e86aac2fd572324a9ba6286b4d0b4285a966db5657552c639533d04daa5232ad0a69afc69c146236cc72dd6752c324c76d9dc1dd0d69afc69c147e36d5952d3d1363b9a6bf4149a16654b6d4b1a6bf1a7052d8b52fcad2dc2d4a96d9a263a1aab48c63c2cd334d5c41e3641e6685a1a9ba6217354e36a94fe4a948b2a7f254c53749c64a8f29429252ea54c93d0e4a82aa49d31cb734d248d96a2ad8e2ad066991b31d662a4a52725494ac72b4d312e4191663ad44896a54a4eb36d86da9ab5272c72cd2a46c8b31cb72b493accd631c6392a54adc5ba6e93accb52b4599b686935473b))))
(br 70
(k 8 16 0xfe1fe4e35e3645accab042a2c7b6da260d1358ee3250f2457e8b6591b08fc6c7f44d92cb47899b2493a3e43c6c659fc9fa369105b458fed711f8dab566236bf236cb1258db5c65a4556a915255a5c4353f5c92a1b68fafc9526c8156956055569dc86a2f1f59b4c20d362b6a2a649b5992a2cd4a5488355b1c226d749d666390a5595a5f854d3f5485359a1b250a95f9aa7d17e6da2d96a3045a4a99c55492671f15a64c6d662652534d33868b30dd1b1bc48d6683906519568b6382a53d3cb2c2b5961d936951970512a82ccc8292ad31671b8b88ba3686acc8bd0c2a48992916cb21a92a6256a6db6af)
(br 169
(br 156 (k 6 13 0x1b7374cc4cd5ea4acc99cec2a5258aa6acb41c55d6658d5752d3f345972324659c9d2d1254ed2d4dda69192765c5c25aab946db9b9256ba8691c3c43e761b72553d179699713) (br 152 (k 6 15 0x57e6447d6a565a21e9e461624688d14eda469524b9132a4972591a689d1c28cc228cea2653a46d0b47ef29eab410abf52e3686a0a89a3ed7) (br 164 (k 7 13 0x53e3e99cf5434dc32e3ea7cd50d43c9ea66c3a9f2d21a9686b9a6bccf6364ed3765c5c87a1a8ba5b2704155293accc78d863c6d0d519331ccb328cc78585fa0aa928d962bcc724e6ba1ea96d8ad2949169aa325) (k 8 18 0x2373d4150d0d754c95150b34195a6bae4998b2aa5b192aaa8682464b3d53d174ce5aa6b2444e7e9993396a0aa6a6a8ae649ea6e495279d91353d0d0ad2d47714cd7b2c948bcf65a44d0d11334ecb254554542845ab7234ecd313787b6d5e4cd434ed0b52ca2ab6d344e3e2a4ad23e8aa5a8ba4aaf28d97591154950d57915192a39ae56aa454a8d9615b55e46699b6af26669a9685a271f15251a4acbacde499a765c93b9ea0aa6854a973d96a1a8a8b9cf50d286266a3a1ea98ab429ec9489a4a86cb6b37111f5865a86a0a8a92da2a9b692468d8b52df254ce5a4ce7618f2d1730d428a1c6c9ba86db22a8da1ab35786395e8aacd132c6a3b4e3e16392abc68a759751))))
(br 133
(k 7 14 0x44d3b4c4cb045ccc9b5f9465699643d73490bf8da4e5193a6984e97355132ad3267eb3096996a9649a6444cb1dd662b4a199689aa4b35f84a87720d134bc444b9172d55c3bacca35ab6c19688a8c972e49d648b33a9af0d172555135988ab250f5489e9aaa9455221d4ad43d6ad11664b946448a925c9d294db28c8b2e422e7a89946b364a1ec7)
(br 106
(k 7 14 0x23cbf1368fc6c5f96a5cc4c13a87adcb512aaf8b8af2d58e20ca32947586b4c578fa3591e3f9164392a226992922ca0451ad447d5e88a54ea47d5b147231471316f3341a361fc8b222a36bacc20d6643d47549365192224420d2a4d90e27a34c8c8720d222a53ad127a8da4646e0b175797ecb)
(br 178
(br 52 (k 7 12 0x1529b4fcc71431cd33549254dd075a98e26686a6d5edb10a8aa225a98eb4a7241896ad2a913ab531db71317e244af274ab6d96a458ab63a1ad3032516579564891f43073459236344d522271722d3acb) (br 43 (k 7 13 0x28cc720a5197e0cd1f0b62398e3627b1b59e76b30b34e85b1ec3d9dd1f215522ccc749547130a359847a268516cb3548b322c975a97e63822491a1ab69da6c7757b6c5f845a9672aa9225a4494e5295a93919d7216adb2042cacd5ad309b1fc8f49d52274875991614a4393b432cd5e4954b53d46cb) (br 25 (k 8 15 0x5795668a742c8f2b52e444ab444cb5878b22d52256aa40d4254e9124893927552224715689d1e56a2b4ca2d089488b22a4b33455a2fccb44cb5879ae0922644d96510af6d966869256898e31ca2c90b331cc94e9125197e568479e56a7518e36c772ccc75286d95e5bccc5bc5d3a156639669d688af45cb33455a2ac8b96686b4d721e428e72594a4b95a88bd0d6352d3b4cc82a5a94c6c8ba7282cf465c4d5245) (br 16 (k 7 17 0xbf2bcb931cb32b44d9462ce368999628e762b4b56d9bc6d9068999651966c9136599965192c51a7631ca9528b36494441936599466598c899a659996b721a4488954972167334e9a25a95aab0af6d946598a3899a665a1c5691275042aa43babc21d5eb36d9469d9561933d41d1f8d89b2acb328e2627471244891644d8ce55ae4ad6988b2869dabd967b) (k 8 16 0xd11a84a9d2249121e4eaa4ad15a6b9944e8f251ad4518a3898ad69a362bd965115256972328a35aa042bdb659925205a2868db638a934513434c728b24488599e4c72dca33253a345172255a11e79146595a9d46d96e5f98e2cc20cc95997ea325c6d966af19233a1ec752835d393ca9224acc2ce66ab11264abd3a1669d68859ccc225464b9a72515f173455a1052fe2e86b4c69c4cb32ad7226f174146d946a5a7699c3c56dbda4a531b2c292a668ba7282cf48da671f25abc99642a3eb4c4d520b23cb6cab166a310a8faa56a45)))))
(br 187 (br 52 (k 5 10 0x45cc71565252d548bf2ad6a6395edb22e63a1ad329a36e228fc4c44d43548a945845d0d5ecb) (br 34 (k 7 14 0xd6b322659946cb0b7568ce44e1eaa8a322cb56b859946a5237296489d324b53a98d9b19643e36698d734d552b50234d321b26696933a4ad24cd899c8cb4b45d1126315aa59a8ad324b5206224e69adb0851dc59abdb65588fab50f698d73250f8d8a94353d45c599a651c446992e8dc7e262bd0f52d13659ed47) (k 8 19 0x10d4d91618e36b30c663a1ad31a65195b59a3f132865991657946cb1165196689a666980c6b9a6519668991365e0c35e862fe6635d0f8da261664592a59224ea2a4ba25ca931cbf2bca32cd922bcd325ca3224c72b4bf2d4c62a4c4a22ad31cb5408b5292b49339cc5d4adb0578fe458ad4e92ab341e661526d95eb331e8650cbf2ccc74d946a59561d46723e9123ead43da614b8895e96cf46ba1f3141d1f8d88ba1ad328c8baa29ecb46992e8dc7e2615f4343ca1d2d13659ec43e36899962d45913a4b9464296a79224ea50c94c6d4b4cd13648a334cc72ccbf2d4c618f1b52d1334d3316adb528d34cd6e14d631365fa0f3322ca347c63aac47e36b313a5c8b356a1ed313d96ae68fc4c89b2cf633))) (k 8 16 0x58d234ec8327296a3e8895a5a907130b54a8b5459022758e86b4c5f56a4e99226d8e25a9d9cc4344d521324bad4c913689aa4ba2a60a57b6c58d2344d52448af2fcab488af5691722d3acb1298ba1a27a96a4a94c5d0d6988ba1ad39d883c5e9616a4dafc9994696aa451acc434b39990d1ae8693abdb620ab30a95f9666ba0edb166d131c59c5e361530d222db266b1a97178990f22cb310f49e86b19169dabd9613a6498e5495edb28cb32ac86cec9ea0e8f90747d9245dae87c6c9da1e22c83a5b2c16b17435a687a3651c4f1220ab314942a5a6595e2be0a2b4bf2d57d56622455951972556652db2268db446da3687b1c3a9926bc3444e72b089bc1575a4a4a96b2a45525c791f46d3749d25be93d44e760badb6456752e53170a92bdb6519565990d9d8d73250f8d94b658d34350f46ca389e275a7b))))))))
(br 133
(br 95
(br 58
(k 7 16 0x9a9926c4448d32e1a4298e237111dd66a304a98455518cb3c84cb1c9f36d0a488952ccdb6992ea512d4c88fa656648b5444cd388a5a8f996445462565624e4bc451f59b041a52e4294695ab42cd324a89f48b441669926c97638856da5636d793484ba2cb34a46665adb4acb2027d554cb6c490626998aa29e98e9592b94c46ba5a491565a2b5)
(br 90
(k 0 0 0x0)
(br 48 (k 7 14 0x2d8d246d0f6592525e3ea91dcd3022d2465455528b116194a547d532b14a60936194a508a1a9a4cb54b6c3ba4e699464bacc2151f32e4a32e8245b1c495155492269b44222a38692e69865a8c44592ab2e58e6d83d956cb4b51f549a289) (br 43 (k 6 10 0xa32ccdb1b70f1662a4b36dc6d4b34c61e4a1b8a614e8237b1cd118e4b90631cc146cad658a52b5a631c8f43460a654689) (br 38 (k 7 15 0x833045348c93a2a4b51f455528b0a9459a34b045a0d533453348cb354c6c10696d24cb549a30f0670dc7741e1a4b51195966a31251bd526a8856898245972c734c31d274cc6322c854f906324c15592227da61aa8b17264b1d4656845195451bd1536c8d21d5289) (br 33 (k 7 17 0x8a86516c774b485455528b04cd24d1107b1b6d2b48d4b50d335499c6d8ee5990a9743c428254a5158691195966a31b6599a2d30cb92a82298de68916c708544546698774451f21ecb6387d1bc8b2b4d754c4f9aec75484592aa309e93b1c1f54645aa65621477444cb6d895aa44fb4da289) (br 28 (k 6 12 0x48c531336dc3c20d2354c6c608c68890a3ba5c4299688a8cd323eb308725c9f928a93068237b1cd10a5698b92b58254869a7ca52b596246c7245560f2489f460a642acfaa92554689) (br 23 (k 6 13 0x56b04a919642d44928a934cc74350a52ca42b51652946639a73d0d165c54548c7346228f855b1c369329f244d3254d12b4528daa9428d32b4d234c6f3459689) (br 18 (k 6 11 0x36cb3146a5a2a8b2149734c5c94ac734418cd25296545479605734299648e3ea921a1725298c3348d8e46c8b548a926d2e27ca52b5a6152609567d2223ba2c88a654689) (k 8 19 0x4acdb344c718d4ce4aa286a1dd1f32d4aa908519311519a6222a4a646f5747d5042153e3394964c958e1324592aa308b222995191f91b1e561a6ad26ca56d89526cab6883ca368513e4394a3bcb41f48f9286f96b2c45c7d528912e69899aa48d2e4ad428dbca8699a456a14cb47e4a23696916a915259a56ad196c1a2896a3637aa4a0b1c9734d4a4aca46d9a231c8d98e4a936db3459688c5434ccaa28ad34d0a2ccd3528a325d4b0a6c734e7a34d1132e2a070d22ccd38f8a931cd365a22214cba88cb19256995450674b48b5497256a14a5949111a2cb8a8a91a71f1464bc4455a466995a4892e27d46295528518e3e8de2a4d368b2c69448446392e13352cca5686a52aa4a331e7a17545294852b52b94a2a183271530f46c9717b52e2691b1c5c95ad30991f50f6392a4f95265a8d121b))))))))))
(br 101 (k 8 19 0xb3324c10953f98e6baa4ad13e112a3565132542255269d75566492b1956628cb32ad822a4c12ccc9c38a9324c12cef22ccc9306d67d2ba4d93e5094a225565694c6a9926089a2b8ea4489f8ee4790ea355c28d5260966c746cd3a09bc698ad146c1152b334cde1a6b33ed3c5194a569b628d66ab8b32ae361b63b94aa32461e2b5a6095a868da249b51b04b32858e46c23c8ada8e4526cb8d21a63c5529236ab8b34ae4e63cf41cb1a8a88f9e8a46da2610f3fb6d2b31c8a4d24e3f89fc390fa795c26e7f93aae8798e37236aba1e639bc46cfeaba624c64e879ae639846095a27d8e524db8794395a25532504ea449f4ac835588daa5921fd1b21cd30ea2c952c75995ad1) (br 109 (k 7 13 0x111294a113e479461fd66c90a59690a50aa494852cb4852855259b5c548912a566d12d2ac9522a51b59947274b313f3728d076992e6bad444d0a9694224ad750d2b26296a56269531314307222611429d5a946c715a1745068a4d09b251d4b516e5a2ccad61486d95150fe3aad622c1) (br 107 (k 8 17 0x13d4bcb9254d5304255a6a49252554944e66152bca82648d3a4cf52f8d949b3abab32d655a4a54d2540a824ed534a84ca6c4e932b35489544c83a4b67cc8ab57d4b43c9ea964aa2753c79534970a2c33147d070d725bd85092a4eacc3c8c24ead43593ab913aa92aee21176b1f48dd049ea5f25a484d92ab5304a90ee3facebac71521124eaac9b6388b5c8ab254a527c916989b1ecd360897a3ec70eed34cd670d0ab2cd925c92a6091325e89dbc59a277b63863972abb1a1f2b) (k 8 19 0x1134dc4f972d14349584e8ea9b47e86b184fa569b092a2d922c93eb930464aa6262572d5cd5747c95a1e8faae879182fc4d0709d305924fa1e5a8ea9b31822d3668ae489aa4d604f8ba7525536b50d644aa4e610f5568683a5639a469b3d89b4b51112bb5a4ab90de43c9f3e8c24caa5462d50743cb9698899ad4326c22626358fe839369f0574ce7d1bc94c94d1358a344867344b549d3b2b0ba4e8929a27360d6335868a244d2226127626224449ad46c955b1c264ea25d2255caecdc970ee4ba753e0d64b964994a55a04b9751328c954c893ade91a665616a92af2a13c95d949d44a4b99ac7f959642349f9acee888a512e3e9d5422849b2649a444c21dc4d444a13fb258eb3)))))
(br 78
(br 101 (br 104 (k 7 14 0x1ac47a631b445132378323693a267f087112955795227d772355613e7944d671f0b38ba228d84393eaf2a446aac63ace3f6f22e9387921d138fd944a90ea592346e7b5b039a72af8f93959d4423541558493255a54d1c8d9a636cb99e56927e439b6c92255e2258e27c7b43cc94e55227cab2a56715) (br 139 (k 8 19 0x15952c8da4e2733f49c93c6c48d1669a4e63d2cd73d29649c9fa4e8d8c72b6966b9ede4a58d346d27236a5a4e6b9ed944a923ac8438d3656d8c70e6b713ead18eb327254abe7b832562bc598c91a6f2d48d3a4912451a6898a41cd6e439867b6f24659a8661d6f55d3f49c5548a1babcc79ed6c5698e579834713e4e537285551554e67b43435071428694d5e26f231cd535b9394a53759983150c3a7c87294c73048f2de9618e8b2a6b7cf894d2f2659af620ede23cb72ceae39894a724fadcc70f294accc1699154e52d247571a62914d5f1f) (k 8 19 0x46ca313e59946549831551c27d8e69c7c869b698a0e889134467a2ce2a182c749e3e4c50726a8990e2dd2b1f51c9a94a5b98e59cf45496715a782dd8e59a1b1f27a86d6c5b9675151c609671514a3aa8a8aca79a22a94adca129444b1ca330469a3ea38954d652ad2cf7e53d151355b94a60a253923ea91312256e609426923ec9d8894adc94912c7152c113e3dab424952b3d18b712b5b982891b68694a60b2494aa72a53c59c7d6527b5b5454714259c570e20f2916686c7c9c952324a92ce2b4fbca2c2e76586a4659636a28952a57143427d52aaa72949127d0893e94c4c56e59a2e2a236938db45aa495a6a8956454b252911b3564e9aa6e95a5a94d249a929a494e7b41))) (br 109 (k 8 15 0x4c91693a22ab2828bab4af34c579524f956d10834c92d45ca16b9a2b527245d054ad1346d272d532549aeb3182649662acc92a4b345c4e56654b444cad67631cc1324a9348b5324c11a260ace22136c934cc72cd5e1924c9a6ab2bd0b151454568226250a0c6334cd75a8855495a5796622ea0d245aa833b16b114b5825047d22d1764ca44e4ad245660ee9f0e63f952b328c9b1360ee9f26cad59a5d8226c578992b52e3f952b36888b90f4352e33a6c7f27c2866e9ea9e959dc5594a50953136488aaaca5142a913e51b04b32d5af33) (br 105 (br 138 (k 6 12 0x8b90268a646912a9a9a25ace54723e3b91e2b29ca533b5acab5995e9f0d15a88ba65295989921a8d5ca0ca189b9b868ced6589c3c3c9129c9722e4d245d424d4acc5e3e2e50ad7) (k 8 19 0x16caf0b73992e9ca965714b278e62852e7f12e9ca966b0ad20c59a7cd74b8a4a0a9dc5d1126b1348e7216f1727d1148d0d3469645d0d3450b3311789a1a4360e14313415070992e479599024a9a248c6d234467b6f1394b62e97a36565715054922e89a1f3999d94998285af3d24636554832462291a1a87d6c8885aa824ab5cd18d8851a34b4e6675115e5c88ba0e8dad468ae67b470d759c6103f444af4ca5c23655a648bbc9cc35cb7b792eb94e5661a4894a882a9eb316e59a569227c834e5131e4236b34193f4f29e3592a8b0c29cad58e5245ccce1a2aea3c4d052549ca237b1691e68a44d67524959ccec35c9f5b9825c96b4b8b897a2646cf2b32d4b968c7c2969cad54163966a487b1a56527d339a93346d1f23f4b14b50daea3a7291cf62e14ad71d49f43e1b29)) (k 8 14 0x12b1335b94a6096b1725c64aa454c7f22e3e9484da8c9586a2e08b2656f3d0b72e67b33455432a71f8d896c6c4e67b334351f95acc4aa1a27b3b15999cb4a11353ba7a50c5499aa68dc7d67131524a8c986ace9a864a72a4ccd2947e5608b44d6ea92563612a8b5996aab25687a8e50e524d57151c94cac6b99247e574328623e831dcd795d8c25f2ba194c8fa6283a866355847d0e4aa0aab9184ca7b4756c7f2563a992344b58aa6c8aa2e6b099215565ca0c4b8c22d4a112aab8aa2c4ca6a6896b1f8982833b2862b134ac9ec8c91ca54648d514a4898998ad5489a3e2b6419571350e7a94ce424e8b2d517133419e939a8845e7b3949cea2a53994cac28e3682a2e86a2a2d51713251cf51589b5d66c7))))
(br 138
(br 63
(k 8 19 0x1548b508671550a8fc4c47d929ca26b311f41d931b1568691a236b728cc72e4ab13eb31164d9568dee44a9694e529b2e7455aca4ba378f18e59957735086b26c87d6cab48d1b5784fd2c41d6cab46e3e56ca5956ada371f13e59cde22d309546d6646c8543546a591b23f4b69850acca389b5c8691243c83214a9a245796663a346f1ec519069caac26e519f6969f548468f62793ea9488468de3daa49f4a821d56599467d2366f22d4211a5b93e45aa4916a9374fd4b27ca5c359216e8d992a923664aacb32444aabc2252ad368b2c6b8c1599926389b2a4d7344c942839956a992949d92a92cc55966a309f549164ab1d9634c98a1ab323c87a36cb578cb35e22db)
(br 53 (k 8 14 0xb336ca30f6cb6493934abcd506aacca3578d12cca3698649a634abc57afc9f6da646493e8d0af6598e951334a5253c8922c8d26489f12527d7e83b6cd34cb0432c9b5790a4892e21ad346d132cc8525c9b5b94664929164c91a58ea10a326d0747d8e5b9ae32495284318e6a9152c73049aa8d969985cb1ca90d2c12dca147c9a9a2cb898459424a95260946cb9184c97e609d44c92a831430f35da634c458734cd9214d224a943214bf34d32af0bf32d2557b4427c8b6595e42aa5b689) (br 48 (k 7 15 0xee5190a40b24599329125464820a62b34cb04d11326590ab70b30d2d14d91e272db26d2e48946b5046ca541445826584451f638c74292ec9254c134c91558ab28c953456e26cab28d724eca0ad2cb47d5289) (br 43 (k 8 17 0x1428fa7694a72b302bc970eeb651ccc99a229b59a96bf00e942b364a8f1b13b1424aacca32fd8e60c4c31d6689b5c11e9927c9b28d6a0bf5796e59a6427d33794e5a233288a643453545d3234da5394a5424684fc7d3b60b4c0f2b48b294abca3508a1648951f582cb07722caf28c9b5a91a489294a85912269255a212242abcc1204b364b6c0a14d9168fb1e262de366b85084db447727d92af1aea915e54b04a36585196ec115e5bb44879aeb916ea1698304851b5363b996479224aabc1cd336492a69b443064a99a8c6595e42aa5b689) (br 38 (k 8 19 0xd311e2aa9ca64d535d662658e34c98acd3e1a45f98e996d8b336d46b52043c8794d8d2b48b32bcdb4cb4446d8e34d5e21d294e4c7599461a286abd2931cb328d966ba848d1329c939689ae6594251a441b6af214834c96e35d4232cdb488c736d46c91314ca5223498a648a06234a443a15e51a64b226502c110a3499634d5e88855c4d1b17250b4c508facb2aa3e8af86b6c3ea828bb5ede18e60952cb18e6bc4c50d5e54b6c879066bb4eb615264982cb1966bc4c5195e4c94145c40a2d5268b6c50b4e8e28caf182d30991dd5e68952db9993535c60ab2cb5a5111825cb4e3e89) (br 33 (k 8 17 0x236c75988123c40a7da6518c735c445324f8f2bf6dad431cd39c88f3c869acc69abc2fd5edb4cb448d19651a443ca544085b32cf2248b327620b4c57a7688a0edb4c8d22548d20652c10b363846acccb6084890adb48c348f64698242b2c6d90659b1d5e5bb2436cb732d5e46d2344d8e18e1f99688a8cb709b1dccb6da46af2ad8222ec12bd2245c8b1bd2a44c57b6c88b4d32196998bf4cc531dccb6dabc4c9965b956d3689aa35c879aed35c86da0c5919699a269f17e579b69110a8fb5d5289) (br 28 (k 8 13 0x11b44c57acc57b6c245a2cb18e6b8af2fc68ad4c1255a6182af2d5b6244c7305975b0bf305a628caf6d8af30597470af2fcb5305a66b935518264915fa26c135c5ab44c96dccc56d4b4ec5a92b590d3694e5a631d3991886b4e265e4c95a5318d891305971f1ae89859554a135d9615e6098ecb44c879aed307350cd357952dbad841b1caf2fc57942d31924a89f3555268b2c8b9323e9a2dba38a315edb9985cab2d35a51132e3e89) (br 23 (k 8 16 0xbf2dd5e2bc9f6da6495082abd251bd96599aea10bf25539565962cdb6910b32dd324291a2cc8dadd42d30c736d926aa8c27c8b2ba8db45a691a2621cd335cc75994613e48a6f1128c59abdb6b51024451f2bc46b2cf224857a7688b6c88b4d32348409e4699488164b046b8faaaa9e3449941e862fe4a8695736cd72fccb8989db6d4b54ca1a9e92c6c5c942d3137429969dc4e8e27c911b6c943cd70836d8bf35ccb898b9285a747d58cb36cd741d0d197132a68d8b9699064eccb89d1f2e35d431f50d495132768d8696da2747c186396eb1c6cd74ec1cc5357a0e28506cb44c55b4c50cd357952dbad855972d32bcbf15e2bd7edb99855942d30d153d0d5651769a2654da4345a7111a254a6a8bb2e3e89) (k 8 15 0x48d5ecb196639af1b44c1cd632455edb0b26bb4c14257a36c735d662cc4098ea143495305a62bca131cc1658b19a6af196b36d9d4264916886d996af649421164098e68b4d1b059429329d95edb28d6a32caf12529264c96089aa4a28e0e9bb2c2858e549825f93565c4c3049951885548a357b6c609aa5c942d344d1c6091234483966af22e68ad4c115657982896988921422c9b599a64c63655abc2267a98c457e22242afc8135c578d29da22b0a52c10859c92a4cb442450d57946c90c91164cafcd314c77579a254a25b73315e91a3648d3946d8e46c4fde445d329aa7a46943691a46096b5912f396990d6b8952369131cc16595915e5c942d30a169953691a29aaac345a699a3655c45131f)))))))))
(br 143 (br 58 (k 6 12 0x50adc8b2948d08948da231d0d92a2eaf304568c73d8b6458af305968d84a91a9f264aa9ae4fa84a509f245a252abcc10c18b92aad44b4c2849744d1b638c7659294e4cb22c9746da6b3) (k 8 17 0x1230b9b265641acc324954ad671b1571316e4f89e09556916a9906b743425e722d48d41b1c41a7e9652445a0c910b72d4af6896645ab6b6226ad2d49115ab331d0d27d562cc19d5ad131c2bda3478db4c22e66638f61494f92e86d2da627a89a0ab38d93d95b5c63854d2c60952c734c6fa793527c4f4878d93f49182c74364a166a12268daa4912a659a36af159569224ab4da2cb1299592b5792b608c94ad8e6b841adcab25a94a4e20d8e494d18daa4910a9aa4c79287368a2eaf22ea98a6c165865abd33156c70b5cacab3258f299189ab1cd70d763b2e2622c611cc4ed4ba492db4a2213e4092b4b48e531708525d3e418a16bb1c304bf2ad3e6b9230d0952853e48b45a689)) (k 8 15 0xa951916bf304c907d49546b7172869924b8214693063686a2222d5f2b5faac35c5b8af9751d835190d14641a8692c6d1155b1c5489da22a326c692ad821dc695692b28c7723d5e22cc70ee88b0447a86af6484fb04a90dec191699a86af5fb6c0a143c7db7b06c7518c92b557231164f96350db62b52a0ae2acb7a091b1b48ca1a469bc5c50a4a9bc3d5221439a8691a946ba5454a858e11e3ed8d4348d82294c92cb251f43ea7c8d0a51d4955163692a474151b2c32d7e5589f57892a8cb72ad822bcc14a84ac5c27d115f95edb568879af0d5c942d3)))))))))
  · exact (br 138
(br 131 (k 5 9 0x1432f46d1d3fd574b23e5089ec6cab276762a6b331cd136dfe81c64d3) (br 109 (k 6 13 0x35c0cd946d2b8f83f5ccd946d4b9792f1f53b6f94b7faad170a0b1e5e99a768d95e6fa9623caf4fe2e9714e4396e6392e4497b19) (k 8 20 0x50d3991aaa9697e0daabcec4e64669d9da2465695554b5052d2a43693d4b57a54a8450994689e44f9a254b4ea62a234cbfc497452d56699734f559509c57513d5497b6127696a5f258686caaca6a9657a84559426d1067e5cd4f2253d2869cb4c9cafe2eff4752b1a6236d14acb331d562578513fa0a326d2830d508ea284fa29aa14492d528a1257194eb7ca7a56284c35793e1423d8df2327d8e5b8af14aa71414b65ec72dd562de7e4bd2d4ad55475be28299a8695a5b1f37e3269856523296ea38d04d34fe2f03)))
(br 146
(br 133 (k 7 13 0x2849398e28487bb9ec50b22aaa5aa992b8c93d4ad3369a2436e1e5e9a25fa325592d4657950e56232aba9a9463aa64b5536da5c156ff4bd1f96aaa14eff31c978cacc59cdba1a5295aa24acdb9ca66a79672ad4353cdb4ae5e8f8a1bfd4f4cea723) (k 8 15 0xaa89da9a51a66ab1572fa595311f53ea7331432f2972b4ee46266ab5bd6125e8eb1c36cd12ce76aec6e330725694a9a9ea3ad34b42aca59a71b4ae7646d2b34ea623669cee9a94893aaf4b34e3e96a5edf2da2cf12c0aea62543a68448ca529e436d2bc28475eb32a18c8a1214ad29495cb496d7d56112aec64a1aa8a514663a0cca816955ccb1c9faed1ba99992bd46a12ae462469eb1c8c94696a472b4357e14655af496aaa9f2a6a92ae368fed1435a6ff15d9faaa285559ca966f896cfd43979a62cf2f34d43a69434b5854bc4988ab1a8651a5f3f0c759ca1556868dd35fe5349f9a69ca864b083e24f6bba5e610d25098697a5aa6a8e470f))
(br 82
(br 126
(k 6 11 0x16594a1ab8aeaa69690f4a15d54da4c3c83a9a4e5694f616bf10d878a155a7e24f1725d296f8654f4ad85d045367236d274fd4d654ada0a1b23)
(br 134 (k 7 15 0x44d1ba0a869fab24b5b5596929ecbd5322687ca5170da4b555505498790f3ca7a1c589214ad50847ce25095b4114e7b14f2f5592f4f52b4ed7eff048e876912b8d8d64bd048fd655528296cf5493883896250d05295453dc485086a26aab41141879ff2d5250a126539be7faad0f1be97b0b6c28cc7968359c4a92b46fa86822dca731e4703) (br 158 (k 6 12 0x38912a1a4850a9b853692e5e953411499392981a264bcb4388b32c489286921678550cda1b48325d0345da2284752257b190ff35a368ba0e6fa261b489204bd50854c5d3faa91ebf) (br 170 (k 6 13 0x13f8fc3ca48a9a0c8c9fa064e692b89a3192a6819a32921e8184669ab28d191cfd6724f0327e8f93993d4e162176723f5340e524a5539d86393f3f0b2db1b6a9a04919565fd25ff2d) (br 178 (k 6 15 0x4a61ea9a8487da54b0ca5a63e9ca5341113545392ff1fa0e1431d7b55d0fa6b12ba88f9fec716ca6c3e72204e26c89dc3c5358e39aa655c2c95bfd03c2832d85895d485e6b2220cbf102a140c9b2d) (br 186 (k 7 16 0xd18ccbd394cd292fd0f10f97949345038ca1646d1f4668243d1950672505799990f94994819a294ab48cb4a4669247d5352539a0e142adb6a493e549665091268a06252a0c3c87a52df1525ebfca6953a191f50e830b11963a670314385d84a4902819a2711be85a1f39328a0a92b099485e68df49d0343d23206558dfa9c2c54966ff4a46a525414e5a128248e9235ce8d140d5b2d) (br 194 (k 7 15 0x13b22643e3e36d533fd4916f0391d0446d53a0ce4a094947e737d0c71b4a355d0f97a1641e4628cd943d579da8254d1f48d41d895756c7fd4c50962d0d267281c648f85ed0450cec479432f878a12cc97c7dbe27f2336c6dcecb0a732b14291d4dfe2a65851356ecf4d1672cec33f4e4b08b3548a9188a15ed042f683698588c956c728e072d) (br 218 (k 5 6 0x1494e49fa764bd39cac64bf2925e95252529d295b0f) (k 8 20 0x25659acece95b610adb0dc4b8ac349169c490a56868902a0da73ac08ada4a73950a93445a94b8a5ed0712f8c97e1dc8cb42a4b039596a723128faa56952571a0b1ca0a5b5720685a0ebcccc4fd7a4fd8154ae22cea1d851b5bcffa4c3c5e57a695415e5524fda25e606b8f146d328a4da45eaa2c49534114997a7e9cc643a654d156d3491a1e24749b4848d33a4939549968243c58c8c3fe9281ae256953414a74acee3415b525035c57b32cb5330cb3b4a69a2828da729490f99d372ae694d3446d569954e49b7d)))))))))
(br 170
(br 58 (k 6 10 0x9691283c3cd35250d085a5d294364631d294361e27c932053969aa43fcdb25d0791a1e8c9394a50d2c4d14f519214f29d) (br 66 (k 5 11 0xd11b6459024f84fc1d562ad4e5f9035da84892ba3fe928b94d3f4ff6893f4761ab1) (br 26 (k 6 12 0x20c8f28c14e699be9323cca28cfa26aa425aa4a8294d34fd549fe890b21fa8ed259945ca4b330332863a4cc32ad52a1152689625344b5564ba1ed103c9134d2e8c2a93285d37dad4761a9d) (br 18 (k 6 14 0x4091e459941a50e4f9021c539107bebf42ed0248e9254d34ca20e811e8549949a204bb2ea842ecca7d0ca69816692409534d508e2890a93469a8ea1a7eac432a1a0e30d2a5569d) (k 8 16 0x3ed344b966839b62cc791f53e2f2b34390d61a84292c2b62aca528110259a69fa30294d3434d032ed855238a243fe1e69942b12168b9be204a9435428c97d878a941a74a6a4e8ea5a23ac754c579864bb6d1740d024b7322074d474fda488ec8d3f25c5d0ba8edd4fd8689321e3fa0491886838b491a9a535619fa0e5d1232fe3a86a829ebf49eb2a4feca4b52947e9b39548a69fb49664a69fa8118ec08c2caaa69e8bf30cba2fdfaa94489f45c4929a2263ad123b4908f91a0e44aa49fc3562119c0c752d43c1be14aac4d2e9629caa441cdf43cffa6d24624ba9f92eb0c353a650fa2683e9447912f0d524ca0b2653f57521a5d29339206599234651da48b34d508204a4a52d89669aa1448650debf53921f4d32a5ca6a3b072cc8e92952541a684289549891072edd5393f56215)))))
(br 178 (k 8 19 0x21a6510d32b4d2d0ca838daa4a9a86c3c2adb64752f8b89786869cf559545411fb4916463a268da534d4746a5895a5032d252a0842a065b9921e4ba7f0d32a842249796a822169741c6d2c48927a58a1a87a5a25adb24c96bfe9a2111236d842869a284b13fe5b390a99a69341cdb1bd42fd1078d8d61a52e850975590f4b4fd50a04cabd12d9f92e3686997f87a244318e7b25c96a8339a690346e3a86893d050f2fdfaa90da69a0e598973124b6733f41d4d2cd42092a11426d184b13f4855e94d1b640a5c6d3f552450bd25ac730c4baed423e883a854e1944b94e8390e6da850a5988536cb3448d31fb0f58836ce55255152388ff41c851664da0eb10e2892a5a61faa941c9fc361e75) (br 66 (br 202 (k 6 11 0x9cac3192c2a4d04a0a7e558dfa99237fcb41947fcb57a20542ce95a8bdd442d533fd2996a2f5d1428395a504a6b6353282a6d851bc2c74fd) (k 8 17 0x50519284ad236506c3850cab89a25057a464d15681a4895e9631923ea0944790a72c5b681a870b4d17a68a3225e9cc7d67206a1c2db4c2a7694854d428ce163b5d123534972257a49cdf818ad6884ba3e9d164a112e8f0f64baac81a166fd4c48c895e9b6ffc295d5c4ad40cd114225d1e409562f4adb08db7fe178b2d091d0ed2b0abaaca668eaa2a4846e462f52f413433f4ec25c6dc8e82d0d7465e463d92f595451dc2c34a6a72a4a1afd1a66c55d4e42c5b6a15d5038ca524a519b4897224ff29281c8c25d1e8f9425248fd869a36c5912ebd40f1385969755461a7eed45eca33ff0a2aca0c6cff11f48cfed8919285461febd879b3854a69a2ea51af72dae90746d298e9415755147496a93758691d1e561435fba5)) (k 6 11 0xbec2cb723adb20e42c97968ff46cdb25e1a7e92d434413cc8c91a06859234362e56cb36f8b348dfe4f5234760ed315a4b4792c61b0f236a191e9691291a3b19)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, true), (102, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, true), (129, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, true), (129, false), (102, false), (132, false), (126, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, true), (98, false), (101, true), (106, false), (102, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3.main
