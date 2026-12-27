import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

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
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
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
  have hn : ¬ Goal 115 238 f := by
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
    ClosedState 115 238 (0x80140008000000000000000000000000, 0x8680000000000000000000000000000) ∧
    ClosedState 115 238 (0x140048000000000000000000000000, 0x88680000000000000000000000000000) ∧
    ClosedState 115 238 (0x14000a000000000000000000000000, 0x88680040000000000000000000000000) ∧
    ClosedState 115 238 (0x140008100000000000000000000000, 0x88680042000000000000000000000000) ∧
    ClosedState 115 238 (0x140008000000000000000000000000, 0x88680042100000000000000000000000) ∧
    ClosedState 115 238 (0x1000140000800000000000000000000000, 0x8680008000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 98
(br 136 (k 8 17 0x44d0729c8b9325391749483a64b322e59a9d562644c966ab494b629c89a0eb4a623da9a43966ab37855c4d331c4cb2d1665392529c4aaa253c1cb355d049994e4cd174953122e92a631329ccf2ce5a29cb333e828312b9fa9a9293f8994e1772d4ed2b49d33839272ed29594ab59ad453e668ba3653656a48a5977330e627577654a66254452e62a1a83334ae0e24cb159afc262ab16d7b4ee86a7899886b2a53315f8cd49d670f) (br 132 (k 7 16 0x6695a33e7a46e8aaed04910997d9565acd4af2fc51d51ae828d55311071a524d9be85157531106ea524d9b68288d244b44411845a9c493aba9115ea49b3414c66a46c668e6309b341b2a34539415c4da504ba26aba127412bb314951a1dc4d2355ab10fbab8cf48e9257589579b31d24e1cd27575625d867d45811e4c2b0a62bd) (br 142 (k 8 13 0x12b2ae6ccfd4529aa084eac75b2ee7e44cc193b2b8dd2c53a83331b21f51729eca06fa7c4e529993f33d494c4b329d1341cb4516268396696a3634531505254193146d5b46a67232469ea8ab49452be822569ec6e962971b949572f5235066650cbfada53cc52b5252996afc25485ab8919831b52c60ad345a495e286c11ecb34ccb0d965a2c5235257afb26292a929198211267a0c558765f1dc5f8ee6ba1868d252da794f3462663c9d30489b3d4e305f60b7491dcb299a93a4d2d2bd670f) (k 8 18 0x5253b166162a0a975b3057e5a92553e4627b4924660b65f7292f42ab515ea9a5268224660912bf29253d3c4f50a66a4eb32465994e57c941b67e4493b2bd6660bee530f24e9f97a50d2553c60a9ca193d50db29395efb1825a9f691cae53172b2163233ec5699aaea9b0f0c187aaa7d96b1b94c4c3ee36aaa4e918a4a765ec6e4a246aaca6273521e17b1b575475157e91aa2999414f54b13d5f85fd753d536b64f54da788549d670f48ca0a669fa1e91a4f1729691c4e5331057692aac3df64fccf9ea4e3ee46a18c1204b119e9794c29d829199e411f63e96a4ca6a89162ad898a6c4d3d8b94d45c67a625ec6d1392cb507))))
(br 91
(br 125 (k 6 10 0x24a96a0a525259eab6b117249506359464eccc43d2d4951d45caf58ca53515a2b72352d3350893a66a122d7abb) (br 89 (k 6 15 0x2af2349d0f45af648cc94f65649d3965e7627b2b4ec49a2ede2132343d11476ca24695c76b6b14d492932689114750f589114eca44a9264c93a49c915089ca849924da212c6b5692343d113259acf) (br 131 (k 7 17 0x45a5c8d2d44eaac17cbb2aefe1b2b2a7b41126678535da642ee9691ccd092ae920e248c85354151dada849192e8299e5a8324715899f2b66c33e576b2675b4ec829624999e6b12d48517425b2649265a96d4255a0c0e2939995b5d8a141448b259e475655342ec8b20c778ea6284c8d1123a88c15b2d105a98293106b12469d9989922d834cd5b67a54285b25893a08b91b64b14b93382992b9) (br 93 (k 0 0 0x0) (k 8 19 0x45d2c4725c4acb46793ac9182ab0c998956918b96099e771466195628c953593a6797c9892b4b89710d2667867a2d3b24cab19e98a46c9a7e93cacee0d63f923b7a6694cad3b2ac57c64dde56cf2f83fadf2b24ca1b3ca1ca423a2c95dac6caaf5e0ef2b1ad3b0cf1ae565f2af4616d3b1b29ea529992616c8b67cacabcb898b6491ac49712795b3f164c493256cbade9488649a5c9da56cfbf94b4ec25cd6498fe67cacabb986ad9314c8b49d4b67cac95a2282b6495a4cabb38949b25b4ecab1238ea1a8bcaeb683)))))
(br 147
(br 131 (br 153 (k 5 8 0x504c948cfb2b29eada95c1482cc4354bd7da470920b11) (k 8 19 0x4e682a1322d1ada53c14c928641c8c2354e67856a8576534a6a73051772d29aa2a7296a42fb48ede4152d3ed23256969f691dbf7e48cfb20a969217da476fda860c75094b4fb48ca0a2305d589cc15233ed2d13982a5a7da476fd091d425555844ae3a9cc1429e2282cb496a6290beca4adf23cb895c1490bed2d48c8ea5a88a0a46de71a3ed05c1b64b514e509a2609721c56d262a7524b95d8a12ecc129d9e235394c52d0d2b8c24b958d44a68d952557a08bfa84b31c56d2e42f56a4fa9e0a9ca6a988a7968539734114efb8e89f2da53becb5556133d)) (k 8 17 0xa3976a499f1148d214c5294f50528e94a770f12d4267a98a4b1b0b38794291976a89b243c9cb3c8ea4284a1eb39e9293653d21e88d04c948e624f64b6713333d1633cf6425b64a6762b53d0fe8b212db10f1fe9a60ced4e2137b48d6b52c5b192db298db4ec5b1ec9d9b645b063fa9cbe14e8ea4b2d26260c3cd64b4c92228e9830f425233b91128f7b5ac91a533b59d0c4f4d94cc8ebd8e69c9824445c8be3bb65471733d4ce0a416962a26cc45174151d969474f4a3a0a774cc9d648b33056b2b166a6a929ea623652d8b84c62eb14f53392a462f4a74d48bb65294ce425d8b34fd310c16c94996ca5578d891a72988bd92ac4bb0d52f69abe94db694d4c6ba9ab64a6a473313550531534fececf61227f3d2a299a7a98c249ec8e0a16259a473d4b4a4a7a6893a5cca63afb))
(br 154
(br 103 (k 6 12 0x1338ea424952146d39334bba092d44696a112b96a5c28491599325e97656946132b32b5064bc8c899a24251b5396705) (br 108 (k 6 13 0x48d2d1a2569732b0892e656772b65ca474f15a918468feab5a4bb6897248d551b4ad50923304a196a0b1312129b4b55a0a96a9c5c86766cada7a98c5d2d90923828bb4ac9757612fb) (br 93 (k 8 18 0x5f2fcb329298c6d134b45ec749dc945fc4496a0a88ca42e4be46efe475115fa9e56d315381dc8d054b51d4460e1ecd55998c5fa9e475238389724aaba5a8922df6545474a626264d55983c5c949585318da2696a3a94a4a88829bec5f1ac50afc88a9cb3318744cc7dc8d7ea7931538d559923475118385095a5c97c531ac5697307172bf29aa712650accaa2b1668da2696a228e91192905948a4bed254c54f1f6a7a62a72cd07318e48ea2296a0a5f8992b5f65994e226a12e46b2b4bf3eca71aab32a91c29289a84ad8393b28f132bf4f2f8d613ea12b5f64b4fb539667f16a2e4cd508a148d2d4457a71) (k 8 14 0x8930523060a84ab5f8d75b18282a234f183430ab28e469695b2e64295a230719a55946578bf44cb36093220c7d5a9055c91b3ed2d48d2548457a76b294d96c4c68c4512182bf4b4fb414b93589927a92ad4c1156cd2e4ea34496a24ff29113486d248525a69829894950d4f0b6b5284d564282c1cc1999214c47da830947505ad94d4c492ccea228e9dc85314bc3ed2e98abb1b28325474aad2d059e8bf222b5414fb4b652a7))))
(br 70
(br 182
(k 8 16 0x5097f2d504506470943525444445667da2615eb35a55b53531538fb44c59ab6a6a62a73f89ca96a7448a7498af29d3b4747424a66a25432757e15e9dc9543ad8c148d5ba78b528c84a22b117e68a760e2fc833448ea4ab17d88941c68ad74b0fa61ce498d7483a154f33276b9a364768649543ad90d425054769e24b0f52ca8acb2d48d0589905838af1f4c31875b0af1f4c39c8c24ba554ecf1174bc68c7686ada9e11250a9e68c74b1355114162616253898c455b2d4260e20e41e9a969325ec854f415f6d9)
(br 175
(k 8 15 0x9294e7f2fb5b3045f931244c3599057d9314e52d50d1746d4f472564eab6a78d1122b17d86da757e4acad98255afc774994b2873957498a154f33099a96b7a0cbfade3f8ee3b1b63d92e4991e56ad8a356cbea78b2c6c2a986d48d30d25b1d27305599214255b83883e749d9b75b1863e8c24ba554ecf11148c53c768650d05ada9e29696adeaea72831064b97e564b484c8d058391b16f52d39a6c855d415f6d9)
(br 189
(k 7 12 0x12d4e49c8d24eccc56d239ca7e446672923a84a22d924687a2694b3c226261dc7d839054a5f62acc3304b5688609093fab6b116a669a258a129309158a7489ab6cf5982ae669327455982416b6b15f898c3d2d4e51341d0543492c254f51)
(br 196 (k 7 15 0x12d125526deaea9666ccc86b3c88b6444d3f4351196925334fb99ca453ab692890a1b7f1b2831b31356cd25357d575494b52541429cd92855634c4522504a4c85251f72a415114b54b0d288c3c91c09252c505182a6ca66226288a4ab14ccd929e124a484b3d9b51) (br 203 (br 168 (k 7 19 0x4ac82c4c8296668d2468c9499a9ea709ca12b329d62449324e855509a25e9b266aac538689b266ca54d2f51155e7449a8e6ca6653882c4d494944ba9cff872629094d5064a4a61a82d6c4e866accdb2f4c3679b26912345c96c4e52162b32fe0a33e42c1) (k 6 9 0x21f1d4955b12d5050f8ea22d951c86a464ad1748e72aba7f2921e20ce64c51d42925ae99a5267333)) (br 210 (k 7 15 0xc9334a5a5a7dcfd391124750949529988fb9f90d83ccc43d238ea5a4250f88a52d923a9191d4361ecf2aa688c1344b51a2648facaa6266a247f94898a0b334e9295390544492c2494a4a96a0b310c14bd7e29c3a4460e32a45624ad4f17d2544c82a475b105599865e9a4c16789ca9c89285b351) (br 217 (k 7 17 0x29c5e96a5791d58931445254e95d4e54f330b7c8e3a9692d14f0f88b644e61a9890f8eb3c4fc5997f2d369314feae91ca4d6905aa9a228c99344c94c4cd4446899aaba4e5233466abb334e8968aa344bf82a22928d116e0492983d16a491a5e92c2482a5a92cc421493598ee2cd0691588c94144ad666197a692475b3059e1324e93ed1285b24a4488fa50a12ab61c4b9fc89a4a61cbd4f51) (br 224 (k 8 18 0x2269597c60a5e559dd0716b99afc97a8ea7129b789da39266c94f5394f999295f5215350d496b62f51153492d6f3a4cca720b5bc38b12252124a95a43294ccd99792927443d666197acf364d21665f8beada932936444ac4cf608ac24e521566b10c5724d332835b305626c8b13059e24a8bd6c89cbd4e47226bca1aa7a9214f2933cd9ad8d997929364cf6098c2c54233c9d2c56621a88c4d5b4488525d4e7f25a44509475623449ca9c68ac4888fe34a753f999232831d4959e2831d425b229a9fcb53325b5748e5343) (br 161 (k 7 11 0x4e492afa54622b14745e95e5a91d5891d445254e95d4e54f332465050f48e3a9692d12a34c3e22d92664ecc1878b12571d96a6256e4acf22eb29b29d8c2a1a88a3a6d968fb9f9119993fab92d4fe4729) (k 8 18 0x15b2cd2b167071674f25e559dc56d622249d99afca7aa64ba8e53e5ea72123e8862c49da39266c94f538fb53e664854d26725253052123ec36b610c89d1c93364a74ccbea9b5bce93329c2fe526794e336675bc3892ac52124a95a4329365339784ca6266ca499a7443d666197acf364d21665f8beada932936486912b11a2cf608ac1a25aa4e521226b10c5715e93257331664194244afb5b112c1588d1285b2256adaccc16785fd6c97a1299aad4e471465a8939492f4cd3a2cd9e6c8a5a724bd6d4e632267d886a23134951222506212fb414c92d5a225a2ab2a98a7284ac49341c9d20a64b3d6617a612628525d4e7f))))))))))
(br 161
(br 56
(k 7 15 0x2d2b9a92a0c3c9ea8f1728aa58cf91a2e51e4a95a7e526670d2825061ab2ce45461aa38a0c36666ccb4a3a673110d57562999b29e898c3cfb48eca1e5174ad23a08d548e9b092769fa2e95889257074fd319993329e8e3250f679b31104196aa7e15499689fcb5238697e4fd338b89fcb62329)
(br 42
(k 7 16 0x2fc834a421e8ecf6c6aeaa2a2a5abda969488ea5268d2c3d116dd9a27399a9c4b54e5e95e5696691b3c7d94242b64919f664aba1424bb3ca719e91aaf2951d3d3665a33cd99f92324cd98492d324b53ee667f)
(br 35
(k 7 15 0x49ca4a5a522234b4e666a7246969f694a22d90f6cf1f64fd06599a22222d62666cb55b514bba7e91ab73994929498732af5b58d255b4939e93d56ca2ca48ea137b538969f6a708a649f6b124e6648cfb4b529445b220ec948d9e7f)
(br 28 (k 7 14 0x93126a3a742bd3a49ccc25e1ea8a8a96a72bda964b6522234b186612ba689cd3999a9c919f696a5288b645093a5795a59a46cf092aae5a22292cb5424b56a4ac88c952945d076491d4fd1741d097d9293653d33e467f) (br 21 (k 7 16 0x2b649ca54713a49ccc97a5a9c95b52e7a9489117cc31a2734e666a721e919f650b6444d255092e87a46cf1b2a394f51e724344ace633ef62ccc945cb6de4f4d9b48cf4f6ba24683a1b2da892f57d7741c949b29eede8a3ed238484a6dea3cb44a6dec7a5e8bd44326dec7abf45d5889cb4fb24688a3b09ab8fb4b47dca4d933e7e4b4b520ec93ee667f) (br 14 (k 7 16 0x49ca5330734e6664468e4751744652a725288b6453966cf07322ede4a547c099a45d3141d1d4367227a6ccb6d233d3dae85dd499499ea3a7b2db1829e1a83a232da89133eeae23b29364cfa28d933e7e3ed2384853aad5f3ee667f) (br 7 (k 7 19 0x59d6d2951c9487645a4d3325a9c91d4b53952e7a94845984734e666a7246969f694a22d90f645b3c7d87d8763da7686a56731b2a3dec8b9693dae88392933e272db18c911660485574cdbdcb43ee5b63a8891c4cfbab97753d5f51c48c83bba8eafe7c83a3b6f1f7579c8fb48e123ed3d56c7dca4d933e7e4b46dabec93ee667f) (br 63 (br 153 (k 5 7 0xa712d53a56ab0aba0aaa96a0c2ac8b4188553d7c8ea0efb) (br 132 (k 2 2 0xfb1b323) (k 7 19 0x20eab3ed2320c695b6de7317ba69662da5c5993cb7a52a3a7acd23a86a52d2ce467a7b5d23a41c9499f1396d8c4752944e5a7dd5c41c2dc347da0f6355e5b5129eb1aae86a0e3ee3a88d1498a3a889234acfb949116c99f3f))) (k 6 11 0x1254ed314b53926284a4aa391d4b53952d4f3d1166d8f63b83d9cd395395e36c8b49ccc998d63a8b34987dccd4f2912f44e1e919f696a5288b6421b6953d4e4e8a15795a59a46cf)))))))))
(br 168
(br 49
(k 7 13 0x82cf4d1224cbb16538be4ed2fbfacc7721e45d2f43d4f4f14e4ea525dafc6ca469097684a0afb13a4ca0a64a230725e0faa724c9d949116c99f131a27d85da851320caf2760e33cbb599733ec8325d4e7f)
(br 42
(k 7 17 0x5251350c1c8997c4952150bec2f4c1509ac44d427d113509dc833442459e5d962b308939aba284bd5d8b34850a4ba9c98a4a88a4210f82a22b116293297332226aaecd92932996898cb6ba2ec53ad4d1304b986892dc45cadaa2a12b10bf2d64684a1b059e8c92ecd93048914e50ad4b9a697a222bb33d9a71)
(br 35
(k 7 15 0x12e4c92225d6a5793e890c958a666c888d2482d6e0e2c4d989a84214489265d1b5629e893678935dacc4c6768ba6697a9c2e4ea428ca1425c922b53545c922752149a17675354451342e61a96a145a24461354b52e8972bc8917299172a12445c9229f1724f9227b3683057ea73e92348517415115e8bb224af1924bb3d9a71)
(br 28
(k 7 13 0xc95343eb554125b1712b2fd7aa08d54cc84be8eab28cd6aa9b0d162b2a9aa08d25a8ea2d53309067db646969394b5318992d86c1441d4d96a66366571113a92b3aa6a1a96ca483a267d888a0b133ec89c1d423ed134a5063ecc9415a22eccf2bc9319a57a745d962a1598ad9f73351c94cec96c4c4152589cbd4e7f)
(br 21 (k 8 16 0x534ac286263ea565f05f50a261d8fb071424893a4f9ac44d42770be7d8ee2acb583a0c86a4a82a26d1082c345d1172d57562122b13553a9e9053259e24d76b317b9da8e8ba5e3ee66a717305f4ba245093a6b8988499aa18385eac521274bb24283a12897d8970d25e95e60a84ee3e86496a891dd671135b112fb16b07418772466496b2b53ca7bec64c1d7212e32992b1274b5305a222228c152d20e28bec89a8e97a5c67982a117ab524a8ba0a8382d88b254e24288a9d2906996afa9eaba2e97ab1162419469d2ed7e2b6a78fbabc8d5314558a7a67cac95d1c92cbc919f694a2264a0b3f2b67dc3d6671) (br 14 (k 8 17 0xb320e3e9725997c7da667725299976bf1167da9c8ba9aa08695045ea664226541536124ad3329d896845399f7d5954d869234c4589b32d8295d5352d20b0d9485b292bf43e23b305aca62616b29505314b61e838a12d61a4b5414a50d51531829415350584869516237b0975397e4fd3348d2b0bb378bbb9923444cf929332ee7e5ee1ca62cca72fca6a5264a2253ce88525ccd2ec509cc688bb598bb5fe1caaa5a509939d348245ab896557d21b29534bd32505ad886ca5052f52160e5c14c7783882b3cbb598b12ed7e364bb7d89ec85394b52553d7c649f6358ee2923bc1c4be0a88a43135092b49513689214a51119f132121795e2fd6d25598bb575391cc558de8525d4e7f) (br 7 (k 8 15 0x4fa245da2c931f4298caa12e4449a27713e22c5acaece3452b178ee8314268973071123e9426894f41d76fb1266d95b59cf65d94f458895cd3d41df6a707b538939492d5f53d5745d2f56216cdb28cfb4e976bf0a7428cf278a722d2e2fc5f2e57666acc838be959134944ea85f62269fa84ee20e5b1427322d334190753c773ed0544da211329354c33242ad2e42ac4cf14249aed661f67325b8157439ce4559f6bb20a8525d4e7f) (br 63 (k 7 14 0x968be91a0b13292899dc94a9e89a1282bec88a262b65f19b4944d423b882a85133ec1c95ab6b98ee162891ddf62c4b52ae0e8320ea78ee7da0a89b4412e4b53942c355d1746d588b1334d54ea7a222a1414c96783499aa124d76b30fb3992dc0899276ba1ce723eca120d0a2ad5f1666f3ed764bd1757d2ea7) (br 175 (k 6 13 0x12512e5fcb9c1ac42fd6244dbc4bd6c2bd629351cada9e7dccc32656a7a0ecf36488a429688b3ed0a4ba9c96a22bb) (br 189 (k 6 11 0xa695d4b6531314d94a8298a5b0f41ca0aca6aa9a2d6530d24694931879334a61b0516a509f6878eaa6a824ca0b09226839075f8bb33d6711) (br 231 (k 7 15 0x14f1ac344a18997c7720cb9a9e44ceefb21e7da9c25d624994e94976bf1414b5394164698a5e9fa2e8989fb564288c1cadae667a7f2b29a64a52222b14cd2920ecf2ec64a2294e74d241d1353cb32fca714e999765316683a9e5f9a70e17b214c5394a50d42505ad87dc84919f69fc9529b88a6ca50d4858397) (k 8 18 0xfb27e99cacdb2ec8297a16c8b4ccc216d0a48d3f4b8e6668589b26794e733348b58d33226bb2988564d6f57461ce4971cccd2ec23871115890f67a529997621a8512667a5c5e9cccd2ef0e445293273a6924a89a7284a1a88a0a4365371266534bd90a629c941536125365243e1a82d6c5365286a42c12ca0565288888d1509244b91f6fa44d174e525445212229db69251353124a7dae8b50b46493e6c9825c96a5d20a9da6947282b525c5899e999772314f0f4161a48d2b45d314e5054457a0935997e50ac486aeca7a925fca4d996850aec9d33d9bb3))))))))))))
(k 7 15 0x2d9164761d1b0b645cf423ccc8dacaa3a7a284ab49666770836c93f9ea666797c28495c152367a7a5dacc9986196a4714150a765f59d6c9994756cbb4f5674f11bada9e4f62e68c9dd6e66a71254ad4d48e128b8999092b82857cce3afb2765b55b524bb29e7a2b4bb29db2167234ad9f07))))))))
  · exact (br 98
(br 125
(k 6 10 0x48902289131d1094553a4495a5d1d451912f9071244f9519075786158492a8e8aa04d155a3491a0e1dd165248ab2c85558ab21546214cb5d8855c95a99)
(br 95 (k 6 11 0x13b113e50926296a4a1ed3188a2a7c91783a129f1f28790f5793a0f9389a248d6c695191b126339ad3e8d09d2362223488a7493408f90af1a4854693e813090f425073c8348ee49a35a2ab) (br 135 (k 8 16 0x931372bd4341a0e59cec4f96e5c89359ab66b06b4dc834f9265b93a2249d23d5e214892bc9d24566cb15a499671b093a5a766589f21ce32645b966cf166934196c2e4af2149d174818e8ad216222b5f2651663990e4a9324f841a0eb721493519312535b4ec4b0a24fb2d5e8d1293e5664c90956875244815c9e4cf95e234f9223234541dd0230a7b31659111a4851dccb222f99ba26474f94248ac460e24c8d4252534566ab) (br 85 (br 160 (k 4 10 0x8da9ea39335966291967114a517166f9) (br 150 (k 6 13 0x839264ca375b45d314cd2949498c5414c8bd88ad236f29286928e3283220b021c8d28d252812b5a241d2b32c77226ad20d3311) (br 145 (k 4 9 0x9ca4a8aa13514c4d10652f996419671122307) (br 170 (k 2 3 0x11541d09) (k 7 19 0x34c44839dc8532c5b10757a5e4fd2c2224299737288f659e1c99a2e8384fd6f53e6694a8f1125357524cb9be441328d88a62525a23d1114091168994849e488911408f268df49793e5791341e6f73099c4513455023c899c449368da445e228aa122160f5f))))) (k 6 12 0x4dd3150d2b88a2684ab4a32cc4dd2b4fe227ca2ab720e42a5a47509454f9123115052611668a571145c47c250723a27c9988cb56e47529504408d23dc455e8d)))))
(br 91
(br 103 (k 6 13 0x254814c96616d5a46c8c4451e3e9f28aa0e11e2bc451541d325195e455073e48d59b24445154347356cf947a5c3593a14d2a49a8642525245670f) (br 93 (k 6 11 0xcb56c9ea4686cdc91c1c4b82f5324ea3cad2560e2b62afb0518fa4c93a5f1fcbd83aac4466ea1a0e7d8fac9) (br 73 (k 5 11 0x49e2a99c451d4350909ec8cf925c6d455961ac41b2d1e59c3c27d96234c94ad1f17) (k 8 19 0x25c4449599aac7d91a878811c50d4bb2ca31f628e464b9f3472cc658cb2ad3b218952acc3a38cbad8a39984c96656bec7da5c40aac1f94f65c8c4ab24fe07f599964a8ee41a44712047d2e440ab49a1f6952cccb12a25471599967f2b89927c264b32b5f6559927f3084a9a4510953a9c4611f4812e4ad3588e9f2fb2ac971f2651963b91e8d554c94ec54958469931109765a6e59c3d3a7c82b64696c54ff29))))
(br 147
(br 70 (k 7 17 0x1c68a91144d9253ccb4ed0987a4c68a444999e24ccf4ec7b32e1ea09927dabc3ed092462a94a5c4499e991967d8cf4dcfb59a74679153555132c8538d66a11969f22a4888951cc9579329499e4fa66c311e499326195e41d0f6788f2229930c932bdc6bd) (br 125 (k 6 13 0x192a12ccad25547142264d54eca15697201996aaa50a64c957c545d95a57ccc4f491a8b3351c395e9923fa742848555c772753b30cad2bd32648af2857ae3) (k 8 17 0x44456b3c61b8d3d4a47189f5c96b5d888a64cf3555a59c8c9ea62266834f64692a522929ec8e428ea367ca2f41033d064597644a644462a3c99e9f3555a61856a5d665ecb4af14f8aa4a8b91529f518894353c8a9ab13267074f64611596c44a4a8e8ac26fa4552525b11426e64b53d4852546d3345517426be4b515aa92d51d2546c2047d2652596a671545d13a591d54c9f3551b2a64fc445453e6ac4e6e684bd4f49d27a8113e5469a9ac452d4944ea662ce7b1d2f29ec6d17a0a8438e4a968af94891a849130cbd2645da74af889114a53d8d8af13a5995e61c4e2a8b8b37c85da84b9106af2ce0ec9125424af4a92e4893214b32d3b4999eb34e865acd424f832e52b58f69d8e299a4c6b0992bd26598d63d90e64b8c9d5c899adea38729d33c578f6e35e93b1ac5519e4e9ecb338d5b0f)))
(br 154
(br 103
(k 6 11 0x12124483a22227154751b23b1196a845e8894f4775d95a97222969f34112b2ccbb2b6122ed3d8ea368a85ec252d4760f2312f899f28da2aa09413e622c9)
(br 113
(k 7 14 0x62d318ba76b3a6e57c851d13745d47909232363a9299313061a5b3f7da5f1513e1cd132bd31516422648d8ec1c2054228450a76ad28cb8ae4af4c97e4684fafcb32bd2661c241930753515349073f8c9b8a8b11)
(br 148
(k 4 8 0x44d3348d3f46c246894c62717454f9)
(br 93 (br 56 (k 4 8 0xb92f44f5074c9025e926a1142b3) (br 49 (k 5 11 0x25a7c85f1ce422b6a4acbb54f63b074454746d2f) (br 35 (k 5 13 0x246456269dac69ecfd6f27f6757d5730c3f9562b93e2ac9f83d3cada7b37) (k 8 19 0x24692c251d4b4f925b1306a97b094c64696a3b070c95090298c545b5424c95a92c4420e8aa222ba646f20483a9a91a2aab32493508479137da6487354c35696641d4148cab4f9fc2652584a3a96a267ca0e13264a85318a8ad888455323799249a845faacb327cfe0f21299a3696a3a92a2a8884cc252d3e51d4947da6ea3c4d11454fe1d061cfcbe278531accb3795d50c4fa78ab9797e17a64a849327c284ad7d996993f8ac7ca5a8e8814c62a2b4998888aa8483a82919569f2cc8aab4fe39)))) (br 162 (k 0 0 0x0) (br 138 (br 73 (k 3 4 0x11b44c84cbd17) (k 8 19 0xfb48cbf0aa9eb244f98659a34579667113241890a647b21d5a4f98659889a84b32b56957d562ce462348f5f9927f15e5998617c83568ad27cc32ccab48cbf324fe43111204c95093e2455a2849f244c30c351b25124d1665f996368fa264c32a8e2468b32bc48aacc327c55b2455abe91992991665fa34fe5708d509224c93e5685093256bec55b24a4c8cfe611664f9865688bcb456becfe6b1562ad3d5997275)) (k 2 3 0x123444f9)))))))
(br 70
(br 148 (k 4 8 0x1562ad5ebdc4d1b05769e89c95b5a8c450f) (k 8 19 0xa31ec444f6af246ab3e443d02a3855cc6224451743cfb919114e440b12a1c860e0cb208caab28cf67ca744e92a4c90e5189332d5e61a241fccb27c935093a4b85b52b48932cb10644d0717c81475113f8d644d26a125556126bf51888c9450a62308a31fca11dd9255bec8b11d44646aac25661c4a14c4811027d97e265927f166324fb3fb12af95c3d9663f984286fb45c9964a3a4fa24157254ce1e50d2b2562e9357896abc9f28cab44587151094453e649f61129f24d3a4b888a3c8b20e88a7c9313e8ea229923aa0a5a88a857a23d511f4a122a8ea128895bc4af6a8afc955192d1435ecb60fa83265970f2fc5ea3a84a2afb57830a1237c3d2f0c28a9167da0ec9598af61b8c1430943cf9499324592e4948b14309598394f88f54445a12b35184ca5aa1a571342541276a18f70f5792d50586cf))
(br 161
(br 56
(k 6 10 0x832242f49350aec324d5509125eafc648bb1f2934c8a0a653a5eae44e9267199eaf30c6a9f2284f96783dc9489a2d4164986b3)
(br 42
(k 6 14 0x5d97224cd52f57ea11723d986b32b4af03799e99204bd0d2c924d7619ea12549357849a857e255661064595e9933cc356840906a12143ea2a9925cbd4a45090a4ca4d567f)
(br 35 (k 6 14 0x44c553315e59b8ca7a5299aae8ba4c3260e999f6bb176cf15f3ecbf5551315a5793e59cfc99cbd178a9c62471353c4fc1d76454f944d1749844d075da5635a847b15ec925d9e7f) (br 28 (k 7 14 0x1471ac6497a6195e59b8d294cc88a122fcc983a667daec97a26998bd4ce1e8b95e930f645b3c2b4b324292a1a56966a19b84c9aaa124cbd30caf9685da849d2b4b391929142bb455560af4e97642aac7b24d7e144614451545c59c1cf96486195b154ccbb38df67f) (br 21 (k 7 18 0xb391a0e89a66a0a849720e8bb2497a2e83a66bf15a5e95e67a670f186fb1178aaa2ad92638c93e18ab2ce8e44d3a459179499e12f5097f3b30d7638c8b33c89aeeae22ee351cbb4a48ba27575755151509d5896a1291a832f1f74745ef617a679cc95d3c7dabcc32b64e99f139f82f57ea797c231267330e667f) (br 14 (k 7 13 0x4ca4c7b2bc8b25c7d976531423e9874c8f41dcaf5092e2f57e7d8bd2e4b32bd926915e48d3e49d6c7d8e333d3387d1443d1349ab253e46a39872f14724c83a5e5a13ea19b883a849d14cad2cc5f918bb4555613a7ca4cbd5f8892649d12b1145517167073e5921f24eaac9930c8bb25f67f) (br 7 (k 8 16 0x4a445932284fb22d7a64986e351d3312f30d2e599164faec454f997a26998af4ce1e9312e45b3c5fa8245ccfb5941aca222f6461564ec34f93ed1545d11648af55d264bcf941cfb1f71345c3249350a22b0a63152269da632122a9ec2456ccf4aa39474ec91a3a8a9f32f2b691c1d17246aac4c91992fbc48e34cc5fd1d5919e5ec8c5597f11133869f283a222ae2ec925e99a2693b68ab1325e9aaa11265eafc55986fb2228bb26a27f) (br 63 (k 8 17 0x2ece333c474c92f5c6b2a6667a249999e9d2464199692cf44c511649f64ee463e65b1519296a83291121d57694a7a41d113ed139f889b3d3d4a64245cf941cfb99849a66bb27449b8d3d848aa9f691a273f1f32f19288a270724a4ac5e2ba551c44d474cd764e90941cfb71a7a444f944d07678a1585214c48bc462b6d1239f9232ce8e9d828b25594a51d425153e65e2232d2fd5548e0e0f6bf8b8ab28555899073254745df789097569865d97a578b3345560d22ae6f112228bd04bd355422ac7b24cbd5f85db54c37d85f9671145d9351) (br 168 (k 4 6 0x91a5c6a97aa11aa5eafc89a0e8bb24fb) (k 7 19 0x2775b71a7471d94bcb3c57ccc8ea2296b2abe8a625c93ad92d97c542beb665a4b3d25b29030e2b871a5715952f7192f498af27493ad849d6d2f9e89399a522b70720f2f5d87b2ec8b67e95470bd3251165c64de5c6326b638d2625a97b8e8e24e662b4c32bcb38a9073ed761ecbb22d9e1aabf94e24326b64555b49861c568e264c3324bd718af24e66425114cd073ed761ec8b2ed9f6d))))))))))
(br 168 (br 49 (k 5 12 0x17657b245094657a64d530c64b3c899f6bd09953555354bd5092ea097e41d17648c32edf67f) (br 42 (k 6 11 0x455414b525649aaa126464ae43e4bb89a22bd1321846534489568446cac4a5ea0a644fe227db248a99ed55091144c50c257a7f) (br 35 (k 6 11 0xb930cbf2f448972b31927dabc49941445326a97aa11322accf2649f4884ca2268cb555504655689f2ac932224be829922e8ab24d550888a84af2ad7a7f) (br 28 (k 6 12 0xb92f49927441d15649aa4c97aa134428a8296888a646953541354bd508a1224bd5f8f97d8fb41c50c4450acd927f) (br 21 (k 7 15 0x4448894257b2457b54325725095e9915e4bb3cc322ebd22aa39264e923504c99499e33d163ed5f4bd075d91538ccf4a49499e8b22697aeeae41d2f45c5da7a71c275644cfb41d1720f391f715c9947226a0cbd17bd90d1424c93ebb111beac286c546497ae3192cf28264ca67e157113e4fb4350745e667f) (k 8 17 0x172971326abec579326aa8488afc284998aa4a2849988b24998a14b62628622bd09f569265e83dab4c315a59aec4eaf52e2829d2f4912ccd15592d10e499564fa6f1153490a5a92a2e2ee23411235061296a2e27e22bd22ad5508a1142931f2bd5f88aa664ebe54d50496a6e99a12929152162ed57d89d95e8bbec91a2e7cc1d291655096711649fc83a2e24cd550893284cf355224e849b25723252d284af4c986324a12fcfb1423a91257c5d7a07b56996619665ea5c2bd324f52d38d1145d7a6aa84509238a97649aac7ca224997abf132a09176abec3e62a92a5241d2b888af30cbd274ab8bb24fe0f19e6192d2bca14c8f941c5797250c5592284bf889134457a2b4c32ccbd16668aac4993e229414c97a6aa8488911354f94997abf1aa61932fb22e9289d8aa52284b388b24fe1d)))))) (k 7 13 0x12f496123261a8b93753d2f3e5179993f3ecf945d07ad8fb2ce8e9d11141cfb5997e5797ae3242126a12b5412acbf849f67c90788aec4451d1670d242569670750888a46b32bcbb3e5076484b30d2ecf14f5090d968af30c972ecad15a57aacbf2c9334ad0729f23c89232ac848fabfbb8af24c9f2ad7730c7f15))))))))
  · exact (br 147
(br 136 (k 8 16 0x1a2569327f162568f26ca628ea546911d2345d89529d9e22cbb478f99fcb56211e3fac438d62bb2cc5da9d4127da227d7a970a8ab59e5d8996c89ba9e8aa5698cb49ba9f6f589334c57b051325d92e4f867ca5474cca72ed5a688bd2cc916cc6413b9b91e35b3c8da62a74555a578ad9596e688cf2bc35a36a758b4c53d1338c43a3d622c5764c8b11456623c8d5bd4f538b129d5ec90d64792a15e9f91e8994a6644c973e5474cd76b5) (br 130 (k 7 15 0xb35345c8c929b1d42427cc96092f1b53cf45986b8e94e89dbc8c94b89d448da5a4be765784b4d4b76cca453d4f3311b689824b55a5e92e4f8a757966cf14e365f636626bb2de96a268d8514b56e64ac45386a99258c4ca79f7314f4569632b96845ab49f23c60a54cf264d5324b11f63da9d5e234d5264b16c93d46458cae7715) (br 132 (k 7 16 0x9eaf49593ed91629a9aa254912649f29e7608f4fd43589ab493b8991755d4f45893e9aa35b21624c972d916c770b73fd7eae08da6a828eac49aa82ad578a72ed474f57afb4cc469aa8e9a26c97b1915a5893b1dc4b1ad1b538a767b4c58a665d97ab5) (br 137 (k 7 13 0x9a9aa2c49f0af1b5029aa36525344baf4d592cb5470a4d362a5da6a8b9b226b2d0a75698258abcaca6b4994943365572f68efb129569827c9aa6c8bb38cd95ec6411a8f4bd57588b1598bb46cfb5385751ca757b2438d5e9697a3e5622f576b5) (k 8 17 0x4fd3114fa38adbcbe4235b296ca41fd4fa39766c8d9949292cc9f9d851d297d8d6326768da9c5391e5b95e5a9325eb8c5796656b3c56aedf31913b54d477cc844f4bb4a494977197da7f1d53471a8653a36a58a3ac4992b4b727ca713ebd55c5892a94abc535774c64a90a32d97dc5c2bca7648992b63269971485350fe4754d234a6ae246c951e419120baa6a3b59293712aa46913294c52a28e409fc9553ac4469293e55e2556e5883fa7eb32dd2e4f89753b04254832248f58932264572255e2bd4ec93545d83fcb45b214770feaf13357418578bd215354e2534d4aab46cae5f715)))))
(br 139 (k 8 16 0x86a7e849fcd32dcc926e95c44162fb4344d5131396aae0be2987f41a5647a255e4b51b4fd3188ca423e5aab896aae5ebeca7c4caf96e8f5895f47058cb55715aaf2f5f64b4af86a133d0b14184fd62839b91f3314fa3ab29a94f304adbe44793efb17b94c4e5a4a54725afb3e509b99593247e44d7b0fd4b46cfb426ae1f7472133d4cd7a27afb1f67b5794f27d4b46e22a711a8c8ad2dc5ba329abec9fc34c3a7f13968fb44eae13efb44d7a848c946622e313f9ba5a4e5218c9391599fa37294c42e90246a6b2d273190b99aa63217da665b898cb429d1a3faacd34662209725557372563db4d1984b64559a623535262234b7589aa60cb43fadeaf94f9fd5c53cba1c91a5b88329d9229d8256abc50d6d3f9a646a6a98b65f61c6c934e2234c8586a1315) (br 151 (k 8 18 0x12d4a45457394b25354dc9a956a1c745d947546722765ea64838dc6471889d1c914756251cab9999e1565adf458d135165a3495b9d95ec916f96a66a4a2747566860a764b8c9dccccf1c667d66be2bd3b475294cc5a992e32eccf8c857a9d3309656b3da70d192698c92b4b1645613065a13fafa86c9464d39d9351bc20d5a6c983191625ca5c9aa32ab233550a72bd1a2ee32c989c541dc4bcd49adb48318c7124b511b267a3454576add0d3b9b89dab4bb040a62a79ea662648f2b576bd344d98c8bb2bd335a88f17b12d3b46db29ca9da7090e34ce32a89a64252b435151454e46f18e268ad44aaa52a8a728ac64d3be951464d36493144d1522a7d1152ee26b1dbc89ac6a7a2aa0cb66b05) (br 155 (br 137 (k 7 13 0x27ee333d4725288992a3869304ab4689f53ccf2393f2a864ab2a3d2d3b22cc64ed4d4a44b16a6f257112767da57473fd4425ca713ea3c6d3f71853a256553db24fd4d4c57641497678a6cb6533513e9f9b2a399f43088a3765678bd305516c98b2668e17a5aa7ccf7197755e5319) (k 8 18 0x29c2ed1eb794b2ae9e34d9e5acbb9fc443663233d3f88c1453d3f33e2227ea5c44d557d054a65a516930d2de465769cc245eaae6ca762b699d656b12c599bcc90de25a360a0cfa3ab699d7e1a33cb17ca2214e29cee59ab6cf4f533111478eebb09f264bd7ca2284b8cd98c860a7d912d53b0b55d92f093e5119a93351c5687758b3cd969c6c29a67d4484a76d34d622426422dcd34463a57539446368c84d63699a7b5f4644bb3cb18293b2229dac469a32cf86cac5e93d2f51b4ee4a95a5a7c98f57c5ec26420e39aa7a69c6e3a2dc8d0d99ac6d5182a52fb)) (br 159 (br 137 (k 7 12 0xfb205471c6c90b96ca8e25dc61b51d5d90525d9f350d6325c6a38af6c9626798c678e316abb33e6a7128e2ec972ad473ec88ad66a7f1257d8b15a9351f4e32ed9282d440d68d18c7f8a87f1324a9c5762a69acb4fb6c99f43) (k 8 19 0xab88a134306b2ee1a8e9f28aa12e31414edc6a3a7a998d3678a8d654f4cccf888cf9890d506521f4b95164a90867c463a4ec6993164c462a1c6772bd1136420caf5899e6cb4c22966438d61acab21da67f1c42bcd95ba228d2b298a3b5f8285b8e30550e132b05a99286cad67afa6a4ad5b20da71b1591734f424468c98be7faf8a33549f2b4b9699319acee2a11a9ac560a1b298a52a7a34429b25ecd46cb4e36fb)) (k 8 18 0x8dc4d2b1cd394ccf9016e5b3b56d2b13596a574b46e2699a3417b35a58b62363622e664cd192353595c1458933869f2d3111425c629c4b54986d6c16c851dca75951986919889a74f2329aa2284a9ee38d8a7aacd3a192d57cb559d4b34c34e9e71c6e765154f4ec96a3698a76a7c449d8972acd388c54364bd8c91523c6b6996b09958af91ecfaeeb7c545256f2e62b4f5150917f479394aebe454f929329a7c6d4322aa2a4a0ad4f62a7ccc52b496be17edea795f58d255be133b7d8a8b24ab29efb19253d567dcd49a9357d9fc2088f33d3253cae11a6496d8b4ad5e05b4696a5594eaf23e961c653abeaf190972ae32649f6b7d0e2747))))))
  · exact (br 91
(br 134 (k 6 10 0x21e8ba4690cf448ca125d635120e919833316282a1e59a466092f292463992e9315958a5245c994953b64ada324d343cb327d07a7a1315) (br 135 (k 8 13 0x1a47728498a0a94b2c2ce760f27722c9f20a2ea5d9632ca35781e92e8b28d7a9d1667c92e41e6623a7cb2cb323c99c1e2a12ecb1dc832ce529306d4749d50845d24ee2cd370cafb41e762752641d5e1a55ab110e8393b32caf0fa40af4de14c499dd0623a7cc54ca0bb1d2f4813cb149f8419ad4b22d2e608459b53f4569e4dcc13b8458d683a1884e0d6f12148d16934ec1f63a90a2b5b4ce0e4a42752736a2a4bc75056583ac74692c484c1566d9) (k 8 15 0x1c665c5d1d19698a765684fabd3b32e4e38c8a98acb16262ab6af2f62efb09398a2e6294108bb788645eb6d924c49d23509277d92ee33163a13e57b8c934cc919429997ad990845ac4994d42c55ec0a924ce76fb27a4eb262b0719d254da4acdb839668a85b32c9f24c8f0be4793ea117a2549d264bd509bc47942799193726f2b1c6499b28ab2c8b1c657e5645c8d2e1c65893aa12bccb2f5f62047d2b47526493097254be1f95eb169c244ee0e0fa4cd6d6f1333d2c67e4de664e4fb4cd3f918a3c8d334f5318493d2c41cc973067e83c76560f999a75472c4378b7c1d3f3ea8e99a4684b664e2753d2b44ae7e9c9f693c765214f2ba3a58ab72b4cc4ee5698a6a99c1c4c4adb289d2b5627cd1c3e4a64c52b2723a7db062b05)))
(br 98
(br 90 (k 5 8 0x4cc4c24c609a49994c3d0722691a361d49994a4a4ebe44c95f09) (br 105 (k 6 8 0x1a427526f91d424d4e4392a8121e84a2a4251583a6432a821a4af1e832c75295549a1453d0f465368a7264bab1) (k 8 17 0x273094549fa5e47c4c4c97a5888127cf9264b124a9eaf6aa48c9f1024c8f95e9bc2c63a5e93a150db1be92c092920e761f17a439321dd6114ce3418cc608e3182533653b418a44c966126e314c774191e8227c99262bd2c47a2048729a9b8e251b6c992f428caf132bd71ac22f4933ba0ca22f438982931269f093298ae7186750cee832d93b2f5490d94ed4998962b08d9a0c748ec244c9631532c3c04d499d4499a48111d4254653af61e7908126440af4b109f29d025e932588a44a98233a0840962429325392b412395d0549d2f6aa133412f56110a43ac4c11e8b10cb4fa04bd29c5ea644ca44a22bc9d2446c95e5eb8d2b418bd2c455e0e9196699c751513aa2a6aa0be4ca146bd25491204a72ccf2fb)))
(br 105
(br 88 (k 8 17 0x45c53c1d271264393b22ca321cbf4f0a78aa123ecf929e2e12d2b83917a3abc1750d9ba9e12c6b46d5b24d4e05f4f146652b5f69191d48e0f0f10e419225388710aa750885284774b85d4746527526bf087a96a2a1a8ec953345d095f893a7a6e22c9720d29264912bc7ca1a5562a4ba14ad1d54e1ac5320e561b6a5ab695e053383cbc4c84c9ec3d8c6831dd47578accacfb438fb2652e20c87244ad12343902a11423ba5d7f3f) (k 8 15 0xc90fb7c8da8a8f620a94a8e8aabc98ae2a0a14438f9484d2a1266a38ef3b64a74192409b51d1f51e458455f6a18ee95a0eaf4ec87a0acb2153a992623e65e3e6e229f233e52b12755e96959170799899b2cbf55d4f4ac99c1eb641d09436a2485174268e1f29d13a16cf49894232a0a3492a7d08f5090290a631d4362a05f4f1ac8350c25d3a3a96abf1dd2b94a4c4291e579422bc9e8da8522a770ee42c1c974c92124e75264af4ec839dd924550d14509df33d4c4971dd0749a9c8ea0a29ca1408ea257050d2428eb1d5353d0a78392e919749d4993724d0ed9))
(br 147
(br 42
(br 94 (k 4 6 0x20a90a9c84ac42b4a72be42e314ed9) (br 86 (k 2 3 0xa7364b1) (br 158 (br 88 (k 2 2 0x51505) (br 109 (k 2 3 0xbb2bca7) (k 6 19 0xa0b8c8aa12bb29c3e60a3a96a10a389223e8ea4093290a4b0f46d1741d093e4ba41482a155516834c15293e49a93))) (k 6 14 0x2c4c920a7c932649f492a6284822ad4fb3253594849ca60a494951687a36e2a588c926d741dc7523d423292e2ea0a284af648a12ec8329c3d175b6415292c4f91f28292e58975274d))))
(br 49 (k 8 14 0x109131848d94ce0e22aa189c8c84a26792121c72383a2a89a5c25e7aa8a66849f28da27371099e884cf596538b129d33a789da9cd92c4bb29e98c5453d163d9773383898c54b113a574fa5699729366261b2a72c4bb14453ca5339bc1429d32438b3a791e38d7a0a1b88d25f13d4f23d620ad6c9628a9ac6caeca74fbec15ee34cd325d8bb4394e4250549857ca53d4fad47c8ae4151341ee2525731dc3bd3c931f63d93c8f2bca617d3f23caf34894c4e8ac9) (br 28 (k 8 18 0x18121e8da2b2944dc65d94e9912e2ae972bcca828978d24ac744d50ac45d95e5894ec90a1719b2bd1629496f285b25d94e5aa7c829925096a25ca11f2b5226c9227053e881a68b51949748d052e90f20ca12525dc163a38cd95ea4c5aa0a1d449a0a649337d0a26496a4c60b9d3e875c686c9c6c0a7e5d9f4852d6da1324f9f4b5196ba1053252e2495e429f4751945a414652d475268649f4651d4b12e8b5a689729cb532465a64da13e6d9623d1623a9326513258c144c93eb52853a0ca50c85314157a71) (br 21 (k 8 17 0x1093e4415354c521494f945d0953cf42149f5387d4c54319259d3c7713487a368b9f33d5351d49ca45bd2f588d62c49f36cc93054e20a7d5351d32527150ba918831ed0729d3e29c856d97a25ca149b642d4a11bd16418b55796657c1f0fc4f1966dc3c41a76af4983d9f6589930f4fd2ee314e418cb41d26b5ccca785e3792622c458de931ed3ebb03d0617ca844a5263094f05176c93e82d9167d3a90525cca5a8c912e6496b3d0c93e9093296b5d268d912587a0e8da0a84cf4324fa5896b5d2e82c4ca4d174b5a689f2466d8bab132465a64da19657a64b107cc4ccb2ce0a4b942934e87da2e89c84f91626cc157a71) (br 14 (k 8 17 0x9f2f4829b2455054a533162d98e87d2d42c5f29f976ba1969a5689f14e990ba4c9f24163a933273a531324f91d5359d1345d499a4539b28a882a9dbf6ae522873b32ede43d1348dc699cbc828ad25dc6998b3264ad5d8bd539b34516f589264556f5d8bb999b2950b52bd264fb044f84fb1a7d0f44d1b432ccac2a4a36d34589329d09d415f2a98bb24ca74fe74a6534bd25282e74d222b2321e91a5c792528ab24b50b19ea2698c165e2630f3e45ec851b41d05a298271) (br 7 (k 8 17 0xbaaf20c974cb8c4c8f6bb0a13ecaf4c8f6a73649791e6485b2ecbab117653b6c296fb32d1336d7653a7c8287d1d47c966459e8f9264c9be869264b1ae8c9264b11689538d454a69a1e44ba3684d05058e8b525ca08ca5a8f30f123052ea4c588936c9c6bd10a5a8993246ca2b051b3ad22a9e8c971e74fa1f28adf71a20a649f4852d6da192454d91860a7d2d465ae8648914c9f4489d4651682ee7ac936c9f2c4829624296b5d268d920e8da0a84cf4b10f9304fa5896b5d2e875174b5a684b942b127c57a64da05d8287994a4c34b6c94a4a8a8af7ca0a991f68287550ac53a227213e4999626cc157a71) (br 56 (br 94 (k 4 7 0x999f68ba272121f2514e589b305) (k 8 19 0x1051d4852d43aa0a9a875226489f29f07a28a0a48a64c9be8d9d69154f464b8f3a7d115bee344d505324fa4296b6d09aa0469264c9414fa5a8cb5d053c14813e4c915e48a64fa214913a8ca2d1923e4c92c458a1450992752d67a20a649f4b1212652d6ba4d20a6c87c96292c3d074e51b415099e9053ecc92c4b5ae9742ecb11d49a2e96b4d13e2e297a2f4d4f545588b129d3227b2929b15649b40bb053e53e133364d30520a750f329498aec2489a367dca525454f9283054c92343cfb28449c15629d)) (k 8 18 0x4a4d945494c748e9344a63a6d13358a2a94d348aa0aad2f43645aca51522a3d117949f289a0e3262a6da687187aa6ca533364b12124dae905162499b6e34cd292931522ac18e8d9568264c93e47a55e3a34e741f5266db067a5c4694f57ba5035aded92eca74f8e32eca74c92336d620859ec15094555d0ca2690a4ac742d5055045e1e5232848a284b6496c67d4990545592414a7364e35ee24a29824f50971826a12aab8d26415624f5763eca14144b9433d6c87ddf449962a15547daaa98c14c98a89920ab1326676d1c65d94e2eca73653e265b622705555412da42c8d4d20aaaa824ba465d475264cd3d4a51522a8ba526d648e35ecd44a53d4c61e29a98c3e4a7c95d1346d534bd898e32ec754e5312c4d9838a69b4329427d2b62a26571534b12f61351))))))))
(br 74
(k 0 0 0x0)
(br 154
(br 42 (k 6 12 0x1053a8a0a0a753e875168ba930faa0a46a685a2ea04505053e85a36a644896a4b8fa36b244cab499a0a6c88da26a736612bd) (br 35 (k 7 16 0x1164292ee31ac4c92ebb29cd91ec53a042eca74cb6c89913839138ba4ca68da8bb24415c6415b2bd2120e44d54484cf4611d52929cbb2467da0b153e8752d69a29cd936c932e8c922a992ecd9368e33657a71) (br 28 (k 6 15 0x2d4545422896a649f54d1326c9b45d20abd05a8eaa132caf0da56a64db325c6142992b4db325762649f5390529d7a6c8b520a849f54d10a4c9751d2f52663) (br 21 (k 7 15 0x9f08b1ecbf20d3e5992ee313ea795e5551397a2ea727ea7a5e83aec3a9025eb642be0e8991341e9e8ba4c98a121026d9924cb8d2910aa7226bb14282c54fa2ec75204b5a693d2e89f32499364da4957a71) (br 14 (k 6 14 0x14e5d8c23aa2a7d19430a2b6d2133d1099e934459223a8ba3cd344c9b26d14e6caf42d4af2ccad2149925dc62649f2f54e21c82a64c95d88ac1d0546d1320aa0d1d17498bd24db263) (k 8 17 0x1092a29e8c21844f3a9051d53d948972154e44d075d840932a14162a7d049a14a7252bb185153e87d3a869328b45d864a45392ecea408f25ad347194e5d8b5aea9a9e97484a52204998a91341d766c9b448e0a44e4abd1326d9921421f51643a7cb52bcb32b4aea2a42a644fa5dc60ea5a8eec92649f20e82af54e212e34a51522e84cf4414c93e96a42db4414c93e90a5ad74305153e8b43a96b4d2268ba0e5d47483a8e4baf5262d484a5282a2a839f43e8b54d1f24b9f71d12e53974839b4ad5d8754148120abd24db26321238c3aa7c61192bb10aa72823c992933e8b5a689f264932e899364da4147524cd94957a3249f15e5688322c8710c4d4f92ee307d2d5924c84f25d7a4fa9c2b5324f992bb13e5eb64899874553383a4cc60f))))))
(br 161 (br 42 (k 6 15 0x4554142542489326d0f45d1f42ed7484a2a94cf464c34bd0bb38caf29d323e529498a15886d0f45d1f55d4359244d7a63) (br 35 (k 7 14 0x6c8ba49a7c4f20e9ba7e7309fc5d334dd07bb97c8ba0f6317e5a9f74f11583a5f3b2bc6c94f1312e36cb1325292690a5a848994b5574ba22a7ca8294a045d10642942db32499368f9325293e88ab24b14a61a3ed2141d133657a71) (br 28 (k 7 17 0x1941514565506128aa1ab11d43062aa0a4298be44ccbb48525a0a65292d4949318ab249291390af45161a8e9f62429fc760e51e2620c7ca0ebf1b6fb22698b262a4dc5ec8c3ed625eacb691f7412d61263) (br 21 (k 7 14 0x4debec7afe4f9339f8652665f7713397a7e7325e9996a64a2e839f74f20e97af73b2bc57c4c21e2774d91c251313a9ec550d58887a4aa7d0532455137c931515139490f4c49cced4544d9243cf94ed0744d7a71) (br 14 (k 6 12 0x27c285f293126b11f294a649790f9d92e89a62a2b2487a26909f2bd2429994736e6e4bd3f53c5f91915435095f84fd3e4c97b2351c6f36df63e56a41c7dc5d131a55b5159263) (k 8 19 0x4e5332bc5dd574747351d4f7da764753b97c542b69ece53f8ea661b29ec755151533908c98ac1c8aa724ce9e9da8a48e3b0d02fc8d554dd424b8368f6b1204bd5f86f55d7f2fd4f4fd477d96b0927e3255f131130a15569a48c75b6aba9e923a0923b2c240da1ee0475195515269a9ec544bc356243495a9699a4292d048ba8a89d95154c9215253d5154149432a83317c90d515139490d4c4f9276a2ca4a6aba9ea1b1564898a2e89c853914f879f29da27255e9c44754f7da6628ea7bed3b4cd2f8a84f54f9ca7f1d45d3348464c560e27f234bd174ce1a14248ac4752649ea66bd8492f4fe2611349be4db09f91a8e2e8a149ac44a4de1f4ba6d926991265fa1e4550f9da62a2a26c913b53e1e7ca0e89af4e20f)))))) (k 7 16 0x21a21298a4a652128aa85911430da69154ad0dbe850a745117428c36cab10972d61a978579963ac262e25f814ee1e1429ec253b90a4b4121a554a2436822656b291153291528a82f925289a729294d8ab24989f24952189a72bd))))))))
  · exact (br 87
(br 147
(br 149
(k 8 15 0x10650c6498962629264499ed32d4459322c5422753151ccf4cd922cd6a0d299a0c8f32c53698b323d318cc44a09669a8ac8d2409934d4d62a908a49062691f158e8b3455318c991255258bbec1625aa0c99bed2a33d5a2551e59899a3cfb2cc6c962999314d62a83c89154cc418f659b64418f6b116693bf9152cd311fcb5305970511e22333547224cd2a2c48fa487f60d974cccbb0699daefe306589fc2f2de7e08b425079122290a2a99a554967c1c719663251941736324b5415192394d38d5345d4733e9622c7732d3fb9887324cf54cb145d0713)
(br 125
(br 153 (k 7 12 0x2dea1ac2c5de49ae4c9a90482a9a8e8bdaca6a27593ad18b5be9a828bd8e99b52d0f9da6bc303fac4bdaca6a5b919525928f084e6d43a6905266b2535599d90730531a0a6b55098d754d4771ece9b29d94d4869329) (br 113 (k 6 8 0x2d4ad21c6c95a8ea64832328ea7e11e8383af4564894c6128e9314b51d20e0eb114b4a55523d06b7) (br 83 (k 6 12 0x116f9504b30fe7b2667a2349d8ab246c8831e95f45c3f3f8916092ab108d45932379633db6c1bcb59e98a235b2bd) (k 8 17 0x4f97ad927444ac44f97ac50bd6c93a6292558d442cd2abfa2665ca465cf427652274c18a91320c4d23c699123d90647ca53d5888d504b114c69a1c9f23c479ec832cdb22dc9d2f49f6287b0b64fb6cb30d89d11eb108b16d3ec54f45f8313e9e88323db21068f3056204f34d06204e62dd169f6284fa0cdb2cd3a0536c962629cccb15a7b2cc1f2b72f58a58a2cae27c730e65895c362746096f151063d91e6092ab10cb5b8f64e97ac521dbc0f6899168f20c8947495588b7304c922682a3a9eac6520de569029f196b76288d14d05204cb1ec4a4536093a3db6c6d8f6b120e996c85b93e8336c9db06a19ec258f66d9965b2cc5bd579db06afa9ea1aaa9491e50e268b09eced55526dec5a261624fdacc962e9e474c9a19ce2a7f))))
(br 101
(k 6 12 0x45499a34a10812449546942a71fc235194153f2cd3a4553f224b3508aa94296a0b152cd32d909d1fc8759a7e7194eb513115c9f224b3879a65ab1427e1e8294ec1)
(br 109
(k 6 10 0x13358c3d8ec649425a94ca7e2c3185f18ca6d352c2561e8c9425ab8c16aa7889a7431425a99b6499b70e321be0a17a6ca24a796aad1827ca861f13)
(br 61 (k 8 14 0xb510fbd9059da964d21e41a0a6496b552e61274b41a7729082a137b378a76ad833b90f57d634eececb8a71dc43d05499ab67a589ed9d972124d18f1652d3b21e84dcefeb32f621e84a3a88dec539174b59a3c3795321f335cef614e31a0d8b16cb3106c59670f22b734fe762baa0cf453b0715132a0b3c5e545aa8c647ccd3fa5c1c88a3a8ca2e8aa763064cc3d4e23a8ca2aa74e4ee43d15598a596aaea8299d544596a99934634fe0e23aac90719504bda770f34e1343) (br 157 (k 7 13 0x1bd8b68c3e4c14549667a0c828ef7320a8b0d5a5915505091414248b53adb1952525b9acc2cc3b6c98a5459e5756b23244a9d098a8bfa92830c6b5e8c49e2c87ace7a2ce3b141d6b2fa362cd1b164b99c1c21eb9a2e0e43d6629c5f1dda62dd0c2f499304a18ca5a232f94256ae3) (br 45 (k 7 15 0x1428c96ae3314cf1f238d6667ca4cb90559906a18c5365512ce264be0e2dcbd2b4b11625ba0c58cb458a848ca0eb5718b320d4341c4a61e9696ae3c189f24c8b142e3116b30fa92916836784a9328c9425ab8c37912319163baccae2848f24c531dcb311146a5a5096ae3a3d2c1fe2a629622b9266790731eafacc41566cf0775995e9644e8f6b) (br 181 (k 7 15 0x11153a4a9ed9d4f1bb14d73878a7a7a7f070c994afe678c7a9ea760c414a18995d3333e965cc95495131dcde5fc4352c83a86cf5bd06495135bfae296b3c1c8391f4f50f3624c83a9ccf03b14e0e92a87330a789ca61e29e9e99ea72cebe8b) (br 189 (k 7 12 0x2cc27ab359e328ea2ea726707286126a755453c8353a0e63212839668f9ea262236729247d3c1bee641a1e162a7a5c4d43948a4a230722294d0e6617a4c95a58c3c65162831065e93319284599f28ca1283ad5c68b) (br 205 (k 5 10 0x50ca5d3c87a32509067c96a84b8c1dcde8786327b55606970720e8f) (br 213 (k 7 16 0xb321e8ea2a88b8c20c7323d269fc1c71966b9a0e51166839a639b555945c2249fb99055ccde5cd052d488a249f45e1e4cd3d4c5294449ea23194745e49f87c54f92aaa0b0247c1c479670545c499a77194e8bc4e9638c71d2ebe8b) (k 8 17 0x1154141270f4454f670c933d6614d263985aa4ca717cb347d3c6c98a8aa7a504996784bd1eaaa0d8b99a7f070b12f4998791a8c8a7265269690f41d6ae30c524d1533ce3b98a9acc5f38c8318d13378811bcc92dd054449ea674145e1e5cc8f38c9ee0d63af93d4a49491f1125267a672114f87a5b1d1b362f02c7ae688c6429f2923e1f1545c4791171be4a99514f533aa8c64f70229d1f0714e47966a7c14499515388ae3da771c4e9604d44d663b8be6f2828bc3c11b153154e4999e284b5719532dd059488fc18e399d2f968b16a968a72d53383883a9ccf51ee6356ce2cd0723c73a7a2e1f282a228baef0f29ea9aee82a2f7329e5991171d7c2c48d2f54e2cd9e50e662648d4b4a12d5c74b4597358d3344c59a0e898b392d4e2b959444b771a66a3d2c77bb))))))))))))
(br 139
(br 137 (k 7 15 0xa6a0f394c6a29acb51914d41d310ab2790b5b96837903394d5437db142367250939559f6d90c18cd1c50d026ca8e4d4d0d455b26aa8d34629b30796d2c3ed8aa38fb6ccfc24b193ec9fa632d6c8add44f994c846c98a9f96309) (br 132 (k 7 15 0x464d343d3f28e43d216c92134d4e233314752f43c8ecfd21308d951ca725e959847a55c9f810735a9561075b41e324ad4f32ca769dbc55a1e5453d98a9a9f8c53660f5d13383955466629fce4569424ac3dc1cbf32ca7699334e531aa91715) (br 142 (k 6 12 0x93232a1afc8f29c465b2449330bcb723d8a53b2cb2a5b4f1a614f4b5f92b56c98a56d99693da09398cc1c56d7e5399683be48a94e4b52b4a53d5893d26aa0cb49e94f0f13d4094eaece58a5ebed0d) (br 172 (k 6 11 0x1813647ddbd5d2535721b391f34b09334c65a9e965b4d331535b7aaf150c52de5a9acfc92c3c5698264a6a3e5114a525aeb6e43d575453fc984eac45113a56982814a45bb25654d62a3e47cbee7331) (br 177 (k 5 15 0x10d1b6a72729fa3c56e529abed070ae90b5b53d8b2ad6b36d7ea18732151e162d94a5f688a0f31) (br 182 (k 6 14 0x55a1e99afccb50d1544455ad645c1c594ad4d62a6cbec41ccb43cfb504c5445194365a364f94351150ca7222cb92915505254466a4365f4f) (br 187 (k 6 15 0x52d575bc2b67d99751464c534e96314d9bd95d456af2d21aae9b33927a929270f1967dcfc50ed61ff1e43d263eca7648d33ed396d92b32e2331) (k 8 17 0xf919692c550f22a7c88aa6b5b1f29ab2c957da1a29e0e1ab1543f2a7d0c57d97e8389abed074acbf21a8aef6b6d188cbed2a0c194bed193e511659a4d2a0e518f9a596f21483d2c9e18d291274b1f76f8a9435952d8792532e7e91097c3ebaa8aae24aad9975d9f8cb25653ab665d7666286b595b9fd747ca335155c56ccbaecccc24cc9e14fada86b5a8f0f4cd3f3995b51cadae6b5a8697a8f0f55f6e90856eba39cfd6955d5125683ccf2632d43286539970f14f072524f48d64a6afb8a90722a6cbee733127e46511455433421a96f25879152fca78688ac95f23645bc5794a5acb0b7546528aa335b7d92f838bf20d4329c53b2c5893a5753d535926c8b15ebec2dd47589964fd3962a52f928665a571112a53c1e6381))))))))
(br 131
(br 137
(k 7 14 0x19287d3c9921f092d438e9e284c9ad95b544d938d324d46f2850f8496a33cc538c4196a64a1f5bbd86c98ab9ceed65b19e4f8719bc679c73ba787196d325a94f4b18b4ec499c653b4e4fd2d1a1fd4b38cd929cb15095146535828b338c49a9e1e24c9aa9e96a5ee32c56a8b16a62cac649624a8670de97876930813ea135b1fd8aab)
(br 157 (br 138 (br 159 (k 3 4 0x7dd6c5bccc5b932e3) (br 165 (k 5 9 0x11943d2f1265ae9e3259e87a5f6d2547da664c6aa61567b5dfc2da8d98a728eaa233e6b49) (k 7 19 0x66cfb2fc67a9e5fa5e192991bc832fd0929d2b1ec53bece638d9733ca7e184994e8d285053ed17871924d6324657e67a5fab1f620c4aab65b70dabc3e7c6a9328298720ca7648a74257e7de4c678cf56d0d96a32315438e8c3b26a756e5f0f0628ec4b22cc62fd0fcb9311924cc64b7316aa43ed733))) (k 7 17 0x1050cf38e5a2de670d4253503b56c832fcfb70d9718c3165a84a8b8139899ab6bd4d499b25059c97964d3901d9167dd5597c98829cccce342897dcd5765c5059e2aea7d5597999c76d28a16e98a8b5599dfc95a5c64538a72327f6c965678b1a7f79718a14650f2fc58d6b71beeb652d454267b1d1f686cac296aecb52ba892d425c65754b65d6b4fe6711)) (br 142 (k 7 15 0x58b4d7b4d4c512aad94e4ac219c653bec6e162fb2acbf34d2d268fb22aada7aab2fcd3506d61ecbf31d0cb58c688a8a2d9413ee574b095b58c653d3c53c53a9f4b9e93d5954f9895d53c85286adc565b0f09ad6cab4aebaa791943e132f0c5274d953cfa1674917c954ca1229695b668221e8296dc73f) (br 132 (k 6 12 0x55afa1564c94335535f64c6ab151319a97aa0ab25ed5b2ae5f190d933e5634e6299c441cd9362c8b2ae5e8ca670f1f634d192847ddbcc24fc5f9f655dbce721) (br 167 (k 6 16 0x99a7e9e98aa1aa29c8c5a9953315439887d9573f50e6b153e452e5a8aa6a9f94b4fe664cd57111568ac341174b56c51becab998a7a1c642674b8c8b6296b9c64d3ad9561162dd2d5b2ae2b2f) (k 8 18 0x2869aa969cc855d4349fa66c9abb110c7a3c6355666a1c64222b5ccd5654d41535437d899d4d35446f634cb74551948543a588ad0d4b87935445419f94197897c552195cc4b7aa6aba563ed2b1167da5f311f695ad77f0a1a5e4dd691eb5e8ce223d6b23290a2a97cc52a22cfb5390f436b78b14390a1a88a3222ca73ec95d0663811435464282a1a8ca224cd6528319133a9c55114aca08fa7dc3d2f98ddc4fe4286a2213aaaccd578c95d50455c452d4e51548450696b9c3c88a434321ea0cfd2f98db496a5e287191172f4851198d8c466669fa869aa7297a5620a29e6a97c55413e41ecab9991653c4458e66a1a5f1998a1b59))))))
(br 135
(br 138
(br 137 (k 7 15 0xb132436d4d5699247af24b53151d2f496da193294752fd987d245315e498a5f6dd28c95e4a6a8e92db72e324c1182bcd47128d1961265b23b791051a262896154f38d0c94a8692a62979539687cab6bb190cf2ad4717498a0652305318e841195624bdf2c5) (k 8 19 0x4f57356c8ca5f4318aa1aa28c9195465292d3ca19f64969f9f0fb96a7a9295b32c8c911a1a4677a9051a672d48a3290a4a97e2c469f2409326aa0ac59f4969a662aa2a1a322149f34e525447d9292d4850d243434bd199de5425aaeae32954e92a3a8638e7e8ca7a4464a2f2c2a23434f50d2932925b1921a9ea332114e65ab72f9de0456d337d97e24a8cb2cbf2b6a5a929fb069e8c999bece3a7ddca1a7e9ea3252e4a4449ea1a7dcb496c65214be776d13d4352950d254bda64b46490d569833b8c8fb32d6f5913a119aeb1a8d11652b284eac6b2235954b436ac49d2b622275774bc9da5e88a344ea5b654a592274c92c5aa544d32de0b31182588bf2368652d4f4fc9da529fa5b492c3433ed3d628a72fc58beda63ec8f32d6f1d))
(br 66
(k 8 16 0x2324f58a69ca424ca7609123ed667c882b04b33e76e2cebb2d1672515517e65b4caac6420d465288a86464fb1f7b75756b50d11968cb56d7350e5e29ccf4a6433b060966a7274e38c9195465297a4aa1d64324ad4e8bd53905445624b5254458a50d5b2cd9e18264c6525484b2c4505da8a733cb16a91151d0556ccb3edc62b45899256b4cae95b1927ac594cc4468935f47d8fd5d127311569dc44609f281628b33049d26440982bd284d58c8a1314cf69c7438c63a884eca4e38ca866786f2049351d8b13)
(br 165
(br 30 (k 7 11 0x435134bca0a22bcc948e8bd538f92cd3a2cd1367898af4a12d5c636d47445b31925e4764a277971354528e719b28f25f818cd7c4cd5b98a7a97d0c5597a4c525b5afa46525a393351ccf88b148e9b2609624e99eb7) (br 48 (k 7 15 0x15b3052f125415294851198929899254c69e8ea342b53b53d1b5f226a7a624754f44d1a44ce3430c92b6a8a7aa7364e35991d4491d50ce34ed13678c96093d5b51d33df2306631917d5064a9e88907c3914d3d8e9334ed1d889118cb143ee629f9f26099eb7) (br 12 (k 7 13 0xa7b8c88b64cf25289a4aac82da366297d448ea5f5f13d498fb2cdb27191367c6498a7a97d0c1f5264c525b593188a8ec51626c92667adc444ad285c66c99e28498a5e8d18ea21133133cf98c91d44d4fa18b1364896296e73) (k 8 16 0x98b8ccf222a7b6453e524fe2692ab22366297d44197314ed4f46d7ca98a9ca5475387b2cdb22cd317195b38d1367c64a7adaa2a7629e5999f294fe26889792ce325ad4153cb3989310faa9a24cf2ce4a4765ec5222869419089ea0d6d92a5f432b6a39b24999eb71c6415116c99e4ed2f5645895b312b69798ea223a890a74857a56993313e4cf8c9312b76d1a4834fccfa18389554eccb526624c547889248ce044691d235123e4e36912998d44d9628cb33d6e730cf4698a5b8599931957c4491b5117a7116267d0cc52dcaa23a5ec648c8c743314b71888d1c4892b4a125432d4e5a9f6912dc920c57d924b751931089989f267c64631b25892667a343da7e67d0c4a93e4991ec52dce607))))
(br 174 (k 8 14 0xb6a34b69c498a3b192dcc511a8c96e62da47196262e0433cc597a329293d98c2416d5b534be232cb3d99e59b649da8a8ea32bb91d4a47b9f93b50d136792947519315661626aca511475f22fcad252e312fc189525967410bd2b4a391111a799494a825e9f288d5519989841ecb36c9319e8b7948992854e44d9e4c5c6628691ed624744e9c662cfc89b3c94a3a62acc88a3af915a4468232865c8911aaa333130864949c65896e628e32c4b7316d24f4b12dcc5c08e33161233c7b2cdb219f254f4f9465290b794a233b2531d16227a815acb7628b35697b31308ac2058a23424d1a81354c918a5b8d240ac434ab49598840b1462a9c937c8a711e933d8a71b6e344d9e73) (br 192 (br 30 (k 7 12 0x18a7116eb1444a114e629c667cb453a52719622c58a5b8c49e9127191a5898a5bda4678b79faeb090b162a325b8c52de5a2de12a28944c4da4c5123d99ed90bf98a5e4c64a1f267b4cb79491d44488c9471ac3310b16999e71ca67e49529ba8c5464b74a68a61) (br 21 (k 7 13 0xcf1ec314ad448c59f99e24df23d9544fcf91eccf4687b4fccfa187b3e4cf8c8712058a250f667926949c6588b12258a3115a7c8f6b52dc94a4a595050a591555199894153d3b4449ec75311a7292de7e4a51dba9194ed2f4743e633292de8a54c89a6259a32d916698a7f3d166cf16a8cb8d292de4261) (br 12 (k 7 12 0x9929c65a24f933c7b23a978f6679f21f4ad256625347b29e6acc4f933e5a1f72d4bd2536b31b4f3c496a28c8a73ed8a5ba8c4951d4bccf698f933e321c5116292f496f65b867b4cc52de7f93212a0a52929199898225f3b50d4744d4f0fa36daa49a873125e41662c1b195f50cc52dcafa866296e431f7ab0cf69abe6296f9323ac19f844aee9fa6259b653d226cf232e34a64261) (k 8 18 0x314cf38c588e250d4467a5271c846296e17a892647d2b4a1a88679c7191c467a34b74a642250a1448a73d99ed90f63259e949c6588896296e311056991a508c51892f53d534ed8351ed24656d31543a289dcf65a104b1444a1a896e252d32d24a68b19314b7c991150d194951dba846d4519314b7519b45347b4fcf95d6a290ad423a82a237b63d6752662899314765e53d319294f51d5314e659f6d32de5229e8ea8288c946aac3310d52fcb16999e71ca67e27b2523329ba882c2486a9b29445252aa8ccc6a21f67121b19314b7131388c98c98a5b9cc8c96e6296c8e90d8c96f931063795664a2e8a112989668cb648ccf46988ba1a26cf2628cb8d292de4261)))) (k 6 12 0x25ee3364cf24a94a762fd56495337d996c51615151144aee28abd354952b4c99884ca9cc524df267c6494a6292a8e33e7e97b4cb7))))))
(br 151 (br 137 (k 7 14 0x1328aa7e32c659169296f0e316e6284de418419cd5d4e56b2d08d2cd63238c3c553966cb64545ece52d66cde5a85b4ac8b41c64127519d9964d6570511608e41a2d4e5a93f5152d5ce4ac914fada7e24d06658eeab) (k 8 17 0x34c9996667a631915b4cd3daf92d4e5338c8a732da64855da1861f0233ebb2d1674b25339a791950eb214ec1274b18e87f1c4d351e8b0d14f8c8a12c4691f5a62733bb68c96256d50cd358469ac6b22671927665a9655d3c57d35a7cad1d19632d4f3182c54456e622a3bcee9ea1966659432cccb4e4419962f4c55f9425a8cb69a0a4dd68a72434d24331021afd1a50956ab856b54a18ca0b1523269a2441b3c5a97e8289ab3c0862afc998db8ca34a12d43d9966db4c98a9a90d0434e5699997054785894256c54c54cd414167f0914f0cba7ccd1d485318c9674ccaacf4ab91e998a732e334f1226494f23d62628b1316b3254762af9)) (br 163 (br 137 (k 7 15 0xb198c4338c9085a5574853946e1d632d632455395a5925accb30e9fcae0a5b0ee2992624cb31d90530f195ccb6416d6415966f16a3266a11a5ec94b529d5d8c919575052d656629974b232454d9274b124d1a3f91952d8aab) (k 8 19 0xdb5ad8b52c2628aeec76b5a96cb95622b092af46c5afc2ff762ff46c5a3c444f998a1acb17e699054459632d574f17ea5996e3044cb593574cf2ce225453557c8cabe9ac162a4955b868890ad3157e69c5471b3c5a97eb38493312d998faa8c552113d8ac26620b332e0b19495214368b2b262aca1290a722674f25653967098a8b2cad0958d5986d0c659c615f1c4c55f8bf5596a82c254595cfc22ab7a977f5f967d18a4aff161555fabe69a523ba787b12d9652c6f57c4b32dc61053b8be7196d7332c5bd554661282a1abf1255256639996524cb3daca6f24288a0a65b4e573b)) (br 159 (k 8 16 0x2ceb0a92516864b69f11276559970d2825aa2b090ab36c9d5f90d71c1433ce39d8d94ce224455994a8a988911f5459294552d319085097f6f099589ab0d8e95926692c462a2bea08d538a8662afc8ea82ab2d61268c8ea639122349154711092d533419462c4e655adc589b267b4e0b2b29a9da429aa62c0aba9ca5632496a42949254cebea89294b4f92c58a12dadab4c53266b3b1514d67759192aca529acc462c2453d594c652a6cae2a1a64cd39afaa29aa571582bec2628d6495a264e22b4d53f9435456208d64a0b154e8264bd7da0b3550d516c94329ec94152b36d9e4ad0526a5aa4b2d7192d25a7d424b522a7c93592bed8b13) (k 6 15 0x1054554b20aafa968b296db21282abea5acce30928df2d58cb6b5aaa0b32dcb69616d421125996d928282fa8c5b24c49d2e56464a1325b7131b60e73b20a8ea1288a52db2968b539c733))))))))
(br 132
(br 72
(br 138 (k 7 13 0x8f13493284328de3157e55935c88b1364c5be8b338cbf468b1314d5534a22b5432308d524fe2992a235b2268d91aa8d644513499650bec11ab13baca2c6925262249942284952c5b26ac1450902ac93265acb19) (br 147 (k 7 17 0x53b449f2542648d6c96e9d04749f3f92ab73a8a2468d288a8419e7519493688692dd3a4c91ab32324c92a48d114e93e4454ec520a408cf469354448d465054cab46c9124594e4e93ed50a799a7a4d53d629c6b50bebec932769eafa9792b0f13ed348cca2671dc893d4760a4f49d5a8499fd1ab1) (br 75 (k 7 17 0x8d3badeb2ac489046aad9b1ed2b36d1b58c444ad6268a4c21e9358d6ccb28444926659433d08d5b9464f956135666a9624a889aac7b3ed2b5686d1f4ad2563250b645097e5a95a23562e3149365115693e50850c6cdb5396ecf) (br 57 (k 8 18 0xcf4ec235624499e7194e770ef650ee539c6959074ae769315656962d914ea10b156a3a468b5284d25592b1132c5b853ced2633c93a488cab49524c9f2c48c9f6a72adb22249f29cbf1a68296e46ac4950ca5691ac515ab5888d929d4265dbc559425a8c55f8cf19f3769890b4cc52de1e4d4b734e0a32df632d1d8c849d2449cec56962d908dbe8f25aa0b11222a132edfc90a7a6856ac512364a124ca6a3b1159646364a126f11838b7678cf4ec679c6539dd652923894e9da4c559a6478debf93e67a5e87b648ea0aa10f655a5689c44cbc9edc8e92a2d4a13e8ba2dcab2851a365112855a868b122250c1d3f0b14ccb588aca628ad6c9272315a8922249b3edfa50513153d988f61f68cb653d3160e4dd054659f5d) (br 174 (k 7 12 0x11119e82d5c2651d8c913829f64661f931f68ca0a4451987a8ca4a7665a23630cf49a929da231b0fa34d0f3eccabe8d924d11469115093532250ac31d8ca0a6116624d1146895354c528911508c8ac31d2663233c7b8290718d175ad132230f13b688c6b58ab89e4c7da3282eaca4a7688c6c9e2b) (k 8 14 0x43488996651b2499977d2922cab1499b288a3429db249a230523a8291a348a256a22a13222b60a8e933191563da7626a2229d2665824e4667a0fad196d110e9ddac8f99843a26932d63c91e89c442656a689aa59b2c864444d24ccb0ab889266590f565253b4446ab2ec64f21e90907998b1314a11163d962ad2684b12635d3d3b21cb3b5850a331d174811b2508d240a3505355a216591a0a7ddddb31f74f4ee7e2849321cb32ac62ac62619f3b53c8710e25dac41ad6658dc21d269d85f4ec874cdb265b445390e5995a11ad955c4c9e2b))))))
(br 57
(br 94
(k 8 17 0x894c4ab48ca39139a8fe242a395a8909bd8d414867a972429bcc6322333d4c64e15a894c6a232e31a4e3f95a892733199a9c40a6229e8f1dcad9189b88ea12d4ab48cfb448a732cf6bb14e5f82aa6256d44bb4cc284ca56a7ab6cdca1d0488c14fe15a44db52b2563b90620b235094d1ad654c51256d449ba7295a87334694d48c414fe4c5493493b97d447daec95d1c415313fcf64eb108d2c49947836ab4d62348f3b923204fa13e87a5d3148d0625c3cd3531538fb2ac8b23cbb24c990818c8fea744b6443c6d9f8a3a648d1851128eb12323ca6aad91846916498863d94e569e46911a348eab19882b5568d23c9326512c5027ca39bcec8b36d0644937479194dd0fad905a7889c3c834146f25d4ecf)
(br 80
(br 88 (k 8 17 0xa69b44154991a2225ab44454d368ca9eaba869c44e45138e4628cda3ee2a4483b1dc871b49328282cbca0a0b5b0933baaea28d13e4b91615a29c8d1115a8124cfe06d5e4b5c0a834d4456538836502ab20c8b21e9346d0c23c9f1c4d2468751949d9b6959b55d29abea0aad4748d3f836d35254550520b8d2355d11e8aa671d4a9234165f27043cad1d495236bd8f1b77f3f9071f9175f93e4751748e1e17e4e0932ae0e19cad5f94e41e065ed321a9e92b3693d1066d1e86d17c9a5b53d1b4aa1b52b2570d24b3d5a843cacbb56895a0e7f43c3fe1d1ab7) (k 7 14 0x48c83912bb04693f37555054656ee329c4c93e49840d047d0db1d20e8aa462aa6492ada268fa27cfe751233f87fc3a328d5b94630221a2a44a353d5584fa828e9153ea64ab2554ed90b771815c9f3090512a7a8ab8d3221c5f22ae3468994482fa64811154c902b75d849d23455219a923a0a65b2ad051c6d719773d434ad4c88cb8c91aee0a8894eb5))
(br 101 (k 5 12 0x972ad156ca7e9934425556c52ecbf0993da7e4481b50d4ca9a82b8d2eb521e8a96a6898ab7) (br 108 (k 8 16 0x1d4b758a3ca32ec14483368fb1ecbb4ca9cab12e498ca23c6d2acead1224195323e9266a9a25193e4488955a344c90525e93a3446d0c1ec9746d7436a0a4bd1b6d589465d869a351955a545b9564a91222893a5656e2e91d0551283355c49aae32115691a1f114c93526268535a098515069504c298d3448cab30c44c4aaa3ca2234b451a2aaa6a6b2129a4854da094d456c21a5419898421e82416a88321c6529c8b0831e8ca990fe952dea1a2e33c924ca3562ad141144714c898a82ab28cad3447146844ab45195a8d8883da65152263ac5) (br 136 (k 8 18 0x4d1d46d0a322d622c88b28d02ad19e7903d19562890f2559122b47f24ca311241aad628d09733ca72ec196aab6a8a82ac49aa25155684b8be89ab4a7368ea0893f9563bac51a8ea6427ca32ad1a3f899ac51527ca72ee4e9519e2dcd3589122c456946e34688d2ad2ad10458c2ab23c952649f12aa328ec4e751abe8ba2932344c9ba26a4cad314d4226469aa63454555a17e699ad898eb145894741497a6afa112c529d5ab5) (br 157 (k 7 18 0x33ce30d2c54f90ead2fcbb0c54fad420c751ec871a6389c65fa053eb12248b08d3155a2dc8d58a8c1a646ac4c55a9462d576951c60cf419622fab417d5ac515ae34f916518718bead21ec55b9762b56a27ca315a58adcbb18a64a708a90ead3148b3456e5f9762ed2a2fd461e4bf539dc234bb254a7629aa0689c4f644a4a53afc43d7e4a94ed35893217e53ac56150483a4ed14856a93) (br 59 (k 6 17 0x254c534412e419a682a54a35894e5b956628f23e84b8674a8bf3449755ac41b562c52dcd54684a8dab129cb73153222aab5ec53a2cbb4ad5b49) (br 164 (k 8 19 0x62a354d1748aab53d4345a9622b532314bb4a88cb7862dbe6ea3856b8d474f5332ed153167e2ee5e678d5474b15feac2ed2a628b734cc52351e568715fe3c629aa0d6389168d14e6d255624c8b148444e8e93b456a931064a8e23c98a3e8c54c8b15054d4d5053555a311625a8e234cc54a847ac4952d5263f17e3695a3c98a468ad5a91d354d33148d4a8468dab117695162b08b23c9a290ad5264d176558f22c52a6891a3156a2c541535354148d569aa5f92b41ce32fd265b) (k 5 14 0x314d518a71a641c51338cd13151a349320aa55a3512539aa4aac43ea7ab5)))))))))
(br 52
(br 138
(k 7 14 0x545354bb72698d3559944448191a342234d0b2d461a8e95a2daa4d0e9ab191a84032a6a355a34d622dd425d8d355d7c698b6a92b8c8e2223445267122c4b6c44a1ac89d2ac8334cd9b29234e5714469b552624c51a28b221b2a4a9ab2ac48daa85693a8eacab150bec4f64ea89a612f4c6a27f24e634d4d312e518fa8d568ad32daa6cc141c4814e86126a8120a9aa855a6c98b19)
(br 75
(br 103 (k 6 13 0xad04b0dcb7aa29ec9c179b8e2ada3c93a62458f62af3767d3f15b279592b1ecdb43ab6832d65da567724693aaa1775118ca39ba1e3891a142bd344ad8cc4c0a327588fa5b926e3) (br 113 (k 6 11 0xb7224b324c8d09da08999aa9a27d472649343e0a5251ab51195b9765191a4a9a2d911150c634d5328291a4acbb3ed6ead12346c5f58d133890e21f4d4753d938b54dcfb21d6eb1) (br 108 (k 6 16 0x4c9564f96e9d16e5d8f651a3c831f48113a89234953449089f888ab28d1a0c441185aaad2622b47720c8f256824753d32869c754d1c4a227b2734e0ab112b2fa2611c5d5951e232ad4187f23512bd) (br 93 (k 8 19 0x14d91cdc93a7e5fd0c9fcc4a4c1c91aa72f293211499fafe83a5f13464568ea2e93b1114d5769250d135e8ab2de2249d1c8cacec996e524bd2269fb2c5fc46a38327e83a225fe2690a322fd5f4fe8f791435254793a0e4153589888cdd0751e4629351979078cdbc4fe4688a428cabe8d889d465e4fd1383d951d11b2f8bd142ad9a92344e864dd2f4fd13a8889aa22faf49332e335b03890f19978b5cdc715cc50c775e9a2cb24c7dd264e2ccbf24e373d) (k 7 18 0x4ad2f4c4869314bd2b17b272185f21cb64bec6699fc93a829ca6e98a579724e97a569313721a71a8a865b4bd5754d938935b8bf4bda74715a2ea9aae888d454349cb74e97a8ee0caea0a86a7245e9a50d3946e8a8ede43f96e6991320aa1445492f6a36f16e69891a5698a745d2f50da8d942469fa2e959fea2a19a75b0632dd7a5695150c524ff27142b758838ac5273d)))))
(br 93
(br 95 (k 5 8 0x7d154b13544fad44790ead09d996d54151d8ca744ea3ac5) (br 85 (k 6 10 0x13f1fc526468d949535319ba7efb4bc27c95a794f64d374fd332678b2f83fc86ef070ad3f9116293141e3313) (k 8 19 0x6f0cf1bc814464ea189f2ce6a388cf5bcdc83a5e89a378713593a2289a37731374bd114860e44893a428ecdc7767a375f0992dd5a4a93b5520e41f0a2b4d1678ad256625984dd134ce0ebd34444d375ea828eb3cb35084796689b3d851973137c6432d7a5683896e9d22665af4328fad126aa6ab543230be27c471163fa6e5f1aa3dab60e11144e6ec3ae697a828cc1cd62745ea223a96ea125493658992c5c62649359ad44c83fac46f2049f05f0d60ea388628add422b4b16c8d52dd962644498a9f1dca316e2f9128f5ebec659f64dd471973d4c46cc4e4e26f2744d11a88bd2b66a25f23615312cc59b3e3305)))
(br 147 (k 8 17 0xe28d19e9f966992545b88ed05594458a9d11a4ab54d11326892a9f0e333d6e4fa846c83d9f76f3ca8e9e87b999474ccd65bd514f4b31ed333f91262887a648121ecf235c638ca14eab42ea7a508835d44194282db58d08b50d351d4f4da3ec20d13368ca56a84fe3ec4760e2f90f5999e47646a14eac433d3e23d3a5887f2c481264892355a2c44596e6da264fb3d42a3af424e662674d0f45d274bd51d3d5889d0b7889a2ad5b53d628992354d2c5c6b5) (br 156 (k 6 16 0x13d08b56cab20d42a49269d93345d23a89234ad1321a9e9c686285373ecb55b91d69ac441d429ea623085196ea127c50a7489678479fd62bd141308bd575624d4e298b145899ed5) (br 174 (k 8 14 0x2c4288ad4f662389a258b145ea0a589a65bb3c559664c9622d9192048d4e8b73fb641aaad264bd6c883966a286b413449acc58a5348b2cd312756243c56962d34146cc659e6119e1c4d1629626c85e93256b1462a753d24cb1364c21911a4097a589325087b33d3a33d3d458b1107a09a298962c516256966d917a56b3cc22b17e274ad254c54f4b159a9a26a499035b2c5514f66224c7f5446cdbd5b4f60e2350534d9e4f) (br 183 (br 30 (k 6 14 0x8d3f91e4f9123688f3dab46a9a2b30c54690e4093245912ab11eb115a5e8d358a845053d62a741ec874e91a2cd321eccf4f8651ac892cd564f) (k 8 16 0x934ec5f44c870d111b5544c8f3388d26e95d5438dad1323d3a2aa9ec655f4d4c53c87b36e4c389413447152511629c645d2f5899f630f6448ab24e468399f331b23ecbf5899ed30d12dc889aa8c91aad2f5b20d63dab4bd678991663dab4bf7184691e599325692b4115ad117e3695b116285f9a7415541b48b2f4fe69a8505588b7234c54e98446846956434ccce345112c4da314f21c4b14e85b97a56b646895a5fb8c8cb3c9d2c4a09f6238a24697e8c9412b4f2c5162d3308642649f3f84b17d3b44c876953a234da23443d5436b443590f6b44f2624c7b2ac879989f21cab698bd2fcb12cc419265990e3d9b438d4221d324f92644c87c389927c93e189924e667f0a15897a8b18a46a74c22b)) (k 7 14 0x13b4bd2ba0aaa82d44d32dc29b591f55a6a86743d05354d35897acf12a5996e5897a3547d5655ad91324e88d205114145bd647d5697e58b8c58ab227695d0511466ca8eb14315512de8250aaa8ca0b3d))))))))
(br 47
(br 62 (k 8 16 0x132ad0c24093a689156a9dcb518a5a934629325ad944c89a5ad24205764e8812355a5aa84689423556acb03da9d325181fca325d323793e40aed426893a23aa76283fa0a40a32a123c8d344c52756e56b644493212e328c4792cad99885da4e6c8ea51a0899a7a7914e4195ad912e1fc3918932890973c89744886422aca720c9727cd92b28930846a9c992b4ab4089712e9f95b4ce0e93aec3090744c9f5db3d42bd) (k 8 19 0x574cd4738ccf2fc43d625696a5d97e144d52fcee27ca3188bf27c7e314ad2fc5f9dc9b3b23c9f97e18a5dcfcbf3b99e87d94589765a93e5195a5f88d264ad354bf3bd251715a468b14a89743d324e9332ec9d33da22acbf34d8a49c972ed6b1107d92ab734c3092f5149d62998b72b59e04b055114696e939a6b18aa84469aa34d625198a18afb20c4693a569aa58c4d562b5761fcab545190b34f6456515b23598b35bb642dcc59f8b52ce4ecb))
(br 42
(k 8 18 0x53a84a311e51adc8923432d854b9275ee0e98aa2998a732c3fa4637a857612e30a848f6785da9ca36caf425c8ca654e2f51a5f95644b544091a5f956d11b24c88d50879284d95eab495049d04cb1c5323a8514c4615eb14508a11657ab51665d9564692a12a44c74752a25bcf45f9b4479665f8ee2847744a35622dcbf2ac46a7a36ac4589765ba55a22c4ab235aa264752c48ec458a11ab1126889b6bb3156a2348888950a64a786d918a144ac458b555a87)
(br 37
(k 8 17 0x87acd5b44ce332c65bec2e96a0ca4e95acf50923175b219e832d85dcfd2f65cdc1a69b8be5eb78919aa86a733767a1e17028c444ea849341893598cf43dc67d997670d59ba2e18cb79f8cb38cfe1ace32cd9f970d62acb52848d59856c150f7189d21ea11345b7d8b365d3c5d8bb2ae5e1f8bb3799e2eccf9f8b32ae1e770bb2b6465b8bb2dd193ee2a2b48d28d663159e3da3c0da4ba347f5885091a4bac5a662afc455324b91e0e2995391a5192a4e818cb71c53240a848f0f6a725576284508a22eadcab2349d68832d3a49a9ca32fcab156d12342ed4e51956956a88d0cfa08e2990e29d629131dd491324091aa11426a91ad9568791c4a15a8510a2909e4610a290a64238c6938d946a040ea30b3d338eaa62b88a46a857a7d)
(br 32
(k 8 18 0x2dca32ecbf2d45598a6896acb099629a27716e5f9564688aa64812828d5696aa116e1d41e49719d6e9916e81509460fe3ca0a38a654e12ea728daa205a214628a64d5448102cb4b942b728d3a6282ed04d556b6414e47c64b73157620ebb1eeba234893086cd8cb750d3544c67a352e0971e54e4f9325a943190b541523b188a418b690cbe4ebd1067197e2b48d11a9911a5ba744eb445da4a268e289b145dad62218a9d264ee11eb1141445326a962ad6c89913a62ad596274ab0ca46ac43293a3eb6440a6a5b91aad2d54287)
(br 27
(k 8 16 0x631c54e51a64bb14624c7732d7e55b54892345f956d10a728cb72ad1a2aca319cbb4c93ac52762b2612dc99345b2ad20a6a91ab51324483124e4b9e4d99883a946821b2971325baee42314d92b289308972ec6349c8d2dd02bd1a640a0a4688d0e2bb28eb76c8992355a0ac6125d272dc8d5e96aa111a0c2a08f246b14b74e846accd5274a327cbb4c93b09c812dc8e8da4e91b1111e59b642fcda4ea4d6211ab12acbf2cd420535c52f93a32631a258a34c52dd5a126b124e9cb1488aed6a87)
(br 22
(k 8 19 0x9d5753928c2f4ad2de8e2b4ee55a5c4f0712dd2e3d9594351d48e0e67aec5049caa29ba8699c650d2ba9cc5d0f83832cd96048628aee464e4da1843d2ed9e2062b4f0c52b49d308cf4c6ba38ccf3167226f234fd3117e5ac1ccf5d9318acec4e98a6889199ebb3448d5091923505345353156e284d9569234145090298a43190b690cbc4098b715e96b270b59a81854298902cf099185373faec40b64c55e8509026caf4953449d2b4b5828d1454716ac4c4e9464697e6a966628bb355322fc4e96e409dc1c4993689a4a98a4ea4c4a96647b642748d91871b28631158911264b12055a264795a93915acf0de3c8c25a946b312a4e8fa5f96a56a5d4287)
(br 17
(br 67 (k 7 12 0x68a7459a645b93a5597ea10b34cb5426642888d5125a21dd11408b320ca31e49750ab4222a0a74b72b4ba15ad9504711dd11468bb2b4d34cb143692f1fe4e12e7d9b4d5254e21c47d934d5255a624d8a48cd91dc5f8fe55c451a23cbb5bac42c526274c56593388942b5) (br 137 (k 5 10 0x8d10f4dca3678575d9b262af45e9566893a4549d5696b0514e569765596ad5) (br 147 (k 6 13 0x17653a6489234952745d93ac51426293ad108d2554ed507f5393e33ca74bd42bd1212750653ab471a7ab5) (br 157 (k 5 9 0xf59e3dd746798b390935396e4a9424e9845096a828c55f99ebb18a5f9422855a9f97715) (br 187 (k 6 9 0x2744e984558f63d0d6971b63ba367d9964f0cf3f8cf5b8e262aec265aa4091a2863a2ed39a08a32ae0a2044f1857b4f) (br 197 (k 6 10 0x2725dade891b487a2f0707a6d976cf48c3191e5dc547da1e4b897368f61f6a756c710f73783a462ed9e15ad54d430af4814166363) (k 8 19 0xa116b05204990cf205769cd042d526a489a659b2d51414c4815d881278c2bd028aec4f5e8bd084c2409aa68d64408bd509a2a0c74509b22b532408970795d9443c913310635da855d4e42893c49942145126116e46a057a0e2bb2733313a56b64cf6a86cc8d1946e0a063509b240af45ecd4d1142991a2d5416b22666c99ebd1b2992549d34469b54c58ed8c3556f308cf41d319c88ec1d3f4c4cf5d8d52b62a1425593a611c65b99f391b29e99e9725e25f234c69e48e7e475238399ebbb1f1c4fd0733d319c897c1ccf5d88d9b695976cfae8ad8a84a96e509564e9847199f390f667d746c8cb7199e97123979234c69e9f91d48e0e67aeec7b30cf1aa46e04c241ccfae8cf9c9236153f247074c4cf5d8ad8a90713ccf18a7199f3924667dbc2b5b29e9c667a5c978fb2fe464752383a3667aeec79f)))))))
(br 12
(k 8 15 0x1aab78a2610f42f6461aa0e4493267aec67a0e98ce483a635d15b150c5254ad274c21e85ec64b5414bf33d7635450a8298af67233c87c1d31ae856a85714c62b3b13a3648d5089d314a1538a15a8d5569234c505143191473664228dc57b2709f4d428942bd8c8ad2f4ab2d51a2d4c6388d162c4c468c528c9f2ed324a8226224cb153a5083b9428d445056889d6a933232bb222c55a905264d55684a91e56b642aeb25f9dc2352734e46ac88f5ba846997622c7a298d3a29571106d9ea3a4ea4d6287)
(br 7
(br 67 (k 7 17 0xe32fc2ed2a5185d8c630ac6922ed3338f1e527022eccf38ee6526ca2fce333eae770459b4449349d5896a9345c4748d588ba4c8b74e88d1749d4758a22418a647956899c9cbb25d6b111a22347f34d625198a162fb414975d96e1dc835589925566d913a2cd324ccc55ab2c4744d2543088a8896e8d27562574b31672725da2234795696aa1) (br 137 (k 5 8 0x157050a1569b25aa349915a5596ad51323666226f31544c290837aed42bd) (br 167 (k 6 9 0x16b050b59a8d94c4cfa0a346293b1d1124696a56b541b6a2388a75095a990cf50a829882ea248d24cc21849ebd) (k 8 19 0x5e9aa6898a4a95a4e98483a7e67a635d4e4719965faec98c547d9c63b89341ccf538a732ce350d2b6d8268f26891f1916a5edc45a94c95b384a93a4498499144713449e41d4332e5f270a1274ad24667a7f6f30a7233eba32d764c62a2dcad2d4bd17a3b94f8316a5eb6c4c8a2389a24f20ea1cbe4fb31424e95a4ad254c6ba33ede33e724e56f278bf5d9318a8992748291a53a844698a4eb444ab5453ab4b520e67a46484a18c84eb8a5ebd93e7c67a0e33ede41eba4be7233d768a93729ce326e4ac1c5ecc52315b1593e2c284ad274c241d31ae8719c9052fd768a84ea9ca107e27adc50ab4b526e28632b8a5ebd93ddc2b49d30ade9c89e414b52fd764bc8f20ad93149fa633d4cd4733c8e932e393d8cab))))
(br 2 (k 8 18 0x14297cd49fa8f0520b410d931532829aa5ed645094e2857b1d11d5092a4e9465d8a1275a229cbf6a89962846a84310fca73655a5a84093cbb5ecec9aaba92a2a455238e8a10c4629344f479539464f55a5db648ab2c9c976bd9de2c4c8ad6a93f4c60a5e8c52ec46a84d1354ad2d42853d9baf222a42bd93ddc46eba2fede5aa725e8bd278b5415232fd7613ac52846293a50a9c53ab4b5105464fb5d89ebd93d8c2b60a469aa5e8a72f63a3145da84d1354ad2d45daf6774f11a2d60a2b4b56a89894240aecd93157b13) (br 67 (k 8 17 0x13d2f33cbf1c62dcb54197e2b4b32ec87a8cbf3b89f28c622dcb52b4b328c9f1f88338cbf1467726cec3597e2b4458c630ac4ef4945c17e3f9b49d5886d2758a414d52c56a9309523d6262921344b1568fb44caea2a835588311ee35b89925468ab566d916e59932132bb2756a4758acb04d58869ac4da468b14a8ba2c53a1b45d2349d4d5a24745597f6f15669c55272ed8a2ac792345b98b5912b4baba8ac5cbf568b151d654ccbb25d6b1115659869a4e6509a950fe8896e8d11a9d588309d50d2547d27430a35a22dc8d1e4975696aa1) (br 137 (k 6 13 0x2631949d76285311859e6c98abd17a38a041859e6c98a8d1235e9a2629565a8e351e6e29d157dcd4142cf29cd95e9562ada24e9152755a5ac145d9b267a2ad5) (br 167 (k 5 9 0x9ea4ab79849899f395745a97ebb1aa56c549a97a82a8213a9f4bd41356b2284bd29e3b27) (k 8 18 0x17d51c29ea271a66a3cd498d752545444932274b72f4ad4096112322a324a93b4154d2f509a35903aadd424491a4c92a6a98a285335e9074554f1d0bd2dcd12b495274a10f697a8e67a7f6f30895c1c69b3eba17b074fd479c8e312f464b59eaa299c1c82c8d3f938838de91a7ea12d505102bf33d76475714c4d5142ad3162b3b157525479aaba92a2a12b07455238e90f46d2124667dbc83d7483a5f3909583a47270bf838de9899ebb13a5095b159de2c2849d2b4c233c4fae9479c8b52fd055da2a1c45ba849d254bb13ac511a6293ad135450ab4b51233f9375e4454863297af64f77142475354c52546eba4fede33e7216a68cf53338ccf279232d5050f6bf5d8d94f54738c5067a6aada4f4e38ec1c719f6a0a0b3f48c82cc43594e71b3e4f63)))))))))))))))))
(br 137
(br 72
(br 98
(k 7 17 0x5391c8322e93899274a32c49f468a327cb328c8c33d3f27d1b4b12d46cdc539324a93a4f9466088d2655b192d24096238d07344ad468478c925234a30f11a8ea2a3063287994599622c51d3287f41bec879f6235112655a6f0cb5392a4c93a568a6ab4e64a525939e424c8d12646a4671a7e528c89309d83a469f8886932c934c826ca51123562b5)
(br 140
(k 7 18 0x94b3c992742859e4f8cb4ca9c1b59e4483ea4d3b28511134b2a5e19cb445527508ee43d2688a345d2549d53b242754e509b6d91b28a992ab08d94ab21748d1b5f24548d38ccf64a0a4a4cf364898eb0425b294151155902222d929d1a11a40a0ad129d9e14f3b4b5114cab44b4c927cdb266521129332ca14b5c6b5)
(br 147
(br 90 (k 4 6 0xdb28e498d2b11f2275a24495b2925a65942e3) (br 86 (k 6 12 0x45c3c973ec88c14792467d9fc7d8cf4b8cf418ac7d9113c874a1132589546ca5a0e6852848295a228d) (k 7 19 0x364cf0fb649b621f2f4987d8fa2eb25f2324a16a91aa71f665a64889969d0c1544d133d4e9f12b22cfb649424e98225e9921c936cacc2692d8892a82a2a25f2d928654976a2232d4170a4968a09a32a8a9288b4acb75a1072d4dd233ed05c6892cb6fa3ec83536da25c23a0d05ae864935051955d174aa1f683414fe3253a19eb329d1ab1)))
(br 154
(k 7 13 0x485054bd1b53c1bd47b791e2a34b51e9e4f8ad324c19f90548c96d765f151423449746932538935991729d82246874455ad926e2472d8bca46883e91ac93454e4c88da9d464f9aa285234155a2768da9d82cf0ad49652b5)
(br 161 (k 8 19 0x14f4bc9f0ad87aeea7aae9fa5f150b187a7e88b652922a90d1c219b6cf25ead956609665a8a75895a88a3424d798aa5243d3f6c9154868e678d141c772b460ab655905114687463c6f51e1e97a7e36d9e43d2f33d8d19f254fc6f4451a2b0b329cab8a8a1235b2948539626b6791c454d9356b1d1e1e4a5155165e9f8ad2acde1664b9266b36d9e5513e5752597a9eaba7e2ad7b36ccb22e465a92d22d454fe6e45d477d9fc53c8b32cdb3ed4e0bec9264cf5996a71) (br 63 (k 7 18 0x25e92a471522abe9aab2af288cb52110db490d829f64dc9bc5c6da76adcbc67d3c9be7c4dce7c319e3992f4b90ca7aba97a6f6313767c5889ebbedc9f4bf564290d526c75722e5a4dd0751ccf908829f6b1274e324ad99f845ab4a129e45bec97cb62b5125a2b4c12c4d1286a24b56a15d96a2a9fd460a545f78910627e8db68de32d2e545425a917919f77b) (br 70 (br 189 (k 5 8 0xe324c9d29cb13648db3c67923978539d4ad90579879254467f51) (br 196 (k 6 14 0x5bd5b27e82a5e98a5b652c4659c656c554736490eb57944441cd13a865c5467c87264852995921bca2351) (br 203 (k 6 12 0x13f15636cbe1f493a3c3c3f27c6f0c1359b6cf0cf91a2e8da42a390d9b89f98a4a0c9286b6559057996a236d) (br 210 (k 5 8 0x1dcad15ae32c4379b6cf3651124a94865344ea19715487269592dbca2351) (k 8 16 0x11514eb136495b3c55f4491cc44be5a5e61e9f867c8c6f36d6b24ac9447521a467b04abe890f4bd3f988ac588c146d9e6c8304ee8395b151466095ae3364b106f35a366db3c5688db4324b11a69ab2ae24b50d829f2888cf2c4d90a73661e38e7e13e5e29c692b4a3378a72ccad1a4c1678ad11b6f044dd4798a4a22b69a699123b815965a5bd654548ae4e924b525bc91590a223246f1b5232842f8de67a426051557579878b32ae7e2b446a3cf14e5886f46cdb67925a39b2888bc8830f1bd3f27cad9b6cf2ba9fa2ac9cbd11a8845ccf4fea35b61c4f99ec1292455934fea32fe789327ccf262bf99e9f93f5b25a8acbc679b269e098c58992b8aca4b60a888d929cb52c4ab22ac1e8895c5525444a5cb70248ccb27e620ee751c6679624119e589b39324296a4b79446dbb3))))) (k 5 12 0x1b54e4c8fac928c4c94e51b649d2849f14e4f942c119243932b5))))))))
(br 62
(br 98 (k 7 16 0x9fd6545051aea4a18cc446a6a6125a498c28112996926d1048e532d469122059642946234ab4992ac10f255982214d98ca0ea7069266762526923499968d1304f9429b2ad026a632d2149355929475f6bb045cf2a8944313652522662308e240af448c34b065292919305f2b5) (br 147 (k 7 12 0x11a275aa5252d64a9c6ca6a648f935446b654ea1252285aa9f1215090a1519ac55050496890329968d1a48d56cab4678f941ccf53897a9d2e0e4893653238cd95681fc71a8aed3ebd1f2648c9538e33657a2f48129d5ac112341d763e5c624323192c13e652b5) (br 140 (k 8 17 0x1324f97a285766491c49ae61f15a5e9bc325766095a4e96d230b7aa32d4e51b678f948d31304cf718cf4c4c148db230653371b294d5c9ca764e5c6a8853ce59e14eaea624b95abd355b21769ba96acb3cadcec9db8d513665a1539ab8d51366424d505364d58ac1cada52718bb679b2574d12d54f9c8e3364b292e98ca63653c99087569b24ed75258acbc9da5a0d6a734453ab4c16794b4c52f7186dab4c18a8ad14ebd6cc3c87860a9cb5274ab20855d3d2f2770f62cae1f2a9d15254d515369455450f485156d882a8a92a5381575155447948533471397188e95abd355b23065317) (br 154 (k 7 16 0x14f1539ba8e2d4992b67e8b93f25c9928ca74c4ad82850ad4c1264a32b5f22f54b26497345238ea4ae31aa5e60a9289fd6e4248525a8a8e1059f9fd4f14f3faa337238d13ed2538aec4b542989aa68982a5a4613e97af4bb324ad829f292b3c64a8e305318b92d4c66f291565da460c25b205316943ed4240a62874855a14f97a7f2d48d8315) (k 8 18 0x4149918282a6295a4abd16ac93e44f9326495a485257194e2b4c129d9e415b28a8d9344c1326620a31848b718d26caf4c934482a5a90ab46d97a6495ac122aab1c6b5b6882a5a3e6a2ad2f45e92e94946c12d6f68d121719213062a6c99e25a5aca44c93e5396a98a344555a5393f5a9b30525a4c60a92af4a2899274ad829f68abe6a21f35112f4c53f456a30528e8bbef1213f82d44b5117a8c8cfbbd9fc3ecc9538a722c9f5e88b194ad6096a25f291564f9325392a56c54d933d1a17655cfc8ba9f232d4a2a7efb0cf8ea532d3f907344e343)))))
(br 52
(br 67 (k 8 17 0x16a4d4345d09906ba89b2d145cfb5693a5989d455565aa345996a4dc599c7232729fc149b99e97cb48b93e9fbeea245d2fbd9fc53cd145c6cbed5a649424f93a1a26b46c8b252fb589821fcc91c57624238aec299a256ca56b271514855a689822b4c18a9262aca31aaad0fe59946996c848d054cab5c60fe991c4c95d8ad27c38aed6b351a2949b2224995751724288b64d113b68b3d5a4e899224d91f6ad3249d5d8fb3451755868ca56b1911a23b1722f2d22c96b455626496a4ed145e322c49923a58b461e234c11c4d12c41b45f9f9669193f96c4491a1e94a22f94656a24ed1544db2c493a2e9f28f0f4fdf6c5) (br 90 (k 6 10 0x3252e22c6b4fb8d4712a918da21aa12249571a4c509260daa14f92a56aec224e2284fe4a54738e4eb11074fe5aa688d56a8e2344cab55d949f234632c5) (k 8 19 0x9f24ca32ac49d435898a2f693a568f1fd5a11a318fe6dab4bd25d3e5189f558bb2ac5d957111c4a11275098a55ac69e33d4743c518e2509634fc388ea5282ac45d2f48d436f236471444a112e67ac6ba991424a92e6085099241c9d4318cc5588831dd568b1aa20ce31ad3e13f2343d05325625084fa84c95d83fa24629630725d5608167a8cab27ca160b444f91e23e961bc8f27e6e49d5bb38a6cb5355142c4bd2ed3f2756e9e1fc58a3e8e314d918a8eac61e0bb5698264c554725ab122a96b167efb03f9464caf49f2b5c6498970de97aac47a8db227d2f52d3f50c284c988c9d6317)))
(br 47
(br 67 (k 8 13 0xb1304b5284ad86c9555698915274d938c6db3eda2b75138ccfbda348a99e7194f45c9ba2f6f302aca62a2cfccfa893f33ef67f067a9b2d46e6e15ad9545159f94565531a3860b64e38bcd422d624e88d275424f88b345175684bac49f2b49d5d98228e65aec888b665ca56b2719e6c8d9455563249d5d840d3c991766cb4517568d145d82274a15ac643097620440ac499162988c4588fe5a1628d1e4fb4289ba46b520c2d48b5d8c2ab8891d234db6c89927c4faad96c5) (br 139 (k 6 13 0x364e3235271567194e7f0995397a6c9c663d2758951df8e3d7a3c7195158a4f7f1b26593520f1914653dee5a2c69693d3c71a7c86ab68ea5a719973f) (k 8 14 0xc51064c82da651e49c7f50d2e3ed0525c634fac47d93211e8d31562a30938fe411f20f62a88954938ff5947562a11f66488f1dc4097a6d9fd421c4c55182f5f6712845eb15054faec58942519a2c10d117a8912a45d3c35cdd4722307628c522262d1d290ee65c548ea62d94694741c6cc3c8aa7e321a36f41c62a2b3f1335d0774cd3d2528efb3faac4f89f508a1878bb64847154cb3788cc3c9ba1e8f27df64b84a97b1911d5613e5e916ab3ed8a2acfb25cfea713f96a1e8c89f20c6b4ac971fc6caacbb6889f23c54eba9d8ef0f458ab25c631fd4e3144694255a1e5523288a5a454836d0c63f98b591194352955a1e828c63fd169ead062ddc3ca7c6f04e4f8de5b18a5d8fe5a4b53507f5d94f5112e5387f4728b29888b1224e31124ba9c835e88b25cab29d962c542b5)))
(br 42
(br 57 (br 98 (k 6 12 0x43c3c906a72c45a4794663ab6a9a56840c1c512265a5eaac4c95a5e87f5894efb2322c445889f24c95ab5) (br 147 (k 6 10 0x36532ad30422cfb3554ebd2ec25e5a91a1e344a78283fa1f2d364bd7d8cf64ac43e57660962465c66c846ac4bb162ad3062aa10d55d91a41511588f92c5c60e268cb51132e52b5) (k 8 15 0x25a679259f9078aac4572528297b2f13256912f92428aa4a25267cb53f457024852524a88a5b81d48bd304c99885a982e324d47183151b24fd078aa96b115acfb683b9a3511f6ad162a128c67af4c1252b5bda34344c12d4a12527ca0a22b3a99368932689924d7a868ba7108eac4d987a9e27a7e3799e2c547454d933c5092abb26e7da9c933f84b8ca7dac4c12ecbd284b53889722cc74316a5690733d2f9687cd16a233ca3d169626e7f51d0733e422848d3247dab4c18a85195ae351c56983150d153d5a6097692b3e7f350f9a3a0e3e66e1c66cc1c974c45694ecf9691753c12d4ecfa592938cd915a6db3e1e21ee333e42254a12355d364bb09950a6230a42ad3062b19))) (k 7 16 0x49c7f4d4c51565096a16a4cc9c7f315632d1625a98a2acb12d4c5969836d16a26d745a9622acc52c65a3d132264935a98a4a9825190f33c7f315622c49728e9a6d12a62982a68933156a5d0a145df267890a768896cd928532285aa49cc558ab42c61e7d9458c8c19ac74224995694238d4644422edb2322491c9d6207791a22b155867b45825aa3428cab2b4e34a4b5468e30d))
(br 37
(br 57 (br 162 (k 6 12 0x5aa1e7de257b1566096a56cd423ccf52e8e838f99b8ab2d61f191626498a1b5326097a5d9295a95b27434588cf08abd1b50d4c9534bd5b51) (br 142 (k 5 10 0x919fcfb18226495344b12ad15b6a345897a5d89520d5620d4e7db149ca7633e962ae1f19) (k 8 19 0x2842d65a5e95b27132519c43e4c1a89c694a2a54529bda3443ccf5e91b1925a33b146296a143194d4c55e8a13684c9027f3155a595118692d182e318271996569ab153151a284ad162539825a97a56c9c354ff3515a631464a87f43c8f509c44a89a5e9825596a56c6493a5a2b4c1719b22b4c18aa3488b145a11a6c98a6096a58b8d8529e5316b0719ed117a5596a46c6490a2aad081314a15e8a1368853155a86860b8cc5469040a12a2c91c49a2a58a34630bd47a1e1f99e71222c51193157a268da2d4b1454c53551a8684f3155a410cdb4454b7a5e67a2a3ed059fd44fe1326d13460af444515495626a9f2979fc4b45a3697a390fe60a5e639385acb55d17467af4ad8c856932b522aa5aacfb628b88a6979824a95b2712a56c64559f6c50cd648ba0e2c4bd28cab878fe45e5e24a68ac4bb38e7e2b4d14959f31))) (k 8 15 0x1c6cbaf68d1fc714648899ec50e238d174698a9a87f1c48d316c638cc9185179386316271a3451976609c488b14569fc5a196d14645338cad0fe628e2469040a0da5a9c46308f5893a6c9c68d222c50cdb45a8b3304b5938638c92f0fc6f23ccf628ad32c950d61da84ff5905ac9d514d4c62c4b5388f92c58a1c6ad32c58a54713fd1445e5e3f8fb574d145e7e24f238799f310835ed97628c69a8ab2ee32284ff1d))
(br 32
(br 67 (k 8 17 0x13a6b14ce3344cb2cc58a224ca841436f4446096b852232d45f02444c915a60c549d0d68d9b6cf162e3b6a344c9627c9171447186b46cdb67db51b971c66596636d1119e71db51b7b1665a8b52c5111c667db51a1fc71a7ccfcb87f38ccfbd98c4c8d9325464f9825d96a710ad215324e93e64890ab542599825d888ab4b13051a2c4cb264c12ec9f3896b2704ca6315364cf2628d5699219ed132517609565acd433cd95993a275565d96b1908f1acb3464cb468d9878b17d86b32c532cd561671132d6ac5) (br 98 (k 5 10 0xbd4f88f56a342ed652f53e1bd46fb1e445a9c27ca63599641cc153aac88996b5) (k 8 19 0xa72d45094e6d11e4593e2847d942ad304b59a840ab4c12d4a3c9eda2c4db33c9f2b298cd6a229c8b27ccfa198c1946d5095a5a8a1264ad0d9568ca429744d1b458aca4fa8b0d14298d76a24b5154fc88a527ca6351cb915485634fcb505592eb13061a5a89a568db51b68b519e4f94f516c6bcd46f60894c902ad2acc12d66a1426096b2d1426d1f695ab64e7f19251c4fb8ccf364508746c99e2b09925d126c99e635e98238cbb5ac641956211196ac56a649024c8b12d4812e847a9ccf14eb128c47a7d7a12eb12ec9f28e1a711f292a6288896ab4a32d4c12c48bddc4fcec878b196a2f9513f310a35e9a258c75c621ecba4ea1ac68e2c51d9484792e45ac49f32cd50b690ab62a1846f2649f3044cab59e8d)))
(br 27
(br 67 (k 7 13 0x18c6c93a5899e8d12758976609c488b1411e88ac4cf468972749327ca32ccc6389194b58b310b5938f927c638c8c11926a8cab12d4e222265a7d2f0daf92c58b450ad304b32d64e0e431d15318c8968ba5693aab1124e932b5146fb62d6408b96aac55cdd0f3ed8a3188ba6ec518cfb9a93745d0f516331d) (k 8 18 0x40c6450932a6a1a269aa324835e9c4ad1b220e8f2b4d15899e8d1966322a7ca22c50de304b55745d17667af4ad8c8a71dcad3184faac6f1124cad44f94e4091644bed8b5909f00a3198ab136838ac4c5268ba13e4997627e4e7118d3519e4c903193157a156891d449c655b543388c6628eab117a81a6899204b1ae871868c5568c52c463106711e4812b45b450329c4635898aae867a9cab27cb13157a106a723c9f368a32ac9f46867a3453b155b3104191eb128c9f1b258a52ab2f51a2366a27ea5aad2314f0f3ed8a284a7a6eacdbd75183692869cd757b58d4b51455c3e331d))
(br 22
(br 57 (br 152 (k 5 13 0xad21f1904bab59e589265d9563167e18d3ed11b294c5c345625197655c94649624658a5e95aa7) (br 142 (k 5 12 0x3ec3ed43589464f97a55a34a198c33d7a6891a60cd45397650957191a29288aaac83539f6c5) (br 172 (k 7 14 0x11eb1264c12eca12d4bd1825a97a56905c4892a84992b6a2544a89dd8538d072b6da7f17a4dc92becff43102609a33516a5e942284fe1b48f1908e2c8b1478ee53996630f9305568c8a7254997d8992b56ac5) (br 192 (k 7 13 0x15131493aa22658b2d0e20e89a62af493a335d0fea898aad2a30d0a8d3d8541cad38cfe28450933513889f284c12d55d2232d2f4ad9386c9b5155744d2232d10a40ab6322b4e324d15364cf4692d4458b6d) (k 8 18 0xb563479204979514d4c5466de33d7641d37a596b5e64f2d125588f25a8c54ad348c8815ed740c299204fe2658aad0b12d4c12b6a30d142408e24a892a0ab1304b546aba2328acecd922a68d24da22b352c565354326a2a4c165a51535494f9484679b3193157a0ee8d50e1a22a58a3430a649521459204c556837dbc7f20f7f24e96d3c589f2cf88db4838399395a318e22bb27c48fb1f288c9ef62f4ad628d53e6329aa1a3649cac59113b32d4e7db048ca92d123286dc42b5c667a2a6cc84a2aca5965a90c46dbbd16a6097a2534349d355469aae8c556a1a32c9aa0ad92d2b8a329ca1e8aa42a8cec9a9aaa8a0b2d1158ca727cd9471962629b22c59f11b6ea42c4c13688a6a8a1344ea4a92d5a98a3047126aba314b5a688aac4c12d51a1c460a84593157a8691556888c65514d5272f4c51625ad355d18aad4368b95))))) (br 152 (k 4 8 0x5309f32d1a3192d62b444fa1efb1625595b17) (k 8 19 0xee719825a95a8d1827146488b142b4e3468e214cfe4b515485398c91162f6c5ed1a318fe3650f38e3262d8c5d896c65662055a6096b270812c4c62b4fe2c4c1388612ed3962d142b52d938c18ca6a86890a2a88a34711c6569fca2a73191766096b35182689c656b16dbbd0cf38d1a304b5318b12ecc1388ad3f9116285898c7f18271272c54368ba90c12c51a388ada88c12d4ad8c8ad3f8bb2b4c12d64e2d58a49c714d456c64c5a2e54938e22b6322b58a14251976609c47195a7f162559825a95a8d1664e9425595a60a2e5ac6488b16db8116a2d64e0e6322545aaccfe132b53ed8b5913743cfb628c6314a13f8a1304fb9a8ab2ee331d)))
(br 142 (k 7 14 0x1172d558ab9b8518ad7b879f6c518c48cbb3ed8a7f1826297645556919f73526e9ca76304bb4a6ae1833755e8a2ae1f190679f6a1ac4a327c265c644a866caf4ab4681bccf83a7e97a6e919f7433f8a72ad231568d18cfb9a868a4b3f12d55c1d2f0d94a5573748c589a30f3ed8a25267d3d4325f3b2b633e9f3926e2772d5760e8bd2c2ae0f4519e6c97a508c555c3e3273) (br 152 (k 8 16 0x49d1a3f92d8c88d9a98ad125a9fa1f5d24696c9447a7e4fa1efb27e97c5c4a98a465513165a2c4c1254c5b6aba29cc530487ac49f12a6898262d34da0b187905978fe67a9c58a5cab18aa327d7a1a27d916b12f49f27e9793eab4687729c4492a409fc409f6365298b9168d11e4a5a253b155a7314e5d9a2629824b93e5587149cc55892a12587a5e4799eb12f49f13eab4688b9f668a355a1565988f5899e8d18c711a245b150e1921e56a5a678cf25b0f4fda215aa7ae8c948d2d9288f27d2f4fe2e0b1539570f27d3f7d89b8bb3baced11a35d25e9fc5c9f93e49d3787bed0e23) (k 8 18 0x16a4492a5683943c6431cd4438b12d49f16a8731c9c254991b4bd93a6a256328691c4bd3f55a32222b1304d15a89f4fdf6c50653165a5a858cb4cb36850ce24098ab1268889966d16a4db6836a9c9930471ad43898ab11aa51962815e8b5136ba5454313260912589027f0ff1913e97962c556951868b50b12d4e327116929c6a89fc569826496b3529e3f93e67a1f191f24c962c5439290b527e4e24f1227ccf0fc93bd893b69c42c4e23ad445a94655cd45a8b5414c95898c589a2949f288b144492b1916b0d2b47c8c12c4b53889d08b93ac4c615711344c12c58a870c8991aa890e262ac48c98a952b4445491272d16ccb368c51e481268ba1bc82a64fb2d57a2d495ae84f962409fc58b155a868145a9825889f3e4638c8a8ac4c12d4e2264f920456ac58a4bd65354b13fa1c4745))))))))))))
(br 142
(br 67
(br 125 (k 6 13 0x5bac4d13169e95cb49ea849e97f5732c6a896a934f58976478bb4fc9c969969086aa4f4f1bca49aa50a7c8f8d92782cdc31515968b19d84f563155095ba49c70f) (br 134 (k 5 7 0xcf26e8ba1eb73549989da2a1e6ac646896e5899ed3) (br 124 (k 5 10 0x214891851120445ac420d62991112228162a74939a65ba848ba9e4cd179ea92c1) (k 8 19 0x27eb71334ed2b5bcdd2f11e5f996d31339ba7297c6494a6627f374ed579e8b3305962ce9e2c53395c9c16b158eec54646b34d5620c951acc52756e588a34784a8de0de8549a46c523424cc22ac9e4badd27598c52749f28c93ac5c61cc975fc3d3511941a9e7191934cc55fc5c9792b4a64e2b6b338cbf87c542364e69842a4e5dccc5fb8c2ee6645933652d287a93156289922d255083989eaea4f332eca797659b3c48e4ea7a1ee36882cda2449c7371974f26725465b311))))
(br 57
(br 72 (k 8 19 0x2ac9f28ca129c43d6e869f65f94ed114ec53542145d2565a46ac4234d6458bf22db6558f94359641d177d88f36ccb284a7254ab2fc46a6a5bb04255a63191a5bac469a4e9ab5453a327da22c50cd8c31519539465b92d2356211ab126432d2e7d89f5f8f2a714ea118a9aa8c65adec78f034c8396c9d055b4b72356249d17434fb689272dd82143276a87dac49528cc12dc269f64a8f2a762d345391218cd32dc8d589964a8b16c88f32d320611fd067191e3b996b7224ab2fca76881d5b2b727cbf2ac8929d422fc5bc3d194f5230cf53c44fb62cdc4458a609aa344cf3554e3048329cd5518c527c8f304cb5b8c514ed927ca335532224d1264d5365564511a9aa4e5b9a24a93229cd1509ab21) (k 8 16 0x264891565193e4a899225765fb4410307414fb49d335d8b743dc622aa74cdaaa120e4b9028b88187a2a0be10477071031533d32468810de4f93282a2aa1538b724e67a5f0546576d91025f94e4f55669896926a4996ab28c9890230a9cb7878d9214892663222499205f22acbb27ca77d84ac5b969b2814c62ac505ba7aa129c9e942a4aae0e050b8c7f24d6e53957078b841cb62ac8b2d2fd238a88d868ab7db04988c51d4d90b73c913311848114e5ba849396f2187887b8cd98ba5649d33314bb7d84999eb726e97c65273660abd))
(br 52
(k 8 19 0x83a1eb72ac20f3110498984d111681558fb5d96e0633109a4117644b4546c507d996bb12eb7688a290a643e662309029d1075d8812ddc62ed9ea10d35589d3457ed50344bb8380220a2a991848124240a756e82b640ca319886f2884f2154630a425d8cb23d6e40844a0ad933d2e4853249c6b0ee611d47f224970ae97c4d5260e659f6bb50898902c555af44588aa84812347722d6e5f825dc699a2aa14998a24d7b14249adc634d40df3717f6346b15461f683b142da431555b044f9125f84a4bf68a4d1533d665592a524cb24c7f33c9f28cab4c8e3182cf455424e894a0a9928c9f112ab1669d305b20f246a64950f2379a69d04f5ba2a42a8c9f0795193ec10fb4453e6d93a59afd8a274a318d276a87d9334924cd90e34cd154c5297da2e459332d08323d328b91729298cb5f6654156291)
(br 47
(br 72 (br 136 (k 5 8 0xab2dc752348791a55a642665a34cca46ac44193a46b14a1) (br 80 (k 5 7 0x19e751448d0ea2891ad90cf3a86146b444f956d5) (br 108 (k 5 10 0x4fcb6cdc95c9c3148d5396655c3c93a1f1918a609b658c5d150db53a464acdb5b96307) (br 101 (k 3 4 0x2649d1b65bb14d5) (k 7 19 0x8a97efb0cf29c9a449835e4a1ca55b33d3345562224cf22eb1188b133d331f93207727c1d274550f0fd8a1c667934c5225a26acb45b8b1264d109ec596d943b894bec8b1b65b9dd624c9a2629ab4918a93a2a28a4aac4c1344d53bcec27c8f588c1538b15994629c7f4c8a329cb36282e8dab1265aa85))))) (k 8 19 0x1154cccf5092a205354ca9cbb03fc553350afc309b6379029a861204b7264a37184fc40d6d424491e71c1c9fa4f055d8a1164612249967af4102a793307465175091e6594e036adc354c902a1415195d851484612057a2053a12d8394ea14c5218a8bea9e1ed902299c559064796c8b275022886722c9db88339164ec1c27e0e51184fba089ec1d0f45662c50cf509464a82422daee0e2ef0745db267a644cd428114650a348399e955b93a2dd0f62883aec9d07783a1ea4b15563157ed1089518a32152a5f88aa1a7cadcbd50890c5496a9265b155626abd33d4ec1))
(br 42
(br 72 (k 8 17 0x14e92d2d5754d79514346ca65a4686cdc6a98b4d12387a5eb34846898abc862d94cb48d0d9b8c13169a2470f55c62d153f598d1264d3356421a28d1a24cc64c512ed310f9fadc6e34d19314839f6b711a8c9a66296e3711ddc286b1304d5314a1232628dd0a2c4c5ae92d32d111425586b1dd4e47a1696354c52c4c22c48cca468b8ccf4bd8c3b996888d9446de35493254992dca12acb121e97a7e5f91e67acc4991e3b99688d8e966950513319284889276f308609573763c67de4b31150a3554331462acd79182629162b4f1424c96e58899354b1278d5314a1ae8d52c4a1428b1308992cd4d4862b3b09750916479aa6892a4c8cb62865926a1264c55b8d1254c13156634d0514e60a356327) (k 8 19 0x4b926753e43b9f28d2056e6a8e35fa841848b1fc30b3c9750af429307454fb43542bb23c9531411e65b64d13156e12ed12047d8de6c926a15da64689196098a364c548c894366e136922f4852ec4f33c8f1d9235ec2797f3b62d06928c13152aa31055084b99ea1142896a841c5ebc88b7b0c36521f4f262cb5e92a17f0733c7b3ed15628879f6bd204cf60a9c4c4c122a6e90915214bb21f79176bceec192525dcdd21bb8c52df332eec652c852526120e3797e86aec60c569eab))
(br 37
(k 8 17 0x33d421b532a726aa32ec5da52bf0a12654e24c4f2dc7923ca3214997192711f073ed7612ea123ca72659ebd09d40932c513233c3aadd425198a4e91a41d565fb444693a06d83a649d2356e2dd7629d7a62a36314bd8c8a7314bd8b8234a750c14c58a89322c8f23446a9c9d314bd87b640413aadc8d12ebd5084ab8c832fd46455292c6c55586358d353147f4854ec108d5391e5195620cab414634d5662dcab524558a2599d455a3542126a1254cf24e8c8fea726a8caac4aadc53acd822ccab4e8653ed051f64badc7f2ac5989e358ee1f8fe0fc7f49d4e8d1073ed4ed32fd62233371a73f16653c9c5bc3d170e356c935b9562659f070c24bc34fb6881e4bf59a466099f0f45c87a465fc549bab64a94f071665fbed8a142518955897ed30cb53c9daa91)
(br 32
(br 72 (k 8 16 0x23446c643cb1433d2ed320eb714248d2f45d1b11a8ce052ec98d9446de365294ccc5ae8d3234b7316961352688e44a472d55ccb4449e1fc8d34c51966c542d8c34cbf2acb79b93a598d91dd1132c9e4147ca22a13086b32ca32ac455e4b34282cc6b15d2c8893c85c992d2854921e8ba3282b644595650c4427cb79b88aa293a59d5ede5e45facc9d8ad3c2dc5397e5b93a909622ba584fae8b13089f28cb342867acc6ade49d4862b3b1a26098a142d93049d3156e22c65a64cf598269a662cb4652228d4156327) (k 8 19 0x1824ec6432c9d5597e3cb1440a34d320e9f996b704c8e44e932638c98a469a69a88f32d6e132291343b1c6a733a32b070f26eaba5e9ca4699c651b20f17062a7e0e5f881174b787a2efb17af91325593b054344636c3d8e53509c5d2dc27db69189f5ba6a2e88c1f631b2628c24b549a0830af481364d5988a32fcab234c5688b72aca760885365654e88d314d126453b049d1bd3c6a9765b9324688d274bf6884c902a72ecb76285b93c7c984852ed7a2dcbf29d833b14e3554229d3a6891a6288ca852112e4fb448d274c55b8409f290a9c9f232a15e8a129d8327))
(br 27
(br 72 (k 8 18 0x6f11a8c9a65bc3ccf59c878de5fc1c5b9a73f0db5397e34d632f1794ad5f4451a3063243cbf1e4fb6286157497699075bddc57d895ed43468c18c93d628976996e20e97a7f4b18462a145bc5677c71494fd895ed43469458c96e699aa48d8a1b6a597f0f59c95cfca5c1c8c9a662cbe77b30d9344cf4a51a9a9458c853c3d113ed8a41d175b95d25da79f09f33d1a8c8bf1e4fb629a65b86996e448df0f33d6741c4698a8ccbe778b0bf2ac88a75bb63cb114e55963372ce962c4ab2cc576669fe94c22cc61574a5a664fb78633150a1628d4d4b71f6c58ad3c46a428d86098a6a93eba0c288b14b7b78b73151b26a46911629aa4fa5863234b74b8632c4d5222c542d8c628654148d5893a4f8b127ccb608c13554223c8332d6e18a4696f0f33d3f23d6727) (br 147 (k 5 7 0x274d5344c520e7d98abb0814854e4bd423653ebd0755094ec1) (br 167 (k 6 13 0xbb081504a18c88f5b8612044f46af4d5102992742750230a82c526ea48bb2747665b44315155596e5194ec1) (br 157 (k 5 9 0xfb14e5e9825bc3ccf08d4559e29e1e5fc1c2663246899274bb629a72f13f3f) (k 8 18 0x286bdabe8d0ab839f62661e4eb1448e6ec7af24ec6441d4e5fb4c6588f8390f9fadc628996996e1828d13ac52dcd3878afa6b374bd3348e328d8ab2dd078b8a12749916ebd7c86296f0f41d177d89fadd1934e0a3061b6311a2ec9928ca72758a4cd454b5398c8a76992b5b81c8c71921e839f6c50c2909026c9a24c98250a353534c3ee1e99a2eb7b1f1c50d1a13eab264a3274a72ed8a4aca5a5691cdc4ce3d792763229cab6996e3ec50c1d7f4dc7da0f4909e4f91e3b1f686c942061e83a9c87a5ecbb1ecc1570743cfb628658c2c5284d92f4c1469454e632344d96996e3ec50a5a6c9353710f5eb1e9690f46db2a71f686c9434e1e8296ecbb1e7c3ec4ec3d8a364d1284993051a274ab8c9a65b85b9c70f33c91a6f0718a9a91b2f45ec78b)))))
(br 147 (k 7 15 0x142d53441bc811fd4e2853ec120e60b1432cdb6c88b6098ab71054c9424150f3eda21e4fb6288d60acc969f66989925afb3292f3051a82ac41d54212ea1408c2469221c7076893a7c86ca7495284f95383d99e7ca9d8a41c83bed1509ba856d29e0e8ab64c55d89090740a9c20d9e3ed762dc9932dc699a84284619e98a6ca7d7a16e46a8425d42bd12667a9d827d) (br 157 (br 22 (k 7 14 0x119264f93edc69999e5daf4509325d97ad9314678c2369764e97ed1041add7b18d353154653b04a1a329a96e4dc68d35212329a96e4fa585b56ea1a6a4fae8c109328d4e4cac4b34850a2ccb13090f48cbf20efb4162a91) (br 17 (k 7 10 0xa11aa4e92a62a9c90902508c2bd14e23546c10c58399e06146a8582b70a18397e8aa0abb19e99a521fcb7b79194d453982588ae961f4589672918d3f428d5284b724ab1308634bc7daae4ca5f814a459cfe2a91) (k 8 14 0x19ea132c8d0da67b449d3144e8d36a8992058aa71426aa2a8298abb1426891a62afc99a7228c51932812dc9e0fe97a84c21850a27f055daf45e841af69aa351911ac5518a34a8bd08a5ea856e24ccf1fd4ec11b267a6694943465352dede4d4b714e6a98a234c5608fb32d6e588ae96354c52cc82ac4c2237371147dacd2142883285052fc628c146c3d2933c4ca673f18b2f8aa44509aa31492cf48ca8b2921eaba5e90cce9638cfb16261b7882986ba1828d4d4d534d193150a1828d4d5192dc9e2353518258adc88b162a0995b97e4eb445d97ea109d5b98a5db64d50c298a42bd26a8c98a3d99e5e8931145d2f56e53b04fa19))) (br 167 (br 22 (k 7 15 0x2edb25e9f2a10935093a62985311765f95665b445194e55a6ec1156284cb2f4d925298cb5499b899354a1344c11f62f16f1e3422646b0733cf9456f23653a3044f21455984bbb18c1a288c6ca669493f43c4c9426a9b294d750a1626ad74c2197632ac65a7455cdc5f99e47acc9b88a4e856309563156623a586c858a0e853124f50cd15365a8888c96a4a88a9293166a2d5ede18b4d2cc629ab792762a91) (k 8 16 0x17a2edb2a111ba4a5b410615e92a4e9aa6ccc4369565d97ed11265b92a56d49254bd518bd33d4ec1236998cb44465a758f4dc5facc948ae71ab69993e96315932c4ab30895a4d57b78454dcb34acab32d0a4acfb4c483b645bc151b8aa44332bd9891a408c24a9324e8bb205422f5496a85da84614c5b22fcb768850a4cb72545ea8ca2b1e9ba9d8244488dbd572526ccb53346c3e4b3ae9844ea6e559663452923c9e284b32acc34b0a63589e3f8ce17ed3464c594a7e478c6850c69fa5247c552223)) (k 7 17 0x7732d111425b956611b67d8f76f15632d1127d2c628c594a7e3191e851aa3692a4688d5ba5c13a53946c518d5f1571950cd32de1e34d432dcf98b83f87b68a2e4d0db48e6e291a63b177491763fa9e0e1026d8ba5bc3d2355c2f53e5fa1e91c1d177d88d2ac9caae8790748e7e99add1934e0a156d13061a7d))))))))))))
(br 134
(k 0 0 0x0)
(br 147
(br 94
(k 0 0 0x0)
(br 62
(k 7 14 0xa14147f2754525441c89498ee12542c9082c1d324e942d911a7c93e415b2b70ea46a0e9ab14629074152650996b512e3e4752353550849be5352048d9f6c953b0453a92509b242ab47c87da468da0b371424e9b2835255a2b4932549d27d8a24cc54fcf95a982415214557687)
(br 57
(br 72 (k 8 18 0xd13142dd1e6292a1f30f1a664c45074149a34c4a912970e88f224c59e895314da1113f96e8f0fe45a54ba46ac441562c127c649b2364e360a849d9f612c6b3ec8b284da1b4451d4c5a6aba1626d0da45354753167a24c88a0ab13249a364359171124c852e996a72227c9f68ba0e8285392ab14a48cb1483ac2e396afa41d2141519b6853ac4e3316ba4a4e30ea7a29c932e91ab512a2f24ae9a43a0c5897c9523337132310fca79688aa66b13148929cee29d0a41c8f4ace353c8cdb4a7a665acdc951624c8dea788848d328ba6653c44a690f1511b196c84ee530f4844696b1112ea594f91c569238c8936542ad) (k 7 14 0x10f4fcbb111415155dacebd8f68f0cf87a0a13b679624492f0fb78d699a0c0cf25d2d9bc45155697658846b6d8b1ac8b2c4a187b8c4fd4f88cac5891e648d9215324b93f9da9220a87ac5422c53e21e9f4658a2c4c55a84fc5521465495dbec4156a60976cb))
(br 52
(br 72 (k 7 11 0x9721ed127c4c93e4eb6426a82a346d50b04458a64a93e49906c51424e98a1b49d13a3cb1532415a213a993e44ab25f6b313a24cd19489d4b51213a46913114658a25a46b1b29535073e5c6b510e4b966688718fe830fe71cdc628ff494c8cf1c682a567da1c43a0db6096959f6830e333d06db1f6b334d6e34daaad12e6485d419714c52a4b49722ec92d62222f2d46d15444b594883254a7a6669ab60ab1) (br 125 (k 7 13 0x264ad1661c57658f5e14265d1d734df3e8f0e241458c552a26b1553450be6da9b996a4d3c177a74a62a8da422d62f3f07f56942415231fd62465769f0a7a329ea6f2d214d9c19832b96d5268e998b33254d2c5c70f) (br 135 (k 5 10 0x6d9062d8f64591f3703191adb56962e314f2d51635acc13ecf1de6f3b) (br 124 (k 4 7 0x2e69192eb320c8ba32e327682a3737) (br 138 (k 4 6 0x53d4934d23099599069599705) (br 139 (k 2 3 0xcb2d52b) (k 7 19 0x5d8f6bb96228ab337196718aaaea82adaa6d648d27e4f91a3b15a469445a94282a6a5beda46ec4a9cb66e2deaca5b37a784e9122eb3d6f53ca3aa33f958e34a53398c4426aad2766f2127a95a8e51e2298a531b13a2e91a56a5aae8bb2d60b19)))))))
(br 47
(br 72 (br 101 (k 4 6 0x11113a509831513f0f22ad5) (br 136 (k 6 12 0xb3284892d4a72dc4c96f5315a5b96af912e4ccb5a288b138a722cb54a86b36c8b3fac4589326292b5a8b5599ec9f29e5aa0a9ba468c93e24a62c66e28d) (br 108 (k 5 10 0x12d2361f294d51b03ecca56ac56650c550520b190b11ee0a98a3307) (br 80 (k 4 5 0x324d514e8d2b46a91a9d) (k 8 19 0xb327c25562689324f94e568c929c9f2cc8ba868ca2a36e1e8292383e3c8a8db879234660fab22e7dd5c9a2dc8527ca746494a5468d142a2cca727c415075896e4f9344627ca72b47c9055893e2cc9f2b4f64d1885896efb2470750d2b1fcb4215f63248d15a850fe1e90853cb5154860e09f29d0afb8dd24539f668a4a1f64c9a2b32b4a72249f428fb50d2b2147f3b03dc3d1b41ef620f7b96a76166698c6ae2f683d7d3fd38d14cd0f4fe4622c632dcb3a78ad2751277))))) (k 7 15 0x8f32d2b0cf9ba571b050d64949c72d5be6e0cc45234de0a67f4fc9f4b85d19671a9f592ce8ce156f4b64669c4495c5c69a4682c545990636d0546e6e8b89771be441566a2a62264d9274cb2852b4cd37478de1054cacc8291eb12d49d22e8c93a2ce2aa1a7835977154851b45e7e23282aed3efb0b34dd1609971906ad27cb56d8a125ab12d5f63ee770f))
(br 42
(br 72 (k 8 19 0x14d4d5791625a92b9517b32cb52572a9aed429d626294268e14978f67c88dca44a8eb1129b2516a32d1505588b1409345aa0a648c5354629c6b52dc3f92ab196eb44a98a29cc5132b30c927aa682ac4b79682692ab14bcf90ee34978f640e745096a628314b538c5a7f1f26a94ca1ac2a4cbd9d2551996db4255a72d56229a5aac48126d748c8b13e48126cf44ca7aa69825a96e32449ad5625d04bca62ea9c99649a23254d6a98a609423e56e25c5119449a5ac9589b41754e329a2659aa6c9325096e2cd8229d6a4bc7f305628d11a2e8cf7c9aa34c6558932ad) (k 7 15 0x599964798a419129908d59a5497166bb3044c92e49ad429aaec3d1b45511137968a3054a8e32cd2e23d26b116665aba3e4992c67a354b11e8955b96a608e32c48932cb73051aa10992c4d587a368b89520d498a937525f216d536464496b371c647d3c50a325acae22ad))
(br 37 (br 72 (k 8 19 0x1c6ad304a12cc4998a254d1354c5968589421fc3d3f33c6f368a14e92d21549364a15688d1f6a7264b32846c942ad2389587f2d1668524c82b6487a4246a3656d24379112a2c49d235666096e5255a24a94a32d925f571b3490fc931926090758a17225d21e13b52d4ea3dcccf23d6627a99d2cdb1ec8b11e0e415199588322c46a7eb37ddec609621ad4e4796e23c47d2d2b1ad6643c631dc8769949444a14594b1ad6b33d2f46d2b13c7f49d3c4792a23c67a5cd322d5a4453b364934e9822b5425ad4f344fb59c8c4e95a25b0f53d3f4bc5890e5ba3c9a4447e1c653c3c3f1fd2629ce350ad42524b94e992dcd58785096ed5cb5238a88d8ca22cb) (k 8 17 0x2849d14256cb4a4996d5183171234e4b553d664191143e6e53d0f4e5c665842a3c7f2368bcfc5b96b0f7d88f4dd4f29e87a72e3222cb11e3fa7e2d61efb02882aaa88a3292a9eb320ce325a6acdccb11747a7e87bec336d053255711fe228d8cf53cc14be328aa2e237372cdf24fc8f7d8b33ece38788d9673759c87d3c419672b19287b8ca7a1efb27e97b2c5b98a8f0292b1f27da1f3715a88d252532c835909734c58cdd4988a4295a3653e3238cb37c9f6274934ee1f4508d5984b69e9523c8d25d39588b14e846e6ea4d3d5b31)) (br 32 (br 72 (k 7 19 0x194b1214b50755893e6c9a26a98a329825084c9d485315663153d38d6a142752d485075144c6389343b2d1825b9626496a2649f2a6329a641ac4659c6b5969743e49f3554e5b9665887c9aa58996a725c9f192a12ce5a6d14e4c9965093e6a89f629825b96a4141f9fc9ddc4c158a348a99e4496e628d15996a58a744691e678fe14f052d48d8887e14eb136d0a4b4651e5b235542ad) (k 7 12 0x38d2b06b9fbec9eaaa8c9c627c3b7d9194469f6d1b24a53187a423e632414f98d96d144a2aaab6d64459a25acb6233709f9484d8aa428d8ad1748d88d245a9324793e7112e4f8b1509763e56b2516e509665a982cb)) (br 72 (br 136 (k 7 14 0x970da2e91aa72649508932d4e9d27c4690664adc5396ea114e59b1454d3729d32678b77c8993d91aad09f51c992b49d2358a5355d2b48d9991922652b504598cc52dd1e1fa7e4f8a7cb505324b5a291a0f64bcb4b5112c948d053f8c9195052d4b73152ab1) (k 8 16 0xe350c4b465c5e5210a509964aae31792bed2119229cb727ca12649d142b52b5f31929e494bcd0d4f96943496962849f2dcad8c94f91822ebe4793ea72b450996b7276aba5a6cac4324fe16eb11ecc947acdf71513a9890257460a5298a42b8a4b4d468a72d4ad4c81fa2cfb36c7b648fb14ec12cc9f2dc99274ad2d5f20ba4e91aa72b5aa0936496a46ca48ba8a3ed4e9794f4acb44ac5424d167dc95630f10a9e93114eb7ac49da7e9789e47b8ccf969339a896a349728436d4e3da66a7b24a6a6afb8a8af99e4fd5d73526420f6c92349ea66f98cc1c36cfe37a5e4f5154a47d96a4c94eb133e5a25623a46779d859a9c9f2c50a266cf13e46a9c8c91a9d5086792ed320c7b2ccb12ddb241c53c65310d19ea3298acc22cdb46d4e22c7f43d674f4ad2705)) (k 8 17 0x246a796ab320c87a23372228aa2ea7a1e9cb8c88b2c389054a90545cfe38cd98cbec2cc9d2845dad497ac4c1319412c4f95b894ad49f256b1698fb62925465492362d523176225ae1f370a188a1e9cb8c4aae23fa32fb20a7d96a9ccac8ba22cb21e9196a4466e465f643dc69c9976d05dcdcb32684fcdc764550f4452aa4a4a65d3c5a16a4f9765898c7c962b716a58b4cc510f455197d9411ed532c622828a17c8b40b5908cdcce332d4f2de4eea299cdd49889118da560ee99cdc479b74f32d2b8291b7d96b4ecfb87d14324d934566629825d84169aae91a96a548f21e93588b72c53a11eb13053e38c6aa5b37116950ee835255b31))))))))))
(br 138 (k 7 13 0x15910aa4b25294d51b25b170c4ced534bd92b284eb26b21fc8d1c5aa2b4c59ac1c4ed174bd92b28b7466b2234716a95d13aad94c3c1d565648b1468c94d48d369b225ab8a34bf6285bb248d3153a2755b1103993f3b277477d8fa45883ced4e16249adc56c66662de1e53e5f05) (k 8 15 0xad2748cbec6ca5aaba32908b110ac9354692749332df3170b1274d9a6ab2235aa5249d2bb2d648cf16e46ac4d516ead275f22b47d29a4ea4a2dd51106ba8d12e7916ec9948cf4f49d38e42274b293ac919696a048d10a5693af98cc3c9a897267234bc999271715a4ec65f20fb6495a7cb8d3d2973390c1c5588a40a8e7191229d9e266a39c72d0ad1b666a39945754b99a5271a35622c52a26645a0c46cdc46db4a725a3291ab1255b20ea4aacb2d0d28d2526d648c0d954b515255b54d165c092b4fe972d628c96352926694a8f4b232614ec442151a33da65b92e1f6b133c9d91a5e959514d65229733254c92969d88842cce3305))))))))
  · exact (br 98
(br 94 (k 8 13 0x27c8d1264fa2457aa4398a73c86923c9b4e95e1cc4f0d2852bca29c90f61435145534110a214a724cf25785f4dd2511a1950a515254e9e482156851f44690a7f1b5429e4af28935594af2751226a2595e5128b1926f412749b94e9290553310a2468d21e4a92bc46d96622a4afa0ac2610b328a3a3295e4749f4e885195a5475411f49d54c44be8b67fa8a348daa084f926539cc5517c328654f95a27e82692bd0a0ca8918552b1) (br 88 (k 8 14 0x29c495174550a9f2a49b0af559c64cd2b16ea3c8cc690f34ebb3115739b29255551526e92db4b6a4b9d2ca8adf62215ec6c3d3316d429fc2534cb5a0a34489362668aa44b621e46a44ce14f1b4ccb4afa3291a913989329c91514fe21e654cd41548890c7074555e4dc48d15a71d055a3c46e3a81a7c32a8241cba934293769849a147f2bc451957d30268c7512224935a8653437d48cf4d683d46d15beb2a14465554b59e89f5149ba091a6d09e8b488a5691df48d4286523522ad) (br 136 (br 40 (k 8 16 0xaf2acb2a4b035bd15137489255951246d2338ca0d95254551a224912a43a11a712a45a2d4af2a47a2d4a92edf444a82069a5a068aa8c8d8f655892852bd1a4883f9a657a3491168852ecaf1e84f94eb0a349a54db44688510a8aa8cbb2cca72bd4538871234fa688851cc7f2ecaf44883e3da50e34fcdc872bcd2acca7488448ca42922b2a2b7d2674154c74428aa2e8ca1949aaa2a0a34d211a692c8469a4af308fa2dcaf38952cd) (k 8 16 0x4293aa9104491844e8fa5a9c415e87df5a55a63a27d5a3ea241dd1d9b8a39245d9290634c732bcb52b6b8a8ce22bc891fcc22cc7b0fe612249a965a2167254d5314547fc1c1dc59cb8db9f97c7b48a3430ce21467122a838f691468b4274b51cc17c894f9c51a234892c8c21468d2d5a2224b5548e415f1d448fa5a8c324d5a0fe3988289184135465a9c483a62598f69fad691469140b5b54291d4e93f505654d5bd2ca9a95b3115e81a7eb326aa0a628ec1c4ea251a19aa4c951d4d47a2929aa831d5d5453282628724c7f1971aceb7a9d0714e9651e8ca892148da62b2a8292a6a26db451b7a2caa3db439e3662082a32746544a36aa24a9d2b56a69)) (k 8 18 0x214690ee53d956d2bc2cb6d21f5d34944288f2590d2210b2db58d3355d21e398da9d3495e6131a52591256b88ee57d56fa10b65524afb6898a2f0fae9c4b28ab8ff6d63451acb5d3498d3c8a3334af26f713887f1b4c226e38c0c1c4d2b2a92cd674ad1468ad7438df6a22ae3c8e2850e259a4caf19a186fa95d2682156a32d5a228e9fa761a5a31b2bccb8f268bfd2335057e4519232d2ec4794884dce228c913c8d28a91371122214689da2a448d28d2087d0854f8855195e912ac29caf48a34a229257aca4ee44792e28dd0b022329112699a763ba35a2524894e4afb095728d3d4cc34842718a338a668d09d95e713488a9d2a6820af4e89d3c8fa4495271057aa4e25158434926a4b44bb1d))))
(br 138
(br 131 (k 7 12 0x21a5593aa526a8d474a59771112629493b09622951d2c5724bd334ae1ad324455858cbd2b86ac24fd4b40cbb4e8429fc9116d3b54972db2de294b186b3ca3a928ea6a98a66be903595495ed3355d3ba59496057355c9ac0c5ec9d5dceebe4753b7d881545314d632d5) (br 139 (k 7 16 0x3c9624e9525cb6c477223291a5cb3450d4babb0257a06d5222cb2569ea1a65962a12569edf42e59a589354454b2c4b96d95752caf40daa65dcc6aca39593d43666bdac68da064ad4f4353da5da46a92b5ca1a8d90dc88cb2e51b4370e4f6fa354b94351bb989ea566d1ab3328e96d32b2b8a9a21b655c54d589435353f88d54a18a334e5723) (br 151 (k 8 18 0x48d1b46454606b1a322bc6799ece53c2c4a169aa28ca6b6765c8c987774394b5bd1b237672965dac6b7ddddb105a1925a6e1c2d86cb3b0e5330d2e34d031e4672ec9d1aa8197286a364e9b481a447f539650aea12b659696afa3da41b665b4ede5bf26b193d536060fe2dc0d930fe4bd8d764f5314d5478d92332e7f8d12667976276d34fcbbb3865b4d1b2ed4e2369f9b5b720d0e317651a6a1a3dec818cb3b971284b1ac561539054650e4954ba3ccc9aadaa8a461732b536be48e9e9e93d8684e95ad532e3357) (k 8 14 0x1472c2868856a919c58889963b63c631de9f3355c9724a5eca353aae267490a59dc65394d53d4968f1b092c6c4968f335dcfe1c549ab97f49632419972b0975296e5c95a26238942a529a9aa351d2f68dac2bea9711669625bc52d851b14a5bb8cbb23a56d4a9d2e44e9565ca36b16d9514d42053a4897258a144d0ab91a36959dc91a969ac0c99a96af6a95f222afc6d0552c46cd5a48a186c8c38c8dd244d96e83494ff2b679233ec88d55973f))))
(br 103
(br 93
(k 7 16 0x46d2367d073f8b6bd94690a85330b1a3b2ec3aee83907ad87751d77928a2dbc7f9bcec8ea324850d09d529a25494282c66fe1ab2146c6ac66b6354a12a4b1b6d947fa8a262a52b4b12a636868b12a4a35163a545353564a136a8a94ad90d2499a464fd514d66e4dc9bc8d1d8385f51d3b336623fe4b1126a8c9363f9a2508a526d52cb)
(br 75
(k 8 15 0xe2a4a4a52525b7cac95d2d6329c6aadea2a1a7189b6957721c43adc889875195cfc5dc871a6b7a7ec395cdc9e93d34d3e27a568c89b8ef8f0efa32932b36e8e4ac8c9a69f36ede2564fb0c9594e9baf89bb0d6321cdb26eae0bdaf89128d11549259ab0c54a1c92a6e7f1b186c1a4636c86c98b6398869b757b19354645e996b2a93211865b24557516961872b59c7b27cdb6984297a53df49310ea1242cd8dcbc3590e3d9b64951d4344097a46db5525b51b4d836e5e91d8c5265e92a22919cc5492c872629ba894b5cd8b4dd6e1974128f655646da3643cbc9ba5f1d8cc3c2978f9b89b52e46a3a362474b46cee6d8bb96e34a8b4b5be56ff)
(br 105
(k 8 16 0x27c8524ce63ea0446d45889a49aa9a8d41449a76889214c5118dac21ce6e0e693215112251e868692151140a9434a0a5451a126889cc8552a445e5519daaea49614c5210859db42c6a054a5946121522d504daca69398ad2448d3f830a44ee10ea511292a7c409aa910d66da9d0a147ae9234588ac4102855291e889264d8ee2353e5b89f23c931a549294a8c455acd26e9293359458d24ee1949b9cc8123d0d4293155458aa3374952b23b0788aa4505654d51d468698884394f1b4dc9ca9b0d52935234a54454d225794f50210e3da1562a1)
(br 135 (k 8 15 0x29ccb2668ec950d14e86c1c445028ea0a1ccff5e87f9271b56c4fcd74b1ec54b6d1b6d4f486a4a41c8729eda9b0f6a59b623653cc5334bc39c8d0d41d529e94741c7320e5b4ddeca0a769ea6e4966648e62292b3cdd6124ad55165e4443f9236f11a88d2e43511494c64641e669e9234fd338e9314350732e424cd4736d4b32e4a1674b4eccb9badcae8bd1a4931f69613f3b32cbd398c22f48d2951d54852a3aa93f8b39664fa3abd2853b5189d13aae94254c748d2052319) (br 141 (k 8 18 0x20a38aa49b4d5253fd2f464599393fb1e0fb6eb79b738c9e24a7f6de566d85b69292a6d3b9f89f89ea31ac7336c7b1fcb33398723d3f5bc929fc4799c4e4648d0ce9fa3c4d4e654a727f24cee0e292aa482cd49b4650f470fe4f87f17d364989dcfc9e24e8e1dc42ade7f1b8308e34ed527f3350e1867f27cce15242d3cff51c3751d5c399461cc42aba5e9427f11a3fa8e6a2b74526b574cda528c51e5d52284bd8c82a5867f27ca3afcdc27c549dc4f39946a7) (br 81 (k 8 18 0x12b41c9f48c959869da467f93c526569da466714921b47152ada8aa8a6b079595b41e6e4ed4728a6aa6e4648d1d7fd5c4760e9286b12c9b918aba4b4f51cd1c1e579f033a0f579595751e461519594e91d5e6f9320ea7a8e92e1c55e562ae4fc1d4791dec3fd3651cadc1d371d89b52f6e26c3bd189b0ec4e067a39fe1ba0e538eef62f69b319473fd072aea4cde573326a98a6692883a8e6b52cb726e47632aa4d8f6ad85b9fd5b516564ad4b9b90d28ed55c5454de473f) (br 165 (k 3 5 0x7b31e1b96ccb2b6db) (br 171 (k 5 9 0x32d3a869c6a2cad374bc4d92b9c89acad3b36ede26d9b33) (br 177 (k 4 10 0x3fa6ccb91a1a979378e8cd908b733) (br 153 (k 7 19 0x7736c6316ea38ee9bcfc4399653a6e839379f9b76f2eeafa5e1b77f21b2b62c77a38cb5b8a49eccb9b863839fc21db6959964d81627318c9b4e69edb4ad5f3fd6e53a0e4ae6e371063d8e66d96f4dd3f1fd964316e066a6d6e3b9c673a394e2329b1ec7f4ae0e2ddfe32c7b3fe6e4f082d3cff4bd074df0e20f874dc6e9f866a734727266a8eb71873741cfe5b0b76d8f66594f2dd4741cfe67) (k 4 7 0x51d371454368e57eee9bcad2f)))))))))))
(br 113
(br 101 (k 6 10 0x23b2b07f2ee67371760bf3f4bc8c1271d48ce23f8a5548a5504b52a6330f137db943464a987a7eab8c35dc30c8752a82465ab574444de3254c3d2f17) (k 8 15 0x48c7b0af4e946569725f2cc4e8f29ea1a285113d8a15c481444509c4d222e9bd0c9ecd63a46a941735746e2e27a8ea4692d0e1e9317646d3b2ad1a43ca354a7c99a564ad2346933a19672468dd5c3d8af95a36979f92148d6d46d3550e8e2a258d253b9b8b2a4c91a6e8dd5c1fcb655abe1e2951d16b378c92b46c1c4612053a2ba8e9c481529724896285051aac5b56eae8de0498a1a50eaf738bb5414b3355d5e5d92e55c57d1c508e62f95e8dac6970fe4bade7e56c8329d1b1cc294b52a4fe39a233328698cfe2e24a28f4b99d44529fc91846c46627d91192aa45295250c661edb27e7d88c8b53f8b7378d91b4ad814ec3ba6e9d96f3f3991b55c774445b19b9bac6889ecfb4b93f26e97a3852c644ad2f575cc8da67118b853ccd577f84ba672b24a8e9f73f4655ec3))
(br 93
(br 101 (k 5 9 0x8725c9f26643b0e2b9212d47f4b831a950327d4f2f12397d3c4bd1d4f5335294516d214f53f37) (br 105 (k 7 12 0x4291e5cd0343d9d8715c6a90a5093e98a9c90a5c81891ac511a887fb78b19ea673714e4f5339bd3c589aa0ec632c6a7b6e5f4710a50a061729ba9541126d5909374e5334f61a21a9ba95413563236e2236e3b07) (k 8 16 0x275510fe5489d4dac44e93626dfe930fa4eaac4b88cd9cc3a5c52902a79792fa78a52c5354168e4850d10d52a83191531d16b118384754a5acd492aa5fedb0ad684b540d1240c9b4653a50c9b58858d24af23303c684dd24af40d19c195f5b54324268cd519bc88509a42963491feaf26f03b784ec8c9ac850d14753d3a52a1b19b282b6328eabc18e0e934942b7078ca6b3b26b4924b034de662754d2b45690326d3b234344e9725aa93250af4ed034dd3a52a1a56c66a2d512ea38a316ca393d5254a4f9336a98e6a0894f66a1463b944a11ec974449da8a948710eaf8ee4ba8693388388f2a510d1e54a8914a49a84fe2949f24d36cd)))
(br 88
(br 106 (k 8 16 0x2074322e9ca6cd3049d7cfe46d2341d174d8ad575a74726629533698c64ad254cd37a10af45d3655e8645da650c9b34e679723669925ae8c239b02c990334e678d133a195724caf207334d9174cd0369e0c25caf4da866989b52d4334e6779087cce862bc9f40da64951b48d07475376f0fe3889d2f50d4d9a76511d51e8650cc62bd334d93729a2eaba9595b4769d6c6ad6f19d931cd7b58d4b4cc389370308583a6ed391850e5f415153729aaecc533878bd2bb414e54d4362e0da911c45aa069d5564b51) (br 105 (k 8 17 0x12521e97a570d51453cdc8b92e5651298c6c91a5688a4a8b92b9b9238dd1c92a3a9b93d50489495234c63686e5c86a6e475414c636a29372471ba3e3497a2283a2e9b9258d93740d454bd3149498c6e7b8329a9291d4951b4167b7911d516d29baeea6a9e5361e4760e4951ba3dbc2633d8d8855c8852461b6524a8da8a9ba0e4bd1b4de8f5b10a4891748d254ad4f1530f2caa4a5e95c1e1a43e8a214614c4a94e5178d94923b119bccc5b55d4f49da5692a7a492b288994b99b92b2e6de446fa2da56c8d254f454c3e8a48d3d4ed394dd2b4961b51) (br 86 (k 0 0 0x0) (k 8 19 0x4fc7340c40e8a869fc98a4ca724a57a7e16f252e549878a98dd1caf96e54931b690da8e8491a222e5513fe4a8ba628da3b97097576ae4be1e9fa068de344fe467fa1e98a228ba568ea37832865167e88a728b93f95a368ede440e4688a5657e368edbc57a36878a1a92869732345c9fa972b4c6a36525e95a4a8ba6248c515530fa3d6c2e4ff8ba1a95a4a8ea373d1114ad1d43e8ab784ecc4a57f94d504b3a07238695f2a6373310d9fa9622e9b2a6365f46d2750d51531879174956352c214a9918a2d364a8bc0c92a2f0fa889bd350d1031b4872951aafa864da749c8c2819fc41d1a3d9124393a234aa4349d52936a911a4ea1a8599871142a4a063b9b487a4a8dad4819429d0fea1a167ad12364783290b330fea2d1d52545474452ec3))))
(br 83
(br 158 (k 7 16 0x6191b4665e3432f1a27b30eca4dd452ac9d43499a2f0f0f6619b71bac8c327d2f43e9aa51a6509964ed040d3408f3811c4910f361122d152881244714648c8f2d136d3aa087f9563fef2afa954230d731d23a26f1b475a26191d659b70512e81a36214b519c7f25c97a4b0365986bd) (br 168 (k 6 14 0x97a827fa869da6e5ec846a9a30f434a5957174951114a868ff5150d6d9862e5a62bccb2f45ea15396a8afa6e92d345d56449b5535415a333) (k 8 19 0x46d3311148539a6a62838ad4351dda92f2acc32f4db2ae4297ad5a38db2368bb546999632cbd215ab3327f2e344c326ed3156cb354699ab47d08972a533c68d545cdb117659a66a9b632cdb81ccc9fc1a241a3479888796d55d63585595d667a12238321e2a50399e369a344db839848e9312949741db64f8af2664da873b282a3a4230af5aa21c894c4a565a749aa223560e4969abb9034748ed348691b9b9fe81a946ac1e67792f613c3bb39b610d4dd1d448db4eaf36926f771b67b1b681d350799dbc43d2f6a9866d8d52e5a653e362f44ea1a5ea3b6911752ddc529ec8bd3459e2e87cc445daa889a65ec1e676520620642a94932ada22966345daa59da6294ff45db6295172acc32f44bd5e6057ac7a2ed512545e9669b6e8f5b)))
(br 153 (br 97 (k 0 0 0x0) (br 68 (k 7 12 0xb5136a521c0eeb69299638b6cad0d24091a8e90ecd0ab2851ad110e839194ad2581996184d142882a04615eb546d8c6688ff43c68c1c66c5eb61ed6b46cdb0d583a2f5b19b91268d5344cd41841eb6c8a949b2bce221c779299693) (br 63 (k 7 14 0x1b6cba0695a1d5f55d472dd171ab070e26a937434d52de7e6893f65823aab5accb9ba1acd22ed536e461c4695548d3449bb54db528a5564b6a8b112f541206b799ad58388ba0f39196731b69599668c0cda9d) (br 53 (k 7 14 0x1170c29e9b48b9fe244a33116146eb6699065c8d365917a3885335031cd0e3ba947b1466997a43dab0709346a222228d4bd1d528a196e5f0d446a948897b07669071b4a50be9b1c42190e636a86d295b608f21d4a218beb7465032a5969d) (br 48 (k 6 11 0xad1225c96e4d95b310e7230bd8b84e3b9ec889a3070b71c59a6a9a217acd36cd1354270d6460e2d5344da0e2d53460e9d) (br 43 (k 6 11 0xcb10d9eaa23dd343ba068bc8c5e95a9ecc4699a29ec1c5b9aa68996354cb1a26a9b66590e4609b23502488e2d532cd1368d53460e9d) (k 8 17 0x1c5113447da9e46d0d08f471dc8752ab6a68cd2f66223686c5c773d90d354bd8390d47450b34bd08d944396e3fd0d8b9350913990a81b54d34460e87d44868ff0b92aa3656c5c775288d9ff411a6621965ec5cf683cf4689aa6d99612f645a28310f5b4dc33a8e43a6ed536c45eca4163a6a88797b2cb95288d1c48d97286a6c46cdc2d9f64d8fa49946b721c20681244718ba6e43b545292697902ac8936aa3a5b622d10874d8e21cd4f5bb2cbe1c4b922e43a6ed516f4e46740d6e4d8e2cb1aa46a3a50b44da27abd564b2c444648d409221bc9338b5497902ac93b215aa88b460e9d0811e4716a88ca8654a948d21da22f4a9102b716e6aa1d96242a51b5b643cff51c669467745c8bd343fd4a4662f5b1f65ba2e65c8c8b95e0b8ee7b1aa34ca368c1d264d))))))) (k 7 12 0x9a5b91d92906bd0e241a94b907f0beb7464b927e9b5e834af45d24c71244875a8ad8d68123b212454acb0409fcb726d7a2834326c40adc718e832d6e4da047152b340893fa3238a9b2f27d1d528a524c5727d02d1)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, true), (127, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, true), (127, false), (102, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, true), (127, false), (102, false), (97, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, true), (127, false), (102, false), (97, false), (92, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, true), (127, false), (102, false), (97, false), (92, false)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, false), (116, true), (117, false), (118, false), (99, false), (95, true), (132, true)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 96 = 0 := hmem (96, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1.main
