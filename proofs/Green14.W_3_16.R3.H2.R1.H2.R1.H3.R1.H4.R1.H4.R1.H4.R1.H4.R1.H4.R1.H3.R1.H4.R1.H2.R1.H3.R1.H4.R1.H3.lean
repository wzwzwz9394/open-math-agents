import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3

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
    ClosedState 112 238 (0x8000008000000000000000000000000000, 0x8c0282080000000000000000000000000) := by
  exact (br 116
(k 0 0 0x0)
(br 113
(k 0 0 0x0)
(br 118
(br 145
(br 136
(br 147 (k 6 11 0x10ea58d7a4d6ca5ac6a7d556b0d731e92162a5d3eaaab1568b11655a4ca3ac6a9a9652e9e52d4faab0c10ebf35eb6a3aa6b1956d3) (br 107 (k 8 18 0xa7ced414e477099285572b494a6a92a2a4a9c8ab34e564e52bcfac49ca8a56d2bbaa8ca0a52958ab46cd39de0c356c6339a68d81865aa54bd5594659ae549a88b92542cd72554fb5154834d52895252915261946b9a28c50a544a4a628faa915661ae65a0b3bbadb5b216bdd7d2b9c8c718c5c98e92a3aab20c29e9db1d56936ccf4284dd4ada6524dd63894b4d1b62824cb31fe76cba1655d3d872127ab0aaa4aa4a509ba5a95331d8b05) (k 8 16 0x11b628c5448c194cf49ed2485916558b1c5c945fa521828dd542d54681a36c518eb39e8ab8f8971dcc527c870bf2c54e51d0ec382c8fb974baacc718e51d56b3a7ae419d634b49d22d668d98b56d1f4ada612a9097ed528549505560d64a962b30b1a390e4ba2eab5ccec6286aae447966c7276bf34ca88a990a72c59e86ccf5654b5396e93db68dd1525ccf6c25046268b3daa852b14dd1ba7d2e692172c73749eb64c534e3e3649d17f4592c74b1929a78928aba7ac4ba8d645956a313b42e9e92afc63d7353d6f9d961356164e55dbdcf4a7a932123f4ba390b27a5faad4bcb85fced290a7c2e8a3db56b5af6a594b5aec653d3d15249ade8fa7a592467687bb854a546ea92890a947d0e51ae4476163dad6a9a76277a71be568f0b14a68e49acd8ec3)))
(br 108
(k 8 19 0xb1265aea1474bf2a6afac6486768e9bc1fd636ba77171299da9663097a7a3a9f2522fd975dd8751ca3b0e870fd3b5c8359438126a9ea9658ae4912964e12d4d525a0aa2495233d0c99295386d2c3264ab1079c094b216b8b9172a8a929ccf52101b4e49d43afe3aab23a60491474a517a5ab5d56831299d854479c085ad74749112a599429096aa555863a2eb38da4c2ccc98e91d5ca2c2ae2a494dd2fd210b92fd5645cf63a27b1d48676475294859b030bf4863a2ac55ac58352d2120dae18e4fa4cb966c2c2b67b538a745a766b85e963498c6d714f3da9d6713)
(br 144
(br 80 (k 8 17 0xcd0a5e24c9a2b328da536d051d3d8b5b187790c96ba4e61b7410ea3b4c9720cb342ca350d9a4ed8f2521bd3dae51d975dcd761d849da961af3b514a2a9f3550d4bb094b516f214f9dca4d5628a5b5d276ec4c33513c38eecb92e30cab6bcac30e7644cc34ec9735e56968ad9aea5a17434ad77595270a769a06599873ba2862c4d3b1a660a5acd14727166d728ec39494751461c9cd71866b966a555d2450cab28e4e50543595738989349ca5d1d870d) (br 96 (k 6 12 0x127314cd0ab30e4e30e26224c566d24a49868996c619677314e598a92958649ca555cec668fa2958a6ecb4771864199b03) (br 100 (k 7 14 0x1ae66821a9ca1a2c7b4ecbf0f6d789a3693085ab4a9a492631c22d26a3ab4b50f645aa67696b0c868ad2d4b1a488712c772b6a1a4cc39da5ad30568fb3d9dac286a922a2b2cf5610d725d5a44d250a2565aab1493e98aada568699b03) (k 8 16 0x2b42c98a818c540ef27927681ce430c711f4c53350247851a065999ac511659ab58e0f2ad55d2440c6a8dd4a6c252686a6956a240d3b3c8c3354bf458ad14f3b1dc25676a78ee56a4ca394f03698d7126cd8d8b0a9a4293e6a986c52546397e166a56a93edd96aa445822d3b6295a61a4cab40c7769863b1579584954f463b765a35ccd8d82ad6a428db7514a8b0b53158e559e49d87724d0281956d319b1b58a245483167aa0aa53944d0d27254dcd26236cca24794e435539699134a56ba8a36a99d8c31529cc750d336069109f629a65595a46c7b2acad638ad5997e66853d3951e7aa1c7423ac54aef256a452744c48a27613343358e55d256299))))
(br 148 (br 100 (k 6 14 0xa72b49f2fc5f847a3ea14e97216d2b5693e96b0c27b3b4ad4b51d2731d868b46c6189f8989f29ca966b4c9ea96a398e2849ca5b054f5ae5f9494f64e4b4bf5caac5dcc751e7703) (br 96 (k 7 16 0x2fc56c7b4f97ecd17765cc749e964f6ea23f7749cc78294749d3d66b0c27ac3dbc7f47d86938ee5f94f1325d1b29e5dd4f4ed9a06b4f9163de5d875de2661acca7a762b54f938a94b60a2e5279e8b95faaca394e4ae7703) (k 8 18 0x2924e8ba42aa486a92b08a8aa45fc545fa7572669842e6a266a2a42dc417e415258a28a511855a25aa8a36a94e45291b15335734108d1f4da2fd3a34c9d4946bce52d103aab226ea1a40e4a9cd451b2766ba2761549c4969529ca2a2775d4b539454cda092d40d3b1ae92d249d95681ae6a27928a40e2a6689da4f4b0ab529865cafc9da3eb4a5b1341462972cd54a045c8cd2d2a4a5a1d525c0aa5025151533429b5d4e70ea2945495396991653539968cd49636a9a08c529462b3496aba8daea9ca2a4e99ab9b0a242cccd6993ba88b345a361164ec7c771464b88fb5d5659af5035ca442f4bf898bf2ae4e6b99a4f42a35b96a8d032ad729918aa58ad4ad8659a0a234ab5f925555614ac62afd9a25aa346d0330c958ef7525a3c93a54afc4c93a49d871309789946b31468197e95b3572a1))) (br 100 (k 8 17 0x1252a50d5752d1992a68aae99a5155d8e94592ac489a5a66b042e67aa492d5164a5b55d8e8c186d04434b15a9225255227ac36099a44c2e51fa0cf4dd96840cb4cd82e0420b812a50d4968a496825252541582304b7ab74196abb7903197e89d14cda49251ae8999aadd265a2d5413055d869452a52d44ccd82dc4336929e8d71a6cd44e4a24ab127655b07418e8534ab2f55260d061a163452a52d3360b69061b35452acb99689ecee3a8693331d4720a92a5ad74ec10e96b2e4fa9da66b987131524e96aaea5b1d20661b34b9a4d8451cd753d45a4a260b1494b94e8f25496a54cb989a7b498e8899569ed265a31d431454293a5ab5d1382d4493a760629e693915d4cd47ca4a3f3d8ea9635c91335274f60a35c61a07452be55c764b39) (k 7 13 0x1511c4cd5049e986a0c9d3b0cd8f8cda49032ad1f46e7b1d23ab697e30f91a299b1552c2a5725098a5c6f21a4cda484388f58a8ac32d2a4b351392a6a19b495e4b98a8c31871386861b34b94152d4ec55a6b279cb0493))))))
(br 97
(br 138
(br 136 (k 6 11 0x2fd05272b0aaa96a529291620b635166f032aa56521a49219b97529359a986baaea9d25392df1e24337c1cac5164a8ea729686397f494e6570b) (k 8 14 0x2265099b490bd2acc756d645651333692894345355f89ae4a7ada8e91f55d2d2f6b240d4d2f57e5c4bd414cd608bd40d1f56423b915d69247ec2aaae5633915981a5a5e92b1035ba4f1325a81a8e87414cd609032e557215221165d93a3c8d461d5195d34d5256166b729f278993349d474389b4ad9a4ce0ac150ca4930d35464a29e8ea273a29a82d259d568adc2895ab525b092a205ba4d5294dc2ee9e8fc4c57d165d9574315f94cac458f30b508a3c94dd15945aea448f294a85224ad1329e8593795a8689a3485a8689e552760c84b58b94d8a15d8acac7474d5621434d5645897eacae4912c2cca9b5f4a65651d77698ab19a4cdaa55a84c726aa0a8e99a7296aeab985894a4f4929eafd053329e99cd62719))
(br 96
(br 92 (k 7 15 0x13342d430a0cac95aa72716b514b54588a729a88fcd49ac9d45446021133b21c5b90f2b257332569988e6b94d6443a529a89dca6664ed4393a5647d114acba4ad4947d39505113cd2c14b2b88a6a808529b4a95265a93835512a7ced0394a6686cf454a924ed0347cdd0ca95a865212b4fca66a1426eca61a10eab96c95a861313) (br 89 (k 7 15 0x51d1f1574f27a336521bac755ca4ca4630ce8f90993292c7292b78fcec4f537556764ee3e92d8c60f02cbaaaa3a5258e3e29e9cca51f9dd2c8f8ff5325a90d0c5245bb365296a3e4b5479dccc47d6e2675f47f2ec391fbb88e47eaf13) (br 86 (k 8 16 0xa949d39324a4aaa2aa5d162892ab398fa6b091358f9529ea070129681c3420a86a6cbb93ccc43ab2a284f442a69774352cb1a8b0b40e822a50d40e02216bd47d039cc944de829c843963354e53d2a6022aab184cac4ed2b40e9624abd29f352a487ac93b40d0d9e88fced4b4cd0382ca457e928191613645d9d0e1fd8347eee47cae524bd47e4e27693a3e57abc4ca19439d93b8fa0623d0d20422d0eab1564793641b1d1a11c81b1c6715c3e26a8f43447a1a26d8e57c8340a346a27a6ea9b4765c23d0f77157670919da5681b1f8223cbbcf56711f9da12a78aec727684ab3470af57d59492ca9aa0b3b1359dd2cd340d13b48baa933b52c86c4c41cae4f21) (br 110 (k 7 13 0x42c8f106bb1f44287d5e55543536b711123d5543536b5112a7815e9e4110e8994a564d889ca509869294ad110bc896a835c151321c8990e9b47a845093e5a89b08794a849f2ecb5a58bb828aba5a8fca5512d6269d0814d9254453ab1) (br 80 (br 149 (k 6 10 0xab35427d9aa5a433755c93a1c89a4213adc0fc9f9b9135b90e93ebc80a2223d452acd593b2e52d6eaba6fa1) (br 77 (k 6 11 0x1bc9f14f8195f8984f165279d92799a16870de4156b9987e5dd1e20d3f3716b99a4ec3a6ecbade49490a3d0d19a65a389d8599c13c594e9294b494c4ccab7) (k 8 19 0xd52d490a530d5e4a2aca5ad249992992b3a8690e66889a968299a9dca489a7686c856342482112a395c41adc5aa1c164a52128e9bddcbfaa74d0ed8489a169989ba8f030b7a5ccc4f917132430b44e5c486b266ac64b5494a61221ca5a168324e43906ab29655a169f10b4ee42828ba3c99a6d21abd0ba3ca0a8b44e1490a1216e4fd2d3b42ca3a4e8b44dcc9094b42d065d86720a8945857558bc118764ec3b0b26b43a165acb7b0699d2d0b4197630699d2cbb42d3e2528755d3749d560d6872ecab27c8310e4f9765593341e4c4b50e4fddc3a2168317cbb2ac5f4f216033a2c6dc292949e9eb09ac4f5ce962e894d2cf22072920292aa2b0b250982882a5b4110ea791329426261126b1bc792443b42c8507685a1c7b23d9a65))) (k 8 15 0x25a6b5551f2923c99294a728f06544ec2b98ab2c4a59e89f60c8742d5f9595f10ba5aa693a277711e94a3f85253934d9c44f9564da0c4a54a4e9569c8a91e4c94a5392229a8314e64a94d25554d9f43e8874154b8f88744443c0c694e91f948888b6874dd562dcb5294529f58e5653b08a36903908b24d13a4154a4f9766947c0435903559764cd2124e2da3f132de33a66a3aa689ac7034dc3420a588d65706b9d947a1a57270f258a9286af49e922a4a1a8755842a5a95a4e5e90eab5a843aac6b4f93a192b4a5b49162650795b9568508f90a7288ad505156638ce19d622269d5bc94818b6348c78f8b52c8653e8671a4c721d1f0122681c353689))))))
(br 110
(br 132 (k 8 17 0x12aa5274bd2b4518a32554a23e49d652956c8424d465ea7659913224a313b42e229552936232bd24d1f5693a9111948b028884155a88a46426917e52849a8cb3489362453a2451f569c4294c59085d4938fa949d8889f26c44906a53149d489e41a54a3693a5e89d2f52281252868a5449274a50b5690d4d821e76516524926e94e6d8195a842c24d96a3e5e85197ea5194c5888628eb2b26ca550ae45b8b74f847ced1f569722532b2b542c9) (br 100 (k 6 13 0x4168aa1586529d0a4a76528ed44791534ee532d15d4ec642c4aca4e5cd453a968db3910310e47c7c9308fbaaa28556976368bb2b5034f8bb2154223d632108123d624e93e5c94291) (k 8 19 0x4aaa33b414a49123ca04569378192634a3c4ad1f4953a9093b4f44dde4294b32c4d5ac93a591a48ea3e92da495ce5221e45a97b494093921442d1e3990263c849d44c452d17a4dc9b99490a057d24a9bac29d58c6529206a18b19d93b96a1a544b12d49d244bd8c8294f32d10e9dad45aa44a4aea4b6aa9d8889dcb54527652b92a247d6a0f359254a39683488f369374348f28d6b5911e9ba1b4911e4ec754166e40a1a890248fb3b1d66e15b595e5aa79908792d49d5892d47d724b4445611b4859da96085c2db54d51657212e652a1)))
(br 89
(br 85 (k 6 10 0x4b43f8d6162809fedea3ced5325b430b19d8a92793b37a96a9a86c723e0de2f9ac2f116466c71f5be76d7) (br 157 (k 8 19 0x1cc7b076358866f12255529359367f0de3d8768f2fc1032854d4580e6fc183a9bd4d35ade22c7b116358766f0dea12d4458f6bf23c4b49a948c61ed4a47ef48ca674da391c5088ca75625c8b93992213c2f464ad09544d725689d589bd051726a96cbf195160a54eac44e8da50922b94d8a14a450b546549adc5f85b10cde2a2b1c65012e53d4454f5d53950ca1a7bbd29ea1da54da3835887832f6b1a4d6f51c4d880a329351cbf3d8764a4d79306f53cfe3586f2d5265a68f1150d4d9b99c116b9354b154901295294e90a48a42244ca4849526cb150a0a0ed6ad709d3d926479360f6b1244474588c8c6b12e4ad378a9444d52c44dae4b62c54b334ca8296ac7) (k 7 12 0x13719c3355194a428fd2c52e422cebfd66528edec948fe0b75dd17839ba9f8b035e5cb7dde968fc4ca58b64dd4c809294658f252c9a9b47129a3e2d3622751226948d69da5cccbda8ec7abea6890e0e9743)))
(br 82
(br 187
(k 7 15 0x2c5091112fd72a0a1218ab1292a1404a918b0990941524b94042ad8b2b96f098f96b14cbf18e5ca6e4e484bf3343c99a5fe2c9b94cec8494f94a4f4b05ca6cab27c3dae65709e6eb3973ab88b5b89b2b4b963c0c8086b95284cec3751cb731e4217b4757caacee5a285492c51192c2c6b8a94f5225ba4e4b49d5c9624a51f4b53b59c8fade1313)
(br 180 (k 8 16 0x2fc7d26c6297e3e9362523497e5b4c5494f2ad354cd508cd0f25fab51215aa148c8413d458f64dced839b91e1e58eb12e45593623f491625ccf4bd926b2d5412633ab56145b1676554b7ab31fa5831cb1909479ba2cab2ec86a7b274b6862dd9761c6759d274ee264f52d4851d85c24969765ad472ae86285474a6962434d122a2ab455b567629b2d48450c94d585894a3e90b34a91732d81c0462880ac4bd1165fb1676314bf2429b53e961178b14d7326e06485254b61711) (br 201 (k 7 12 0x11254c0491093c8692486b2a108131c8f90ac4b90c59da5a89a4e4ee3e2ae3a4b6170907b44e7652d0320d564dca44d89331cb73167b0feab26e76b18ab316064b52547e171124e54a22589275c89dcb60248537226a1957271725ecb61244d6b52cbb2ae534d) (br 208 (k 7 17 0x15910a6aaa44ea5a484ada48f26255301152348f2cc95141521a4c443149b54a4a8095a50ca494a3a86a024e96ab9088aa73765d8719d672dd276297210b62c44828f2ad214b99e8c52a69280a1b0918a4a962525294962250894b34a94852d809012d57218f3b4356727b270a4cecd38fcdc86c85294b6134d) (br 215 (k 8 13 0x13750c99a876b26f3b07e23e4eb38908fdae4ed6b5bd67338a9ae6b7cad3363e9d0b1ae5c92788a124cd8e5f89322ccf8f26ebf98eab9d731d2755ea64acbf44d33d3888d4f1e44529484b5a86d3cdc95ae6a1c9c2aede49977579d847d5cc78595c4a65681a862fc5318c671cc9b9d88b26c8385adc5d8b74d9162ed67c1a169f15250a925452d8085fa772d4f493a5b114357250d4b49ca4cee424ed372772d27727848b726ea9a7c99a57a734e4d93f9b2d699a56a596e4fe0e534d) (br 222 (k 7 14 0x969163c93a891aa40a02a9244226423c921a4a8490ac454a032912d28652b9162629214f45ed058f5256b9590131676284c5818ab2f6171108f2c48f92642ab67a50911284bd5c8a12caa8d0d1f2a6924dd8759d272dc5da16270f25c9624314b9b97d8a4ecad80a1b090cd9386a90321548b5889624b50d5c894b34a9275455452180856a53014f50d526134d) (br 229 (k 7 16 0x56486ab2a4a02a912790a8490ac4a4c442772d8096a9ea9286ae426d5288a025cca494a4e20e3e4861b0912d22c9d448f2535251ab215492221b591e449e4349509751026391f2158885a7721242a8dd458947454b622167a6ac32d24f114351d5c850a23212e4a927489d144ef164193689cb65247cbf2969d91ea1a3f3765d6761c60e6ecb99ca191e4d97f2723eb711ec74361385) (br 166 (k 7 13 0x47c509528897284c2c4fd2d3b17250aec29a869592ba4aac58a022757252d472273b849ec6ba76859673398e2674b26eb1ced0b31cde4ed5769d9735cc72b8b1285112e509c7880a433b4dc9dcb4a5c95334a68e5f16d436b2a4a22526024051194899a7689a532d2d57222636aeaa4ced4b27a90c2e1243) (k 8 15 0x3197a35d6b94cac829725ec2c5bcec568fa5c942bb05c94c630acde5f82f3f91e39aac849511e5092129d5ca42224a92e5aa2128ea4280ced7120699a2705588692a450a0a8ec2521669ec204cd354ad11e5e98a86c2511448414ab90d2466d6444c052926eb396f095086391f212425aa0b1126e31d6590a3b095885f943091014465a79274b55c90cac8c5435520fa4a98aa98894924266d64b15085a99a4ea2466a5a79156a98084ee22a4cb5334351d275721aa62936a906d9090aa125a4eae6524ed6b42c15c932edb737cdc15d2b9be9d0d65d8759c4d91e82956c719e125f)))))))))
(br 68
(br 187
(k 7 17 0x1271458499282a728893d94894b1505909014f65a356333b23290d2d2524a6993b45ac64ee5b03272315054e6424ee5a92c2ca5aa625a5cb15652528cb56762c60b132064df362a77b22c93dae2644e96232a7a27b720b4916d8f92d6bdd490b16762769ec7d214949dcb6174d)
(br 194
(k 8 14 0x4b5054355927a928a92e65b010d361d524ea5b290d55499a96c642a676a5a1655c94e1c58a3a48dd52d42aca5d5614a90d8291342e4b21129428ca4aa0a50d5315a4aced0b629274dd1d4a6da8cc24152a4a9ec5356764852d819254b617111815a95240494a74b5a28baabb194159a142ad2c49eb24b52a494b327933493e1ca2a1a94b4e4223290abf2b2ac8ccec8cc2e5a27b1f13d526772713d5699b212172d4a6134d)
(br 201
(k 7 16 0x4b52999a269b286ab2676b52c84a0a64a0255e4299a5a5d5498ca273b28aa1a7a9094592a670b142e0b62b8b0261d75b0902969722a494aae9da752d80882a4b615c4a1404b12a4b9a48549025ca02d55d5258c8698f2c3aa49d5752d8884a9426295b7518a92b4c62cb54b9092d2f5111628516266d9496a534527b0508f9da9685b161369)
(br 208
(br 166 (br 133 (k 4 6 0x4951916296953212e490a5b09) (k 8 19 0x21c93b2e6ba6e5b93e25caca59ec50d379593e89a2c95aae69a06ab206abdecc3ade1fc935bd3343997256cba9f274dd032baae4cd2b30f7f28cb95b94b50d034cd3f6b26e49d0eab92b4856e5bd334f88f4cc93296872dc49a7f079b24e9b81fa074f306abb2e8fdae564aec62e695dae664d88fcad563072b4dd33bde9c99921959392232b4ced78f1334d925bd94340d564cd27a593355d1f95d4c5149edd4c5c18873f92b4852731d37df8a9c9c872dca2b1d378f9374b513486de99cecb7926998875f)) (k 7 14 0xa7a5b0344c46549b5ccc2ad7b52e82b8927486d743145496523197ac1a964a5360aed352d4355d4c4a885b28ca19485a28d755d2782888a42b12dc9525aa12e4949025caa58b3b103a5a66a1aa64ce0a233ab6fd6f4ce775f0bd354b92692d19c6e4e817dae63aac9b28c9f274c6415253c95f50d1f59d574794b57d4f4cf2e4ced70b))
(br 215
(k 7 11 0x4cd13157431114d9575313344ea78f26ea1dac8f96b25296dfdae23eb721d43db8a2dad1150e6e4648ca937f50e4e0be47a4c7f2876fabcec49521a19214669628ba76dd4355e7699c2c58d734de565d563426964a54b9992b52d434dc82cced6515295b494c9d13426a64842bedc4dd01b2a0b49315339d94555d6730eb3d0d4b2af3b4ce174d)
(br 222
(br 180 (k 8 17 0x10958c9d306426d66b12758d37b5b16a1b36afa2c4998e5f96e3986b438b13f91f3b16e51952589729b28681aac335213ca124ce5b0b0f284ac64e889a676b358bf2dc8f1ac3f96e7610e398fe35ced4b1629c97296a4a90d0c9b90e63c0d5624a8298a791564e9466323c84e056b8589c2d93a1a6abdacd650d47459362434352c2e65aa2a4254c0d56242b5d1c8ca1290d2c90a4b4353d3385842d1465049ca552c5202d5416765f0b996a8a25449284ad316422c4b92f4ad0f47984858c252d428b72c4bd6688fa9250c05114e90cbd96b81a966649d4b6662436b25b5389842ac4a1274a933450952d52f6767b) (k 8 16 0x46494cb4c0dd493a76acce488a53450f2969a7212ea8cc24a5a169d97a223015e5192533d2e4bd436ea25ae2ad48510d5add496c1525a49214a58a4e5299989c81a764cd3b4d9160aea4cedcb5595f44d33a58bab3aaf98b8318eabc7d339591115aa4c044eae5098590c43aceab98e85a8e2046ac04b15c8a325896c2cd324b2b888a7aae6ac2d4b63d479e8a298b119d8571bd33a997c3354542521ba925a492b418b12e6667b))
(br 229
(br 180 (k 8 18 0x930ad4991e3b2869ba669d933c19ac21cd625d2c60d6ba1876ab105494f2319874270247c2cc1b4ec79434cd03b5876258b5d0d8f4ccb6cdaa611345e657558ca9c249da588291f1f07e7f17e931524e9426b16e5f91e438c639a663b0d3549425b9d850adca32a4b12e5362d6afa9b4340d5647d5718c5c9e43cb2e47a7448686a5c26160b1bb44cb721c6b16e762c4b94d8a0ced034593759d4155d832f69658d4b5586a9e4a0b065eaaf8123e164313b6ba6e639a76dd9f53d9734ea9cdcc72b89998f0b54d3b26cde52c498ce4d98f3b4cf1e63db769d4f06a9e4636048f85a26c7d9d874397c5ad2d99913426964cf1ecd93352d0344ea62f4a925465514d5416767b) (k 6 13 0x4a51919b7522294d1493a1a82a528cce44ed59516ea4eda6c3c8466ab260c8b26d5342d3b49f0227701444c689a532d1194352a2f50a25abdb290da292d49e0b09))
(br 180
(br 61 (k 6 10 0x5ac809728ca5296ccc94d2c53ef645a96b5c0c4ced6a9c4c17b755150a27479214ca5d52a284b91429e972a96aa0b3b) (br 33 (k 7 13 0x4654999a424ce2681dac6694642a4284ac64ed2c89a2ca9ad6b1a96ab081485194055a214b71accd509362751944509284d555882c851349d3312b19588c55c93d4657b3b26690925414c5354f21aaab2749f28cbd3192d61d634270247d4747ad70b) (br 19 (k 7 14 0x2533320b4340c274d631893378e62b4b91ad1e3f8969a65faa47f2dcec8494735a7628c974b035cde4790e530ec7f142849525c9ae764f5374e4a4cb482c8525a186b50e964dc8731e06ab0ce254d5494c5414f22ac8728cc64b5634270251cc735c4e9475747ad70b) (br 67 (k 5 7 0x13a51c2c9b2d669a06ab1aea7acea3d2c4e8d5639a61e49d47daf3b) (k 7 19 0x27689890b5d25a5a678f67d9753d8731f670d7c7a9ec3ace470dca5987a1aa61264de3e766f0dec7d5c9daa6c7824da31ae7685ad7d763eae2e73b44d6354d4f4cf4e2af3b53d33dbb2e22c7320d8e5718365db324d3333ec19273b3788fac63fb073b4cf4f3718fb3b0e63a6e67094a2c8f20cab2b8951945899a42d14d56389d1434a516ad1cca323c832388326ccf47)))))
(br 61 (k 5 9 0x14713a4ee3280a7a86dd45d50a82a4b4933296ccc83) (br 33 (k 6 10 0xec81a766b2662d4b12e6769b27681a2c27b7515d499da06ab0c59da2699d2c35d9d3155fc192731db761d578f92799cac588b1889214b60244501465724653d526130b) (br 19 (k 7 14 0x109252b912685c6484a5290cf484a424ec050d20250972bcac286a4a6d25a9ca124ad2d46529484bd436ea412ae6997a23c7f2fcb727d6f24d0b51eea572429690944eca4ad0b2d565ba9374e52d82a4b4911f95a7685a96c52029c94b4b65333) (k 7 19 0x2969992b52daf8f67d9753c4af1f87153c3a66cb8fe1707e4791d670931fd5c3718e674dcabb6ecb88352d8e9b95c4dd57959364cc9ba59579d8c7859bc8f94363d4f9592999a964cdb727ad79da1c4ed19495334a6da4cf3219533c18b94f57a4eeaf47))))))))))))
(br 47 (k 7 14 0x1094a9264e936a919a5e96aa12229ea7299a6a82a4a89a4284ac429a7a4ed6b40d4b9093d89a522ee5a4f656c927a868acced0b9684dced2d88a6625a54c05494e4bd25b1195a52b92561624797237b5c6721cab92bd3b1ecb9536b98e4395f4223286a7ac9334bd232809a6b10a19588ccee5a84ae6ea40c90cec9dcacb9a49064045cca6667b) (br 40 (k 7 16 0x1132fd2b162548d65f909214cd5091e555720bc3b14c6b35cbf2e48f27a6697f532be8427592425555099a215625e85097a9d425737510a3c9025097a54973490b99493b4b4cd80ccc6aa02830698aa96aa642408f29c8791947d88a122847d254c51533d648c9354c58090144d2749450c85095885a93a54abaa292b42e5b113244ee5b014a50d226a2a5a94c25726d) (br 33 (k 7 14 0xb12dc4eae44e99a3990a35a84a30b79da068b192519024cd625ca6c26c5c9ac579db9681aac25a89ae4bd9daec5c95361d8f5ad768f86ba6e412c4518af0699cac1e48233466dd4562ba674b0cd2f4b550921425621273162294ce5454342fd8f60e56a9a669da272d27685c244ad1f88a2699a6a86ad5724ecab2ecb0ae65fdac80a729ea4294cad926d) (br 26 (k 7 14 0x54c8479252814e46297a3ec450910d31d52409564e9ab012229ca1290ac44850d4a8ca5f91e65c9358ca95254223ca13026911f4562b242569dcb602949134d5274a61249d292972b88a1ab909523d625b93651824ac4611e4814e89d42490ac5420d358a669526c4da84835489d28c5f946a111eb16689d204a96a8a95e84ece5452a4405199da664ce572d17e43626a5c25727b) (br 19 (k 7 14 0x1134ac3b14c4a9ac2b35c498aebf15658a3c95ae46499a5e96244d737519a5e9525cd249b90e9398e53e8f330ca28d8a0cd54c050944484ac52a12b1a622309629527c8897a9d5c84eb24274d25eae51e325290b735a8761277a944c32dcc399464f9574f25290a032b12633afd426d) (br 12 (k 8 15 0x3244aaa4b1116409364a91eb90ae6b96ea112d888cd4952d808a1445011a696aa4b1909374d5214b6122a49b94ebc2b96e4a511cc86b4f4bf27a5fa134344f064a5113285f95d2735cb7ab93b5acbb6997b931214f51f27b279d93b8996b4ee065ce9627b1f4952185ddc868ca359ae5f909445424797213d90a4f3b52c5091f0313b4d52d84a4294c4c4eb0e96cacda44c556d72b1423ea025ccef6e29e95a32a123c899629eae4bf1425c97fa12b88ca1a9eb245096ecd2f48cac49692d95ae6ea3244297ea92f4b9a4854a7696c0551505394a6667b) (br 61 (k 7 14 0x812123c90ab12ec58adca30c223284a547d589029d28a466122528ca929d4848542592a11462848f58b343354223245a853a40b54588a184af495a321792b257b74cd134a933284d615c6d444a6232a13e92d354bd418a322d7e28a86a528719cc74daa4888bd47d3b4ce72274d5a8a8a55545355522eb3b4cc99cae5a2f69ccec89d4c9dd2e12b9) (k 8 13 0x4a936a912a5f91ec918ab112a4d9164091eb929e5f8bf2b9134ac8326d4f6b8835ba84559434a53795963426962432b52d434dd33b59296552744d09a989395db7176b7d5c2bcdc4452193a1c84a42b79d94525a66c052142617af0b1586121932d4f5258089da0685cb53d495278893340d1352e521a696aa51140509176a5b24b190e4c8f9094051321321226aacb676425414d5014b6c625a63a4f3b5aea644e962264dced632f753698572dc8731e064f49ec852d4961777))))))))))))))
(br 133
(br 92
(br 81 (k 7 17 0x8fa5c6aaae6697b154b4969575251fac9575269e47d498ec640a16e91252d0c5e99b1f96a9e8ba324b51f8e8bd29f5b2929e97edd95a725366b09142818c52ecbf334ab96c044e5418ea2a426564ad4d565454765b11) (br 153 (k 5 11 0x5327c4aa7a7314f2192d232d9aa863a2e87364b147919304d9b39154647350a6c5062a8ec0cbd) (k 8 15 0x9ca2a7927c5289f3c9233d13c9518e6c8a16692a9b09f3c92abb0d79eace3652aa597e28e8bd549ad9c8f4d88faaa52a544aa6c4dcf48f942cd3991514b3d59c52a2a9552c4dafcb15dd4c4a97e4d8a522a792228f8d248cf4950cd2856e4fa6cbba8e6b8d9326b21b3594395b534a59eaace76325a9ea729a91f286024b62a8e896a12c14749cc54a5118c12d4a71fc66425354051d4548ace4a592a099625fa249f4588717c8e94f475414b5398aaacd6454c9404448f25291e4fa54a69bb3d334e635d8b14a6e9829cced4f27a735dd0c14a8ae45392256e5393e22b5559ca113e8f10e3a9331f4d83258e5393e9b3593d2546692a9b398c929c9f23e4ee3a8aa6cf64b460cac9ca8223e976497e52c7495a3a9cc44a1aaa5655f5165696c555703)))
(br 102
(k 8 19 0x13e53c05213640d6b12f5ae5b97e0a94b93e81112c7086d55149d23221a42849b410950afd2e5f2aaa7aceabad681aa68ba667bb489eaab2d45d1f4644ba128db2eb5c84909b45f2327bad892a129da5a9ec0496a13411174ce033936458ac2a094231ad7190bf31b2eb5c869a2a521203410896393e5fc24d9528a1485198aa4c5fa3e282d930539237219292a2c4a1aa87331cbaabe36d6c5897e2668920d6f4d0c639a6641a5c8f9ae50a9431a668193ac1808a6982ad94b1b24284b1c2d592739e863a4d3320c639924f96a509cc57d4b58d6ba6941ada671b8ca6c9ea5a5492d276321532da0a721434ae5a8f97ac72761218f0953e42a3)
(br 107
(br 93 (k 6 11 0x5dd4f1b381127595142d602588952c449c852d475b220c9388a94295b2589ec1529323654adcb190a124b6228c89599b741e5b28ca2315) (k 8 18 0x569bc8f4146c97a2f69a52a2a63256a98b52f69a4ba2a7324243921478ad2c48f2f4b5a681e5813990e47a26b652a2b4308929515589ba4b53953d3545d1112a58b649ec657a465336a8c3aea96c8452c044bc258a25aab314bd264a728458a42828d699a5c96a724b686a7a3e8bd6c4b89da9c9d63b75922844eb743cad6894556e9327a318a68296225cd513ab706b9db1d267b23e5396e119448f652af51535452a2ab555a0c49a8655c9329421d0d6e2ac086add0d636ca12ad63856e56ab9cc18e768ba4c6e8be0ab29cf2b591e89add0d922dd5f25cab41a2c242b76c95225ca5569532a5331ba8a9062554ba9a66b75a89d46d62142274a7284b144da4319267b16e639425894e54b74a9b26b191f49d6d929b))
(br 132 (br 96 (k 6 10 0x2ec8726cab0bf95a2e8d88f62d564ad076314a4890e318be244a518d5628eab4185f5dd0c5da0a2ec9b47d6353) (br 100 (k 6 10 0x1f5691cc631428c95a5fa4c8b26c64d26b18ab39d6d430c629f4318d7624282a7abb398bb3d9534d89ec7453e869ec851947c8fcb526dd) (br 98 (br 93 (k 4 5 0x31d1b12b48942dd14a5f) (k 7 19 0x972dc9f8d85382310c6fcf8665fcec8712d8e47a4c14248b74974996c5292e44aa65312e17ea525d262f4bf27dba6315753d26c18dd56e866b0bd2b4b74989348886288be368916e942449cc45a0c6e8a525cdd478528da509ba44d149258d7717d4fa9895a3b5314345399214e53514ab49bb43149515baadcad8ea3)) (k 7 12 0x95a32a327a8c889255624d844d0c9b2aca316251af55a2dcad146bd11d465214b5264daa5bac71566e96e2552146490a569a936ad1ba90a8649adcbd2c58ed909b2aaa4b654a24ca92f4a1256a5b65babb0ad374bda28ae4b4adcad394d53a1273b23b434ad8e56c9b1ec5ea9556bf)))) (br 142 (k 7 14 0x10355926c9314c7183a7ac69dafc5f9769092152592225b2484c962da46a9765f969649b27b12144519354d9316d20fac9444e63150f8501f552acd0d4f52449a06a78fa4db26422d52d8c85fd4d1b6c8b552569484d94952d88b74a1a5a4c949514c528b254b622222c52468231cb52ecb11baa4c85b2a5149554dd6ca2315) (k 8 16 0xc7354c554b32aca92509832113e3492da48c52fcb5548d544c04314bf3064aa0a2a90a3628ea92850196c448d85dac4a990957a09823155550ca1504c196860c852d4ce0a1565db04d518abf808255562857650d27214b5b2274ab1b24cd52c720614544e048fb48a147c7923eb65e4a123dbac90c745d26998be52aeca488fa9a3e5083e9025294247c845a94a80a7b114152d81a66c14d8c70b13658e53a2e931ec609b2ab13a5589340d336389ea9e95c0d734cd1f60a6d0e18b21504c141501364649ba6c9034cd825da6d233b))))))
(br 137
(br 157
(br 67 (k 7 17 0xb1364c52f5baa6ab6288da6dcd92f52e0ad224a5949aa4eddd7e931ec12699a3e9d194b96491f4cd5b608508fa49ddd7e9b1292757e47b4c1a64da95931ec34e4282a128c8969e9734d1a6c1d3a9c17a62a5cb7498f6d7) (br 91 (k 8 17 0x94a5a90d6c5711dabb4ecfa9c4aa324a4baa134525ad546d121ab21525194146497f09a684899258b14a10cd9493a39afd2e1b28c9cc4ca42509627d13ad76ea4c9eb525fac24492a0e761508955c9358c825497d59ac506528ca0a90d6c8c9af3321290c7ca7be845a36a8c652d305050c58fc248a2c4d92668dc644ec252635cc15d4bae4d4d50e920de39a2c3b56accc2ab63895a2e51b514425664b94aa6e9d9a6e899d349756c50ab699b759212dd3994a99629d252b96097e46cb923290d6c4ea369315d94a0a90c7eee242506535b0ad93ce6178ee932aaa7aba6c324f66c98a4644db643e93aa92c5ba142d9514d73149d5285388635936a1136dd31582bb) (br 55 (k 6 13 0xb9172529dcf6bb2cc6725c465764b5191e4915c99a2e5166491e4b9454848c95abaac244ca48f499a6d7) (br 49 (k 5 11 0xa50ae52d354e1ad5757d2e6ea4c9b07b3054eb334c4cd26459a6d7) (br 43 (k 7 13 0x2b4d53146c9576098a3baec4252962a325e9b2970aa2c4d94989329c7319f4e2f7572752ebf14a5893a4a505475210b9608fe775d91e1dd162752f771212e5050f729465760b95d9ed16d70a749c0c1dd76339aed3) (br 187 (k 6 12 0x2f2aaa4c6e94a172c9294bf2f4f6bb26c5da3e5f912d31212e42eca5761b22f9127b1263f13c4b59b5c25576818dc2364e8fecd0a12b4a59483cb64b1a993abf13ad74993697) (k 7 19 0x294bd374bb2ccbfd6c53811ab3b7ad6a7a9d0313cd308ca134d53a4c4997cbf19c4e29a275ae5fa4d2fa70d74b52629c4f3745f24d76698374eebb2cc9729ebf5709340cb334c4eaf824d031acc12ccd3138599ecceafa9c5fd3817c773d8febb0ce3d8feb334daf8f1763fa3e49abe09b34f1f573b8ce3f)))))))
(br 169
(br 73 (k 7 15 0xbb56c40ac2a89454d522334912a543290c5669766b93621b4d236972368fa7a86d6d93412c493941375154351d4f52750ef64b4dd1eca51ba52b5c52b4e6b95c6eadd275d94149d43b58dd1dc5719ca759e3627aa09aeb3ca51b49eb6d924e16d6747d27adad69a8b74d8b74d5275d8bbc7d872534559d4316e53aca59a9ac3cd63709) (k 8 15 0x26c5098a4892d55cadc9c6729d36418a5ab68db349b5989b25d5781b048697755cada8d0324e3394e9b07760aee52b9206b112759d771dd76418b3d6cbb5195729cbb4dc24ad94e1ecc13757655e06c90fa3661a3652daa8cd324c15de3e4a5414f4604861792da0e1eb60a16ca9a62a944a5b264a1a95d6c949b258b7458c543e9ba4898a4db057647c295156ca120fc8da7a9aa5b7769d82bb41834f8f58d778fc6c468a4ded4b8f9ec60a6d83187436363da3f5b5988fa9a9ea96cd9411495065387ada6e0609b94a6a96a565dc241ed2b35eb6b92c546b7))
(br 181 (k 7 13 0x5cd2b2965eae624d2f972925eae76755c47e96ada86998418c729486564ac95256833d93306b47d725088b1e5532919b21425464a54506a99a6cc86831b47ca7cd4648896ca323351f3d91f8dccd43498a7a968dca54514e1d926a5a3f3514e5051badcaca498fd3b3e0f78fcb8b9bf91b8fccd36b7) (br 175 (br 73 (k 6 10 0x25ca759c39af63651999adc2dca764a6c5b9aeb3aec8b55cadd0cad8ce2b92e3baee25ab1d0529514a6ccc86a8a94a675b2b66ea9a84d0d6f1b) (br 67 (k 5 7 0x22da651d9c972b6cd8d6c1ddc3375b4cd3681b06b7) (br 55 (k 6 11 0x157257974cda723645a5c6712e23977670ae46d76998a1a375b15d33129a5a8639a36bb2589b2ef36236bb2cf0616264ccc4360cc6b7) (br 49 (k 5 8 0x51a56459379759c95b07571362cd4e218ae2cca399b06b7) (br 43 (k 5 11 0x5b92c6ce9695a2c4f8a769d571cb3b8d639a3646c46b725aecbbb4c34eeed396e4ba079b) (k 8 19 0x2ceab801ca44f8371b13e608369d5baed03116d3035add76819a62701ac06b75d9a633966b3aae6b8fc6cd4e3392e0d639aec418a69b40d6e3334e238ce136a7b392e14e99b4e86a6ca32ed6e16ebb40cb3c1e6c16c2353b6e0b3a5ac6699164db16ada9d2b4cf2e818ee2cc8b4b89760eae56d7b2525cd2d1b59d57bb8a31dc20ca75986b56d3351d2c40e96c1a2c45cac4a5414b6b695a66cda6c1dc9b22e524a54355ce6bb1ba6287725c6772d3641c6d6e4b)))))) (k 7 18 0x4b4bd365650c596d04594bda0a0a8e8d92f6522ed5b6ad9366e92121a6a7aacaca5868282d6d9360e5b4f29aa4a0b73177352928aa0a4b6831f58cc19414b49d5d8629ab295c56553505ad9294144dd04a4d6d8b8fd5c1d8f628c9bcd8832b8864d453d49258f729275761b25e94281975a4ca6b74b)))))
(br 129
(br 102 (k 7 15 0x1ad7755c21c4cd0e4b18d3658e9613e6b23cd331ca3b5853a6d772d6a5ab6873dd1c4dda761d5751c6729c25b339b94f9f4da9651d4c3149695852ea612eef1f554369827d4d82c8fa9b3d94b0969b13752d25bb9ed6627546b70be438f611d6ca0264d4d3653d43afad635a4c5a5792e6022e592ac86997534d6660d8443afd3d949011533d314a68c63794a598f6d330642524b32963a26e573b) (br 142 (k 7 14 0x28d6e43a66a7821ef6c7324d3a393e9b1ac28cbf5b90eafe2c418d76b2865ae8e8b316c193915d83bd88ace535b5864d25554353da3864d3ea63652931cd33263e454b332686ab31635966628d3314a52e469a1cbb96f439565396ebfa48bf4a6aa34cbaa8b850d390975a8a92a0972a29575d5556cda46cb767a614a3b76873b) (br 92 (k 8 15 0x316ab146599364ad4550d575f094932b8a8ab74d81d56e4ca6cf652d3750d575310e455334b4dd14143b1cc919255d1537470b0d1d459483cac25fca66e565479685baa6a3d6455ad6878fddc17b56eb3479484d9672999815eb3475ad5309b4f6b2ab8f8ab1575f95db454e3e95d8c182abb59360c12f4c9a3abeab56e5a9995f95d3ca78b32ae7a808ab5f94b29255afc3c8d65f8ae439573d9487b324136795b97f299b9299aa6629cc72b64dadc60aae573b) (br 157 (br 72 (k 5 10 0xa9225992655927b29129609ba639b264a6c80cd4ad94a6ecad33) (k 8 19 0xc754d2923c96a6690a53591411ec8d23e4299a576d12964d1422c9b13645a4c809aaab18e7b908a1305414065a998c52b48994a9424cab1ee4296a6694979554c094a94a6696acc8f4d9545dd4731c972eec7aaea392e9b5586725d265f116698b723d369588f294f66912b0d590a6696a852952a020c72d642a54d4bd4cd296c9927307b2ae424065a9987b9485154da49baa7c8490cf5394d505405114cc609bb2d4ac23e4299ac5367d0534f5439093d17729d475853d559474098b6391f214da6a998a4ab6aaa6c4dcf65231c53ade5687)) (k 5 8 0xa9285995645497e62c05492b6a5ad71115a4ad8b29)))))
(br 105
(br 139
(br 149 (k 6 11 0x65d332ec5153d84a5aa6a4a94a944d94a3c87f4cd0e5f89b2fd9ac112a5890949d3e21c6f4d97edd19ab1a4e588d72fe2315) (br 141 (k 6 13 0x1119ca529689b2ae6e99a86d70b11bb11167739babe17b3950ea70913e439362f4a549b34949931d1660fa9b11dbb35cc52deb312659dce7a29b01aa84da4cbb2acb39b8ab2ce873b) (br 153 (k 5 11 0x3069286ca53b142555534f56135676939af0116635dbb1909b2b582c9) (k 8 19 0x424d749c26e123263a6edae39a4ebb05fce52d515375d85fce52d07f4d9573715f562ec4dafd67a3e2c9ca5a59e8f9b0d5d5aa662e6e0a53dacc8707984936529ae2950eabb798b14d6f21c8b2b9372028ce2c0ccfe54cdeb326d762a6dda6e9b4983315c8755e8f3b0338be7b598de43926166bb24c4ed667b12683a98d7830b2cddae8e83daeed7a6d8b9ddec27c6f51d6f24d36424a514a7b21c8b60c60555314d7a694a932dea9a6e9b1473d8deb39ddcc336522ec4dd1e6e938bb2deb0a6e6bd3755a6c30537bb0b64ddce76afdac23a93ead56cdaf6b589b26e8cacc26e6e6adce7635d8c0aba48ab9dae7374f5390bb86aa72718286a8b35848b5a77451cc9dcdc50926ab276d59082857666b04b38094d27cbb3059343))))
(br 157
(br 73 (k 8 17 0x54e864d88754d291beb7270ae93a864dd5c55d8349c8badae64db5cddb3e5fbaed393737212669ae47858c24cd5f85a962cd49cbf1d9377714e439ae459565d8b52253610ed73349b0584626c9b9365393c4dafc7608f5ad5502ceecd26c2b84e43937a7212139373728a9baa6d7b992742537a1844c248c912d726cbf4d152334bb23c5db5cbfad847b34731f4d7a687719cbf4d9ec569565d97a4886299a5a9ab214b5425489bc84d546d1d4149d58882b14b12ecb52fc2326e221ab112a49b94a94589522ecbf8494a4a5192fd3642491294849235b19d432eed397e9b9b937ab8bf538b127419aedaedd) (br 67 (k 7 12 0xa5304849af5b0ae5092b270b52f51971d8b47943471fc44a36528a54056a162dd2958a6492b444a551c45c9d82a707f56d474cc4ea520da672729d822ac9d23ca15a8a922450b05929b04ec997326c52b278b13b4323294a9f5ba38299fd5b0f62989657bb83993a94a9cc5cce4ebf) (br 55 (k 7 19 0x5e99ac5573b8cec1294405ae23ec5d1cceb313d3e91e59aec8f81355518d298facc8fa8695d34a56b84b6eebfabe93b5eb60386e1788f5d8432eeae3fa8e2b4a50911ce4e5296a892c55717a5db5caeab) (k 8 17 0x9c4735c50827ac5ae771ae299fc35f4e1ff1e1227f0332f87e1389ed7bb937ab9490ce8e045c1867470fed733acc84a3a6b8cd033a391d668f2ee998b33f91e338589fc8f6b85890d1f05ea94ccee9b04dd661d936add1d2733aae23b4749c8e3bafc324e645821976af8dc8e89e52a9c448f65294eafb5d1e18252a3c11ebbbb8dc4591ed72f9212c4234d54768ea73faac5894a23c8e94a4f14a39a3abf5d835e0abd354b114ab503ca3c7f29ca14894ac15595c6b947599162943b14cb35f91e534a514ac12cd5663))))
(br 163 (k 7 12 0x62d5637a9e43c24294c2a2b8b558ab5adab270d61d896cd083b591549eb6475275d84a6cecd4251d0cca749d364251d14ea79372723a5755d4c1ad63b596b1625f8ce7b2cd365d894a6d6b2ecb152a3b33) (br 169 (br 85 (k 7 16 0x14315aa7d6c58cac1708c518ec9b0b155e128eace1829f13e4ea723a27cb193cdc4496256a5649d5729c738494a8e95c6497a5a93612b0932499274a12a42457a50ab48d2c4b5448649635b62c9b2ecf61118fab6949bca75994ad7) (br 61 (k 6 15 0x54a3c9b2c4b3ad85e96327998fe5daae3715b2ee4e4724e671824d9094757626d1d999dc35cb14457a2c4a96487735d762f4a32c51b1d8d733501418a54d8cd26d7e93) (br 55 (k 6 12 0x127771362c576c189b49c9c12e4e470cd2c458aed2b9388eaeeae570934cd36c582b53e58a2424dbf61eb6ddb169b12d2b9399cd7) (k 8 19 0x1925fa6c295aebb073af8bec7aee224ef1b24e3992212699a3b3761d771dd570865966649c9c3ea1aa74d89b2b699cdda755c56d2a58a672728e560774d8e727474a55d852d9c4761c735dc778da7c49a5624edd454c13b8118b641c9c6e238ce24eae1269b4ae6e1ba52aedae3f126598a726e40a1a9f4d866a9d771dcd78d8a74dd279592c0a744a2acd9386bc15612b53d2c4bf5d8cd1092dac53d9597735e365713e59cd78d9114b5574dd2728e5663)))) (k 6 13 0xd74dd4f47480884a3a9fa7d7c4064e90a3a59c455aeb3aad57afd0c29515129609bb09538cd2b976adb2eab915305092949528d21182ad8ada24a5455af5f55cad33)))))
(br 149
(br 141 (k 7 13 0x136a74dc18264a7cbb4d92f171ae198a9ae79325c6b8c73319aaf8d6909cd36b713e18d6e870a72dcc7136bfc5ea67b2a68b8a78f62f983095da0c1cc834da2c29f535adae4d8950d742545a9cf4874854a2952e2869eaa7092e5822a6909ceb6ab) (br 81 (k 6 17 0x275ae84adc9f15b22e6b55d490fca996ca112e378bc7f0a5455ae4bc7d720d51ed726b2d5095b852a2a5f2dd762b58e5e88b89cb731d7eab) (br 77 (k 6 12 0x254b11536ba12b757c398d73b0a63992735cc6304bf35c8641c5c8fa964a8432fc3e9aea71ad9747cc62247b25d594848bafc4aa425fa95150952fea793399092fd06ab) (k 8 16 0x950956ea9a2554a9ea425f9ccb11ae6307b35cc69985f9ece6304b14799323e8717052a9658d4e4e1cd4562d7212aa5a7a5296260d4e12254b1a783196353b594f55ebe9f0319dc731edae0f679254b150c739d8a99cd4330612b709dac73d5c94a535ae35e9611ea51734d4552a16aa7a8aa50b588a5a94a4227b63a6a2ad7058d4da1295826bc24c62fc469aaa0a9b3b4548ad7c6a9414a884a554aa6a2a2aa6bd6d4d9e845d2a44ae57f5339849e82a9c24286826ac852545ca9a2e2a72714f5731d172189398e5bced17c99172dca531b0435d5f90a034d27290c5686ab14f1ecc117c57d5360aae125054d45c60a2e5fd4c9f9399a8313e4ecb735c5fa190618e5babe8bb048924e5c9af4d4545298c31d4a5352e49eb68a8bf50e2e7320d568b))))
(br 141
(br 85
(k 8 17 0x31cbb304870c129a4248501a196668d6354cad12ec90b12655f598b1a9b05373b0891b67a8ca1a23280ac4a52a4ad14e58af58e5d84d9aca5166a1c848703e95ab350e7a80ac58245c631cc9350d93092c65bc6b598a0941a6a0215b3ca247d88cf53552c4f5015365aa1a4a23ec197683a0a6a95166b1a995350c5b97ab78beb38b9012b44db063598c5b8b72f63eb794eb311252967439d95356ed6d712e8b94eaf92a4b4a522eafb044b676afa2e89a19323646b12e53ced531331757c0f66d265ae6c97a951226c9aab159852d4d5f50c8ba54a1a1cc1a86166a6912d725c6d256a68b9333d39ae45baa658972364bb2d4b952852963533d896a2258d4c934b8cb94ec72d496ae5671d)
(br 89
(br 139
(k 7 13 0x2225e9b29dae4d72531d13624e7aac9ac86a4a3161235d2d1773b88a028ea5412f3d3148d2855584844ced398889125ca180a4ab10b72d5ae6a89dc24a5628ada870960c8431555286120da62a3b3d50ca149642948b1a4cb798a99cec99a8602cd)
(br 79 (k 5 11 0x18c331bd3c7326c24d6eb38a59bddc25d9a0863fa669758c58ac6a72dc6e3993753) (br 91 (k 8 18 0x47c6f13c8b05b6ac36dceb635a3e7b04899b935ce9ead9369309c8dc2fdb955d385d334b1356e629d331b74994e999af7ba7a9629d4bc5ac614f11f021ba52528e7bb23e29463dbe7d4bb789317b64f56a5a3f5523e27a966e0de4be8c68dab35b3edd99fb9ac71f24d6fbbceca594a194cd133a7ac6b7aef811aeb7aee370de63266a59de6cad8d6cd92623f9f2efbb6ac8cccc932f699ac6a19ad4b9de3c334c611aa75bc80cce76ad95b1989b49d7c8e8c6aa8931ec19c37cf866831bcbbaca976685092653a3f094048fc452a14f27b77a7136378513dddd875897731e9753) (br 175 (k 4 7 0x4ad3c8cb4e3392ebbcec9b) (br 187 (k 6 16 0x7f1ae6a9825f23c2719b53176c7036dcd3772d7b6ee7a62aaa8ca9ed5ac62aa94b35734b93b334b11bc58a5ea693) (br 157 (br 55 (k 5 8 0xd73d0d68fb5c2eee6c58fe35a973719a0fb3d374bdcdd196392e93) (br 199 (k 3 4 0x19ca124c97) (k 5 19 0x4dc29c653d876218b6358e6318be3f88e33a6e6b96a4b87fa7))) (k 3 5 0x6392f4f17c9b)))))))
(br 73 (k 6 12 0xb52dc284b15345f142dd9d8dd17c7b8eb242269a2f8b729cf652b343ba2e2f84da869ca7a90acedd17e122869d9064dc5cc75284a962dd1ee3abb) (k 8 19 0x1828f29886398c64daec97012d4a60d0d333b890ab219a94e629d1f0c15d85e4354e8fd4c9492e276278d68bcf45ca54534d7a0b344eac48635d0d2151f19ccc5d8bb9da66504c61e452b36a6734dadc54d335ae9ebb8a998c5ba2e9bccd360d952aece64ba7c8f847e76c716fa716f6b35d6745c9f99a1c0bd1f4d8bb29cc727ca623e5389eb727d172762dea6bb3995345ca7b1e8f94f63d1f639768bcee667b06b8f637a941edaf4d1ccc126d764b8dd1ed1d24421ad7474733c92aa530435cc7304f257e424a99a9b5b853add0e14ecd4fa0c35eadc5c9fa194357d0647c9d8c64f9cc8b93eafa0d368b))))
(br 85 (k 6 10 0x2c8fa7b35c8f0f652942297467317f8b18c564475b25ac85052fd4a11e50a44a52e5834309535cc72fd4a93) (br 81 (k 5 9 0x14b1367b22ec7aa63dd6c9f0b317b294b5525096245d2780972bb) (br 161 (k 6 16 0x3062ea396e374a51cc7f24235acc304fe4e9163b98c14a59cdd1755e429ca6a968c71dcb38e9ae18e5fa964e9314135e428b8dd8eade76bb) (br 153 (k 8 17 0xd9baa5a4eb7515304a518c1bcbf16c6b9d85c94b3b35e961827f2fc8f5d93b52d5b1f8a5b345d41496b323a0c72759a489295c8cd414bf398638e6cd1628e89a94ae4d735ced4b59adc2e62ea9a9652a3a29eb925b1d1535aeb7275da7c5c97e479423ba8e2c4bd2951d8b91762c734f96e0e74728e8eadc3049d4b47366a3b1707e3791d334c1d391f4776e4052d475198b929474c15d5395368f3b599eca5852a3b272dc2556e318ded75da0c8702752d63a2ecd23280a52d79d94a12d638cf3b45cf61668ac74809b2a51b28ca02465155892ad75da4c6ea5a52a2a6093e4ec9dadc5ba7eb645c60cec9fd78be31c3374e6b9454768e54c63af91d1731917f299dadc9da329c8cd4b6531716e35e768ba4c5ba2e33a7d669b) (k 8 13 0xa54742749913c332fe12265724052152a3a7b0a614d1e4d94f195054f4bf17a1b355529ae533d8b9b167b318299362198f3d52c952c43ca2e8e9cd6f531ae3065e8cb0923a9109163a2e5b9429b13a889625d49dc1b5dba17a6cd5417d325fb149085793a8a94a84b292931e9e514c7c193ad75286395b2857e6ec2450a94911624e95b27706d714cf6930e64c93a54d36238485055291e58b7463a5a60a344b5ae8b91953a841526ec258e2391a3994abf3d86bc851d0d758a4319242828c1588b15297b173780fa8c9ec9e478dec755c19865274de6395122d2d3fb5d26b3)))))))))))))
(br 112
(br 96
(br 134 (br 151 (k 8 18 0x2fd4d032c2586928c949586e26a89b2e419aa5555134dd24ad0c6aa94a89d84aaa5abac653a29c774b4cb3f89b2ac32547c58bdb89aaa744ccd2b13e5e9ae5693635d134941dcba4b4f25fa94ad3554e4b4cb524d626d2744c77524cb3f9755a439695091965e93351e5ab4d546496e2aaaa20d942ea5684a953b2905741827a0cee3f93351d3626cb94f91305b94a66d726d6e2f556bb176b9a664d92e818a3a6d7749c52c4d3e4cd5344d73326a2cb557106692a626e86b988396aae771474d89645a27035bb140c6d988696a054724ac999a6249e861929b12e061925ed2626d9) (k 8 18 0x505652264dadc2de825faac4997a81a822fe9a5d849d9d271365cadc65a9c5b94f4daf9562f4a5d06a73311999b062a2abd4e822dd6f2cb4156ed6133a0adca0a6ccbaf8de504526835f283534fb14254a92053693826d27a5c744194ecd5b99614e9324ea095a52b157e5d8de29cbf2ed5624f4b0a74ad9c794b53f4736429e269097e2925ea5ac7c4ca5dd489e0c6b18a5eaeb2114abf5b8bf63c294a72e4c526e26c1aea9097eb7b582f626c18d6baa42b7af8de206a48a563cc9a9c4c44d4e5c936b709d5b9ac4b58a5e94b53589a992b49ebe57eeb214f8bd2dcbfa392b4cc9305dd4e6e81a5693c855729)) (br 129 (k 7 15 0x1214bc6684ee525cb14b12831f4c6432d09dac43167713335114865b1919a51d5147cc516e5393f6f4e93347f160b7a3a76fa5256103b912b72d502c527297ab6a616e58b146293698ad48caf42053ead94947095a38ee9f4789f08362add722c521334b92d5571d11d4b52f4a51162956699aed5) (br 149 (k 7 14 0x217214648595388a5284b549886f27cb79097a3153366d14149c793ea755cd749e16446a65b893c2d5113ec59d8c52e531a0cb40954fc44d7a9953a08bf0d32fa9d5709bc7abe1f8de3db5d278596e2a6b998c8334e5f25) (k 8 17 0x1252752d4a45ca8a4a99b1d18b58d1312e7735d739291d515255e5555682d51f8ec4c5d08dc94b58eac458a66cd22666a3c05e8acea368e99a9523a88a4ad7a4af427d7227cc8a05192e497d55315685c93e2aeaa3b902ad52531528a9a8649a34c8a334d2d652ab44a54d52541a98939d8b79792f50e163b90b26e8ca922d11cb9aa7654fcb58a14a4beaaad465315e8569365f8f7532ac5154d506a65cca2a73532e6966985cb5c3793e9b2ae862e4ab93c2cb70bd8fa5a9bc444dcaba1ae65c8c51570b419a72f928b9254b5292aa9554decac51452e58a98c2c54d134dd8a596aa54d13a496a2b57b298e826d6e6595a8105ed06a6379569dc7ca98a555c2d9b21))))
(br 152
(br 134 (k 8 15 0x1012c681a86d906697eacade022fd4b99d0454481b1ea4abaa95b9b3291335b94e2de531d19a51682a685ba56cd5154b4d5595360252d59574ab5d6529092910e4aa429f225b35f17735696296d95157e6684593eaccb519a08a90ab24cb753b363a2b2a936653472d625956ba8d3909452ee8e0d56370e4ea36cd1695b95a64dd46b97e66a37458087b08b4ad561764b9cd3f431655be866304aaacad649965c97b03292a1c4db256d5951c5253a6ad7575366532f) (br 144 (k 6 10 0xad9ad442ac8dcbe6ad9334a7b1f1f0a334d72a2943559455bd9b0b066d951f9aa173b1436c85be9ab5d0d1f8596f2d04bc2ede50d4bbe8b52ed724be3666a6f1d) (br 128 (k 6 10 0x2ae8fd145493f2d0571ed2f2c4a89a66ca7d6a16a4e9b29f1b24ea55ab3519a969174917d6c9ae1626ca74ab5753725f4566844a92cd2e4cb35e5b03) (k 8 16 0x4ad0b2074512b51e8a47d47516071934497aca336321b25ec44cda3962233475d8b5c6488d1cb0a233b8faa3352ba3468a9585fb651f9a8a2cac9d8d95168e5d5458fcd632d528eae84ce165db46224455147d4181888c2cb7216a8ced4195a932d15d5d56aa28bbb5b4b2fe2217f554d52b28a68c65ab291579c97a505579699a2eca70bd5b95f5591134677330d55ec2c5a9a22f5524ed4fb299729ae8aed546255d4e5116893eb516a44a14216aead5524fa54656a2b4a5abd28ecda48658b0ae62710c5f25d4f470d79d8e65c95632ccda3cccbb9574cd562e561a3c7c5694925e99d74a94e8bd2675d5aca60619b695d4b5175beb6a2d6c26aa3751113a8aecba8cdb4913a8c7e6b1d19a52a5a296aba5f5d2e65aabab8aea66c757a3355d2a2ae99a8fc766b25))))
(br 82
(br 134 (br 148 (k 7 14 0x55c0c9352455b2c4289dc4afeb09aaaeaa41aab0da5538d2c2aee045f8792fd42499595954d494855e92f24cab65c248196e4f85bafeb0c4c55b0abfa98a9ab6accdc998adad9855dd6f56d33b0d054997899aa6adcbcada8cb5afd59a3cb456d134dd5954d4b53d5a32d0aa48cb4b56553d49c48bbadd5f24d53bf8cb5269b21) (br 154 (k 6 11 0x49d255344e8f2488ad264b9585499694966b14424b3cb5456154da3aec326c259d7f2e696b0361b492515351ec369a4a9b3312f44d254ae122b561332b0a9377968b8a27095269b01) (br 163 (k 6 15 0xa7a0656ecebb99a59d775fab32d4dc6165a58e8b251595868aaea5a5b4a1ae6a2a6f095656126681d0549b490958549497420bd3193f3340eee2f74325b835cd53ad85ec269b2f) (k 8 17 0x26f53051a92d7284cb3baa635ca132d53b0ae656cbc5a5495dc9696ea4d6e5e5257716e81d6ed62d25254badcbd7743864a924b53752d49adcbd3e12f5dd6f652ee9fb7881936b72b6871464893a9f23692a576faf8b4ab72fa992625f212769ac514319a62a8b5396abe9290357e562d34355cb6a362b6c9d5e12195b4aee84d6cc9d5e5b4125b5528681d64b4ab74925a84c9465eb2b08b9acb9d2b2a0a1484ab561b495910a56a12a5da726bbd165e0bf356124ea072f4952ba6c04584b0ae2b9d75251a74952c52d4359682a4ac240d936914940525bba97a1080a93779695d554f2506379309f5ed67a0aaa92a9627d8f5ed67a4d6e5e585694ad1b0b0cb545b4cbea633545236a1a575d55525af8a4a769b33)))) (br 128 (k 8 18 0x6893eb92dd534acbb2fcd90658483ba8c9727d3a48aca1624bcf32d8192a17f2d95b145f9b20e4595c5492c2b8ae4a4ce5a222658b44bb4f8ab35e0695ad4252a49729cb4468a7c84a22c51a262c0e5b552921576725e2a56ea3d265a0f646c9b5ba1627556d1a992a0b23c9532d4460615281cb656cd09d1e49125b39524d96292a0ad96c0d9b4d09dce529a69298191f4a6aa2da5693b4568b54506725484fa5668b153a2756a424a93e8bf3645b956d14ac9f40c58858672bba226d274d94fa5668b165a13e68c24d9212d51a25d98a6c97f2d5681e58a5aa744f9a2818d94acd162cb48492242ab7421b254a126aa747d1b2ad17284894a12c52eccb3653e9595232e072dc983cce48503ca56c59ca7462b65090611e58a6c9ae5fcb69b3511122d93958ad32c8d4b54d4f935548ad5356d2d4a9bbab725) (br 132 (k 8 17 0x23d62d1292aa897a8e85a8c45a36b72fc9b68858a7c8b9592ac513a568c2ca53727468d1494a43116758a4b565a4af447da25497acd12942c568cab997f4728e88d257a515434dca29b2adacaa9cbe42515494a51136657251554a85b87b58cb53918a8f93b4568a4a54b544de526caa642d8954eceb88bec2d11908a9a3725142cda48cdaaac34d0d16aa36a28614fed10d162d552594925a68a124a50ca5b25252516994a4b555368f35) (br 146 (k 7 14 0x2e64b4c55f84aa247714ebfae8cda4af4bb8d9c2cd454e9b2b153066258f6a995658cbeb688a6a4d454eb6bbcbdb259d5b18da2cbcafa82acd0d4b54c4b572b7959a2aa74d292a5aa777859452e54b0bfbba9a69a6f534453505fddd4da9aaca0a2269ade3f21) (k 8 17 0x40c535114bd162dac9265491b4b9baa37210d140e5e8fa7454a0640e9a314d190aaacd11b66d049085b4ad574cd62864b169b21a296b3918a5da566c8bbcbd4d4ad4f9984ad4c4513b6512a7b8f91b15362b225c9a2aac7c8f972d990cd495a6ad51354adb24e84ad466d4bd692645eb64bf3358a17a8198b5544ac25089d2244c912c56893525e85a8ac2b14aa8a1d56168fae44cad2335b236438a658a47c39b0a41a86d95cdb462b44629b28f8b52c4c585d26432d17546e424e85fae44e912d117ec518b031456145f964a7ae4d95696a1b43cdb4a7a9ad96284deb6a7a8b856a46296a548c36d689130bb3655a62cdca9ab662d14536a6b5d3eaa5d54d624c5a4c865a2e549344a58ba5fb142e4712ee5aeab2d29aaae455ac296a16e229374facb6d25b55629a3219a84296a4eb4468aa462c0c6ccadab29)))))
(br 166
(br 54
(br 134 (k 7 12 0x1415baa6a397744e5ec520234cb9325765052f629014653b451675d45fca68e1335c99664a7c65aaebea981dd769b192d709f99a077715aa1a075949e5ed90b754d2f62a3a314ad2e48594881cbdb3211b251d295f8bf6596f09) (br 129 (k 6 10 0x66db54923ea38a3b14d99d8a3cd4d54b652a0c6419ab762c442436d569ae6592aa4c7435ccb22658a7d8b01) (br 144 (k 7 14 0x2b48d2d6165ba5f191225c9622b5b242cab2dd118f91a4a869c2d115ac948ca4b354748c95a4484aaacbd6ca1658b349290b47d355c85ccb4cdb7828d43cca2c5c912c8a33752332da285b93f414d52f8db148f91f30b456290b4be5a8e897a16bbb169329) (br 149 (k 6 10 0x334a2a6a66c642b30b4d4b74ee332d23329159446165baa697c943152d3352f4393baba6e315253553f01) (br 74 (k 5 10 0x11b5f45fb55b2122abd1d8a4ec6ad1e3f190d98cc946295a92c04355b28093b09) (k 7 19 0x628b920dab4729289a36a5ca417651cb4b1629a66ac04405b2c0c94a5a4b111930924aa4ada31549336220b154e16162a15f6528f9b29ac949ad2612424d95a4cd085b1485969228493a2fd6aa0a3a50525644bf5668a66d7466dec629ab7119ab4909274b5474cd252a0a4e66d16bb6705cac4d92ed2fa38bf6455944d1b52e528fcd632bd))))))
(br 68
(k 8 16 0xafcbd1d84a232519a366ca4aa8b1909d96a4a6cb1496a4a94897cb491424cd8ea234914996919526521b35d92897c954984a2367145544ad8ea5a20511aaa926c99a51466c764a2854f35cad84d4c17a48d155d3363242d0196866c064a94a232b1325c91a32a8ac2a923651f0815ec2d119282f65ab92051b10a85a5f29172cc84a5063224a522b4aa48d158a4a494d25518e91b146812f59b211455053347d518e9415248fc665a184855a4915448cd16524a5555251990858b3458b560288c0c2a3215158a4e94e80913998c920345485091022eaee9392764b6450d036cd665e565095168e213472835128a4ecce3a07a42af442ad2aaa7442c845eaca4ec26530d)
(br 47 (k 7 13 0x7f274b10b52f4b1949b2436661730d80cbc53a4c28d035590f6b0d56ca6680cec54d2b5e8539b258af6430b0426a6bd22c5ac0d0d17a45a07474994740ca3438bd2e4cd32c9b55831af6458ee2aca7a9af61697) (br 40 (k 7 15 0x111424aea9225f355263216b498e91984af4849291b248c045ec45099aaa6a4a7c8ca921b3534a54562c842dc9b28d8a6a8876b997030a329c8762972142934bd7e28ac52e4bd3556f0d119495092e480a169ab34b54a8b532d3ea4a3a2925c9b31111f929b30921624c836cc657a4645b99265c06061b3253345ec66422fcc9354b92f45e91a6ab661a7b) (br 33 (k 8 14 0x101425110b720d49458ee42cab4bece16297c65119a8b714e55c445bc26a6bd216978932ac9b09ea62ac872dcb2319534086f3b8cb16e37a7697a16c545c84a3a5e13abd32d56314d55b8ef0d14e4d825936b71bd8a6b9970316e5c96a6686cae4a1494194bf92c246ca3e4bece9ac657a25aa88c24e962859b2bd4592d3353b13b57ec641947192328b406564b45ec942c51f49d1392a551d33642232a119b0181951203452530948499a5e49b661a7b) (br 26 (k 7 14 0x6698d6754c6295a46535bd8ab42d2fb38b72fcaba9af44bc6f5e9dc365115ea7ca98c63b8b52dd02314cb4fc844f926b5aa62f4d52e5562f4d55bc3424d2f1cca721aa326d8a2d5aa24dae65c0c81a3a92a6a4ad036a88ec0c255b258cd52166835cee5fa572555459252589946c84ac753ab912584972a12526cc657a4a47f17e93173010952fd5649884d4d0397b661a7b) (br 19 (k 7 15 0x2ac6c9969f0b79298a8c8b536509445253369251ca4c2d2fb39255243493e58a5f194466abd232c2adaa492a5264a8e84f9b2931cccb28d8a14e56a4ca35a91b2c59b21049adca3629aa21dae65c0c49ad6a9956314d55bc344aa4a8497e5a99a495191194265a929b266a6749252a8a3e99cd57a494d533533406560b95ecb45ec9447e4a95474cd90919406065143565309484af97e49aa697b661a7b) (br 12 (k 8 16 0x10142420d49458871bcab4bece254c5194c63b8629b23496297c65119a8b720cab2b509a9af425319405119aaa6a4a7c4b5251647727d5a4aa3a2f51d1745694c4fa1d576296a46d9b210476269092a58adca34bc50a7d8a6a9ae65c0c2b56b54d3e08f6c94ebd354b9558c52756f0d16a668a7254a113a589b2b92924bece9ac657a142bd4f8cd12db1a92af9464199b1919b01959192545b99265c06064b45ec949aa551d336421ab29172649ab010bf9a88dccd0397b661a7b) (br 61 (k 7 14 0x1195ba4a849722dc9996f3566a54929a666ad4699aa65a7d1d19a6aa3a19a96adcc932e030313527e4a968d92c59a8ec844a51f1270b2542561290a56b10934cd7ed992894a57212c496a42d923a9d5c884963252e54212658945afa5f292222b96249c2c5392a5c97ed98caf495a5e13b5117a6ac25219495117345998b926a90a66ab0bd9ab24cb2fc93266426a681cbdb30d) (k 8 14 0x58d1d1f40509444628653169246511bd8b7274849b349458ee2930b2ad2fb394916e3496297c65119a8932dc5b957111565bc26a6bd18a18a58d1ca3a9e89ca465c04a5c445bc266a4ccbda98c532e929f1455b5495e92a364b19285fb656a2c5518e896a92929735309f5cdbc8ca734529ea5a5f290875ba5f1b6291b66c8453c87a38bd28cb932d3e18c4b54e5e1265393abd32d562423c93ac53556f0d049906b726c86a8c4de7689a9d8a16ec52d5aa24dae2ad9703))))))))))
(br 173
(br 61
(k 7 16 0x4bd534ee028fa160d7011fe22d11a28cc844eda25c94e6bc0c524d19092f8c8999b2b9464d188af42051168897947114257a9d04e9015056285b465a4257a90a06cd12d51567689294b509a98d1549294651f17258a3f2d81b542969bcbd0b17eb9a17535057a54cb74452f33643252662dd539b983a58b9ac3491174b202cb94f37978b7234c9197012f4326529d0d73265265a4c8ca9c3265ea9cce830d)
(br 54
(k 8 17 0x2dedb21344569765c962518bb4ecb742da24a8a0adaa4a332d4f896c6496c851181b1418a6bcb6060e681cb51b90ad490862ada68a14a4adb211245d1c4b68a99097268ab65a112c2cb55d889656554544632bd112cd2ba59d1996911406a64a93e3455213b96c655d40606d512f296a2a9294c2d1115a5fd4d415e95f10e3ba4e54d4b4bc2c9baa72f44643250bbb149d4cd6e2ecd322ca308b6293a99adc6496eab16e9797899a0341af82ae5ebb366b24853359d372ce5ba6f2fa9925464a1b06b9aa72fa382dc8535d5a469426897228d8b2d244baa93214249d09d5b9a26c9ae549565ca5e530d)
(br 47
(k 7 17 0xbaa232d35497c951631f0b4ecee28f25bd8aec96e228f2521697c26ce2232d253450d3448a63bae65fc96a6bd08caf4591dc812a65a42c932ad539299a2ad6b21020d335450150512ab1bd0b6a96a54d3b42d8a669534ee8ad12770304b5d94e4baa61335e8693657264a25561775351d270d)
(br 40
(k 8 18 0x1a32140408942a126ca928ca7e5a28cbb6892a28f2d15396c851181b142ac9396ad4485855265a15a88cb6322928ca232d84af4969525557a81b344a509464aaa22b0a332d6892d515412f6a64652d81b5451d5957d2f54d415e95f2829bae753444a9cbe4325252129499562529bd0503b5a25595b92129284ca6be2529b9294df0a68ac341a98accb54b495192b2a5ca527a395321cab2dc698e650d7344c4387e4fa8c7334ed64585310c5ca0c7322c9651d372dea635c95344b72e4c955a265f0d)
(br 33
(k 8 16 0xcb344810b7444819692d4ed0b68b149d2544ed8a43c0c81ad494a324ea120dec552418aad2e4d14baaaa4c844ed0a4850356c645a8d11e732238c31196af40ee976892a5ea06cd25a4b529406ba3454525501a9845adcd381b544452f52571458ee4bcafa5f49b38c59af11a98a5a4f0b54c458eeb74452f90c942ee4ba0645d05595b929af921495674dd334a45b92e87252aba992546529a3843aec8b28c971924baac2249d96a4234cab66ade5f0d)
(br 26
(k 7 14 0x224103213455b2d10396ad4112852b4b58c9552d62284af41553e32cbb28d7a4a896ced5f54d474460625da266b1428cbb6895d4b51181b5429255c245ce13535e9532dc9bc452f90c942969ba4a53a665ad754854b94a25595b92524284ca6be16ec529d330b72ee2729a992d55d61495192d692ca68e35cb709f41a9ca9b4c7313ea31b2ab0a9484d94faf62aea63ba5e5f0d)
(br 19
(br 134 (k 6 11 0x12655ad6334ab5ad2e4a6b2b72669090994d7c998b74cc55a5ca7156d71a3674de83531675665a92a3225d5952e5293d1ca9a66698e613f6b51829d476b54d2f2f) (br 146 (k 5 11 0x4a68e8896e9790b4be924bd41b89114bc97d26cebd54c5656585abe0d95699b415cea688a5f21) (br 106 (k 4 11 0x88acf2d5450150512a2b45530978ca0303) (k 7 19 0x15a4b8bab6abb2127503044a7c81628c56c932555622e6a7b15722b4ab2fcb72e6da8c8518e65db15a228321a4888b1479818995493b2d1128c93a8495d44413ac559575446bb095c462b525c9a244aaa4be332140cbaa134996af45ba165e92655ad4a9a422a4bd96a06cd))))
(br 12 (k 8 19 0x9f2dd19204d140c2b442d4149a22102971e56f2d9093b54d47444b781b1435c932ae5ab5252226424de12152348b2ad2e4a13451122424d8a88e14aea06568e288c64bad265a4845692f9085fd1d3b4de232daaaf4344bd96a06cd08b2252d6889f5768a4a44256d68cb501a9868c455244d1f4649da232d81b5451d2f44484d244f1dca3a2297a9367112b9a13535e92f25f5f2dd5317a62d045e96a66c46432528614140ed6895656e4cd2121329af9254dd3322690ca44ba1c94aaea62b32d5852546443946a5ca68e32cab28c2268328c7334ed634ca72eca3c19162aeaaa93134cc5b972831cc9621ea650d331cca355a265f0d) (br 68 (k 8 16 0x50eab21222595458c95568945a4af413a852b65a8ca222b48da12bd23449a162dd114f97a40cb64214684cb42fe5b116892d57d5351c96c4606c514546e4284a32cd0d194a8215584b456196a028c866c650181b542530b2dc5596f2f50452d334bebb1117384a27535e86299b0b2dcd496ec3a6eb9d4c9b956a9cbc5ec4643250835b8969133074f21cd7a0add2616e539af41258b74a53749ed657d6b5593312990ab26694e6b933b3a6f41a9866ab32d52d2546496ca68e0b729313418870fc9f518e669dac518c91bcb6358a6a1a265d9a78322c1aca1365575554989a662dcb9418e64b0d343d4ca9a86998e651aae5f0d) (br 134 (k 5 7 0xb5adc4f94e5596f530a352e5347096a990e5596f2f) (br 146 (k 5 10 0x4a68e97a225b8b7a49472df420e6bf5cd09a9af45dd4352e168896e4dcab54e5f21) (k 7 19 0x40c659565b8b7364ab4f9625ca323b902146c568a92314d732e06425524ecb42ada214639cb51b9089f21cb781ad43093a84a4224281c6468a32c2ab412785568bb0912117742caab25097268aaaa4b0b751428c9a31196af417b53968eecd07759d7b22299a035d2cf45688831ccab24d01a99524651f4b606d5))))))))))))
(br 75
(br 194
(br 180 (k 7 15 0x1b2c54b43ca5acd0c4af462b450396a8a4d539515aa3459b190d15265a4e92a3455aaa99a6a83558a88d95514a66b09096922d15692a4e9521a32d669ab0113715b535b494a16b946488d257a18a5494f471531f9a8d5122c547e071d12d5b5555758a8592a4a49542e3a66c844bd9b63d5351d8a2dd532832f16b53e5b4794947a88a3cbe024a513465b30d) (k 8 16 0x336262f7135ce9e27d03b189aa928ea5aa0a071f44eae126c1ca56f54696b70459071f2225fe0c94dbd6e4d850af4ad404b12fdae47d6f24d564fd4c81906359160c68b1cd7e37881a1d46658b9aa6bd435034992949466c7466c35561cc9286b86d9c35962518e7372374f4fd1c5f9ae35cbf498de558934453e22d8f23eb795649d4c49a7c49a8f035b98f5747754ca9a7d21158a9a06b72ad373b10128f06404c52c60660cb5e5d6f898a2d1ee72f18368c775c57b59c84957535ea430b))
(br 201
(k 8 18 0x5f9295595747d0e4cd835bc934fd4c4fa3e8191f6dd57a9adc5191947511998b73149b226d1466522ac9b40db227ca940e032f11f4d8e649899a032d58e061bcee1214765280cdd3f3b1535e93b47495336430b13eaba0697a762f4d732c32d3e43b1408362d3d974dd6e559ae65a4e520de2bb66beab29a96e49a4b295886b13e572a692a1b6f1579724e0254d2f13f3b6c829d3d1340cbf1566b97e4d94f4dcbf5bd4ca4a972f14f2fd6f3b99826ea6314d581add3b32e3e2963baf62fea6bd12651c861777)
(br 208
(br 187 (k 8 17 0x40e669b93753e5225337b5937b2ab2b726e9985f9163dadc9b35c9f0f2ab94d4c9ba6659c9bd2c80a1b7546d619490d5257392d1c4993624d466589320c9ba98f624cb0a4a8dd1d3e4cd012031f0b15c97a275a26599a51d1c6ba4d562e43590651936c50a36293abd08b28c9b62a3e99a0258afc26d8a58b4462962cd5bcd41466baf5212a526378f652c21c93b392b534853e1378ea5ac517e934049d13acd5bc4428f063990d52ccbdad8b10f8381947b99498988ca4b475654b5454999cbc4e827d5a4ecd55d5558a27c8489f88aeaabcd49aa27555e8d12a42c49b2dd8a6bc0cbd0c5366da8cc865a5bc2dd8a6597e8ca4d65149a8ac481d1cb0a333347e3a2035323f8f1dd9b3b096d2492a5284957535e896d4ca35ce430b) (k 7 14 0x4bd0b13a5d57a485292330956cd42b93e5897e53858a3f21585191a3015693a3451155485c65495ecb49a9025e95290b34315a21a3474bd0b8c9190d19ba333584a02d50b9465495e85558a53d1d512aa89ccc5ec7e6a122c532cd7818c52eb2942e431d0aa91f472de6a28f616257f9490151c5cb65292da48b14a7978a3a06d95449794fa3ca6d70d))
(br 215
(k 8 17 0xbd334bf34e43b062bb1eab05898b3360d6f15c93a9a7c40d8ab790394a3e6fc9aa8b1f5bea6c790354f06b719a5e89991635b5d57438a34cd435587769c89a23674f84db14669aa86c05295bcbcd38aec7a5e2f5034995363c8fa2cc1c0d6e202a2a3b374fcec23b495ea430b089ab4b121abf23a4763e2badec1926ab0d14a4815643da6f4b1e4b199b0649a7ea64443188b28f0635953b788340c88a2e3ec511f6299a5fa4c62a5a66a748fac427d0396a328da4a88c0420c6b2263596243a4c9b6289090ec55e8871acb16a95344cc1a4d7f295b9011579aad6b127466a428eaacc1f3cb0a2240a7c6b97e9312d40f562ff06b788b8fadc4e9035b9569b9d889b46819aca59465f9365cd8b52cf644f66cd9415155955a77331375cd4b5166ad996f8397892a9e4952d47692bd125a990651c861777)
(br 222
(br 187 (k 8 16 0x1830875197e4593a4198ca3ade8fdac6c93a589ec5f95251a069331e22d033d9211625ac0d273b17e2a4b108190a1abf49d4c3449b9a85eccd0328cde2b49b2e902334cb49aac24d2f8995610dcba3f3328c68ae2a4d8c5e9526891b90a1ba32ffb7136559265fdecc618a932ac68a1a9b0bd49936bfa9849962bf0bf498d77f121629a31f458b91264194647d36c50a362af4c1a3e58b4606b713a5894b35a2631490ab43ca276118ad19b858aad6b54ca3e0c6b24ece2773324d533ba7c4451925a8ed2488a1255d4d7a4ee430b) (k 7 12 0x85334a49116891181b145562280a32d512f4cd1f505294657a40d4996d146893347e22555119492d2ae88af4cd156b2cbe32336433515547d195257a524b958462aca8fc666a122c58194990c744f949505592a73597899cbd6e23a7932e6314597a3b552eab1ac32923e8e51c9bca494b66d70d))
(br 229 (br 180 (k 8 17 0x19929d8a6ba22514aba82c568a92909524ecb48c8b2b2aa2c654996af423e62b44a94865acd129445a2bca0259d7b8cb5447c8128e8fdac9b25b038ca521b3192a2d14a61246643352069a881b16268f87320c62a4ca344d03a4903b094925a9c8f248c0e331d090aac8727ea64d53346499c74b0ca68e11362cd49d26ea7afeb0ca5015b85de8e53adec513a53ccca9aeec5b0289ab2d928aa4c0489ca65f0d) (k 8 18 0xad2c45c57a86afc498935188b65d1c6f1ec409262b8a4cb529495371accba3a7c19b5331953399268194647c9340ca3b5aac458c64d94635cbf438aca22635ad834f866c0466ac481b64f640c81a8d572f106226a992a8193e8322ca3628a7a6ebfa0da2202632f63b6683b22c5e1a2632269f22d831ecd621a5ea4c49a268b28d7e0c75323f1328c8b40d36b7356a38931ec3ba7cc61429328c45afc4f9166b5b91f4dcec5cd4f52424d7e55d4d7a54d8328e430b)) (br 180 (br 134 (k 7 11 0x137484a9cd55917f5bca45b93e558b74e94e94c74b7a36ab929a9e3c96a6a53d5394956539b36b02fe5ac529e6a9989f8c93329d378e8344bfb3aaabca6f7558653470bd9a902a396e20745554c7cb5498089d948bd0f6bf6c8489029f1726f17ab7628a1aad4f2f) (k 8 17 0xa2c6494c2521032ac4a2c05a26b9b25f8b9554a144490a6aa2c64d1243495e858af53b2d15368a9231e88db51952642465118184de8ea8a530916297c648fa33219a92123280cb6ca2273558519254d15250321721406ba1472d26b194050922297c850baa88497294a32bd0a34fb449692303a2b14405194465a4666a465095e90154a42cd0c5688d1aa92d16e979163b8774fcd57b33e85d9c2c65a9c9b3038c84a6f244a32bd18a5ea7c1474762aa294b46124651b80b548ca9e9b97b157671dc8fa268b9a85caaabd586a626ec52f4b932d3e2c23557258cd5522a49f12651ae6bda4827e5a9c922c532cd781827d729bb1462aea4bd75aaca50b336431d)) (br 68 (k 7 15 0x4b6424851168b14418e64997e65949968a4cb496c86aabd15d464ced257a122c535e06244952a49d688a9b1456b072942e431d17a90b344a6aa84a3223f1d1b3194060623f1d0df294450168b541263ba7cab11655adc5f93e55d4d7a42d2f90c94498a9ccd472750117f291ac9b2528b5b9ae2049322d3e978d1365570d) (br 54 (k 7 14 0x86a4c9b126a3116cb086afd264dd4c7b18a498a6162c52e4d63b8a365a7c588d61375340db24e8d74990328c93b5aac20c9f3189fc1851a07475bed62c501364f61615e68eaca92a2ccd8328d572f2a6a393e24c7b17aab27cc61969f162ab159373b19a508573549f13e832fc6b22643a2ca326d8a344d533562136c54eadc53cb9a9f4954d7a4a91d4b6430b) (br 40 (k 7 14 0x12651997471ec9992618a58a8c931725ea0ccba3a7c9a865a74d9a38b932e520d1334b9a3ac46b8e881ac481c7cd9b5926ab1464599644d3e35cbf5ad0e4a466c04d93d82d4bd4e9626cccd8328d572f09fc1a8e344bd334bf126c53182c66a9097a9f1587b2ad373b081146951469f62841946c55e92d4347942451936c52c5a224c9b28c8b5f8a9434bd4857b66adc63c8b293675ed535e8c5336430b) (k 8 18 0x4845d2b58a4ea03453348483b92aab952ad80a229089d46d114856a54575253092eb215e9114859b352920ee45cd4d140e3218abd2a503346222aead3360224d9747e432d16e94955588bf32e3e3a835946b714645a7ccb629215251949c742d4cd9a9523169290c945b8d5336022ac9f2672f6c8b732c4aa7d8b0d0a7d257a3352d90c2c92a3ea49615c549436c64ed2f51ee628c8317a8695293136abd18c7af4a934489d2521db849936b70c639926ab4bef65ad8318c7b17a54a4c58b0651926b5aaece13ab717a54a4c7320c2756e43a6c2f4a949936d71b258926aba984ead4b124cbd0b751936c53642f4a32c526d732e061264dcec6f32c40cf72f3b86b18a6c8a3315a265d3c65921568c5b09a3370f6364b155ad62c4c5a985332f0635927670e69dad6a9926774f8a5a76a7aa6a4af451c861635)))))))))))
(k 8 15 0x1211295549de15458c8a168a92bd1095ea7495a32a09a294a0617ebd8884295a8caf52b40c4a56e43a163794142d2640c845b850cbd215e97f1196b1468a322a4bd4851996b34516222ab1194a8226ed15846895a5ec265a1a34580897a972b4a44a657458cb5423ec52665d6a68899aa8d54c495a88c6497b3a88d257a2c6314bd96a14792a2ae8f2912a4a3a3e99b360629ec52f46292b37252a8a175513762d24cd90c749598a89a369b8a2d7d539982decaa9b14a7909490ad96a926ac0480a32a4a825071e52593330c9585a1a4a5aacb665e16584ac250d61a09598ca932fa38bb484a3c9d41243511555cea2a0a5eb0a07338e85f9a2856942155b6508a68d546517a5095a3694b4bd892bea5dfd61549615d6a24889159612d512f5d6424bd4796b14326ca5ea76530d)))))))
(k 0 0 0x0)))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, false), (103, false), (135, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3.main
