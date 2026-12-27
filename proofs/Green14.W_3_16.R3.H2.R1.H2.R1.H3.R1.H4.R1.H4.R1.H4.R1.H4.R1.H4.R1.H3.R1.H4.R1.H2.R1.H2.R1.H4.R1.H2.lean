import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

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
    ClosedState 112 238 (0x20000080008000000000000000000000000000, 0x22840282220000000000000000000000000) := by
  exact (br 116
(k 0 0 0x0)
(br 113
(br 114
(k 6 19 0xbb0b72ae5a9d97ac93042ad7a5a9164bb74428ee538b14c65a165675babca929ed4581584b15e9695da6a2e5826bc749391a5798321404172a4a7b69a8a5aa596a5b9829a9af03)
(br 144
(k 8 17 0x5b5552026cadc544b7534c4945a6aab19969554f5752a622bd49c649565ba4e1532d2dd270d661d3720e8e61c657b2514b4dd5ac2a7a8092a0cf2ad928540caf3646793d58592bd3056e23569554224b94ab252d516a20852bcbdb2b0b4b5153793c745c98253452d6f54547649766194d51d832d29a92af6326c85ba32a8a96a3cb6024c8d92f496b02819b25ea345e9614a579568ad29e6280adc5856da5a6ec0af26c97b278ead424b11cba622b6128089eb252d48cb5a888d594bd2b54d496f62857b48ce24953d4c552235034ec40eaabd5945ec945457a63551818bfa5e7651d6752ecb4d131a3a6e5667e5968aaa97fa88b4acb474ed6736b3fa6965a5cb63218f594adb3a6f52e9a92c65094464ed5)
(br 140
(br 150 (k 8 17 0x60b54dd1aabd254609922cb4b5ea1a17a951e5ba7f151305014c6ce1bb512cac1ac9814c501a5d148086094381183b16457154531ac9554d45c9766497a60a56ce2f4c1182baa8679a5ad460a6a2a4bd6e8b9374c4af50e1fc5e9726ea1d7535da45481c495428da54af52528698b7454c34408c2b8aa28097ab564a6a2a4b528492af59e13a34992549555cc445654ba89845c8b92d569a8b428117a52d5588972a11425bdc4376ce5e565baa97316a91d494b96ba8c5a54528d7a618234b6bd1b5826492a33cb32dcb9324c36e892b24c32eca12f48518b4796e4ab056ab1) (k 8 17 0x13f609930d13f51e3aa5aaaa6aca50a76b5165a8ad2a68b4a9ab52a3559faf45353fa89825356a4ecbd54549aab545358535565a898f5d5814ed655a85457aa5b02baacab58eb744ed43526d2ccb1a0d797da67e56cb2d0c4ecfd49bac95352b260d674dd5b51d4b286a59deca52d5e5954264cb2d2d7b50f1e17a57aca61d9d3751f3a3742da6ed59d97b61d5b4dd4ba49494ec5e95e9da92a312a9da937528f6712351d5959d7a9d8dda4942b19fd148ea9a6ea6a6aa96162dd2ccb52dc2cd3a9290a2c56ad11636ea4abd35c5b93aa09a25ab568a515354743cb54b5b48a6ad5252d292af45ab55824742ccd16ed1555304b2b0aaaa8abd2aa5d567a2b56a303))
(br 129
(k 7 14 0x679a264ab26a9436ec94304d9c386caf4ad2cea3d2d871435295b7d1826cd7d69648ba9b3555156928f4b5a8a8b2498ae258af44bb5cc19694759ca896750d4ba2a5a6c9c46897aa28d16ca345392e7f4d5bb1d1a24f49ecb4a1325aaa689ea632d25ad5193255e9555a5352632d8e82ccd19b8ce4392e539fc8493a2c5b28d4d5bb11)
(br 132
(k 8 14 0x14596b24d1304648c1067a1c95609fc5e53d3f8dac90a16495e5da8c93a6a5b982d996ab46c8d9918d12358136592968c13252a3653748cc910260cb4af56c7412ba1275792833d9684aa849db292d15a5db24af192b70a11fd2ac36c95b132648c9c1a5464d9d8248cc968c34a58a318240a9651a828d2227928298a0e5a4b4d924b1115b3b6492d434af94e6ba6ed392dca8d63aa775952e46d52d2a28a95185ba844c96ea71424955ea91424eaac2455e51ab59e146cf59896d2d3d28d7224b270ad254afbdad259549a2adc9eae43cacda213d5150a3bd9460d474f546597621e53db49315068b2d15651ceca891a2caa8a8d695b8a3234b79ec45920f25194ab72bdb21dd274dd471425c95a1fd452acd61426b199654948261cab27cf49687f3667aac9e459e86938fe5ba5586dd)
(br 136
(br 156 (k 7 13 0x544b764cf54d2a355296a08c952b0a52c1bd4b64a5a95baaab0d1b33521a2dd279b935146a19684f56e9baa34b49c6f64b549a8328bd6a8bd52adc324fe99d44b29c496acb27162529aa52d87353c9651d4a51873526a9eb553a1867f2dd274d5b2166559fca749d22dd) (k 8 18 0x60c34bda5aaaa0aac4f5556c8b152d822d31d35555a8b2460a8448a669e90da5aaa14ab72353530a5894a9ac9db2dd055aa2939694ce4ac92dcc3528aac75826c83690a54ae464c94ba94b310b9a8d541b251d552a4490a4cd4728e4a5ca34b498254a857a5a4a314b51b6299ad2c912ac2aca17a8d544c32deaa9ab64a0933a5b061a0975baa29aa4e2dcbb2f51aa311a53d4b5bb2ea8a6b331955661a2567a98b64ac90d51a4b696a8a33645093e57d56678a125ca75b49d27ccf5c9666c9867f0da5894d17b8d0f21bec5466159754666564b1b48bd2c4c96cadcc69812947951947504da28d592c6d26cc9c284b167972619b3356ecb52f))
(br 139
(br 147 (k 7 14 0x1696ad49292a2e049e9aaa2b64a14ec50df451d6a64850aecb333c8e162c92d4a116e67e6cb62f4b12e4b5364c12cccf37851b24b728eb1972cf30d0662d3b58d572d0954f56e588834391620c8b1bd9e1525ad7c5b163875993d524475636957d2d55b742d52da2a4a51ab22772d5467b41) (br 153 (k 6 13 0x23b5f5245ea935529ab0a92a2aaa8eb75412bf2d15f96a828728a96ac4a695f544d98e8b5ade4baa69badd5f5465b5926eaa8baad2d94e4baacabfcb6be36537504b5aa72d526a257e873d) (k 8 18 0x286dd4ec519625055561e76a4c954d04debebdce8a5355b2b6a92524d95ba873d27a565ba636aaa093d375b30d14958b02a0975272a4dbd6559c60e0c5d662a0cf4a4a9a9e975a0a34aca7a4398c4c4c1525413f9c6be10d3128250cf49ea1455b749ea62b11414c71a2adba58db55218d2c90a58a8c624b242962bb2d6a0a9ab7ace9bb66cd9cc506dfc32d6a9edc9ea82bfa9a2bf87b3a6fab1595d6922c5659ca82a6d8cbaa82a6e4d6f2d0d5525559ea1a2f565554a5434b3b54b51926a9625ace54d96d442dd2a51ab2374bd58a7a3756327b2355686304bc96364d6fc1b66d2a7ab3adc4947e3991b6d16f9e91db3ab2a6d465b45)))
(br 157
(k 0 0 0x0)
(br 145
(k 7 16 0x2ea4a94997949a1c7450db33d03367ede6b92a4770635cd6439432dd6250e7b2d0b2d64c39af2f8e86cc74af5267aa0a5296d449689ea5f0d4b70e439294b5af4b151c3959cb9ae4bcd761c97a7a58adc35e5e545439ec367f454dd39)
(br 146
(k 5 7 0x17ab50bd5accc9bb02a4a874525aaa8d52bcbd51939594a0cb6b250e5f0d)
(br 134 (br 150 (br 158 (k 4 6 0x2854699b545d97ad934650893e8e6280a82c9) (br 165 (k 6 16 0xb8b544a942c12b2ad28eac94593a6b7535c1915e581bfc9eb2b2a8ea0a6a566a3b115fa8933a0ae2ac9594d6eba724ea38d7bae4c57ece4bb0e6bce543) (br 172 (br 67 (k 3 6 0xb72b4d72ecd528ac9) (k 7 19 0x64ad545364c09760f66bd7caf54cb8e0d519c931ba8972dc67d06558df6735ed6a316b4e6a2b8a8254cab9885c649aa6c90a251515be72bf95f1596b2b8a15c5794c6ea331465fe4e238ae3392e5d68e6b90430dba6493c6c975a29745c5514c5b24d552429ac5e96a569716a976559b26b99279)) (k 7 12 0x286bada42aebe7f2874531a2d47fd89716ca8a405395c6ea54533514a8cd547cf8a3dd72220cbaacab5e1d5f2af069528e9c95357d474fed6a18a15c579404a3a8b31ba8aaaa35f4d541d69435555108735ecf474d73e354bb35cd92cea3956bdc895351d87302bcaa35f2af06a3)))) (k 8 14 0x53cfd671526a9825ac9c18d4a533a0a85822552f28d6a28c8710ed1142c36e89d2a4c164e042d5514cc57d15ba266afaaa14609866b8954bca35a8b4ad4c124e9faab454e59212ab55145ba8e49d47a5ccca8b4294ce5ba24e99a72dd2d29cb275612ad2b0a5296b39514a896a9ca66a2b773abd1ba1224ea66dd25ea2a2982aaa82514c164d944a8f2a8a8ac7a661e49525c5ea8cbb30c30cd64bca35b81fb73271b88e4b9aeaba59315651d27f3d58d274e46ba86b3a8e12b815164f4b27a4a93d9ca8a3ca5f871469ca3aaca7a978f36916eafa863f9439cd559224ebd22ca725c9394e4baac54abc215455557ab7146979324492ab50f297b4452d8751d274ab0dbad9)) (br 150 (k 7 13 0x4c54926236533568976e9312ce4b9ae99d0d7f3cd2c294ad6099e4c4835e969515922e4cf6ea1c5e549c4b3aa68626eac92e602388b9408b8c04b95554960a54544710b755a9b0116f31649516045bcc57a324bd678ad2ccbb2e5aea30712148dba9335a45bb655a60901524b9377622dd3549f4e2df3a0c138a6a46d0cb7c98529c4a4a025ca345a94ab7bf949404b9544a3acf432ded6b1) (k 8 15 0x9e9439fb643667e17ab5366eab4d546ca7a29ad92d67e9acdc2dd5e34451a7a58a5eb71c459e7f431fd356cb745ead22d535578aca03754bd431a74dd7f5ba6aa1ccdb2a4d2c5b9aeb3a662f4d95a56a266aaad2bd6745ea6680e049eaaad9525922d47711a27eb75aabd492fea7b2ea385d6bea5add5550c719fb65bb5126e5aaaa4fdbaa58a4da555a88fe5554ba1a6b451496494d325b25268abe96528ac9b48b920268962d92025692ab6972af2f56a515493666e404a4a86911b4791a22c57ab514db3b16a1b65bb27)))))))))))))
(br 112
(br 144
(br 134 (k 8 18 0xd135c2caaab05315a6a6afa822ecbd2bd51a6ccca6cf45196691923538b364ca748f56176a320ca748cd64b5113f8c9b46a32ccb2a9b5348f2e20cb31675348f1a534a52cc59b0523c19112f523bc8c14fcb348ede4455f505254fd4d9994d9eb146b97a578c4a7b6922257d37066093f535559996691ca4a9a7eaf89bcb6d61b796add97085b2cdefea6829f2645976a6d4ece4dd3f5359759d5e14d5ba7e9bcccb388b3c51a46999234fe6e2461ed4699a9f2e65c91a7f37238a9b064be46a7c394d48ccf2673f2669fedd372b891a7f37247875ccce4cc3da8c834dcee33d93534a6a0c735cd3f28ece48c99a46a9d349fc45ae4ce4ed9) (k 8 16 0x5451904dd1a3695a5ec254d2caa6c6459c6d8b452c42673f33cb36299a19ea9966c52b4b4af6129886bdbd678dcf4c2a3229aa4a635320ca34dc60a6f8348db254ca922c9bacd236782cd8a5eae489645552d291d2531a896f4fc67c451b9e8cbdbd7f27aa6a7f11556672d0bb1ccb7acc59cfc2767d6c52db2ab34d628c52ed852228dcfd4d9e89b96e8dacc87a928dd4d9e15d5654960a9a9f99f1149e6725))
(br 134 (br 150 (k 7 15 0xb3295230d9b48a358d439f96551d3f67d9c2cd3f48d8a48d316c93fa38c5679314fd2343d644da1230ea751d27d186c8d96aa9f6a0a754b5509274d933f2219e9fd65534466e3649d80cf4c11439886b50d829fd2c4195e3da7e9198222d9e22c204a948c8b41ab56e48ca54fd465591e14a91abcbd508af1cca3628d549493d85332c2aacd566cd) (br 153 (k 6 12 0x26d3ad7b4257b2689294b3152a28b0d9555a89375793749cd93d94a544af98888a6caf0c62eaa6bb60d2c2a6a2446ba4fd3133db2a2cf450911b4932444bdbc941649b2cd) (br 135 (k 6 15 0x33c314cdb48f667a9a9898229b833055350cb633cc14c4d2334c13bd94808a15d99f730c14c52a29d635cd5350e969799ad90f24392a9894a6099abd) (k 8 18 0x4a5014f46bd954726a9ee1ca0a7aa1d8ca1935506d37b12f334a1cf6d36f1aa2466896667a849babc8ca4abd8493d33c59d1d9a4bccd608b5a9cd74dc536cf6314db30f6b597655e4d732529bc8cac919536cf436ccfc50d5e50d63146af2467e54d554953f4f6e62c6b9a46a1cfdb219aa358cb388d744f4af598f66c8af3659e4de464f559147672cf439fd445fd53b4a5e5a726a19821ae9bae629d674dcc61993735ec6c9a8d439fd2c6795e5e8b7c8c7b25ea5a8ec133db2304cfb292350cb5ade57b2659ac6a1d94c3b264f56b91b6659a878114d5aece2f4d9a393d6bdce7f451aa608a6d64cd14a60e0cb3337796295f2bd434d54d9e892d65314d6023366ab56bd13d52ee6a1d968e2be2acbba6a24a6ae67b14751b26b9a873f1aa6497731305b327)))) (br 132 (k 8 18 0x2cc3454a50ca39f9673d3045ea465996e679832d13f2ed23529822c459ab59e6b8d7224b33057b251061473d4bcb14954a28d439f9821323d85bdac7b48d062893d2d97364d2346a8c4f65a19f5d5c53546d5e7914992aaa9e87f96ac56605a8d2ba919b47d2476d27452cd4445673d4a8438f24a8572ed4751a94468f25892ab30a32c49559cfc9a9b2a9ade9496296c8d7a2929d92b4555459a7e9ba924acf5a2c528e2cd6d446ca62859a869fc042c2ddacea39fd1c87b3c519234ab164a256aa688cf365479a859a8c92a227f3643f9b2cf1466ccfd699eb34a8a9288a7211ba3a02b31ec889b2cf48e6a364679671917b0f1b267c8e8a33d4719ea3cec67c442c6a260a8ebd9288c95a62b3cd9119446d2a599e9fd1e5ad5) (br 136 (k 8 16 0x1512cd332d2989664f59e5ecd428d3e9e99e6b98254cb3b5cc15ecb46c8cf2d4d99e85ea8d5927e67d2d3d1674f5855a53e679ae5a60b146ca66ae8a113328d4e42a6a95314d131ab3b2845adc8daccc1a991931535cd82ce7f3d3065ecd11b4cd9e59a622e4c516719297313365a3149bb64cf27f47aa862cfc96a728da66b3266cf25a6ccc67ad512f9f9822ccc533cc0ccc29d0199d759a28d7318267a7f33a88a329b594f48c98acd968c133e1f25) (k 8 16 0xa2ced6536467ad4c512a68b3445cb4a696e6796619b4959485365aa5a98a166cd3165b1b25a28a9c99aa116667abd2d8da772504fa8c951ed4b4be9a598bb16297acd824b54549c368954494598a8ca6e0cb3a5e4b54556527b98a6cb545c1acc2f92d46d6698a0c3365a4b582a6a628dd0e8e2969fa9d4749d45147a59632d29a93a8eb497acd4d5b219a4b47751cda354f74d14d3459a64d6350daa3364a3349f96cfc334bb3468a515aa3355d4e64a9a858a8ccd96ace02146a5d149896735948ab2dd4712a8318cd15cc334b1256ce5b92d5151ba3acd9e28ad921cd74a64719)))))
(br 114
(br 128 (k 6 12 0x1324babcab2ec5ccc530532a1059d059e5d97266cb4d5066d04b92ecc15596a1295b963490b34c692ab0a0a8eb36798a60a85ba28ea1aa6a6b3ccd96c6c55841a6639982ab6e8ef1725b21) (k 8 17 0xdd2d636c10a0ac25eb74b540e3729314246b74a4b1246d5818a14d976d11a2629471705998a15257a92ab98898d24af5b97ac118a9886796262cc54181a3616e9e96331504418faa949d56c90a94dd66419168d8c9519492e537296e976176b12acd5176c12f481a6f296bc7435e36649a255c841aea5234cf6e852b44992e48d304975782de52c4b04609ae48aa423c891cd8267abd5651992172c92d5763b8528a9304b9598c155d0459957590b32acb9484a3b9a645498a5c893b74a955b24d55082a556a1b265a0b935cb3a0b04cf04cad65999a57983415094d33cb35a8b529a9ca95bad11ba6795696cc433d6a172aba59ae9bca4a195255982152a722caf12941adda24a4b75c94d62b26070d))
(br 128
(br 89
(br 110
(br 88
(k 7 14 0x4cd355149ace49c95234529a29359eaba2dc3ca2c6c62a72a2a6b190c1a295266c748e9524ca92c4a724fe3259452cd61f2d13f4a68a9698758c9d30452a8a9acb61e5149ace62f3b26a6aa626194a5d4d54d49aa931d60935254c3314a5488d5254a54f53a304a533cc5969194eca53159b1105546e5aa29454e9456a99aa1)
(br 102
(k 8 18 0x29a50cccd15142a98a54c6d0d25a86c248da3210b652a4551d4c584a7a43d3f27254c6c57a9319a6a349f8f28da12152c5154950f24893e67a16925a5492d5192a65a304a933d5f1d2868c8812accf2850a2053b274af1e4a12a72a4ec6a3a8aa2749da04a96296b29159489825088d284c1a4a3210ac11c481244a1b28cf14d8ca923896e678f285344810815b86a61a74a1ba88d30449ea29ea3aa49641fc5b408ea469e44752d9396e6909f30e4e3f91aaf96f3909f33cc348a3a96c652a4e55f4a5195a8b4d35515652913e67aca914352d1c4a4a5246b058b1107f4b51d434f24b445da43112d88a3a869e4d24453b9492d4a53b8487921b3925b094a5422d329425396888dad24e916691e486ce5221754d4e52d074af4ed52a5)
(br 81
(k 6 13 0x12d174b5244a910216c811029ecdc6e2a4992054e2a4c52956e0de2d907275bd7f2f6b5b429caa7372dcaecf1334250f25d229f0ea408cf4c92d23a854454ac711da49099d95e88942d5)
(br 151
(k 7 14 0x10f29b5313f5463b8350c87a36304c721a8cb54a5212abb29194350f4273a18229daa5295765c7a148e94a4f9565a487d148ea7b09a4dcc3c94a354c130e36949454e61a524c184a84285aa468f6304d14c94a61abcb4aa2878b5e0d299cc444f61e8ca233b)
(br 158
(k 7 16 0x156a109d52a3aa923a3ca644d54252884a94a28aa52ca5414d4b295f1d549094b5394c8912a4992556acf0a13c93a4a53518ea52cb1d54adc9f0d22751b42542515094751b578b588a5ac32caa2a6a8896a529392eb44b49424aa8a1e4999c879625392656ad5)
(br 179 (k 6 11 0xd54754d4d4679826a86916c4f986c196834923196253913f43ebab2a3b59888c1214a2cfd2d425119d84691661b04cf2a4912d55e2228ba37396248ba7e88d64a94254295) (br 74 (br 193 (k 6 11 0x5095f35142d522e87a9457c749ca924cc44274b54cc4eeba99ce5093c8b711160902d515ec32accf319376455f466d64dd45475094667f59) (br 200 (k 5 9 0x2d457a5a88c658922296ce46ac2445d09508cf3555e2d4cf9d93988d64a9) (br 207 (k 6 10 0x6926622969ecab1594c8ea4689988e0449f2e45d87d78ab538c745eb36b069474af28586469096a84295ec10d6c34f9e484952a5) (br 214 (k 6 11 0x4b4b525b491338914a4c9aa3558339135476229695f194242329aa04a14353a43d3f6096a4450d9ca1359) (br 221 (k 5 10 0xb2a33354352d2151d2fe4b94eaf2728ca931121e4263a43e1a4ee6b59) (k 8 17 0x9d514b54b4c12846a98339424a9186314c3408856090950d648e9094e533ac8cf44499ae759b59751529ca125265a7909cccd0fba8844c92d67956578df86354489524b9a46199eaf0fcc6109aca6484ab31d4448dc08cf304c79f9ac264d22ac9f354994289d4b4b53053926622183492724c9825ac4488ceeb230d5e1718a1799e3f8c12f8992b2cf132b5314d53048e0c64724e5f2944ec38d533cae2c6a9ab2cf3544fb066e2843fb04a95b82a4913d906558dc3a932792958e4f2222d95e49d394249aa9a425aa8ea23753c86a932851595266687a369cc4486a9aa12bc55cb49c86e5593343d39ac884348b633d0a9695e63cb86798cace6cab4ee7e424a952f5c33cd24286a9ac9b93d5e355424645aa66224743555e50c9c9cb3c51d3fae8c3a68912d4698ec46b3c9)))))) (k 6 10 0x9aa1f5d23ab526a8ed445a98a6aa52524af9a9514463b331655263a86cfc43d0d9ace49da1ab294309))))))))
(br 150
(br 96 (k 6 12 0x1111ec752648d2dc4288d30cb2a7e464a9a2aae3a2328530e22cd18a2dcc32acc4ad63a4cc841d535109465498ea6aab4ec3492e3cdc55a59575515256688d25c595119dae3bd27d8ab1) (br 102 (k 8 15 0x314a18538cb4ac5d84850b5638894295351cc5848879565362d212a4a1a6a945869a63a137d11254a9284dc42aca563853a94c787840d24b92250a31c8592961152c7869272a4b4d0d6d3161224ec396e4b87e3bc3c879728518b0946d045145b5b93e618afb1761174854251a4dc204eaa68c6b730d2e2956a1e50910a4a96ab92a5571d1469f87f2a49d314a52d51914aa10ea67ae58e06e35a76b4aa4790f3794645a9334fae6c20d28d314b52843f91a6296eb94650b1119e07fb2a8b0f46d2128a85475114691151632286afa327518aa1a325121ea1a333b4b88dd7d194453b509735d44559490cfd452be99c9556b1) (k 7 13 0x27d0d25cb506853f537069f4c94a67952a30b92a6ca146992053e2647930d6b6715227cb5435320f281424a92654b210478f365878134f242944619d53b2652e1b433eca792151a0f30f2349da5f7a25d3eb1)))
(br 140 (br 142 (k 7 13 0x4bd6b66a133f1aa608b762da44fd8a4ad742ae5f5119ab0d14b1a86c4c9c4de7e938b551527525aa345022ed1a4c8d53350967986af145629725a9a365085494d52d67e0d566d25614954db48669a3413054dba93f595614d70202c67f8542aea5355992b34b5346ba0b727d9a608c16acfea311) (br 154 (k 5 8 0xc51632be12d52d55d162609a25ad14444a3176b14bdaa5a9a339) (br 146 (k 8 18 0xb50d52398a4866e33539486be12162a356d534a0a9a94b34b6378d12e45babecd304c54b8cd274c15596a316afb54c51096a99a5b2dccf1bcab1f8cd31415f6e4b98aafb5462a7c9b921afadccf3b8cd57cb72ad0b3b1814a4b16696a409515a5215153b0dd656aa8433cc33051a25450a8cbea9a56987212a29fcbc5c942cd6aa52af0a3a9aa0cfd596694db4858d9b41ba833c9f9fb356d536a22becd56551536ba5455d5361f11) (k 8 19 0x4ec3b9869720c5b92e6193b43d7d58a5349252af077214a1588a1d253b2be5231d613145b5564fa1457a225086913eb4c44af33cc3628a12aa8a614c518a9f4bd0a8d15e3b90a889d4628eaa2ca69acd2d49094d6557d133475668a264cf51d170da51a8a90a734d5782853267d64b492f9c995336434da48ad504ac99b6b2c73950c9cc3cb528461c979093a6085092f21274c1b4ac630e5ba5f21a88c3c84a1a2a6e25ca18789743d639cd34879672c68b6d57e76484952c4ad5b44bd6728e72a2850d1450e56434db2a22d5)))) (br 135 (k 8 15 0x84a94316b757e5211a79b494384b34b521a5ab042c612c4945435354dd4d94952c518284912c496a33eb2d51350ee9394e9922e9bb6e5ba5c5dad58b57daa50c60d14d513b8b57c4e56dd0a874d669412525ad14908f2d51625acd58b3b09d5b6a2a09395466aae8d594ead99f41574c14cd9a272d52daafb367a1331577520d6e54ebe59552cd19ac5a6c449092a2661a50cbda86c39098ba6e8d14a88c9c55aa59a4d4cf29a9a9e4515215beb45a99aa5272ac912528714d4f36526b114edaaa104bd2152aca2dc90d7d2a29565a196d12343286ea25e8d122949e4a94858b4d6684a69a58b358268846dcc42d8c54a8b6d169b1d7c51562baa73279e94d4be6b49) (br 90 (k 8 16 0x59d2725c8b99b6793311284334954be3688a7b65054a72cd88aad3b2529a94a4c91d45eca509594a5414753d14666c9c4092e9ecfc66936b2ce6229dcdc86a6a4fd3988a2e4351ba0e1c8ea6ab298725c57d96822b737186aea63274e51b889394d6777d2223350d4f64e8ba3aa28adb54a51ab93476424767e2b6794fc9fa8d4513b4c9523c986c54bc46cf2ada7e97b4433cab5c92758533516b2448a154b36837323a23aaf45daa948d54a5429d8a89e4a94fd294e565476222ea285654ee7a97b5486a228eb34c5a0da48894219e6aa529cacaaec44ada4f1746c9fad2b2c759a44493d067a2bcc3284c14a965604c0a8642243374d6775f) (br 85 (k 8 19 0x8eab50d15149d39888ac96254a7311426825154d23aa6d0692424a4a13419d9394a5094ed335249395b372a486e6d425958f24e2a539a0c453bc8842d9454a7294c44a0ceca2d270e5253b063d052ab2b1b11be93b284a929b49242a8d65092224fd45cca7642933ac89fd351da490d4761341b988ec9d515051748509282a163d8123a90a8b494ec4950d5756e4951da8ada283254355d93a7311b492127eb1aa22a6825055d4364e8da73111622c682a113f8ea9a5956949d3da0d253bafb34267252c2952ca3c88d1fe82852bf3b0fe5492aa16694ab914a9a96943466a4ea0c95654d466a9622485114d676d1) (k 7 14 0x13b39214b2a7692d148da1a46d114350a354a563925515624349584b34a29454d5294849fc769227c810c68d26490a7299b0d5e12a58a5ec116e518d527d5330e66cd13330d9a629ab514e6221aa9e933214a5174467613d1f4f242982a28ac933214e61a4e939889454d4c18bb5445d1a38962849254453d435099390954b354337)))))))
(br 97
(br 110
(br 59 (k 8 17 0x27c1aa1b27eb6af26e2c69693c452d15e4f90c0caa52c5164f9fccf1164ba4e8da322c4cd8b9196389b12d3e56c7f33c5bdbc9fb391d4645bc6c3fc9c6393f33d79f427cfa27c7f26506592324464e63a2e23a356722de128babc58e3293a132d12a9a9aa93c46ce6b0c759cb78da522229957e4e4a61216f1b18f338e969564a4d7c41a137325e2f3129a9a8952c4cd26645cf4469374b8ba524d49b2de8a9684d6662b8d6a2c5e4e2dd278d9454a52d84a8451858c65330b19695f1d24f1116f1b4a85ba5502364cd2eab1d14669b31b1495155e5b943098bb142255e06335916af26c1ed3240ad4b7122a54a8c18d63f92d99cdc9b98e93d2c4d9bc975191d504b0a95114e529669392134552e5f0d) (br 77 (k 8 16 0x354425394aa9658a5f431094aa9697ab33128a609f448b144c91622e962d4a528c9a2556243d1b9ecb414b46d3323b2e1acbec713c6306b5ba2cd2868fc5baca6a8b594a952049f3e860a5445354a52d535988a35652f8698b11052d7bb7b46791ad2f0bea3638a2ac4a3354a54587945d094083c9226a9ac753153ea109aa94c11f4a10fa50a7c631b48122cf225eb72d631aacd622d460c78da4ea52749f3044b94aab2d52ad9) (br 47 (k 6 11 0x1a45a96f11046a54cd5584ba2c955296ed911a5ba841fc8b348a3304b76c8458f6559c48ba34b750851942609625ba545b9145b90655356226b) (br 41 (k 6 13 0x27caf0634a556569623d96e284d92dd46c792719cb757dfc16f8b2845bab70d4a8569352918d3e18c794a5033708d8e69527cc7cb84aa94b727d4731e9e83) (br 35 (k 8 15 0x769f0fe8b16ac7266278af13c974587963cf48884ba949d27cb56c8a522cab2dc8d5094725cb757a54968ab6c8a52d4ab888ad2ad422df1e2548b1f86725d474cccf57b34a38fe8895f2f27a588b12dc4f92258c3cc1424a0a6a58cb45b963653485ad3e45c3d29212a2c5c255565bc3542266b72c44aa6aab88850adc31aadb25ed3310c84a32c38910dcd9b3a8e5ba548486e450790dd2a3396e4f0fa33d4748906632126d08331b0294c348cab624f455a4d921a2d5e6b) (k 8 14 0xc727c4a93e63c44af0ae6396e2dcc751d9a16e9515e4113c2d4b74a976b2a58b70afcbd0c2852b319ea5e2f16e378ce639171bc672dcc7ad87ba3863b649535e4aa8f2d3f867254c767d9c31d9a31d67a581fd4a9759cb731d2a97d3c2870f5ba5eafa2e18e4e27c508d2ad2c47b24e1b8de284ce2d6949c58eab1b2a309f22c6f6dd872b8ceaf2e613a951b28b1cc13d42a38795eb7bf8cf264ab1569f15a41956672bc3751c19cab57c5c8892750b1c22e88ebc7b56d06b7b3828493abd46398f6364fe2bd6e55a542649556d6e5895a508b757a2c4cd5b11ac52556e5595a5cc8b509272dd3351d5e9f04d9692d888a32adb228c8b1e54294a066e6b))))))
(br 98 (br 53 (k 7 11 0x1474852d26e2ba2f0f22284a4e9094d8c921425925954f969ec2b8eea384d93aa6c352d46493aa4f76921288a1aa68b745d924441decec396ec996927162b70f258c5e1f312422865a468af418a326e1ecf) (br 59 (k 7 12 0x4b4999414dd19326b67b1925a95ba5a3229b334266e9690946d192663fcddb7b4a5c53666848fe425334851b52c9b5090d5359226f3360c995365aa525e4b99249c97a583fd9d2725e5b3114266a1a909631534b26c9796a36cf) (k 8 16 0x10d2052e9396e4dc7f2d16a52e5b110631fc7b43d2e4f8ce5bb644093ea112e5284dab6a519a3c9364aa5c5a8ba7b9b87f27c4f12e3d95c6707f3712e3d8af47a79af56c339b45ba8e7bb389567a0c16e7b418862844aa5e669363da0d4a20ed245cd78f697a0e62678bc5fd2e1793e27899a5cbb378ce2667b192a522e6d1331ce6e2ba5ccf418ec4a91729b5b36890ccc7f254572ec3b56d4a3349515cb73d866a852d2bcad8ff194b90d45c956794d0b74a9624de422c47f2d2423c962a125a97963112424a8f2d94d91c444d94a92745cb74093e0da5aa335b16e1f95e7b32e56c3fa7a5ccf4194c669ab0ea94abe424b434a2257a8ccd868af28ccd3183b076976844b94b5b10f1dcc4cf093eae5aa4891336222d5b234b1e7b08cc5d373d91798aed2a356a53576956c51a433124e41e3d3e8f))) (br 86 (k 8 16 0xa549444982928c15292558cc146ecac92c4b516a51c3b96e93a5454d95452d6622246da688d50cb4c9d4a32479294afada8cc8463a4e59cc749cee26cbb1fa5431cee34ac5832d2321d4551951d18325295925aabc649562954529690b065b4912a5294d33ca596893cb519478534a596b24832d4ee1126094ac92d55e266a38d6ad98267c9d4d46434982678ba64aa542cd1922d48907730a944da36cf5088ba1a4ab3c6d1924699e5da955ed5) (br 80 (k 8 14 0xc15153d04a912b4c3d1a255329696a48426b4b4b497acb4546a426b0b74c94a4b6229560c349696a2ed4b250451d5250f6449828d0710e4a92de624b982484b7a6a544964260a5e4aa961ac912f28c951824e9ac9a28c951756d1374d18251a349d47864a830d5b49d2364650f90d353db58d92d4a6c852f1b2955293528287b42486d33d09b224fa2332126d349d3cb54324b155a52355294487723d2e52d091528cc448d29663b545aa33290ee47ac59e071419173bc9d430ee41a354a0a5a2d2c590b3254252d6094b31d114a4949920b502a926e13ace1ae2e23cce33d331aceec6a369acd) (k 7 13 0x2d45a95635a3287b0425cb78794d8c847af2a1a63355a8939829099eb52ad198e8ab242b50956a8b59ac3e1ad916ac901b61a3c93a3a96ac99890d16ac9b484c52a54ad50d6782553a295b232c769a0b53b936951ac86c85832d)))))
(br 141
(br 93 (k 8 17 0xa5354c52d421ee6879560d52ad2a2ad3e68dcd4e7314e9b23c8e95a928a51b4a931c4b54b836285ac752568892d7d0f52d410f644a4b192d5aa2cec3a5f4d2835f21c52ab6991aa4a8be6898cab0d50bac5528a144e0f862973f43d270a75291383d186295e6cd153d4752516752d8362cb726314992acad354b39428918a6aa94929575bb1a0c2549927d8a4444ab652d49429c8f3d8da29d4ac524e5be3d9235496c95792ce5cd4e60b148f8792d12ad92b7115a852c991e65ac52d53d1832550d4c57e9a60a7e1574f10639a9c5f5b93d21c3254f212c72e5cc878fc2320d8e4762f33) (br 69 (k 7 13 0x6ea143c92ad91baa14b4348954c5b28898c731ba6899a1fd6e5c8c92e4d11f843c795e830a72859a18d1d298631fd5a19ca741a3ca581f94e57d0f6793e53a98964b4dd0b1566be37a96d7d0f06b58bd9b290b251943c6796e4c67add318af398c72dd069b) (br 65 (k 7 14 0x4721c770c54f95268a9c408d5314f6354894c8dd3150e1ec894fb1c354f29789e4692a4fabcad8c51d5592e69fa1f3d21c64c866653adc2055a5796e29d6a294a99283590ea924e4396e956e85c9ba56e4e8c8c65ba541ac7d6e942a924e9f11aa766897a8294a2221499446e6dd25a88c7525023936956ea3ad92d4389736e8715094ecd638dd0b56e94aaf23ad923a5a8b56ec45a2ab) (br 77 (k 8 18 0x14b32e2f9fc2f2e6afa1ecf27c3658a1647e254591b48127e62a7090e5d2745d9e4f8c999e5b43ccba5d4e27c8f5e68e630a92b4b531831a9c6725c97e5c5ab1d1749d8a43cb52cb5e14e67a2e40b24b519e93a2e6327e622d50f496f227d0f4790c27d4e338ee57e4e8b89798cd121e9fa984f9566b5b893dcf2629c9f232969ba27d8a50dcf06731aa5154da48ee13ac92dcb92d45b93ec59684c8e6dd464b52ad5e31cd551db21ba5a992af284b4b650f057912c9678b7282c76ecb67a2e4cf25ac53545c99e6acf47718a6ad24a14396957ca2c650fac92d1dcaf28451c9f9690d6260c7f33cafc5c9729cc7a5d0c3551d4952d1536e8c52d4dd54e5a8ea4a6aa5416a9527e5a92a3a639aa87ba896ac45152d58942ddc18a150d69292c79b2b7d050f1926e98f2d9e97357d2543eb24953d16a5b98e6c94d62cb64333) (k 7 14 0x1675e44b55a4fd9a1c519235ba324af3645693ecd304b91b2d1318c7334c1364b934487431ba6c96e4f982495a2730a16692d5693d2c5bb332f250a623f91a5b8c92dc8c8e23fb1c8115a5a99a9f1b2d1a193109f96d0c349b268d8cc61b266a7c46527649625aa54475b288b44e6a715a539a228ecd294d109f669b296846ad29cc61929527cd119b1911767a8e5398ca651caf2be8ec5e668f)))))
(br 81
(k 8 16 0x11a4db24b52c418c9b46592b905352a4ec35925c9314a53b3656aa714aad23243446a54c75393b364b556b54435696486b4f8d51aac718c649b44796a9f9881cc7d4c54e3fa54a931c4a952639ac9f3d88352b140dc8731d9a11e388d64fccf8cb24bb0c938b1c1accf8c8fe38906cd568a521452b6441ad43f9b231ab45496e6b01bc9c872de7e1acf610a6b2c52ecd5c84aadd4709f389525bb1c870cd364735b93e5796212ab71cc7f2a49f51c972bd92444325531d639ac6493e638c74194c2a4d62a48e9ad8e4597dbaab)
(br 77
(br 93 (k 7 14 0x378c72727c5099c6893eb70d164a1e5aa9c2643fb5b06c716e4394e2246d294d533ed649c8729cc61f496c34c5287068308ea2296a4a86a9cd10d952b15921b30d1214bd4b52982c58788f18a6ccc46ca956a18e93c8443d6e63cbc629e4832c5435318a6090d1b2a52244a952c1648a5b161e344c512ad95a892c853d2c54333) (k 8 17 0x33c24a435ae4e9ca7e87d64a0a5a87cf467982b110d53a8e21c8eaff272134731c87930c960d2a2d5625153f97dec9ea1e23a4393a2f4b25a1e485275925796222242b24af5a8ad12d56b1ca54744a94add2bcb56c96e4bc63c84b16084aa7a58d0d7943511689cc1f4c15396e68821ec95ecaf67a543652ac19ac12aa71ad926e96e6899e2dce73d4bc8bd2e8663057d15212d47f6483490d8e4743398e951e5b215f0d2927d6883398e8ba54689e4874be862e6c72bcb533cb914ed929257b448bd0e9631c3f2bcb518e5796ad92dc4aa42d139a0c8ba3a2229d2d44b94aad524af28488a1add64888a6a46c34a515b1d2628e94286b74af2d4b76c89092ad95c8375524f9356388d2d4f34b13e54a1c92c84b1608dd4950d4845aa7260c443c94a4aa42d9525a333))
(br 59
(k 0 0 0x0)
(br 69
(k 8 17 0x4640e6d54354e5cb24a123c4e97243542569a22dcb94650f6aa0c20c8f8786a9b2a73450d649435315a2e45d4849528e3fab4c60fcb3a1a47b653b06696d8f0c4668fe5a4950f9d88ea9446a55b233d0a50d0d4e18cb38d28691e465274949690a4b5b31d43c969b28ec3686a72982d90fc790d1887e294956ca7650a9c21ad903f6cc74a1d253b0951fa77115398cbe374e6324d909f1fd92dd344bb08e1c8fec745cb92dc14e3f92acd345725d9920fec9344bb23867b34950956e8cd46e0d6e3f0471c47f63a6e8b97211d6e2dcbb33c5396ec906c8fecd2556edd1fd8c2dd9a445176ee3c6e86eb34b72ec8e8babd06ab)
(br 65
(br 75 (k 0 0 0x0) (br 85 (br 104 (k 7 15 0x1294d43d91228c74cf3745a99e6eb242dca9255129399ea509d286b5224a55363a9a88ea12cd4f49522f676e88d264654d4b586b646694a0da6694b1d4d42be3a8ca12dd435b2690a55363a9a857d0c7d6ed245babe2d45ac96324752550486cdd3551d49939190b5294cf59d938ea1a9ac9e9621a9a95f639ca1e2d5254d66618e5a8952edb33f10d4d64f4b12a5aa4a9accee711) (k 8 15 0xc986a84365923252a1fd194f902ad2dc5395eb516e4d4b513e46ab4a516a2361a956cae44a90225a86a3ad92dd725094ecf0464854865ac9568854464a8e94e5ab1c4b4a53652a324916393e4081a92aa949c711fc8d1523891a7b06963b3ca55088710f1908dc1a8eadc9c358c26718c99adc7f0fe5bb3d721fcc727e848f69f53b3409f2959a56d334ac9d1729c876490d2847114aa910ec9578a95a8955b82d6222d5358ea3246a2e3356e952059e275091324e9343713e97a828e92f4c810c8ecfa1cfc9fa13291929a87f888c94d499446328b89984dcd8edd)) (k 7 16 0x2224cad4af2b51d294b70b55385aa9e1a528468b6b5295214249d0fc692152a12a52c3542c9043aa4953d88745cda2bc4861f2d0ba8b92745d2aa15289545c0c68bb652aa546886942a54c8639ec4aa956ec504fd6ab4a4f11524af649124c8b567b44424d94e492c863214ed9275118796ad5)))
(br 85 (br 71 (k 7 16 0x232cdc7ae44aad4c94ecc118f305b24e50f88a76d112aa70d6af1174b86725cfe25cd6a393b16d4e3049dae44fa3ad909f609b2ad0cd6cb4435b06af21d0ca0a96336329a8b12d54733cc13451a2c6cf51c256c6a73194c4b53f26e53a4e31b1ed95c96249c7f2e5925d8a96092d56860a7ecd294ad50893d2cc922e9ba4e5b525a2334c13248ba6e938c6d11a2532855f33) (br 47 (k 8 15 0x15286b2456b34bb30466ae4255b288a76d10b9d9d494ed79688fa1b51d2652d86a9c66a1a255ba12a46b655a2554211d425211ad316cdcca11a25b539cc4b8e653192678ad669829d8cf225b25c8c9364cd304e6324b7304b931849d925896a4696e678e6950cf4a98c254a16499e810d21f941475b2284e629b1d4f43092b34a75c9623356e5a9762b4a12c4b5638504d68eb1c53adcb52c5ba31c6345ca96090d21e929ba497166b1f435d25a333) (br 41 (k 8 16 0xc930486b745bb44b38d986a9c609926692a435a24dd0d4c5ba1671ad31284e21ca6b7316a11260dcc39b385b374d650c64b7539cc2b4956499e5885091acf668c76088d18cb75c8c14fd4d33da249d1725b476e93f19f1d434204b11e65a428c96c943194d466982689b27119a67a34365a24aadc43d0d475b2a4a5aa587e6353d0c8ea424762e3351d16eb925a50ab4638cd8689d19e2eddbf86e93ab72bc9f19d4731c5e545271ba6c982b79b8b751cc7a78d109f86a3b2721f434d48d31e1f91d0fd25b990d4c622a498c3654968add4f33) (br 57 (k 7 12 0x56cc49709f56b640fe99ab53e3e98ec1182892542858e2853e2bcb13248d4ab741a4af3642fa1a9e23a88b76ce474c14d6f286b44688c718c66a7c66a54d1a189527c5aa6ac73744a9191fd3ecd0909767f18c714fb0449d3388b46e63345896a5da54812cea1b4676a7) (br 153 (k 8 16 0xa950d3545cb9b1c2b4b921c9c6e89e6690e4ba2e8d1ba609a2b70856692a568cd2b542305bb3722e4b973638ad9bebc2db1f4f1a231d5f204d13f83fc7686304bb344d99a8529ba98c44a13664e292d13751a19295304d15ba9c4a9a25c87f234b92189f12c1fd3e5b1826399d4e2f15a9b9426e89f37429c974dd3e8bb04c7344fe548ec2055a4a88631c66a970d18f176e8d9444af495a2182369276390268c44889a32508d2dd27c787e2d90a508cd6cc34a496d2de5b215391c5fd4f668c1568af33466adcc16e892c44d922eaf6884d6229f0d14dc9f6c8cd364b71d21e86d045e53188a4a90dcc295925b96a5c9ba6099b2d5254e63) (k 7 15 0x32456b34bb3046499ab92768895ed12ce359675253b5e5a23e866b6466cb61aa713a4a91d5057f9392ea39478b897a593f43d1d31c11a671a247b3a2e4b98ecf2cb8312d63ad293d1c865351d4d44f9023352a638cd31c7f2d25a49e1f3b12fa2a6a3c835b24914a96a3259a205722554a234953248129466d912a852854f43)))))) (k 8 17 0x13721c6f12759e76a685b8b99ec78b121e9f39d4c548a13d95e2fe2da969f8b8de2b89f354ce22e9f2664e21f112bd2d43ccc6296e4c676354b7af887992509469a11b4d57d3b4bc5a182a53547e0c50c49d969259da22314a56cb24b490fa690d3165a8d0d998ad4c605298a5b969259da222552d3150d6c95ec918a3cc6496931295b2b5079629325b98264a84e616e6a8fc2548764a325a98c444d92bd925a94273b1892a1ab0ab257d37909a715f3dc9e96434331cd8ec925a4492152a7e21aa54fc668d07925622428794855f255b2b527a86a961994b9089f3ca8666a72320879fb14d1649370c564a1e1b47d254892b51a0dac52b54211a50992c117c89c1860b1446a8253992d59ddcce61aa62c3c2dd3145d8ac918a56a86666b))))))))))
(br 134
(br 108
(br 97
(br 110 (br 102 (k 7 13 0x31caf2dcab0ce31d5657840a64890854ca2caf25d6e83093a8e63a0d56508895b92751d6a4716e2dd06530ab2dd065097d2f09383f4b4dc3325d462049112d3e5084ccd511475295a8992244ca2caf27d6e77) (br 151 (k 6 13 0x4e6527f0d6a1e5cd88faa1e0c4d89aa469f1ec9b28caf3593550c361dcff6f2f65ce7ea5a135b09528d3747) (br 81 (k 8 17 0x1327f2dc999eccb99e3f8b19bc9acdc7f3b899cfd2333caec3911325354641f4de4fa358e2df6727e99b2f3725b235b846932a14264e6b16e63a4e65d295bc63ccceeb38ec15c371dcc72dd295bcd6531421bca5b0e1f2ad8e2b9191fcee1dd6e4b97d4706f0a13a99248cdd273b9335ba8e57c336384ab248d4ba6c4d90909b22cee6396e1fafb0e475354a499d3539a584f8feb18bf830bea5ccd479b9192355651d975bd334b9974a646d7) (k 8 17 0x8d1ec9908d1c5294d415b153a1067f22c374c83ba2d363048550adc3f8511d53a27c83488774d93520542b913e2f90a17cfeab0c122d3e4caf493927b38ee8b9339babc44488a4ec92848d265560f68335c9f2ac9b15641a656a1ac4f90a458be4baac992d57a15d170d2459dc284d6752648d11a8357a549a90a1fd8715d6745c772725c956d722894a2f6735c5626a94d6c4d89d8e2dc9926cab4ccbe28e4d9aeab0d2b5106af4a93c6290a244ab2bf021b8af2acc6214c59f8319ad3f04fa445f1b485264d66baac55a848b8ee41abd2a5d)))) (br 107 (k 7 12 0x4446495691a1e5bcbb2ecbc48d2d468979524da36323288527556274c12ad926b12e5599256c8ecdcb92b62f9724f0cd6b210abb69a916a5498b514b8972ac761f485274be91897a24245134d25d239b84fe3a88ad44098a9727572a325a26a3faf56a26a2a4c1a697ab52626097a654c923205353043eac2ac9534d4689fa62b526e98aad2d888a90f69b274c121e8bad49f2ad9295) (br 92 (k 8 16 0x2ad234b450a5a77060c653d4b4a5c8cadd651a18f1948cb72469f41929159469391ecc1144c5949026ad2d422142162f4b559ac535022e98234a6211636a84c1468b555454a2f192632d888a927c9b6a84ea0c972ac8d5ea54ba89b25c20d9e3aa84b56a8b58e8a12d4c1948a592ab50d240ae25ec649ec3c35c8e9a27b4d5c5592f5299c89bad42551a5e96aa5aad2d88c842792a43c87d9c91cdc3731c6f2acd648c6f2d4973bcbc4da4618a4b4b4628922b1dc96a6c5f2dd2e2464bb54814a54225d56a3) (k 8 16 0x1352f13ccd246192af2deb648c9756ede10b374b6663b2daad92a7b044a852d9b937919378c9371c4a226ea1328de112a689a91a7c7b0ee268f6b72f43da8c9546923879ac56d4d44a7e3d92e4cd6946444a7e3352f372624bc3f2e5b44492ea6cdc568f2424846b28c9a1ac4ba8e6e3252d43c8d27cb52ed2a9b045998763d9762ec7b1b52a144662667b4fc5148c9e2ecd625c894fd236683da466b26f2113c91b34561ac4ba7e91a5491b36c683))))
(br 129
(br 85 (k 8 17 0xc725d371314fccda38d69996e67a0c9199e0ce4fcdc973596ab93362473725d72951193384a96ab961d2e3069995b3f2d54d304cd9ba3c60887a5cb75ca6c4d49b6393e978b75ca842366a2f50a5559a11a889e56a4f4a18672f4842661e466ce6b254cd56a9c919214bcca15a794852f3a86b2f68a14e5b9e56a4dd2366b442352a4659a132a718e5cb3d9723a889338d1674bd8e9b94f831a765d8e33a7e53a6f33358cf0c766a9651d1c3358e3353a9f8cf3316566a9d062846b1925aa5536dd) (br 77 (k 7 13 0x1111d4b88965c5293d8c51ed1d318d73793e2d52f3ab24549a25097251a045687b5386366c4b4fa345496a5698e2a4c1284b52b592990c998a426092128e660f2279ec4c89f9b60eb616c83193372431943d4eb71925c95ad5) (br 81 (k 8 15 0xd650a5c4aa46c71dc3491a67a9c5a8c92d5120fe41cdcc729e461ccf61e46b1eca3a6653a449b91e4b4b99ac5029c7f91a0d6e48daa48d7a2266e1218c87f91af47b0eec9a7cb74b9425aae415d7ab392e17a97b1c5ea5cd6408bd538f614ebd0a75e9425493ac73151a14e97af445aa4b54c82b92ebd2d59e31c971fd8718e4b9ad3e324eedd23a324792d4974f8b5324f6408c9469322247b16b3148d6ed7) (br 61 (k 5 13 0x6912c37628ee4b98e4a4631d5729f35463b3c3c882244cf66adc539ae648a72a4d125d6e8b) (br 57 (k 5 8 0x17a6ea7cd123c344ba568f266adc3753e1b56ea70ad3254e29c5725d6e8b) (br 53 (k 6 15 0x4b9ba669926091e5095a296dd334c1325ae314569425c8af3741a7c20c571ba4b8af1d4bd7a20d022b4d12e4c54685c5299aae4bd324c151434b14954f932a7087a0d4e4bb3c4f896c7) (k 8 17 0x264a71a49f14e4f8cc90a7b6b14bb7afe9f93e9bc8c35c8f4f8bd2048d27d4e106a725d9e29cd111ad75ba2c51d3e678cd1f54e9186b91e9f1dc5e902468b94fa9c48d4e4bb3d1643066a0d6e19ab7638be106bd204cf106b731299539ae33d1e19e4ca9c863b05c8cd1ddba9f2429733c13e509e5213369619ad6b74191e1929f23c976b92c66a424a8b729c9f918a7e5866a7c8f33c1e696484cfcd99ab72583319260a7c64906b733c9713e4b99e4b09f324575399e3456f234594c33cc93349553833d1a6499aa727c9925d6e19a919429f13e469224c9422fadc8f25c4b99acf0a167b44334774f92edd27a9184f9e6961f642374cf66a9c954196c5b8329e535514cd2554e1924a99a67a9cbe479371dc27cfe2ba66b7266a392a9723ccf08133cc92658927cf2908cf324dd2649f66a9d0663)))))))
(br 93
(br 107 (k 6 10 0x234ad2a4a31464dad4b1a4651b162088d4d66623c8d2b63aab16a146c4a3454cbd1d55a6491a662ba3a48ea646982bd) (br 92 (k 7 12 0x4d94e8328d2343cb50f21eca748d6a9f28423ca745ea622f5315c331ec6399906252a745cc72428391a3433a2e45cc651a462f898c9c3da3b1712346a3a674192f48441ad45d1165aa14ad53aac11a9522ca115a5709546a228e8f6c74182ba0d3347936cf) (br 104 (k 6 12 0x3145a956a5a128ca1e43d3d91911999e487a3222f4b919ac33d6a2d47b1ccaf5592987a322bc5f34e6b91c842f8a6a995e359372f) (k 8 19 0x4ac64a949cead54752919e5098248a349196a50a6426e1e96a325a94246adc918d54752f8ca1ebd1198e8a114c9133cc129c8f46a5eab0633592312d91a6e87a9ce60c11b4e6a71d891a666b0bd539cc8e29ca618e9bc8c81254891b4284f2279464aa450628c3d9cd1e20c4714c8f11848ca7398f66b142a314cb50e68f1688918c6d1ec63a6f23244c11b90f132a12d48212a44922c943c6f132a12d4448da3da0c8f2a8469424aa0c5ea9c8f5784aa24469aa6d23250b0536c5))))
(br 77 (k 7 11 0x49cb7304a1344dd0c787ead53ada52d2f5c863d2dba33cb52e52b4315a2e49e13ead2149d1ccf22b4672d4cf2e52a830ad93a6e6b95f14d4f638a8a2298945434b4f216b113267a152b511d5aae48531cd7192a5a5aad90846b74ad33caf2d425d2752e229aae52b33) (br 85 (br 107 (k 7 13 0x4b466a7a224dd4ff0629b354648d0c65353ab76319a9ea5e2244f886b919add2542349127cd60725e8e86f0611a8ca6bb12a25ba6b5927a9099b854b54e0870f51521adc8c4459a6496e48f16af93218e5bcfd2337706465352345491b8b27e90c7464a655fa3a8c5b96554a6a2dca94d63a4f54b16e5aa8d1a544cd19aa94d53f33) (br 110 (k 7 14 0xb731c4b98f7f2673759c34869358aa4889f1a48d579925a86967a54998e624e834f929446ca15248a0c88ae63acd0975c88d4a94216ec74191d2348329a8c4cca96396e60cbfa6f331114758e6497220c971c57aa33585ed947b19e8d4a8831cd651065cc759a5f13fb2ab69ccbc21572348be244c92849966896cd48551450b34ba51491cfd399786d265332352aa7) (br 104 (br 151 (k 3 6 0x12310959f0694a8f43) (k 7 19 0x43c41a4699b368ba8620d4347899a872729c9761d1731ccfa3aad15e9d35d2c3c94b5e94b4e96a41063d2c9d3593c50d7351e9767046d2c9d2f66a3a9745e82aa468d274bd9aa8a235115acf448d1a3288d23cea5368a5d5455e83c93e8348ca71056b211331cd653d93e5967e919434cca8c8e3acd)) (br 83 (k 6 12 0x3ca128d12f1e51146cd448d3390a5e3ca1448942cd08f0c68ea669f20c5b3cad464abe9a91a8e8669491d918b7998bd0d2c92644599b1d2352f1f8892546d2649a96a6097266a7d2f2371ead) (k 8 17 0x17b7f0ec631b49f13e1dd6c2457a4fcdc48ca5a7b3318d1a5697a16e99a34cd549464f88d2b4bd17a87a152eb91464593e4f43ac851a234675a86d14651c6b56d334fa3b3118e8b9352deb7230dacf56a0c46846a3a4f97a832dc3522e8a233211c4ea4296a222469d4852d5728912746535b293e9789717cb533c714685e954444aa5ec9c9798c97aa43592e909331129fa0e228d5ca541a51d988c26796a6099a23abd3349948867a5452e3b43152304af93860cdc90d1cce595891ed1d4b90f25a60d2e2f3309fe0d3324e57d1c6e4fe6e6791d2bcce831122d4954ba8d728f097cd51a11e8d428ea2352a32441a352f22c9f23d5aa1))))) (k 8 17 0x832133745c8b9aa4f96a770eec70a9c98d66688b5e828a2c9146a9c2842a78e50b244c56118471124d23992ebd0ee488f6b753866a9c1ed4eb745efe284ac95e66c84536a290cfe6ec511912e53c852d425aa1ab099aa522d463a2e834f896a7e908be8318e6f15117ccd2dcd64b4fe2054e975eae4264c3c76a2b0a3217b8727c8d466525951d69d8714ec74dc538ee63a6f29849714c55161da717a4c93ec796b7426fab29cb2e5d834f59294a6a2dd2d468b74c85ba525ab74b92553722e9b9fc1ac4b10e7e90e0d3ed7))))))
(br 110
(br 98 (br 89 (k 6 14 0x13e4697b514cc4b6b24896a446ea4a4cf66a5eb92ea14697af47b234c350497a952266c24a29192e53181a5a466ea4b6222d5832f5114aa5e991329494aa912240d119789f1a45d2059ac1) (br 97 (k 8 18 0x4d10ab72f464abc4e8dc5b97a5798ca8a1236a5b3f0bd84ca425dae4a511252d736835c0d2d214af4f89115d7a050c2511a8a8a969ad6f4cd2914515f2eb3ade94a663b3b8358feb7a66949dc6d4da8c0fec199e35e8ea384a225d14115e52a44990835e93252a86122a2912652d88850a8d112959295081d1cb897a4cdbd8317b5b143b2ca6125a89894264933095068b2f0771ad3284850c465225a81a64912be32cd) (k 8 17 0x578b897a6b29d89576ca67c2496ab2566a267cc457c6464a336f14b336ca5eca40ae6e1dade3fa6604b57947471dc51a5e668f2c73662594663d9d0652c3ccbd113342e57a4c99e46a8d4e264d5234a56b8cf19ca59119799aa731d671aa4c912388bd605521847160572508a14cd9227d352651d33e624b49d13eb2b3622a335898a222bca529ca1a8a66a339863ae4af1115c96ad72de999dc50a2267a9c2bcf25192a445096691197b6e254cd4bf0eb39092a4d52458e833dc0c4890260942888a6cc5194459218c5aa552f4f91152a6d27))) (br 103 (k 8 15 0x19257a2c595094a5425489ad44754a5324687b1a5532353ab30b6638fe8ea1e9b1033c9329c8bd0bd356a24ea6612425122cf099485ea52998c88197b194a4a526d522bd2915f032aca526d92a3031d074117254d951d142a755aa63b8c9424a0ab6a8c66060d294a7484a848e94aa95984e64ea14251961b345aa5a5e9512d6223a87926542448b3334b52bc6926c774b55240c20d3a54aac9b64a54b38f6cb88c91a237368343d235392e2d58e65cc714323507035193687) (k 8 17 0x464a919a4398d6b0cc528870fe795ea2c468835e9326b28a295067b12a40d119799ab316a1d465514956494a9b17a66c835ac8ca8654b2606a30cd4bd66a1951465352869acbc608da41a1ca18852d6329ab348ca6a4d91a9581aacc18bd2152d255564196618e64aac9b172649119caaac313150539648c32058254a54b34e94b274b33c8c92cc5c9ae28739505929d13a54993835189d2647905baae22b9344a928261b24444af5598739668a70954eaac4ea8c5192ac3335133348c5797a21cc715e5e89d9fa96444bd9c9ad5b51c9c9fc35b2220d9b3335c509092d57a9c89cd8e2299a9d564452f21d3617a549aea317a87a7288cbc5093f4e62257b3566594cd4bc21266d95426ba8c7711297946af2725a946668a33366711133336227f2f58729)))
(br 104
(br 129 (br 103 (k 7 14 0x2649d639ec6f22d4718e51d2e067215ba0c243195068e2ea3c878832ac8b3ca9c90b2e15f8c99255c868e2ad8e6b18e1e45d5b91e1567b538ab35917671654a61e4855113c6ba0862a9cb731e473d12343d4e1755b98eb516a79424424c78c8c746a750687) (k 8 18 0x19a60967192d42d632336a2a1aac9911a5e88cde4894856ac929452848952a5214bd2e8ab15d0e2859a42485304a90b7464a22f485ac8832cb4ba1856a0c8b2149954a1c20d0e332daa89522a467210a0a86ab43cb55b9428c952cd53865175469d5252647d33485232bd358bd21497a4243a9cb5112adb34ff2911dafb12a18509563c96a66adca09395354b5129687d0d4e6acf4908d666a7e4dccdb061995155a874b26f3d3354f3310e9799a19b1950c6095e5996a4fd9b2910e3c99abfd44b294aa295a5799a5acf44c69666ccd562aaa294aab4c91d464559ae3c9668d4bd7a14b23559ae9528499b506732914e579572f1e53364a74338a553835902af2952e12e288b6793356e6391d2349906b2259220e32d5295360f29094d4a65ec92349915e6b89b35d6ed519aa53d85b92f2343c5399b192d566c5)) (br 85 (k 8 16 0x9999e9ea34813244699240d94469927d2b45399ea533446864ccd3a6799a52dcc5a9094e43592fceca54725266ccd3a246a1a663f286919659996c4263a4192199e0420d334f88746a5f8f53845d1298a3a46a0ca5a43332429ea5e4fa3b235daf43341e5214ccc11f9332daf54e08366d7aa71215054f33c785657b3dc0ae648479679a4998c1ce52706b1d4a1a599b334e83f2cd6336213a79337373353883485274e49ed8cb293d9aa4b335d8791ad2167c445a86b51ca599b3326d3a678358f243a5e9d23d76af) (br 77 (k 6 12 0x4e8b727d6a8cc441cc333a902468de4c99e2253ea113e4c8d5648c68cabc8792e2d5198885951190a7acf2ec9d5095eb3) (br 69 (k 7 15 0x6b25c795e99a6a94aa727487854c846b1e6ca8cb3c419662f646a0a6e17b2317ab32ca1fd4e1e27592bb0a53554e24254897656793a1546521576a114e67919324a15dabc5b852c3d190d252a84af6784eaf49f33cc90915e99267a84af5de0490aa6285274656711) (br 145 (k 7 13 0x8133ca53249493a3558a4853d678ad274cf27c4093e6499ea15dd9408d2649f5b992a15d93a4f48767dcc4f4d5b298a20c8f67ae669053a6f214f52f6292194842c859e4fd4b2d4a5d150f4bd3d14e6ba6f215daf433e6e4bd3d243375d9375ba2eaf) (k 8 14 0x27ccf1122f99e0fc814c4c133e1e3266e21d2f262a727d6a15a4e93f3133cc158e32bd1529ca421928335c9ba5e90a9c9d27d6a25e834e4738cc445e8b73245bcbd411ecbe16e0f283939525f29c67956a60f63699e833e87917c7d4866619d170da44a0ca713c4f9e4a0a1e6b39a8427e44b15270c52f4a941add9258d938cabc1e466978b66686ac8429e4237a129acdc1bd094d66f3d4bccd5091d2048d35457c844e533484f2bd17b2f0a75eb356a2d55d18f51424638c584a732f0a3aa2bd26576678af62c846296ecd8c8cf2945093a314d23d9024bd21468a16a8a152852c859f6518a67dcc33c9896a9ccf4f233cc557d2990a5e4a53366af61eb3))))))
(br 106
(br 83 (k 7 15 0xa8cb43da84af142bd05496e6bae6422bd933d33c2a4ea5e92d4c84ca8c950a9265074733e321d4b2b1e96a0c90cf64625a832f61e0a23095ea91c48122490ae5114684b55311465390f64f94acd096ae5192650a63c84c15092125aa93056ab326c14690acc439112f546838c8af4b6462f61e4c5233051110eaf6491932443c44852f56abb) (br 93 (br 86 (k 4 4 0x48c61c649892142632bd) (k 7 19 0xbd2bd114645ec3c57a22c917a57a322bd9288a0c96844c25394c4b55e9194b6425792d464af54a2251d174bd82b3037acd112be3246491419925aa6c8c92130421ccf15d063193f4c5469993759a4e5b26260a423148c9ca4a3f23284a42466ea8596859ac719324479061ba2e96c8d5e0c69390e67a2eb50da5a94719242c988ae44f4849e65a4e51a1664dd96324656a2cc955e84dd5248ad49cc6622d7)) (br 98 (br 89 (k 6 14 0x4b50f4bc2bf2d5ca8239a46468b98793321097abd035c890c0c97abd524de5b192ea97a429889526ab98c88cd45719ba825052196a1f0923225d531121e0994fc850f12d2e3ca5ec1) (k 8 18 0x12d2845e95e53e42a5a1e45d415465a6b172649428ce0c65c8398a6f3d26231e428cdbccf27ab7887ab6a6a4667c8451e42c921290c64ad99f11418a3a6667a8d1e3247725dae12e33abc9f31c51d2eb5b064f646a699ea3358c946511304e65bc6b1dc4b9425bcc79185bc8592889092125ad732131e32833dc0c305094b921508ada9a52c85116483c91e9fd1c4a9ad6f27f5b8ca6c51919232670649536550a225ecfc49592548c98cabe420a6aea855c90f54c840fc8d9bc448795b4dcbaa9ab990c66a2047abe42c9ae88325c54c4421ea998b2487c645795242c865a0cb23235412425795241c6481b245ec3c5a68e67cb612c3)) (k 8 15 0x96a42b31272dc9096a66c6566a111959a6c96ce4519668916a42cc425531519652bd2d1199689522d4249d5e2834781c85394c566232b325d36a90895a82df368c83f6466e4b20d4311049e429913c6b28c89335664dc24c104652e5a90e4695e83a384aa0c8fb38bf85eb3a0c5f5b9112338d215094d42709646a1e3711a4194a50adc284b53aa1f2724e41d1c66c5d6646454a8536136a397b4e5119bace93c8448e42879066b12790a1e5acf586b9))))
(br 102 (br 97 (k 7 12 0xa92462284a32b30ab8197a88ca4549326092ecf0bd2950f2b59e2ccc9998a92b543466522a512a114281852a852f49642252a18c93f059215359ba849bd2d2d12d4bc64ad8da67a7e2991e59ad62248d1943d2d265031321dd0f52a8612c5) (br 85 (k 8 19 0x304244a144652223294e666b335c3c8e23e89ca528cc45228491129452a679f5084d653030b3818b245b02852f4a14b44d653651328ea7b5116667d075b2ca4f97f2dd5f4dd3fa09038eccc5992d99a86154c14fe07475c84facd234ccc9244996b860a428cc0c99cb55aa711e1d4f61a47b50a3a10659a667b222d68ba94992330a1a091464a524968269109a0a6a3a8a0a15a34d52d88993650c9466228195f1d5c9290c12e5258190a4d51950d04324b9484c181c755acf) (k 8 18 0x4252927ca50bd94ae450b14d7192508712dc8914f3f253232469d16e2dd3550d25a0919325238eacacf418509ec27f1108994a85069f1114fa04246838e8445218c94296a4644a0d3e9910944506b711141a958a48ccf27ca518a4f9324cd9210931e325ba4aa1d05355959e52a0d5a325af03252172a71227928450d449d4f606285236788cabe4eb253d6ba2c8c92e5a95e5091915e8ca5cb58e84f98a8ca5253a5cb52862221e5aae50910f2d51994a24a93a8972530f2d4a1408b52325a912508a12d68ea704fa854f3d25a87ccc88a1225f3550a757a43d39484912d511252a1528b9465112d45aa1ea911749d02174698897a20cad52a859eb3))) (k 8 16 0xaf29697b078712921d425ee5d8a639af652cacf12529451ab55b539296b8a5146ad5659e066318f6a714753ab69725e9089e9f33cb725426e6bd59295389fd972e52d29bc93f29706678a125a8c863a5cc4a54fccfa3a8d8b0304bab55b538fe4c44bcf73f0632568eada5ca562a6c2530356881a3aad6792a4e9aeab1691335b5bd832b6af15257d1c45eb78107e4941c6eab0a4a7550b06b8d94afae28bade5a53fa3b072d2b626e8f0362898a4681b14fe2744fd8b030a1629af6506b28d2162abe52c313a5295e48c52a84af0489428352af58abb))))))
(br 110
(br 132
(br 108
(br 129 (k 7 16 0x186cd165674d62c9ae3e8a31865cace5969751aa97552d8b1148c3162252d4191cc44cab3490cda09315ec6431c2f6a33735e4652d418cd141193154f8735c545455054e61d9d47a5853a8eab30d9a59cc729ccf27ea2a9383286d69455ea9347518a497ac559ca5d0e5f1d149a09a230a52aaa6bd449b57c6197ac58888d544c550e373d) (br 97 (br 77 (k 5 10 0x294a12dcf34b31c4fcf4c3a6ea588663cbc5b89763912a3222469324446112e81528995198295) (br 107 (k 6 11 0x1324e92a2547762942a3089234c525c858ea22b906b46abe51e868caac1ac792553e55af49ea5e4e88b51942b7) (br 65 (k 6 13 0x49c4593e6397a36a9227cc73588227cf452aaa629271dcb74f6ce508a1ac9e4444912054a5093a0ec8b1ad5e4652755a5452942559024a98ecd) (k 8 19 0x117514b712aa2b1c18ea32749f0dcaf37a1f6716e2decf9728a27e7a27eb694cdc2bcd6aa92a9886a13eaf95eb71465c95e27caf1e48528d6e6b46c7b62846a4e6b16e5733d427709651863a8cc1274ab2bcb71324e9275184491a9f5bb144f9564eae4d6172ce33916284ab6396e2973d4a55b33e6e2dc970d621a7c358fe3da8cee2312a9793e5194555455ae43aa8449ccbcdc6f4f97ac526e639568ba54d62f0b76294298851ace66a5f9717a55cf52935967b782153e3d92ec5466b64659ea38ec22d5e4f96e2f48b2bc772dc4aa84c53591c579425c8fe4f96e5191915f1731c8ec9c1fd3e4098eb735a8e53172509465b8ee5f)))) (k 8 18 0x26e639ae2dcc7b2a5bab0bda2a5b970c76497aa713f5fca75b97a63a6ecf2caa494a5157a8c98735d378ea5b8327eafacabfa861438352d875fe8b2926222c9f31ca16688d18d194a81799ec72dd461cca311aa18fe8cb1c4a98fb719c1468d1fd8f87146988a16388d20489285a2b713dc5a62a1c5ca5a7a4292aaaab7272ab3735850a62aacf55928a4294b2f1432854a3290acd0cd2f64e46a3295538bd2228e99a5c9c428d4348ca7639725ea3466c64b76baac97a96344af4a8d141a6c3ca5e4a8639a25ecf48b98e6895e5ea54b29412828d4a6aa29c6b35e3acd4bd571b)))
(br 98 (br 97 (k 8 17 0x48a8b4b122a2cf4cd0852bcba1dd2d0ee912841d52241abcd6214af1dd4644452a1ea166a7c2b8d63f8378ba6b08ed448d4c923493064cc452d132a1143475183d9dc6928434a6d4a0d548a22509ad1b20d5e950ae0ea9f1fc6726c479b92e14b579465cd9cd0adaada7b373b8cbb069ea8ea36bc0c35a6227e319ad224284f8ae3b9ac5351879254a34b82472f4f43cd2cd61ad1b4a94691578a528452942579e4a3cbc4f9ac954184aa7c79285aebd043e7a913584d8f6914a81257a914a4f212f2f5c99ab3) (br 89 (k 8 19 0x33c0ea87a7ccf488c24e90a990bd1ecd62925ed150f14e9125cc74ccbc43d0a4442d8f6a509288af522952229893a5654144555474e66794a4da529e8a3af5414748e9d47b05749caf5ea344fa8e9929c63a4ea3a7acf19e3da952213267a44e2a314345d4a46ab228c731257a4c52912aa490b1d4b4beab294cf532793349495d48cd6b686a9aeca4ed03208c78e85b92f5ed3cc1a7c8ec8c2457aa0a226a94b6517b295188eaf5291eca53544c57a529ab2f3c82650f4fb7a6b69c4f862deb4ea31e67a1d438a34cf66ae4122351c52547529529324bd596aaa40af6a9d52a8e89546a52255294c89dd94955b86923a94a359ac1) (k 8 19 0xa14b44dcee439fcb2a5a50b5c4f92f9b8b7c39ae6b192488d5265526392f52d595ea9c5cec2d8922ae830d253b2bcba8a7c794a48af6a2595438317a9b98ecf17b290fe28c51b1ccf19c7759c258ce3babc5192a2da5d064bd3d33418c2b5e99e4c91aa3538a7264a3b548d6b833abcc712e2b98e9f2ca4fa9d231114f8de4c8b96491a579674dd235e91d234995396767911222488e31da3899234bd9ea8cd62bca70ee2f4d66b94ea33982eb0e4b91291abca727cc713e3f94e6786b0bc3b35ca7a3a7a52a8cf70306927d2f6489f8e91a23a9f4c8a92e4a36a9114c4a152a6c19c7725d5e2f54e14aa915e9531c532925794263d0c7319252c0d371b))) (br 103 (k 8 16 0x8b4c506ab1165eb0c4694e54c0c31c81418a62e47f2b4af2ad8622cc74d94744492a233d8190326e362a50f17a48953650992f64e3125288ce566919acaaaca2cdaa4286aacd36215558185290aaa9275b4a9b29659caccb290aaab0ca8953039e84592d4088322c6b4c4a15eb0c5792e53b4ebdc0e96791062b95e4654e2828ed453d4a4245536528e37a6ec1a52b2dec9ea5339153cdb5e9bd3d6646417ca5cbb8eb7207a7083a7a1eafb1c64ab3372b2c4a8329918a126c97618c740c2850363a0d56a3116638fe5490329d5640c778daa60af0351846a4ea161881a3488a9caf27488af694adaa12a566cd1235392e15e8d14e6392e98c650614e63c8d468d93687) (br 148 (k 8 16 0x44a0c4ed47a1a6c10cf266b0c35eb6a38f266acca31668d9865706992ada2acc32dc85b284cacd2322c9b28e763246957885194a8abf258884f4a3928aa3290aab22c9b0d2b28caa290a5797ac315645c6d126b1ae1c444a3431cd6b720d5615e9dd0ca34d8a526c4c8aeb7599255b4a506d27c81508ef6511251abcbd619d49294ab68599a285b28214d63c94a66b0ca32a2b38886b48c8730d7a7f1ae2f53ba1911319063354b9181e56ea19532f28654cf4595115b94a54b356650d36246bd334c732546a7) (br 83 (k 8 17 0x4b525514418cd4bd668d9365ed198194675156819469d20655946890e65cd0649d1da19275b4b6a34a0a3b4359952286ab2a636085a1906ab4d94650c5ea8b6d81cf44952da1895335664d945554a58194620d432da46a869c952b32871b26cb6c0ca39ee34a192f475119e92f3348ea2254cf56620d3653c9d4f54651e3627cc92a57b4660691e0c50cb9ac6a1cf556324bd2a5435ed1981943464a916ea19533d59a476f04a99a97d0d5628a9fad31d4651181aa62547923a52b34a9598b351864b0a8eda44191ac75145e92ac28f28e97248acca90d12dcb955a6ca32864d953039ed9493a32464a9598e64da0691d6c25f43558915ed6918f5518f4581aa60f32f25452b356617a6b98e66acd464c54311d2e57a639a266acd1b26ca32829dc0e7b51) (k 5 8 0x10a32a8a99282a5095a8adaaf99a68c448ba22285112bd8627c992ad4615661a84af44636c9))))))
(br 136
(br 129
(br 98 (br 96 (k 4 7 0x256969f2649d9332f28ecd2763a932b1) (k 8 19 0x2c5728c99249162190c458da4595469e92a8510a5518451ab2a5a7a26e6b9064d9666b60c2f65f675641329f1cc8935cf435692449928ca5412c9b4284b12b7a52495164bd29caa29d5ea31aa9ea4ab2a6ab148d4461852b1d674dc4c9dca75184f8e644d45759e8b9564c9192aca653b97827e928c913513252a9d172096b0d9bccab299146b9baa5eb48c358ad41d54d234995392227c712848d5195e28c812654a58848a7c81234b129566122b361b34132cd5392e2f495638d725d860895293a6196a951ad360a52e519ba87a6691d324c32f4a72ad456913757ea33313e29f0e41cfc2ca6a4aa7546d9)) (br 103 (k 8 18 0x53d6714f63acc770af3b8b32aca36390e20c87a38774bd4431d4725c5f5595e6183fa447726566470d620cfe2acbd2c4872bc7b30c8e298be3b9544b8ee6329c2acc728c974191d594631624b9064753925254d52c8b2a4a6ad9cb3e5c571dc8709a3c9a25e94e5cb1c9751cd659c97d795d2736556d47988ab30ca331c619df1612a5aacaa715c3548f4713268b1d67191061ad2e43b4e598ee2aa5518d4e52ca12cca3cc58f35) (br 108 (br 154 (k 6 9 0x5bc5e96b3d254304b54d9872f0d6a327a5889ed448b5199ad714b53d3b35ede5d56952eb6b2a8f31) (br 140 (k 5 11 0xa329b7515156d6fb396fd78fa98a54b514e51a9658d94b8aeaa0a9ab2aa31d) (k 8 19 0xd751d550d651d34a5a371d14e4186b35d551f766bd93b1d4aa9a252aad36294752f4561f4d75546196268a6c7218266992ab30cbd2c48e2eac2ab28d2834d475552a96735d551f45c9ae6898264a6cc64f4e2534ab0d13a9569b3fdb48e8ab1569bb6e5c2728d2951d59555b6e243f8851d495358a7294950d6aa29c833e83fa2dae5547d26e2b92e6b09716d46d70784aaca6b55451b5c3a29475158955947d35c4ad54722aa4aaacb1238a535c5588241d554d474aa234bd334c90a36b8d6c330441aacc630c4a8d6ab156c92c4c10d6b94d93d1068e9865e973551576538d44459725e89b234c92f5466381fd8e9b92e6b0d658a6d575f))) (k 8 16 0xa10b55599a6ad7c5594a31d66578c35c99a6ad45350b93259ab4a722f4c73041cd9a5ecf6a2324d7345693053d18e579825ca7b514d96928cd7334bd19a5ecf66a52c68a8245aacbd32632a724a0d59ea933731d47a889b1c4635348db68ab272d5326be9a8c59666b8c7512626ba6c334a34f5666bcd54e0d78b284a735d13331756099a5a89b2d5199695d585699a95d2f49fa55850cdaea942453638b5452b0b2d0c133575afab2a0c94509aed8ad335a88a7282acd9c51986d71422854f29d361aa9ae74d64b6ce9889b30daf47b78539466b96661e0c8ce54c59ae3354759d7c4a96659ca7525312ce8eabb295d24ab69699ad46b61564dd7c8d1229693a66d446696b359e84b94eab2a3950fc5aa64bd32a5597b6d12e598b3a383facc9b6bd7c4b8ae338ee539ae52cd666b1))))
(br 97
(br 98 (br 94 (k 5 10 0x1ac44a329512a1cc991fcd6d90d6a30912ccaf3596251da451a146d10f6c90b2d) (k 8 19 0x3352f0676c92219ab72446751e662e73711d67878cd9384cdc4cd4d65a6b16e3d8852dc50a744e90b2d364d695096a7e6b5b8cea38a333e4e530d92d48d4aa6c5a9b25653f4f8852b34d96a52d70cd359ae4da5233d2a6d19a4d8d6518a3336664ce96938cd1b23f0d6732352a3354d0c63647e9533e5a770cd2e4d6978912d4b72852a58a042c65a296579ac87a55b21ecaf2c499a36969dd9b170a8a552f5a49fa1e8db35225c962b3)) (br 108 (k 8 16 0x20cb91120f26692b674185e1d9643bae21dece2dc9b83eb98de77c58da7d16e27aac9e49541cc4294af4596e0ed3e3792e127aa94733ece3e9e559167938fe46a32951471eccfb3b3506470ee31cb716e77aaa62531464b92a2ce98cd48d464b74197c13f5514a5cab28122cf20fe309164ba94c12d52a13295589461e4a32c4294f29f28eaca5a93a56622544aa7cfa9b2e25e9515b4a8a2eadd353d24f554a856e9a43eda9689b9eaaa95c289b1614ad45192deea2c6ca4b5312cec5a636516ea8cf51d3288ec64b749d331324ac3d0a43c8bd2c546cf274b5314ce6a6b12a5e9624e51b43c4294a87ccd1a28c971465892eaccb42e5170f1731b3f8266a287a5496a669f22d364e50f27b3314a5c9632d9a8b18c93d28d2f2c56ed7) (br 103 (k 8 16 0x3b92f392668d99a2ff179c8831ac77a890f28d3f46f2e23622cb128c9787d47122a2771aef654485336da710b32725ccd5226325a31e720fa6692a831566b11b48962b3a886b4c448acf4a46ca3cb8b121e8da471221eb31aef6336da7f12d334d646d0f5993f4b50f41c645595e5196519d5bb38570dc2ca1eb39b8a31ecaf2cc5e1d8244feb32bc8e284b32e4a631faf2caadd9c21e95334c7b1e5d072708343d3528f27133199690f276a225cc74cc4b20e722c4a30fa2396650d440d2b128d2a6ace5229b) (k 8 16 0xbd5946512597a96c12d416663ae4a1929aa14d93aa291284c94b5354a89894ac727c9894295a598b284a4a724aa4a9a834c9d3548942b36685be5d3753c5f518a1264ac9aa96936338996392f5121e4c6662aa429ad725093213eb926566b74d67a1554d4d74b18e598d692cbcb696a9acf450b3463936a394a744a9251942bd229696a9522d5649cb6a4e35e6a598d65ca5b3332eb6a6b3d8b87726a494a54e98266a2c4e982194a566ace522552512e4492ac10304aa4ad46aa9ece499a7b2d2d57ab1))))
(br 141 (br 89 (k 7 12 0x1ab2f14acd1852dcd54b54e274ff3d1329e88d524a566ccc29d9b6165e9eca49696a6099ac52728c93263d174fd479e81f6929ca32912859acf0c5488cf4e8c5608c566a3a4e4c52ea5298acd3062e31b474f5339689d305aab1) (k 7 19 0x15559cd71b29484ab652935868dcd4e7333ad78892c5ae98ccc629b25885aa54d9345473192916a579569545ce631cd109d6498a4096a689326c8d79e93135c6cb175acf93dc885adccab6452d57f06951023653f2952a2eb311f4a14d5a2b199a6c5ba662748eb0652f26256aa98b64a714e17a6b254cd6cdcd3355a0c33495419ae588d92c4730f24aa0d368b)) (br 81 (k 8 16 0xb7235472d52933466ae46698e6aa9c4298e4ea64a7a522ea725a99a47532cf1320c4735965a1324aa74e2b48c236843d729f5a89d25c8566b148c93227e8d2849aa529294a8b27d9a1d4994a4bd0fecf3c82bb3cb93553ab101895ec5274a735cc724e87b3ea2234999629f2959a14acf4f6729104cb1cb52dc41b253a02f85ec74dc974a9125c9ac3066b63a8e9b98393d9c41cc5b24748106f4758e836796208d4a96a5c96ed911238ac5aeab) (br 77 (k 7 13 0x2dcc10956cb1c9ea5f3f49c33c4ee0c7d4a9399790e831652153518e68cf4d63444ea5a49caf6c96b311f4d74a8304d78b12a5acc4a135d63331aa6893214a4ccb67a3090a488529aa68922794e98a0696798a9d099628fec14a83fcb5754fc879a28b5446110f1fea249d3fa38992ad1727e6694b044b559678963a92d45d72689aa9d22e609ae5c98a915895b1fc4e98b3f4e65eb3) (br 69 (k 7 12 0x13f2dd2718c4fd3949c7d2859a11a98b649d2dd2a83073255b294aa24489eb665ad707f6096e5c942494a5669aa634c72be558ab53c9c4b5628c89131d3a38cfe8e2a23896e2dcd553ce43f96e4ccb4638e33f9e84899b2731c772721bcab57c574de4e66c7b879fc275624aa7a66add9e2c53d43e52b3) (br 89 (br 88 (k 8 15 0x998c59f9f462d64792a21fd5143d334fd9e5c87d355a29d27e2f727a385b244488ff27a8a524a61e4a49516e4692a3298a92a6a6a9ac559aa5ea2e94a7e66c127a1e48bab29d3066656585a88a3a671718b599395918a7d9fb3412287a6a50d4436ca5334c4fa4a62e2fb756d44559529556b25b559615519e897465ab3909d336a2254996787f254991c4c59e8c52d28c9727f23262e368e0d26b27db96644fa6a792644eae6672d) (k 8 17 0xa19694acd2542959a4acfc6096a274c72d5325e9aa13e3d93ac1245492652a0754ecd41427f55d449bae68b84327557272047109d55a34134711e53a409a2b7272a566ccc335890d54edb51a3344ca756e1e4436148ba1e68a744ecb4fe9acf44e84fccd394fcb72959a4fe7b2912d474d551c508ea5396548aaa4ca3a429ab593c92d3592d2d449d334e4f6912652a504b289ca753fa0a3a9106b0e64e3fb36a166b3c9996e23ab2a1f19526a25aa5a2d53209d5ca7c972544a666b4aa293a7e8d09f60aa287a7e9693a4aa0471266a8a7e87a44cf2959a2d451d2d4f96a67b344fd9a27f59a8a1e919eb1466a7e5453f94a8e183512d4cd5a46099a5acfd8a564d51c4b716f294d6732f)) (k 8 15 0x13d56d271124c64ed927a304cd2d65229c9522444d45b29f8d9938a5a7eb28b2aab646cd44b3a5a9fcf429c53a7d172f6732931d8c2555b4f4894a4b118f51b18d94f54796b5c5e8b3b65318c863dcc73a88cd3656e19a4ab6413e7fa896f3d16363b3c6397b839689560d5b2b6564d6c18a5a6a6b1659ad919aa5d1e4e0d6218fead85eadcc7c19832cb46aaa62d91a25e98ea709531ec6cf9ca0c4a9622548d2dc29cc7a88fe2556e3354b2c64e12a9290a8d2a27f09558a4b27219ac2dca5c9cd683c581b26b22eb193e2f5e1925ba542f51a5ba9c7f4a489106cf2c54212ab72c42d4d94a963279885e91258a345e97294a7a2f48d4a563352ddaf33))))))))
(br 146
(br 140 (k 8 18 0x64b352f28caea8a968acabea08a316d695167e334c135523564f229da30306b55986af16abd1593ccb6a20d52d4c130cbd3c9032acc30872f51346cab12065988daccc3a3d6c2445e9532f334516769697ab15984b5513ca7ecbac4cd818326a22f48d4893f58c0c2b2cacdd4f5bc60d758197b3f516a32351d4628d2f165819665eac458a5ec961b142cc9b5490348ca330c9b2ce5049da8941ad8c3a396b3f11a4e96ad15882ceaf31c97419470346c9b43854d05594753518e55946c9206618ee59ac59acf0c3a485897259af58105b58a5f490b14bd673b2869b192a313bc188528caf66c8cc39f8b130261b363729) (k 7 13 0x31433e0627a97d44b1162cd30545a4b24578a28f3512a4b18197a546ca46cbda3a66206a49625ed44872d59ed12bea6a82525658d8a919aacb070229a66982a0a9f3fb496950466c6ea22d2ace0549a2851af66729))
(br 148
(k 8 16 0x356b2a1466962d92f49da8ab30cd0cd2c6cf45a1857b0367b18792c4cd61857a932f335671b2ba6c8c2b1ed96053b5a8b326d1b1b25eb0d8a30c3497a61a36a19b2c8ac451a8261b349dd9c6696251986a6d668b3f0a7b38fa2d45bd81b3d2c4295f7d57e8633d4659ec629aa194b4f4cd4bd434f8a55158ed92bc2c5b25a982bd6184394e3eaac4285559a9e962ab6c95e52cb157d7b431b257acf6304d95ed9304f25899ac38d8c12a2af2a3492f4608bd58d156633459946af63c6b4f2558ab66962102589e53611ac72aca9518cd8db642acb3589462c43595eab28e96bd99c7539)
(br 140
(br 108 (br 97 (k 8 19 0x48d2f3024a94658a5f651ad4fe9a4fe82b69272d63a968a34bc58696ba92d518bd588a32c486979e4b3962a5a5ea792f1beb49aa3b81b2eac0f231d96962c49525cc745eea6695c48d4666a5eb8a3a5886696a97aeb1d2c54114d4b51d2c4f2504b1d6b0365d582f6caa0d2ccd2c4af8d066d35412f4b15151d163654bcd64bdae418b1162cd2be5ca6a828e83586f4b28cb1b2b3c12a8119a5112ac9a6862b251d2c6e25351d97abe29771304a6917ec9e45e99258a6bad25e58e5d810a3a696297daecb8309b0ec5317d465e92a579629799a335074725e4bccd629a55c6cf5b) (br 129 (k 7 16 0x55a9c971dc63e1cd74dc45aa29f8d7c1935d6b3e2d722a31061525698a3ab248d5199e55ab775137558ad1d42758eab51863a8d9e22ca35ed9c4face28d675e9e4147656259214d34965624f6c92d5564f8c92ac9f2345ad16822caa2d2c5194f675ea6a950ea4699219c64a6aa72ce9b9ad8b55b348eab6346ca228aa5a92a4745348e8a35e6ab1) (k 8 18 0x1455353511d3ea8a2f58a65cc7a189f2c5af3f023166ceba92dc591d235414d59a2dd4731d465051d4d6625948527e9ca4ed9ac691828e4f674becb97246b2b3ca2a3a50c60d9d2db2e0ca0a8a146c1d9e6a6b56b9689528691d167f6f26229a475b358c9246b14bcb1abe33d2723686950952168641a466b19a58a5f9d16241a473153851dbd5114e516df3f51d2d6baac6386491a9aa8f434a9434fd62979069b17a32e3c9636526b6f19b47a194b59cd7b1849d474c52a66aad071b))) (br 98 (k 8 15 0xa731caf27c4f1749514e4f922cd16a54982488852d457b04912a52a3051b4b460952969e42450fa8a5a2128a54a3a96cfd6211d60a82349229f2dca927696ac59a2f53b46c5ea6b0f97acc214afa198e244878ea48952954bc4b4f29fac5660c69f1324d4fcd51e45a8754ecf24ee7eb181a6c4e8a08c2852d5322d4f2489522f5620f2449722a593512a2b2cc44b68e4b6a22d6cab11456a54da88aa578f22653a918189d97aa4a962e73f5063a2b33fa2d44a5d9646a316a9693a09d334b981d445357135559a8cb4488f296af45a9455ed6d32122990d45d2d4cd58851d4658a44a2abc8195e9d4b592c3) (br 103 (br 173 (k 5 11 0x2b28330cab26c4a9454d56266acc335662cf262cf0628abaa9b036cd8341936558afc0d8767) (br 178 (k 6 13 0x14e4b94ba39595d4b3a8f4b254c94184895e6b20d47031925197220657d452d3584896a96a54b153aac9b1564dc6c488914a9034b54623a9a9aa790f25492221589a2b316a1e44d2d562c3) (k 8 17 0x8ddcd23206559362f567a713a55881aad62519365755959d9c28b034b53ac7247171674dd814b55ea49454b52350e762ccc33b8b52a57a254ba91d5668a28dab6725c1b9a23c9aac781d4440e8a9ca3650e5a5152d8e93b2f51d1aac0b0b2d167b58b32f5a345a8e8426a835398e4b8d54d49517a81ac458b356691866ace3619ab39624bc0caf5584b535539515c56b4b55fb390e4bc0c64962af2f5464754d2e58797167aca8245d59969452b2afcb63a524bd59d59ae959504578ee61a065ed356d2ead29aaa296a93c74b3962accb55da8e342cf6e40cbd4b74e2f503b3a2e0b72d25b3b2f43458e4392e53c0ea3830af524bd4b5664b6865252d2e5862c27d504471a2354b53e972831a5187451d4d5b39aca2a6b312a3431063348e1b98eb3818b126d8b30cb352e3747))) (k 8 17 0xa1aac6b85ed95452d6ce52f06514b5ac8bd264f21848d4a96750cd766c0c66acc255926aa8c40d27ba9aa5a8a740d4923abe9a14feb2bd17ad113f599a33ba28549a2952d6ba16b1d4ed71564565aa799688ead42ce5a5196ad5103aea961465a9e65a68cd45ad3135c9b8198619b6b46d6616b032f5a345a3859cf29f9a298ad66bc0cb5a5eb325a68d0ca1c6c15f41564aca8248c0d0fa2975354b58e85aa8b6b16a7996d46de4b5452ce97dac3292a6a96e5994543c7f6084d30860d75452552230d6a304b54b75b510c396a4e8daba187391c4c14b51d2d4d5a89e435539a896ad1b2ac445956255926a821f391c4c1b2b0a4a8aba2c0d3b2bcb2ae23ccb4354b5aff454d606354d257d1d629d131a2ace163032aca2a4e9faccc328a9fcc68f5b))))
(br 108
(br 129
(br 160 (k 6 11 0xc310a9aa8a998cf2649f30e7a6b0b9a89529a841d7ca8d9d4722e866b986cd2ce8da626bb26b58d7a1ac499a8a30cb12e6a2c387729d4545a7ea3) (br 152 (k 6 13 0xa94d4c5635434f42c6ca62a6a56535a594f52d2f35d4d918cfaad442f5b92d79533ea369152b598aa1cfc1573d4bcb1539363b99e619ae63c6c51b3ec88a958a7aaa94d50e9733) (br 164 (k 6 14 0x29650d7b53d6f97d45654f49e92f2c53d53e5c3e92357cc162e9c25f51aa853d44cd3058b870a32c6a245a7a97081304c6afa86a6b5c3167e4bea347) (br 180 (k 6 11 0x2449a98ac12c4589c13156d32b55408a53175a10471304b15e8b91c462b04b14f6e261d3d2c56d54a6b51) (k 8 19 0x35a1876bb38baa94b3cfd596b6964d595c39a562ebe1ad7335e46515956b5994d5599e8cee5575aa84fc792969681554b1b6d44544f297962c112e50ca9538c12e4ad2a4992958e2aca54db44b296aa2959079468913f8e26b962bd2abad0c1266aab2a8b992aa52b46a391135556a226aaad442f6a391344f2247519785eb5a5489e9a9a3519e859d066b955c389f5151e2452e8654abe9a98ab396737eb3ad7736a59b5b59118ab3e1cb3b175f48d55a8e04afadeb3a7a18aa7a86656ce6bd2c5feca9adcd2318a6ba873d029ba8bd24532688e260d5452b2aaadb6a371)))))
(br 141 (k 7 13 0x8929ce7514cc669634335ca1d2439a67310b152d534cd2f6893363a6c4c4c73589ed46ce31d9a266b72953683057e82cda1ac6588a59e4b14da2c3b8a52dcb52449a8da40a6caf09b2be97493c89b58a5e3159ac3) (br 145 (k 6 10 0x131c38a6d45494c54163a8cd70d62dd4e3786395351518a34195550c53aad165acaa9af654f4c5a48d73154da0cfc4193e639ae1ad6f33e7ec3) (br 81 (k 6 11 0x1992e9b2dc8d49c6f2661d9371bcd60de6b3ba7c11ad70f8d719a8a9b8de8b1274dcd6bd17230699a25ae31c8b56845add470c298b1d06ab) (k 8 19 0x2ce638a5962c0a7aaaaa2a09ae4e5254ba2d0c359632d0b1939cc1ad4daa8cd2c48bdc68613fa196f4df166baca633304690ab92b48999a5ad70f2669629789f2dc963d862a7c9118ab91ec628f645d22af2c44bd12ab358be25c3595658ccc27c97294f258cb5aec313e638cf14c7f58c7349caccccf227caf358408a29f668d131c9fa96344812a47e2dc46579ac3890248b0231ee2b48c72a4a1b44b9a092da4b3556831515268619b439f93fb196220c5b95e6b4f4cd2c49e9634561a2c31e96545594c6661734b2dc8b618e6204a930d622e4a5262a4a7a9f14a9aa2cf230e5e9b)))))
(br 104 (k 7 13 0x55993032bcbd0a2c0ea215659c0caf6696ab11512d4cd58a242b23c95258c0ea298aca5ea933d0aaa9e068d8a72bd6640cc19897b330244d6ab8185b4193659845c0c9b3ca925e8a926cb3166aad25412f68a17a832cd6acf) (k 8 15 0x2695ea4aaab112a578a94b50358ccc2c566a4b142ae063495e28e922068d8a34da1ca8944aa92aab45d6251eca9e8af998830a93594eab1571b10353a8c8da6d9e0c196297c0d2746cc3a8951a28a3204b19696f4962b2433d229fa36544bd998bd2053515eb5628d55d45ead562286a8ac42e563332b25a962c50c25a90e58b3c6299e2d4a196e6d58a665a156cf2365aa5ac511691946578cf35e065e956b154867a369ea663f94958d441e8aac520662a14a88b3d959e5896748c9b46cc362cb5921565b4b59f634912d440d365598626a549630354e9630c759fd1c7f1668d9562544dad45797b5535562a5ccc2c52f59a462654d81b158331))))))))
(br 132
(br 104
(br 85 (k 8 14 0x2c36525443a5ea5143b490f9898252887ac46b46566272b11b257cbe4735149569829c8c950d519ed146494348e76c7b02a4a064dc59a7e64cf497ca40da971e49d468a4acd43546323fac460aed7a10e9092aa7274cf52c942874b0c7589766cc6492a53379f929608d9274a56785555ad9294cf91c74a5aca59429cc76b64687c96524a6aa8e94b2b70f9e93f0a4a3b359baaa8cacc9fd0d0315257863c9521a8aaa8ec8d622473526e1c4ad91c75b2cd) (br 129 (k 7 15 0xb133c4959246a226794a2347d5891959b149489ba5f2992aaaad12326f292c458b3e4a247254bd3759af42dcc72329ba6c25cb791aaa9bacd8a464c9a384ea0d232cd9ed50b12f6468cb349f8b36798252ca2cfd92106c522ca5b3c41b66471d18a5299a2cd7b3d) (br 89 (k 8 18 0xf266b146aa9c564a945e7aa3aa2b1243290cf1659ea4ab12949ea772927b116293a568a498a49d43144c59289c9128d6467ab1085b293d274b133e6a6284ecf4c52ed5b929e57a4ed11495aa49449e7629c9d5eade45cbd526d33d27a3dd6c56d692f67a9dca59b0f066ced49879214f51d8895f5521e2b3374a55a4e917554a566843d6235cd4cd594a5093d64b79bc944dd6235d157aa124a8e88506d4751a25d8abd2856218b45476422c45e95ec50c55ed6e5e0af92ca45295ec54759b231620d2b12bd8a214af6a9252b4cf06d51e4a62ac4d50a391e4b455e81fd62bd2be3a28e5daf45e95ec517a4295e9db543f98f1d9782a2ad95f595964a3eaf49d90a5e8fa56aaad59088d5451d2dc92af59b19) (k 8 15 0xcf444a124a41a870f1ab1909aaf51d3559e4493143d3716b678b733e62448f69ba0c5e98aa11254f51d2f67e514bd9899ec9b99313041b2ad2bc9d679923266283318c133c6327e3199ec9b18c50bd2dcb135512608bd3549b67c3d3127a9297a8e99ec9a988d27cb110657cbc9a897a15455e992c517aad5542153b4695e56d0664857cbe6a678afaab54b799eb2a52588af35ca197c945e99e4dd5e6cc7646bb))))
(br 107 (br 106 (k 7 14 0x55632b326cc9060e7eb592131cf3194dd2356d0f59859a5c4bc8d0f32546b108d43cada8e9761835a5cc156d238188d246c292e989ac236464ba7f8329c4b98e9fa634751b14216325ea229687956d114b61ebb) (k 8 17 0x4a53d12556e06ad13a92a7ab2cb496a7a3faf4919365d860c64b94f491982ad8e9234644492b0f13d514892551a4c66a4bd218c96eab1931b095a191961a2c87a6a8caec91993035eb6415292a8498c449fad291cb425cc94f9424d96ed96191912e5b95b4c536c98189531c4ba7c29e061b67e27f033d881cb53d988d94a525092d7ecb2d91b25462f4c75db1450a5a6ca521c46ca5239cfc6312ea3a524ea8c1cdb26d1467b0bd284d9276a23654e284d994c8c25f239a8e254d6d5627f43274a356d168d9824fcc112991942a3819254d425d62509375e89aac481284a9275574726b5b09711aab589522f4ab2a542448ab43d3b3d1254d5622a5565e9238196988ca566cd)) (br 89 (k 7 13 0x2765450f58b549ad6c950b16a986bd274142b15051d2f487b559a90b3c57ada42a5a8eaecc1097d6ca751daa11a67b565a54454cbc71564c1276b111a609624bb36464a488a5ad58782e49b588bd2b5461d52a9714756d655891d556a2a0a4279282909724bd828d0309535151a5e2f52d4aa82988a990a0c2a4c18e85bb04699a93b40d2d58b3632c5) (br 98 (k 8 17 0x51c5dcb49799e306acd44b1519762b3372dd872343c276a7a8b5b29497cfe0657c97a433f13f696193f09f53d3f64d2e52c0d4649d3d4852f56c9f0a653a945eda5762542c463ca55e93b51cb86a95247d470e2f66e2f652a334ecba6e5baec9bb0e4626e81a8c7746c9b67b245089f2a4b161a360a541987234b606cd15d2b57d8194624725234ad619315d851c0cbb5e858a8323614cf8e8b2cc58533e5a50c50512486464b66260aecad9070327e6782bd45614c52115b75506465252d2f57611267a7f03a3a8c3597627f51c199e4c68e5f6b6c36a8908da4a8c260b549d2b4c9312bd2835d11a6a9862457b3517a9a9832d17f59d2fa8b0230a8260c75b219f1d4d458b0c476a26ca8d9b19) (k 6 12 0x9aaf54110a6092f28d5a5ec74242cf286b18194748d4612f8eb65862bd7d5b5252b51d4b5315db543557667b2411ec5a0ca16793a588d54d4a16c94736481952cf5592551d46cd)))))
(br 108
(br 104 (k 8 16 0x15f5b45d96ac517b1905ad8d734cd5645867ad5761cc8348d4528641c6c9b8c98b3513f06b35eca4f86baa517a0d34ad92ec9a9b355589aaad162f4b1063a2fad1454698e88d052fa695b535239aaae32cd0b14d92f4d4b110629e069888f4c6674b5589899eb531576156a6a7a5b99e58ad48d24258a94cd31682131a5aaaab4b819a8f35e66ab9b87511e5cad545149aaa8b2317a5896e1ad5666c0c3356a2f4b733606a2a0c81a6c41962bb1064d96266c9e331d) (br 98 (k 8 18 0x2d44dd6a2dd92878954bd0f1752ec321e6499b0312d4fd2e32606a308d8790f2dd6abb242b38908c63d9ac7925506978d52f441d2c794bec62246b93e7b518b914697c754516f4f94ecd28a569925e8d556e9aae99b219192f20ca34d92f33490a965e84a93f4d5a53fc199a8318297d8d438d84aa7c5ea9cb726a8e9aa5ba6d670d55b92a5e9e447512988f64fd2e354f2cf8d5ba8d5b3a8ca2c84a6ae29a94d889118eb36062e4831453549b4a8822e8f225b370ecb9255675194190a5e51ca34be3a4759a8920620d52535318b8771fc6f4a9ec909469799a12a9099b2d2745196e794c4fe2e5972926692b832194533535ad8a33349520cae970cd9f8cd90c8d8719) (br 136 (k 7 16 0x20d1e98aacbb05569a9fa634b5d65ac340ca34bc619319aaf424e81d55355e92f5ac7425586256065da5e5893151b5411ead99e8328d5681b34555314669a26ab94c451c665a27c9fae4954c44c572ada6f359e93716ab916b31207198e84aa63332da9a92d4d50f4a89743d7298a32c310f46586a9a2c52a7e4aa628caec5aa3a8c993035e85495b5c8e253632ab11945ab652c0d9ad7) (br 92 (k 8 16 0x12ac32ed031465dab452d2a9796251db461af42425e9e45493c4d9526b2552f61a46136c314e8348d7624f8329c53aed4751d344aa5e518c328d0343daa4e51b40ca35ecd41769540a4229652eca59642a3b0c90aec5da8daa4e8bb2aca35696128e6a28c9d30d6225461c8461ac455a8d7b2d156a38c34e8a6d557a6a855a8d6a2eaad2d4bd2ced551d891af4313f5e8bd4e96a6aa8c1d55a9a97a6aac6062d4c326cbb26240aa2a31aab19689b51cbb28cb193c74aa8fa909ae5a9429492f5052915b9ccd52d0a92f67e93c75562874d33d2d8d975554b535429cc72dd9e518d791cd606cd) (k 7 12 0x2c4a311b30d924e91aa6a6b2d03eb0d1b2ed6290855a46b12ee6a81af430eaa48d5a14e9baa56a0ad58aac6b22cbb5e8c32dc792c451962b52f6065254ba294315aa396c7423a94d0e7ea684a5563dcfd3991a3627cb115a5ea2e06cd)))))
(br 104 (br 129 (k 7 13 0x1193145566ea4a769fade274bd6793b5249bcfe5215b33ebe64d3d4999c94908a92c4894fc54b3daa57cb75e95b4fd9a16b213358b3d19a9e8fa32519b2a834d0b116acf316962c53d33e822c45a916cf2a4c5485925bd4b4fc4febb472c4cd316331d) (br 85 (k 8 13 0x3049d0fa479ae9896635cb36349d928b48c6aaa6ad4267355aa429ccf49a962a393732458cd666a682cd635f2dd359eaf4998cfac85249d9229d728c9472b24c69733ae84c66641966b5549332eccf4bd822ccc151c4cd935a982bb166b133e431d106598a72d459828e6cb49af6f53cd44eac31d26f259989ad6c99a725654e9ad353f9e9352969acf487a7f259489ad6d3f13d9aa3a06aa945e4a32acd62cd) (k 8 16 0xb51335acd464a32d516aa3a66679831d16e46ada1629888367ad66a0552e51e509aeb59289ead29a93eb527b2124ac162898d2d35494b499e98d541eeb69898267c3c9ea6b372424c67a92b244956a60a73196a89f8f644a6249c8f67ad433d3f10c835aaa53714b505339fa6e67c85193063abb08cb554d4d52558d1d5da2ccd16233642b1921274c13367e9c8d5494a51625e94acd508aec948da733d13d6a94a5e9129499e62c8490a726a97b2f0c54f94acd5a86299e948bd152cd2c667250b14a59a97cd45a8afd6cc56688b9095b9ca633d879252372f2c494a3693a8ecd4e632b3))) (k 8 15 0x2a260a62adaec8796a66b3c66ac45cb42b492d28cc35052e2a52d484c1878a9505214b4c1508a94b521648166679935149e3ab2a6aa95d44d55531d69a394752eca5a6a32d12f59976c18cb144653d81aa62850f1524d94263a1f195993f27e5ca5ca52cd461928cc0c2850f90a5a5ea2ec31039fad298a8d8a1525ba1e21ea9468b9304892a56a51e32b32a69b5383051a9887b23cb32c4df0f0adcf5123e85191ea945cb35cad44b6a24b51ba3c6576d7)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, false), (105, false), (109, false), (133, false), (101, false), (149, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 150 = 0 := hmem (150, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2.main
