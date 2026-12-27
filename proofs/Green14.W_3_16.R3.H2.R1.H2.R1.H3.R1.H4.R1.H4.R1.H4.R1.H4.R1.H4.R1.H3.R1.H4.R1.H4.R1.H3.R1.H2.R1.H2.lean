import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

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
    ClosedState 116 238 (0x280800000000000000000000000000, 0x104500000000000000000000000000000) ∧
    ClosedState 116 238 (0x4000280004000000000000000000000000, 0x904500800000000000000000000000000) ∧
    ClosedState 116 238 (0x280100000000000000000000000000, 0x4904500800000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 143
(br 132
(br 134 (k 5 10 0xb13451d11a4d95ab513d2e6827ca3acb5844e53d58a8268c1c5cc942b4d3a09a31b) (br 106 (br 104 (k 5 9 0x1432a44fe3a10e9b4e91ab51365491aab2b44b9465ab2451a52b5acaaca928ba8eb3) (br 109 (k 5 11 0x53956589664d992952341fe86a8937252ba96cc45896719) (k 6 15 0x51c99a2291a8a97aa424699aed2f44cb12ccb55555a544c157e922a2a344d2f988b14be33171512a543a58ad52551466b33f))) (k 7 14 0x64a8258c5cb3155a1be47cb44979668892351d2f26df32513d465256095f2cc545f2549662a53aaf932c925f175684aa4ac12ccc92ac9298259ab5a31d12a929662551958892b2488a6297ac3175251b5684bd0746d5a5fb24ab2cd1d68c54468b8982d12aa68cfc60aab178e8a0d252f3449fc767a11a4db6c88992b32e2c2af6d15264ab5)))
(br 134
(br 131
(k 7 13 0x6698b3b15d53d3b4cd645c8276b2b92ecc53354b172d44c83faecb9334c528a31677658b96a2a4c52d68eb10d32a4bf52885588cb17cb92a55a2fda226d6a21d3d2c4bf62d0457e72a2a42a396551e7e16b394854151d3f9592b495412d6b62a33f496d71114757ed69591722d062989dd6c61e777346d4649a7a2e4b1345732832b59858d6d2b2cda735)
(br 126
(k 7 15 0x4c91248aec88a6abf1257c8955949ca15458888d9aae47c925565329d0a35d95653926698a31dc9522444d2d2b484bf5ca94a91112354619aa51d4812343362ea3be414ca366c4488aec5ca4acb498cd445a659ab44f5632cc9ca3693a8e229d94a0d2cc820a04a5aca722951254972a326e5cdcc4dee6959cc6597eb39aad456487254cd8ba8e22ec9a0c7312b8ba8e92a4d737c96ac5)
(br 141 (k 7 13 0x2d4a718a58d94b1858a8c4ca0e7669d64418c616a56aa55b60d4726d462a4c532ab8cde262c44fa95a74128e90a7a959499388318cd39fc44345879d9374aca0a6ea320ee611551ad6b5344a714e83b18d1495a735) (br 136 (k 8 13 0x196b9265251964c96245a544aa145c92aa917e2654658a945d97e4fc51a9c7d49d2526572ad17e928a92cccf2c4b94a8a2a729aaecd346b6427ea3c8d5bbf858aaccf25cbb2beb1e4c91e9cce2a33f51d3d4d489ce527b597963da521cada466727b6312756a2c91a4ed351927514954949aac4b913243b4ebb65b3492a562a33daf8b9d44a8d8e6a2c68991b511969b166b1cd672167514d67e44d2b2ce4eb5) (br 146 (k 6 11 0x2e549172b698a69d041fc63a0ae25053693a648d1272d5322c8d23c8a8ce5a22475134db31d0d133cb993ada62be426e9de8d46698a39199735) (br 156 (br 101 (k 3 5 0x2c462d04f94d51d) (br 76 (k 5 9 0x10a95a8aa3d64a51135a9a252a8b1d3e42d6a341) (k 7 15 0x5fe96b1a569d94c45d4f588d32c68249cc57ca3a671414742b49aeaaa9665adac19a67c5c69ae47d11267b448b52aea14a69b3341136f9aa845ac669a95452366a16d29e6a8136d412c45c916a5136435aa8c5c9265590e5d91a5a8a3a76a52351d0936297ef9569eca0846b15f28e858b34cf2ccbf2e4ccad54685))) (br 186 (k 5 7 0x565232d69d9176514e4cbe45ac74588a95a97335) (k 7 15 0x9e9368ca14598fa45a3a5aab4569368ca642b56b67d5d505622c56a3e58b6113221545454b53147527e81a094122c997c8ad2d63a152b52e66b9d2765a85496a62d86827ca3b930a0dad5a29c42ad699505624d54162973892762658f5c64615262a9c8b265f23155134e822a63b7f))))))))
(br 126
(br 89
(br 100 (k 4 7 0x2e4ad2965fa425ca7a89135485129ea4b15) (br 92 (k 5 9 0x28c2ba4aa962f5923428e2ef94d428d3d448d65d92711) (k 7 15 0x14e9528c992848927c41d2a930ee449268d11a4ca7429c9ea25022e93d4951a4f9564cad44c89360aa4aca9449a225a94aad2969ea6a35ab24e9264c490a57194f57624cbb2a49d659312233d5656ad5)))
(br 84
(br 90 (k 6 13 0x1074ad1712b29ae612e93ccce636f15224a749d468b13529d46b9a86b5af25bc9f998a7b88a7146976dd87ae92f95c6ca597e224c529d2b3f) (k 7 15 0x2ecaca3aa3a529d97953d334ee56465618b9115649522ed5a491d255f20fa34ab33d4c66a4654ac10a7ae94b8ba9e5656d1f43e94ea7c649792aa5a4294c5df245daa0e3215151952b149d99e19f113e9114d62e53ae48a84193a7d9e899c552945d8ac9))
(br 124
(br 98 (k 5 11 0x22c27b3295ccd4f15faca9c2968e4ce771509ba566764c7b3072f49893298c62accf29e6717) (k 7 15 0x53ca51195292abb1618ea9eaaa92555494a5429e8b6a4e99a7a952862214b756544fe1452d95558cb0485111465256092250b2c52561888559124cd563a26ea5215558c985989192267a2ec8b93a5d94ea310c531114bcea28e2e4ad0e9314e92d0d82ad25e4fd3b53e42a8a9253e4a2aa7d29d172a2b6a66225557523449a145f9464fa9632b906350c38a4a18e2ea35697e45d72c9))
(br 139
(br 79 (k 5 11 0x296ac99a46546c1354cf0a356b249099a295352651151ae4ab146b5) (br 69 (k 5 12 0x15b5cd6360a8c608f6a726c5194ecf14eab0e699ad428d5a4d96ac90b1aaca72d52b94992c5) (br 64 (k 6 11 0x334ab035a254699ad4c919a609928aa3aad16aa1149aca8a8a8a720cd3948a76a992c50a3565825095a55921564934a58b190cd304ad3254620f0725) (br 54 (k 5 10 0x24c8d6693aab21c21d062b52639aec5095a3e9738ca8c9b125609aa5595a5c98a95) (br 49 (k 5 7 0x13249aeccf12fb1aac5681fd6d3b1fceea30adb1a569b) (br 44 (k 4 6 0x33cb521c49a8c9b1aa5a9726295a95) (br 39 (k 5 11 0x2e4a12b519448773f99ea321c4a8ad58d1951866218a63992d99aeca7) (k 7 15 0x4db346b28c58d2639a6669835ab61f1fd474917264c84a4a4b3514958525608bb6a95615651c457228d6a628b528d5a951365696a2d5560ee3587c2f0fc471bd765389c6796a438871ad764d86987cad9fd46112c12acad222b9176d5314b54a8c469a661ccd328c699546b4a8ec559063f90e274ad1ad762b5191fd461565396a2d4b951d745516a6b2b52a45))))))))
(k 8 15 0xb9a7629ec68316b52d1db99cc29d25609925ca4c32e228eccc6599255b4c4f4bf28d555ca6234e4a225594a483a225293ab94a8b4b34d5564146955acc4c94950208d4aa4ac1294c945cd44a511418e6499a65a88dc466629d2524d4334c3bccc29ec6498cb999a69f182699928b9ad246496a62a5e5f89921c4594e9323a9acccd34a862ab44598ab511a6a93249a6696aecb9318a1294bf2b4c51926297e8b2e4da18d7322c9334d333b92f14a56a664cd6a4ca55021cc8da0f3324cd34fcac3f89d4b576658d52555912a6aced2962992294cf2557321)))))
(br 124
(br 138 (k 6 14 0x5f9765499258a8c26d8a5897e5d85e6dac92fcbb266c592ab422d5a9296222ca72ec49aa4b162b2c24a8bab4b32459254942588fa4291a2c4a12fd4b11) (br 150 (k 5 10 0x15a68932a5234851372f305250a33059a2672f568ad4759719) (br 146 (k 5 7 0x26c90b14a194b62a423166630662d1e4f130ad93aba50d3599a4311) (br 98 (k 5 8 0xcb48465cf52f1162733d65c3c8ca72ad2724e55197a8660c4d17) (br 154 (k 4 8 0x12b3d1c4b988b344cd3f4859b1911d60a5e9d) (k 7 15 0xad4e4c14bc2352a26ecabac444beeaaac64325432972f444c1568559822c9a29925ea1a22ad3a8fa2b4992a51928456b44c11a275b283e8c153a2ead42856a151a192cb4bc66c45174a8669765f99260d0c95a7e99c452f0c16895a88adb395293d21499286ad10a56c65172a2a5cbd3b1d))))))
(br 155
(k 0 0 0x0)
(br 131
(br 154 (br 105 (k 5 13 0x16c45274c94bd2a9e89e9091758b15251432149d55962cd) (k 7 15 0x13f51d4f22a5fab258a7b3b4ac09e4ba7c559164993f172b25faced65659b9f88b1d48bb3525b7959276cd4beb65c4bbaad2f2ef3ba7ccc2da92d6d31d195b8da8c68ada8ca625c9212c4bf628a32fcb15a88da567310c5328c8366dcc609a2266953458a4ccd16689fca56b43)) (br 146 (k 6 10 0xd1aa299cfcd33144e4c91a662d04d5a58a320c9b31583ada771714659a66237414a5a6bd98ad1147a5a6721) (k 8 15 0xaeca519294aec8497a22a09459494b4bc8d98862a329d9094b56511486bad504ee3294a63172c6a1c84d125298cae8acd2562428c9f48ca6290a5f3326290d05aa568d55a933283214fd8b3d064c5e96baa7a3259a3258a19a62c5d62167176a8d15754f1622559212b5122ccd52c5c8bb14d5ac8a8936699165995168a86ad11658a86c5a083189ed122c34d3333b3e27c5e5e58cd550d1b316532d119324a99d8d3a09634ce2225e98a66bb266a0933a4a62c928297a62d3136c58b84ed316497662c5c8b2d488cce564bd3d1ab1151d419089695a2fa9238b24a4d0497b55a315)))
(br 150 (k 0 0 0x0) (br 137 (k 6 13 0x1495c4659675d49517484bda424962ecd2e31d0a31fc873469729c8b5eca0992aca53496892545529525666d8a5d06430f) (br 138 (k 7 13 0x4d5835051d2b6346ea659214eefed51b665dac91c94354b5a4a3a468c92c4a48951351d9a93532ad42a5355a9f42a512d59e8b12fc38a4e8bad54292853a9e99cac9f0c643956b31765fb6c9796a69c5d5b11) (br 139 (k 5 9 0x524b6aba46b5497ab4b1a5e99ab627f199ab3456d4f2cea29f9a691a4325) (br 140 (k 6 12 0x3553d1962cc772a4db5acd16acd4cd0b3689b71d4a49fa6a6d8519b6a71f49aa56979b7336a94528a52d746a94b4907d4f917354ad9b11) (br 141 (k 6 11 0x1213152917bb1a56a1cd45556d285aa46949254b9e5455ae460956659925ab567a568468b99a9a73d66c4525) (br 136 (k 8 15 0x2341c48d598bb26db6938b949549234a18c19987b50e7e4cd73a8cf66ab50c9564bf9595e52b3d5a8d936e4a2aa9ea4ab550c74649334f65634c5aa8b5128669d567e2cca34bc53a8693936db92ab4ae89b4d47f234c9304a99e8e2304649823c9f4614cc2467e60a9d2a5740f5524d8ff3d4748d508a927cb30c9a88f2db15248cfd5a18264b6c9f14eb34864ad5127b5996143a4a544acf4b99a853d24506a2b6a4ea1a53252669fa933d24a9ec745ccd5b650d33173352872590858d334fd47658dba1a5f3d47656cd) (k 7 10 0x35523514b0cd56b4e450d3d5493f5c459b05a24c53d9a84d6c2b5b5468ce5b71d26a62c846289a98a68dd49fdfdab2924648db636c939fa9236d494fc8ba0a52282a4d0d29598b5c8cb3167439a89ad0e4325))))))))))))))
(br 131
(br 93
(br 139
(k 7 15 0x1dc874ac43ccc43d8c33933129c5d8d4b5ec60d06b1a675b9f839cfc87bf93faf8b1cfe9e3f076958863193340d0620cce358ee20da35dd7b4ad4b398f6464a94d54619c18cae83057519ac41b16299ec51896771ce9e4f0c14266624c90b07332d6c1c0e7e2f73fcfa564ad934fd03af851866ad8a641ced5fbf9fc354c519d364ed63434a9418a6a592f4ac9598c3faa526254b14860626d66af)
(br 134 (k 6 11 0x96a4287d3c5698b4129ea5a7e41547506563666251e428ca64819514d4fd5ca2a6c98340d8b2510392a2ab185f43e56b513596a4a87a3309) (br 129 (k 6 12 0x56d4d4a5474ec4667e2c57f3324296a674f1aa7ed04669fa6aa64252a6a83835ae7e4fcbf53e6669d6755d3f958af26b3f2fe772525210e4dcfe4a4fe22133253f53ab1ad494a6292a3309) (br 84 (k 5 6 0x454fd18a7d22225e438aad48c95a8ac248c9fa90a2299) (br 89 (br 95 (k 3 7 0xb53f4912b499294b1) (br 87 (k 4 8 0x15a609094694a24d32d5364b9) (br 135 (k 4 6 0xa524c95a76a593b4a7468709d24e56a7a7697) (k 6 15 0x8d26412a4c93daa569254860a26a4dc95114ad6a1dc56b8e870eee393c3e4654317cfc34699c94929372b485199fe7c95e3ca8dfc92a3290dbd5f)))) (k 6 10 0x99c450f4542d4a527667252868a9a34d64a50c9b5a8874fe672b13da0a66929324ac9fd3c9fa57334952a0cecd29e1e66692a54c61334f27e95ccc9faf695c94da274a1294d935492a54ef21))))))
(br 138
(k 8 14 0x15a86adcbf234949524f484a5465c666a4ed4f8684e94b335064295a2eb110f27d6656858aa48cc85355ba2ed513a368ea6a9174cd094a8959e88ba56622dcb392824cb34cc6f1706d52a126156b245fa664147eada9ea0477909054ed2a52d1306a9eccc99cad5234d6b5049314a5896753d2f2fd5295cce6a1523b90e45b4d732ac3b896b58a91de9695a4c5bd9f55cce2e15649c5d2586b14275a6a89aa275521fc51926d32a55a25c44d2ea5284ad1136494a52c94da57f49abc44daa4094aab628a5434529569d2b44fa329314a94b656613aa08fe812144eb250d15664b1451a66a55fb4451e56b5a364d44f95f171526cb4546298d1436c6292a927c62b452b45e6622eabdbc54d1c574cc4491a4d9acd959854cacb315262b4626b5)
(br 108
(br 150 (k 6 12 0xbf2e4772c4578b92c52b21126999469f03f9a6c9569628299a12a5cabd8b170c52b4af3354a46a52d116e4ed1b519052c511b18b1444d169c344d93324d475692a4ea521ac938289351e1ab3) (k 8 15 0x4a494a328d2945b89b2de22255311056d1f59222319166d32bc9b22697a42b71a6c95282268b52c9b1eca381add6a28e9da82a51a28ba074d3245796f2962c945a85bca4c92358b3d28a878b13245bca6421a3298c9198892b4867a3242333f44d3381a5690c4440d495bca64a23519494c58bb342d45a97e8b27e562fcc524ab72c4b990892a2289a7a95a52d32d4b9252b7598d3235512d4cd15e5ab162f0516ab59a2264b5346562d6224fca2ab72b8ba3216e993464215356d479fa729dc142cd3b82d9434e7e95a8f1192846d349b526630d))
(br 98
(br 134 (k 7 13 0x1a6b18e681eac9a96282a2f97296ab8b195917494d19fa4ca0a562a2af21c8f26e2e9de0ca69624b51b4ae0a32ec1d4d039d8932a383a0de492a3258e360de9323c9b8bdbc95a729da629a90396a360ab9cd4d8392d1c95ac612b254b5261a32b4951b6992581d6c2e682a796b3d) (br 139 (k 7 11 0x1fc430b1818c656c97d4d4b899ac52896d5972469ec95a964092a59458ca55ba992b56c9525972930954a4fe3d98b267730ee6b4ad261dd0e4bd2b1bd16d327e34e5ea78ada4d5e25e33ccd1e3daac3baa622d1a40eb611e37a4d0334e4a1ecaf1fd2a9b) (br 129 (k 6 11 0x12557d214b51928a9c962bb925959251f4b52c4d19fa8624c9799ca425cb71ee4a87cec2c6529ca56998d153d332de4347) (br 104 (k 7 15 0xa52a4ad22690892bcab28c9525090a5688d3256a9709d928631ed1350daa4653b529394d5214652924228a537f12d265fd2924e5aaf1524e99252afc878a0ce479929138c8a5266d5908929644990c6697e90cd652ab) (k 8 14 0x575332d4318e6499a72543c2e4c94a64a28e735a89b274ad2fca515a528e6499a7252d51699cac22cb509334e6b2543d2b3f4642adaa2ac9b3a8792254a1c4a0a671332c64a3325408af2fcab16ea12c4b931844aaca108192a2638992a52c4b936844aaca1294b93b850cde399a74f29e8b25e94ccc5c993254ac845ca3265a26958fd4646ac847ea3294a04176ba34e7a4ecd4a54592129490cd452bf5193e8a0916a794f2fe672110f55d5194a6a7e94790a672b37858afd0f44d6aa9)))))
(br 88
(k 8 15 0x524c8a932d584b0a744a936a29f54d12a304fb3d1499693a9e8fa579095b89d65c64a11115251346d2b1a659c5e5aad2422cc8148682b59214a495545328bc149e84cd4739a07354a942b51360b74d4c23eccc8ca644a6329a937172d53e2433d16aa12b502cd13d3f859c5cb54f509cb917499174ad21c191b4449345ccb8fe49cb4a8cad21bc89ac6d4b45d21b79170fe49a7f2d486ca46d3b43d1116b2b45eb606f5b9033fcb4a94d4b1c442996b2b16ea7c868f0d)
(br 148
(br 73
(k 5 10 0x25e8ba32c10d15989ea7cb2abd2f60843cde9f93eb3659252548b4256e55b542cd3f4d58305)
(br 63
(k 5 10 0x28cd51214e8896694264982b72bc66a0abf0a0b553aa9)
(br 58
(k 5 11 0x192d52d50517e2656e5ab3466c64d10a125582549923f54326c71194a15a99a8c9a29d)
(br 53
(k 6 14 0x1325bad47eaaa96b245b9825fb34d11364f9825bb548284257e712649b234b75a8954b5922bcb76aa3226ab534da22dd9a9d)
(br 48 (k 5 10 0x6a9425fb34b52628cbf490c145b9561a8ba4c8b7465aa0fac1325fa829251f47ea456a9d) (br 43 (k 6 10 0x1664c956d517e68aaa9ea5e6aad50516a6096ecd1465f892a33034856e5585a9a26f2fd6627655b55529d) (br 38 (k 6 10 0x4d4d14b49eb54cd18266a4305166519831555d20505218ab2dd4d32c970beb62654153cd127f254268e2ccab2d4cd2fe669d) (br 33 (k 5 12 0x3267ad54147ead4519365a96ecd043cd56a4c992549a29685bc4d2f4847921daa2dd9a3060a9d) (br 153 (k 4 6 0x1354b490bf4599562acbf669fa44d6a9d) (br 163 (br 28 (k 3 4 0x92a84d116a7ea0a89) (k 7 15 0x274cb8b553cd144e34346baa7a4b3509e29a9f771aa92a5b0927a508b3928cd6885adb49953d4120b792845aa6b554c4d1425121b2121ba9e234951f47b0d844eda50af2aaad54f504994c4d127a96c2512250fa4c9a28485f9cd032ccd328d3a2f)) (k 6 10 0x3ea8cd30aba4af2b69422dcc94267a68a24698fd41512391aa66a0a40ca32cd3a13aa332cd3ad9051469d56f062f)))))))))))
(br 78
(br 163 (k 6 10 0x4b4959a659c950944d034346ab0655a9b211352da69b44b39293595825d3583264ab90890c95414262733) (br 168 (k 5 10 0x9f19f3e9fc5d134249fa9e97c95192829790d9aa0b3d) (br 173 (k 5 11 0x29aa9a5f254ad1345c27e562d2a0c95094bd2b9aa0654a1b3d) (br 178 (k 5 7 0x4d54d25b3b4152f2328da5ea088caad3b9a8b53362f33) (br 183 (k 5 9 0x485194950544d2f2425351b21d192ae6a8ba8333) (br 188 (k 4 4 0x505054bc9794d8ba8333) (br 193 (k 4 5 0x48519334a6c94a092582a5f3d) (k 7 15 0x12f0d59a992a6ab297a0a6b50492a82849fc55a1a44e0a93121a691949676a0a2e4fc534872ad3f350754fc8b3353f17cf85366b3f45d3b2f843cd53b13f173f8de534872651e2d6a6b66a99573524a8cced7e2c7214651345e5e2ad2f4644f63297cee9f33))))))))
(k 5 12 0xab2cc5b9529f91e97adead16e6899260ade3f966304de479831d54d4fb5492a32fd))))))))
(br 134
(br 98
(br 126 (k 6 12 0x12749415b5949915699071722e81dc493a37474ac3366e968aca429ea04bf8d95b4f657412b240d279092740e965fd34564873354b9ba7224e561268b107174964ef9) (br 101 (k 7 15 0x3f89ea3a7e678a6cfcbfa3ccf9189f91ed358c9f91e67c8e3629b23127631cd058792b54c4f89a9c9b8cf9592b899bd270cf1fc8f46d0f44d4e4e9053e53f13d0f5693554a2c9fa769ba1e8a867c6ea69388d13643ac64615a95c154151e26b508d3c9137c8d24897325) (br 91 (k 6 11 0x1531272764d3b4dc4dd177329aa0a4293a5a29d2d49eae51cbf92c4c53aae2c56a1b29c97305535531733592c0c929352c4c6494ea496762268d504a52c463a6c8c31ae65052529e2629e471b) (br 141 (br 66 (k 5 11 0x27a8714e4b97e5586360c435cc7348d9e815349ea268d0812554e20e2e2a56ab1) (br 86 (k 5 9 0x631d455a8f1334d23534579a6b1a465f88989a94898591e48982a346992eb1) (br 56 (k 3 4 0x7f33c2187348e6a8f) (k 7 15 0x1052c423d4a22d1a58d348296240dd4a3a829a90234d4a2945658ce452902469232fd539a8572515e5f99e204835cd2314ed31cd13478d429e7e5797e678d12d56b29d17478fc5290214acd9a8a582962490a79f95e5f99e1a73b49d574ad1e5308f5591aaca9aa097e52972549625d27e678b198cd31cd134796267)))) (k 7 15 0x15643a26f912a6792e469224e9365f91744d5622a695e489acaf95296a1dca89b32b5ca3c294f2468d344e822cad244d237c9b2246248ef595a49e90ed9464acad6a393115526f9504565492d66221d23050f28c8ee389a2a50a7369f2b1a6ab47ca6a42852902c4ab229cb5ad927a3a7b0528e82d343c8b2adadea3d049294f938a685a4694b518bbe48bac55b39)))))
(br 138
(k 7 14 0x694241d5528491234cd57119e5da1254d6427b1b6797e5ba048d97e0e24295ab73f52540d049ba4e898cf2fd138d9274adfa92a9429b234ed0f49d6e09b91ac6cf13653a8cad146b734e3612a56a9c2cd5b410519371b54552b525a9eadeada6ea5a270965ac417f4d3e55a4a93516a56ac5178da4ad924a24ab32fdf29a88117e8c99ea52b636d1)
(br 108
(br 141
(br 90 (br 137 (k 3 4 0x2569bc7511) (br 145 (k 4 5 0xcf65ca4e0c21d4e67cf547) (k 6 15 0x13685264ad1325696e438a92b629aac9bb198d7313751c4723468c9ca9678a9a8ecf5bc5e1f8ee2044b4451e2dccf5f83590f570c65b9ed3ea32629a95393a569b895d4e8e73))) (k 6 10 0x274468a782a22b92b48292726d1956b346999a4cac41fca926c3f4c893c151d26d359284ec75a2bf082de46523444a14ad4c93f1464cdbd4e264b92b64ab7))
(br 136 (br 137 (k 5 15 0x28aacaaaa896a69c9d174752148d2b17f2d24e8bce4a3a473d) (k 7 15 0xb9a8c948d4f4a94d55f4642346699ea72a659ad55d1a72553eae58d733d9394f492cd54f478aba9f3951f272b0bce4473235322fccf33296d3cfa2dc5592a5cb345f99aad92839967511553f5ac9ca8a422a4d34642b6ae158a6338f65bd467e93a5a53d25a28b551d4f9ec8c53d2749523a2a5649d512d52b9c8ad927b99674f4ae6a33ccd19a3f2a25319cb99ee7f17)) (br 146 (br 124 (k 4 7 0x1665f9135ba74bb2549396ead) (k 7 15 0x15a2690a5aadcd121ca32fd212d649aa24d9a65b89caa3274fd3b4dd2ba3c1410ab92549982d94a896e4da042dd275a868a659a132b726d2717e5134c989755a2f25fcfd474dd3b4ec742dccf2fd3a23d02428a3215a228d0348c9d6685ba465db3522292a3c15722052b35)) (k 7 14 0xa29323e94eaaaecd127a58ae4bf10e5f932b52466692710aa2ab3314b490a464690a56d353209d154cd215329aa9b2328e91c4d4e19a58c8cabc9d1320a9aa6289d856a4853745adc11ac1ad62e4b4d393a0617658b3493936b52353211a992e493b3427f038ea4eb55b84c963455548ead55b39))))
(br 103
(br 104 (k 5 9 0x2425fc6c26a91a34a51399aa82815a97ea316a2d57e43a4325) (br 102 (k 7 14 0x26451c5d0f4ac56c8b2d64eb19354b55b49e2e1770314c939589b28ca7254a528e9eaecb591c44918a3254ab2e4c625c9928ca7274a52ace20475a97ea348e4e2c5368cc6c9c8b54c8d24d5732526a7c84094b354c5254452724b035a8b95595346d035f93751d76fd) (br 88 (k 6 13 0x5049f5296aa30e611a734289b4c8a90c68f26c4da9c8c8ca44a7d471b0a9529324a891a56a912b275ac449eae64d89b4d446d1d3d91a2296a428c923485198785aa329ac8c6395a4ecb) (br 84 (k 5 11 0x46ccb023b7544a8e3628c4f9e91b5f8994a851c6c9ea7f2745dfa2369193d93a8d96b5) (br 82 (k 4 6 0x105254bb20a8513e8da745f88951a46b5) (k 7 15 0x20a8d1d49509557a14bb11151ab24aa0a28cbf4f55953444c7499938544896744d38a66da24f11af8a323a9cd653d0e692a0651c1451a7b4d4681973151511a8d24a8ce45448d51c4d5197f094f44467a4a97eb90a321c954f4bf8d8a388a266a2c6518eb3549493c4503147177ead428c95389124c92545dfa2fccb264fd1323dc6d729d))))))
(br 93
(br 139 (k 7 14 0xb1334b59cac23dd442e6a24da6b2529e56e7e57c448ca7254a9a495398795b1fafe495113fa8c306a993e9e57bf4535114e6a27e93f43d9a5493958de4136cd2c4a62d4f64e4a893c7f51dbc668af7e8fd4655a5496365) (br 135 (k 5 9 0x1531d4ac32e465264a959194e5255c865cad63512b765196a6a733d) (k 7 15 0x2e5354ee4a9ca9b3755c4d57288d3cb12d48ea234723a9693d8c85c91aad2d64b3f17e2fca7496aeb39594d53ba7a7e2bc7e97f5713f819267ba39474ed63659572bc7f4fccbad93f9ecac5496e5ad61444b3a6eb75353ba88de0a734eb8c449e37a4a9dd469e444b1578ad2dca332e7b23)))
(br 88
(br 163
(k 6 14 0x24e5fc444d5275fc6c93ab4a32d42d64e3fb3427ea7a7b4d149bfae75791a6e9aa428991348ca38d8652e4892b4bf2544ad3cb593adc194ad13f2b4c927b59352a6824ac9fc8d4e3796acb)
(br 173
(k 5 10 0x57d3f65cac55d3d95c450f2571329a888b3cf5374fe6b1b10553c954c8fa5ac9ca6ac317)
(br 178
(k 6 10 0x9d45c46d9a4aa6450636ad58453d4993a6b112469ba4f4d12d4d6d6aea8284b2c5149aa0ab92463aa6acd538a957d35a0a133d)
(br 183
(k 6 13 0x26aa0a1eb1973ab9679d8a334e6f1b40d130bcaaa4aa9e99a88fa2753f5ac9c5193a4e53546d9a5996a2e4b369c5d21)
(br 188
(k 7 15 0x16a84adca92ae9ba7e84a9ed301f4a96599a5c91ea7504b595a435f28a84c652708d335093a86697e5c92ead19a5ca8cb7529114a92711b66c5e0a24696a4eb0adc6692a82b2e8a254cb17c91a579711332e4695e0c9ba564329d6b51)
(br 193 (k 6 11 0x53c5aa8b414ed1345d1914a4fe37391328b96b270b565a372b2429da463793f55d5f4eed693891c469ea08bdc8d134e55f4ad275aa133d) (br 198 (k 6 9 0x15758484c6d3925655e3691c44264ad24eae26636b09351465ba9453ad67224f455553541482a9444ad62351) (br 203 (k 6 11 0x13929cb5ad49dd745fd1b669665a91b2bda71714b555179aa33091322ccb52fe225bd3c9d90f46d23538deb5a4e48d275a911a7a133d) (br 73 (k 5 8 0x15682d744a94eae8df5126a29505a8d0496c242659b17) (br 83 (br 208 (k 5 9 0xb72a55f25688cd5190a346d9a5996a6991b5b9614659751) (br 213 (k 5 9 0x4da36cd2ccb534c91adcb0a32cb2568da26536473d) (k 7 15 0x2a71b40d1315a47cac8dac288a9b230ad23ca346d9a5996a6992346d6e48d2d4ad1965d441fd9a549665a9a6534994156e4256b5050565f4c4e51b669665a9a653d6e50597c92260ccdb95a4640d1348d2ba8efc57a9ebdabe4466a48e322228db34b32d4d32328dadc8cb2ea3b5))) (k 6 10 0x2646f45d09246a0a133d20ab588db34b334e2e20a99a79374d539848b72fccb5f56a5c54f2d47cc267bab)))))))))))
(br 73 (k 5 12 0xaf6d9fa4f95251ae4b32dccb088a9a9c9faa7505095ccf49ea4ad1) (br 158 (k 7 15 0x1234093ab72fc48c9d5ba2426b1146a723e4973d93e5b94611a51b6cab27d5a2a56a7e8cb414852b4b714e8496a65a34f91f2fd4eae412b11565413e55a4e9113e49d5c8a744902cd09a9d46914e810a75a9128d8d8b3334f951e72d1) (k 6 15 0x28d1309f8d95a29a6e9fa0691a9e445253f51b95ae45cacccb17227d3f53d6e2b48940d2b3f9fa9aabe55b345191b2b4a3a88af3fabe54a6ad1)))))))))
(br 137
(br 98
(br 130 (k 7 13 0x15f250f68da9cb5086bb8b23797e8b06ed18d6699254aa0432c5914a435dd16378cb3e9154ad4e1162c8de3e9632fae93d347275754b92be45396a5f8a75b8b5568a9a4f3d4acbf929256ac0c9ba5696ab69885595ead4ae5e2b64a544d3609ab17) (k 8 15 0xc9294b524a9cd052912b9888da9cb527a6aa375d94a32a9aa42ee58a97294c51595a548da9a27a8aa04a9a0a4b2110691a52529295382b51b35b24a54a52e5052955b4458a5234529a088d344b998a3290894b0432a3295b2ca0a66b7a293351cc132c2c82e218d16b541428df2f2ba43d5f2bd4ea09a3532ba6894ea0a437b28299cae7a4cca0a66504d14cd5b2f16b45adca094e998a9abad6cb8a93308fb789d3065e52d5ead2662bd2f5694cb7aeea38af5bd2fa9927bdcf4529a62b4a54b94e55b4451d5e65a5f2b24e97a8ebf92be52d1254ce9aafab226653add250d11a34b494b157b54979494d55cad4e4c11395ad2b57b568e16b354631aea6af5fe2f03))
(br 138
(br 130 (k 4 6 0x46a4e69cacf91aa5995a5f94adb) (k 6 15 0x1230b15b97e64b6c13aa934d9294b449185ed71978fe91962b72ccc96d854b2656908a92d4b368c3c2b494ac56ea6a4a69856cbc3a90f251254255b4d648b32b5a22a456ac596f9))
(br 108
(br 130 (k 5 10 0x24f5324e2dcb92ccbf9285fc963b031a72b16e5f99af9125525395c9a717) (k 7 15 0x22e40cb236a926883cc9df2ad22e7ca535d1a69521e94a748889929529324b792aaacd1272de4ab506312b256235f4a4ab6696b3d0b36899224a3aab456a148d19268a9498af29e9a2cd7c8a1a8e57c8b99adc8c9674cd6f2517f39818bf4ac8d2d48cb342fd5a66be52188c743362e59a432d))
(br 88
(br 130 (k 5 9 0x49c57ca79ea4e17e60cf65303054e7b092665e93be49392f56da694cac6692a5a98317) (br 150 (k 5 13 0x4641735f2fd2f545195553d88a12ad10356a94c2aba95a2e90893a7e06cd) (br 90 (k 2 3 0x8942495) (br 158 (br 132 (k 0 0 0x0) (k 5 15 0x6da9cd55ac66a141034852bafb356f2fe2297ccc94973412ca8d254a0a7488a1e29df2ad)) (k 5 10 0x56945a48fa5157311484a2a67190a1c668b295544250faa942a695a2da4eca56553632d5)))))
(br 148
(br 90 (k 6 10 0x3447d9ea35432a46dadc20688cf5aa2869cc0d174ae3a1119ec0cdb575494ae0a890d12251a9390354d4927d6e9d) (br 130 (k 6 10 0xb327459b2c34d3a2067cc251a388a708d34e7b0952d2a28665a74939292b98b045b9565f8a74e47d7ca56cd) (k 7 15 0x87c952f1ed1b09f43ccb92aaa4ab04c908cc0d175194e13a53a92db1428ca4b034856e5590950cb75788ca5693c3c4f5bc5b87e51a7c6f2bd6650cb31670f40cab2bda249cb750c896490f42596d5103519a64f9124654352cd35383551331524a0cf46ac65255b892add921fd115f956cd)))
(br 153
(br 83 (k 6 10 0x34db360c8e9ab4728f9707334eaf772227c93255d9d1723251e4a9e8c1344b38e96a6adbc2e4b51732b2cd174862228665982cd0c18eab48ea95f35f) (br 68 (k 5 10 0x9304ec0d8268c74a513e3f91e8cade88a12d516ea197e7cb34b5) (br 63 (k 3 6 0x2e60693afadcbf) (k 6 15 0xd1334669962135f5ba7ca50ab32cb7426be54a3c669961529f32d1f6f08b7c9b668a2f2f1bc06761c972f8b719c97478de5fadeb3c754745e06159c2c74a5575655344f91e97c95f29d))))
(br 158 (br 73 (k 5 12 0xb9464b71a26aaa48ea062dcab335f296a120db08f92a5e7d1be4e2cd6eb92b446b560a9d) (br 68 (k 5 11 0x9687d1be0a43d048b2acd12d482c248295652d21426be416de578b748e1ea7) (br 63 (k 5 7 0x1aac1344af2e4afa1ecd0c1495f28483eae4ad3560a9d) (k 8 15 0x2a4d323ab7abe438d38296a430b7599565195f414ab0d8b734ca921d6c495f22572757d43234d38295684d1c69952355052aeae51c8fb7a6e484f9415091b68faf8a92be45aa6b748e1e1726aa355ea71254651d879f22e4c182a1211f5f2df0f2bd4e5711a426be0f63991665adcd32360a2d556438cd13eb72471920a57b4d4e611725b90e21e32699031f35f2134d0f95b91a69c14874e9ac8c921475f2968a0ae5491e4f9828b52b4a94661216f5711e90dbd370d34fd7caf43d4e75)))) (k 6 11 0x24a90adca934c4856e4f0d598a3a8d8a995a424148ed46739f0b340cde4c4d32a5214fdbc5ca864695269abc23af95266295a435f))))))))
(br 140
(br 132
(k 6 15 0x998a1c0d374be7ac114591a5e87a3640ede4752345d2f9988e91a4eaecb332ccf11a652c4d1a8b54b912f6a9594bcbf99962474b19eab448d2f6a9b6568ad6896715)
(br 126
(br 98 (k 7 13 0x3552b14a9e99b030d1936a597854da1b2a66a59099b1725e81896a77655442ecce2f592569794e2caa8a962f4d0cd564bf33c813560697a36159a9a672f3362e356572929e929539989ba7ea2a775112f2391e448bb33127ac9335554d63e43654a62e24c6b2945bc84cd2fe06454a7495294ce56f9) (br 92 (k 5 11 0x1032cc45d4a4699a5fa5e274cd4bdf2334bf88ccc6697e3364297b3d3d) (k 8 15 0xa4a6f3353ca722e99a5e36d2122b2f95aec9095246d5ecf256cb1374b53149533376c5cbc5fa5f2b5d85650f3328d4e49d3b4dc8197f334bc4b54654d3397c5d1b6783e9d43ec954508924db651ab2d525e8d0acd24a96ae348da565fdde524dd334bd1b155495594c60697e35779eb045d9124e94e9eab416b23c8d8ba36a732c8da7697adcab9997e1aa892acbf9492b4dc2aac7334bc57d2fa8a67175d851b04a529cab1f290aed9ecd)))
(br 136
(br 106 (k 7 14 0x1524b9565b96665a5e448cd2b52d58ccc53a2e9292345d4f4be66b79254cecabb24a4594e99a5e5e63614f635e6473d0fa1b4656691a3354254ca42bca129c9aa7d176095665976266a4c0d6247552cf) (k 8 15 0x60b3ca7364589b2a285fb664a5945fa5f25516661b3255551b9eab5350bb5692b294a9235b31d14d524f952a8a1d44c94b512acb914a9ab06b15e59e103928773e54aa2d45760e32d524851b6a799e27ea791c6181a4e525678bd143e89a3094a2e47d58cd45457981a6a6d8934fc966629ccf2c492a6b3350c4967ebb945a78a6ac5b67cc8d2f29e9294e6dc3c5391667c6e7a2b4a50da31c0c81a664fe4e8d8b98ba569aa7c27e97a7a99c95455691a5ba2db24f5710bf8193e8b9b7254b440ebaa4d143e9175898226cd652cd))
(br 124
(br 102 (k 7 15 0x12f455345890f4dd2353cf437a5e91a2e9eaec2b4b732e9aaeaaa2b53749d234bccb9eb148e935475234ad27266ae2469ba4f57b595aa18b0cfd9f55d2b6592797ccc274b127d824c9454d546cf135315436094d5b9963165f29) (br 142 (k 5 9 0x2cc4f53392a6a1750ac12a429cbb60ab429d82a5) (br 138 (k 5 8 0x12f32c2b5339790f6596e48e4ac518a5997e5195ad1) (k 7 15 0x15d34421d2f2fcab2944e95eb90ab9eaca852ca9497e7b928870fa36a9a46ac4bf4bd251724964697a1e93cf58221e9ba6691a9c93a5e91c956e0a7cce7a92c8d2b65b144be6629aa19f5594c453e7ea1a6eb2a9aaba7699a5e93c967aad1334f55b2d))))
(br 138 (k 4 8 0x2bf354ad6b495272d72f2d62cda33b) (br 129 (br 106 (br 148 (k 4 6 0x1371466db449faa7174cc5167a669b725) (k 7 15 0x8ea6440c5c66c94545461f48924c97264a35d942549211f55ecf2a2b2a5a9aac44b47d90962c509bafeb5c8d3b1848ba789bc8c3071b3b4d64a314b31fc9315e51952cf68cf42bf6b4e43e9a357b6a8626b6b4e55750e9233d3b5955348d3592a6f33)) (br 86 (k 5 9 0x6ca5a62a66a52049914d66a7a96ac4669a2125528bacd28cbf6c88526e7b1d) (k 7 15 0x5cb3d332ba91a9ad92666ccd413b254e57e19ebf4d4a3564c6a6b3d1516794eb2a6637a6aa52344ea15822fc4594eb7295b31d17e5c93549d3b474aba87335e496aab5114d58a3b3d1a2aa9439aca5822954329a94a9c9929a8b5b8a52529aaec4694a4c8e2b72669e88d94a6a52b04b992b3448d4a334bf9aa5214ecd4f4bf14eb1608cd4f539484f642853a673524a9994f292c56ec5))) (k 7 15 0x1351212c62e4bcbb2accb2bcb19a845e4a4e912bb29cb1a896d24a9d159a7a4a8bd36520a99aa9d2519e5395659b467ad51aaad0a6c948bcd65e574d19e93d1f49d3554d296420faa945d62c5051b3cb33662e15e569666cb468627e9aaeed71d2524f52968897a3692ca5b6cd)))))))
(br 146
(br 135
(br 138 (k 6 11 0x22ea4a4268a8c8b9b6932cc59dec8ba9268dac949672b1458b89b1aa94b15a20d69b1fcbb6d96f23) (br 108 (k 7 13 0xa55dd23325290b94291f3517262c8424d5348cad62a4e9ac5c26d5a6284bab44bad592678ad265761b573031431cd034790a4c8a556972d111b4bea6418cf81a2c3450a4c94349cd156acc29a4093294b344db2eb0c145c95b3d4860646d034bd1613a5cc14a52b566b7) (br 103 (k 7 12 0x4db24b94a42aceeb093717246196932532350d2b2b2ca9ec8414c7726e2e9088dd4e568b0652548b14ec25455b50e56525392e67a50cef031464d4a526d5e5584ea3451cd54349d6a07127546428ee57ad49b649724a4853058ad1) (br 98 (k 7 15 0x10514e5795791aa729129919925c8e649906a1cd41dc93a9866218c64a893c1906254cd4a6471706326ea6399390e6c94d686294948e6a72bc9b91b449596eb585be5e5324cb7a98e641a2c27365829176a949a6a465966a6488f354c91534da7ab794c0c8da7b21) (br 148 (k 6 11 0x334b529c9d344609965a99268d446499a19ac4a3576631966499a5d9fc659a264a6c65cd6b788dd4d4e324ea3f92b304cd5d927351264142559a509929b4f4a5e5e060cda6a75b632566b7) (k 8 15 0x414ab11b8326a64dbc5c9935b0d1469aa558b34856e4da9c81b068290e2049b2dd4e6b1728ea12354b9539d4a6a0a438d12e54e7f20659a569a93654d034ea46932da5b9675ad2fa18991e46dc2539272c15244a8b384a72a4ad44692a4e95ab9a884c8719ca125a94d505721ed2b32cff5116690d0cada0690adf0626cb750c26569425396a8b35256a5cd46f214b4bea24dc5ca9cd521b78b4a92c129ab516ea1d6eca1a53916656c24599e4a14842b51a55ae67abb))))))
(br 132
(br 141 (k 6 10 0x344ad16a568db82cf42d4d59a9a25f8d56dccc9a9926a8d56885ba75b6414ff291a294c546897e4d89ead4872fe6a6aa0acf) (k 7 15 0x1431fc932de4d55b9faa2a7aed371432d4c934468b567e344c93566f291426886b2ed6a50d5a52dab3305f9ab359f8fea8b3c34da2a49299aa067c85aa9c9d28ebb4546a96b294a8d12e4f2065cd59eb5454ad2ed0e454cf253033e459d9e94cd5462ed032b515ba85a9a2649823fca453ccc4fdaa5096a5caec5d96f156dc8c6d9f2688649f269b462a67cbcab))
(br 129
(br 98
(br 144 (k 5 10 0x14f59cb79d8d563d358ba4f651925baf2d90b79da6b3314f3566b3d) (k 7 15 0x8f2b42b49b1fe7e47a5693a4c24d359fa86939274792952d277eb3c4a55e5d95ad5346b5a529ab162d539ad89b2fd3d4d52962e6e1ec9b4de9618c31ecd8f5ae862fc49a6d359388f22caf4fcbf9dadc54d4dadaa26ca949d99e26e524fd5753ccfa592b29b674dc6ad3e7a2952966c8c2925cd944dd6c4dd5349d319ca93513660a26e9dc16ce16a9b29c536ec9b9ed6ba589b4a48d33d9b17))
(br 148 (br 139 (k 4 7 0x546966d8a78519a5da6cd1) (k 7 15 0x31a7699d6d531ed431365baa233d3fa194352d2b17f3b828a8cad8354d434ce2291d5c16e88e0d5350dcf68e7e4fe962dcfd2ed3f9d8b6cfe477f1a252d834cd3b5f9bb68d43614a1afcd14ae7f7728682aa22dc31aa7431ee7e998a1cfd3388dbc26d3d4ac5bafe0b37)) (br 108 (k 7 15 0xcf4fc2e9024fc798899215ac9204a12e49527505a89c491a7ea19a21658d5846f5d8ad5f9515c9fc5467e23c5fd4c7ba1a6e544b591a6cbead64a99a888bf3455a15b1d45d216494a12a56afcc95989f444ad295724fd6b2704ea6671134591956a538b5649665d89ec14755c94b351329ea7623a168aa9d6556d244992e60a2429920ab96689d194592856a194b952850e22a0a7691a92cd4f445afd5ab7) (br 103 (br 147 (k 5 8 0x146415315094952b043f4a55fb244459a12a9d27e0a52ae41d53d4593a26a428a56160a7eb5) (k 7 15 0x274a09393263a2e6221c5aa828c751172669922e5765f9fc5f97651aa2ada662d4cd354c62951d468a525ca32bcbb354ff4329699a869daa6adad656d335ad3b48f0e4af1e59551bb8a1d5d514cede246b93e5393567e5255b2725cd45658bcd45c94a2e58266a964fe3a26ab93364213ac6aa2b285f4f14c5d96a771355c96a64d862efd)) (br 93 (k 7 15 0x1c5372cd4f1825c96a75274a493f2237f53daa4fcbf26b4f669735129e5fe5c908b941521578a8dfd9f3f93753d7f8d1514ee9eaba465fa5629e9c973515b67f832fe8baae4dd7ecf9519fde4aba7ea791d4d57b69c9ad3ea36f1434d67e3795e4dd7ea7899525392e6a3651827e93a569425e59a5a888a34935ccf45b5434d67e4d4fd50e9e3f53b4d57f33) (k 6 12 0x11eabb5e9f13e5bcfc971f25e4a6aa2c93e63a11e9f2de4620b4910547582f909f1fcfd50c9ba76a1adc1152bb89f28d82a42b99ea749a93eb7a9e91a423042cc9f82ae4d13367aa7))))))
(br 130
(br 139 (k 7 11 0x2db5325e3fa7f5b059484955c95e5d8d1a8e6a0caa78ee95acda6d90b5d94d924c63a98ad92fa9a5693c190615b65365a6c505d994a99dd2b26d262cb5346d2b299533986526cb55184d8ef8328d06cf) (br 141 (k 6 13 0x1532526cb4c56c304b951e5ea6419555a571526861726ca55a645cd4a3aae93a8627caf69cac34db2659726a8d3628a367c8428c83538c13347f4fe52db) (br 151 (k 5 8 0x2b69e8b9678c56cbe46c8b952d9f211471275ba589dd4c949b2d3aba7e4594734e432b) (br 149 (k 6 13 0xd919f474a4a3acf8368d3f2521b2cf2bd4f4a4ce9e98f2fccfab997531474a4d97c9294a93d6dd0c9faf25793e2e67a2be526cb4c338d9a1996b3) (br 98 (k 4 8 0x31eb89dd7b22c305f3530d37ccfd35) (k 6 15 0xb35e47914334cb35cb2a8e8b92fcab2ccd23c9022cd4256be53509f16e5a93288cfd662cc959a8b72fe4214ab70b723d3abf7cb642a6bf9089f28c9b2fcab365f2cf))))))
(br 126 (k 7 13 0x32cbf2ccb533652538af5dcac33d3e27e5227d4e6293350cd3254a731656193331932929db71b19262c8424d53978fe578a7a56a9a36c12d4c994843d9529256a9a4c630b949e0c4d8ee83252d3629835ac2ac9f3b936a7ac3532428316a64ac2324a64da8d9f1717e5b9662c89dcad1b1a694993176289989f46da659b255a45d274cd2b2cd6b15) (br 141 (k 0 0 0x0) (br 136 (br 147 (k 6 11 0x908ea9f2b4db6bd2f1f24f966908f927c855f92a4acab4d52145d9a2cd3f5ab64558953e5725a9aacf0db569426a96b15) (k 7 15 0x29c9ed1c934a4cf14f4f57694a2adb22af9286698d94a4bb33c65ace6795e5fd1ca19674fa88ab9675127aa8a534334e7e9095134e2b2b29e53ccf2fe6a3f88ad5ccb51d4f4694f1fccfa1859d0e7e4fda627b5134ca7a7edb3e646b7ccc5ba86699b667848d554a91751235530bb4a9f290d0d3534e572f059d3d3f48d2b2eab3a5f53a88a9a47454ad41b68cd69a6b17)) (k 7 14 0xb32ec9b14e154815758228a9ca4d2347b1456c6348d8aad0a32ccb72bd921162996e28d23b6b255a0a32cd7f2734da22bcd34cc568c6a590e9da532316e56c9c45891abca74295b172fd8b1508bb14c98ac8467a531d))))))))
(br 155
(br 129
(br 132 (k 4 8 0x5453327a4f5392c60a969ab291ab23) (br 145 (k 4 5 0x1214f4a6cd424f3d94a6ad5) (br 171 (k 0 0 0x0) (k 7 15 0x182ad254a12e449b7e3f54ec507f57d3fa887f4fefe13d46bb062d460a98dbc64ca76299328d775b27f333644b58a505359ea6628e53b153d283337e853a8268d1d33a18a2d1cd94cc7edb53d9cc844d5436a8c5325fa18afd9c89ab5539146a9ae662bf62e82ca451dfab0a732b27a6c8fd4f66727))))
(br 132
(k 7 11 0xa38d39e93d3199e4c5173526b3f22a9994e4cd9ed1146978b51a298b5579678a6cd46ac16a252d052c52f1a71b1a2c98c9b990659b562a25ed1285319491535667170d18a84bdaad12ce58ab3174fe9a4566a4ce3b23)
(br 130
(k 7 15 0x14736439a9e59c5459c745993529aa98c6c5608cf25aa98c6c509318d8a59c55fa2a6bb262cf2e44acc6a9906c5366724555b264b1aa6299676b544518c6598df8f36dab1750c4552639aa61312e5264ed4a316d69ad8c24c8362e4cadacab5d4e2e8ea872f19e6c8db8aaa653d4190c9c0e7354752a95a425ad2113641ab7172b32bb1860962569731748546283214fe86455b71b)
(br 126 (br 141 (br 109 (k 4 5 0x5bd4750d3315e5b906a7) (k 6 15 0x6294e5cc845c98a99c5c07db1a7f3d475214c4b967a668a959534d52958a28c9953aa4ac8cf4563a0a951972b98e6a1b3ca74566a95)) (br 147 (k 3 4 0x1926296b15) (br 142 (k 4 8 0x9993395d552f061236668aa8e97ab531) (br 161 (k 0 0 0x0) (br 144 (k 5 15 0xc9049ac2a7d8cd35cd3b54d33628bb6696631592264c94d57317) (k 7 14 0x4f4955546ab149eb24ad19e2558a1aa64af258d6bb7b14b918a5cb3c4799f339c8ac99a97b1579a08b52b4a1254a5a5ec58a82562a678fb492e66a17f44d8d852c69b5cd3354d2b2842599e64ea6bfb165317)))))) (k 5 9 0x5354515126d5a97b346095ac512334ccf2fe5e4bd465b899cad9715)))))
(br 158
(br 149
(br 104
(k 5 11 0x12f18a668d54e4cd0e71b4be527ca424be2b0f05a94ec13563a9c93f91a4303)
(br 153
(br 141 (k 4 6 0x88d5cbf6bccf0fd34e233f) (br 138 (k 3 6 0x47aaf113545fbf4cb) (br 142 (k 5 10 0x55d4d50c36551636be6797e56eae32e7f11222f9) (k 6 15 0x13565959a180f92ea73651e23c5e4d47e255353f8952b4d52d40713c9ab2d3e5346a87a6cd7eae3f57e335576795f33d4d50ccb9fc4527))))
(br 160 (k 7 13 0x8b6299a534db82a5290c3c50e1e97a4f1b4740a9304bb2e58acb3348299aad87be4449528ea0a46d515a9514b55a2b4a92d5731115f56d676ec7b51e2256d496a927a68cf51ca7a1c0c51d2f29e3629e22fd) (br 90 (k 7 14 0x1354bc4bec659aa7292a659a865485cd746070f51167959ac446da5227ca988c8d2713554d438894398c6cbcc748d8afc46c6447061972f51e4632d67151364698a93927c189f3189a93e6d98ec6222aea568650ccb27d670522259d5f49d1e23b5f59d27d38ad446ae51d5da1c0c4e98a538a1a9cbb88a4e58c65ace2afd) (br 188 (k 6 14 0xfd1ab114546297e6cc142a61e679153f6be9fa8e46d1d455033f47a13669c44fd4546a966a6c3eea2a4cd2c4c11fab9d49b2a70cf538d54557787a5e6f11bb690f41596a4887a2acb23d1b53a2d27) (br 69 (k 5 10 0x87b2da723d1b0a7364cf88a428a8d98288f29caf2b4b387a075d) (br 202 (k 6 12 0x354fd21ecb46c35622908d38da2a7e96354cd336cb3828d39ec8f55e06315153f50540ca6255492e47ea36a730d7446d57ae8cf2fe8e97a4e6f) (br 55 (k 5 11 0x60a228d9aa8ac3c9f5dc8dd1ca397e67957bb8d5275153161e97d7527) (k 7 15 0x34c88a0691cfc9f9fc8f2bc4b55162c2b9b36388a3a8ad7c4aa06408c554839aa5aa59c3c37ed54b4ad8891b7ea2a3f4d5314d98286ca93112372913a6cc170e25a6695a67c45152228dc1503236658f656c3d4e3f51519a56a2b1118a5f9b30519e306bea71b9354b5113f5152726cc146a98a8aa0a7ea0656a9c8a4448dbf515414d92066d966a7299054442ccad87a9cc35d)))))))))
(k 7 15 0xcfa1a7f1d4b5294244d4d15068630741a5a763053f32cd5536525351d909575862b0f4ccb3ab6cb93fa1a772f26a81a429fc9cb3a7e909b627e9aca53326acf315217ea2a33d152b6131b0d1b3a426d856d3539819f323))
(br 161
(br 149 (br 135 (k 2 3 0x9cd4535) (k 7 15 0xbb4cd2912d1fa4be3a96a9b515d9355899e162ad4d47ea6ab9526662ab1d4d5b25355594c4499a8e6c99e33d4e33494aa2bf5656788a4e51c5397e5999f330c5afca6430331e9f98f7ec6c476bea797e979b2157c7a5e90d1d3f5d88dd1d8a15e5dd1d9e53d4116aa0d24c54c65305)) (br 132 (k 3 6 0x1351ab4d574ad4152d) (k 7 15 0x1355953baba8e304af5aa7e4fd5b1d49c19a90b6468a42cf8e921535aa62a8a182b2b3cd99ac3c2149551535878ad62be416b034fd2933e3a97a4e90c14998cf4ce3a94a4e97bf48e9653666a4d52136dfb1b)))
(br 164
(br 149 (k 8 15 0x10f40d0522aaaa0b1130488a0ad50afa7bf445d5f49d217e91782a06455034e55149d4f4ce223051187a3c2fe2a9499e6c94f33cd922281d44a8d1d2743f267b0aec554d4d453cd39a9aaaeb36221a95b5b64a4bb669334557f1149dfa19a5897eacc46064a54734cb1c560a2a3114e44a66ac187d5c454b52b54d33466cd62221d154854b7e8a7aaf1528f218285a8f71532491b3c59d6d5187b2c7ea0a698d388869c14fd90a1e91cbc6695aae8cd4a69a1825f95e3fca48bb144c67e8b95ea77e93356c8bd8cd38a83f68e8ba5f5322ed311731d8e0a2f36354d5b5461f1b) (br 126 (k 4 10 0x4ed525054d6da6b1b18b2f484f941503) (k 6 15 0x22f4504ed5753ccb94c3d9a43e9b354b4a692a56a5a8bbe50921e96c548aa5e2b5158bc144b58a51d3f4cd2f84a428da528aa4ed5)))
(br 167
(br 152 (k 6 14 0x255214d59f1729d290c956d8a4d505a895d53505949b30f15a82a5b154cc9aa5a33d2982be4a6a8e94a7e4a65e56a5a828569a72f8aa66534ad4161f090bb315824152d9cc0c28e9acae2a9fa06fd) (br 104 (k 3 5 0x6a95a60c3d03) (br 98 (k 5 10 0x2a4bb2c59656c5490bf4698e6a9c14534ad3064639a72a9c3d03) (k 6 15 0x1aa7e96a6cc5545545391fa8aa6645533d18d35399655c8ac4469cbcfd4ad542db2d2d4d545555889157ea4629cd956e2e2ab11818cd87a0aad22290903968d9828a3a42bb7e87ec4666b9))))
(br 170
(br 149 (br 129 (k 5 9 0x1270a756d3429d8361151aba9ab0b5423d4efd2526caa30f28e6ca531128f21) (br 153 (k 4 8 0x2be8ba428da2a4557e475215867efd) (k 7 15 0x3546aca4cd0956299e6cc1494cd453652a3c8424f05a98a898ec669c6d2d1b31d2529aa0b171968dc54253054d55187a3a4a62e32e2af91aa82a2a544d94555a365292a65aae659d1c2ce3ab1a5a82cfd2a5344ac14ad4b5731132669a364bd1141517485475d98a2d49f3262afd))) (br 141 (k 4 7 0x4a494b144859e62bf462c5d1519e56a2b09) (k 7 15 0x1b294a7e4fd298bc3d210cf8ba4294c1494c251551c18a5be0c60e4c679b29ad8e1e8a88ac5d4182cbd333f462a9a27eb6aa24dc75454d50531509aba721475bd3f99a76284ada8c75fb0315b87a0a7ea2b27)))
(br 152
(br 126 (br 129 (k 5 12 0x5fa572ac2a0a9a90a549332ed5a4cc99b3cbb5ac7527) (k 6 15 0x4994e4a5666995f4fcbf99c742cc7351d6a99c542e6ad9373f54cabcad354bc7f94851cd521679354ae2a4ad2162c6c316364d4ad315334862b27)) (br 129 (br 156 (k 4 5 0x2d54541445cb782a42c5) (k 6 15 0x4cca8a8a87a46d949c82b149d93b2ed6751d3f4cd618ea5a9390f2be4684a42b71768291d669275a98aae9614766a968cd344b52b454b169ac1)) (br 132 (k 6 10 0x7532497a346d16d9a836cd6ba45d3526649b469ad5129546ba95266a3ab45065e2b5418dc548acb48ba52a5a8e8a8cf51d154a65f05) (br 124 (k 5 11 0x9999e8523b652555d515354b4504d1a2a2e56a6ac52824c94e09b56b162f05) (k 8 15 0x69a2a93cad2115b20c95a8ada9a85790e5a94ec1136b0ab4d5628a8a4e9ab04a3272d567a2b1711d595aa4a9514ad3f5aa8a2764dc5d2b4860a2e5059a99a2ba65a373553445cd19aa9acd19a8bc7505948544d55952946cd54d0a318d6a91c748e96a5cc14908eecd679235052952c54a974d484cd05ca354da88c9b28cd5354b94cd43562e4aa430562839a465ba5f356c8167172d4a7468a9284b58eb541348329daaa32568b8a324e5ead26a90adc538a795a8290b2e2b0f)))))
(br 104
(k 5 8 0x4b44bd5a5fc5419b299aa424bcad8ac3c3063a475aa23ad594a7287a4303)
(br 98 (k 7 12 0x25e9dc5497c5cb692949cd956d15458a72d52a1269ad6cd34562f050cb4be2a91897c55054e62ef90a5a5f453356d94929908a0d6c73484beadb29828b6ca5619a85ab2ca2ab48bcbe2b0f0d587a4e7ea4303) (br 92 (k 6 12 0x10aae92a2fd4a51d519ac449aa7290a8b0343cb525e8d94e51d355d84be2e53a4c4358c5340d9e445474e52f6cc148d91146d179991140d0548576fd) (br 86 (br 188 (k 6 12 0xb14ccd94545da8e8d8f9589b28ad6c43d9a56d7669982a72227ca5e82a1e8ab2c4e51d534d545541888a6c4523819f244539878b14560b6d) (br 194 (br 138 (k 2 2 0x54545) (k 5 15 0x52aba3a92a5ac45453542fd3f999b31d46d1725af943c8ebf42ee825aa2f05)) (br 200 (k 5 10 0x8baa2bb3642ecc98b8c24594e5856b152a2af96aaed1c8aabe5fa7f33) (k 8 15 0x115176a3a363e5626c8d38ad6c4fe66589b282a8e8aab6a72a28a93f99b2c545764151ba39b245ca72d62a22b112fd034fe676d2a24e9b2589172d55d8a9034fe6613a58d1cd92bb1522e9fccec21fb5d27f33266cb50f348d976aba5e3651517e9fcccbe365154cf4616b154cc9a4cd15364e243cfd41515539474547cccd97c1222879f27ea0a4cc9d454d93891141482d052d4e5122231d45ca3a9af943cfd51487a8a7ec55394b4a3a2b05b0ed44748ba5f055d9b245cb529e2a16a6ac4517455033e6679d)))) (k 5 11 0x1aa7ea368ba0a7cc746cc54a8ab2a9a7e58a9b111aa669b3212a339))))))))))))))))))
  · exact (br 86
(br 88
(br 97
(k 6 9 0xf946c2f9fc8550ca705729e1e2f9494e42ea47193e4fe42b2c9b8834de56244a16594ecd0fe2fa465594ed3)
(br 139 (k 5 9 0x126a70beb78a74ad133fa7e126acce5618fb4c0bb39ac9fa44d4a91b1ce1) (br 83 (k 6 14 0x8344cd32f26d0da3c96465a9a20acd514a5124db4919a69ce41453ab4ccd919c31940c1e47f12451164651d4856694a70be4438ea828ab48d0569a04bd) (br 69 (br 167 (k 4 7 0x8f639a7392dc418bfbfa925bd84fd) (br 160 (k 5 9 0x7e2cbf5616254d2c2a6d24216c2d491f46d2d2cce44b67270a3689) (br 188 (k 5 9 0xfe4797f2740d0f16e5f9271b07f17d964da1e47c8d2b) (br 195 (k 4 4 0x5ad4d16e65c6c43a16fd) (k 8 15 0x174891a66d1d4a6a3629119659fa9ca366129a7e94da4b125653b46d4d4ae724488fc8e32665157cd74958b32ad1e26c8fb78ac99b395163e3f4e15fa1fcd12747d236399a47c7f44d2343d96698fd5258929a95ce519224f9aeefc2acbd3868ea68bf2d68d9c31f23e1629a87b2cb723cfd46e4682ec465a769ba2691a3644d3746cfe2acb38f89e4797e8791f2933b292c4a3244c8cf9aee8c0cbb08b339224f94664e32e3e2acbf8da5795))))) (k 2 3 0x529e459)))))
(br 130
(br 149 (k 5 11 0x9ca36c3204bb0fe9fb4ce131c87b2c92d1c6596a6388116449225c33d) (br 146 (k 7 14 0x55d1b52efe1855365e1eb8d245954144da42bdc265be4a0a773921e43eb7791412d2c4d9571448b2624f27c93b9cdbc7099a52941bc8922cad25c4a5a49a9165754c5a59cd445e57d205415c672a49f347) (br 150 (k 7 15 0x26293a16898b2df020b7cf31b226cb0cb3c923a90f270e6465e254310346d63ad95b6d5832caf21e429166a2a3a7b490c4b7cd352b522b6c4a063956461926621e449668a54c4c21a624a973106e69a94cd408cd504b253d4130d1751d23392e2ccafabaa8e33672bcb1289) (br 147 (k 7 13 0xdf50c54b2c275173cad27c9592454754d343f956818a5b890f30d4f2d4c6aea2469a1b9594c54d35b7eb6186a6a9e5ad6ede2b68129a39bc8b537e1637e8f3916aa7846d64515c5be6183d095a530c5a37cc32d4a796a61ea4821e7023e5c33d) (br 152 (k 5 9 0x2d48b13663a96afa1e9bb7ca5d046fa7e1fe7317) (k 5 15 0x13956d4d0d33359553ae6b1941a197e28f59658cb9d89cac6a3d6c9ca8e7f9bc6d0f40c4de3713))))))
(br 124
(br 102 (k 7 12 0x4ad861e49d4fd4e2056b4312e4d97e5b95617e55d06a229cb72fe62344e1226331b16e12e5dcad1f388a22c9173c912fd10e6187f26d023cb2c546b2b8ab6a3a76ceaba22481282a39d440914ada8ea5c28a39d43aa042d0ea451a25dba889c7cd94f72b39) (br 112 (k 5 9 0x11b50d4d4957524a8bd2c95a6e8ca4e8f91f53cf4535254594e8bc4c5351657976bf) (br 82 (k 3 4 0x12345c8b102aca96d1) (k 8 15 0xab1ecc30cb439872317e3c97ab713d6ca4c8b94e5a892289523c8872bcbd2ccc3226ab18646c7155955a245c8b9e5412a4b511ad163913152a7574b5504c365d64234ab0b2549024f0b25095240a1c68974bfac8b48baba5a847c9d2b47caf1398fa36ab30da2272abc4d1545d236391546d2b2d4c3659044dd0e21492a6e2648d4f49e7a5f8ad956b5a5840942af2ccc309649902ab6890f16b136585a9a2a0c4d254652345d8f3126228459364a90ba79126872fe9a52cbfa0a764dd1f44d2b1a22d115a6a3ea0906b381))))
(br 112
(br 140 (k 5 7 0x1be53cf421dbf1f11621c5d2fdbf0b186a7ced17) (br 108 (k 4 6 0x91a8edf28e9dc9445a9a81843c8d7aa723717) (br 172 (k 5 12 0x5754f29cc345c49d579eaa247e8a47d475965a4f523a68a785895b0e7622c851b461a0a2e59) (br 44 (k 5 13 0x4f6e2b5abea9a168bb5a9d94742d17b293d2fe822fe9b49) (br 180 (k 4 10 0x29289a96aed1d511133d51459d054d) (k 8 15 0x55c4c61b3485afc85a7a58d9b43d478991729d9a51d0b5f88997f2523e8990e5fb7d1b24a6f987434489ec8d1742c8fac34728651d17279813d922aba254d0cd24a08cd2fc4317e66c7c3fd2c2e8ea40a06458bf21d6689a48a4ba8d2aba61496fa1b491286e2a69132fd3d448e45054748d312162628f134f4bf33466a261e88b558fe81a269217e2e99a50d4b47cb344d2453a917e65461898cd44cbfa4e646691b42d7f79))))))
(br 94
(br 95
(k 4 8 0x4890e5394a508831ac6385b7c4594ed9)
(br 137
(br 108 (k 3 6 0xa716e459bf2342d17) (br 84 (k 3 4 0x37c4089b65a9d17) (br 164 (k 4 5 0x216df29ca6c5c3c922a9a7b41) (br 44 (k 3 6 0x388ab6894e8b9bf59) (k 7 15 0x5c55945cb8a822bd4f29cd151c52a634129b17ac9e458d4151d17acea440b2a2de289a68b9e547ac86414e8ba8f593c939b8b025668228e8bd654160571d48a4b8a82131a0a9a8b9e6b3991314ac98d050b45cf251c321599cc7d4d4552b4b4538922e51e7249)))))
(br 158 (k 6 13 0x52449eb2b89e44592e5d2e22fedf5851b24ea8b1b43ac8b8b7d43a29592b2d998c8c456b2365992a5594e662c0d345e5a21648d1ad873b14e68c2c47d2b4b6b2c0a6341) (br 165 (k 5 9 0x1571f4ac43acccb04330c374394aa726c5d1662f936364df539966b) (br 53 (k 4 7 0x29c5390d8d16446a14c70812c9b287) (k 7 15 0x20498c8ca509b29cb2205521c442aa5b24dd2b0836394320d565dc7c958df8facc21dbea0b2c91a8614b2354c8641a9cf214e592a4d925a98a2a95a36a6a762cca78b9e4660976f986cb09721cf2b326c82087539972314391c7c98a6e58d4791d051727d6450952528514f3594b9365d2463641b31f31e2e2cc8d6f8b32acaf68846b7d3b6592345c83539e45492e4d976b375))))))
(br 70 (br 166 (k 7 15 0x6e4c7604538bb451a2298c2659be53894988828545442d15366b2366462e94a8708ba6291d6485515153c892b4879174876c9179cd2c164c78a9a55d4b5989591688ad6539164833d2e215e8dd64b25c442a8a8ad64f2c4ad313) (k 3 7 0x45c514ec935922519)) (br 166 (k 5 8 0x2568dce48b91626cc722cb36f8af52da67917f19) (k 8 15 0x116409224951b50ca3b7cf34912550cdf46e92c0ac22e349a8af25857996a2569464449521e5391152224539168bfca8a597f7962443aa489988ab9fa69aa4590ea2ece68a5f5252f2795a54911e3f93a89668cd46cbf113178bc9e6ce0e268c4d2f392b62cea2ea4715e54b3c8a443d9aa5a265fd25690ee05f132ff6a1bec72048bb38bf334c322f028952d0444d3d21cbf174b21747f514ab2dcf221d522ad715149dd6c154b44596746e2e1dcd353885a1d176f9e44ad1b2a3398b8a29d9249da168bc654b59))))))))
(br 91
(br 93
(br 101 (k 4 6 0x29cb51bc5396a4e64a8cc3d37) (br 135 (k 4 9 0x9ed0c256a6c18e6618a6c8d2546686a75cd5b) (br 129 (k 3 4 0x27ea726caf) (k 6 15 0x50cb50df2313d254334de9b91cdc25a8cd0dbe27aa5a42a3cfc5f1fc35b7c331224f254cd91a9d5b))))
(br 135
(k 7 15 0x91aa640eb69b0dfb2a7aad89518c7740d1f430cd9189e99b535ad9329a9661858a9b234e5354c51b302a693725466864951b466b6a714e5a947928524b9a0c951b4c527708f92f5056c84da9e5ea7b4126293c15bf130a6c953544d27829f25e892a430520b4d54c90a2a9ea63414d5beb304ddad16272913349d5385ccf46514d86124591a4f95a8775048aab69b1c36192866b0ca757632cb)
(br 156 (br 129 (k 2 2 0x2f4c7) (br 133 (k 4 6 0x11353d412d4a70e689926df) (k 7 15 0xcb50c3a89633d6d3d2866597f470b330d1b50e0a197052acb1ac97aa9a9a7c9531675b9ac9c2ccbf50e4f3b186d1ae62f68624cb350d4d54e4f3715b2448fac94f46caf2fe8e296a7a8e9ba375156e82495f313))) (br 58 (k 6 10 0x4d43c91657a5b2340c82c4c6f9fb0b36429f258991342d7e292b4972cd37d4e1fc792e53f1bd9747) (br 163 (br 44 (k 5 8 0x2fd3742c92c4d0314f53a4e0ef234dd1b6588953e2614d0b44d7e91) (br 37 (k 5 11 0x1861bcdf59c9ca732d3b4dc539971b17ea7c4d03) (k 7 15 0x2facc770bf92c4ccb196adcfd3b4dc6fc2c89c6d031610de7753d4e49d3740d662ce2630cb342d3746d135f83f8be9fc8d3746d1365a44496269fa769b9138da16819611c4fd4942cd7e3b87349226ac9a45e8c6d92e52221166658b589a769ba168da062cccb488bc5f9669ba1611b2589a0611ba4aba8a97996a6b7526a81a2a91a42a0d84851c2a0a6a3491b253f5223d))) (k 5 9 0x935cc61a4a5acecad9b305136539966cc8c2fe7682a466cc0ca09b2ada0b131fa49dbf0b))))))
(br 126
(br 124
(k 7 14 0x53a9f1f45d1b13d8fa4a98a4e4ecbd91d1c49527a3dc429cb553c4594eae96b5916b3b12641967178fa4a988cf31c9ecfe4f3914157d47539361fc4f1bca0a768f57d1f6597e578a6a72b152c529625cb34ba96266de5154f5a72b256919964e95ebb)
(br 94
(br 93 (k 3 4 0x1528748495) (br 149 (k 4 10 0x17f692e4a96f98f474ed171529cab741) (k 6 15 0x5f8a721d212c4952fd062833747d3b2c91f40d0b338913ad8c8f99603db3d4e791746b0ee952c485a36bf4189552cb22a5493a8cb48d1c486169394757d598f8c39d95952cb18ba8339)))
(br 88 (br 149 (k 5 9 0x4e5234ed4731e65a46a3d34a3e5451e9b8923296a737d2f244952a3a7b41) (k 7 15 0x13b4b54108b8fd7330d1b4292245d7d535412e91f6585d2c8b8c5d0354d4d42d4133919224a9152913ad8c2d63ea8a0629cb54dc5ac9d2d85893c2ccba68499a71f2cca74dd4d8ba833905597e8b2d63e5389524ca75cd9747)) (br 166 (k 4 7 0x914e495a1c5da72a3a572152c6f99ebf) (br 172 (k 5 13 0x4e41e5191a4712a4b910367a77475c5064dcb0a0cb99c88bb7c91a72b8aa6d348976a5) (br 160 (k 6 15 0x4ac832445991b6a702b392289205692365da2f491645faa48b8a556e57390ab0f512a488921672548b25d095b34bf529a49e99a23691b3495c849cad2a49534b2fd4a75) (k 3 4 0x16317e66aec66a9747)))))))
(br 111
(br 82
(br 156 (br 162 (k 2 3 0x8997f63) (br 173 (k 5 9 0xa78da4aa7a1e68c3731e4f0552c5ea9a82a1713) (k 6 15 0x45cac90eb8887a27895c4692e56fa0a9a45d3f4950f0ff1b2263f86e63c9e0a53d2d9ad448996725e822fe6b1f23e49d3747d665fd1c5c9132fcd244f670b))) (br 135 (k 5 10 0x22682a434924693a6a54e6489a0b8915234da45056592a8e8ba4693a568912a90a26b9) (k 7 15 0x12549d2111f48cba1a94353d1b47d23b0913414e248923a6937244ce0ba1a8e283534eb631861734148f06cb8b9538536831352c9530eb61e4954859e2b2792262a167c4ac34148d178fcac6192153849a0d2aa5a0a25625a4e831ecc35f845a449092a5fa972b4dc419221f97b1f59d1ca894da38b99a859a8741283592865fcd63e4954d9ba0a21d058b9174852d8594b0f25ca9e46bb)))
(br 130
(br 93 (k 5 8 0x29cbf0a750d479293b0f4dc12646a6eb626e6f17) (br 135 (br 83 (k 4 5 0x4f4b6a9f354c4a392721) (br 103 (k 0 0 0x0) (br 97 (k 2 2 0x2cd4f) (k 5 15 0x4ed2d5b58d5351d2626aa3a4d02b31d4a12429aaa4e12f487)))) (k 7 12 0x12750525484a7a4e2c8a7a4e691ff52208598828d2845922eb5ac9b356c7f9891b2cd1717b0b14e6197a59a4f5b48ce44dcb38b92d8984aab73726ecaab7398d93726f1b48d8c4f54e579125f8245264697ab32fe4e9b896a9c4e57abf31e1747)))
(br 112
(br 93 (k 6 13 0x2445393b4717e2768f1f1734127a3fa9648926438815395e90c8c5095e53d365397f0b2430f050d65673c90f17) (k 8 15 0x12149ca28813c89e2f4b34a90e8997e48d1f488bf2f4a12e4b24dd17244ce22eaf29ca1244eb6326ea289ea86af2fca1a9cb32e5259a891a689d24489a08246b2234916ca32a731c2f54eb930ca8a969eabe472b12e25cc75c9260954198645cad0b578af2557e0d61232b39906811d4cf08b50c971aca641a34935388d13b27121254bf93a453f4dc4891a409872b59d1c52c43926a5cd54d51d41538a7a56a75e9870f))
(br 94
(br 156 (k 5 10 0x10e51d214d52e20d1346a9c2052eb30539e52eb915b42d4757a44afa8a4088330e8e30e2ea1) (br 93 (k 5 11 0x2629e8509c449176b229ef2795a43895e2054e22f5953542590a72cd2a46922d9122a9) (br 135 (k 5 10 0x12a50b2c87095234879190221c9552e6a2568ea727a52d174aa26286a5d1e42b3166a590ec3) (br 149 (br 160 (k 4 8 0x9d24569122692362ea86c4ac2a6aa4a6b12b9) (br 139 (k 4 7 0x54c9560d6721d4b18f13) (k 8 15 0x9eda4b95e454d5764f628da8622d51362a1ba93d48545b0d645d6b2566c3950a10bab08e28312eb38910a24b12b0dc42555e4b94e5c48b5453a26f59c4834873751c44b9758958449166d22fc8754552262acaa37562573352a25a67a8a85fb0ca72cca8d0e8f4d0d91c8a23498d6a45094d53ea25915e2f18e3d2c64b246b22db59ca969364972e491274a6842a1b8850d6495244972bd792e4a9be94b4f66b23))) (k 7 15 0x11f49d2116648d4d4d491c6c54a6b1f152bcc2c89c5d060e22ea9a8332cc32c91f42cce21c5d2fc95244eb630a94590a07f5f98e65aa5224692a5c8bf33cc34e92353d1f42d2e46d3748d5e2e43589d5fa0d4e2748b12a97234a72444e91646923274dd6747)))))
(br 160 (k 5 12 0x4e4b94f4bf139564f243d3989a420e29ca9cb525caf32cbb43887484bf618a94859e81) (br 64 (k 6 10 0x10b4ad1747c6c8f21dd4fa48b329c858c947c8a542eca98babe6792b438832ec914ad644e52b8b8ea6190f4b12b47d0b49d0ebf) (br 172 (k 5 9 0x48d63246bb4e45dc2c1e54e59d1c2c8a72547a4192b22cce2567921d2221e725457735) (br 52 (k 5 8 0x48c431cc8312a9330c9e867244f24393989853a54b3123496d29cd2c3c9728ccf66a8d) (k 6 15 0x908c79eb1289c8c5c9b23cd1c2354e4b93a6196a5795224c5c8c25d5b238a352a5c495c883c92a8d2568730e9611a4a986b9153319e8c35fcd44c55223cc35c81ca2ec4ae4511051a5d)))))))))
(br 101
(br 146
(k 6 10 0xbb2cc43d395a97653966771c27c8836121e5c9425a9f29c91f5da6c43eb67ca7e4145d544874859ea3a2b2b)
(br 97
(br 135 (k 6 13 0x14d58552bca922cd727ca733d2969f8c65994c336469aa7293a2a65152bc8cd7c91b5ca72a8a2b2b26a9099b19) (k 7 15 0x1392454702067a7fbf92167866ce5694b54b2433daf8b1336a257d3d14f7f1bccf9b8afa775b4f67e8a867ac54b27f213368f2b05d2050519f354fe564d6721fe8f27152a386f4fd474893d455474de5723))
(br 90 (k 7 13 0x6692af9092b08a19cc142e60a358714a9228d0f941526810811d485508ca4a98e0ea654f482cad4e1bd364e4952564dbe448aa51eb109ccad0f4dd3149e0a3e50513d409f282c3d2a14e4aa2c7323d62cf139348eaa48964897619c752edf287) (br 83 (br 93 (k 4 6 0x21e7e3fc8ca3a46aea831f086398a65991b0f) (k 7 15 0x12d44d1f14c770d37ca32534792a54157454de5193a89aa8f5f33d3f1788c92c7a236a1a7e7f13c6f2ba1988691a86cf47cb32b102a0af24d6565063e89ce47ca0a409625e895c8c4ad8c95c4c732cd161cc8b46c4b1552e6693b0f1c2a3858d1e9a20487dae6a384b090ab12068291)) (br 69 (br 174 (k 5 10 0x11948ac48f12295246829f29b25c8ca469591f46d064661ea1274a6ac2a9) (br 188 (k 4 6 0x29a48ed6b11364a92ebd274b3) (k 6 15 0xb0aa442ac4b3534585624bce423e91a0d0f245421cd3d44d1e4652a498912273912358c3d364b93a43c832455249d392448fa328344d676b))) (k 6 9 0xd29d09b5eae443acc48ac433d5223c54a0a40a6d622a5666f161175624b93a45136588b12ccde53))))))
(br 93
(k 0 0 0x0)
(br 71
(br 156 (k 6 14 0x30c9b2fca71864594e22ed6bcb644b96a5391622d2733b3c29d023bb4c2fdf2a08bf9ab4495c5c2068208b46e3ea8ab6da92f415291a46d059d8a0c7d5b7c95156c5fc7e6b25) (br 146 (k 6 15 0x1496a470a2479665792e42369ba8b41536f29a92d237415c94b7cad21723cd054d14b33572b4cd6a24d5516c92345d3b8acac2aca71e453de4b9709662434119b3545c796888fcd5b30f) (k 6 11 0x29d3755d1747c5466a174931d49ecd69a29b3d8294d56d3d47e8226a9bd454d19f418bcac4d9865391550d1f95a44226ab48d6a45a2e6888bb64d15394345c8b4ad870f)))
(br 141
(br 56 (br 66 (k 6 15 0x66921254cd1ad8b5fd5b878d3344cd3a922a71266983a90ef92048d2f54e43cef2b0f266a0c29c9d2e526418a7559a71f14e579a713) (k 5 11 0x11f44c0e74324d13538cf4b95e61cac2ad5e27a3e8318691)) (br 51 (k 6 11 0x15fa1a6e34e3e89ce49ca449fd1c3448b2d57e4b98623293186459dcbf67caca08ab928ab234b15a9a28b95e1ac6347c5f2fd9e345a619a832fd8685) (br 46 (k 6 11 0x85abd1f17e5e8bd509725894b390859c9d45f98609d5f92e579a28541d1c4da2e4b91767852afc836198751c8fd052545d0b2b0cda0a2e689870f) (br 41 (k 6 11 0x2873923e9144c458c69fd1c9f89e45d475791551d9e8fcac2f49a9d43d23e8992c839c857ce52217ed1384cfa38771f26889366a9caf2868fb3c484d13354ec38795b2833d4551f19e61d1e5685) (br 36 (k 6 9 0x3f8d241a33392449aa0a8bcac3f92b4711a589c2126a1cad9e61d6b494d169895882448beb16197e85) (br 31 (k 6 9 0xa59ba3e49d5f4fe8689ce43fa7e67a3f2b0fe55d1c564adcd6722c7354188bd648ba4b35958af30e1e2ac4199ea7a3a4685) (k 8 15 0x12b2b13d33e562267f2ae8f4d0cd33e8f2505ea84931b2a726ca53489b29cfe29cbf44c8355a33390e117e83a38bf30cd3488bd172989d43d14e8fa264b0fe2f95e8f97e83142919c95b4551f30e92cd444eb69ed043fab64ab0f470afad9b3179589ea424a96241a266899aa714e68a26af14e45d3689aac4f561464d153a56c387a1427a41a05350f44b1d4a59c92247d13a38bf28f3f13c41a32af47ccf9582fcaf41d1c812445e8ea1e8964192339282a69158b8cf364bf4f51f9a8e133e8f2b13618c736795e9192b61c3d0a35)))))))
(k 6 13 0x9c8f26c8eb355954d26a8d04d98e7930cbf2aef2348509366194f2b5c92229cbf26aa6a76ab6cb8429cb38992a25459d2d13959064c672f9)))))))))
  · exact (br 137
(br 133
(br 138 (k 7 13 0x42484a32a0a948ca651d166649214a4a5cc52351c8ccdd5e4dede12933acca329cafa785c68eaf53cde02ea6d5a55b1caf3fb544c52d4cec624652af4af31d3e24e98a66bd0d6c72d55a31567127a9cc53364a3adf) (br 142 (k 8 13 0x3ba42a512150d675289cd757b59d6a57521615674aa8c54a32ac95d18e5799a759c81b3858fce54a5a92a2bd5f18e7f14f67a1ab4c3a322fca93a91a4e9214c53d4cd2a47d4a575172664ed9d6adf1394655a5e93a37c6dace63d0d954a9190724cce54a3235d45d675ab0459e62112bca535d1798fdc5179c8b8c7d5f51e7a0754a55e6fce53dab89bd5d674c498acf4b2bf4d2cf439694748e4214edf5be66d5) (br 150 (br 106 (k 6 11 0x94ab3a917f57e4d7d22c4b212b2a929e8ab47d8a116af47d661ac8b2bc2d8829e9fd8ead09d579562a6bfabd1f628ad1bcaf63a4457a0c64d7d22d174dd5ec9) (k 7 15 0x17aad1391fc55efa45cf52910256982615e912850812b50a9d1be192ad37e72551091bec9568539b2bd4cab22658294a544f92264845e3459a875116650e3f6515e6fb655aa505fa14a59c8956095acd15745d5f5355e8f88babcbf31dbe0b3392b582c5)) (k 7 12 0x2724f993294c5210a9a2f319c859ce6424e5434c5218c9399493952c9cc84ad27290c6432643319e93923f3152d4716721426bad52524e4c94c5339e84092252ce55d8c89c99248b5642c52ca5094a14a5ad354653529294a6c65824c5414f55acd))))
(br 132
(br 138 (k 6 15 0x15f5b53654a329113194a469f0a548e9a535254f5337cab42e32f48d4d5697a528bd2955e2bebe25456a6d2629a9eab5a65353d548d559ca947d3ac915147cc94a53d8d8d3978d3929ab47) (k 7 14 0xa72753d26613b435b55aa6993254a421e8d53af6a89368f8a54489b54526b514e51cac9026da8ea79e84a983294cc47e1e6493e7ca8f3d4eaf4a2952af94d675312cc98916d4a4d431924fa8e9d22453547a1c9426ef259abea1cb6524a4afc5d2f9992f26cafcb494a8e87d0ca925ea3c963ed5))
(br 124
(br 138 (k 7 14 0x95a829ea329b89199a3a1fd27464c511d296a28cabcdb2ae5ead0a3a1e48af4ab2b493324b597a8c3c93a4f54d938ad19cbf2bcfe29b27b6a32255a63249d14aad62c944e92a26ca0b4cb3a3f5149d7a2fd9217e55a6d6a29cd32ac53a158b1b07529c934d856d44feb684f8d651af4b369a32cb) (br 146 (k 6 12 0x52d1b4cd191334e94e29c932753346d278f9b2ad1394cd1b49e3e2668e6ca94364a7a191f4da4eb5059a346d28a508ab3d2750a14b474e5821671f29e5f1fd2f2b6b2a8e9eabd5ac5) (br 98 (k 6 14 0x2bcb310ec711f55d4facaa6ab9ca333d14314246ce5199eb049e8aca626399a55cf55b2f1314655e5388d6399a564691f4cd60a145248531e5250c46ce67a8cd151b) (k 7 15 0x5aacb2916b332745697a4e824cd93f9368c8aaad276ca4a51f252b2ccd2a2648d17a59b6450c8b305519ca6e97c7c60932b2ccd4a364519961d4d92455a60a34551515355a65a6d6b1d09ca52cd25466ccca509b65a8660ad54e2f31d215b3450a75e86caf5464a8936093a3356525519568ad2f4cb28665897c7d43568adda8c12b70a9512b655163b3d))))
(br 135 (br 142 (k 7 14 0x5e9564c8deb0d0c46a075157ca92325395948ee2449926da433d1512a56a6695151d4b4e8bd3f94b51d4f290b3d2cb5d1cdb56d71a889ed2d5bbd93daf853e3cb31677ba1c7c4bd364bd521bebd3fc542aca714aaf1195594ecd14ab356892acccd235322cdbed9) (br 138 (k 7 14 0x354166df628fe54aa252d5793d045468298d946fac2abd7c4f64a93a4695d4c6aac2ab9271fcc592d1cae927465756a9454c5495d5be2764b29027592ad4a420d23629528cb5499578ad2652e6f8bd5189b585562a293af5972f) (br 162 (k 6 11 0x3555194a329299aa715a5e9575ad43538428b28fa32ad4b8ad4a4a74d941295be4a4c9295475991f505294bd56c5) (k 7 15 0x5b4691f531252b2c843649d674a3b137d1b36d4f682b8992546532513a4694e14a468872cd8364c9519568a74a53d2ae3614b252cd2f6f89e9d48d29582496bac50c13165290a32282ab5c4992352992b3490a320b31aeda348fa3a8fe1546944a633d948459073d23294a9cdf2cc94a7aab6297159d238f95f17594db47f3153950d2125ea1c96bad5)))) (k 7 15 0x15f2cc599b65f8bca331d9e921a3a746aa5a668a3166d530459c953a2ccc7358cd0ab6a9829d3a85fa74fe192d52cc57a4ab5335272914757a9e28d4f5fa9c2b52f8ea7a4752992b641394f65a959434dd5f5a53d94a2e4a52f4ae8eaf1294e68eb306397cb3a3aadaa2929ccb46a993254c45798f2f193475692f12b5794e5fca42bca794d1d82c5)))))
(br 149
(br 129
(br 106 (k 7 14 0x4a44ea1e8ca5244894a4b2143d8ab325254a864a6a2ada32a3891ca44f4532ce43475452d4955b25290c3c90c658aaf092a1f4312a90c655e24287a32af62853c76af4e862abca117d7a2bd4a5a9522949731d21126a92d51ecf) (br 86 (k 5 10 0xc508e5a89fcf5479184cb34878ca1ea7091c952d56d8a8ca8eaf2ccc7) (br 96 (k 5 10 0x1f2c5234a90b52959e9e88d949522a54f1d095295338ea5a628a730d9b1919b0f) (br 76 (k 5 11 0xa550ca96791aa39b31d0bfa89b299a524291a4a8a731cb966c9539) (br 146 (k 7 15 0x629b2a8a6655d0f94a3c4a51e9dd0c94cbc628b331cc946972528a52e59a3f25a9ea3a5a8a5669244854e5799252a3a5a862a9cb931d9a5319a52a6615e5ac7466ca54147974599335299a3e58a6716a325234858a4cd4a669c429cc930cc72be52a8a667b) (k 4 7 0x1862d4c3679b31d4850f))))))
(br 127
(br 135 (k 6 12 0x293253e498a4a90a9c90a4a7f2244f54e4d9be2b58665d21599314643267b25c18f955519bcb142cd8b5b18a9c945669399aa4b291be56932d9) (br 140 (k 6 14 0x32b4da8b5481294f919a37eb74557497aa3254d46a935a29278ec7c628a8a3626582a714ec531cbf66ca415acd37e9a19b1b514df9aa3ad9) (br 143 (k 6 9 0x2b490b145165290b3446e524a6722f59697a633508dcc67aa29499ab542cca76a95a28a9394e3fd85960fecb0fe4ba9e862a2a2b2cdb2fe5f1d) (br 145 (k 3 5 0x92d44a5d0d351bed9) (br 144 (k 4 6 0x5058b3d28f2514a6f996979ab1d) (br 146 (k 5 7 0x4ccf93253d266a199b290fe46a7a334bf998cd628b5334db2fe531b) (k 8 15 0xa0a9a5ecf533364629aa9ecd42fd3d12a27dde6a18650cf58a4d423cc153b14bf66ca4266b5274a51865f94ac59abe44d6a232636a594152d3f514516b2449f33d27ebdac6aea8b7918659955a19593e67b5156d4e27a7116a4aa8a8d2b3352a4a19d41cd4e4f98e7f0c246a7a891aa30e3693998a19be9796d60ad44bd6a66e546ad3dbab2a9532a9ed543054f45948b52944d54e4fa5ecd13abf2f49925e66ab44f96adf6cc741f299a74d98ea729898b27)))))))
(br 135
(br 138 (br 146 (k 3 4 0x6ac8d2f25ea2adb29) (k 6 15 0x4d53d098a8a9ab6d3d5993d629925ab7cb386b56db69ea975713d48daa4c9f3611236a9f2ad0959a8abcf67694a42b0b2c20f064f64656ea632d872f)) (br 146 (k 6 15 0x3345c51765c319878320d5e4d9be4d566c527a4ca9c97a6aa09413567acf2ba9eb642bc4e9579e92aa76293d274db598a8d14911b76d5a8b566ca494aa641953a0a5f5b) (k 7 13 0x11ac12b46794e8f9555b65290abad5334be9b6648bea76d53264631555356822f4d5ac89b2daafb5430e366f9aa64a46c5336522869ca5e60af49d2b497a524e582c57c93946cd5314cd90cf4579365987ccf54e4e8c12d4c5354f9678bd335b2334c51be6aa37318f8a71b6df32cb1906a99871b4e44a95746e7aa59b6d51be54cc38da72c518660a72cd94a3335)))
(br 139 (k 6 11 0x13347c8d9be3652992a54454cf4a64a9c8cf47d82495bf4b1be8da728ea9aaaa8a62d64106af12663c18afb1925a99be2e4c169cbc5689f47d8227c9b8d93369a5ecd) (br 156 (k 0 0 0x0) (br 141 (k 5 8 0x13533c2bca59ab1525135b3b0624d5332cd3978b56d97358c65d4c62b0d7f15) (br 142 (k 5 9 0x3254736ca29339394d4da6a3fb7c24d23a8abe9a9a72f16a9a9a6cb24a499434be3e9499f19) (k 7 15 0x54457e6aa29be92ccc29d2f66ca4cf0c36da8e6492d4f4274dba68b591a528f2aea39ec34d3a4aa64a592a6d96d9eab64a29a52b14cf2d4bf2f45fa6448d5e9eab65e14a31afcc92b42653a52acc4da4eb507fa8a4ebd6f869aa2bd29cc32ccad2d597150a3a6691b7c91cbe2b1f))))))))
(br 143
(br 133
(br 142 (br 111 (k 7 15 0x58d831cd7324d235ac146715a9825f8ab5e88f5cc6b0b8bd14876304ab26e44b1b0693ae649a7e2469aa7e95a187612abf26ad69ce8c2f5464d9566387626dfc5f28639ace4d5460e6b39549d5a9231cd436097ea7) (k 8 15 0x2f4a54d46394e5984096a56a549b94e5a8c659d754631cb3609375c48f305b60bd5398e55966ad12356a667e4fe6b4318e5f99a3045fd935ad436695b63ab4bf1825faf4ea26ead0cd569665fa9c7b1c48f30445c8938a8d4a1f53d14353ab4a35a8b094ea323e6b3913da1926918714dd5b598a19c55b255562d4bd679431cc5493ab31fc8f24db62d4c148c4a90ea19ccb1a4648a4c4393a35acd4e4dc5e96a56922a72ac55a5546d5)) (br 154 (k 7 12 0x1271b14e29d7a60d0c3057b391235398e5f8bf33ca748d7adf0cf1ac9b29e36a19824e4c12729da1eb1d0f26a30bd4885e922a72561e64b544fe36c9a869c8d54fcc11471b98ad4539a65f8ab50cbf6090f27d6b305614e4a1e4d46cd) (br 150 (br 106 (k 4 6 0x24628e726718ead18e911664898ac9) (br 102 (k 4 7 0x4f9565ca8d430b2c10d94654a50532ad) (k 7 15 0x27aa093a94af40a35c922bd156726f8855f48d546864ed942b49f2457b751295ed5448992aa8bd3072a37cc1b2932aca529518263966be8b3a099237d1b4e4a1d94c593b415ea945f9be608a53255ac5))) (k 6 11 0x4a4c90b3a9cab6f9434e54660af462a12a1a32ad1925ea6284ad44653a18b315697a4e4aca7ea4ca4c0c848da7e9092b319e8bd2624eab498cf6ca237292533d51d3927b2118f09aeb546095acd))))
(br 124
(br 138 (br 146 (k 3 5 0x13d4bd2325a9ec9cc5) (k 7 15 0x5ad4f4cc8e8a54251d48ea271166b1a4699954630bf51a667f26c6396a64cd5192c60fa52afcad136bd2d546314bd91a672f1335e96a6288c8fe4da8d7f1b0a31cc9313f2362536147514ccfe9aa32cb)) (br 146 (k 6 11 0x15a8ea7b275742b5b65fa7b391b6b397f1b13da18d0aca5393a3ad0d4a14e4ea7b43569432356b0918b17) (br 150 (k 6 10 0x25e55673512735f175554a5595175689fa55554d427686a58e93f190cb1cd33af84e94ebd2f24eab68709) (k 8 15 0x1394a44d9752fe8613a95a8c2497c645853d27b39a1939af8c1a89434e55126450d572f999399384c983430a75296b3912a53b7c539123fb2e1e1be9b1fc8d19697d7c3f94a468755696a2d5121594a52b85594b54ed0e120e24aab653d4452e7297d7e2e274b32b49928c56b2c4ab7c5693a5297f2f8cc74c509d6099628642ad4c14e4cb8785393ec132d0f6690f3258a574a5274a1c3cc58d8a34bccb28614f558da5ecd21e97b163335))))
(br 132
(br 106 (br 161 (k 6 14 0x2cca71558eaca5568a4be4a14ea3e4d2596dc487aa2aaaca92e1426cc7244a9659562acdb2cd51565554b53a2acdb3a8b34492353d749491a6daca13b514a6b291cfc3a95a51ab349) (br 140 (k 4 6 0x13a96b04ad08adc53f56b2cb3) (br 175 (k 5 12 0x54b2cab29cfe46936a309b2a48d518c639ad68de0c45d4649dcc234c651d8c2acfe6791b33) (k 7 15 0x24c7348cb36ac59dfc599123fa8ccf28a5852956494af35569467e5e3a24d5a133136c2b5a5f1d595494553aa90ad13745496f68d1565994e7f86794f1d274ad5491d574ad1c9234cc8e2cd332a8653fcc6266b513ab332497ab2ad31ce228ca72ad333f851a667f5e9255751b51)))) (br 138 (k 6 12 0xa8b1d5a5a9664f51b548adaf897a768b996caa36ad2cda6c90d3649228d855cbd5a34c519a69b48d966faf4549a6388c74f55a4f4b8aa55134d964ed3d48c97a6dbf1d) (br 146 (k 7 15 0x2471d4bc51cfe46a5a17e6596663a722753956d74a2aab3f0b331cadaeab6aadc63b43059ae28718e751feab654cf8ed44304b30a5d7539554eaa8a7aad8eb4c33d713fea22b48ea76861712e32f3fab51d2cda6c91712873f5aaa2ae9a729) (k 8 14 0x2e992951d46098534d434fd0a6343fa52c91d4a74a8df1be752c29793a6f8d360a563abd0939c8a3255371c65e14f43584b2ce5822b3432a453d45bea5185ac8a1ae2b0a7b851513aa7b75286b0aea5d672a88933a94ea58eab40a79ca8cad304cb26ca90c12b6e29fd0e3ab504eb04b331cc92d68650d5a54571575434fd963249ba95bf55165609be3a99e5389c8a3a1a5e7f2144bd433fb0423b433f8c6df33d7a28759232134cb24ef259ea29e8933a8bd53c755a29c935ad1465826d7aa3294c1b26ad58c65ccebe23a9eab42967299af4a7225a68c82494f932b6872d))))
(br 139
(k 0 0 0x0)
(br 150
(k 0 0 0x0)
(br 138 (br 135 (k 6 15 0x6db06bda433b58d670adacc9b6f94e5599e5698b7548cb1a476b1796a9325698b6109aaf4adbaa4616a56a8d23b5ac2cb1413257d59ae2b2ae6b5a4725) (k 6 12 0xe76b132658a59ac8f18e47b2da658d2632cc7918c54d6672f16351ea213ab358d3348ed613eb3baa5ed50bd3267a979b65fc6caaa8e648c9356ba368524db2cd4ad33152756a7b25)) (br 140 (k 6 11 0x4d5826397e4d572cd12f2ce3aa513949d2f8ea36ad09d5998263b543555a48b149a8b3314ad6a9352659a146c132c631cc4f53a6cace3a46e530f) (br 141 (k 6 10 0x287292b44f56a3057a51d8a90cd5313544f4dba19414d5296996156d67498b9ced6b99c949498a6689da7f731960b565b3ca751d8c5c94e65a7f439a89ad0e4b0f) (br 135 (k 8 15 0x12333491d144e523538a3566b628d96565794a8a8d0ca599b3b1615d6a3314e6ba16691ded5d2f693a555b6d8b9a46adac75118998a8a9eaa4b5a7ab9d7ece26ca906b1cd4e4d99659d0e7f1d0bd2cd9662961315be6a9391469e99aa709d518d666b2c2c244ad4a5354bd64a563b3509caaab1a62bd9a864966d5a29355067a6299b212c65998a524a760c52676c9b077f58d5b6f8c528d8228cb326adf33596918629aab329ccb28d5b48e73291436a943314b36484ea7ab3242b8d0e8214652d6751296aeaa2c0a822553db8d0cb8c9e3a13a8ea7a66d0e6a2cca34d65216a60973511965199b4327ea1cd4538c64db164725) (br 146 (k 7 12 0x3153b48d4323a64ae6598db28f5d526862f66dd0cb3b5a475113da1a7650f06919a615a6ad0d3d3f866d6c874f5273908eb6c62afd3db8941a4a6b27139264c98ea4649e7649cc9356925c5394766b330c532da649a6721) (br 144 (k 3 5 0x5994ed52d697b34c5) (k 7 15 0x2bad51aa62cf49ca4e978b32b2a2b055112a546b69bcbc29d5a4bcbf5296b3926e3054e29d66d52723493244952cbb88a0a62b0ab429d5a4cce469952c114b97a8ea0a629ba8a2fe72cb151275361dd52d5ae8b1966b9d4497aa55fb3c744bd4331293a2429d826a997393663b350c2b3b1d33582a4a6a4d4bd9c9322c6a1c74c54f65f29))))))))))))
(br 140
(br 135
(br 101 (k 4 7 0x61a3a6aa746aca46ab3d15) (br 89 (k 6 13 0xd52746a8d54e9f33d02ae16a1b553a52cd48ea6b251be92ca44e9be92c544f5296aa2a52a9cd9092cd5293e67a29642c5) (br 77 (k 4 6 0x1be56b145653d3e55acd19ab9) (br 83 (k 6 15 0x9cad6d1b274f28cc340d6357d531aa4d6cf3f13f57e6a7cc6cac8d53366a3048d294ab2b4d930ccd8e8c57cd0c1fe6b5667a50d396692a235475b) (k 6 14 0x36515103558e66fb14c31726688726aab1cd8a475b24b9be33546364c5618929824a92252abcc32e46fb159e15a4eb54a54749930c9728cdf15e4b9865c98acf35884aacdf28cef43)))))
(br 132
(br 138 (k 4 6 0x15ab1aab4d065cbd5a4fb543a94a6ab1b35) (br 158 (k 4 6 0x21642c56947034ec752d) (k 6 15 0x13a979971d2b4d504ea94756084eb052a6f91d14a3ad355a4753915a4eacc359269cb1dab0b09fa47254bd2d46d4a9a85d3e8d23a902468a9304c732daacf)))
(br 124
(br 98 (k 5 9 0x236c1214978a6cd5158da4b555c4a894d24e99d0d234be7a25e8d9f4a58aa4aad) (br 103 (k 3 6 0x1712b249a6b1d5548d) (k 7 15 0x2cc1996463a5cc94854d52d15a9ab367a4f6a29d19a476069b892acaa8ab4cd9191d4d4cd24b1b40d1799a9c4a820d1d60a9c9d6693f5753392ca453c97946cb31cb3568b191b49d3ebf2cd3a13e93afd2b15)))
(br 129 (br 106 (k 6 9 0x1564dd8f0b4cc25a999ae1694acc15a35cf4a3485669d0a2ab5554e67a4e6424ab144748ece686cf) (br 156 (k 4 11 0x6794ebf28cdb4ccd952c7433d4a6cc94c5) (br 86 (k 5 9 0x10ac526685a94812645394647936579866393d28d671d) (k 6 15 0x11d27a10e669d47d2349528653a66a52ce3ac109da46cf3654a276a31ecc1264bb9b66c9463798e4da94275823d9327513a8d2546cb363b252aa23582c5)))) (br 138 (k 6 13 0x9bada34a8a4292f46d2349d495153752d34629275998e338ea276a7acd3ed50c55f94d979b7292366f9966a9234fcd42ce9ba52bf8da9a6294a5684090e519b6ad1d5ab0b) (br 139 (k 5 9 0xa51666098ed50ad6a9826fa72c51396acd45998f1d13953936cd) (br 133 (k 8 15 0x266bf36d4ac1038d0d234dd4a32a8c50d82951335fb7c2736552933566fab88ac9b6a52669a16452accc78e8b35367aad17e2fd4629c9b2ac9f28c990ea94932bf8d8bf09aa9ca336e865fc749aa3a9f26b396098e534952aa4ac74a1a724f9fea556b34aa88d4285497f354b5556fa72204a5235396095ac515e968db48460cf5359c850ca76293f59a0cc7aa93758cce13d5954d57b15392acc13a8a928c9d1522acba1f4f2c527a438d64ab1d5a2ac4a8d651a6aa71334e67a6d946b32ce9f93f57b3c59b1e3ad5) (k 7 13 0xc34d59659cfc32d5a559665fc9d3b1d11d4e84f91a90a744e90e935995e63b540a756c74ea4e51d46b3429daa6fa36166d5296aa15e5994ed50fa98a4a812955a59522c527e182a72acc72fd9a1bea2d8cc11235562ca417ecd4f6369c9be1734d56a3ad9))))))))
(br 155
(br 146 (k 7 14 0xc515a48c9d2f5544d9a66292d97c5c8ac6d1d0a7334bf99a524a4991479797e6dd346d2a2948a5a68c951eda9d0b52cc9d29db634e5e4aab41a592a3cf62a3255590bfc949519e97e2771533d3d8da66a59154a54397851a8ecf0a8d9d3669943154cd2991c243358a6c8ad4e4c99185aca53d84a4303) (br 129 (k 2 2 0x3352d) (br 124 (k 4 12 0x2671d33d453152d4a53548d2719e62c6d09) (br 132 (k 5 9 0x52c85a8f355554503ab25475eb1aae98956c552d) (br 133 (k 6 15 0x52c8727ea8a5adb14641966b9dd457592a098aac9aa66a5a565414ed3f8e85d2d52356c6c15a6acfc9ad2d338e91d96d0c8ea8e34d3466a96474d53f95d54eb7390d59ca8e252b53563a51e6ac1) (k 5 10 0x1332965f91d4d65e4bdbe6ac549aca5271aa62c8523))))))
(br 158
(br 146
(k 7 15 0x1294d4a4a6a469396a857966c5172cf6482057153ce63a15b1d6c847db4b6acc30d53a793621d4b59b1465cd6530f1aa66c8423ca159d963551d326861929d272a719b29192c57fc6c9485691a6ace4a193bb6ca63a53e4690c0c35692a68a8a436d515926cc542c291db4695162a2529d8ebe44e49aace46c74958da762371d4e6669789aca4cf878b68a7a1aa31d8188ea754d3e48d28e409f2a756a2b09)
(br 132 (k 5 9 0x609be65a5f2910b272a75e8bd4ac6cad17a51e6a56c552d) (br 124 (k 4 8 0x9b29cd95e95a62c3c8ea4703) (br 129 (k 5 11 0x4a4a960c754d4b460af4c54e52f1235ea9a2a55b16b393663aad) (br 127 (k 6 13 0x314d5aa95a50c8f2fccb6492f536731b49c62a6b2315a37d8a2cdab0f0a732daa62c8459ccb5aaaa4a8aa9b2ad19ccb5e8af2d4a74cdaa3570a90a6b1d192325696aa82167678ea6b15) (br 138 (k 5 10 0xd5276adb7d7f5849da8e51dbeb5ac30b4cd274bc5a6cf1b) (br 141 (k 6 10 0x94ab2a992669d6c8ead29cd0c4f9be9f91e64a863257f6749c59d3fa189a9aacf4a59660cc95cd2f59d41576b70f) (br 142 (k 6 15 0xac992a3a429ad0d4b56d2936454686326960b356d0c9c9bd2d686d537e7e354cd90a6b0b4ec586ce9fccc94cbc42ece9a99723) (k 6 12 0x27edf50cada9e659bf0f534366861aacf65cbd2d0b32fcdf4d616a1c9d3314d4e52fb385961f6731cdba1887d0e6aa992965c8c4d545a1a9a9c8b49a539325aa2f4c922596968d54e54d6299b21)))))))))
(br 161
(br 146
(br 132 (k 5 9 0x14d48ca6bfd0f1fe2fe373311b4be3ab6a9a23adb23abf1154b4bd3a36d4b4bdab29) (br 127 (k 6 13 0x2d4cd254bf053b6e3a4757e97ccc266a2cbcbf2548d8e8a766ca46695ac548c264cd94c0c4bc953358b0f) (br 124 (k 1 1 0x129) (k 7 15 0xcd36cbf4fc4ea672f25e7f949295386f272a53259e2d4cf1465a9b6bf2cdb31d095484714c8ea558a88d23ad04b2c8d4723490a5ed513659a8ec928e69edf35629355051d23aa72ce31a744854e770a31eca75a9aacb26d9e2a691a8ea533c5699a9916a5693a3ca5e66c75356cc3c14e4da8d9eb398a6c99a51e431b))))
(br 132 (k 3 5 0xa3a53355152d) (br 129 (k 5 10 0x2b4bd3a851982bd2b52a15a60a9c955ac74c51334fccf8e98a93cb545) (br 135 (k 6 13 0x17aa72256551c8db644a8eac2a6a33d6a4d44aad6166cc742d6166cab42d5356c8c128d3585b348da8e6f982c515959d3f486169a8cb4d59e62b546794ea8ab745) (br 162 (k 0 0 0x0) (br 124 (k 2 3 0x56c74c5) (br 133 (k 6 15 0x9ca46a6a8ea0aca9fcb529296192acaf2d51aa66e944aad496d96ce254a756ebea38b2d9f0a1d4950c15392ab52b2a5afe4a9b6d59f8cd5b6431d08f8d8d5649671ab3f8ea8f35) (k 3 4 0x2ce6cc7535))))))))
(br 164
(k 7 14 0x10f4250b166c15e8f94269a534bd62cd4ad18b2d05d254b56f91e46cb55185dc4849d7ab6c3cb54259624864b7d1b56c54484bd8a8ad4d54716ab2a735b2964e6b6b3acca6a2b4f85899c5d2f4b51b45612d521e81b342fd8a94a66254db196bf8a899c564248c59a5264b14ae95b5128266c9c6599b35879294cc5352d93c54629a7177c843cc9a794e59b147f2535149cbf818d315543d474ecd61325)
(br 167
(br 146 (k 6 11 0x17b97a6d511213358a5062a4d5b21474b36c4d8b6cd94c3c97a6691be491a769994b678ad51e5e1b72987c24a5a5e3344a99a90b14d94561f1704d97ec93e5396290f6c8a8d55393259f03) (k 6 15 0x42e9a7ca1ecd04a54e9397ebd6fa9a6299a978cf43d97351459194d90a5e938aaa9b0b8b90b56d474a61e7fb546a95aa3a5e99a2e93a125d52114690b54ad85c552d))
(br 146
(br 101
(k 6 12 0x1234a5334bca8a6a14697d453526e529384594631a4eb53559f0f21f1512734e2a2d4874bcb32fe52ff15a469a6f9)
(br 95
(k 6 13 0x14259ae662c9d6726d2f18a94a663149b1414ea9b278abfc8ac851d04d96b97a67511b22959f278e98b0314a5a9364cd2f262b3c6e6b09)
(br 89
(k 7 15 0xc54a4a59470348493a6715062ced278a93359e3aff09db6dff0915145696a3a7e14ec1d2d274fd47b9b7681c3c9da6636e2e81a4e40e4240d47af103545298ba7e93a668a9fe848a5a2ac1a7f6787e8c0a7b3d2e1eb5a1252e067fa7e43e8e93a678b15352d3f878909b7154a5fe52e4ea3dfc51d175761e9fa6681a1227653a7eff4249391b0f45db643d0940d475b)
(br 83 (br 185 (k 5 12 0x8da2a879ff5127e6ca8e99a368b9f27fcd47cb14d322e52e1f5b) (br 191 (k 5 11 0x51c8ba067fd4467903ada6c2b741234d54a61e8a9fe7cb14d3) (br 197 (k 5 11 0x34ccd52ca336c2e5693646cb161e8aa6651ccf4cd0f8488d5ec9b316062a747455ff67) (br 203 (k 5 12 0x51936cf4551bb3a670926691bfc4e547918a3a5ab70f26687c0c56d15a5a36a99f317) (br 215 (k 6 13 0x2b71d23cd54a44cd478e9aa7ca52bda349fa0699af67f484a3a36999f27fab68bcd44cd0e40d9a90b14d3) (br 221 (k 5 8 0x1474ccc1a0691a6c91a2e87cd4819f2c50f962a84d3) (k 6 15 0x43d150ff093fc2d4c335a8e99a341ad9ea3a7e8da668b9f27fcd44c6726ca068a9fe7cb14d322e9f9fe51cc53e5153fe4681a668319e8aa6c7fa2a99a968189b314f9455358b94b28e1f5b))))))) (k 4 8 0x19f174751b25e51c3d0922a94bfd03)))))
(br 101
(k 7 13 0x11b63555355294cd154b48ea8a90a6a19b35948a32a2a3a52b9af44a8ea9aa724fd355ac754526a9394e54b559e59d2125e90a6ca5a5e9dcd5278ac3c4d43197aa297261b3e1e99be45456d12644b4d274d62a16a9ac5652ff)
(br 95
(k 6 15 0x51af63694a9a60c2d213e509139859f284cb44aa668da5e7c9ff1d14749d332d61626a952d4aac263697c543052d85a8a8aa067cb1414649d3f41a671b23b39859f2cd)
(br 89
(k 7 11 0x1354546a9214998a1bf1d4d5156c97c62a6617e16053514ab6adb62b671aa8a97a4858a4576a22b3b4fd4749efe8309cc2cff43daa216d55191d2d4c5609bea72e45e9be5155a22485a6684a4c5d14ea36a853a96d58a98b5b)
(br 83 (br 185 (k 6 11 0x29ad515246d1a4dabe46e171d0f9679b285acaa3cd545266aba37152e485a36474c54d4d58b94587a2b5b) (br 191 (k 5 11 0x1b2afa8f1d24684a2f4d0bd314b985a3681a132d5148dc548a89cc2e367c9fe4e60640e1f5b) (br 197 (k 5 9 0x22f4d55d1529aba90fb5946abb5485a1edf2668ac6c6a9466f8cd43e375b) (br 203 (k 6 12 0x48d0345d3313347946ab9be54e366b2ae37e6683246a5a6c42d23a9aaeaf869c2d2340e9645667a326ab921e7fa06a9a668ba375b) (br 209 (k 5 13 0x42d333e4ff40c8ac3c2971d4855345d1b48e1643d036c881d5c8f28cdf679034266646e2b67) (br 215 (k 6 9 0x5d49fc6d571a73937c8b92199a46a3a0c4793f8daea4d4d3ab9be6b1158d9aa6fa6c28daaab90f58e366fa735b) (k 7 15 0x14d55c9fc6cdf4e48da9aab8f96f896a34c59cdb4d311b3551aafa2a53575586163e58a54e6a699ac4d57a1d485609868a95a6299a832364c915568ff6a9be9b25a4695a5aae44fd478591b8a90b8ba6645d3937df246dfe818a2a2aa340e1f5b26643d46b593f8d9be28c9fc6cdf3589cc8d6b45d1b4cd3f4185199b1b45d0314681c3eb7c7))))))) (k 6 10 0x9ac6d1d27e4b5156f89528ccd8d91d52e730b22ef917aa292f52e2a9699f0923a4bd2752d738ac3d03)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, false), (131, false), (134, true), (98, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, false), (131, false), (134, false), (104, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2.main
