import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3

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
    ClosedState 116 238 (0x10100a0000000000000000000000000000, 0x4c740000000000000000000000000000) ∧
    ClosedState 116 238 (0x100a1000000000000000000000000000, 0x124c740000000000000000000000000000) ∧
    ClosedState 116 238 (0x100a0200000000000000000000000000, 0x124c741000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 130
(br 108
(br 91 (k 7 13 0x1430a59fe873f09f68a5c6eaecc733a524ddb8957332965d98f611766399d2ecab99c943ea866eac2376aa29623ad12fcff375093f1a26ecdca2cd6921fd718f8aaa965d8f4aa9767f92c6cb0899296aaa491d585299e8d72ee4b0308355636929414a525489af13) (k 7 15 0x4b52a539babb2cc68ad437576abafcd3242949665a96268c0cfb2ae4f535a7a963467e30cbf13670aecc78f8859b8714d4d351e662d48530cd72edf63455535e2725048a844f932952c47d49492a74dd5f92508d4fb447524b1d5a95524b1d618495494fb1ab8a3ab5699034558e2aab6d0c5d0fb28e9abed252547452b75771b))
(br 110
(br 87 (k 7 13 0xfeb73845698e5c8ad5b9256897e61cdc2de6f491335b89b2dccf2fe724e65226f414ec56ca5398d868adc9b92c4c4a8fe4958e6d96618f3752d4f36d335b9724a53b6891b4959e5dbec8e9725d85f97268cdcbb4763690848d7e4b03) (br 93 (k 7 15 0x15f3841b67f63ebea396736d7e2967f4309d286c331d5a42850b0cc75b92150d414fd292dc5f98e94ab4858d8a327ca128298a36a565890d0c56966e12de4b1f18f296365b939494b763bec90a6292c0c98a722a49b65a3717) (k 8 15 0x47521a18733fafccf51cb323e8e84dae48f28cbf13781ab63622e94a365197f5f2628ea525293b512368eb867211b47cfe4dd7ce19284dab5964a52126299c4d3f137afa7f1b1712769a92a3656c7d6ec713345c63ca672191a8aca44a4450d7f3923e7da0e3646d0328c8db1d5a598c74e49f2b56e1231b252ad2157245d574a51f4845f9295355a9cc6d9e1129f2b44f95aa1c7c8f907294842b58f1746d96a9)))
(br 112
(br 146 (k 6 12 0x2c4b731cd12b456a72b52662d4b731cbb9f8b5bc8b525499294ad3e8ad4ed394786897eb52ee871b1332455a4694a15ac32fcbb5a85d922a52d58f1f15a0daad2cd8630d6a5b97e5d9ae5194afb) (br 141 (br 104 (k 5 11 0x22a51ad4b10a39ba06cf32c27d62d331cc311d2b5472866e47abd1f) (br 86 (k 5 15 0x215264d9164f92eb540ca30a4b3e6eaf2c4b71f6bb2fccb) (k 5 13 0x11d5a937579522956e5f9762748561996a15b45b97e659f46595295))) (k 7 14 0x27e96a769bc75212671319e5a8b6906ad2fd7663c7ca6d85172769fa6e7da669aa5a2ee3e90d0c8985297647c5cfb44e7a4d6aa29692475354cd2d3ed1356ce413d5e626a1aa4c72ee664de2a96a3a9089eccc2649e9255a42aed2131e3ecb)))
(br 156 (k 0 0 0x0) (br 90 (k 8 15 0xd31a68188d31cd35d8c34b96d5489142c6ca3b1a9291246e3a4693a991229884f99f252268dcd4a940a862453161ab4a31029893645cd38e8a55db2c52c4b40e3a4f979545154d451a3e81842d462f432528aa6b575691d58557051d35039ba7f1526ea49494de871f26e47d354dd7f2b69a536c3135b8a3ac74d6346d29a8d26e9fa536d1d44790a91103a49494fd1f4cd3b8a94347e52ad13f4ce86a494b28cad9bc763650d9d0645b4dca68b68f09baf947a191d2b56f1f0b74a55a23cb38ec0c56a3ebf8b713929251365b8eb1f1724d96f1345d96d1) (br 92 (br 101 (k 5 9 0xd326d43052aecd3a1a931b10aa594737236254852a4a55d8a9518ad63c7c568ad549a713) (br 141 (br 105 (k 4 6 0x5fd6f28f5750d49171ae8fa4d69b13) (k 7 15 0xaf242aaac2b6a9292aec488921c952bc96223ab74d4a94e8ea25ca911d5ba6a54a74fa284b113e58a748d2ed1d52827606912ec9a93aa956b1c2949b4d5762b552c309d47d5226d35274a9568a942b3c1228d2b58e1f4ad2155ed1)) (br 139 (k 4 6 0x2a4930a36b986549a743) (k 7 15 0x639469da67252eca950c5358355d636392599952a1adc252d7344d3a1a4226e4c49a96f3f2a73751b5c5695e46b44cf1539ba9e9db1cbb34e4b030a55195a4693626c4dab4a3266b1add8e2dd4328d531f0db94a6e988b726ca928cd34d463c7e9a1a24d99eaf31c4c6aa6bb4e4b13)))) (k 8 13 0xd709e35d131cca53f82dcfcdeb72b4cf2cc11d52adcb18d858ade9a14ab72ccb19299632d352dcbaa5a1e8da48a5c7da361ee0426e4a5ba370329a3194d4d96e9a9351e91b535231556b1c4c53789a7e227334c52d16f1da683885163ab74a9155653556935534ad42cdc2dd2a478ea56d242968e4a6e256c4e362dc4a94a8e95a47c6c6ba624dc4e4aaf03d8d655adcc732e2618f475c45b98e58c9458d0e3631d1b2ce2ed3)))))))
(br 110
(br 93
(br 101
(br 139 (k 5 8 0x54b2473152a521c2fc874f54a56942e127a9092a439212553e9b) (br 131 (k 4 8 0x9b12a2f92e4dadc509529f0eaa514e4d94a87) (k 7 15 0x29f4b28692cfca190e4969e9fdbc1223c9fc713850e5096e214a3284b7649552555221d5f20c4f692af906e12a4b75283994ab728d6b1f0c9152a50f290b843da82b78fccc2a5921d4e1529215b95f47c953250f1b)))
(br 91
(br 143 (k 6 15 0x81445313841a69ab8836948c353cc62749f2f8e6529c2559ec5a94a30ca54a95a230a32045d2b56a13a50b0ca9324ab4a8ab3854b4103c94690aea4084224a24ad5aaca9e82869ab8a52c32ad2b6d) (k 7 14 0x96ae2319571d296a0a731127ea7a8ea588531957210c3a1a9ea3ca5250a78df431c30d4c47225255d0d3d4c6da0fe2fa9f434c68253d5f2feaf9fcf72706cd34b590a4a949561ed4193ccc1be4e9995efb0a517db65193349d2a15f3863a2b53994d0c6726286a4ea99f971111289fd5f3842f13ede378db364a957c6c5a94f49c4f8de9b1b6732bcc636d4b16a4692b21949c323))
(br 131
(br 97 (k 5 9 0x50a5c7329e873f1434b8ef1f2bc0ee5f29cad19e7e9b) (br 108 (k 6 12 0x4a91a9b0532052a4292292a7ca70914693657a843f8e24d91a92ab496a3692a4621d1aa8936a5136b5) (k 7 15 0x45d1b24b3f3fd7c4f94a4e97253d4427ca128c9d4a97253d0c19cbeaf8673f82a8a49129d3e51a6c21d0a2752a1854aa9051ad290d0ce215f67d6ba5a7f1f56d230878fade9fd0cfe4850d4451f46d3b48d254683559c471122d5731f28552db2b4af)))
(br 136 (br 147 (k 6 13 0xa3de44763e36ede5fd0caedcc4b686a3acabadb56156c594a5a1aeb4f12a56983504ad52d2450aca52cc4558a3c185fd0ca34897f51d4f50cf725) (br 77 (k 3 5 0x48d5f0df1746ca3) (br 168 (k 5 7 0xa1a92a3c8c52ce4baaca52ccc2867b5056d8fa073d) (k 7 15 0x9d284439024a9863aab43d922c1a14afa8e485414e63e13a2a8c99294a42c7e667da468da2e7105193d4115a91143b19ec9ea63890f621caba1dee3e50e0626299d7d898da462425fd0e2e7f246968a1276caba82ad0ca3aadb498a66929555348fa667da4725a193d50eda8d)))) (br 86 (br 108 (k 4 8 0x254a1a1ca52ac4ddad6114b1b14b25) (k 7 15 0x14a92a1c2848152aaaa6a4b3d23e37a8c24698a3a96a7b43247612aa8ec6d4a46cca25a8ed0d4d4f52a5a8812442d63e91a36e14c64abf24a07e298ce8d9fcafa5898a15554950e21555535259e8475553f8bf4314ba1c7d3d5352ac3)) (br 81 (k 8 15 0xa1cfca1afd5f156938fe2054112e37a4455ae431e767321e860dbaf9565ecdb31e7743b584aa44ab2e487a6c7c27ea5902909c6863f8bf17e6f0bf245563dc7c9fabea1aa63d9fe4f2506d957434e63f3313fa183fa834393a662e270a834396a629093f2e248d7e4b032661be4e8fbec2864394adb365031debe324752967e4fd47278de1270bc81235b66494a439fc5294c958f89536439b24b9286939311fa944954a5ab857f1b) (k 7 13 0x4e93e5994f4323491a6c195991ee423887bb0a6248c9ce1262909c248487254db4892136f8a25479d784392a7f17cafc189d2a4ca36ca9538a1a4e86a4a14349d535f2f838906a9294a18f8dedb12959e3e9523e98a4b211451fc9120c8908a3ba1d4a5a8a92d52a1fca953afcf71b)))))))
(br 90
(br 101
(br 84 (k 5 8 0x4c4a11654344a12b791c8991a4a5268a525d129117e9692a3c946ad) (k 7 15 0x23e36e362b6267f83ada44b28d5348cb4aa651bfe8652d1b44c9ca464fdff43c48b1c7d1346c5198e99a3743bd91f46d13296519298da721d5299ba467fd0eda20489484d12dea58994ba444b19c4887f964914c9a23cce4a6a3aada89fc52a7e3992e11e932963625d8e51a6c46cc719cee3fea62587f9fd1b31c978e89544c9cc6c9731d5ab7))
(br 91
(br 95 (k 5 11 0x534a2892a68270a63391c26da431d14b938a949c678dab49f) (br 99 (k 5 10 0x8fd7d713840e6a112c9b9c93e8eb6c4e49f6d95a47caf8d9371313e46e3b21) (k 7 15 0x2849b6d91f12e27392542546729502509331d2262052aad12e93946143291b43ee35511131169a28d13b18a39ba24b19e6725b4509565294e4db6c8da667da4e8fa8c2e896951e63a0ee7dccc919f6af1f6971133e8eea34f89544c7956b443c89f51a264751361b64a9)))
(br 84
(k 6 12 0x1225195a992949f040a8f330f3038394617e918d9134b4a31e55acf2365697eb936c36d324f95ac7)
(br 112
(k 7 15 0x14a559674b0811ecab8e8ce2755a4a5254fa8c40d2751a369544c23647e0e6ba59334a51b24b2740d4613956ccd2728d2941d1b0ad99a3693a73258988f28d1b2ce42cf091a4ea19ae96494ad556262145d23c991298eab52a26d1b534598eb2590b0c8d8a8af2912055a205462368ba262964f6554532bf2364e52538293afd32c7)
(br 77
(k 6 10 0x8989f2ad5a3d91e2947b8d946d11398d845a167e12aad46e4e41c8f4bb0c44d214783393e92c4d1b4c892c4d5ac7)
(br 147 (k 7 15 0x474678972e4cf2fcf71b14d9299e558d19ca3c0916d8de7fd34cf2fd659c93929b7550d65a3a3a2451d92a642fccf4963a132cf2fe723aa8c518bf28cf63a88ea82a8a4531226a161925475021232517f4d44c954c89528d56ad) (br 168 (k 5 9 0x11b05fa66724c4d11e44e69a91a44afc763623acf3660e262c7ab294d3440c755a7f) (br 63 (br 182 (k 4 6 0x4aa26ad28ca5a069c88136ebf1b1a267a4307) (br 189 (k 5 6 0x27e9bc9481c6c6899f070a36898628d395f98f43) (br 196 (k 5 7 0x41d4b44d1723b1b0a36891b4e4ad6198e4e57f43) (br 203 (k 5 12 0x25d03b5ab5572648f28c4895a8ec6c5fce46899f070a71ccff689865f98f43) (k 8 15 0xbf1793a9bc95072624ea6f390a32b5a24e4850c6e2208d15c485288adb0a8223b61505023903e8e652a8da211f1b4e4ad6187b2b53928d7e30c7363d0c4e51e33891344a156828a52d12fc7533d4633e0e552624fd372749bb444124531928cf838ad476364a49d9c85395a4795651b44c72fc4e522a0a6220a42c3a1f0427d1d92897568d133e0e40e3628d139cecc515494dd3f52e4a4dd3f3fd0345e72476362529bb44cf8385395a479561f47329546d112a90b0c9cafc56b1e87a5))))) (k 3 4 0x99214ad14f1b)))))))))
(br 108
(br 95 (k 6 10 0x1f8a2a6a8c9d2369912a2aaea46aab1104cd1e4e1fc9d64c944cadc48927123432de4a244ca25a712452aad) (k 7 15 0xa326d6d1112150e55c9d5114a5994e578a529e3649d4327b1d5564a83b0c8d10a4c94a4e8851741e64a42ab44da369b956a568adc27ca526d462958640c9b49c4da8c4dc956623631ae2a68a2850a3aa94da29545353b255bb2452a8a9280fe4dcf62296a3a8da94227032ad5449c9baca7a89c955a0e3432b29ea432724e9ba461f95e9b59875294af2851b6189b46d6ec7))
(br 99
(br 146
(br 72 (k 6 11 0x2b511aca625fa2690c9c644cb5fa9a2b49f28cbf296b22e49d90d0c47d035f852a249dacd7c2fd4a6592751a264ca42e1) (br 171 (k 6 10 0x9ea64b7d35292769fa6e999f640e37432769b89eab4bf81a375f2b2a9a76ad9534ed5b6495ba39319cc9ce1) (k 7 15 0x1a24495a8ed343096f7133d29384a788f0d1ada369dab64e3f91baf9c23ed1b5b94f11e56c9c8da52b73878a6593c15b594f521a19594f5219391b15a8d1727f28e8ea7327d78c8ab29ea434314da3a728ec9f32709945b8b32dca3ac9030ff1f49e7a24eb928cb76d88dd0cada869dc9d7e1124ed0d27909c27b)))
(br 162 (k 7 13 0xca529473910d3ee8eaa9928e8c39c851aa4d11322ea46b930cca1675f9a250a4448d0e8bb251d528a323cab1b1218d9215d539566460aadb26d1b8994ab71c2a8a3a24483548a948c994f9465b88eadca5509a2cb) (br 170 (br 58 (k 5 9 0x65cf4db50ca31b69094657e82156da2e4c325cb348a6c5c8a356a34e1) (k 7 15 0xad26456a6c8d2dce116e708f44c8cb28dc228d1a91034cc5792252264aa45496e909c22dd4d1245c94252c44a0a43611525b91aad448e122290a276a4445b99688e34c20b9296ea24c6cb732c8ea4689ab56126e91c46a2444b732c4689240cd25c952ad9e91b32d4d2b6525515a1e9523249eaa244ab4449432de7aa8c445c92956d34aa45)) (br 82 (br 142 (k 6 12 0xa324ebac6c1eaea96947430993fd44569463907588a36550a1568c251a228da6c8b91e8da228d32cb7) (br 134 (k 4 6 0x12264c6cc2a2e1d5333932cb7) (br 158 (k 5 15 0x5923e34672ad23ea32060f71f4c53345c5ba19f64591a4daa3112dc3aab6cb) (k 7 14 0x46d611a270943391499cc443a8c2a8cc4685319ca232d091384a19ca2298a5b8d29288a624465b9508fa6ed4ac33922331d2ed454d17566724e4ad32559a08c958d39888bf36e5b8508bce541c2b2b7d19244d31a891f44531524ea21d8f16d124c6f228d5732cb74465b7507f2a4e148a8e3a93e648cb2de5b65)))) (k 7 14 0x27aa92cd1d30c44d524da8c26d72599471115d475725350d54c6c5c53954b2c24e3d8db44d32b92ce220db1751d4c8e2b98d870abc8d3244dae54665893a5a8ea3f3d28d1327a8ea5a79569d4ae8a9444b9968a34e8b92cca332cad3ae142757232552658b93a9140de439973d44d5a6196655)))))
(br 87
(br 95 (k 5 10 0x9eab44c91b110e11c636165328e95a1fe22a50998d947451394e8714c55a52852ab5c325) (br 103 (k 7 15 0x9951922aba673923689ab57114e489325cc7440d468394b8dd94b2e5493946ab91d44d0d839474351d8d95149cd1888b92a6cb7510a6895a4c946aba7226ca98d89b546235511d1c2858390744d460c69fa451d8dd14ab91a4d88d8beaba9f474753993893a36ad265c325) (br 84 (k 0 0 0x0) (br 70 (k 0 0 0x0) (br 92 (k 3 4 0x4ec947510e9396e85) (br 89 (k 4 10 0x4750e495114e5861cc9d6d08f9398c68b849b) (k 7 15 0x451e9f47f1e63a418974fa5483a269ba2420c9fa28fe4aa141e52aaaab52526eb7a5a708fb384ff428c255a9499a26146362b5555149d956a514a4718ea225492a231d08f284fb56dfc8da23472269e9b7399384750aa12729d2b4534a14a63a4c93a56a5468c944ca956e236a14e4b72649ca744aa7aad495c2c3)))))))
(br 84 (br 103 (k 6 14 0x51b242e63647a0e324ab6595a555941471b47d2d45d2149d924c9565c966850c96582768ac92e636568c946eca65) (br 101 (k 6 12 0x7b2953919c47d469f26627c8fa0e8992691295464baac25cabc6d064fadc46cff1fa4646c5290253a8e7627a850d3551549528891a2c30c6cc62873346e2ec9122428ca384712452aad) (k 7 15 0xe67f8aa1fe7b4d8772bea18c23f5288f20c47942851550ea327c8391b4b48751a9c93a0628a51a64264e151a94a295672155651946491a2ea5448a9450d37a29c448992408e152a8c41a7229522998dafc3d93e29672ab17e3252a3290aad13923ec9518952155ab324e27e834e4ad8d956236630d25112a42dc4428b6214f74d64847e3693a0d3927db6b70a58d93e5b95ab9))) (br 95 (k 5 12 0x15f2428ed4432676498a2559324f51a2393d65d5b2ad0c399fc0fea556a722959327) (k 6 15 0x23a419fc3fc3f92f5f4fceaa893a11b47527afafe7f093d7cfe4f23a92bfc4ea7d7253b248f127475925c93eb324e59956cf))))))))
(br 134
(br 112
(br 86 (k 7 13 0x30c5fcfccf287271963ac6c41d864f56e6899eaf095659ae57a5c5b95e2bd2a58a744a51b4b5969392a6b96633cbf57962a324a65847cff43b2e969e8632cd625184b4f45b5a4a35f851c95176baec10e7fd2d6727e45966b128d3d5d92a25a32c9450cd452d165794693a557ed9) (br 78 (k 5 12 0x47932b1639b2678af54848ac4a9618c75dc6c8e93e5d9b2535aeb70cf4f4d748ca5579b307) (k 7 15 0xff0ea2933b4fd6d56e8a8ac6d070af244bf10633a8a48b1cbb589323fc942a53e489465b95611e9127d665791b1fe8fb2d76122b48b650aeca35fa8e4949924689a2f5558c8da865196f47132939462fd1f8d91b92aec4963689a2e9f638b7244ab2cc5b8da48b1ca32aa50a5aaf68a945b952588ab13eb12a4a36597e05b3ed6ea96b8a1147555223a9aea96192513292afcd734db295)))
(br 108
(br 86
(br 91 (k 5 11 0xab11f41c5dbf89192a934b23e83cf46b90a9aac43395e63a3713236bf) (br 104 (k 5 9 0x24a871d51323449d0e6b8fa4dac4af12526ca7518d689ad449d2392a0eb3) (br 100 (k 5 10 0x31ad2c9d434f45aa4e9acc581263710879a9362564eb107143906898faa1) (br 90 (k 0 0 0x0) (br 95 (k 4 7 0x12b275448d17645a3646ac49acc4a1) (br 107 (k 3 4 0x4d55549507) (k 6 15 0x49d1f45c454b15458593a629ac6d6b24ea8a636124e9ac9450955a8c1c2c52247d6f53c4b174754d50f432868da4e49d139a93b4d54d8a931264b192b1c12343c7c5f2646f2bd76b3)))))))
(br 74 (k 7 14 0x48afc939f648936bb34c68d815445d9a7499d8a3aed59324b52cb51938991c4d391869ced2349e2a2a33b4fe8a5466b1b15e4ed3f2869fca51746d230e32d5d894a5a57936bb598812c49b30d6a4b4b546da604158cb53d64c1c49d072149926d62308c93889b192b496b2734c61b08acb24b12152325) (br 70 (k 7 13 0x9fa7694c5cff47d2724e7fa7e9191f49e86296a1c9e9ab70bb604855bc5ac567645cafcee7e68581544d19a93b2145ac563e29b35215159385ad8ca2ab6c928b7198c6c26caaa848911245e8a42a6576698b729da2554a72dd920fab1344852656b07) (br 66 (k 5 8 0x4096250b0c18d6259b4428eb627cbb4764a2ed4e89ad491) (k 7 15 0x12d05fc6d32839949fa4668481345615968ea693e8e8b164c948d96ea6a4b351359392e5d4a11434d264565894a5a2c8933258e8b1204a12653e1327313258b0c58a6d762627920592b513251a0e6b9a2142b164858ace326268f1ec4d9a658942a318658902995a9d43a8ca1d4b11c481605619285b91e83946ad94f4d1028ec956a7d)))))
(br 76
(k 0 0 0x0)
(br 104
(br 105 (k 6 9 0x2dcab28451ac4648a3598cb28d625ba944b4a1589665b851ac51a8511524e6ba596332cb7116c916e8ba7d6246d2745c9f518a7b253958e26b5) (br 87 (k 7 15 0x1271fc9b23a5a636a99f67fa464e62692adc8f2267da8c58c1c7f8794f66a4d4753888d9fc3c9c6a2226a11e52d2d5259389f4d91324e89cf4795bab4227395844dc95575692748cfb478a5ab4858d83fc9c711629b3ec58c6d461621d4e3351fe0e9d15a51a361ca0e0ad93a4683cb5513891b2ad6ea5) (k 8 15 0x58c949f244a146cb713d2a88d26d273a92748d139a9292464a44d3f26b3d28e2aad2b61c6724789a2fa365b8b12dd96928ad32cb789a9428d623d891a273522725569669d0b3a891223aad4e9273fd0712735a4ab71795bdb55b11e83acc1cd3b35b2e962146593eadd2ece13e369566794ead07fafa5255adc2de367b11fa5aae63b2e2626c1f5922148125d3eb716e23c1c5b98ecb58865a5d632869d88d2dd3b4f87f2f9434ecde8fc6c4e51d5ba37276d91746d272349b112558e68a8d24da521cca526e3e83c9426d5a6487f234b74fa731307d3f936cb13f1fd134da9d46b5)))
(br 90 (k 7 15 0x2b4569d54d584b08ea1d6828aa045112516f1520af2911461b4db102a3c685195a75d0865c4ca30a920546adbccc44a8fa13b33e4e9a91a4dc954d4e507478954d49326c4da2c7fb4cbb6586d272a69f492981a6b22955b946b1) (br 105 (br 82 (k 5 10 0x23d525d9631b166a304fc6c6f58a467f976cb07f91a36afc1c27d5f65a9e3f94717) (br 62 (k 4 9 0x2dc25d27535794f56e5496295) (k 6 15 0x163254543889a408a2588b1488b116226902911e84d4553d3c8969c5529509a1ca2a468c25522a2c4a9162a089a911552a5d20e2c52a651625398e122955b9b44d52583a723fc7f518a96591e75))) (br 93 (k 7 15 0x26a5bd1f3ac6c50d278dd847d8718dac2a514628ec29d09529d5b8d93b4d08f9ff3b0fc7fa1c751649d2c240a55472508336d1d5193b39096d94a94f4b14aa4a4ed4d9a9352d251a5a3c8a948a54ea147434d54a5a49128d3b0711b122a0d352a28a96a8295b891ab7162548a950d222aa6a45ce650d352450e4d54a23e8bdec54db5434d4eacb) (br 81 (k 6 11 0x234a12ccbf27421c6d3893a4689d2a8715288f4dab4b70bab08969feaa9d49ecd49a93549d4240c555a25a9ad058126a8f8aaa12452a0fe3d8d21fd0e47c7f3aa2e712554aa9) (k 7 15 0x23c4c6aead2dc1234ba55962fc95569235bcfc4d52a1fd5a47a2c398c88e3415849aa72b12d94d4d531ab8871d4a5254fe27361504b14c68a2548d48c6c5f9264b9363898622675255155683dd352d4d5155bc9c24a489528e8daa5478588bcac5611664a8f4e88a9134d543a0af29e8f2b09c441a265fa7a4ea849ecc425e6a07b9f33e4e46ac55a162ad2356ec7)))))))))
(br 138
(br 104
(br 90
(br 137 (k 6 10 0x33a536ce8fce458e9a9c93942a4a2727d5193a9f11b535399aaa25fe4e4d83e9434d5bab44969a4e95ac9) (br 109 (k 4 7 0x2cd2716ea893693c7d35182fb) (k 7 15 0x47ccb49447d27929f66b2369f8aac6c277558d9f4a12ce6e9984dab4b3494c9938cb26cb38b9272dc5ba6d2532e3e24e7f4d4b726d497da8c4f8736495a28460a371f11f5569a60aaefb23f25a5a54afaa2708498fa8b8ad81a3ea30b7a6aae5190ab09966095a959ba9e2924fa8c28c895baae60a55f767)))
(br 78
(k 6 12 0x519c249d133ed1b67986af24a89b2447d4692939445259e81d8faad29626c70ca8bafa50a5a0a39114d445464392a6da7b2d09351a269ea864e273134f66ac1)
(br 86
(br 96 (k 6 9 0x65095aa8a4a127a8fcb428d3d5093d4453b19722222a34f65b2709ea47279687a7103fa86269ea5b35) (br 108 (k 4 4 0x4d451a26c70ab3ca26b7) (k 7 15 0x15f9ba4a898929f67f4fd36c92a2319369a91b4ee4e2551318d3561840922954f5132beb89e56e4d49b28d66af26a23e36a2e93b24a896f550e2cab4ab696e93cb4a10f488996929567a4881eda59126aa1326262b681a6ca6a23274d546c7)))
(br 66 (k 5 9 0x9caab3d1b4509f460cb4c9096abc89b4d6e2858261865d549f9e99295) (br 62 (k 6 10 0x34c910b750828adc7b24d46c113744d3d5babcab1828fb2c4b4655192a16670c5cff49e7a3044faddf68fa26a5) (br 58 (k 4 7 0x142c10c19e8da1973d255551963aa5) (br 54 (k 5 12 0x4fdae899366992e48adcc3088b12d72451d5babcd918625b1d5b992a5) (br 50 (k 4 5 0x304c908327e5a46e3aa5) (br 74 (k 6 15 0x236d32440936bcb469d5491519552454e528a550b049a93d1297da7b1d5babcab0b78e9221fd35609b2c306760922cb186c9) (k 5 9 0xaa8b74f9933d2964e4c99e9b649d1f4940d51cb42ac9345d3b9e90e6d9471d))))))))))
(br 112
(br 146 (k 6 11 0xa6d54652353d0389132d575224f8714b46d4f6724b55d4f576a509552b6444d71489134f87d4b6725d92ab5) (br 158 (br 156 (k 4 9 0xcac128423ec12ccbf2c8c4cb4e2b0942a5) (br 101 (k 3 5 0x9f2ec47d064fa3a95) (br 82 (k 4 7 0x2aa45d27b08e2c127cbb) (k 5 15 0x1a65f9869536453416bced855961575a0b2295235ae0eb3347eaa0539443db091a958e976c1)))) (k 6 12 0x5363a6bcdc4e94b3932d5b53c6ba73130a34756a46818313999fe9fa774d4744cd414fd4d609971f4ad5415252a56aa89)))
(br 100
(br 146
(br 136 (k 5 11 0x2ce96a9c9cff40d4f17ec8a973714d4b57da5b22baccd451fe4ce3f3d) (br 72 (k 4 9 0x2dc9b4a8ba4689d23723791045c45d4ab2271) (br 64 (k 4 8 0xad23435194b72b29eaca713623896539) (br 48 (k 3 4 0x27a2e9c49d) (br 40 (k 4 6 0x4d6452a9e9272dd3ac1) (k 7 15 0x42a94564bf44d8e3cab45a90a5292a09d32de4351a44d0c756904bcb22aca551a15a429762354a53d7ce21b65faea89dc412ba9a6acbb112ba12cb992779103296a8d21435bc8b21548d4a88212aad2eca309aa538d664e27aa528ca72d5a60aa61a556ec1))))))
(br 158 (br 74 (br 136 (k 4 9 0x1b251c7c4758950545afa3ea6ccd17) (k 6 15 0x504117acadb274d5835754460996b719610e4285d1d485165860b24d214e665e2579505825e541508a232cad166a34d)) (k 7 14 0x32c446669f850d35116385090b4d93850aa4854b8a6a72d0869a890247cff55d2d45d3388aa54616bafc5d1f44d6d4d4b6ab23ed4ba6a8327608c153499a2f116cab4117c8b0481685511fe8ba671156a3423aa15e54124e89a2f5729b7f323895ad82a896e1471f2ecff4cc50c5e221524d96ea1546729d)) (br 86 (k 7 14 0x4e5415c51126e89a843649552e2240a6c28241e0902889134dd1150aa44448250add5114d18f398fa4693a6a968a91e4549356c98e52f624e5356090331ea2710bfc0b42a19b9274d6276d15d5466e2dcb6b048e97eb4a96a10bf9ba962fd4b9cc4551aa8a1305515b6279111d9cabaa8a6a1c65a304811525ba86ab8508198f672c6bf52e6e26ec1296a114b9bc46aa2db4d46ca5aa299c463f79) (br 74 (k 6 15 0xc15d42664cd719ba77c123e9fa6ed4a35824dd3bc09796054247e8288d34183378d85b9a6c12469aa8a231d16b55e6ea2db460b0288a068f9032d) (k 0 0 0x0)))))
(br 168
(k 0 0 0x0)
(br 90
(k 6 13 0x5847d254ad4942cf3747e3a34c8ea56aa4744764e23640a456e9a91a69a569216e91255399292548d294b41fd9e639867f9593fcc75f14b9b9f689a4b2713953439236273556b04a9)
(br 96
(br 86
(br 154 (k 5 11 0x8dd348da476723aaea9b4b18d1b36d1d4a5508d75ff2246b0aa0c4cc8a825364e536273d) (br 147 (k 7 13 0x46cae8bfb691bc291bbc92a4b722a5cdcfb29b13052a46a19b9599fb4ac89635754da0d84ac9594eec66b97f6a563476c215f61d435924c52f82655069b3d25a4b7220c51169c88b5ccf468aca22d7239914b69f25) (br 84 (br 182 (k 4 7 0x123075508cb39272aaca52d0a14b63f3d) (br 158 (k 5 10 0x8d3eeb240a23332823294246c7c55ef69ca232d1118fa7296e94204ca47d114688d4465b89) (k 6 15 0x382412469ba22a105d5759553682cbb4a148619265d654755091a24699d5529697136111a17f37aa8d6abb5924d2389e44949616a4a16b6ab85252d291f4deab79))) (k 7 14 0x1112ed54194972ee9c4f6aa470cb39047aaa73cd227b911332e4425513aa8a4526361763e9492923a734122f2d2845f946223550cb4937abaaab6127a96a536d26e96a7e9de949ba5299a77972e89d91399a4a4cd3723d7f2247d1318f5f18eb6e5e9e91896cf555081e9e6e9ea7e89db59148f124dd234952d4a489cf45192a1468b3ed8e2edae67d7ef68d))))
(br 74
(br 146
(k 6 10 0x1a634d23186b76bcb496a7a4e9942bc39a52a36ba3435e4e5ba444b5a65352d5b96d2dcd335c6be9d911a72353d1b55)
(br 158 (br 101 (k 3 7 0x33a2669d54bb47535) (br 167 (k 3 4 0xd92233351460daf57) (br 57 (k 5 13 0x1a531abcb32aca8555504afa7e81a2e9ba3ac4ada6991d93d8454a6a57ca98fa2f111136baab57) (br 200 (k 5 7 0x13340d17127af927c1a0634d278bd8481a76aaa2f57) (k 7 15 0x2fd1f0ba468ea9aa2249d335051fa69414b40a47d0e28327c195b8bb5c50a822c727b095f45e22bb0bdaa5892e8aa4b4c64451a2c2a0933334b56e69d545851150961446ab1d1352dc7501459283c56b896b5f522ed2d55f1a26f61446fe266d7b18752ec8fd7cb7aa8a15563ba7))))) (br 170 (br 105 (k 3 6 0xb0a068dd2d672db13) (k 6 15 0x4b4bd8ce5f976a7a4623eb6a8cbb25caf2cdae6da3417b5954fa6ae333474afcb46348d296b91f4dd1361adc2771f4dc7da686dd356d468a6c7e5aa9)) (k 6 10 0x5048e97e6bcdc4a5236bc4c8e88b52dae4752d2daafa34a6932b78f8b757c96867135374769a8dc9df62669aa46d72362749))))
(br 146 (k 5 9 0x16e698b32d0f5551228d0fe3891a5b8ea939f46ba5a35c96aee4e0a2d72ed6e2ed1a9d) (br 164 (k 5 9 0xaac755d11d5fc61b5cbb938bb4e66a5ba7463843922c71ccd72ed3a8d) (k 7 15 0xcb58539418ea272b0a84712363a5dcf4584cb2ee7a48de48e8a331cbaac87d30c5e541a6ad6c481ea8459b0b5ca7dfc54b12b696f39093adb614453950c74bb2726da3a5d9c67a9d1a6312d33e8a1469522856f55)))))
(k 7 13 0xd330c176598fb119e89192a9452a84a08a15067a9a93548d278896d4d63629b1f14db3cdc9ac4d3d2b247d3326d359ec458e444919293d21d256b89394abb4d5662233d44d6e223270acd8571a6862488aaa5b373ed3d88a345353d508e288cd448add7ead)))))))
(br 90
(br 142
(br 144
(k 6 13 0x595791433ed375b652b293a6ca848917f2fd3f28c851a69930448e7e99a2ecba194332e9e5856f26a8549e6e2a2a6db49bd860eb9)
(br 109
(br 146 (k 6 11 0x1049a96e595241d495a4a52b910346d473fe8659a3e93b4413ab2b064e4d96f610ab4ee4e4696e81) (br 125 (k 5 7 0x1a250a8c2e5492564e46b04255a244942a494eb7) (k 7 15 0x53adc53a8cc132e863fccb48eb6d112740c4da8c85a1896a524a545b09a2ced0d914d5822967f4d49b1cd96b912d4a5474cd3b47d23a196e16f1f3fc976593f8dd5465d3c28e8613ab916424686a1255356094d2ad6e1365bc7d1b65d2447c5f4ecff1124aa34471568634495252b9a893b285512ae6a4d9292ad6f07)))
(br 95 (k 6 13 0x61c6c5793e6199ead28c47d3748cfecb13a1ca52aaa922c9292dd425692a4d596c104ad958d928bcc94fa569422ed1749e52a8b848f94d1c2ad19489a487d112813064ad9) (br 81 (br 92 (k 6 13 0x52e0d6da5a062964ed1284bb2524e92e93b0414a4eaa28b9fda2b095145d02c926c938a14950ad3) (k 8 15 0x125524a115559cb39b91e538fa92b3cbb0394aa524ea9219e699d49d2dd4212640ad6d0a8e9993ae132c50ca55ac10a7508fa3055a3864ad9151494413052a56b24bca8693907a49492bdf68f86c91294a668fd2d1b0c92de9a8da872736a3852726d3ac694b59e53399b8c146c5460e99a3e8dd2c23d3fa1a3f271792b49da1a927d8fb64c0c1255a3f9829704933a252a25ca19672727f0311e59c1c9394a4dc7e4a47cd345c9b658974cd1b13657c0d4ed1)) (br 74 (br 172 (k 4 8 0x2cac693a44b4468d44a10a4a2ec33453ac1) (br 179 (k 6 10 0x554ad142a493a5556d28652c12e4bb10311a44a5d6e25d4ed11a25b95a60b2410b3f3f94b8d8b74b976cb) (br 193 (k 5 11 0x929977963493a772924f512251f1a27091b41ccb27c7232cff94945d09432ccfba88c14e9134b) (k 8 15 0x59993252841968fb4491186e11cde58d276584afde6865e5f64ee4a8fca45c91f4088225d276896d554d370d4423eb741ccb495a25d9868917250860d55a26056992ac20e6922dab9384d158459d26a252470a7639d084956161966c12e4bb324d14e8b92848d96592b45619485b996d144d2c4ed35838b0d1d4f555452252992a3e4948f524a12cd1f1a2fb0b0b0d825c976649a29d157a120e7dd448dac329226979f10732c2dccb2edd4b1a6ebc93aad13b2568907144a1618ad21459a6ebcc949924a4cb4dc224b7504441245176482d126648e45b9669d6358391)))) (k 7 14 0xd12844dda31b5854909d595a26cc941594e55a5bcdda226ed1b085bb44c334cc99296d5085696ed1a48546dac88d93266ead32c3266e65943611b23655a65d248920e8f8c12b4b7a4996d112927582a6a3647d96b91034cd2349c91d0d1f2cda211b93a87831a25cdb4d360883b44d32ecc332cb9325225948dca4d970c94d74b))))))
(br 150
(br 146
(br 112 (k 5 11 0x17148d95550a4bb1215351e51982411623a8f7492423cab2519645fab2ad31a58a46d1) (br 104 (k 5 13 0x28c7353c65afa874b31c29a67d1cce214b76492256c9d331924895b0329a9dc1cb8a7723) (br 108 (k 4 9 0xfa5d92ab11448120e9dc8464b045f982ad) (br 92 (k 6 12 0x12351d272342db27234d35268e56b042347f6daea4a97e56dc4a5a446da965f9133119651d3b40e8669adb21) (br 68 (k 0 0 0x0) (k 7 15 0x7d08d3eb5232c8226a92754e4938fe6988d2fcfa9116459522a6aaa46a54468eaad03eac565208950c42c4fa511a4588ea810814a8d3a1051589b16852a910d42c495d09041f475589b651dc6f2296b11e52136e62305214c4b212ac10a5924813acc55ac9))))))
(br 104 (br 147 (k 5 12 0x4ab04a3d0c8f28c4a89bd35755251f4c5463ca86ad0a3a196ec92b26d96339) (br 139 (k 3 5 0x15f2c49b1464fb4ce1) (br 145 (k 3 5 0xa198c83cec9cca4e1) (k 6 15 0x1390d3c98b136e730712252d6f54cc74cd4faf8c62455f6cd1a2bf4d4e53641ef631ca59b74d51d53a19c31f14352d5a36d2303)))) (k 7 14 0x1a69111fbcb2460b645d495408f2c88d92c879282d92088fa4ec1246f2ad0276e2afa3ea6a2e91146ad608bf28dc34922428c47d499391a69d1ca18fe2fd57939a69160863993435349528d5a252a0949a6c7c486872345d9609add4c1328fb212eaa59b690db4bce7490a3e8be44b6a468be154983ae433c35125963d91e42a725b8519d55a23ecb41cad5c87d2b5b331)))
(br 139
(k 0 0 0x0)
(br 162
(br 146 (k 7 15 0x1d49f4e4948bcac2c14a4d92e4ea2e8b14a49b366fa192b13673a2c56dc69f458b7226af29492a5d972162971636f40cc92ef1a2c58d564c796729d68b16373a162d1324bb2e6fa8d1fe818b140ee22276f2367dd2c56e3689e4e8e5e55f634bc882989a2b116298b65925dd3434536266c92ed392439da18d1468a52556e9d) (k 6 11 0x121545413045e69a268c14e91a4e6da4e5795b48d94a46d12365b92148d925d90755d21a3cc44ea2660a7349))
(br 166
(br 160
(k 0 0 0x0)
(br 146
(br 100
(br 109 (k 4 5 0x2e44eb4451ac459996c111b31) (k 7 15 0x90ade9dc9c2e642c1a9743243350b99094689955a5cc424f65364b9908489b3212b4d14a946263213456249d35899792c4d9acccc9087db2931bc899dc531345626c90498965364b190899ac4d9ac88fcfd475fe965710a468fa2688f51cca89ab2b494b44d59688b4d2ca344c208b359609374fec252d131a2b198d7c52e62b0ae24892a3456234626136c4b4b3f51d332dcd34d64307))
(br 93
(k 3 4 0x484912c4e1)
(br 86
(k 6 12 0x12740c5d3fc609b268922365c22e8d930c9126ac1bfd2c60922950c1bc9b244d644d52760a6247d316892970c4c608492449970a62bf)
(br 79 (k 5 8 0x46cff11e53b3cbf31c5194b8d8db83a267fb4468b644c946b9) (br 72 (k 6 13 0x12129290ac45e52952583b14c417e7d2aa3516495236f2a4b8489b448997f8d12160846de549709a37f09d0e52a908b21957916521708955c9a371) (br 58 (br 184 (k 3 5 0x60b6d312c4d1) (br 191 (k 4 10 0xfa53972c11a499224d92c4d1) (br 198 (k 3 5 0x9a9a6c117244a8cb1) (br 205 (k 4 12 0x1466da42c158469264894c4b1364d1) (k 5 15 0x1b652d995b55589a42c107d2744d16583611a40857299225312c4d928e2e94758a26d1))))) (k 5 9 0xe1609a61edb2950e134d82652242347d60a62b91438da3e7f94b93a26d1)))))))
(br 144 (k 3 4 0xc91125cd5531) (br 147 (k 5 9 0x7da72d12265cdb54f16956e8eb1a727dd242fd5a5256f31292c691352d9337) (br 148 (k 5 9 0x2722b6f2d11c2609125c96268db42b495709a355156689b331) (br 153 (k 4 7 0x304e11496096228f796897970c4d51) (k 6 15 0x58c12b6f1a5a51fd5b2f2852daabd2c7dce5a250d63555c14e4c9608d92c49be35799885e5a2a4d1ca4d8ca4ce4bb7089bb44c6cc6a31b)))))))
(br 170
(br 86 (k 7 14 0x46cb6d2cbf5645fcc45b696acc8c1a56d2de36838c99cc4cbcafac68cb33e526c9121b2e1392d6cd4b750ca1ef470b026c9136d2526497696ac87098329134d92258d4a9296344d224d95f870a63291c2752244c96ed931a6c913a53262725) (br 70 (k 6 11 0x174c12145b652268c9134649f4912ed622c4d1135292e4ea4487d244bb2273a32426b8459162d12ecb92271b25) (br 62 (br 198 (k 5 11 0x64b05391c2be85b63da5064c98992a4e5625f9b725) (br 206 (k 4 10 0x13148d210c958a622c9c25cc95b5224d9) (br 146 (k 7 15 0xe14c5814e52110258a96899b6909d4648b4322752c529609125c8b94fa7264cd490972949c25d0e12e53e3852148a7257d7133d937d26a9485ca7c5ca629119ec9beef44fd3970972b8a421729f1729119ec94e6fbad) (k 3 4 0xc960db539)))) (k 4 7 0xc16749b89bb44eb254e45ca7cc9))))
(br 178
(k 7 15 0x3aa96bc8324fa43254e4c91a2bc96d9885f4b34859d7096d2445bafa77471614c4bfdf6be67a76c919290dc41658264ce4a393e9c832649678d929f4174c15c913689591925da732757c64a727f0a36896290a6cb718290cd46493e5da962e32726d43a395f2ecab9aa736d13b4cd9233e8e5def423da25f8b16db06346278d091346be5599e4cdf64a9d)
(br 182
(br 168 (k 0 0 0x0) (br 146 (k 7 15 0x27e70d1c9fd2d2314ba3a473714b55ea6332abd4ee21b73fc689faa78315b9fd7c69b3cabdc68e91cc45daf6baa37292462ee536902b696a9de529bf8c1182c896268a624fd7c2b6f2e14a68e384b14849d5d82b6f25cb22688d998d7d93352be61ee22245893a569128d176865fd7151e6e2ec644d1afb266b5932257d92989a26456128659b453a1f4ad57d35c68b39491339) (k 6 13 0x27c4a68f892ecc913e5d99210dd481a0e384d916356d47a5946d18d8689b294c6ccb898e14a6462531b93ab489a4e25d290974a6371348d2756992c1068a74b158e36918d19491250cb350a9339)))
(br 186 (k 7 13 0x304489765c9132529289a624e64e91a523452353d2744c89a4f49d68b332579364891c2326267523ea19495858dc79a13674a56561364ac976c6b8491bc8e1364d159993ad292c49495675bbd92ab4a4a621f698b4aad129a3929bfae38f0d9568646caccc94844a55a4fa72909b64b7d) (br 190 (k 7 15 0x52d5a5caaf515048da46938ad2c583492923ece42c5a244867abe94a629ad1c3044d226b298a4413491104b116583392b24e6be2b2b136d21b88b167b24fa19248a6a9c9f4ba3689f0b31f5225d992449215cc9c8d1569b272559124cadc9c957354e8e126c55d275ad5f51d23b0ad34b1e493a6a5b8ff48d374d5394a5c2bf13a269b244d646ca5244b4a4e8d964c4d5b25) (br 194 (k 7 12 0xc1112a0ce49c96f5e66b25584526fe64ae29cab2949492732729247c4d292c664ad683de5254c66adeab468870922ad92a627d0a0a631b55d0756982525419c9274dd392f3351c2175355f96989ab64b8d) (br 198 (br 146 (br 86 (k 5 9 0x384a48ba46a6abf24e94a72d7a629ab124d6d313) (k 6 15 0x26cb7163352525884c922754a4bf5c8d12c92a44a346d912d692a5f8f45885da35354a9124d047b44e1b0af298a6a9c9744fa629aad29c9b46099298ad29aa727d)) (k 5 12 0x16949d291f665a0e56de45d82856729e271b56996839829cd24568fb31)) (k 7 13 0xacde489364489762dcab236b2566d2564ba49c9b2dc5d526739d302b4a4e9483463683a5293ab6f2139324bbced65699285e55b1b11b56c9d23494565793655ac14e69298b7b352f29c893a26ad4e69298b7b95)))))))))))))
(br 142
(br 82
(br 100 (br 139 (k 5 10 0x27aaab04d124551176609c46894253a6c9e946d30b95868727) (br 67 (k 8 15 0x5452734c93aa36511e5fcd4938fb8fa6e8d9ec32d25bc8d32d91e3323e93a36db1a693aa2c78d19ac8c2ee8646d3d6994b4dd2d4f64e50d394f6a38325a9ca7a1a27b9ab1e496fabb8b9345254f4a89a23466adb5df36545779189b1c48d34d274f49ed4707b90e248942608d347a8b3b0ad1c5825c8c2c08c750aa2489a2266a1cf4a352d672fc4894e6992f96172a32065dd9c939f73d2fcf63046160465544d12849129cd39d89ba731b40d1f26e96c9f075f) (k 7 14 0x8f31cbf29c41c9e2ec71329a65392c4a8bb184c1518f25f9ec9e8d1305463052a3c97f6b27a4a8f25fb0c6989e9c49eaaa952b5821885cd84c2c08c734d42a889f9a6a34f4c7688a19a32548cec5692a30b023889ea54ad60893cf4952fd4268aa250c9fc9d5134e7783))) (k 8 15 0x81285b65f996bb09e9ecb728c519d4998883d194c250b1c8196641d25207119e92a4b546d303d236922651712a585356d9d46387f31ec25c9854226634cda3f98ea110345da663a35699e851b4d3516e69a6a3e94365184515425cad25bcbb52ec288cf6aa52cbf36cab21c3d09d439568d5564ac102ea2aa34a1639973d68582ad25a939365b8de4796626a509fc9a9c4b294327093cf461245468d156b76083ab1aaca7a51b048b946b92cc4f956b76987134c9693755add5e32c7da4e3aa2e32ca143cf493a2e32d0f590ca4688d43a2ea363b4431ca72ed5a2ec7d2b4d1839862656e146d11436d90e5189a2cd24a1cf468a7a7d13d2eca728e86ad60826543490a360ab4d18d852d0e20d46d11a2559333d888aee45555a4aa8f2b4a046128649ab2910c3aaafa5b87ad10521eb064ad9))
(br 105
(k 0 0 0x0)
(br 74
(br 93 (k 5 10 0x28693b0c8121cb70b79e8c12464ac910a5f98261936b912d4091a2528d27491b0d823cab499) (br 87 (k 5 12 0x12d275a23c9666197eb491aad1ae5fb843851ac1) (br 96 (k 7 15 0x1554b48d135386aa40897215921477546cf452e5a819069392e28d1a7509764986499b65997e5a4c94b464c9464a5a39938619b65f966630ad2725a399a85095a53b0c8ba6a93127b4a04e250d27192509cc96b72e2a6aa29925d3f8b4a5b4d1866d98d715b85389351944ad6e43d70a7499) (k 4 8 0x13ac92dcab264db15a479565bb44e1))))
(br 70
(br 86 (br 146 (br 68 (k 0 0 0x0) (k 6 15 0x1a34b214bf175608f23285998ed388ea7892c11e499384aa42cf46895e638f2384cf164bb31c9f1e5467519379)) (k 6 14 0x1227096e68b645197e59b04aeb1c971116c9c2bb1231a2ff4450e304499e870b04d9519d4790d92eeaa65176579b2518f2851a2a88d95253d608bf1ff3d2ae22304c93460f35)) (k 6 12 0x1933d27ab91644d1c4651112dd215c9b21736d1c5914f5833526a26a26b04c92ccaa328ead12249eac285172309026883a90a711341290e1c57e9eae58325))
(br 66 (k 7 12 0x444a126c715d8cf57ae429c3d94f3d508908e23fa843d4b57221c9990e3d16653944c992b0488982648fa5354244b64e10c9b086532460d545099361a5ab2182292846536449d82c99e8cb32428592d9518d933cc32bcf2ad) (br 86 (br 146 (k 6 12 0x4d9c2a35646c98ebf063a44716c902364c7688d970994aca7a5f8a424e9ab04b914da4344814eaf21c42c98224a75b2c90aea7b91226222ad5d4d702445b138843b6443b1caf2acc32dda23659279) (k 7 15 0xa3364bb26ce11762ccb731db231cd9689516487f4a53d38582550e1a5923684ff2d26cd2eea5b56105d609365c8cb70d5465518938e23fb04ff0af2eca7285c24dd54aab44b90a4659e8f2751a25ca22aa86c946a3db448cffb397f790d9a5af35556686566922e5032ec4ead2aca8e51b060e28d591826cd2d279b8285825c993073ecff49e7b35)) (br 146 (k 7 15 0x894d622bf2dc246bf8896ed89ae71684810510d479448522c8c732e042aca36c95e63b446196e30902b09a2c92ec32852288bb184912dd616489131ed2b91722c39104a3a9c4290d4389644d344b9288b91b6710e3350e3591e93d0e23466a3dbe992c1) (k 7 15 0x2dd3d27ae1364c91367094dc289a9e982d11a271055609b2bc943689f44d96eb90d135c995c8b963851b1d927084f6cb116c893936b938576650a15a67a5864e2852db68389fe48c9e921465d98e31d0c5368690ac24ca228dc9c51a6d7220ea170849d421eb05a2345b2750a8ae4d91a2649b31b2df1230ccf18e93b44c93662248569107c8b447f8b9b6d2483a229ba6693cf582304e13267335))))))))
(br 86
(br 154
(br 168 (k 0 0 0x0) (br 150 (k 6 13 0x43a7670ab7435242cea59d49d60962649a29dc1caa9a299975535f65554d818fb40e6e645553460f290a32bcbb838d97f94719f4b81a671114b5654d9ba9327) (br 108 (k 6 12 0xa5ec45d444e157523226a597e182d72937f51ccb7d1a22c57e89ab35517eafa6e6348eaa871444b11893e1c4b191da438a2263547689e438af25d55944c597052353d824f51327d4f8897544e62c9) (k 8 15 0xcb5d98eb11c5114c49eaba65a469c9395e6fa2537ddc8a3d74a3db4b6a92ac8b1aea74a38a3ae9d444efe659aea3cf72211bc691cbfdec63c8ccbb48acde42ae34292553282ab14a6aa4f4392c45ecea588c4afb2b9153d234a45560653d4793a2691b1c2bf226b902a7b3d1ac124e91a260650f53adaa534b44d5924f3d608950ea795555ed113a40a62226d1645314458e32238ac4c88b288b638d27441ed293cf44f58db493b9937242a222c53d1880a2fd3d41d1b2399691de49e93b5913b3960b244a58257842aaabb1e8b11d4d2cf442aec99aae36a5ccae1))))
(br 168
(k 0 0 0x0)
(br 158
(br 146 (k 8 13 0x65aec89a3ec725a46c4561272599722869cc0d1f44d8e25aa3e2cd72cd5ed1176639361764294a794b56e2baac9e4654b62231a42aea7105d3ce95915a6c25a42e9e52d68b642692744da2d0b2258a224ecaf90ea6c4493d85b2c923e999f689899a0689e4463a674f14da59768187b20757afded1a18eb7a969fc7d332529cc0e8657c7533c4cd1356ebe2ed0e5599f59147325615fef6a7d34ac831649ad5368f3b93b04295824b8aa6c8a520576297274ed332b31f3fe5ac8889a3e51e4e99b0428d82bf29ea5a8ea1a3e93982bb3451a22c3fc9d330927d9fe32e66bb196ab8da971821331f4ed275db64cae1) (k 7 13 0xc7a1c0c55582c8a826cc1ca99fea08c168452d04d13868630460e853126741839295acc729547566731f070abec1ab825582a0972a957cd95b60e176e12a6731722ea1aba504a0e55592352a57d1754d477159550559528b757c2c6a99f6c73466f033fd4329eadaaf17aac441f6caa9485608cab054f4ab0a183ba94b414ec386eb47a194745d756167327))
(br 166
(br 146 (br 137 (k 4 6 0x252a3a76c131c609a2af) (br 172 (br 68 (k 3 5 0x96b65552c48d) (k 6 15 0x2ba96838e957d5a5554b562c10968aa329c5824b93458b1c10ac158b24af34417b93df54f5a456d3b53e4f2d60893a86a7b04d164a7430549332beb44e19692dd2949aa8d1556d258442ac592d9)) (k 7 14 0x12e45a62c91f68da06c10be32aec07fafa7f7b27d925c9033858265976a31767d9fe18e6cd6c46ad25bc6d431ff3b9385f64e5baaad950e06274a331c5764afc384949125ca357e1a28d5893f50cc1146bf64eb42aa96b84d1579472dd112fccb5d893a077b155bc89a47e52e132d825fd471c3550a45fef64fda4c4cb5b216dbcb12b0a62d932c65b05934b))) (k 6 12 0x4c549068dd6f298a141838547c912c4cab45b523f75bc92745e929520e2675f1a2a5d0c5490a32b863e40ca957d43888c12a62f55))
(br 170
(k 8 15 0x2ecc71a2a3abf0728ea5d0d3913625c6caecc7a1875224c95c4914c5525b94370c8c5ba76918afa3f752fd8352e8648eae0a9b3962c13660f29068cc672ab8c13460f1716e58e0e7f94754d314e54f2fd4b8194ba1857e0ca1a1d71919374c62f1114b2fd7650d131d58e519a226cc75882457663a6cbf1763f98e5fd0c5fa26b76c858a865bb65925e4d94a42ed6223a52a789fa6f7963529b6a3428d4b3a89a235621d4ab18c55655596ca534360894af63fd2c9492ac696289ccc22c9558a973f2b25fabc25d4b4cc94c1d136090aa31334fcaf28d822bca35fb6459ab222cb35890e2c48d999f67f946bb70c9541)
(br 174
(br 146 (br 112 (k 5 12 0x20852519662492240b044397ebb3445f9826ca263d0b1224acb664e9b8b1364bb919ff2d) (k 8 15 0x2c57532cbf0b15c56124531baa26c72264398e5fabc4da8c948b144d596392d57b4481981445614c4c73464e2fcd13f92d2bc4c96248aecc74d879174a51143d1572d5bb64afa2240cbf05558af3755658e26cb727691cc561286a3c45b2c92eaa597e8989fabf9153c43a532326ea4a7694ded1a6b45889a3a9468da19132fc5523423475bc89a1b562295b2310145f5ad1d4c602ef45faeaa597b4ed63a7143b8a7e28ccfa3947de97552cbfd391c5895f1d53a6cd3c1939158ce64ec1)) (k 6 12 0x205915c4a588d51b04b152531324d93847085bb66622c4c15c888b65a22dcafd0ccb55d11616f2a51756d585bc8c93466285))
(br 182
(br 146 (k 7 15 0x1948d344a3947be8cad918d51db2c915b40d23206b7d4d4fc18b7d4c5bea74755cbfc888fd4caf9c3471825dc8e9651d53bacb45d6a688a47690a3d2e6e52e629fd848f9f683a462be6333ce1a394b2eb27a1857d2d695be6f5915b54d7544d43819772915e2c475635296084eb1d03649c339) (k 7 13 0xafa4ec1d0d4f55d4152454e3e91d2c6099245286a4a82304c9346464fd37c893e448a1b04a965e54689926c92349d2960aae658c730ccf32ca1a8e5491a21cb160e4694a4ec122ec938450cc78faae8bb64eb75))
(br 146
(br 214
(br 100 (k 4 7 0x9cb1cc103fe4ea1b056359222baa62d9) (k 6 15 0x4c53952c94dd493a1c609c3135642b298ac4894a6ea1e8b14a6fa16268d6531429614c71a8d08da4a73b9044d85315651ba504d1d58d5858268e446395e0b70c5115fa97615d4a3d65b279))
(br 198 (k 6 11 0xbab0689d852d32289d253914658a269b1499691ab0ad22c4a368889b1d924c5496cc9c6c97e4a95e5dadc304d12fca349cbb46a725265ae1) (br 190 (k 7 13 0x292ac93ed727f715fd391764b5a25c8c733d929b05dac44dafa5244a345fd2951db25c8acb6592b7292b4ac221c1c6b2a4a72b1162679358225b91176f2448812b29ca62b15e59266d7f336bfd644cb73476cc9c6cb4251cbfbc8d9328b12251a53d49b88af28e6e9f8972eca32bcb5abebab12d996a5217e898f6c22c4a32be72e1) (br 172 (br 210 (k 5 12 0x29693abf950893664e99a4683abf5b089cacdcb8de4709a29c9925d0c1324d1589128d) (br 218 (k 4 7 0x14993b125b9c3950c7589128d) (br 222 (k 3 5 0x449b37f4dd79) (br 226 (k 3 4 0x137292d927489) (k 6 15 0xb1364893846caf244a94d0912bcb322f6bc9b2c8a7244c9ca499644a735f2dc589336cb872a450ca902c11464098ebb589128d1b25d18e655b2d09122e93bcd))))) (k 6 14 0xb1baae4d1093e443fd3340d62da9b375a9a46afd245c595c1b6a5f84cea6a7a7691ac5b52aea4de4d9bada460d95b888fa8c89ba8e15fce456d6f6055fa4af34b)))))
(k 7 11 0x304eac8dd4a55f595058e552a40d27ba9755293747db55d6b229672d11434e63e81a4e8ba0e16e70a869cc7c51e869cc9d17529432dcaf983a196f1f45ca1c9d2b4918e5489396ea56c832d1163976a55c8b1689494e4aa2474344539344ca2c4c93450b31)))))))))
(br 100
(br 58 (k 6 11 0x16f0762149a1ecf4489a23467b4324c7d0fa5c9a29d0d331ce227a71268b22e87a4e859962710e4fa0e22aac5114c5732d) (br 157 (k 7 15 0x2626516561344489a25ca747d1822447d164b9bc86116491344b94ea34469b22c4d93e93b8d27e122609c4592e4d193a6e98a664c4d3305fe2ea6dd0e4683cb449d0747cc73ed8224e2c9a6c1d08c1b09a33d) (br 184 (k 6 10 0x21c6649a5c87a172b15e45b2d0874687a26df4194594688d5cd743058e7d05ca36be21e863f9369d) (br 193 (k 6 11 0x2369fa86bb304d312ad90716087158ac26887f47ea64dd1f7f91f49d4388a4687286938a1aec9d0b2a1b0458a7ad3366be2d) (br 202 (k 5 8 0x2158d1a234d2716cb4304d19e8f44b53dac93d9a97b646a691a34608c248a22689729d) (br 175 (k 8 15 0x55535444aca265f9ec68a622864b889ffcb1a29889d5752d03c5dac9ff9b1439eb3e93aeaa5a27530ff08582989a2db10769aae7f93d28c389a35944cbf3d8651728997e7b55cff29f362fc065743889fda58268a7298cd42c862308e268ac3592587f1c5573fca76d8d11c5863f1829c9a2988388ba68ac39b4e55536eb25562218e5f23d1fa98d37f92750c28d825da34a726c8193e63b4c235765ed03699c47e1b2ae329a653a7e1fc83b4c3f995573fed61c4653fca76d986444d89a2b089d345319a9ff9b30aaea6a32e23b327abaa9689d4c68b6d0e2d) (k 5 8 0x2268da0e9bcd4479fe88aa7272b2db9b699d0cbea5ad3)))))))
(br 108 (k 5 9 0x274f21e93b3865a344c327c91266fb47038506c13e92316f073ee5b550c12de5a1967abb) (br 92 (k 6 13 0x8528c072d3968aa9ab047d51c6989691a3eb06aa830ca174610752af7659954939a6c10f65a9e93a36cc12fcc746aec28ccb2dd8e32d769f) (br 104 (k 6 12 0xa32551312252cdb4f44ea465a1ece45965a3696246d54be9c244c9548d1c4f672a3b1698aaa8316e5993a57a7caaa7a75) (br 88 (k 6 9 0x48b1c852dcbb2fc4b4ca3eb2c952763aaaa0e32d5f47d5567232c5b91a26a5576072bccb49d23522c1) (k 7 15 0x4893eb30fa96a7ab72ec96aba9e9123eafc6393d5db2c1024888a638b4489b65a244614680f65a4693abb09d41ce5552441c65a4eaaa753284ca75370a45da72488ea712684194f2d0bb9e93a652c9271791cb4cb70ea309c48d12d234fb5dcf52a25a32b72c893b395549687ab492daa9d4fac1)))))))))))))
  · exact (br 141
(br 147
(br 139
(br 151 (k 3 5 0x28a6296b0d28b31) (br 95 (br 207 (k 5 10 0x18b07f20e56c5d7c95dfd7b2737313148925709873f17392a933b) (k 7 15 0x8ea4a8aab48d37454b14b509faae6b68efa43525475a15f5262b4a36489121e465151588e0c58706ada76b1aae60f5e9ff5c8aa4a2a58a5a85898e9318ec6a4a6edf4ada62c948d11c1f2417651e0d2230637df5237084196c1f10c7f2ed0e61eecd090d4c6fa378c364a4688eb4286569c97656892c55222877f57d0e31d8d8e98759)) (br 88 (k 4 9 0xce344bd51b2263a3c51cfc6397cdd) (br 74 (k 3 4 0xa321cc30853f946bb) (k 7 15 0xf6418de63ca547a1c934fcc3037ab4bd439266b34c1dd0ebb2864ed4958c96aa35b11ea4d0efe2b34947499b78c1a3ebe3068f1f8afa3c60dbc9e1fc4f9f96363d3f378bf8eecb9fc4f1bf3e192ad2d722a3)))))
(br 136
(k 6 14 0x11d4544dd31578b14d9458989952b44255854dcd14c65aa2a6a8e8a92ecaf62a2a52b0c9aa8a96a2b41)
(br 125
(br 151 (k 4 7 0x2eca2a6aa6cfc9aa5b8f26a6293c63) (br 95 (k 5 8 0x25aad314bd15ab193f95976af21a9295a2b62a910bd2d477478f6c307b638ee87) (br 165 (br 81 (k 1 1 0x93) (k 6 15 0x2b51f43a8e630ac94a8fcacc951cc71fd1e9fb0c1ad8e9b2fe9fa4c2546b3f8de398ee43aec312932aedfaef590d6bba63414d55f95860a4cc39f98eaf)) (k 6 12 0x52902af24cc307f3d92613c7f18eafc1a8c2bead0de8f936bd314bb30cafaca1c278ee2a4bb13670a8c47936afaca54acabea3a52a68bb2bc5d98e57d664a2bdba2b66a214b53744a982c3c9722b1))))
(br 134 (br 104 (k 5 11 0x63c4c518b120453479421d52645532af0d328d1f9f8ee68c773198e9b24a8aa4451535589b6c3) (br 146 (k 6 13 0xa2ab271a38b59da6aa68bb4acc930d846e89d2ec850993fb0e34ab495c8b429116153559beb22288f296b8531096b0359536b62992d2652a51d595368ab1) (br 90 (k 6 13 0x2c4db44c53662b8ac24d531309025349921563790959769cd84c2d0b22b88a223ca32656258499475039511e28c954da3a51e2787) (br 97 (k 6 15 0xa92dcbb11e4292ab109932a9a3ab0a9a92a4298a44dbb7927e5f95e5befc2652a2bd8a5eec42fd1336d8a4aa6a2647d214bd8ae8c244e15893648d323d96f95) (k 4 9 0xbf26cdb12aaf2b463ac456a2ab710a4aaecc5))))) (k 8 15 0x57d4b32463579afcae82a2a72159a0afb8318ac095aa2d7ce107dce95f2bd6f5271662a3ebda3c95290a3a57415153192aa2b6a7297a52dd15f385295a869992b53786fc8daf9c2b5376f24a5a2274a53758657ce192cd45066eb6963254a13154b47d2f6889bab4bbb08d15045c6826196a68c7e92314d1ad84d5a218b413e9325aab4c989830e9a9ab144a9424894b492b4a6a640935793262986dba6a6a89b46560c7d7d654ed5b8d096d045e4c5a0d655b7f15ac69823890248b24a5a8a2dcc9564dba6cae4b15)))))
(br 152
(br 136 (k 6 11 0x5b4a1975a5aab1d28b4d14162cd42ed4b4e63aad2c42955556a8b2d0ca6495e2ea753153550d45468fa4e52d56c344c8a55b8e22951a535414d8751956511aa5b698a314bfa18a52b66add) (br 125 (k 7 15 0x594a6d554511faca2e91ad4a519249a4650d5f53523614ea3eaca2f50a20ca7568c35ac3414a7f1c6be242c94e6862ed3970c942bd6a928e15694b3517a4d96a688a321ca55d89cd2d2163852af4b531cbb57986dd) (br 131 (k 7 15 0x19261857b44a11f56b1d1625b992ad2bea4ab2948a52d65abd0b58e92d5e95b650afdad878ed542d63a4a52d5ed35450c94e5552731daf8af4fda6d288eaf452aeeda7095f2dcd33856a2dce156c94648afdb5595463a1deca4dc9fa4325aa92161cdba694b44e8ac50baa5b256357ab283caf50aa29511a2755151a14e51a6caf36cc35a8872972536d8b0d) (br 139 (k 7 14 0x234d3314bf176649a65e97e2b58a8717e439cc594ea1530da290a2f63a9296a2c52d4948f24c9f2d454afd5a27c9331d8ae10755e90a8ea4a21525568a950dba911a623cc5496b249546588a89a662c74dd97a945496a509624c94ac3) (br 134 (br 151 (k 6 11 0x629336b1bc852f3454d47d2be2f50a9aa9c11ab734ca7116a34d93b8995eb5146309392b5363e922d1) (k 7 15 0x1515149da46b5e7c61ad6bf14bcaa8a30ca2daeb658d45a8aca2b6b8d2ef2475395164b5f1a2618c3afe3cc797e56d4d5653b27779596bf87195cf98361d2559579546be30cafc7ddc1469b44caf5a8a737513688a6e54776198b26a6dd0cb8d6c4e5b73bafdbca290a539a2324852b58d928b52c6d14955e4950e2647d495c289d5c26caf519793257e2bf75654c5594e1ac8c99d88ed7cc33866b3f)) (k 6 11 0x4ed412964eedec79514ed5597aee52e6e256b7d45494eccaad74bafc742163a3898a5554152c716e9413455b35252b296a3258a9ca6b45266554c9516be326af25))))))
(br 137
(br 84
(k 6 9 0x9d13a36a6a8ab14bd0c98a97a62ab4bcac22bd16504fa2bcc531e66123392b5294c96add14757e8a88a3e16b459789929cb530d959c8afb0ca72a250ad66b0d)
(br 183
(br 109 (k 4 7 0x17e38cd44ed7e609a28d2727f0995f94ac5) (br 157 (k 6 13 0x15718626b495855955d4713b5f672a28fa6eab8c3b393c4d43091b7b53936699475798c6bebe9ba3e30cafb3edd77) (br 153 (k 4 7 0x1a335314e118f59d5ed31c2c31a6a7) (br 146 (k 3 3 0x4e49ad1d57) (k 7 15 0x56c4754b32488d56b75f2ceb5ce43866b4747d2155c8aa6a2beabdedb763c4f1ded64d515416f22b31d414dd5453568cdc3455e538bd0c28aafcd124c9b0ea4895aaf29d1615e8b1d89e2f4a52c4b5304d11629b29cee455351937965587b3949445354571f2f)))))
(br 138
(br 143 (k 5 10 0x316ab3b0e19dce535051ded699da6a9ca674952caa9923149b4d4b756afb41) (br 151 (k 5 10 0x122508b58698a68d1436cbfaaab24a559abcec5e4b5aaac268a73374d541) (br 179 (k 6 12 0x4cc9da66aaad65af2649ab655d55d79354cf1eaf2aa948e15a93b55da37f12bb59a2bcb0e27a66276a74a52b4cc991f51f5f) (k 7 15 0x15915ab199295b14a0a66b73841a38d5869294aaa9286da4b293268a58c61d2d459a892ac34599856c954b4cd35a086193c3b2fc56b6e775f095d2d414cd3bafb1e37ddc9ab5e5845a98682d554155efe5071e525612c268d15350a356d06be4754130d7f37))))
(br 156
(k 8 14 0xd7da4a3444adb265ada34cf5f672cf071595475eaaa0b372962576b68d87b3905475519b90d314b5d9cdba3dfcb3a0e43858b1cc32c2d328c579468b21a7736c61d9efe8f16d31462b2aa2d263ab09baaa949554dd82887384dd4166a26a62d1cd156455491b59a35b86cbcaaac670a6aa8a7629d41ad93515ae110d3bade8e314a15566ebf16e3155128eb7869c56bd6d5066a18651d654916f4b2b3474ce4b1f)
(br 165
(br 143 (k 4 11 0x1465bd1e82a4992aaa77254150d) (k 7 15 0x5b9a72b505294d5671414a58e34f0e34eae4ad3755d073fdfc31e8e18f476defe83a6e55c762793b4a535b39294d5a74dd57458c5e6c4d4d3a3dfc61d5cbccde562ce9330d6b2d669d5d37c7abc30e6a52535a0a529d935b38158968f1ac77063df916af0fe5b95ec395d7ca0ad64a5414d68e66c9496e9ab0d6baf9799ba76bf))
(br 66 (br 201 (k 5 12 0x46d1d0711f7f2669a8ff5f08f132731ed6e439166d9a64d94f2f25e99a6e436a31f) (k 8 15 0x1294cd351365189ad1c9ad6d2b55d1f7f0539cd6e4d92949492d146dcec95d64accd51e4d46dced373fd7c314ad3763a9a8a3d15594ed3586cbc8693351e4b1f26626ca32768fbf91d4a535414d11a288b750d9790d4963fdb13b4a55b4ad474defe33f851445b9f49aa8a8f0dd5928a88a53572538726e7faf955515354a65e4d5214a63fc926a26cc31879b13661a3c92a8a94a227d28ebe26a8fbf90516ac0d150d1a3359790d4963fb7)) (br 57 (br 210 (br 201 (k 6 15 0x97cac8319c5af0a5ac8ecdd413eab23392bcd91d1d46731abc19d6edb324688b3cad5ed325e58e569ba8292afc9b2562fd92a7) (k 5 11 0xb726ca3afa3c4ac75304c5af9fc6f18a28c995e982af20ab0aaa9aa8a86cbca0a4a53afd1f)) (br 219 (k 6 10 0x319b6cab568891aaf125a396357e5e9bafd1f064adc9b28ebe655ab444a32355e2f50d978a75fa3f81) (k 7 15 0x15919e5eafadc97a9c5af0a4bd3323a82cdd413eab24acce2cec196b60e5ea3caf360fa4785e4dc747519cc66dabc5bc7c36e5e26a5bd1d872a3635ee5614eb73066ebf14e2dc9b28ca719d1e16e6093662d7cfe3783456ec5132bd3055e475355150d9794128f2529d7e314c18fe041b8fe8f8ce2cf2b51d5e256af699414957e539716fca11ed361a253dd483a3ea3c9486c445e98a9930703c9))) (k 5 9 0xbdb7495142c508ebd1ba4a8952658a5e97489384a2a4a959555166b0d))))))))
(br 112
(br 134 (br 146 (k 5 10 0x2b2a4afa32af49913657b145796251a54c88a2ad05dab47daca0b2d) (k 7 15 0x834295abb1635691ebf28c95a8697ac65e6761c48356c5fa568a314958a9715163a28b2f48d4316fb5a46c6a8b3ba48379033b48d4550d2ba8a642669a969f45a59528f454551d5465691843a3a9d2566a415912867696b0c52576b195a8ea7e52515515599d8ad9185f96b5d98649ab345958ad96c5ca38afa28c32ee6a514a3d353597935918a2af49d2b65afb)) (br 86 (k 6 10 0x51c952d0bb2158a2f4b12d4c51625aaec5e90ebf929a96449a9c4aca732596bec28e4a5896a5b98b07) (br 98 (k 7 15 0x1294e52524a9cd344293a57cd45a9362653e638995d93a528a131c993895e12ab52749b27cc72949ca4aaf478a8ad31d13230ad34d0ee9d5bc1490a528ea4b170ce3aac68e8714f89f5bc1c8e846d34bd13761a2f6d6745ad59a694d9aa3b7923b859592b4e58529b355063e16b392ed2b5364b15) (br 80 (k 5 9 0x5149d1f42757da2d25392c24153b352945a91b1d29a2d34d296564a51b15) (k 7 15 0x294bd0c382a526094a5ea545888f2dc9b2c447936850e2910fa4d296590af2fc874f96e4da24655e85ea246096e63962829f54a136589465b982619f43e95ebf5a8a52c4af1b4bf04f97efb5e8a5af6dac68da2d69a528bf82d1c296b54569a5ecad2b25)))))
(br 142
(br 146 (k 6 12 0x94a72ac9a450d499cecd9d20e8bab2829fc5317e8688562862c14794e8ad41d172fc294b2a4c15223145295a9120869a44a21329130e04829b64cd6f4dd0745eb2948a336e72d12b26d8a32fe2ec1) (br 134 (k 7 14 0x5fa84a58c29cb44814442dd794c8bb1853941485538bd324bf8b8c72b5a29114e45932688b729cc92fcb53e9cc1bc8f518d128e5e14699344b5358b55e4d14ee0a9b12b4d49ca6ba3655a2604bbbcabca189114343292a1d46729d891285115f8c52d5076db0c2f54e2bf394ed35618a2cbd5b4ee2e87) (br 131 (br 98 (k 4 5 0xdd554b69bb4322e61cdc82a975b) (k 6 15 0x2d45a90aad0c156d547d11a8296a416aa56a842d5768b99241457c8586dd0a55189c92c3717cdd2956e5395a514756094b4e56a16a52adcd329cc139851adcd357986d1)) (k 8 14 0x88a0a8b94b6464260cdc8aa9645c43a2ec59bdb48b93745d8aa10e68a96d28567a590520b8522f6d314a29355162b799bb449b8a6cdd3552e22a8a2edd26e444c15458a45d0550882b0a22b6b45eda62905bccdda22233745c8f6ed6cb6abe4dda24d9a6629772676757cc8b02305a25b55f2dd5a62ad3378aa6aa894757c314dd2fed65398636da33788d54c0976a594b20b5f8a96b29c60ad46d982c30a151b44629a2c88b55e4d12356e34547059b8285671c6bf370c39bb14d35462f490a3184bb638b3b14d1bb9216e8dd28d0a297491f4bf374a8942c52de26eb7314b530e96d1828a714ac34cc6db462343))))
(br 97
(br 157
(k 8 15 0x4e547244bb16a62c3463a2e9faf48bb74a1a6e839832d08f19c9986a2a60a2e2be0e36cbb4d4c512a58a6c4d9774321a96aa6fe2a48aa1ac522a60cd41fefe2797e8fd0fae20a58a42bb2433921a8ab2482a2e8a8d12c61b7fe08b8d9c86d8486d5482c7cb398e8bd0c4da8707d58d496862aed39828a98b955525378ada482a2a1c4a7254afaaaa1d151516a62d261a17b6920ea1eae9a29cc526d356e9434de5a61)
(br 162 (br 95 (k 4 9 0x3d94e7f314a91c454a64869ba9298a8aadd11) (k 7 15 0x16741d4715751cdb3391613a54a468696a9514e871767936cfe37dfca4a1a929119ba8e3145dadca983abc2a5062dd923a976132951749aa1c7936cfe0dcdb12a2ea964d50e6d9fc5e55cc70e228aa2a0982689fc7e1ecc12dc529527f278829b6a690f3928692b254741d55478fb57d7c94a6a91a1a51d2b5550d4290d37486c5d7625691c35525350536e2b3f)) (br 182 (k 7 13 0x31482aceb7a4251e3e378a9284a75f9ec4a60a4e5298a888ce61a9915e8f8df070912a60a8aa22b73041ecb72bf4b0c1a6c5656454bd2d4a59c883a385fa7f395bd15338bd4950529515489052845eb14b52957759) (br 187 (k 7 14 0xa0a530515582d94afa0b4d4d45ea9a8fc54a1a8e9ac3418abd92925baaca11e60af6aac68b494bbfc953a49539a6a2224b4d634bd8a847e873952c9c92b47272a3a972b48c9ca2b3f8685ac148722a6296ab4d349d3066b59) (br 192 (k 6 12 0x139282a6c15651baaf95fa697b5516e889833529a26d7b15286a4a6b0d1215eacac68bea8f254eaaa4e69a888ad94f394954b48c9ccfd498694d2f50d8a882c34a52766b59) (br 197 (k 7 12 0x47d0750d0d10747dba3749d2f58aa49a286e5452e56a3906649f48a9ba86a4488a2a9aa948fa4a25aa92929ac549fd2e56a3852adc9b2a543545224545a9625bc3592414c524ab50f48aaf4929059ac3486cb57759) (br 202 (k 6 10 0x1294e54d0712de922ddba68cb47da233523f151119ca5a9ac34a6a5a1372553454cb5155e9054d5114e94952c43949b8d7c92a3eb2d0caa96268cd61b59) (k 8 15 0x37515314d11a30d29ab29295060a8a8d19694351d2d869f42f565a4af2aa8b78a95f47d434ae1a26dba9120ab28b73055596a224b4db8a8fb1d511214c19aa943fa7e8a88f1414e51e429827f0af2860a71af8b52d288a929d2956e28ea5a9aafc355222ab4a234d15e52af49d27295a4692a930d62890af45fa7f6520a88d5482a229d5344fcbf51e72b2a3ea4a4692c368604ec14b59ca5691c352da883460a43c349d0a982a2a5a8691425d6293ab4d366b59))))))))
(br 87
(br 172 (k 6 10 0x2755520ec510729ce6a5a72d122b490c7af54d83a2b250bd24c877d9a221ef22d64b0d1a2555395bd4792a6e4b50d4960f3b) (br 177 (k 6 14 0x2f36d5344dd3359d796e9a2aac154914a9abed1118abfb1ebdacf071f70d22a3461a2956b51d9f59e0f3b) (br 182 (k 6 12 0x1552a4bb29a9aa4b1522aa0d2468a4b0d28e52ad69fc1c3edbaa4942629155a9110fb1568a1a4ad554ed4713e48d2c4caec9f98aa90fa86c56f23ecc529707446823ee4b45) (br 187 (k 6 10 0x1354950524b0d24abdacf070d1314dd9b8bd376aa344c5554dd9586eca468c160e22a9cb44fb868b7242c557e4b45) (k 8 15 0x4dc9a98a92c554925a92c1c494fa48c349aa4a629254e4a3484b3d2e0e256dd1ba50d54b08e250d24a3a96d18287d98aa0a4a60af462a4b4d18a8d8a9554b6221766297afb29cb52968aa72d128ea6c961b450db4d61a2a5518395b18a4461b551157dd245da97072ab252ce63d7b66d675b90d97a7f2b20f39a2e542a29928e1a5ee0e51c41d3ea392295d2c4c8a25faeca4a4a86c544c96e5860e265112de1aa9a2e2ca6a6a4948f82925838d18692914b83c95352f25e4a1aaa9268c143157aa68c546c55111f692c368b81)))))
(br 82
(br 172 (k 6 11 0x5ea5a88a6a9cb454911a4e97ac50913457a4ea5b2528418b17928a8b1abd2356d82a6a2db258a88bc965b3b) (br 177 (k 6 12 0x273055952d4d45b5495194e5dc54b296a18e5bb44a13153e2f935544b737b1e4dd0752543af9394ae5f45) (br 182 (k 6 9 0x4bc4fabe97d2caf93e97ce4a91394bd2b3ea4b1518a92942bb060a2f374962a27c874de0a8392514e87695773b) (br 187 (k 4 6 0x1254d5152fa9293a495055e95f4fdbb45) (br 192 (k 5 9 0x82a726294b92af49d105c6afa8d20a9a8de4953547a7edd117928c52c4bb82a6a2f62b3b) (br 197 (k 5 10 0x22f2524b2d4d5152c2a49a25098a92a6a2f48d8ad1511) (br 157 (k 5 8 0x177251ba4693a4e71a96c1492a5b172924dd7a92a5b15) (k 6 15 0x14b4e4a9454bb02f52d9b93ad1524a1315254f851cdd4941d434949cb1aa39425df1ebe524fb979cc2f58a508a31bc8f6e941928a33ee5e871ba49682b8aa26894258a229b))))))))
(k 6 11 0x314d11a2a0cdc3463f492b2488e2c090268c94264ad5d9a62d43b68c2ecde1938b2ed4e33cfd462658f0d0a728d7a6298e264a35dc1416a53a7c82ab33f59d7627e6f23d4707)))))))))
(br 138
(br 136
(br 98 (k 7 15 0x9f23d166096e254b7294a95d9234b92369b5c9b1763f92e4cd374ad23458cec32969595729e67516665154f91abc11a52e449556e7aa78af34e6e1cd3753e5e2f6bb4dc60a6f338fbfc5055a649ae3264a8fa572715b99a9ea5a6e5554b53e46959459384bd37a5a5699a2cc113743d8e3f1d) (br 86 (k 7 10 0x496671f176b7a671748c4ae9e99a4697abc9ba6a95a6691c74a595e6897e5b854aecc1344b79993352d4f5545bcde5e1825bd2ca5ac6bb16e68983338fbfc1f69e2bb41b09534bcbcd2ca59af4129b339288ed2d334d656132a0afc92a66a0b3adb12d58d35bcd2e6e494d13058758e3f27) (k 7 15 0x1746d0bac689b18665969278ec049eaba1826b17487809344b55d5864e699644be4e4d96e47546d104d5552596a3a89060a94939372524e8bdb5553465a14b3464e9aaab2d1e927404d12e896aa4714d426a6e7a2a48f1c45da64d1324da9514b34d27609522656e6183f8aac14a9f4555353267a8e87d26b3d4aa145b8ca2bcb245cfa4485793693a6451a94aa8e2c926a4f54ab6aaac14a98e8d)))
(br 146
(br 86
(br 147 (br 100 (k 4 6 0x6944ca514b490d252c048098341) (k 7 15 0x52d2b2647b1825a98a5fa4c9b12d3073e26a825066e4da944ce5e9e97e1c626b720221cb7294510a49531f2214ac132886c05b1606d213b9edfdbd406825a8a518f915065b5917f4ad824d92b688b2eb54d63682db)) (k 6 10 0x4ad2f45caf0c12d6b252c4c27eb6cee3e97a4631cc989a6c25cbb6b9362b3413452f53d5e344513247130626c50b09c4c989a02b7))
(br 98 (k 7 14 0x192b52f440aac70a7cb312745e569c8a526d176b9924fa3c93a3e8b8b52f440aac93986b327d0a671564f95e649c4698bb2ccab429ec5ea5214b2b14abb3264e4ad3935cc98993f8fadc9c96a102c31f4e12965627ae11c4aac854145c48dc2bf5d93e99057a94bf2ddae95a9a12e57a94b72ed394ae7ac1) (br 90 (k 7 14 0x1132269b2dc3253989a2ed30bd6085bd34bd4ed59909a28994a5147d25ac325eaca96022dca326ca5648908629b29577270ea4ccce93a564f896c9d178085e8daa693f2b17a4c8db014a895a027d4b4cae1) (br 94 (k 7 13 0x579471323e9ba5e91a269b116288f214e952ad822bd1e2723cc4d46e11ae9faeea98af2fe4628c7f31caf89adc26ca53850a6093b29532324959934f5bc959932f89870a7cab28c998bb4c3794a4356e53d5d5953716f4114469da52d808ab15e55a5447a949b6b8ace95694b6562ccb7122a32959327) (br 134 (k 3 4 0x1c26197699) (br 66 (k 5 9 0x134699c25d1b47d03c98ee1404fa369922d264b13012d293b12c8b467aa5) (br 62 (k 6 15 0x2fcc30e1228ea4093234d4e57b043856d36ca731c6ba2e41a7295adad3257276095e4d88b2bcd35987f0e49b619132656ea5) (br 58 (k 4 6 0x4b4e10e11c2c196932a51865d97e6d) (k 7 15 0x2b2a2a9f2714d50582e1045535323844cd35824d0ca649a25d1275b582699372d1415844ab84a09c2b0934609c23293659051abd3f3064e709365bc04a0b44809c25b9a25d9e8345463dc9c51a6cd33845b5a6505c2c11c291ade5aa50bb4c8c32bce134cbb5296e6d)))))))))
(br 151
(br 143
(k 7 12 0x1376d4dd9134460b844dbfcd70d74a8e258d9f5be768e8a9dad8b89a8c5295a5b9822b4894f50d2f8b728f221c29945c45e44e216a9aa82ff35d2abb1179da6e3895d344aea82a7e1e26c718a689353852a31cd72dcafb169da8e2733)
(br 137
(br 147 (k 4 5 0x14f2a6ab62ca9d6c5055356992db) (br 105 (k 6 13 0xfe4795e2594e4f31c3198f5b16b1ed463254e8b1ae9ca3aab1464c98eb3a6c64864e1d33b3cec5153959d5baaa1a6894f5553b4f56b57f0e2aec72b) (br 99 (k 5 12 0x13313b36c9b56b146dab64dadc689164ec4b16c9b3448b53f0eb7db445982e120b35) (br 153 (k 5 8 0x6297a539ae8b0ad62952af0e6b726a549c21dda359c4b2ad6ea3) (k 7 15 0x14112c3baac19cf76b10d5e96f1fece9b54c68a6a4d97a5498a099b58b649caca32ac9b36ec6af3162b90e304bd2fcfe0df6b54ede33b56506b62d4634591c6c75f11f3526ca915a3891ec557a2c45b26918c50e6558b24dd7d89b1e1c1c28b54d6721459b594159d53c58995d6b69d92b4ecdb15d53ca74696a5e9525b98b8d152af85c2ad6e2f552afd84629655f57)))))
(br 147 (br 134 (k 5 9 0x4f45691e309334f176536b65ce77172da56d74338fe5198e4b57a62adad128a348e63e95eb5) (k 7 15 0x31b4b31a3eb3abed05355148ead29da5b5b28264a029db063454145f160bb63386fe166c7a7f63b989dc0455a54db202c5e8e662b43166647264b0d74d12e63576f55d3f4b62e4c9a2ae974e1ad95d2ba68d6e473d0b8ab35b5998e8b95368c60a5ac745e034f)) (br 139 (k 6 12 0x27f5b8ea8a2ed39475c21a670ccd3f6bcf49c9aeb1a8b6153c23daf0d13b6998f3715a60abe182a5384d769aaf2b) (br 149 (k 4 8 0x4d493a79a34b2978728b57157a29af3f) (br 127 (k 7 15 0x712549fa9caca729ad6c272992dd766b9936d029542bb2b539b096db88992548f4e5c2688ada0cf4386b64a94e5b4e186d5469b46a9acf4f25a3297e5a9922ec5de5cc690bc132e31ecc99e949b5b82ed6a53a9e8d0a35d9a29b2deda296a7aac5f9a2871a34d9a8b52fcb716e851765b96a9923dc3010dbb1b2658d2364d5e1476d26d354584d96f6d2a4e14d4d73169656c62d2d9f1165796eb3d8da737) (k 5 9 0x2d35b1c3592ff4526b4f26a10a96a3a5aaddc30113256c34a29c25bd5b69aaf37)))))))
(br 156
(br 86
(k 7 13 0x35c94a673b4fc4d9495b5af1f4dc35d7e6da772b17e4d4c59dc8c53ca79f4994ccb50db28e92baa7ad18fc749b8439b6bb2d4bd325522ecc928c8736d3653d41344b52fe6a2666b2fd6eff08ba5a662d4bf51862a6a8b4dd8e314b19b6b728ca0cd55e5044995652b1583130a36ba3b17)
(br 81
(k 6 11 0x1fe9ba668fa2e899c28ead496a9247cd19e88bd253d8ea9489a2e8f93347d41aaa9245e1a4ed1345da2bd)
(br 96 (k 6 12 0x13d699c25b9f44f5a65ba6aa14047d889df591284bed567ab6a9a13350c4d2347d918eb1462a9a5263a96ad43456e2ac71699c2bd) (br 71 (k 4 8 0x95d2d33116555d4af34c89a5696a3eb7) (br 66 (k 5 8 0x15463a6c89b4ca918689b151d3849ea426da56828d321aff8993f58e3eb7) (br 56 (k 5 9 0x2d2990268a12ea9ae14cb14b4a5a2658a509f462a2e7dc1475) (br 61 (k 5 10 0x1b71f3fc53da71323aa68a53e8da3aa0a8690d5a8a548d7a99) (br 51 (k 5 9 0x1131321a8ea646d97e4351d4cad42fd6e869f4751f7052445498a4156ebd) (br 91 (k 5 10 0x10111f9e9b647626a51135297e7d435052023ea7a8691368af42bcbf8985fcfe3ec5) (k 6 15 0x474b51f50d2f4639a6c50a13442e87ac59e93d82a9a368ea314fa8694d4750d5a86b44d214157b6b03eaf5052d5a6b69136287d226c57094c7f9527098b57))))))))))
(br 96
(br 166
(k 8 15 0x1aed15b56115f998bd619a2a0cf456e7b4f2664767b4915953d3b4d50e4888d314bd2ddae618b570c7d01186255c2254c52f4484db99a9e8d0db2fd215655e619c2b53252d93cac314e14a8e2b684ccdb4ad549aab449db6d13166ea79334de921a69aa54ad80bfc26f5f7fa8a9d84aa34bd6b92b4cef661836cbd578fa6b922ad0bd579873d06f1651f2d52b4927a6d9fed1938254c746956af15a3db5d8afb13d404ac92664a1e3a1468d11a5ec9c4ab4cc56b9222d58717)
(br 181
(k 7 15 0x5253f7fa5661a7a89d4c95a4299d648fd046998b2325691cd423ed7554bb4ac91af48d9e8e24acff62b84ac850d167aa78becf5c290c5c96a564dd413fd2dafa468b8a9cac4cc8d17629235b8c522f3d70a6b57)
(br 186
(k 5 12 0x15f29295a7ac517ab74d4e1135315a5645415555a47d2b13313469635b4c39e8b75e9c361)
(br 191
(k 7 14 0x1169198f370db9bc9d171c253cd14d64e8bcac404d15054993aaa62955afbec93a5295c4c26aac9877b644e153e4e95a2f3d28a57d374a45adb51a554bb40535be87d345012d6ba282951c49a94aa1405552aa80a567d26abeaaa8523491a2e95b167a1ae95976aa91b3d52471256d127aaac057a49d5957d3d505551ae7fb149ecd55b61)
(br 196
(k 7 14 0xbd294c52b47da2e2948ba54c511748e929aab4e1e6a34a5a429aa8bb9095d64a5e967ab6aba90e4480df4ac8ad91a535507d565554d602576926898a56ad44ae767fab29492d4cd3d11a99cacfb45ebe5b52d17aae93338d247dab4d10fb44cc34ceb268a2f3d9393d5b9014f52b3fe6a2ab3d7086b95b13242fb0994cd1a56cad3d45d8b57)
(br 201 (k 6 14 0x4a493a2f2b2a6938d691a57372daafbec5152d93917afada9ac0489a2e8fa42afa6e9487dd54bb26b01beb3a4a5454d6da316ba57caab4471524beaab015e8c528327256accd55b61) (br 206 (br 171 (k 6 14 0x45c5f43a9692dd2a7b2727a3922e4b4bd4f64e6327a715b45597a4acc95aadc56a7ac525a9ecd462a5a45e7ae1) (k 6 15 0x16b5d2037d1a69a8fe5b89a70b2a34a8a5f555504a13e9355f555429633854562cf49084796ed72ed2b5567a80af4348fa4f5133d92747893a6a471c546ad)) (br 211 (k 7 15 0x1374a4809777d2529ba6b6d2035d127385354a86ba02a53e8a54d50a2551a58d554ad8b3d0d72ee7a08359296923893d5560249da2bd091cf54193927af8af2948f6296d5766aad12d4a52b5ec94bfd1a919592b291aa74917aaec852926e89d045753353eb2a0cf64e16619c913eaf4b55b8ad4f55527abb27b2b6292d2bf374f52324f2b9a89097f278b85dcf5c357) (br 216 (k 7 14 0x1ff3f504beb222b5425a8d7636828f0c8ab51a636822ed425a9c2a318ac8942a096ab7101969599e8accf4722929ee94c64f4aa4a5595253d38856d24a14048baa73d468accb4a9cf521b68bd2d56e5b53d6349eaec566da9ecad8a4053d4ad239a8c6a2e5dcf5c357) (br 221 (k 8 15 0x23f5f2025d9af2734d3538495a4627abed7d675be6649ce19f9fe7b2beb79239f88fd7c6bc9d3534ce1518fc5fb1e9fadead8d34d4e15194c8fa5699a7e1af274d4d33854667135af8acacaa9a6b019397761e56b392b8ba3e8f070a967aaeada4697a404c52856ab726e95a5227aaacacff4a52d45ebe524fb4dc56a5b2b16f23cd7aca76a0cf64e40549284a0aa73d5b856c4d4915b3722e2d6da56cac95a2f3d6293d4ad239a8c54dc959768bcf5c357) (br 171 (k 7 15 0x1594a444e529693d4ce567da2f5f12bb092d2b4a1a495d2b56d5f4a7abab6d14a4cb60252d2b44c95b6da2257591016dd6344d2bacd7d3b161b1d067b271fe4c9564f57a2b7013256ab7202a4a7a95a473526e9592b2ed179e8e2e112745cfb2b6c62b6e22b6aa24eaf294b76b891bed761f65a93299a2e8d14aad4f656c5) (k 6 12 0x1353ed2747c9ea6b2b45c4a6be2829eab4bb2a70135e4e3fd2745da69a93d1c4bb70a8c5bd015293d42870a94fa469015e83ec04c52856ab7))))))))))))
(br 91 (k 8 15 0x52577335ed6b56d5352d3717e6da97230db91c34bfa9e5f8af9f92f2b12e338fe51975638c9a66a5cad5b36cab57933b1c4cb8a6e3f9ae48a5655ab654d766d8bb4ad5336cb3b185aab5891a27196c9c1aca399a429a82fcdbb1a7e57b148d29ea0ab64e28cbf1b618a6bd2e7f274b4d39b828d5b99a5abd4de022b6a9c9d6b8696d4dc5534d2d1c33d18adb16a96afd21958a5a66a99c25656d54d2b93a6b3f13f36e6693a56671352ed3382a425f947634b63f4d) (br 139 (k 4 8 0x101344b8ac2a09a2d72be54a453b12dac99327) (br 127 (k 6 12 0x2854149c9a8a999a768f92d93aec6d8ea43abcaf95293af4b50951fd6ad10af35ab224eaf2ed0e2edb6c50a38f8af9b916bf) (k 7 15 0x35c914dd3b17158499345419ea7e5669e345414fe921325a8faa1344918682fd5edb4d4c99b94996c9c6b9229d8fb5851d4cc7d264a13449193cacb0942a09a23e9225858124541345ae192a13463b1f)))))))))
(br 147
(br 136
(br 110
(br 150 (k 6 14 0x1310bf589224493a6513a568d4449924e914b49545997e5d98e7515a58e1461a2e68b4ac2a542ed0e3a9568b96ea525f35) (br 168 (k 4 7 0x14d12a9a94ac31215069a6f57c4a98a99) (k 7 15 0x51d6c4b186ab4ac43aec4c5695664a30f25b2ada4948586868d65695b63a4aa4257cc39a9e46294a405859a8c525535338a53146212a62d35314d50d2a935484f36321a1869512a43b169a9084db254729eaf97f2b9291f5b4692966a9d18e5d89b2ad2b15b1d2ee4a0fb25c28b1274ad2a834a7489234ad9a8d12ccc72ed4a2dcab2948d6292b06b486574d4352aaf)))
(br 134
(br 74 (k 5 12 0xc4cb4551e49d6498b2517e7d28a95a5e96c5c5da8aa898a9913a23e5a133512055ec3) (br 70 (k 4 8 0x34431d328b9a34528ba513268a2ec51a335) (br 98 (k 6 14 0x28f254c45fabea59a64ea8f4d1514c89290668a7492ab4c8a64a2549135652f13adb0ada44e95a3a9514c9523d13221cab45cad2a4991edf4a88aa369a630d17d2b22651524e9a6c9) (br 66 (k 5 8 0x2ecc758d5116230cc70e2d49a359b48f2494654e7229d) (k 7 15 0x5443c9a556cca96993451a2750d2d0d5b8e896ab34b2d34d958995368e23ab764c9445e5a8eaa220ca351c4894787122564f2551224da7495a8eaf159aead32d15e151224e9179695e4506bcc589ae95d27702bc92dac9964a262c0d754d262c0d94645815e64ab4b3aa6a731d29692a3aa6a739523aa6a7296e14eaad0de298c22c5a25498735)))))
(br 98
(k 7 12 0xd14cc61aac95a639511a999d468d7c0a26d326da1aec12949b136af5698d31b4115e52b4b2b51cc94ec94a597e908d7256c69ae5dda57d2a6959af413264b4d19234cc12bcfa3451746836d17b0b25394ed1452ce2b694b9b943ad96d0cf37a788d5a4c99594b186bf8f8699c4595e436e6697a8e4cd47b29735bd65a1e449aa8aa1df469b264b1d)
(br 142
(br 82 (k 5 8 0x12520268b2250e4a8fd2c928ad2cd575916da1ab65755f4cd693264b2f) (br 70 (k 0 0 0x0) (br 66 (k 4 5 0x12524b915e41ae48b064aad) (k 7 15 0xcad12965faa2acc0450e962fa4c956b2d0ca5abf33ae95fa399132450d5b4dd769eb48ae9656355f5753b9126769a68af9e415722bead29d0f2af8ab4e9947dacc94494439bd5a68cd456d4f809a345))))
(br 86 (br 154 (k 4 7 0x12b4dc21d5f5355e4e8af2958325) (br 166 (k 5 10 0x1eca5ab77f2b78d438fa5652d6b83fcb53636cada66872dd5f25) (br 146 (br 150 (k 5 9 0x1372caaeab298d2d47296a3d6d2b06d3a98b1b50e559b743) (k 7 15 0x26247a1d591a49526c4aa447d29431a87244a55d9926896e2b242d0d4b3fe1c6b92213643aecc73c94f61f56550a35f98e68a742fd134bcdb25532264dbaf9413a8bf2dd26528c72ed0eaf141be97d18941a79815b6cad69471febac1)) (k 4 6 0x7d0df4112b2ad4ad125517)))) (k 6 11 0x5b52b51cc91415a6da6d6b43253b8d15e5896e61992d6835d66d330cc9c6b127d09b2adae4897645d935d0609d4872ae9668cd3156b621caba1a572d))))))
(br 137
(br 146 (br 105 (k 4 9 0x4795f2b60c5b56c7b141958ee8baac9b) (br 96 (k 6 13 0xbf24cc9314912b47f35c4d456a669ad7d17506f67b0a9d2dae9c9ac52a6a2953a2967a5684eadcaf5ecac56b6c0aca347e7299a964ce56ab) (br 87 (br 81 (k 1 1 0xab) (k 6 15 0x4ad39244d70b51d4bd958d6559368f28e6b9243a90e530bd9591e6d90e5d0ea4399c2f56e710d19597a48a726ba64264a52f6564c6b64d9b6ad)) (k 7 13 0x5bb2451afc95156c5192b5282294bd3868e6b8a5648ad2965626c5599c4d9cc5b9ae55a5ca9af68ba8f0e1af4b62cab36d2be789b1ad8b36cab30f2bde8c935d2bd59e46d87f5ed365585f9575f958bf2bea7adc5f8f65b9368f4bc3d9564da8f0e4e456b6c5fabf2b26c51aa74be78a094431584a520471089a0a445197ad1cc848d059b2b7391366db24d714fa0caf569d)))) (br 96 (k 5 11 0x4e52f08ba573d9ca42b689ece4a59566ddfeba97b14b50d14044695b615a8ab36e5f35) (k 8 15 0x13925656cab12b57d1672dd098a3edd9c8d74ac4ae72b70c723d2b45e737f62cf44ca9e6896a51d1713a64aa656e8e94ade730d1c3350ab10d4d6a75b5ee72a30c3ac6a895f391179cdfd8a4a8b51176296b392561a30a8f96b396e85fa1a6ba3f63257512be6aad27a0af4c5bb392d68a27385273951d49cd15652561a434dd9ad845a94a62857d4c6331cc5a2a7a34e6a45c633267735f53558c722e318eea9aacd645cf628cafc590d18b3d0af5b599a998f35ad8a2c353d4d5b72f)))
(br 134
(br 146
(br 109
(k 4 7 0x204511c52d15e43986d12c45798b31)
(br 165
(br 105 (k 5 9 0x931bc5a97a8f14c47974378ba4996271324809926ba8c4e96ab7) (br 150 (k 5 11 0xa3abe5bdb545594ae95b3b2cb91322689c35915f566db31159bcabaafaa749) (k 8 15 0xc0a029ade464d8443aaf592c298847d0aa2b1442c76b2565a11bb8134468d853a585592c29d1886d3143698a9d2183cd85312ae64596f2b0a92ac8ac98d5969251256a9e8c5ea56854ecf20fe5fadc5dcbcadd0c3e13ac6a57a3514aca92bc944a4cec624ac3f9465125648a153b218a1a8c732ecab870932fcb15bb263849b9798e5d94da1849a02a1e2dbf2ed473f2fa4af4ac895d5a9bab48568f44ae44c1a02792028e95ab5374d65653537676af)))
(br 151 (k 7 12 0xd5a9ebb0fe5de2c80aac9f90156732604d1406d2cd8c6b033f6aebe564d1404e196d6c5d8bbc595627e59665ab576b7731475db565bf16559694b6b74328aacaae9aa92a39ab4b4afad94553706a1bec968d7406b2244b12b5933b) (br 172 (k 7 14 0x645695f51d15b4ef322167250d5b536d22b45697ec5ae8c532569a296a2b4d1314b52ae1cb49ba5aabc50f0eb49462bea9e44dd5a50eaba745f569ada7653e8695b4c55cb54795a5b89dd1f224e5471ae56ced2b6896d56cfb989c32d) (br 95 (br 207 (k 4 9 0x48932670fc4b656bdae6a99f68f28cb7) (br 214 (k 3 4 0x25b2b5cca3a6b3b) (k 7 15 0x25451cc94d6766465655a3c3ec4b1ac7754d2b47956671ec6e8bb31cafa3afa49a649dae6a9891a18fe70a8c1fc739589155adc15a4aa4722c08c25e5492b4992dd6270a63c9156324bd2ad463d86397657d1d7d4ca6a12239cad6fbb))) (k 7 15 0x14c4acfb4eb5c952ac4ed2b2acce5d95e6987f47c40a3c4d9569d9f6af518fb1925ba8c9e3ecbb0b6ab8f67d976a32e8932dcd658589525176053b0c914d1e1fa7e8f8fe5da8cf207f6495e40926a343847cb45da8d2b83))))))
(br 151
(br 154 (k 5 9 0x3846290a5b92d56b443d9a657a3a348e62adfeb52b62ccdb518f64291ea5a46fb) (br 90 (br 87 (k 4 5 0xbf2a68f2a6a5adc6d97a5ba64ad) (br 127 (k 5 8 0x1dc6305f5d9a651cfda31465f9a69dab65dd4c56946db) (br 77 (k 5 15 0xb31ecab344c9254b128cdb2746deac51d8c5b8bb255473f4b4d3) (k 0 0 0x0)))) (k 7 15 0x3ec912b54f2029922ebb34c2ccdb7da2eae9692844e9947d2dabd3745da026b8dd5ea5532276993d94b2acfb18e649a6351a695478dd1ba29d3c6d9f46ed74a59b6d15bd144c8519666dbed5d45cd111ab49424aa668a7523a26942475ba8092a69a1468a2e1c2bb4e51d272d29af630a13857663cfc9d4c8b195e9fd6cb4b1a7130e9fa2e57d255a13a994fcaf3456ec5)))
(br 156 (br 154 (k 5 8 0x1f759344b52dcb10d12d54956b6c6d87336da2a3) (br 162 (k 5 9 0x2fd474f4db149c3adc4e8fa3a90a5e96aa327aac9b636d6eaf13d45d46d3) (br 98 (k 4 8 0xbe992871ac99256b71325bafc21d5adb) (k 6 15 0x15e8f8ecff404dd13b3ed2b474bb4c95a5bafc6b0dd5195b590bb4c94656b6c5b932b10671546ed448ea74d3c2a14518bf4c8d613a9928db65890a75)))) (br 91 (k 7 15 0x29ebf564c8abedb2a29fcf45156d375a2214dd618ff23b6d3756aaed2d4916a53caf6da7a2d5475b1625f9b61c4dda5d4ca29013769e515a22758653d87344c34285fb0c6ed3c4db458a1466da6ca693242a02c317e58bfd6b431b6b893d695915a65615e5c4d6b521565514d3a58a5a6b2b5c6a651d2b406876114f4eaa2578314b157cac3b56ca32acff244db68852d5a4c99455214fa15a80abd6b57) (br 86 (k 8 15 0xada93872b7915f56913b4192a45cb5a493d546b67b2b64a969a4a3c42a6a5a92aa4a8c7f8be3fc8fad9172d52a296acd945dad602a4d0c21535316b6a1a925a935324b54a9652d603931015268650d014294d4a8955aa6b8913d52cbf36d8a2a2aee14439b6c54292a3466a5a8d12147d9a27fb14952d6877f2b64aa02a4871234c91b60aa8d2870a8559535254b5a6d84ada0256d8a4aa925a94b1a28bcf53153cbea975b5269b57) (k 5 8 0x45c991f668a2f4522e751a28513f5e9765fa2e951365f9feb5))))))
(br 127 (k 7 14 0xb6ab6a48d12b5659e85a97aab2fc2d55d4ce965e5339e97eb7a19014f549519490992d4c34ce964ccbfbb90b4360834ca35167ec79b7430db999a33d1a2aed265e5253d9cc7425ab1d355a0eebda571d4b45aa6a96d356e176c5294b54d52d6088ea9468a3ab5293359c89ccd6c31f) (br 143 (k 0 0 0x0) (br 142 (k 8 14 0x5a54f386b69db6acaa8b2f4e4bb98e56d0a6e851aacbf4eee74315653d762b2c0b04d1386b6294c99dc949e97ea1caca592d4f52116a42a8ab2d2d1e4f521b793d2bac3d2d219f94b21d3d485955169e45ca4a7a99304a1949ada9eb51d49ea14546869da9e3053ba4e54ada969ea66a7cd45657352e86a7d165e15f4feca50cd7ae95fa2d2c4fd7f5cd6da5abf9115d51566ce9aebf4bc4f4872fd2fad97b11c7332765a5899cf4bf4be9e5edbd53ca597eb5a286bd2cbfaeda495851d2d2b182d5a8b5b598bdce9332f5ae23d4f4be87592b29789d2f4b55fde64b01) (br 139 (br 110 (k 5 13 0x91064cb67280a3c97a640ce3c93a95d658f3264a4a892d6523b296a2ec7b20c9723cab2cd4aad) (br 150 (k 6 11 0x8728c7b5292a4ec952f1a22c4ab1a24a9a63e9c2a592b042773d192bf60c63d664a5258527b255967224b59a6852a4b5b3ed3b58e5ead0c152986b5) (k 8 15 0x2960294b04959933932aa2a732f02aefac89433d093a2cbd320ab9ece5214ad82c514a4a8bfadaa4871c894264ce4ccca58aad18a4c946315652555b4d2d428d39166bb2aefa2929d2ec42aacb12029ca8eb228d9225d5750c599272f18253174609ec68a5e4aa64978c93f8bb37a8c4399221cb15652f4ea3d4a2fc5594abb4e4ac97f2b3258a2acbb169ac95b2aefa6499f2c54a7912f4e7262fcd7bd864cecab5195929576c114ad9b1e64cfc64887ac8d2505013e8d148a755a2f58f4842ee5e58a94484b160a7e5fb0d6b25))) (k 5 10 0x2da1d49b4e8ba3ec9413a6995f7d1444c98261ad45193ac992af45165edd))))))))
(br 144
(br 130
(br 143 (k 5 7 0x99aee0e92b0c839329796e51b5c2dc9d41d8a1774d4b64ae1) (k 7 15 0xa327f2518a5dcbd3316eb6a8a6993951cb727d8a5d851d5e5d96ec52845b9770125e7dc95ae2726bcfd371ccaf2d7330376da34d8d595167e99aed8627e97a6e2ee97012daa1a6ec5296dd8e826c7123d5e599335bb14629624296b2570c1c4bd394c91f2b2026e8bb34cc56b85dc1d2561896c95c317))
(br 110
(br 139 (k 3 6 0xc583a4ac344ca9) (br 136 (k 6 11 0x1074ad230ab2a8fa34935b6b0c29ac52c587592469b0c531cc321d5e6496e588c5254b155c4c41d8b1d) (k 7 15 0x2bc8ec8cc3136548a7a6692a7c7519c8f6296a26d4b5b8a2b15515b4b75d85d97a19c8f5793ac5031a5c8729d77430af29d76b706722e7e3791e9b618af29ea3a5ebb17657dac5bd5ec3c8c509925b8bd5ad2e3b071362672b1ec9b2ad6e2bcb726ca3cd64a29642a6ca90cec52dcc930e0f13)))
(br 98
(br 131 (br 142 (k 5 9 0x44c5993e6ba2c59b4c5bcfc259421434fb596a618bd2848f45936af2dabb) (br 146 (k 5 8 0x19b5acdb131579ae35dc34b1c26bbec35d8670a63330bd5796f13) (k 7 15 0xcedfca3a733744d3117f44d373e93970937a2a633d055385319ee145e9454c67b751ae9ca8245d2954c5dd067b6d17a35c50a7d39324bb9ed945b68a2bcd34ccc99b8d789d744debab68d32bc512a57a5fd3119270c4c70cde7b551c298941b68a1388a0db68b4d))) (br 127 (k 5 9 0x44531515131374ce5e4ae9b1d0648b4554747d516224469b3d) (k 7 15 0x515591ae9ac7c274a19e8af296c74cd6e2748d139ca8ba46cf5820715495e235573d889119a84b95557d5c57b4cc729f330b525eae63a67771936f51c63c7e4b131ae3055efb2fe959069b8b6a62a1644b532457c46271d27a60a5e88a9a30d1335e4a3063b17)))
(br 94 (br 142 (k 6 9 0x898fa264c180ad480841ccb01baa144c60e9cd95451071832344e02268a191341c75bac04ca29aff11657c1d1344d54215553e830d33a1a9b55596033d) (br 146 (k 6 15 0x9b1c269d2ca789b2de8f1327253e973f29f3b0c9a5cdc27cd74e5c2899135bccc6b8e199cbd2b1ae999867093389c7c70bed4312f4dd7b4d8af30e0e95c046ba2627cd74e5c317) (br 162 (k 5 15 0x35cc989a7e9ba8694a761770791a567d9397fa2f3d25a89a6f31) (k 6 10 0x41ca3304554fa34b524eedb0145ca6a87310ca988709313267260996ca3fc8550c44e467fa62a6a8f01aa8b6c1cd3544e150d2b3d)))) (k 7 15 0x4e4c150d43455d4854d44bd4da28c742b0a9ac041fea79569d986c11749b80a2e30c3e939b6a9a4fb8426cd39c89da3a5664c4cfb4044e52d2edc289c5e4a5089da47012729291b139a9234dc83a851744c578fa4da2e18261a647545e0e30c9920e9ba1c063ab5)))))
(br 150
(br 139
(k 7 13 0x2b4dd0a323d07988c14451a20e46cc54faf911305a644552a507f5d8af94dbdaed1a2b55257ca99f92328c1c8fa5eb051169854ab666d709cb4531306be4ad31a89a71d13d4958283a2221a98c1d52c3058892a52d55a14a5aab65e2d4d70a34bd574fd765a97ead9291e0a59eab45194a5655a5ac9582e1)
(br 131
(br 143 (k 7 14 0x26c25c5b1cd36a18c654accdb2dc58d1616f4b9290d254a5182ad504b57f8568e34b48d63988ad1c4dd2d63a0dd389825bd8cfb48d86bb0ff36d83a58d7bd8d7a18bb7da8ca3b0635e96182b19876d2ded6d99f6bd94f30e873f1256b8a961a6333) (br 146 (k 6 12 0x516966ea94d701591eafa59465ecc2262ad19ca35d89ecfca3146bb649869b0d74c69699a46b7123058af6b3336b866c93a5af6b5b5eda13650576bd2d45ea968a2d662d3) (br 136 (k 6 9 0x27461a54328bb304ea14ebb324d14aab4aa8fe4d96e3aa9416669976871d54a1d4ad4ec74475435d9a229586dd) (br 134 (k 7 14 0x7d2449dacaaad649dd1426cd32a57a5d96eaf0b76992e5d9f6d72d635d437d94e9d96b9114eae96d50df65adc42d57650da7512aa57a0a5aa8ad115e1522eabea196eb13467ec32daaf9492b56ab28a4dd68b31) (br 148 (k 4 5 0x3fd574ccd315a2f5bb1d) (k 7 15 0x1febb52c5a95acba62a90d75c53b5696b510c65eadc4ed774304aa0298dd5393057ad31826496a4582f56ed116e7f936b517a599828b29d460975bb445a94e4daf4c9304c319ca5979576c62f505529fe6b95d1c5399d936a309b5e8a329d8261a2e7e1828d30c41696adadc4c5055ea6d5e30d052d45396aad14edd5d852a0a5ab447125e82b32acaf280aaa7d14a5acc5a71d))))))
(br 130 (k 5 8 0x4bd394ac70c944f4d14356e34495a6a4a5641c5a2b6c75471f) (br 143 (k 7 15 0x68c949aa8612e63d664ae130c9792f324e26189c9f6bd2c4b52725ab24b72974d50d464b8bd30cb716f2f998ae9f6a0ab4b50e15055b2f2dc2b6aa9a96a4ad35761465da66ad14f574a35053356d2582ff) (br 142 (k 6 15 0x52d5b2f25e5fadc3aaeaa294a4ec44a194b4e5335e66e52cbb2959d5d54f4dc2b6969ad0c9aa8a5295b1115b4d808ada48ad29e99cbd39445ba26669d0d3944662ff) (br 127 (br 145 (k 3 5 0x9a96e69cbd43) (br 148 (k 3 3 0x4bca1ab4b7) (k 7 15 0x14ac32fc5da964d4b730666554b74f543979332a66ead0a35aaaa9a864a8d3f34cc3a1a562b42b4ea2ea8ae14d49fa974334c4aa8a9a9a6649c451976699ee5e15f2f34d2b478a730d2b5b8bb50ca1b24b734c1d48d5dcae230d))) (k 7 13 0x5a987391ae2b5454d49d708f72f1c325286a78bd2d4d197a3c92cac21d4d1825fb5d31568c34c5ba4c52f86c4455d6e38470ade4a3854597869cc4d70d7a1aa25bd3cb8d1623230bd2d4bb2b65e37498ab622608e19293b4952f1866bc464701)))))))
(br 159
(br 153
(k 6 14 0x2a32f0a32deadcf6866d9824f54397bfd2b0519829ed0d2f8e9bb173ec8b96f05061add2582ac27dc7c27b1f4bcaf82a62948a7b4d3b4c497a0a9eb864b07)
(br 127
(br 145 (k 0 0 0x0) (br 131 (k 3 7 0x9eab66dc752f4c555) (k 5 15 0xea13230902a8cf5315950a28ca1dd54aca96a9ac7497b2a5acad01)))
(br 145 (k 2 3 0x9e9bb17) (br 143 (k 6 13 0x2d5253155d5554d3753d58d430ab28d3d4d9624d4c56b85bac53d2fd870d3ec6ea7a92861afd8b17) (br 149 (k 3 5 0x4c53292c34c1) (br 125 (k 5 8 0x1ae9dc35370d74ee2f2f4d53122e70a62809814c61a4ee0b25) (br 151 (k 4 8 0xd1ad9b69d8b5a5c75412c64c67717) (br 139 (k 5 9 0xa79c2acdec55d0cdd992a6aec988c94de876b23a608e135d46a69ba58a0b6324a98ab33b) (k 6 15 0x35d3b2b6459365d8c5374bb82905ac94f28e7a359b626e9b214dd57e861b6d1306acd3e969dc746da77310c1244d18eae66187170a9e988db4c6a61865da6cc53867725)))))))))
(br 162
(br 153
(br 136 (k 6 11 0xc9155432269293a58c9ca9664c4c83cdd259ea9ac54d41c6264054a688529a3134dd434bd8a3164a346471d) (br 146 (br 161 (k 0 0 0x0) (br 128 (k 0 0 0x0) (k 6 15 0x1474eca9a9a94857a7251e9ebd2d5a7072262d5a638cbc69d7c688c1c095d4bec298b141d4832449f14a5b95e4fb5d395ea9a9eb844a5a65b84894ebd4f5c3234ac2bc9f70bec31471609a31d))) (br 145 (k 4 10 0x1316296a9792aa49ba94c1d17) (k 7 15 0x1394a4b5374376729a8b7629395853d2f583133ec62bfc272dd89c04a491e8982dc7bb59569dc4e5e94a56a1a9a7dc149d8b75460a4e62e45cb580a6245e5307060bfd4fa194b4f56e3fd059c8dd202689ba62c5e5e958a8abf01344dd203554f54f1356e9719ece6271d))))
(br 136 (k 5 12 0x17d263553267a4c6daa697d5a4c98eb1418b7d344513267a9d4d5011693ed0745d3a64aab0d) (br 145 (k 6 13 0x13d0b7b4e6eab8f613b6f428d3978bd4d58255cbf5be4b133ecad9f63fd6f51d2f50d761c262c9541a5aae56d132f63baa67f17c92a3a5a98aaf3fd2f69c1c2ed3b55ede4f97f17) (br 139 (k 7 14 0x2c51341470952a317eb78b594a9928ec613e5d5646f324ce11db594a9941d1660aec2ef0e5beea4589328ec6314bd60b1c21c6b44c7b2650728d053f90743505474abcf5299791359cb14152f0de9941e9e28c994f8bb5ad7b54ebed3) (br 125 (k 2 3 0x95c9529) (br 127 (k 5 11 0x69cbd3526a8692e5dcad0716a69a6b2928668b3a3e90a5e96a51d43869ba50e7b1d) (br 149 (k 4 10 0x58d6e62a4a6091eaf4d49ba9e97b4d4b) (k 7 15 0xd73150da5ae653ea66dc95291b7312a6a08d3a39252d5052a6a3a96dd94a6a2966396e5c4d122da69ad3c69a6b478e96f2fc6297eb7d4e631324a89a6a94cec8ea63430b797e6769f135763a82a8280a4b3713559caf22d3b36cb3a766dd5c15e99345bb5bd36459b69db1c4ed8e5ad16d38989dc4e532f))))))))
(br 165
(br 156
(br 130
(k 5 11 0x277254dd33186a0a6a92a664cd254d6de16e4cb1c8b59e9f134bca7cac18b3b5664afb)
(br 134 (br 131 (k 4 9 0x8ea628fb157555428cdb8ead4fb276a39a725) (k 7 15 0x6296e26eeb1d23b5110a569476318a4d9525bd3c2f43f275325696e51b5cc3ad62f5295c68e4a6ae445354a69e17b6b2db7137f5966d292e3478fc4caba9e31cbb152a38fcec61aa2526c6a7d0c53d5789cac6bcbcafa866988f2b45462680a8d2f5a8bd2dcbb30c69ad50a2a31f4ad2faa8d153cc39abfc30cd795a624bca394a8ea1a4a495314be76fb)) (br 136 (k 6 10 0x264ab2aa44c83a573153d8b3d2476553495a5f3506534d6762b8a5b571ca8d1276ea2276db2a6b1d) (br 128 (k 4 9 0x1aeaaa6257ea7253754d4bc9ea6b13) (br 125 (k 4 9 0x3153d70a63254bd294ad35) (br 127 (k 6 15 0x3aaaa654a55567b1f2a2374ad9ec4c09e3b93eb711e5b9464baa24ea6c4fb4d4aca933b2869aa3313750a4c56b1d0dd5263b35) (br 142 (k 7 14 0xa32fc5d4b54963eb7aee22d67a794f9b8e14ee8f6d2a22fcaf5b98a70af45baa270a44a7b4c988ada49ba1a6a51d4b51a65eb15a260caf194bb1b68b15fdb244bd126d3a78d3384dd0712b4c5608c56892270dec98d264b07) (k 7 15 0x2daaca9e9da6235d5f53d3bbda92565314ed5fa9a7b253752f2469497f1c248e0f6f51c62d3e4a55d3751d2953e7a5b46ed3d479ac4d4d22644e8e94abe2ab136e93b4c4e11c22dca3bdc4c89abf4992a9b1f))))))))
(br 130 (k 4 8 0x2dd2f1698e93b253ed2915551e4b1323f07) (k 7 15 0x1375b982b5856a9e4f5bc6ea5e871d23aa4cbc97ca44953d889ff2316eb091d0dd4bddc25e3b4fa1cacfb098cf55d888c55d497a2245b7488917378e91d294c54c64b1f0a8aeb3d4c5018e9baae9799a84ad1f5f28eaf2bf6f1c31f0c534d1e47d6f4f928afa5725376c22be70a9f25376af13113888bd2ccaf55d1322697a9ed317a4c91f98a9e89adc2f5ae488af2dd5a5353ea38bd80b864a495bb07)))
(br 168
(br 153
(br 130 (k 5 10 0x30c5ba9e405472465eafc4d293ec4be7aa4a6b1f13d18e68c04629a3179791fa1a731d) (br 142 (k 7 13 0x1434e48728cdb3046ecbc6296a29e72a1a5f170a3a9f2345e5ea6c04b59b6a796753c80d5579314dd4f50a314d1c0aba18add4c48bcf6731315b53dba15f6295b1336e56a1889b465dab69cb15752967a29495cd60311) (br 154 (k 5 10 0xc9979ba314dd9cc4cfb405291ba3748752c4523) (br 110 (k 4 8 0xc32729ec4d2b48c52abab28ff2be9b114c529) (k 6 15 0x2731348d1725415e97aab3957d3b5062691a562628993e97993398b9f67f9a568ca534a549769cd6622c5)))))
(br 105 (k 5 9 0x29489a2e88b14194bd2d5a241d1162c748ecd48b98a83c348ea6a94a0305) (br 99 (k 6 13 0xdd105a7ab71d4c436d7b89c7d4321a8ea0b3b2273706da654120a9a9b68b346272f13d4d55789a232318a4f4a33255f1463a3161a82c5c57a62fb) (br 93 (k 7 15 0x6ec7d2948d1722e919ff1d23a9aa024762286a2f6f18a4463a6ea6a86f0c8ea2e9191d43517b7eac8091d88a1a8b92345d1dbde7c6ea3b9318a2d63a405ba374c5694b55561b8720e80a224ed2f3fe3a435418bd8c8ba475725305) (k 6 15 0x4a5054d52323e83a529a9353fe3a888b5555358690d8b8bf2f60a41529435114d6aea31fe28c82a6b2f21abab2ab294aaaa7b318990d95a223fd3b8ea462d4c55353541483a0b1d44483c36deaf)))))
(br 171
(br 156 (br 145 (k 5 10 0x1435545897e1a6af5bcbf899f6808b127cdb83c9535) (br 127 (k 3 6 0xdd286c2a630d4d511) (br 139 (k 6 9 0x1ba58e62a514fa198a5497ec317b8289db1cc32fd8a4bda7130a15f43d274c16297d504b592871274d358e0ae1) (k 7 15 0x276b9aa669a6e99c95112aa54cad9b72f4ad312573362895b1450581629477b18b6d2de578fe95b4c5f8e2e19292b27aa4e257b0e2b8b1492a56e10b531e4a9e92b8098ad3829895ed6d28c2755eb70c597a6292a52d3868c76257b18b6d0af5fd7b35956b76ec4d350dd9dab286a0e30c86cc622fb)))) (k 7 13 0x183134bd2b22e44eea95c4489aaa9484ae7acbc452f6295218f1348d6ea1b7453d5557caaa8e95b4ce189a867da024f5131554ed5b3ed5ee153ca7b4e0f2512f41d3d4962644e524f6567da2f0522294a4735))
(br 153
(br 130
(k 7 13 0x9e94d504fa4894a61add2f23aaac94558e23d90a5552b51e4a18f2f51851d1d2f5b88f0a3d8c9d4dd3d5bd3c63a772f9cc4c9c8afa08d312faea9a9eb864a4ecc3948b1b0ce18fc1c384bd92a52fb051dbc5f23c51d7e7229b1d2bf1318a42b865e44ce130e0f17)
(br 142 (br 139 (k 5 11 0x5193e18b594a55d97a3f434dc182c5aca87394ec62aea2d5464e4c55967a314752d65f4d) (k 8 15 0x1595754f51c2acb75c6b2afa6a495354e686ae82ad0e6db169a50d231f4ac9ba72a1a6a50d3751837687593c94d4d58929b752b7435a452abea1ce67a50d356d9354e54347e5eff14797a2250d3d36caad345554756d4f9aa872f7fa57011a63864a4c8d35ed3538546494c5384975694747d3d53c9ecbd6e4053d13d556d2c0a5325608ab56cc736d7b0ca3d8d13257ac529ea3b4ce14d6720b8d658aba96e9aa72aed3c5c55facab73d2bec5d1e2313)) (br 154 (k 6 14 0x29241b1539374648b73858a675bd5f55d9c9bb132272b4a4556ba28d5d5a55a6e92b9ec94fb48c5b95a60c0434a9a44e7a52863c4cff30d4d6ea4b11) (br 146 (br 128 (k 4 11 0x13d57af4c370c1c4c57ad357d434acfb) (br 136 (k 4 11 0x5344f54d6b9923da8e95b14899f75f50cd3) (br 161 (k 0 0 0x0) (k 7 15 0xd752456a77550db2dcc9aad3c9dce43855f315169d9b7472b65d86144c511c452b44c14c58a0bba7b5ca3c4d316985e95aa68bd2b74aae8bd576eb5515328d7b5cd17472a69eab63da773970c1ca7a8f2b2aaa38a9a7ae14c6dec78e1a78c54fa5f2327a9796e4ee262b5392edc2afc7c1ae57af4b5315c2fb)))) (k 7 14 0x384c34ecbaaba5557b3856545e73131438bcc52b17b83c8cc8a92389a29892b1f070a631758d4f0b78f95ea7a0e97aca9595d8bc4e72505b11376b95a64dbc5d5065d6b6bb1fe98a27b712a32575c8a269be9430ca7c4cca275933988b144f54d88a522275f54897c4d314a5115953d5347fa0297a2694d7d6e227394c46956f2ed399ec458a15d8fa5f1145d314a686dd)))))
(br 105
(br 127 (k 5 8 0x4a427d4a3a93142c74b54d45ad6397aa6a1a770d) (br 145 (k 5 8 0x113385312769b913b79075793f2513b51caf8994997c7535) (br 131 (k 5 11 0x14749489a6ea3decbdd4d43045cbc774dd438e94f89a524de4b5b16797a4a8ba86bb) (br 149 (k 4 10 0x45c8098a9ea9a94c1535494496270d26b11) (k 7 15 0x8b0eef62dd2563a829da6a94acf4f098daedea795e15ec759db758eb69dd1c8e8a4a86d7c953117c519329f9d97fa985dad743af9931054a53d37a6492a9a9eb069f1708e95ebdaab6f53e26adcdcb1a7631c4f437dbd16385052dc963589e3da2eb3dac94adeab2d668a8226d8ee587f5bcc7b1905b3d6c8ecee272f)))))
(br 99
(br 177 (br 125 (k 1 1 0x11f) (k 6 15 0x1870d18a709353f82f8fe57a648b2d74f122d1505362d94f54ef62bb2f5054fad882a65416dc4c28e3aa68c586a0b17)) (br 189 (k 6 14 0x45d6f51c61d698ea2270a271f4dd2329eb78c3c4d118fa469b93b1ee2e9d14f56d6f89a3ea3a6e91a2c16ea0b14ad5553516e8fc94bd89a024753b8bb0410f4f23a829833789abcfb) (br 201 (br 125 (k 2 2 0x21b31) (k 5 15 0x15e5bd1f59d4fb58d6dd94f4d52f6d82de9eb7acf87ada6f1350d53223232d717)) (br 207 (k 6 13 0x44d5b3ecad9f656cfb458fb51a74919f6af0c5384bd89a028b9f6c107318addada59ca3ad96cdb2a6a7ab68b8993b54e2eaf9f64be4787) (k 7 15 0xfb44ca31c25b05497e5896c7328e264ec61aee2e919f7870c538535898c3c4eb67da2c9d9b6ad9f647d2f48c1c25b9dc5cfbc3870a6b1348d5b3ed1626cb7385469d18a44d5a0a1629467096e56c4d118e85bc4d015eb044942d916c515b2d9b6a92dd35899f6af)))))
(br 93 (k 8 15 0xb723a7f92b6be7c271f67faad5b18670a3a7f9fc2f5056b905709118e9867f99c7fa3ea394791a0e8b23a82a2248d6d8b93b48d1723e4d6468b96c64ad4aa48d11246b6c5c8fa4648e2e45d114155221c9e550f93541470b14dd20a4158a4057a26dba414c52f4dd2d9546254d2320e92a9f5b45dbc2b697c1d11918ff4be7695abc286ad8ba0e24aad8e91d4458a22e83c954d4757ac11fe83a2e9191f41d5348d173fcce434c52f4dd4148ea1a36d8a829ba671892356d1648d5e4954d22f1d6093b5654f30ce13fc88c74474e18fa9e5f9fe672468ba0e8b18a88a9a3fe3ac12bef78707f9871f23f2f4acfb4c61a808629bb1f4bd3183a0a314a53762253c5197f1f4ec839b72f28eff8e85ac34a18c362c75051498eb862f63) (k 7 15 0x2f4c13463aa0c1d110b534553559354585b57a9a9932f5fc7f4d89ab132f5dd075bd67adaf7133ec27d3512cb3b58b52a4714d5164d9073fcd744ef61c4dd4d4ff9d9f71f23aa6a0b17060b14a9276aaa0b35494b6cc62626f5b839f62f6c52a4b720ee14d646262b585065ea7d6d1604eab56ece54d5bbd9b7134ec4d626a6a0a86cac22c9fad84dc7445c4ef69dc1c88beec6af)))))))))))))))
  · exact (br 138
(br 141
(br 137
(br 147 (k 2 3 0x5792f2b) (br 151 (k 6 12 0x4cc5ad334de723aa3a6481b26cbfb3f6b16e4398eb6c7266538d129cb54ce723a8d164d9d8f1a254559556d6c3afeaf8635aeb72b) (br 155 (br 87 (k 4 5 0x2564e6ce2dca350b44c5) (br 103 (k 3 6 0x16a4ca7ca326ca7) (br 47 (k 3 3 0x16e9f2fe7f) (k 7 15 0x52b449929d330b5304fa2d70a339537f05e96a5499262d354b525355053f8f0b532c556d6bd3253e27ccb5290e1c53653dbc5257a2f52b68952539926096e152528e24ca7c5721cc162d7c0fabd2dca967d3e538bd2a4c129ede4f)))) (br 183 (k 4 7 0x3257156d391929cccd5523a64a4a99aab5f) (k 8 15 0x4ccb5a672b2aaad95599a6a4cd9269c7f5ae5647e7c23d7a549c224abd2dcb53045290275aa9414d53316a99d9d922aa3bced4b18a68ccd298e8d10a21dab3491a227c8725d2c584e13469b3395d7c16b9b5ad5b5653352e566491d17999a972b266c9afe3c2771d324aacaebe67a7387276565515766aad8999582d53e8e9933b56c4f9934116a60993354aebf7f276ada5252d59556569ca664a55d5655b4cf1e47571325554aebf77)))))
(br 142 (k 6 10 0x97d548ba5ec5345751a262c1462cc5515a2aad2c978c1326aa14a5ed5479255a22bd8a16ac52bb55a5cdca594b29e6f49) (br 112 (br 156 (k 3 4 0x3ed8468db525) (br 93 (k 3 4 0x878bc3525) (br 149 (k 5 15 0xc3af74d4a5174cd5f56d3f54486a4b5921c5352968a1a5652992d2c4b4cb68953050b55790f2f) (k 4 5 0x13529a43c945e96f19087b3a9737)))) (br 147 (k 5 8 0x1368f51a5e4946345d0ec905aa4b4b57b2243aeb2b) (k 8 15 0x8ba236752c4db3ec798e86a572f41453632282409a30daa94d1470da48aad9d4b13653cbe6e17a5a982a3928bd304c54650d4949298b393ecec2769fd9c9dd2e6e86a57770c55294263946539522844954a37a473b5e9254ad82871254ad8a1d5392ed2b6087d494c143db4869675b4a096a4098b55306762770da491715f33d6fa09833b92951306575913a4a8854458a54828d3ea4b452506723da24ccad6a465254dd232a24ada254d157a514c52d6b2af)))))
(br 127
(br 136
(k 5 9 0x29492a92284b380b04a90b79ea964965e93b442d647cf666a4a4a4cd2597a4ec5)
(br 156
(k 7 14 0x6595e5d942a509992ea7c05254e902c114aa90b732e7a8e93ad11a2c94348091392a1a43502b50b4b452d9eaaa449334b602a4a1a5652144e4a4f54955501434264bd6f4fc9fb449bccc89c954f358aa9f43e916a122680b450d53caabd)
(br 146
(br 100 (k 6 12 0xc5184d142acc9d17aa30c52750abb12a4eb044e8d142b1ab728a1469b20921344c1b68c515d5f398c134ad41d982a08c15065aa5) (br 104 (k 3 5 0x809af3d1266bcbd13) (k 7 15 0x27caf32cbb24c4a88093ea32024aa14b730820b2a5298532214a31252118499389214485594a4fa4247b5c599964ca42bb3caf49d09928ce1809765753eb513e388f2265766bb143e8ca1652a24c49a94a36b89b98d9dc8499a4e9dd65758085993a52a54c532d76c1)))
(br 151
(k 7 13 0x5098a64e34b38c659917690e14c9a2aed14386b6d1ccc65992a317aa08b72ccbd3e9a25ac345cd63b4b62a2a6686d3c146bd305162ece1304754c89d294a3a08aa9af6968c641968b54cb3b1b3e5b51d314c935e9737156324d7b3876d18b5adea326d5b32d1632cc713)
(br 101
(br 176 (k 5 10 0x23a9aa833756c90a6f53062c766f4b53c4f559a28d1b4a425ac8c1a31d1c29f9ba9f13) (k 7 15 0x17367c96a3a8529e2ec9f91a3a144a99ba64898c99bb04aea764852da9ab64f69e4355d56e965a9354ee2652d5567ca5cfe6f4d0b53467eb7a269b95353d134dee64854dae92344cd79d26eb9ab64dd0da5a9e23aa0a33374a5358999f91e4caeb0e6896a48d214b54b4ed132ceaacded78916b504b54b5359d85ed4b33dae6e67d8713f6f91dfcb5a76adaa6a7a964a626635694864775))
(br 96 (br 181 (k 5 10 0x54c51aa64595659cdc5dcfd4111356e66a48aaab7338ea5a8c9674fd8352d3b22cb32ae6f4d) (br 186 (k 5 9 0x26aa0d84d1051ccd354b428e6690c4e9b0131519) (br 191 (k 4 5 0x535132ce28cb7a5a7737) (br 196 (k 5 12 0x2b290a47334a8735ac0549296d13144aa92295a262c4c4c9a319) (br 201 (k 3 4 0x10149c2ae973714713) (br 206 (k 3 4 0x9bc85671374ed4713) (k 6 15 0x1194853744c255218094b56cab89a32b70b76ee6691a7693a328f095aa84693b33575652d602a4a32a30a5a6ead93b33574b5809a262a9e28e922ac8b0ee971569da8e2634633a7))))))) (k 5 12 0xa1434284c21ad4b2ec734ca9eae886d2cfabd0d74f666c90ab8986b25d2ad1142aea1ab5)))))))
(br 139
(br 136 (k 4 6 0x12f4944bd2162b5c6bd6527) (k 8 15 0x9da94e14749da6658d3b9b8e195cbd4d0892d6c2808a54bc95688c7344b5255c248ca549c5ab8532264acc8cf7251374f5c28e9ae9d8474d79dcf46bd9c35e1b552ac5aec61a3639da7b37979334fd5316a9bcbec249cd7a685296a68cec2ce7643b852735e4aa30de51a5e4ac872572f277391013e98a5f18aa4a0269097cad3b3e9ce3a4f5274ec9ecbcaf8812d65f2b25e3c92a51a4f25528c51dd01254a925ea11334a9424eacc4bd4aa724c99a76a36b8979773d25f2b4e46b97695c95c2c113b9f8486773f4d8fa278be3253b17cc534425479416769b4f93b31c63a6e5e27f3b398b7a5699cbc5f27695a669f438296f69fcee9e24aa54149f93b4ad3e4ae5ebd09f5ea0a52b1c4acfa4ab05c226f7b4bd3f25e9bccc18b055d69e97cae3acb))
(br 137
(br 146
(k 7 15 0x2bb4d04ddaef73b0accce9a9da932b1aecda574b64c4e4c94792b2b233ce4c962971324e186921324afd66ab4f14b5ed9f95899a83550cec94ae9f8f276a5a56ae895a5d9f2f7735769f872f64ec753269695b264e4c934452982c516f0d276a2d569f7f192aa9739c95952d3bafdbc70a82304d15059222dae29f8795cbc2f4a52d4b76495b57e5727)
(br 156
(k 7 13 0x12b3448296a5e8d1324bd5b8639844b5fc31e3a99ab33d608610d53d4cd3c5a8c55253d4058251b3c5198aaf052af5355f66632c99a78d13063a91dbcb5a662d6a135cc58ea82949455bcaf91cdc6589d5356d5850d0b732c9e13b46ce26435ed6a329c4ca6cdbd6cdbb2d16344b3a9eada77330cbb990282e1c556d62d916dd8814145bade4d8e3458728a5ad8e572f)
(br 151
(k 7 14 0xc5b5a2c1bd235e8a52148d2d519255821ecc756c62a2c51a6d3b418cf5516e658c1314dbb2d16304d156c8b3143449e3fb2f1e2f53d1944c99660b1462b458f1d076196871cc9e304dbb2d162d4c12dd8ec913327ab6258a323cf629d569d876d193b318a345b5cba9555d551b5969544aaa0b45b394fbf94f5554dad8b5abf695853d161b5a9e82d1551c38a72dcaf11643aaec72b)
(br 101
(br 155 (k 5 9 0x1615acc716b5e98a528bd294a9346c29f0b78ea5606dbfb3ea6af4c54fade7f) (br 183 (k 3 6 0x4cd3d4ed1948d6b) (br 167 (k 6 15 0x2f7454854148d354adab23a82a4695e7c4f63a90a829ad8ca292131e7aa0a529a93b99d349aa8294e4c63b3eb1a564d69b7f3069d8c7486d7751415e92b5a9c21857f5a5a361) (k 4 6 0xcf99f4ee9a48d33b0a7c344b595a477f))))
(br 96 (br 181 (k 6 11 0x1ae5398f6f33c2df619b88f5358f5eccf99a76266bd96b4d95d7cafafe3859f6726ea09455d57b58d6f3869b4f) (br 186 (k 5 11 0x4cd3554541524afa473d1c501464d1232688734a98a6b9c34d) (br 191 (k 4 5 0x49c95d7d4f12b5b92e5f256cf) (k 7 15 0x26a91a9a0c9a6d7f768f19e2ad4b9ba769391ea30b5256a59fc4f1568faf85594e4f23e9eb71334d54116f4d478a498b4f0b75f2f85d3248167e9c06b25e56ad956b723ca3af88f48d3bb7825a7ab70c293e9e9e4ad3b67e7429cc7a7ade53d274dca3af8fe4ad9f93029e9b3d5244a96b01344c5afade254b53159f89)))) (k 6 11 0x274afa4ea7abaa0932bd11e4f95d2657aa923a2564fd55c2b506b35d2a50932101358f69542a1a254d759e0a27d1d5ab44359aec9))))))
(br 149 (br 130 (k 0 0 0x0) (k 7 15 0x12f52d5905d5834fb094f29673187a7ab68797a231d4ecb58ce4796e9c94b4fe5e88b5c3452524b9f4e57a5496a62a22af2aa8c8a79aeb73065e4bd2d52d59929252d4bd9c85be2596e104a8e61ad6ad143696626b24ce7a908aa4b94f344529c2b50d72951e5bccd756085a71f4b66d4f4f55b564acd7c1c257a3e96908afac9594856f532b233cee4a2666795f4b4862327)) (br 151 (k 7 12 0xbb176af56499b253928ab6a9e4650d1664cc94b55d85ecf672e12669fa96d71366bab6a79965bd874fe7b1d192559ae4cd7618f3b4cd2368c998c9d1b2a91932326bb5b9e9a32ccc716663d6e9e3041d966c54fc2b6b32ed36398a59268f222b33154ac91669fab699a76d79285b946d72d46896a3464a5bb24224c99296a50aee1b27) (k 8 15 0x2ee7ea7a6ed726e5da9ee14744ca964dc9bcf5211f676ba90e2a4bb405c253d6127f378eb2ca7a022959657adc5256557676a28498fb459e96127aacdb43593d4fd93aeecc38696c1ab397a789dd3caf386de29e9db5cc94066f2527aaa8accf6cea4a4a27e57cf5679bce46b95e316cf111336b9768e8d7475a25a99233c8ca3c55976b727a8ca02a30d780a33a716ea294690e7480a339327aaea32809a25ae2426f61a5ac63db36466b65da777f18e90a92a7a0375608559124c96ebd274d1304598bd519414856a608e6345413054a5bb243069652eb228e82566669db5caf96e9f95ebb9292528561404a920252a6ed13162327)))))))
(br 144
(br 130
(br 141 (k 6 13 0xa397662cc595aaa2460e92a8659d615552b50d3f33eee564c52d6dab913f21e4a48972a1cec5a97a83aab1d04aad4b992a32e1) (br 149 (k 0 0 0x0) (k 7 15 0x8cac262919aaa9e5aca92049328e632f18a70ce429f6b63c934cc949793ecb0c224a4cc04754a51a13c9c97731514a5aa6a1b5c3892a3cc7430a9627ae57a0f62d8a34d976b91615cc753a166538fab91475649c8e4b75ecc5521ae37af56223b01224950a5a4ccf2ea9a1ccbb4cae4b6c956a1764eae45da73311565d93fa593fa1b5c97a529ca2e9f89fae4715b479a1c758a4c5192e44a972b5275c307)))
(br 98
(br 142 (br 136 (k 4 6 0x9928695a269eccc2653b79) (k 7 15 0x63c26686aaa6f1b1565ab2c67a7ebfa7aa785dd0eaa439ae9bb042ccbd2acfa4fd234593f4c8abc38991f4b9b587d22c49bc9632ed6b46e2e1925091e9b1264d9565dae56a2d55f0707f27d9623cc133e7225cab839078d95f1305dd3e0e41eba20e995a8a3c1ec2a6923297375ad135358218cb34fc51d3f5444fa59673197a66ff)) (br 154 (k 7 15 0x32d394944e4c951e2651d7253d7f1fd3f6b8a599d5f07296b5a8635e672f12f32c8f2bd2983c8d27060b5ccb26691aed4783bfc928bb6099632d319ea9b192629d9474de262728f57c6c4dd478992fb19ae93a8b11) (br 158 (k 7 11 0x4e52b51c4f8ff37658cf60c4c9c8bb35d822af4f4fd971722644d96b0bfc7f9132e531a389b1267faadae3fd134c4b964855c4d3f35caf9c892bfcaf5dc1c5b4412727d2e62644ec645cd7494afa29254cdff11) (br 166 (k 6 11 0x13b50d1146c95e1cb6d2c55d2789a9e95d0444d828d997191fe97a0e8da2644d0746e8e46d1129eae931aad1f1a1c4512c45ca3264a755d1325cad48db0531b29134bd2b3fd274451b50e6725) (br 170 (k 6 11 0x305111f45a9626493244d832524a44d824956a30a342e9ad5c6c244cff60a72ca889b051a3691b20f5345e4b5d1393e8ea4c8da0ab658f64c9864abd) (k 8 15 0x60a23615a4494f260d145e72a2e98d4696154492c642e9723ede492a368ad6a74608711325c8aa5d6548d4ee14a2863d65694e58d11722cb5264ba2ed2346d15ad4edd41e8da4e91b6f55122f614c4839324ede4ce8dab8af3252b2a8a53ada290746d39c697950489a868bc96eabd0cb306268d9fe35d398394341e222a7415a559286a2aa6b091ba5e0ca5af38d92db47fa7260a0e889413264a44d2b20f79464464c95c8b51e4c9b699349d392ed59192b9cec953a46d074e44ec957b651318da8697a0e4dd434671241ec235cbb609319c89ba72a3a67073fd3b14fa3a77132771b2cabcc5e4b5d))))))
(br 94
(br 142 (k 7 15 0x41c75c693abc917baa556513b451fe4d8fab5252b28ea2f23aacb8152cbb4a91726889a6ea122e99124ca5946168579264fb5514b83a7299a4e53d3989a2f3d161536ba93ae45acc4264494b43d28683dd4a6892baac22858255aa8c12dd074a8a5a4ec1297073a8c91fe8395e990951f68683b044cd856b01) (br 150 (k 6 15 0x8f24acb2dca0aba24a98d1e9651d299b9375e5252e53d4c666a1c1c60e4b2f0abdd60ea1a5e60c8d2b1765492f50eba99a57192eaa6a5e92925574a95198317232aaa631b) (br 162 (br 158 (br 139 (k 3 7 0x6b992a91ccbb4e527) (k 6 15 0xabe95b389d1d434fc92cdd291933b29e9fc8d2b28e91c9c9c8a9264bb4e55d83a4aff24683a865daba93a4b19)) (k 6 11 0xb922e97a4ebea267f8b0c651ba3ac45f4ff58a9644d594668fa11ae1c51e59a2ea1a74a1a565757f55d27899558ba0e19ec7d1c5dc1d2b49e9779)) (br 146 (br 141 (k 4 7 0xe15b53b4c42c28f5568e52eaf132625c9c317) (k 8 15 0x26cbb2ad3328e36cec2bca3a59392eab6d3d3fa985aa7f53b889ca7f53b29534cc67a7f4ba393f9dc0493a76272558b75dccd3718b2dea65d9572727ea78a34d9392ccd74c562b0cee02ff1474ee032b06f586ba9c9764dd3f2b264cbd4151e962ec2be6270a9f4bb596126c4f159bd95665ce4acd2ea7071fe0d248d1cd74c4a22625135e76a084e9128f28e9593f792969cd553135eb20613049ba3acaa6a775d28293ad43985627a4e6d3ec4cac8a7a5e67d66a62593f53cdec793d648a1ae6d64e53135c60b267653e2717)) (k 6 12 0x554e50730445cbb65982839b45cd749d2721884c55361534549c2d4ce4aa154da654e160d545c8e1aadd42ee0e9c91e609d483982c69fe4ea029397695)))))
(br 90 (br 150 (k 5 9 0x2625192b174744dc041754d4960e2ad962ad4b2a546b93843fe0226691c06bac1) (br 142 (k 7 11 0x253434acc09765cd547d15d2ed275cde42ecaaadb5d49d7211ab93ed849493ab68ff41d2b03ab6a64cf5ca840612e8d69928da104a5dd957250cc4176a5ae60e1434caeab0ae5965b8ff33c83ac259a874b2762e49118942b2d74479fe5c92b1ed3b2ae86bac9d8301) (br 146 (k 7 15 0x147a5a72e14cca399e9c95e0afa3d2efe839472bb55a7c4ca5a672f28ea7a732b19ea795f272725daa65fcc94e626ff296aea7283c6c27536dcac227562b2c5c93a0e0833b4cdfe2644cc5ccb4ad075c90727699a7239bfd8301) (k 5 10 0x2babea9aaaac664976b94c432d725b89d9f49d99e732e52760a7301)))) (k 6 13 0x50afa96d15654d42de02952024aaa2b2db45a48d3aa6a2ed2b3d14e586ca575cd45ca722ea12037d4b68a21c932dccf4ee6a19ec141ca32dd2ab913d6096e5d8bb2de025cb2407a46c1d2b44d72e1)))))
(br 150
(br 130
(br 131 (k 7 14 0x4a51750daea2a3a4966280a44a794e4c64a58e2e94a364951b6451d4053ab91638ba528daa498a8e46d295cac498880a9298ae4818ead480a66ad975174b516b4d6763a9493f50e1a1667b2accb8ba36d1) (br 141 (k 6 15 0x5e6beaba8ebfcad915b55b525670b12d64a5c9815b692b38b12a4bb4ae1aa1b84122d195ab6435c25ca92a1d142c64a68af25cacea1ceca19435bd2f45e931d) (k 4 8 0xbcab33b4ac68a3a2edc25c9525ab2c9ea4aa3)))
(br 134
(br 112 (k 7 15 0x97934394f47538902448bb2ccc246cb728c42a4b2f48a941dca714e44a950a063ab2a524a14e2224a75b8fa14a8530892b2cb75d4851f522b114a42aeaa91255d6365d4aa236d12b2c49458da632523697c5d4f42952bd12745d4607158a7ca0cacbb8d96e9d) (br 104 (k 7 13 0x11751a5ea5162648839028d9c48b9571116295c954a6d0c9529f435c73588b324e8dcec57a4e83a1c27c9db5d6259c5d4a850a2a9e67e4e853589132d07da92598a36202854e4aa28d0732c98c6cc2bd12551851c9451ce5431668f93864c9e229591191851a5ebd31c51936b18d891a2ed71ae48d160e9d1274c4d658883abc7d10a4fa9546b5) (br 90 (k 6 11 0x2544889f2f28c4299651ac4a916298a021468396eb15050116251cc64a4c4ffba85bac46b28e72c9) (br 88 (k 6 12 0x38a947d0fa529465b9129114aa9152951469d24698841e628da443128a4892446d22612764a1233149cd78b9074c69ebd) (br 84 (k 4 9 0x282a79168b946a52749529e8ba82bd) (k 7 15 0x8ba8252d434e4851ec4bd4b92a0ea0a2ea323ccb35845d4645e0e659af3e24a83a1c4064a83a828ba8e622cb5948d174bd6b2629cd06369114a208ea268fa25c6b52cced05814a84d468bb29cb74e8bd1f49d3085392aa5274b731cdac9))))))
(br 90 (k 7 12 0x29ab927259b4459d24ba8c15893b49d462ee5f251972b1964fccf4749f51cc41d5395794b13ca35cac62bc2be5e4a946d11f4b68faa492f5d6f2b98e91b4748ea2e8d93657a8c8ba46b198c1c92a5212a2568683d54a31515cdb5318ebfc7f9312e646948559acff286bfaaaa7a97072dccb28650c609a34b83a8e3b01) (br 94 (br 141 (k 6 10 0xa2a6294a7697ccca6a5297962d8982d12b258c94aa95592a5610e9f1bccf2c663170a92ed4ba28b133caf98a3b07) (br 139 (k 7 14 0x1314f45883f3452a9e93b49d464f49548cf72527aa493b9b93b92cbc4f962519362c63259d33978a34bcc25592a464ab2545f4bd22464b928d2f54b2c5c9ae2545cac4a3b189b91c1c2ccd71f8b31948c9f6bac1) (br 140 (k 6 12 0x8b1bd4328a98cccaeb44a2c94a18d1379162f2c59675b25e9ed0d3b92c9c0bb97a6e9386e3ed4c5893da3cee4a2d72f41c97a4e9bc957945bfd2b) (k 7 15 0x2e5494c46592a49d47012b297a8e65a9e4c54f5169653f06312aea8f594f49fa9f4bbd8b12e465d1531097abebfd65ae5eccba2a9e4fe634bb594f576b615e47b1e97b5cb6a8645d3cdab3e306baff09b6b92254977451525895f319193d94898d3c4aa628b0c25c5494c696ae8a59cb463b07)))) (br 142 (k 7 13 0x65117689825ca94750d10b501609c27d14a70a148d0b94296563551609795b54f4ad195253b591335c843c1d2b49d1b688d129a8394701203494ed2c56c9bb254fbc935b69073fe86346aa14ad145cffa48d145c5c9a28bc9cff8ccbc60a02232c15288ba757241d1b45c28d724794e4f95657a75a295) (br 112 (k 5 11 0x2ed2b25e3d9469e95d25d8295c5d3327b232a6baa764ee5e9ebfd1b) (k 7 15 0x4c4599164aa44a7274c713383a569190748dfe48c5590e41c9cff888c728c9749cd75762e8db041f4cb2250a4e8ff4ac43c1d112ba4bc5d1b60ac41be4e2c581445414c4c148d2b8b9fe06136ac4c1254c78c97b4fd3145cb3839174646f5be36b914725e76558ab88a46166872ae0e35d274aca9a566b25d318ba36d1)))))))
(br 141
(br 130
(br 156 (k 6 11 0x1135549dc34899612c54a57b142758b810b7b162657ddc92ac2aa8a950d136296b5921a3e961204b562c7458d14e1) (br 162 (k 7 12 0xaea823ec65490bb58919a094352519555220fab12450a50552b9434868fa50572b501665683a14a95ca3245e1ae107338a9a4643ede50d5550a21a852a90d55491368853c9291a54a6565e68e48a1451e568ea7697a534b5756ad1) (br 84 (k 5 9 0x4641f4994ae2657b1444d8ab526a505712452b89ada9dae4e1) (br 90 (k 7 15 0x1134ece147452d7f89a3a475c29dda4aca9ab4a828e89fbf977b8dbc5d571a697a94a3a86a148e9c2bb12b1d451ed29f5fe269da3ba52268ea7e1149dde69647571b791d4d529428e15de644acd6b391e62a0e474e192a1b8d099af2a1c755916150e8e5dcee4aad84fe7725a491d838b0a9aa4ab6c3a5e94a834718b1d89a1b5d14a86a0e3150d899c351) (k 5 10 0x2f4b138446465475515e96228347564e14ecbb1c2929231d5c9412044cd458a9d)))))
(br 134
(k 8 15 0xb713a5898e29d314748d5bd14a0a4e29d17a2abaa91522dd3b3928a98a26308a8a44a8a74448a14e962a8ce429aa62e28345162a0ce4fa514244b1228de30a74a2da56f5964abd112d08a358848a728f28d3a2729d6958fc68489429d2a4b1a28a1504d0d16d24c51329517506a21ec8f28c589473116251c9c4c68aba9499cc4cb0a631d139574c2b88629892258a9592b5095a94912f479a298d2c5511e672294a2ad2a8af447b24325468387d2950ab129d3a5b52532c23d074e9e5671124e8d72f06b5b8ce658f713075428a633a0e65936b12264fc7745e3a339310f52744d924fa8d6ad10d1505179c89da889da28da15e4db450a14a4dc5d521929c9764f9629b12b4e50a47abd6ac512b2ed8d5e495a3ad1177412f325a28bb28a48a3ad157541a8952e1)
(br 142
(br 136 (k 4 9 0x1514e922b94e4c134531266bc9a2c5) (br 139 (br 151 (k 3 5 0x316debccdc1ced72b) (k 6 15 0x4db1450c6f5caaa838c1ad6621fc8525d364fccf9db3e93a8c18ac6af2a8d7d6f1bc4e94e62a7eb287099af2b2d16b2c6ad25aaa29518a4ae441c4a129d46284e1438b5294a72ed2b75)) (br 137 (br 90 (k 7 15 0x12f2d2bdcdc61e8e99ab6bf83d3066e8383d97d743b98e958acbdaea61d7f56d3741c56d8f2fae98451d7741d37338a2546b20e545314fa8531662aeeaaa629ba0f4b25e99a96d4a6e539a33b935495314cc316ba4acdd3e5d5334bf1e4dd254cd3b546f76f18a4c4c59ba0e31e5f39) (k 6 9 0x68d144c9a25081e8f2755454ac124a42a63390d13ea0e1932547961524d1508b9173510fa5798ed1386f29d13a579721f50a23d82c5)) (k 6 11 0x5552509b306c8abd9f9f89e3ba8c1dd46870bcd164a1e4a3689254fcb9344a553d6433cee27abe2aaaf62ca8e7e7f4b))))
(br 154 (br 90 (k 7 15 0x3a8cee14c43b876638ce258b21693e88e50b45255253110a47b153e1d55127d4daa92f09fa691adba144f86625d2ca949e5618ab696cb6aaaa4d34509129298a9d9c869344b71b4a69827d4e426c7ba68c667df49398e36a759313) (k 6 12 0x4e4aca624e44e531899593253183d74fa2baa92c4b90eaa509d89abc5794b4515589a9aa4cee669284e50aaf274a5305a2c5)) (br 94 (k 7 12 0x68932851b444e668b932a927452e8a23d8b709395166216262a524ed1498929a29554c6bab511eb799ec10c5a396f4ae4f398989f26c4ea8c952c59165c28cfe4c4e14f99f834a62e44c49e265889d316b3455a44a62658b063325) (br 90 (k 6 15 0x26d929cc4d072bcb9227290cb3056268565ac9462be60d2c612157f5a427e8ebfd744ee96dbabb57276a3a636f18e3ba57274e6265153144e0f25) (k 7 13 0x3ed744e4bbaeb04aea2e57532a92ba6d0a5629c2516ba488aeb1aa560860d7479244db25182294bb3046d1113e8889f532a962db4948c1888fa134c53064a489528d05b54ac12464a949252a51a9514950e228c8d12bab913b45eb258b04a2aba44c79255a260b164a9d18244cb907d4449d6893eaf2ed3922e4caa45db068b4d)))))))
(br 156
(br 147 (br 136 (k 4 7 0x12f0a1a569d6891762c348698b1d) (k 8 15 0x2b695c4c55a56a0889af53d1a264a762f25535233fc42a4b0114689a027fad44951e4d912a49a2509af351563792eb7a9e9598e2ed2b4ed4d1826396b258bb149285aac4ab24ca5518898d695ad56e49489a86496b69da8c5a9a292add7a15dada772f44d3d4ac275625497a5a8b52f676a32b65dadd924ecad96a899632562c3416b5b16aa30bd1d5472513dad976b7869254bc5c551284c9999a33d28dff1d)) (br 130 (k 6 14 0x13116b51ede51e9e678a933caf2758a3156b1315562a7b2f4ad29083b154a5896a48c5c6296b1d2aaa4a6297a5692a3ae1) (br 142 (k 6 14 0x2d6578a35a4c5a3dbccf0d1d39965bd3c56513294c92d64a2d55198861274b5295a22e2a894228662bd3467aff062a2cc789cbc3058a44d434ec449b8bbb666bcf6be6793d97c5c92a6ea3a5f23) (br 146 (k 6 14 0x2fab8a6a94d3c67a9eaed1c5eb1aae870d4e7a2958a35d134e96a54d475799f074ac44d7a1475ec4cfa44d3a52a7aff0b57fc8c264a352d7a4ea7b01) (br 154 (k 5 14 0x18aa78beb154dc284ea86c20fac5536ab1322749226ff50c274af89c052b22729226a1a5711) (br 90 (k 0 0 0x0) (k 7 15 0xe14c4d725ebbaca5bccf8ba9a1c252a84e268a631322f012b297bfc978cf8bc1d2b20f231ae6794f0de47a9f3d33e2629eaaa9231e7b139794f9595e28e45e7b13839139483e9566b94a579833d27a57a749ed36224be46c5)))))))
(br 159
(k 8 15 0x70cf53528a70a62a8c14a29ae4169e98c9492ca4197319e96a27a2fa76cb4be3a1c3074bd3b82c5c5855727b254be328bc8c50d374a9434dd3151a7a0958edd53d9291d4ee5e94a46ff4aca1a7a928ae95b4ee5f1d2ea62d5bae95b5d53da2c9460a5ec58c80de67a8cb75a98e5653da289da8d4b4f64b1d48d6180892cec9ee2e2e45c534a15a9a2b728a5a96f2f068adc4914c7b28d6a2a68ba3ab4a9aafa8d2fa2c961b27)
(br 162
(br 147
(br 136 (k 5 8 0x4eb442c513b29179194139b144e96262862a034b44ce72513a54a2e6288f215a30d) (br 134 (br 91 (k 4 9 0x852a453494b157450ad4e1256558a34bd22d1) (k 7 15 0x55a2c7d2d4d113a9888f6345ac05a25898a14a85708914c501648d1384c9298bd314c92e95924cc7bfcc93385297a68b4a8520369244c9388c9384f7250fa68a2e0a55ab24bd3864a17322d926b9575327b4344c58d2e5ea3)) (k 7 14 0x4c53d29ec5897aee865fd69504cf9da56296959cc63b1e64a2e2bccf95ad462d3e272529a97cd4ff09ed2d252ef1e56cbb5996f50d334ad4f57e2f1d08f384ba9322bb25a5ad4ada76a3256b714ba79fe24b4b5656b438ea6a89c045653d1837527ab72b34d8e89da26959cc9eaeae192848d1e2f99e7fb058b19)))
(br 130
(k 6 10 0x15f23d2b02a5970123d3189d35430b5524d189a872f1763795e4799e2e448af626978912ed2f33e2e44e5307)
(br 94
(br 140 (k 5 10 0x27a3f91ecb27a67c1cac865c4d2b48e8e5da7a9bc9543) (br 139 (k 3 6 0x16f42aba5dc7531) (k 6 15 0xb883da7ccba3a9e97857d1c97aa6acd54b7aa6a3a9e97b5e0e5dc954106baab1392a872924b2b0a394783a144f2ee4a94bfc51cd72ee4a94c8ca5a7a1a32532cc18991352e5e5da564de471d)))
(br 90 (br 139 (k 2 2 0x25f1d) (k 6 15 0x12556d3704f993254a46493f352a31d4292527833e8ea7c951d4d69654c4c929532b0cb89a4b010a5d1c3ed55012ee4a9ac1c4d60f23)) (br 98 (br 84 (k 4 8 0x44d2f4a5194ac88c8cff0cb4f99e83a5f17) (br 96 (k 5 8 0x59ccb5954f12f8e9af6f12f8e9066bd7483a234b22e9594f839febb) (k 6 15 0x28ea7c4d2b48d1902b898f6298ce8ba4711222a6a3c8ba574329e91cbc2bdae3a977072328eb2c13db5a162245e9aa1a5e478852ee0e659b48399679))) (k 6 12 0x649725ed83132ed2b48cbe9225db72566ab0728e9bc64a69969784bd3aa8922b93445ed4f4eb06269182853ac1345ff1d11132d2f89a4735))))))
(br 147
(br 96 (br 154 (k 5 7 0x638c95a84bcacd762c4c5aa4aabc045592f8e92b4dd1331d8b11) (br 158 (k 6 10 0x2e6958a52f48bab35d89c955112f13c5f6291e5457a67c6453e2e45ea31d11da1aae2d2bd5764b01) (k 7 15 0x4ed2b25e5ea9e0f645d1cc95ac4d013fc1cd653857a2eeba4aeeb192c29285ad0cc70ff45d6ad8b3263d86b25d54345cff5186b8d7b08b331e8701a58a1c5d4f17655a771997c74479723e91a287252b2a4aa2a52163b1114789aba7f86ba755d8ca2e22297ccc4665e88a96c72d63ac51258ba52a089298b1d2f6322d4b75a4c989851c76234d))) (br 146 (k 7 13 0xa5a9ea1ad3011763263a7f86b4c52234491406d30d15e4ac67a38a32dd2b64c4c4ca5e8993b44cf651c5c5c8b152847c751368858c6458c5d135e8b3324b186842b458a2669aa6e9dab21ad43a5c041367928cb76489d96ed18e9770d27717297135a880912bd1465bae4d11628b94b89ad5235d) (k 7 15 0x4351718f5aa2f1d028ebb1945e3a629529a85199262d761a435220344be4ac745192aaeb251e5dc351345d6b2f2a27fa2e518ff05298abac65174e96b2f8ea648c89594957592b51015ab461a1a30d3fd019a8536663e9014ca744acc780a5eb58eadc1323eae53a5d5014d5a2869524758b11)))
(br 130
(k 7 15 0x16b254c5295445c9624f5c26293d4c41f65e5799e98ae4b119683b1497af55219d4bebab4d1c9f1755a64a6898a98c7465c056a53c62c1cd1acf2f32ea3130b565a4b2b05da74a92d65e33d2f838e12e52f2d59717)
(br 146 (br 90 (br 131 (k 4 6 0xbee12bc4a94658bfd3128e4899313) (k 6 15 0x51d2f1769528c7097aa6860ad34d4ed4b53e3a5ecc71dc8b4889d4f89d16c31916a5b04b5a975da384289f6952d931314760ad32b48c4a946a5a5701)) (br 72 (k 5 9 0x34463a963097621483d2cbb60913406eab4af42c49daca86a5) (br 96 (k 6 15 0x6bb16a782ad1e2f8fe8b31d2b52c4c0fe97a9627114045197622d5352bfc3eab2c0c1c9792aba962294b12ae26918bb35e0ec515d2edfe959811f55d2946babae183a3235c3e9af811a26bd7626bd) (k 4 7 0x172b0c1d1323258a22a5146a58d189c74c5)))) (br 158 (k 6 13 0xff117549fe95c050748cd894a4c8c54e943196c5a88cbbac642a6267f9af112336920e8ca23350fa529c24ac6bc651162b042ee5e5bcb7c5d3753c5daa32f26f2b48d831d) (br 142 (k 7 15 0x95286a5444ae862d46222bb1353e5e4bd174ae869d0ee5994f276021465ba22a1d2e6e12a4293a22cc752d84baaab4d315118986393bb7c4e5e2975f4dccf53e5650d6f1bccf2e65da872f8b9114de46c115d8983e8a75c9a262c4d2345d2b0fa5cc058214b536bea7c4d17658a5bfd2ba184588b32cc7d195b5af1f132871748e5eb5) (k 6 14 0x12b51cd74bd82304a9889971350c51cc989c1c32d5329065d762695c646b9fe94a772304acc9a6b04a6b2c32e8e13ae14a60264c1c554ea64cbe26b5)))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, true), (124, true), (126, false), (132, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, true), (124, true), (126, false), (132, false), (129, false), (108, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, false), (123, false), (113, true), (124, true), (126, false), (132, false), (129, false), (108, false), (105, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 124 = 1 := hmem (124, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 125 = 0 := hmem (125, 0) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3.main
