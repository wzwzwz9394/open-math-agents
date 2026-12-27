import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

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
    ClosedState 116 238 (0x201000480000000000000000000000000000, 0x4300000000000000000000000000000) ∧
    ClosedState 116 238 (0x1000480000000000000000000000000000, 0x200004300020000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 140
(br 154
(br 86 (k 6 12 0xd3364c91927117a6597264a044bc876596e5d95e6c992a1115639124b9ae699928394e6cac483a7e50895a096231ca135ccf3662a2ea89dc49da2b91286d291) (k 8 15 0xa11678aa623da76a6aecd333cc70cea2662408a0974c495dcea1539488411754d50af433cbd5d49221c952f490aed0a25461274a15c69a12a9eaece531d1321ce29cb242ea38a252a658892bc614e8896397629a63a2479505894e57a2f485535754e4716485d27cd7325132f4711464293e65aed42cd19ea088250931488975756f334ba2835533b7138866c1c2eea6aeae2cf5a55bba8b7abb3f4ed654cd6354d5b55672275130dbb8b13315a5c168428992a1a6ae48a90728c3cb2c6ba246ba429f19621a68c734cd9155a6b12cd2e865aeca736465b2244b34e211ec72f4db32cbcacecd35cd319ab3d567219253b4c64942659aebb157cc8a6a72892876a9993acd2ca4fb650ab1))
(br 133
(k 8 15 0x282a6c3c9152873aa9ca12272db6433f14dab8a9a0591505218fab73d29a2caaed44b19aeaa98f4d2bb3da994d4f6b61b35532465aec899fcc4536a6988cd36e2a6453dad93d214e59fce4559961ba6c91e532ac478a6cba98af2ecab32ce614d90b3466b64c937506272c729ccb334af71cec66996648cd5653d6cce6c98bb2b53927cc96cd2671cdc0c732f0b551973d5289eaa3675bd379895a196d1b16c19b6b3d553d9f8db4853d6e85d9975954d734c45eaae9fabf414dc9bce62b33)
(br 127
(br 105 (k 6 8 0x18d29b3d484912a6aa8bd3269b312b68fa5ea9d048a922b2aab391392b567a695155d554e6622b58d556d33b) (br 81 (k 6 11 0x1512c697a3ea9d055f2832125eaba4e90cf4455aeaacfc5e955639ae6ecc46ea0e263538a8d732eca336ab39) (br 73 (k 5 10 0x2429faecab2dc244b75cb1c5d8a563b2ca70a15db34dd) (br 169 (k 5 9 0x374c735c35eca9c93e27c86bb0d75d99a731ae639654e5915da0c5a4fd5d99a2dca526d8ecb) (br 177 (k 5 8 0x20c7327539244c707352ab62cf3b839398aaec9da72ab) (br 156 (k 0 0 0x0) (br 65 (k 6 15 0x18e595911cccd31d76e1cec5dcbd5f0e73f16f9da829ea628fa4e97b2c9f98e6e9966baac9face97e8c535559da3e939679894d4fe5f93) (k 4 7 0x35c6497a669aebb2accb))))))))
(br 151
(br 82 (k 6 10 0x374cb364c72e44d99649ab4336c650450d8eca1f77a28567d393b58e1a6155924d961f4a14c56124263c3451b2f36bb26e59575616822c741ae95d989414c5599e9414fe42e5) (br 74 (k 6 11 0xdd2c4a919143565b087b25cddca8a12a4eebb196214713f57691153a6a7a31331534ddb282e6a2a0a434d376eac929aa08bb32cc9ac8c954ab4a0a6ea9a76b4a7a5a64229e62e5) (br 114 (k 6 14 0x4cc5d95a5e99e4f5b22b58ea30d931cd762cae9cd467b192831768b19e638a120cad5da4c28d7a6496e2829ecfd694c5725649356b2d13152659265194e2a5765698ed3) (br 138 (k 6 10 0x29ccb0ada0a629ba9b8d1752ee82a998f98dfc6d9b22c5964ccbb66d8c5755747e8298aa29b9512c69ad71ae67996699ad2a5336689b1624b67d8f39) (k 7 15 0xbb30aaeae4c28fabd2c5590bd435213e9262ecd31ec8956d52244a12a45db745db270a1bb85daa145e8bd648a0ab67d24d592a6cba517a668d91b285b2e542c4b93e926ac952552b4a69124bb0ab49bb751ba324d92b4b921aaeaa290d344869b931738529b5b376ea75)))))
(br 157
(br 170 (k 7 14 0x30a83a7f4120e9fd453123e93aae4c6bea9a7e1c6cd324d32ed3fd39cc5495e719b6558c96989b5458e67974899b6ac96244cdbb8acf65162569726c99e27e52b8c8b639a6559b77b176638b7162bb2bca57193f6c8bb2c5a6678d36dc3428ab29e99a335626db2c4c54166962334d332db739) (br 114 (k 5 11 0x1766399e69981486ca7ed65414c539167a9a62b4a425d565a0ab33d) (br 178 (k 6 12 0x1414855364d2754438ca56397265d8c4f531b7a0eaf94d4cd5f566cebb1a6639bb0f0e630a4e5d9620f636d34dd1b2488db3141d2a2548a2eca92a890962bb32d0ac91b739) (br 82 (k 6 10 0x485c5545b54c595263850909cccb5d8592f55a30b1f87d346593159d7632d5a47d9d87cf490a7ac2b2b0d) (k 7 15 0x2c25a642a8a634d2b33d0c91130f196bba6869996649a732d774d42859e9a9eab2bb43cc9245fa34ccb86e145e69a7e957545215067a2ce2b4f636d34a6a246599ac5acf0715a6cda4dd4a84ab24ad2c4719b665c1d6910d4ab74cf12869c3c6eaec6eb24ad2a290ac22b4cd9ea72a09d46a334a6ad2334d98391295228bb2acad27a8face952a8b3af34d5a4dd4350b75)))))
(br 70
(k 0 0 0x0)
(br 169
(br 160 (k 6 13 0xcf374aab534d2ba9eab68f8a6b64fdb794d456af3129a17c7335f0647db6accfc1ae57993555b6e260cea58ebe4557a67cccb19635346ddbd97aac9cb99ca868dbaaab739) (k 7 15 0x15b705150bd666ceadaf365555710a336f0a2deb0acf635c54a12b6f4e6aa5beca899632cad7abcc45559a63946b39b6aec7c33edb2cb8344e63271715863e9ccfc9c9552ed651b27edbd3914b5798866565b1a72abcc4e2614a54e6a33d))
(br 172
(k 6 11 0x1832e2b0c7c52c84569926bcdcaacf47195f43caaadb3f1925ee14b1e3e669e96393a42394a558e6f41)
(br 175
(k 6 14 0xc90519731fb1aaa5dcc4ad1765d593372a298ac7392662dae5294fd534a6c54d6a3e9cd559a60d91455622c7371ba67cceea2626eccd3f6d93f4dd634ce4217a6499f334862741)
(br 178 (k 5 11 0x556aeb3a3eadcc5614e4a6ac24c5551fb6d5ce4e90a728f85e99f5743d1f9991f4e6b741) (br 181 (k 7 15 0x2ae8fb2aad9855c6ab31485152e258a4252a2a93cfc456ce5c6ea9ecdc8aaaab8a63392aa1caaacc498cf573aba429cac28f95d38caed8c5b6ea9ed35619b8bda735558cb7d85519996f4ccc1cdd1f4e6b660c8a992b167c44a72db4867f41) (br 184 (br 160 (br 199 (k 3 5 0x16155d6356d33) (k 6 15 0x1aeaab3499c4d215d42f7555455d9fa4e9b9335d527ab96db1ab78326eb1ab62aea8ab78338e7fcb27e93a6e44eb649ec7bf22690aea2af5556f07b3155547065857bcfa42575619bac6abab777)) (k 5 9 0xb3c7c8a99ac2aeab3cdc33f0b21137c2aab312eb39)) (br 187 (k 7 11 0x4e435d8d9ba735126e9cf049ba8435d674df0a5295759eab312b6b1d846b8d73267eb1a6321306b19552aabdd8e4e33ce590a728f939616b63953958ce39b8a6aaea8a4e9be0caaaa2abac39f14a72c867f41) (br 160 (k 8 15 0x16f4cd3f56d1315b9ba669f921b198c99913adac65bd334fd5b44cf64b2b648513a692144d9e9317358e6eada269faacb196398a428f95754563486665d54d5b5635866e2f6c5a62b7d54a6d75579f96362d0744eb78324e56e6e99a7e58498aab574ccaab3eabcfd5bc1f5cada4e5866e5d57d56d615eeaeb1a1a909555355b55d619ff2c44eb6b195b2f583545634866658e4e5cd5b67cdb485619fefc395555d51520b8e6e92147d274dd3f56cea56d63575614393715bc1cfd56454e56157bb316fa8890dcd7b38ebab0931586ae22a72c9d214e6c638d374e53d44eb6546678f) (k 6 13 0x21e1533d4294a296ea59eaa8ad5d1f0aba959555662adc9cb08bb32464b5ca590a4f3f0b12bab3e6d760cdcaa553d15da89637564975455af3722aaaa6339)))))))))))))))
(br 110
(br 96
(br 90 (k 5 11 0x28ce336ca10db4bcb222ae25ece5210afa5a4289a5e6d9c6911470f146979c6ad) (br 138 (k 5 9 0x1334e56736d2f22eb787d5bd177196fb0cc49ca670725f3726299a5f13) (br 178 (k 6 12 0x2ed2f4c4c928236db56a5619ca5e4e60e204bd5852f9893943cc92ee7a6528a36e72b0aceada0e988bb32464abc5f9e90e97a1555) (br 170 (k 7 14 0x814e450917cc902c29b444ef651aae63d74a6a7426383518b9234ad9e939a58ab156b78988d2e4bb2dc9714655976a9275b65508b2ec972bdb6a583a9b55d2a546445414c626264ad9e8544e49be64dac284e9b494a82a92a89db8894a08a355cc7ae8622c902b88a7176a32b49d2a8d450d4b94b22324bb36e82988db52e7245141518456d939a5a264a67b45) (br 58 (k 3 4 0x535415753d) (br 202 (k 5 8 0xb0b234315657c5c47aa4568a732244a3d1f1ad0a2142b85) (br 194 (k 6 11 0x11c4b974735ec558af38ca787922568af6492f4f5768512f6457b252a0a9a9e9750a2528a4dd7632345878bb1959245) (k 7 15 0xb4a7241484b3ab656a0ea1e4447b23614c440afb3d0bb548ada18e341cfa852f21dd07587229e85428cdb2ad5230a965d8ab29c9097abb428945f5522c8daaea42408bb428d442d3b4a54da18ab8b8b94c5a91c7913e994585914e61e4dd7644d2f45d5a2ed9245))))))))
(br 99
(br 144 (k 5 9 0x2bc869129d29a2ea5d1c52a2546a5348922aa44751298a1aa5176b5) (br 151 (k 5 11 0x3d8967f81aa641a6c5296a294a94da4d330d65053d4463e86a62a30b7868931f6629e95abb) (br 158 (k 7 15 0xb5a1af21ed3f55eaa55d6d47aa5ad0d7992735d2f42c8d64791d4eeaa4ece220d44154a52d5525d92e2cb751b455c091d4ed53a8a045d4549726d2d553576aa276c1c9d7761c64d5e863263f4114a5a92a409126cc4464a7331) (br 81 (br 186 (k 3 4 0x50d450eaa2ce50d) (k 6 15 0x4a5392831f49d0d05ca2a5e94a4aa4483b2a1a9ccc4a2a7298a1bbb26286eb49390d4e6639f27293a1a2f66391)) (k 7 13 0xa18fa478e2b09334deab4153444c5424e831f435110af719124d95a50d3b4cd294c52a1c64c53645926872083d9065796ee324cbb279615550d47ca1c44ba294952f4b51245d2ec712dcd64a49547d0d4c4f367)))))
(br 100
(br 87 (br 170 (k 3 5 0x3ac4cbb4f487) (br 58 (k 2 2 0x27b75) (br 50 (k 3 6 0x4990a4795b4527b65) (k 6 15 0x13b612b44f5211fc931ac794d9768513d4e50bb510a56a7a350ad4f68ba515b952065ddd49e90f65)))) (k 7 14 0x5b99e56a6d0b116aa8aa07d42aaa2a92ae322d6e1f4a143555155361264d922955154e1069b44daea904caa5315397a5cc0c26d3dbab0a2dc9bb288a2553daa8aa4853da289d3285d4e54313650cc53d428a0a7eb3a6694a54794f60ebb))
(br 103 (k 7 11 0x244e344c89aac41e3a9c94aa32261b4a9264a151916d72623da964c54683a7abb1c6558f251976ad136559134bc7928a36a6645594a5549131852a67a4c626ab2963c94ee35a8ad41d4b5dae42b53951a065a93152cad41d374f576bd) (br 94 (br 93 (k 6 10 0x282a6cbd274e428ca63295b4327294c1ca0a9697cdc4894d4dcee28c7b298ca28d373112a6bace9892f3d) (k 7 15 0x2bc35c89285035a9224b9528996e4f46b44d5e9b08123caf25cb9284a96b9134c5229c95aab15a2a4999c8af21d6342d2f48a1ea30ab25dae338ea184974c6728792220ea91d546173414c49143d5edb)) (k 8 15 0x28cb71471d0ea9108a2cab50f0a326d424353256829a8545512db132a30e62d946ab54851956a95c88d2ac179469e93656add5e0da86a64811d451a26ab42c4cca95195e53b6c152a35093a1dca34c8a94a91e2a454a8d1650e1613728a8689a2451a6451a26a9558b19cd5328d36b75ab5c5092a4296a146470ea5d2d55a284ad3d8a121491254b5408b9244af5588395e4da848d2b56e4c435a633d5545e4a190a5e51e9dbd25e4ad9451ad54a1619da5e93a84b91725793b29a4e16e33a8ca72bdc62e491214cb430b716ee3a1d545c84b9c4b719d6750e764ecb994c1c5c94271cc4554e65794e28d733d6d8b914c651dc9b2b53d07b90a7a56946ab13914c65a18a198a7adb0ab9e85e4f4ee568ad508a1234ad6caddaebb))))))
(br 158
(br 92
(br 96
(k 6 13 0xbb0c440964a9574ad14145eaa88aba6506daae144f97656cd45695d32d144683d25288a048d6b55d2225911aa9aa8a0e066a751b6639964f91a234316155d2a57627e1e56a9456a1e0db9929e72b5)
(br 136
(k 6 14 0x1b51d206b528a7e96abb0872bd464d9315db1c25d395a8554daa35495e28cd689a163d8cf23576d711d5d89752cbb4e56acb15e8e94b40cdad91763d9122ee62db)
(br 88
(k 6 13 0xd698e209b55d2823661eaa9ae5d8d9569933522e97a77452ba9a88257441aa8ada2994639764b9929504cb5cb72f4c736546818995d93655b94659b6a5)
(br 152
(br 160 (k 4 7 0x28aab4d2d38914a44d8438cba81266839b671) (br 180 (k 4 7 0x32cd731c4d6c685af2bb32483a66e5) (k 8 15 0x9aa8b6316aa2b5ca2b245a992e54e42dd9a6b98e6c99219a5a96f8529a85a2e9de6451eb55d4c8bb365b649cd94e4b7578a6acaa8e14a6e04a6e2667550af5d9136ba72729921c527364594cb27baa4ce72531463a994e3aae6cc49fa4ca7226a729c527366ab910b5659c65e9b2638ea28d1342cab6b8811467232cc7d099231c95324651d4c292a86ad4a54c8a9ac6cb38cbd324cf3660e45cff2874d38e6787)))
(br 160 (br 56 (k 5 10 0xc911f4b9121d4a95299f75176d799a64ab667ccc67c74db16586a8707) (k 8 15 0x528ea449244a8f25345f41ccf24912411ca35a3eaa9ae10420d3465c1ccf24dd41d4b52249361146639c6659ae648c73250718e5d952cf1968920ab436ad2434a9839121f47512e951b489309745a5071d4a5bab12554bb324e5a68554d4e556889192496245d11267ab4821114a448ea41c5d194a9224822114a8399e35cdb1120d1ae6c97a72a1a5d9269a1123a9240db08cb38cdb364ba510ea5e9caaa96d1ae972246db3a7199265a1b072e8bb6f43d2a4b53955a81)) (br 168 (br 56 (k 4 7 0xf4651e4c90d987a97532dd39) (br 48 (k 5 13 0x3242654d0e58e5e9ae669b66493c649aeb754d39) (br 32 (k 4 6 0x17539584fd2644cadaa9a7281) (br 24 (k 4 8 0xca408a54c93c4c86c87a96c8d4ca2db539) (k 6 15 0x2d4cd2f44d9b4971946b992669fa9516aa2aaa4aaa4a50955a99a2a97a528ca990b4992dcb4286ced1d0ba56cd52f27ada324b5a9a72811921d4922e9fa9c8a54c8569324f5b5534e50211))))) (k 8 15 0x132208eab294aa29943d14d9fd54a2da44bb245a8aa52894b1ccd364c97288a31cd939445d695271075194956491a4e4f245cff54ca9ced35aa87294aaaa6a57bf589674adb48e519a54a34528cb8399e9fad49fa0e6797ac914a6b59e9fd549da528eda6c22aa64bf4aaa64ad11dd697b611ca5ace49fa5f1fe884c95b695542770756d3f5aaaa4a51db4d87626948d3242b5cab2a6b6914a11dcca76a5d94e56b472b5b9d5a91a2f592b4d874281)))))))
(br 68
(br 96
(k 6 10 0x2c62aa7c236c73511a752d45a475645419a96aad1b66999a5684699aa0a3ca79a8334974799455216ca5ac3c4696b39)
(br 94
(k 7 14 0xd33350a36cc747a0e2546bad4c7658d332d5ab1184329525a8655a4412a4c3610b096ed4ad5915a57d6b842ad48331cea365694f8b564569728b559673310d93348742c54d8d3e15e9b2acdb32cb4a6257adc428d2b328566abb65133365a9a6e15351632c69a67ad3756b8852c44292a3a94a368d35ad35b10a51d69abbad283dd61e21ebf94ad340ccb2a55b41)
(br 102
(br 88 (k 5 9 0x32a7c4d69abbab69fc3ca68ca5351742932d70a95a902ae90b3908f5389b6b98ee5) (br 90 (br 156 (k 1 1 0x131) (k 6 15 0x296a1a7f21204a6aeeadd0405723d324399f4d4d51790b22264a6a6b4b64440df662ac94d21c8133e82d72424d6831d)) (k 5 10 0x102a0a629cabc8ea72a732c1a958e9a954748ea96822949f98a72b7)))
(br 103 (k 5 11 0x8893148469729118e82ad46359d440df45f14635a2daeb516a38a22ad04bb5d1d4e56a4f95acb) (br 101 (k 6 13 0x16f398994b90a938989cc9749dca49e3a262811b5119cad419c956ba72b727c16a4bb5d1fa0941b0a22ad04ab5cad4e53b6998e4e56ab1) (br 91 (br 109 (k 4 7 0x53adea58d69cad458906a9) (k 5 15 0x33a86136518d67344d43a589b254b1b7a72b531c11355916d75aa0ea9294ad0a5adeb52b5aed9)) (k 6 11 0x16f2a55b4e4ad09b9c9616445594b414455a12a52ab53958b1c1e55a32298a4256b4d6ae521e222ad40d8e4fb645dc9958ac2889029092755d4152e62b4b5cdb)))))))
(br 134
(br 108 (k 7 15 0x26561484812c44856a5e9629b17a590cf5a96e58992639c44c98e5e9dc5e9f45346d29d62429326389b5ea0c33d6a6396e6497a58a3c469924c84ccc4612049a3e94d90962d70da9f9462f4f6276a6aecc983a5467aa25895ead) (br 100 (br 144 (k 4 7 0x4c4cf0975a8951d55258d351d19f41) (k 7 15 0x2a4e519e83ad29f95b2b3074fc41d34e2109075a53f534820e2b52f4a2394c3610e52d6c3a10c3910710c4814a871084312056a4d55a5ed0425d4b49d395a9a66381e53653ad4955d95e272b55ecc45353b5b91e6595ab1)) (k 7 12 0x2ae2eccf36ce2408d719557988db32d6b47642b50c24089cad5652948598af431ca5394e240ab41f53f295764fd3125ca56397a29531699b632c55d41b7a2f3117a972e73f6bac45a92e2b4b1638ad29d7a11e56ad4c72f5216786d2f49733daea9)))
(br 74
(br 100 (br 131 (k 5 8 0xe64996e9b20c66b8c58a82b0a629f97abb1675a9cacb) (k 7 15 0x16e711943150469c84b132ca68bd1af4da094108862b48b7a88a235e42409ec584e2c8b0218a821464258902505212070a504812c561ad979586d2970a72d4972c57665cfc898b141866ad4a72ec5f1ed3225c7b998d332cdb31)) (br 84 (k 5 15 0x1365194e5bac68eb34b52c4e52ec5ab4c2d59a58976db12ed719aa096307) (k 7 15 0xd732cd33348318e2d5316697c4c56a6d0792d4bb66997071ec40a423c96ae508f66ad232a94528f683ab4c8ad2294f25aaf44fd3125ca56384b94abb6d89892e56aec5daddae35269a5cad31d7a1b4a565865aecbd25c8f2bce583ac43683ccfc9f8591f435209414c75b0714d485327b262bcb4e266ca4fa95762cabda4e81a946d638d710220af2bb26283ad4c7668bb27d0f2b4409ec98a957ad9)))
(br 152
(br 50
(k 6 12 0xc7334c9102cca6a909ca484e58f8d9394cd3244f992b13ea9c4193e9c8b1649ca2c6638ba833243257b393949f3ea3c325626ca6cd7)
(br 107 (k 0 0 0x0) (br 44 (k 5 7 0x304993244c9f45e9924ca0c2ed39609925ab8c5a97a649b29b) (br 38 (k 5 11 0xc74389ba68fd9d9798bac446b6499304a28bd2653e338ea2f5355d8c1366aa2f672649ca7d) (br 32 (k 5 10 0x1cab1192d926ac2a42c116a53a4299182a29769c9923aaaa304c99a9ca7d) (br 26 (k 6 11 0x26abb182750a75a8ea4d88a9ab25393949a94aa28ea2c7351d54564840b04cd364b1264a5aa8bd9c9ca7d) (br 20 (k 5 8 0x1c45288a909ca51555294fab1192589452ecc9554e53eb6419271428bb2aa715296ac1) (br 14 (k 5 11 0xb1324228ce5a8ea9c9ca64a3c2ac9f265825a97a589ca64b2c45d6229475394fa9b) (k 8 15 0x2d4ccb5a228bb9aa4223cc772ac42d7322d70a16acb29c6227cbb3266a90b045d9ca41936d90ea52a649aa8a2f48d2653e2f4d9338d927ccd2c535116aa484bd4d57610290b04bd3a8bd9c84da1475649ca7d162648cd3fc73264a514aaa93e3aa72649ca7d5386c9cb07324e3106de93e9c992729f51e2aa5296ab1264c9658144c99220c9f4e4e53244c992719c51e0f2a5334b5264c9394295624c9927d658a52644c956589f53611)))))))))
(br 56 (k 7 12 0x34974a31e46499e87294324d33da0e2a58252d0c585115069a226b539541de98252964648b14b99e9f94a60c7c18ea9444b732d5a2dcbb2148d669b210a72a6b416459228a6d0aa54a8a42a830718ea5588bb1529ab0a75595452aa2b66aa2954a08a264a141d4bb2b6821b6aa46a95827d) (br 50 (k 7 15 0xa74deaaa29766490ac128a5d9b2a51e46094a9aac45953555582468bd589044c8aaa9c9929452b8d828896423cab26a81a9ccb6099e2aac14be4430859294b56144a4c9a294abd16a0835950461c88b3356085a9452f6c2c11396096441408f217da0905916a58158551185116c8b096a528b281445322944164562ad) (br 44 (k 6 12 0xc914b2120419e85538aa214c91d532528a5155350534514a39b229ad54753253947b0460c4464879364c24c883b24a540855a1c4fc4c5d2d5825148529622ad) (br 38 (k 6 11 0x444c11626ca2260ab421562908851d5828884c902649ed07282cf3055a410a55899232d8288852a0eb13051156de430552229025e9cb61) (br 32 (k 7 15 0xa9264c9205112a2889633f1524c8a936682555351d44ca06a288b3c6497967997071524296ac117a54852468c91caa9a08a22a4c251436a145158a428885f529aaadab2aa4bd48487cd4851d582163350a23ca1475396f20ea6d66a42b04215526c98288b3f227d) (k 8 14 0x504a0b24d914ab1444c1102528f228907295626ca2290887afa5d95aa55143695b55155827d10747a22589823073a4448e41e86044b15a4cf6b851445215a4b130ab2aaa0466a3ab04cf3ee4429acccd49aa14a558b22234409527551454a14aaafe5d9523aa9582306422c62233d0729452a0eb10fd9aa8a4296a5288728c5dc2aba21ca317552c12bb1156de4152cf1eca5408852d5926c82659ea9204a5366222aaa2a043a90aa92f58361)))))))))))
(br 134
(br 99
(br 144
(k 5 11 0xcb85e20a54479dc7d20c891765796a729b29b13f9da62a0a3ae3162cb)
(br 151 (k 7 11 0x26c87294255525c939448c918939394a34115f62c83b9b0a26c5196a87296c271115294f9a291558d5d56e729da7e15a8726d634ee82911769c9ca6c9925ccc417652b2c952e489b98b3a8cd340d5ab1) (br 88 (k 6 11 0xaf2269b371123495e5c8e3acce4a6c9d310cb2dc8fb98bb43dc625d15568b544cd44b9122d4d37c8d352a7e98cec9da6245531c89154feb341) (br 81 (k 5 8 0x13949c10e91568b75c97b350e59ca6a5cd04a0a6b31) (br 172 (br 60 (k 4 9 0xb5294a2a769fa72911858126b5128ac29cb41) (br 53 (k 2 2 0x614e3) (br 46 (k 3 4 0x5847150551) (k 7 15 0x910e348a1c51185a1604254f95a9525e9b35128a8aa728ed842b50f410712451e659c638d5a535612b52a171f2389926c8944e6c2366a2a08cc569c6658995853b4a9044a91e65912ddb0a2a4a57189555ec24f)))) (k 5 9 0x14d4ed6114a9f92a989319a9614c69a545618ed9d41))))))
(br 101
(br 114
(k 6 12 0x53642b0ad452d6f49c975a9469103699e6526d075a96e55a844bc8728d42285029c932ad16354d43a5926b383b93731518ad97ae426d6a4e93e5096e59d2f50d72c9)
(br 105
(k 6 12 0x4b8da91294a105abe43cc545f1b4a54d8bb24448976f9296e64c46d295c6b10b52c5f22f8da12a43a429b27d2ec90a32452e24e1a8be52ac62aad)
(br 81
(k 6 10 0xb1a4e2753633ce6bd484a5272a0a6a9f9ae93a86ad20e52a82b92724e5278e8678de3b9cca52e57612e992e5ae10a5da045526ca12e55ab5)
(br 78 (k 5 10 0x295634514a9148426d0758583398cf14273a992f36c952c521498db254b1485c629686b5) (br 75 (k 6 12 0x4ec330f24a8675338c934841b47741c93a99c612250a3ae358d5310c936d87338d2a24cad26d0eb5) (br 72 (k 6 11 0x49c85145b0936718873109b9c95a42be46d92f3e5331512707116a50ad26451294f226b073e531454a5588993e55b2a73f0b94d8ef312965e10a5135cb727ca54aa42bb) (br 69 (k 5 9 0x29424a42b117fb18adb499e938ee49c772b526254b11545f2b4a526dc6b5) (br 66 (k 4 6 0x1625ed156948447532388ad50962b5) (br 90 (br 93 (k 4 7 0x41d364c9e4b11ac6b8e695) (k 6 15 0x22ad9b06a98de9350d4b1265338c36c95988a538a4240942730b14d90e5b8dc8aa96431392b5261b6a1a4d0e4851e5b99c478e34d90e5b)) (k 5 9 0x26c9f284ad2f44aa6a8a8f2b10955c95a528a11bda44d94a2c5264fd145299f21))))))))))
(br 103
(br 92 (k 1 1 0x113) (br 93 (k 4 7 0x7d1ccd726c6b9ac25d3641c9b50a8d21) (br 94 (k 5 8 0x2a49d25c27d27898ad97b4c6ac9aa739129d5a4c93ea3) (k 7 15 0x7925c9d25e3c9411b52789a42a9097a624ed37909cc2a49f69a0649d46874788f28c51a0e872954e44cd338c226adc0ca972a8d4224ea31e42b29fa9abaa3b2f4d53949d4681a1d5a23a36932a322daeb5))))
(br 105
(br 100 (k 5 7 0x57be44a97b311c69716157895549762a5c67b07f5a52ead) (br 93 (k 5 8 0x2c458be458cc4a525c0ca3ba85b26b9c67b0bea696252858a452ead) (br 88 (k 5 7 0x25ca32845489f8a94214ed727ca142ad44492ead) (br 87 (k 5 11 0xa0a62893648112e52a444a891204a142891364a62848f33a42365212854656ad4a9) (k 7 15 0x6ba1e3daaca50f25852a47a7c4d92aa32842869a5c444b5d0f4750a244812a48936e72504814c5211a84a94271ed450d34630c68f1f844a9c8f27c92102a712155a3c42a6c90a7ca61368f10e6d92a90a7cce2948908d4da3c4c50aab27ce214e50a1c5522ac5a6236a3ad726ca551ad4509224554d2944fa24a6a5d7aad)))))
(br 109 (k 6 11 0x10713141d422bd4e0e6a138ca75a94a24e97a629515ea15887b2649aa77075caec87a724e50f5790714a4ca8457a9d76bd24e2e6b75a9465d8b72ed624c572d7) (br 82 (k 0 0 0x0) (br 107 (k 7 15 0x1124b8da5ba6c2253fb99522ad7a64972731ec3993a4b9525c993631928322c0b7b9ac4a9418ad1cc99b192f0a221cc497a9aec9ac4c106b12ae2a4b8f6162a0cfc7b12e58ab4a0a25315c819d6a5c96254a249789ebdae6c3a1e9faa67713258a6d6ea3) (br 94 (k 5 8 0x12241d62ad1064f8ad28d576343c588f941c7b4a8915694ebb09b5784ca552f1e576c9) (br 113 (k 5 7 0xa726c9f08f244539cd6e93ad44888d5b8954c8a1c84f6bb) (br 100 (k 7 11 0x8f2b4a727c4c535838f64c83d95a4cc4cb14855e9b0a7499164b83d95a4cabd3629d3f031075ccad819160f64e4a33109128a5c5892b0716a6cbe536b72e62548329c90abec24d84b9f29b5b898a54b18d6256874b0ce5bac60ebb) (br 91 (k 4 8 0x4da84912c44dad4a716297ab444a62b9) (k 6 15 0x26ca31133d94656aacaaa6aa71735850725e5f2c2912bd4228d36535354a89b588559329113283a6caf5684bcee569ed3126d075c9314fe42bb24228d074d89917d425395a2b572b5))))))))))))
(br 152
(br 68
(br 156
(k 6 11 0x18d7c859b888a3697b4d0b7d2d2f3369ae512f446960b1b897b7d6958da9c555d0cd36d2f5a8db4bd5d46afb65)
(br 114
(k 6 12 0x51b4cd935c146979cc9749d6acb31c17479a5a5e89af436a6663b3452ca34bd965397a6399a6bae42daaeaca851c54d6698eb1)
(br 107
(br 139 (k 3 4 0x1355949b995bed3553) (br 161 (k 5 11 0x1415a4a6aa6b4aaeb19535a5297e8b93366b855746a4cda0d94534ff54d115aacb61) (br 40 (k 7 15 0x2b69bdc579171cb971b0db4b0ad2cebf49f997585a94de9b9502297a90d356a2d4b93352a14b4de9a97a22b55e5615a4957ee1454cae44d5e6d9073527e19a6ca9785a0c549aa7e6156fa0921d2b36c8ad365) (k 7 15 0x14d4dc5aa2a9ad2d3f2a64c8c6b18e64195322cdb1cc8344d3334f2e5355d59515d4915596c36f2268aaca90a6a19e4cad45b99ed92bc5aaca8aa6abd339655cec49ba9a14d444ceb545565b093355c22ccf4bcbe6c26d6a4f94e22ca1365565796e5c85b9a667ad467b64af0d3a5a5e6daf465ae4cf85))))
(br 79 (br 191 (k 5 8 0xfd41cfa36d61b7b0b410b93070a294b919d6fb0a0f4b19a608cb334669e4b7d8f0b43) (k 7 15 0x4c99653b34cf2ac66ae469ac466a9ab0932bd17d5a70a83b042e4bd668ab33cbd6c8b4e150760d8c4cf4a214c126511c8860d7c7510682be91a2c4bd20ec1b1edc4d5152bca72dd9a6999e58d7a6c91560ea42e4b72f59a6c935609575753750d654d4bed36e39b17da68e24ca226158216e5eb34d9306c78d)) (br 72 (br 191 (k 5 11 0xd90fa8ba86c11c51158441d856598253946679b263a8763) (br 198 (k 4 6 0x16a90b056144450ecac29699aa2b63) (k 7 15 0x2f4cf36431e868b8555f5153eb04714448aababed84196609c66d98eb5b6aba2bb412af3b50eca304fd6166a304a33662b63282ae943486ca5e5859aa2a33cd92863ea2ec11c4506ca8aababed8511b8edc5f541b2a6a7eac2ae81c723656157d57535b8ea450d6a608c15e9b26785aad2beb04714445ad86e39b))) (k 5 10 0x52a6a8a88d5bb34ab14e55996c12f436c955e95660b642ae6ac7))))))
(br 113
(br 92 (k 6 13 0x36d145518e579d4b50ca5a8cb2665ab34cf16ac73a8c733ccf550ada828fd559a5b9b6334a565a7c133631ed791c54d6d84c94adb608a34cd9a63aec4d59a264cb5a96e63b2464927aaaca5356b39) (k 8 15 0x535354545299a5a8ce3a9929c8d4588bb6099a9c9924d16a669938517628c91264b72bc65aed396084c91aa727cc72dd922053f114f92065dd15651764fcd4369f23266a85588bb31c1b4b144d065db054a7d1922d5325299a2958215ec1176a5334fa591622c54e2c536334c9418a515e4f94edb33c9c976539623cb34c93e9946686f28ca69329da538d5557632ccf3a9222d4cf4f8245465b94e36ca35db04b1334cfb181f59e93a5ccb2ec5a5823aa9cb122658add92a1))
(br 131
(br 74 (k 6 11 0x296b92d428d765a96e5cb341553f5d93eb116a66af42d4a52f4b95d8bb2e59adb137534a1a96a322bc16353f5d8a723c9f3fc655e94d3f572d90732dd364993f267673354b5d96752d96c9) (br 92 (k 6 12 0x29c245b2609966799b7119e658cfa28cb25d4a3ad8c589434fd3b6d9826c99e4d59abb28ab2ce459cb751a9658a264ccbb66b945aaca283897154d9aabac9) (br 80 (k 6 14 0x32c6699f6319e6ca44146db52d1360962579b228cd96788366d545197a608a34cd9a6c99ebb2ce899622c59a2ed136cb945399e2c57649996c9) (br 50 (k 5 8 0xcd2ec679767d3246c9565797a5d992831925797a6c9562ad9e9b) (br 44 (k 5 9 0xb527c49a9c832ac64a3c66a6c6499e6d9265d95633536335967d) (br 38 (k 5 9 0xcf324931ca6496249b2c499b6394cd659f4669b636ccd65a0c668bd2d5b267a6c679b68f) (k 7 15 0xc92de8b9275513358eaa49b2c394cd65a0c6699e64a3c669926c99e9b19e648e5324b1335962accf45c674d8742d5966799a728e56c992325062acc9478cd29537850bb204852c59a7284db657a6093553592558ab679b62ec971562454151b04c93945eb3596334cf3251e7d)))))))
(br 77
(br 62 (k 8 13 0x4caf4a118e5ea9427cbb699b2b133442932a692a9ab2466992e519a72ce43f59a908cd165296597d45535c88cd099c88b2cbb28a6aaa72b245e94e559cacf0e5519fa90b34ba2aecd135afaaf2f484e62f4e59cea4334d931ec64d545b8945648cd325ca514e59c8cd4bd2126b9119a97d945e9ca5d0c997a427332339d4f34509ca5297a2ecaf2f4ab34c5294e55b3c5b91e4cb24e60975db34e51f2c933cba2aa8a90acd3967397132508a1204915e9ca5284aaecaf31cbd6f472e9d6517a9f6c945554995345f676aaa82a6d949f32d9385) (br 92 (k 6 15 0x5d19a5a8fe5595e9f12a911b2bb4e4bd19ae507b579ca5b976c90bb3348ba8ebe295321cca336b2ca9a5e2d606518bd9c87640ca3338cd21c9ccbd26c72be4c90ea5a26cf) (br 74 (k 7 13 0x26479324f9444910b56c97a2f4b57c9024885f1ec9764e14b1071324b732df2528da3d8651068195c579cd1333dbc2657a2e94a1ae63a656a48844d3242ad4cb1759232cfd589446694a6349f5a9ca31c9f1ecb729d92325629319a649962d4a52f4af398cd2b95717) (br 50 (k 5 14 0xbb132b5294ab192b1043ad4a36994a5897a578b12f5ae2bcb16c8bd2c59267956a1) (br 44 (k 6 12 0xae8b8dab51215a99299244a5176488876b992aa87e9b25ab352144c87b784d56acd1e4afc848716e64cbd13338cd8b926a1) (br 38 (br 80 (k 7 15 0x679ae66af4a5364c904a39ad4af2dc205763a9222f4b16baaa6494422ce6468570cd5ea424f9167319a97a435d4a70a670d92d59a438b558a4289dbc5796a2b91e398c6a98b523c73518cfb1c5c5a96e93) (k 4 6 0xb516ac9334a50da528a233926b1)) (k 8 15 0x7720c9aa9a712769ca9b1716a418da669024c94a34cd733c67b64cd0d2e53254385206698ce29ca526ab52859a2ad0e61517518c933e262959724c41a264994408852671966493966899c1c5d6355090a16bbbf8b1334d933ec620caf265ae334cfaa86972db432532558994e4c93956a52890ad45d32c5119c93588bd204ab0f27317472ad46c96a5e8ba6490e5f45d66957851b2648519cf6a35cc9bea52325fe478c940957bb16b61508d44c96f45c5124d422d4810ea8aa648510e4993e35d7a6999e1b5b2669ca64a870a1ae63ad4c916a50b343262eb1aa8912ca42a2abb0f667b9467d56da41)))))))
(br 176
(br 92
(br 50 (k 5 9 0x19aa5a5ebb44d03176579326b98ea328aa6939aa8cda089cd0e96db0956d99eab) (br 23 (k 5 12 0xb514d5aad264e14fd5745ed15653946589e1aa7355113af9536da662da7f922b52553277) (k 7 15 0xa5a5e89d7c52a642bf8366a273317f4f9225d9ae9cb6c272729faa6d7d455ab4a2d66e648cd4ee82b48cd36d4b44c6d9964f0d4b2ce6aa5316a729695068a7eabaa6864d7eca2ed7135c9999ae54e4ee1d)))
(br 80
(br 59 (k 5 9 0x36cd714ecf0a34a576cd294519cabd2acb71655daaac1) (br 23 (k 7 15 0x2ed63394c913e5d992334bd6b9cb85165457363a906bfac6649ca3505eaecc935d41b29cac29fa8aaba9504a86acd304bd2d545455762d515b18cd72db4324b74a8ea3956b5519272867aec67b5c913956a5bd8d61d41286d75fc9115e49b2555b290b40cdb24cab2f53e65) (br 14 (k 6 9 0x324b719a4a8cd32a7c4a8cdb29745796e609cc364cd5d8bd28da627c9135db6b522a22992b28bd728bb4556a6692acb) (k 7 15 0x5fc5aafad2aba8ad8ce53242d59a6c86bad4c1334c93974a2c642d1565c49fb8517f5aac6649ca3505d9935f506ca72b0a7ea2aaea5442c669825e96ab2a2b9b5d895364cd12251ad515b18bd364cd445cb6d0e5669823a8f9255133956b550c95fe8a4aa2a2f5ca14642aec6797ad72445eb956a2538d42cd72acbd4f87ca42bb2447c97ac9282d73167cd56ca65))))
(br 50 (k 5 14 0x1a6c136ce536499294cd2ecc73246495663a0c64b5c3e4d95a9ca6394a3659a5e87cad59295) (br 59 (br 44 (k 3 5 0xcd2648332cd7) (k 5 15 0x2acdb2dcbb31cf9394d9294cd2648319a72b2c242b533532d71327282892eb52952231db295)) (br 23 (k 6 9 0xb5214cd394c919ac59b64ca9c46a0c64b5c0d4d9176f925d6a11a5aa64d966840d046cda57a2d4a72dd9295) (k 7 15 0x6da42c1394cd3e499324326be6d932a71b26495663a0c66992d7192608c1418c96b8c1325964104cb5ccb31d150d497196f91ae7cb656a0cb2889f35d6a99282d9668cb528d9265695e8bd15f61d41b2904394820ed3453d759295))))))
(br 41
(br 212 (k 5 9 0x4ca9c648d9326a63249e41a5449b0a286b52c5ae35d961775313c834a9dc591562c4c13b9967d) (br 59 (br 74 (k 5 10 0x7e94642aec831d466b942458d5d8ea418b55a53e09e48ae6aa72e1417d275d93e335cbbb) (k 6 15 0x286c12c4264915a962d71aecb1b145d466d913558bb4e4e5498408da488f22453252d4ce51324f13272db70a4e4e535c335766b9cb85ddae424d135c9645894a4f89f4e4e55c89f395967d)) (k 6 13 0x609924c926a731c6394a5e99a64a54639b28199e3d8a527ca72bcd933c99498cf5589127ca0b5db664ae42449f394c95c9067d)))
(br 59
(br 212 (k 7 12 0x9f394bb20c669cacb0b74cb5c4c94a2659a729b2950d333d6a6698e5e9826517a2437f5d8a8abacd2f5ae5955d72860b36aaa109532d7648891aa9ca7d176418996b8e50cad70d75896f6dd55422dca98d71ac9344d6eb50bd6b90e5d1cd2a2b653aec75394fa35e7397) (br 221 (k 7 13 0x19e6391e5cb94832b6a2a9699b1abfae2418a35caeca2a6697a96d71ae41ce454d7f5d8b913e9517267296a69d44a94b5caec83b88afa8a88db5152f22e6dec6ae34d27f65575ca2fab2ad3532fac3d355d52daf85) (br 230 (k 7 12 0x62d5b24c8f44c83132d7072ec517518d933d26559b635ce589ae4b8aaa72a72479f452dcac69ad52eaaa128aa88db44d81306a5a276f30689d9569aa8bb20c6097a5ab2c66a9689ae6e216abb2f45eb4cc7334cb19ab972848ad4cd31a52f6eaaa8499ae5af85) (k 8 15 0x11e50ad467974a9ab6aaa44aaa0cc59b6998b7304a31f6aa2f2909ad5bbf86b56ee2174609cc4d164651c5064cd03304a35c84b53aec28d4b5d9a65e99a6399ee5296998bb2acb72f4518e689a66b9d895356d4b48513b78b9146bb2ac5f33e2ed71722e5ae41ce4a18a742ebe9392f4dd87223691164feeecf90b9d87120e4f7f5d8c12e45c8e23e4b74aa7c3f5724c99c4a9d428d3fafad2b2aa69112a83b88d316a5398232d763398b32d3e41b3442d4da9a7699b6cc59974b16e4a8915cc4eaa05f1949733d326cad4a116ecd142489b2bd13299ae5ae3647d204bd19e5b97aa13346c92f44e9a5344f2dce27eae5cb85))))
(br 92 (k 5 11 0x33cc71266092e4a932bb1b22ed9e63a44668cd6097a67a7c858a3335b626576d719a63b94c9) (br 62 (k 5 12 0x1425e94a4caec9f244e51824c90ac917a729926d99a8331c6699e6397a519565293e8f) (br 80 (br 85 (k 2 3 0xcf394bd) (br 124 (k 3 5 0xd934ccf2f4c9) (br 72 (k 3 3 0x2bc6cb04c9) (br 33 (k 5 8 0xa324c6697a609934308c5d8dba1e8c729924fa4e3994a6b) (k 5 15 0xa324cdb0cf34cbd304d964d45635763a8cd33cd9b18b5336aa2eccf2f5ae22d925d))))) (k 5 10 0x192336862ae26a715663a0c64b5c35cd95a9ca6394a14a993e57a668bd29d9295)))))))))))
(br 92
(br 170
(br 137 (k 6 14 0x2baadaae1b75f2b71f55e674116799d442b6534352c679566da9b3b0cf30682a5c9c2e8f938a9a28ce3608d73655b350cf9d9f2a993b43e825a55b54d418fa6745286a5a5311) (br 143 (k 7 14 0x33583277670cd35d2e528cd445f267dd435d466589fb1cb53049f334c933dc631ccd364cf4d9b44ed4d9c93b94a6432ce3a0acea2ccc304f92942fb0b2e50c51dcc9314649e5cee2ee93a8cb727dc6db) (k 8 15 0x18e6ca954d0c171ac699a07672c64e6661ecfd32cc171a06cd0af71a074b14ab119a559626da96baa7260cdb52d750d935eea12b414d59a575276d93551697853b84a70660b34b10eedb2529ca9b751f260e47523e4c13354b36cc1927a5aeb7319a6d89de0d75b9ea48230acd322db2c493a6e9cd2cca6055d1f260a7ecd2769fb6d9127694a6e20ad37552ca5ce6c2305413e4a5335831b66499a58e447c94aa6a73752729ad2dc60d952dd46b9934b2c55b43)))
(br 182
(br 131 (k 5 14 0x94a6abb17694a3a9ba96d930494b345154d5451d4fd294cece9ba82504fab0b2ccf) (br 143 (k 6 9 0x978add298d43eeab287b72d04979b625ccf99a7f450c1a28cacaaca33d3f1834d5a93f72ce42eaa34bcdba28caca94d4fd2b29) (br 173 (br 161 (br 113 (k 4 8 0x15ec72ed3f1ed4b21e9fb34c1) (br 176 (k 2 2 0x5d54b) (k 6 15 0x334446ce58956c1aeaa5a242c58e5397a2f9f23d9565d98228d031ecbb6694c226eaa59dc24e5059a609b263a24f951a065d8893e4c155eec31ccb24d123d9f231d82ad))) (k 4 7 0x272b1ae69319a6099e50b8cbaccd03)) (k 7 13 0x4bc6799ad9a4c49a3b830cd679f260d8d3319a67b8d031759aa5254571504e32b5112968896272a6a89a6852cf6652c4770f6e329658ab458a267e162c711126576db335f2146659b36726a93a7271d2c4d5764fb6c9ab35834325e66a966b94d544f94fd114e51d2ea60ca68761))))
(br 194 (br 176 (k 5 11 0x11d4453f23b2929aa5aa22eb4b4be8b3726e8e864a546594c1c4ecd7a2abaa6aa2a9a5e88a5313) (k 6 15 0x1ff35475290c15c66a18335a6aba5a4c15c65293852a84c98eaa288d0c287a15c5519aa4f5b4bc4d6a2b89825c4c1a6aba8ea233701ad45a19aae294a9a60a2313)) (br 200 (k 7 14 0x9ca6a9b22494c1c3048d174a8ad4608d66ab293972e7428773224e39aa3a664a9baaca51539474895d4ea729f42366a648f23a96a72ab450e6ab2aba88a528fa54ae96a1414a8eb7520eb492ee58e907111b8aba7297a652b68a50511475514becb61) (br 206 (k 7 15 0x64982679b735394a50839827fad57557672a6a52304839b7719ad0c545713066a8ea73371439aa23132531f12f0bb9da5f6525f754dd5da0aa2141b8b32549712f4ca72d967215d4add652065839cb395052f4de3b61) (br 212 (k 7 14 0x142649d49aad4e52944d542476d264a6e8f89aa84ea7294a7d16a3c992ba8a53256297ab4545439aa2294935446269528aa6a524e56a64ad2a08cd2ea66c7d134df9a16a64d9d9f14adb3355b4bc88a53130a56565e66cdcca2d264d9d754bd1356872aca8ed05114a52b61) (br 218 (k 7 14 0x153b3cd51d1b6b4ced291925aa724d4a52d495718b5254ee2d51262caf47575568cd304c93660f432529c9334791d53529bc9413354b4453f2b69fce529a1d852f252489828892f44529b0c4c529ca4a9392553671975568baabb410db9da869fa67452bb394a6c31f) (br 176 (k 7 15 0x13b4be3e83a274528a52d3488a8289d951d2829c88399c89a4d172968999343a29458e8c9ca84ba074534ac684a66d05514e4fd4756a282a6c7d1320e66a26a6a228ea8371272bd3e6ca5299430eb8b1fa5624a1d9450ecb8d23e6ba5f7557682a8883d754d9489bc1d658ea5497a964a8a9518a35d54b2ea95a19295d55d89a3aad) (k 7 13 0x1354753f4ed2914d9ac4c49a073728b1f182b88a1204911769ca1ec134a64dc4b3a87819a828742b8993453a8a172860d154a7d2965196240c935d52f2c66e52d752d25aa8cb1326865163ead26a2c6b8cd5119b9354454389a3e95)))))))))
(br 170
(br 86
(br 137 (k 6 12 0x14d2aca5245a671b0429d062bd262d536718972d5a6c935c515526c94528a9da4f9112751dec9f60828c974d6beb7ccd1f49d3b5ab3c7c9aeb7) (br 81 (k 6 11 0x127609b269a0c5655d59e735f0639c665d054d439ae7fccc5a54d639ae6995960d4b608bb2a54b365f252d0c4d9394a596272cb252c1b8caf609b307) (br 88 (k 6 11 0xf90c14d4f9c88d47ca848f35c8a94a4b9f22ad831f135205827c8cb27d4b43050aec9130596729b307) (br 165 (k 4 5 0x83cd51544438d96679ae87) (k 7 15 0x4e5334fc93a73370cb29cab609ca54992579b30727254d0cac94a7c85d96e9f9eca53e68616ac727cd72dc489f240b2cc98f8d983a54123151eca53e66e13248952c719681ad4c91064792e81b049f364af29cd74382d5966ca1e0f67)))))
(br 156
(k 0 0 0x0)
(br 62
(k 7 15 0x334fd3646c9c451184810839c449649b29120e529f226d078aac51109132582589ca2dcee1275192ec12dcb1719361dcb11629b19a294bb58b8e6e1b6c1394c9334b16a436d8266962770db6096266b8e862c5110a7608c128cd32755e5b962e30916096e7719e9b8994519357c757443ade5999a935b486594a2ac10c93652a51a266d9634127e0e665b04e52c4cd9aa2a8ee060ea1)
(br 56
(br 74 (k 7 14 0xa53e46396f1f0b7669525a8c76ca26648d90dab53248216b4354d1347c6b29e142dcc9a0a22948f94fca5a1a277326e3e51547d3f4de8288a3a94d843256334c88c0e6e9da529aa269b0bf91abb2a592729b64fca34d54d4559a4a5b307) (br 131 (br 148 (k 2 3 0xc12a4c9) (k 5 15 0x1d4e533c28d0360a26589ca679922d59b355151547466a273319b37)) (k 7 15 0x1371b66b99a335766796e33c6094a72b2ccd324bb2acca2d4c93346b9be151307519682a2a22948db35ccd2b26069665a18b52acb1324b789dcc8ea3e9fa529b855a05136641d4a527cbb60992f9394cb6107cac66e2de269b)))
(br 50
(br 80 (br 137 (k 4 12 0x1c652936cf36cd714ea6b4cab2bcb1334c9) (k 7 15 0x4a947592c4cd24edb0e39aaa2a2a52b0d2c4d582b09297ce44446961826494a5595e4da1ce3ac86d364af2aca53252a23ccb2d4c16696337282504a8d154d9d94151666304af2ed37534b1394c933e6a3354d3265307222c8a8a36e8212e7543c9f60959334955294e648c958843946c12c5571f)) (k 5 10 0x41d224c9b2b5274a51faa6b3453b248391126722b1))
(br 44
(k 6 13 0x3368ba86838d332d0f4b10f5908769a0e679925bc4c38d9758507609b2698b729596db0c19a94a72a9a8aa52cd0399224db2cc734d6a528812859a14240ca535535416487b23cfd6ca2295)
(br 38
(k 7 14 0x6d1ec3268258a23a90d932682a8a9a3263a888c732e5361102889637919a72aca254911d56a19a9aaa2b52bd112dca6a6ec119ab11766099a9ab25c616337505274d4a34a4669925b99f134d88e91553653614d4b12266c982679b741129669b264d460ea1)
(br 32
(br 80 (k 7 15 0xcd2a4d733cab182bb1b660a6eb71335368659e26889415454d9da3a94864a54cd9bd8467b462c66f9716e3e4c1a199e2de262d565b0dcc698db4dd82588c166895514751159219ac167b8c4dd454a62a7c99e9b0b56c894b6d3745582254b53959a1765896e954d4e5648a3304c926cab2ed9f07) (k 5 7 0x16e7b0ee71ac33f08166992f927e334d92c66e89c542059b07))
(br 26 (k 7 15 0x4dcd93e497614531630717b323411cd9a5a9f2889b24099361163791825b99e9b8529413aa1e5db044399ac914ab12d5c6192e31062dcef37cb8cd33cb532464982478cd304ef4321eb296a2dcef13b98c1334b510f595825d9375a9dec226eb133c9ab34a319f134d9415351519a64c74a0a8b33137609ca58992a6cd4609b266ca60ea1) (br 80 (br 131 (k 6 11 0xbcb2ea8cec43992678b1304cf9bd054d454324cf336771d29a33e82a2ccc6d99a678cb33ccd2e8cf324bc87ac0a82752d4cd60a9b350954d592679b6658754d5156099b29) (br 77 (k 4 7 0x26e9da6ab1334a319f13) (br 23 (k 6 13 0x5399ac12ac60aecb12dc5d96e60ea4cf16a5896e2d4cd25686e316f971829f8b52dc5b96ae38fd845b8cd33dc6cb8b719a67b8ec337) (br 176 (k 5 9 0x282a6a2a94b048fa6eb50ea6692ac90cf99a7694a6e559375d96e77) (br 185 (k 5 8 0x8797666992472548f996831825b8cd30686678c12acb12de2677) (k 6 15 0x14ec12aca52a460b64e535ccd33c60aecb716f3705db6d37608c12ecb76599e2d4cb2ecc1668cd5889511592e30b73590619e5bcedc6182679ac831de6f97)))))) (k 6 14 0x3f54d0c25897511107589f22c592549fa4ca23910d9144912a43e56a5d32682a88a0aa4993269a264a9244c98e8cd20491364a6b26522d4a53652988d84648c92e8a27ea9a5893f4a62379)))))))))))
(br 176
(br 74
(k 7 13 0x11d504699928f35cb6aa2a6aba88a3b430cb2f4409f36d534639535da0a221f22919652469931f17a5b9931314aaea9aa8a22296424867e9488ec545e9565b9ecf9294e31de6e0d75a9565e9934144455c85298f8bd2dcc9898db365374a4949b3151579da829bc760ea1)
(br 68
(k 7 15 0x1966ba1c729754306390b41234c12eab58fa8c50cd7a0a2233ce594c4c72a9683a7e9b92f4ecc69522a5ae4f8c187c7c9dd0d072b337a08a0cdd2f8886b9cab53053b4cd3f1ca88ababad0c72cdd13908cd33d078e885194cd45652a1)
(br 86
(br 155 (k 5 10 0x9b24c9f32cd727633cb72f8cf3e536529ae43cbc4e5755bce52950f590cf35d0f4b) (br 137 (br 148 (k 4 9 0xbdacec893e6bc5485394c9) (br 157 (k 3 6 0x1826c94a67d155d) (k 6 15 0xc9afa1eabd04b7d355122aaeab6ab945ac860d14ba515752656a30ab3a82a335cb722c9355e66a9aa235cb7324b5a6cbd43))) (k 7 13 0x287331ca2664395b33e7345139a0aa69fc54a58fd6591282a9a521f2a3296869ddd49ca7e99933518f9296876723ea2867d157d456729dd2cbd8aca52a9ded46182a39c96a4585d2d5394d926454a0a529366ca9d65972f)))
(br 131 (k 5 15 0x87952db52d139dd155d28b59535514551d19b3710a32a2b29) (br 137 (k 4 6 0x649cb2f0e5a6c8472ced29) (br 161 (k 7 13 0x72d356922294cfc659525e992f916ab2a52c11826c99a5e8f93056a4754a3e4bdb29ca651f243cb56094a5d4e5296c61d15694888d35694fcf62f5f221f45594b5608bc6697a5a94a7c982770a55a8bb2d50f6088733592e3) (br 155 (k 6 11 0x2bd1d0cbb1906498d7475a681cbca2ada8ed6425f635d4afa2aa288d2c2eca92ad9e529829fc845aaae9d9faaeab2a8a424563acd) (br 148 (k 1 1 0x175) (k 6 15 0x2d36359d5f97ab7451ca64d2d0b54c699923250f3e553999574116b110db38e8288a8b3f192a2ac6ac8e558e9b3b29aaeab21cb4d5d55f575599d872cee8a38cab9f94d4fe6721)))))))))
(br 131 (k 5 9 0xb1304489821e541225793e8952cb2c3eb8c1e4fa47a26cf) (br 137 (k 6 12 0x4a55613f8f6954d6995e71b0422497535a672af45e94645b5c489464d94b504644ba4fd15821a449c9350a1c5947cd75ab3cb7) (br 143 (k 6 12 0xa5a5e2a459ac962224594a98d43eea1eccf72d051529a52e8225d624be2244459cc94bb8af3451714fe962d6ceac941bace4515465165eca92a25f41baab329) (br 173 (k 6 14 0x72d649cd2c8a94247ac469cbc9507b6999e99b5c14643b2cd72bcb136458b1cbd448d338ca0902c73d858b1df252d592c58343) (k 7 15 0x4d42f8cf4d89f2f09cb4d0338cf34b29627caf366ce87182449f2ba94d8a94247ac447a544554d698cf99b5c50a225b98e296b7cd55960d3349d114a488a534d448a89635952c7b9f8bd31df22066c9476724e9c9c669d2c9c9765ad646466aa0ac58343)))))))))))))
  · exact (br 136
(br 133
(br 107 (k 5 10 0x9eae65a8a8b998a42af58c9ca4296c3c8ea5abda1ea9a6ebb) (br 108 (br 86 (k 3 6 0xb99fc7d5145513) (br 144 (k 2 2 0x47d13) (k 6 15 0x16752d7361224a5b742ec77224bf9f961304bfa58bf2c46da3cc49f8aed1696a3d3c25d475c97f1308f31e631517eb09125c93f59cb5a874b98cdc9fa6f1f14396c7551))) (br 109 (k 6 12 0x2c64fcc4516628ace49ec849ecb43ba7a1725896b451ce62173315ce728aa424fe3abb0b938e6289a2a90a3abf) (br 96 (k 5 9 0x4b5314544c5465fae4a296aad25a9ba3e899374c52d5a9214b537ba93d16b3127b2db2a2add) (k 7 15 0x2d49d2ecb0a8a2ee7ea38b9254b12ab595844fec617d6354f3e4dcf63e13c7323aa92ed039b93f27a9fc7e7217f378a85fd0d790bfa1d842fcb5a1d544e4bb6157251cbb6ecf65a272b92445fad4b19882256b3d5b56128e4893add90b1ca1)))))
(br 129
(br 99
(br 161 (k 5 9 0x25e4bd27b59ec5acf65b66d8b1068e9223a95aab2626e972bb) (br 147 (k 4 6 0x6b4dc9ca929bd548f31612aa31ed7731) (br 163 (k 5 10 0x1936ed210b3a7cbc97eac6b4c4598d6aaa62bb2ad6b) (br 155 (k 5 15 0x2cc8f20a3c9124a97e9ea5a97dedbb15bab62c6b1319795a4c4a6dd8f65baec9696eab) (k 5 9 0x2734f0ad4e6929b1ac598d6bb07b8ea72cdac60d6dd2cd362cd773d14f5da7331)))))
(br 105 (br 86 (k 4 8 0xf29ed0d2f0c394c4c97c54aac9d1d) (k 7 15 0x26522b536471ac48e89b978e398913aa898ad6c2a10d939662a49f493a6e8aa72978a5a8eab54ca6cdd2938e6226e97cc70a4dc96dbc98a5f5338d29bc8c1394d92a6da394b5508b5366c289090b04af2c4fa27d3944aa33d)) (br 97 (k 6 12 0x4eae4b52ec97a3a93ab45553125aa8c1d2226283a44b2224b92d67249d214bd765692f8eb74b1262e5) (br 103 (br 137 (k 5 12 0x1291c747a5ab7315053d4852d2d6adac72725b4f0a7accb93da8ec5ac72f) (k 7 15 0x1cd6355a8a5ccc53927b2d4a453c87a4949b08e647949a282ce9eb1aed4b5c8bf304b92c6bb98a5228a94aee7b2f2ee58587a7d1c6e87b22cbba4ab6526aa2ecc1afd2f98c9c4c5299e9462c25c93a94aec53d767b3168b9796328a5ccbe9707)) (br 113 (k 5 9 0x2b451ae48b2742fc8593a26614651148596a2a5d642c112145582bb) (br 96 (k 6 15 0xdb312242ee6293a52b92b4a9a869b85353155c14a32ec5dafe4e4c4b34f6268a889aad6f176b3a97534dcb7a1e5a2ad3726f752744f922b5286bea6f05908bb97b74a9) (k 7 14 0x2d4a31464e95e2ed6ab916a890a325e629ba5e949294c51d5594e27c8aa5e93ab45cc757e29c56afd6a2529ba5e8eae5215b931374ad11d49f06b8abe2548d94ae45c922ab5db644c49d5f8fa448bb5696ee5)))))))
(br 137
(br 105 (k 6 12 0xd92c4e31452636f4d9274bee62d4a9486c2948c171a84609667d0a0a8eab5f56138d29989315bce35852fa4a2458529448b32bcfb3d2962ccc130e52a09415f4e34a64e2d5454a65ead) (br 147 (k 7 14 0x58d47554ad5597e61465215c6c118247d521435796aad6eb0c98a865a942718a7a7d725c4e35555e0494858249a7cb52bd7e61b6ce50aa94a7551cad5c96a2e4ad2fcdb60b6425ca0aa2525124c549cb95aaf2a57223e4b8d6ab36cc35ab5c5c8b9292ad608b96c9ca186b95bd6acf) (br 87 (br 165 (k 4 12 0x13126256a829eb65174b521394e32fc569cac3) (k 6 15 0x2e4956c96e5f9ca718bf6d8b92cdae6185cd153dbdca54115530d224193e2e5af2d09f35ce5a189f394d72dcc3a99575168e55cbf30ce535f0f31)) (k 6 13 0xe32dc4fb6ce535c4893e5697e61952728b92ddae718c11c66b99eab5ec90dac8b26ec6a31826bdbc2d4e52b59e16a42a0abab04c333dba122a32b4e56c8b3364ad38c5696acf3952f4b))))
(br 113
(br 131 (k 5 10 0x12d45517176ad87f5bd57a1a964b51d52e1edb096a634351d635d91687b0c52d3760972cf) (br 139 (k 6 11 0x50e62a4a7a44b048796612b275dae436c8748582dd0dda1aae51afc93b3c4c5214dcbb5899e4c53d54d82d3) (br 135 (k 7 13 0x5dc9d3d4a5214b450ac6a5aa6a48b993893a8d6b23cb38fb6c4f5394851da18aaaea52c9d3d47692171aab0abaa8a4294ac10fea98fb0ca7a9293a3e47d2716290aee8645856a6ec6b5b1c50a924492756962d3) (br 155 (k 5 10 0xc71563db4c34eb635aa6a5939ab8c32fcd3338c3304d331e862b343484f727) (br 147 (k 7 13 0xdb31d2a3aaea52ae4b1aa62fcb915ec3304c7a1860d0eb6dd2a6a5858e446ed654ba1d5436e861a661d1e96a08ad9cc7c6e9391b6cfd554b328568da6ed572ac2aea28c6b21c2ee86bf2c54b5297552d21286db3a94b8ad242c6a1b6c6da1cbf52d825294b2ed851d4a55c8852956331) (k 6 15 0xa325cb9043b1639a8e96478a35596e52d2eb7b7451b6cc31634d8d63da86c713d485822f655a86b35899e50d8ed3))))))
(br 105
(br 165 (k 6 10 0x47c94a242acfa6094f311314a63ea127a94ab4509610eeaa9ea624f4b156aaf371435689bab69226d6198cbc5ceaa284894a66327) (br 109 (k 4 9 0x9f4e6629ec7d4345d0f112a1a5327) (br 173 (k 5 8 0x9ca4e9bab42b687550acd4e4ea095397d248295397ac28fcc4a1a5297a6f3d) (br 177 (k 6 11 0xa32ccc730cb111f9e9464f686ab143a4aaa4158359ca39895b8b147a1a6e8ba5f7b26e49d21586869ea1e97dac584a126ea1ab65e93aec8b) (br 181 (k 5 10 0x35accc12ec989332f51c5ee2f3725e9badf43082a5f5398c9d0f) (br 161 (k 6 15 0x54d4587a2e97cf56155549156a109ec3d492851749d579b2c29e9ac45d27a4aaa56e2c9ecc45095abb) (k 6 12 0x8f64ca304dcc4ad93a8e87a3e31cb197e6c59d1798a6f8b12f9eac29baaa5090f456937b14256a4ea3a6e8793d2b65ebb)))))))
(br 109
(br 161
(k 7 13 0x186a3172a2961514ab98aec51aa7390ab5daae2ed466cc7417cc35d946abca45152957d768e8993f94557ec6a5cbc4c5214e6c64e696abc5c4e4439874b51c7c5d96a6c982304d9328c12c4d72d4c34482d576b92ad295f85caaa5aaee9f270bb949ae9ca6213260ae4c318261a245dd3c5da3abf9396eaf)
(br 169 (br 131 (k 3 4 0x454c352d2f) (br 151 (k 4 6 0xbb14b58c9d5dd7c5da7329) (k 7 15 0x2aa9ecb45558b56e5b3f515414e54b52498860977313770a30b3129898ae4c1284dd448c2cc6f24d85dcc6da1726097731616b6182c9afa508bbd4cc49baa829946c135cb6a82bba7c9c3067e9389ea530f49c5920d8627a94c3ca349daf1f))) (br 177 (k 5 8 0x56ccaa8aafcbca5c5c8ec3c1775bc58b6a6261aab5bbeadf27) (br 181 (k 5 12 0x2ec5db5c5c9424e91ea2b04bf13193e0d7325ec32cc47d665f91f49d454bd874b) (br 185 (k 5 7 0x12f52d21252187294e6970f0bfa5c5c555391866cc3e971f) (br 165 (k 6 11 0x28c4a5398ba1e939395fe5ebb29e9894244a3e53d314bd1f59a0e0b394c3d1f9eb04bf09e9830f28d714e63e93a5ec3) (k 6 15 0x2a43664eaf14f5253d4e51d87a628b84ea8e4e97aec3ba3e4494247b04bf0c9a3a9cd3e1e9fa5e8facc93a5e49e3ec3)))))))
(k 6 10 0x12716aa343c97a1e3e4a119e4ebb24e87abc5c5a760d4db591f15b0f55858a43274dd2f5db1ce521e72946ad8f649d374bd76d7)))))))
(br 131
(br 109
(br 93 (br 165 (k 5 12 0x50e8aadaa2a4b369c83dacca7d0e6a166b9254dd96c5c0e6b3989354a9c66ec550f) (br 161 (br 139 (k 3 7 0x57e5e98d8d3b53d35) (k 6 15 0xb950455cf40ceb7acf7b6195524e9e2f861e15459fca45063ab3a9eafcec19cbd33653351615ca922e5ba80861a76a7ded6f94cb49d861a76a7dee532f4c49ca765d55594a6a97a630d)) (k 7 14 0x28eaca83194551d53c4b8e7172eea7ac617d4f30c8ed8e7e4b5394fe1e8b8869736307719d86a7ac65fdee5f5b15613ca725a7f19dc616ee33991d4bd19232e3b98a719d862fe6729d662e4a29c64e9731d2b69ecbc5c97b3123a98c343661a5cc66c619d830ee36e772fce7732cc5390d41b46b9ab763c98854e5011565cc648ea6aa2ca67e1ba5cca5351531d4b4c329ebface1f3b))) (br 135 (br 165 (k 0 0 0x0) (k 7 15 0x51d4d07fb0945aaa9f3b04dd1d4f519c649a775b13bc28c34eeea276a3b04cdaa93ba283bd1d3f15c7f24ca38ff3bb99c6304cd0955d546bdadca42e495554dd9da9a515750a160d5495364cd94c4c6099a96ad7351354b59a6cc641815a9fac333676ad9571d)) (k 7 15 0x29cbf24c619195cce649919b19c68b16356d534b51544c9f4fd824a5194756e4ed3f56d135ea5c61aee8ba9e30d4f5dd3145d0da189caaa8ca3a8753cc313994d0e7e50d47435154fdc64a50d316a798662cc38acfea647517232a2a1aa18cd8ea2f5b16214f98a72ada87174fcf951d82e3147536328694724e5f53b1a8c54d452ace3989baa489ca8c8b8ba1b4b)))
(br 137
(br 100 (k 7 13 0x1673b1ac9316698a524f93b24c9f1ece356e6697153194b9598f64dd2cc32628ca52c5ab69685ecc529ab92d466f613a949ec5b1ac214a93d8b635acc35a4e662e55327696af13b1ec9b52d6d536624c66a2e49d978b94c65a2f632a6a4ad549dcc42e93ead2e653030b324ce39994e1733b505359697519a954d6530f) (br 103 (k 7 12 0x12f4c456d9b62d7b2aa5548956cee522ac7b2a33b58e62968e51cb3b15b7f1ad4758e5f030a39d49127c51956e598a768b95596d2c53517aaae245dca0b37299a4fc0ed638c9f0f6a3ad9471cccda8ce3a58a7acecfaccbf38cc31fe7733) (br 110 (k 6 13 0x17b474ec38b1eb1d04a0d353d2c6418c31826c97f5543e76a6cb4514c1d0666a9c545fa66a6a7b170bf99c6415a4fd151518755ab9164b8e31868b56d3b998c387ca52f) (br 97 (k 6 10 0xabd1ca34cc5bd2916e668326aa9a530f02b483246de53529a3a2e662bcadab8b78d6cdaf62d8f7334b61ee3) (br 85 (k 0 0 0x0) (k 7 15 0x43d0328cad0ea1c45559465174954893b4bdca4b55351d298795ab91464bdca4ed065bc572e52956afc5f96e2c44f6528aa3255d4b4ee6296abc87adc7293ebf4d88f275294582d8f6bd936b92629ea32afa5a7ca5f6106764d33a39064c53e87ca4ad931a5d4d46cd11617e5b1ac52cc68b51899a0687cec51676b5a2c98a2e96d2d66c121e1d48343d5e131214994d916af4f84b6cc98a6b531ed46e3))))))
(br 129
(br 138
(br 110
(k 5 10 0x28f334dd53050d850d4dd76083a7aec9b30cf6544c130ed6a5cbd1d)
(br 113 (k 4 8 0x15260912b6a9298b34b7) (br 103 (k 6 12 0x5dccd1d4a452e8f3109d33b7359d4f508b206bb0ae6b3a9ea1328fab6cbc5da9655ab49a82f986bb1867b22e5f0d) (br 97 (k 3 5 0xaaa3aa14c495) (br 85 (k 0 0 0x0) (br 96 (k 3 4 0x23c8925266a84ad) (br 102 (br 152 (k 4 8 0xb8aed4ba3cdd534d529) (k 5 15 0x544978bb9985fd866e9aa8417542651427113752d3550e45855e47d2c4895b49baa69aa3b49)) (k 5 8 0x15b26c4bd4d9ba52408caae33127f2986aec9b9414a48f9895abd))))))))
(br 88
(k 0 0 0x0)
(br 134
(br 152 (k 1 1 0x135) (k 6 15 0xbf0a1193415f8c34acec50561679873d2765c97a2869da829521d92364855fa7e619c62159f292b261a7b3719267cd44ed92605b2276a167865214c3614cf94a832f))
(br 150 (k 5 8 0x9fa5ebf33ce30bf4bec26e972c912acd0b94bd336784a97e97c04b96489edd5355559b29) (br 148 (br 102 (k 5 7 0x1f495095196c2a14c410b9167e629ecd4184814c52a32e954d54355) (br 113 (k 4 7 0xb909b1334faed2a43982c9) (br 103 (k 5 8 0x28a554ca4c50a9aced5313b56d539eab347266a2aeb2f) (k 6 15 0xb327cb72fc244b926e9b4a97e5ed914e65ebb17eacabc0bab92b54d4f52a4bcea5b53dbaa8a0e64fafcc893ebb2deaad9176ad9163290a9ab04ab12a11d395d95e60b0c89)))) (br 151 (k 5 8 0x2037d62c5a4b5669862e5012d59223dbb6113b679ca525b345) (br 161 (k 3 3 0x2fc9db34d9) (k 6 15 0x1013646786ed14b92ad7e524f2394e33667a38d2a285494f48914247ae59b3b055afc791c6951c73d9dd049dcd46496152677392764ed59649ba6c99b4f1b2619927199b3f))))))))
(br 113
(br 103
(k 4 7 0x15b22e98d8c1eef645ed6ad8b39dccd4b)
(br 100
(br 165 (k 0 0 0x0) (br 135 (k 5 7 0x266bb2a4a6ab2a0a6b2d13243c744a90e6099aa98955d6b729) (br 153 (k 5 9 0x4ec994a962bb176cd03c89fb3aed2a439822eca966ca41cd3d4ed7717) (br 171 (k 3 6 0x1363d9669727cc3) (br 75 (k 4 6 0x2ec9f93f5b54c5b85aa54cd2c67f3b) (br 93 (k 6 15 0x33676a0a7eb3ab22d67b1d4e50d4d53122e66ab29ecb41ad2258cff192f6b986e3f8954889e99a24dec4aa467729) (k 0 0 0x0)))))))
(br 110 (k 5 8 0x284ad21d3d2e49d27a8aad49990e9b8a321e5287a2ec1) (br 96 (k 4 5 0xb966ca466a970f0a12e57717) (k 7 15 0x95949299e90e99a2aad13d8ea1e99a628aad427285579524cd0f5dac45193e28d7227d392aa9fca52d0a15ad36a5c3c4fafe9f9069cc551d57871129a88e2951f4338e25190a25532264f64cd1d4dd294c53e45d334c54aa1137585294c542811314691d4089526687ad532b95d93122a16abb4fd6322e3a87a8487aa58627cbb0b95d94f1743d62cd)))))
(br 97
(br 161 (k 6 12 0xbb5c54551d39554172a717cb75d8a157c74a48a34d5334bd4950a62cd13b048a9d2a66ca576ab842a6a9d977294cd314b55ec9176b7ac651c3466a7233676b5a6a999570f) (br 169 (k 4 9 0x56c0a78c95ac93755e86866ca5354ce1f3b) (br 153 (k 6 15 0x2ed93611429ab34dd23cb94dc2a4c12bc2a4852752a9897257aed9245895514409925fd54c16e89aa856d2253166ca41ed06ada725d850542bb305ba374ad14251a62bb67c546ea524a59b0f) (k 6 14 0x12a5c9364f54e339672c4b59f88ca532f25a94a553d6eac6bb55c1bb294767eababc1825db267a466b258c3c26f5757a7e55d3f94823e3a96d852987b3426d6397ace9e99acf))))
(br 85
(k 2 3 0x14343d4b)
(br 157
(br 77
(k 6 12 0x274b94644bdb267c342fcfe06f832fcce730fe0bf9bc652f4b43f96e33c76c6c9dec2c4ce5792e67acc8bd2d0f)
(br 93 (br 103 (k 5 10 0x2fee633a0c9797eb32522cc831fece3368ea784e9736756e2f3311d4c52d41a6659d8d4b) (br 102 (k 6 10 0x129364b543c8e9374a5077b52c555352e6327f93194a2f331425c9372e6322e5378bd8c2e63ac5a5a94a1f43) (br 110 (k 5 8 0x9127e8cdcd0f52c435076313a5ca5287a3333073579473384621883b1a1f43) (br 96 (k 3 4 0x2c49ab249fca50f) (br 114 (k 5 7 0x98b24978bf5c93a9bc648ca970d1b2364559e97f1d) (br 95 (k 6 15 0x214b52b4832aa2a90ab296a99059942549ec831fca74a91d594ca9a8a92850a4eb24459338cac4a5) (k 7 15 0x2d4ad12952d31476aab28ff5aa644a9724bd3d8ca3a87a9456adc98a662cd3f4ce3287ac4214655965e5883293a869fe9fa0c4e9ff332c631a1f430fe0ce42a845f4196a4e8ee734a97320cb1d0d4e2ce9ea63330e653d8d435c83d8ca278d241a54509ac4aa7a979063da9c4a8d6972bcb159b24435294a94e56841a54a114e57acd92bd))))))) (k 5 12 0x39a1e948952c55243d6a22e8752d5ec91b294a1ebd2fc1b32922d0e3596287b048cb9443a2ecf)))
(br 81
(k 7 14 0x19e5ca1f4b2fc6b3046796e60a2c374cd94a8a5c8245b3292e46e97287b049d3945bb345152933b3e9e28413f294a972d913eb32fc8bb0487a32dd1bacf3988bd152d1ccdd3346ea74b90cd5c93a6ec66c61f56d524c12fcb32b53115a5ca6266ca5febb)
(br 93
(br 135 (k 4 11 0x4f4cd0ad2e4c94a97a359ba608a166ca519) (br 140 (k 5 7 0x2fccf3746799a6ea74b28a197a2ea0a6ab90fd4b68eac8752f4dd33e8337) (br 138 (br 102 (k 5 8 0x30a9a94d4dd174d69298a842647150ada4a66295) (k 6 15 0x12f399fe163555b531524dd2b51a2c72a5554753c733bb640e769235b252afca4ada98afa1c6c240b942357e588eec117e5865ecf)) (br 148 (br 102 (k 3 7 0x508fa60d556d2e531) (br 103 (k 2 3 0xbf53d2f) (k 5 15 0x1422cf5564ada80a62549725697a950b964a8b2f02d9ccaf649725495abf3045b52aa2aaadd))) (k 6 12 0x5aec7370b0cbcb12fec74512a668bf19c9f2cc97b181eb9058d144acdcb9b18dc9d0b9649826c8b92759aaf28abda865bc9aa038b2be9673)))))
(k 5 9 0x324bd2bc3262e87d2c2a4f6bf0358f71757a2b6b22c4396235a1e94b0462d16cf))))))))))
(br 96
(br 86
(br 143
(br 133 (k 4 9 0xa35acac9465894a5aa0ac714689b64c9) (br 113 (k 6 14 0x9749d0f64c4a58e59decf61639da2ac725d0f2d916a595687116158b65ec3fe6687a8e9f94b6b3d88722d56a328a3290a52ac4d3975455125aaf713) (br 137 (k 7 15 0x895ec8a96a22d3ebda3c698d399a4fa734e6799c4cd29b0a8c94a4e4a6779308b2ad3ed393d4a6f789145b09ba52e7a5165293dfc58529698a52e5b26edd4679ba648c9619676b16f267454a5a62adba30cb564d0c69ac72f) (k 7 14 0xc72db0c25e82b1d2743d3352d867b099b1c4ed8e9996c7f12d868318625e58b0d926c92e07b4396282a5e80b0d8e4f94e8b0639ec8b52ccf61a8c0ee3f1ec51d0d8e67aac0f74b56c5b2729ea96ab186529228b518a6a2c5b2ac55a9652d0c52912fd588a5ca53b504b6af29dd34fd2528aa9b614f60a22c459663dd2ca6a0b3b16b490b59dcf65ed3))))
(br 147 (br 93 (k 5 10 0x2aa50ccd4b4ec13b4382a5e5197edd2869db64e320ad3) (br 85 (k 6 14 0x48a8c9771a76dd33c29686c7364a39014f59e71c0c3769a3e8a330e87132aab6a0213cb12b817a8f50ca1bab0c85244711f48250d01c5852a8c4f50d392c692d3) (k 7 15 0xe3091338de4f8ee4bb4cc304294a829934315e51d6d4b19313618a362d1352d3769861aae699b2519d4b5a845f8186391e61a06a1a1c56d49aaaf250a86a3106bf2b6ab8b247c4c89e2dc67b11316223dab89a96e36193e5f889a96c325c9f2fc9a96a9c92ee36491338cff4a5375ad394bda62aa2ca6647b16e334d8e8b19e23d550f7432858631d1617b1767a25a1cbf52cb17189723da73b))) (br 148 (k 7 12 0x41487286a3087719a699a030f0a32edc669c5c31d3352c8b6194633cc35d8a12d2a5a8b434dd3d69cbc2fca34152fb690529b43b0943aa955614bd574aacd67a4d6030308b2aeda5c94b5ed4f506aa9e8a7d54a3a676d4f6ae605414f4b961555ba97b2ad4f22a7c97a82a8445505a793e44acc455124fa3ec22da9eb4cc318669b2455b768625cd340d3b22e5f13) (br 135 (k 4 7 0x4f46e99269d3469d0c38d33699b26ec5d3f) (br 137 (br 151 (k 5 7 0xa325d032c661d6cbf8ff3b22c50dab4ee8a2d51ed3) (k 6 15 0x5254319325d6f52e8ab694551e929e96f63d1751c224b5b794bafa8ea7b8c649ba9d2c3452e69a2c73dab961274c9d14a2b364ed2d0b2e68733149a3a82858d3514afa9ee3a6aae5266b15)) (k 7 13 0xa693551e924dc4b52cbb7f9611774d55e9f3326e1628294733639c66ec2c1466996243d26662ece328cd34d68610f339e8d338caaace7eaaf339d8d33246499e519a73342e7215e9dacccf1ba67aecab38c2acb327d62d39bc5c374cf5d916519455253d4dda62ec8b52d5b3746ecce2b2f))))))
(br 110
(br 151
(k 6 12 0x44cdb20c28d4f6da668988f2fe4e638c329d4b81d1c5994e518b329d861ed1552d3b81ce4898851952759606c92c6c3a969989d987454de422764e27a98d147527299c16524de2abb)
(br 161
(br 90 (k 6 13 0x49d1345c28d2136c6793a1689833c9e3f4722e89a42912069391342d566da7c2f64e8bce485a770f) (br 130 (k 7 12 0x24e94aed5543c4a539b99134a6c245d27a794743e7a4ed7e2b15ea3a4e49e0661a722ce1e49ca14a5765f17a909611c4b9298b9204ca4492142d035c5552ed0fc290b253475c5554e50fa789f252bb5f9149ba6653e4e49e629ea1e49e26245578b9454f63f63) (br 170 (k 7 14 0x25b4f61494a2f6128294a96acb8c5caba468a0a04595748d3a8590acf49e8622cae22826d5c4ea2525257672a092d506c24a541b98759e8d443d175654b71b0b4909f28e4e89afc1c71f6da9653d61aca265f91499a5a949ff45) (br 58 (k 6 13 0x90d355d5b4b8ca5414f448a1e5349394f2d42d0f2f2a4adaa6c85177194d50539b994d5b5414e69e4b537525214e517b08a75bd6154e7b75) (br 178 (k 5 12 0x2729e8a0d74812f54932c9d0b4c436ccab98e354cb99ec7c9e90f1722e7fa76988db4f63f45) (br 186 (k 5 12 0x4842853b558be4f539719399baa67f9395c68a486c229c8f1c50285) (k 7 15 0x4b5333fd1343d392728b97687b8c85a674f26696a52899febf26e9ca6694dcc9dab294cf45d850aec9127abfb2494a42a0a9ab6dc4a68c293a7b6312790a9689a7b0f4289f2e47120491056274be4f6c68532e1490a5a8fa1ec8b6a98ae6bc93b4dd31b0a7a43c6a13e5db637158d0f428810e3879b1bf9455b569b894d5153db1a170b95)))))))
(br 156
(k 7 12 0x17e27abf47d673328cab23e98a0a4f666c321e9391f4cd2943e9645c87575492a67a091a58f71f4ccbaab232aca5ac9d0f5185ac9d1545d7ee3252a4a662922be7b333274b8b93d53c4157241cc64e15651dcc99a7ea3a4e9db8d3d8fb6ca7a9228eacaab3d53d49938bf9893d96a7703)
(br 176
(br 148 (k 6 12 0x11721f134dcae8b7a962ab4a4ea05712269b9ff5d3ad544cc8315e409874789a7e9b9ff1517129f4720d0f899769b9ff05) (br 144 (k 6 10 0x4cd3f4dc9ea7e21f13526769bd14a7a6e75081caafab8971a2ab3750ce4893e87a2eb52629f87730e6f05) (k 7 15 0x6da965fc2d5316f8597f473fc52e92aaa625f9b73314b526172d10e82cdc5d95ea5a6e0f6abafc5d922db99c5ca2aaaa68850d4a2994752a6a7a8aacdd4b55565a0752d65aa0d54a2b25479da7a52d4f554a0945a3cce2a266a5cb53b4f62e724a5c1464af5ad11455545214bd4fb4f71576631313d5c4a6d265a5349daa72d4f6270f)))
(br 181
(k 6 11 0x27aa7a932107d89a9e7fcc44f993172aa98a9f154dc53eaa64c9d0f26638e6e51c9f3263e28aa3ccc2ff325eabb318989dd254f879554f5319394f4f487ad442dd505516434d)
(br 186
(k 7 13 0x2f5559693749d17a4a7a909d565514ad927a7a6e1c7212f67abca1490ae214f49484bd879212fd3eaaad4a0aba90c1489a9eac8aa96f5ac4cff42e5aa4a1e28f4945e2a525731c682d54bf53caacf4c9939675b44face879933d21ea2d264249d2142e6f57)
(br 191 (k 7 14 0x2972723ea7cecff40d0b11f9ea8aa7c3c9ea8ea2a771345c2d626a7aaaa4cb4a7afa5a94fa2a0b2114fa2aab290b55f93ba7a7b311415cd6340d3b93a160ea5aaab2d89a2a8b96d53d4922ea7a93454164243c2fe267fa7687987054544fd54aaa0a8ad3e5245cbf53e6357) (br 196 (k 6 12 0x81a3f3145d3749caacb4a7a624163e9ec855d28a3a9425aaf426ee320b1342d0342aa45565a9f8bc993279e9675b53f4f64243d47226a9a7e522e290b8cbf53d033fc6dc5d3f9890342e6f57) (br 201 (k 6 12 0x4ed37554aad244a51771cc487992b1d3c44a0ab992149d29b692d485292fece17189cb4a2976a3ca6b6a79059b85cd1475414b5988b5a48a4ae6a79d4b5416ab4d) (br 206 (k 6 10 0x127263056556507d1a49d2ad544f89faa94987ad4899fe7191253c2e6066dafc894f93111232cb521489498799357) (br 211 (k 7 13 0x8393a2f631855c5493a893a3edb4fd5424f535cd632ab336d8a7ccd673d8c39d93b45d334b6170f2caa4aaa82a6e9eaec428aa3aaaab2b2498a6e4cd0b24edb4f8518c0cf54f4ee26751b69faa91329f3b42e1e515555959357) (br 216 (k 6 10 0x195515651455961e49d3eaa9928f1058f9318993d90a52b72c62a53d5261e524a9aa976a31b682a7a24e8ba6f63207554f896a4f134c5224a49ea0b214b549879555959357) (br 221 (k 7 12 0x5dac73d4dc9097153d2198c1490e544faf642d2144e9f4523e96a168bd9428cb7a38a32de1eb52629b8b340c93b6d0b4f93120685cf48ad268e10b478d659cf56724f5b5254f87871a1661d14755959357) (k 8 15 0x82aca44cec82e2d0b2ac87a66db0bd1d44ba38a940c732bd3e414755550649c972a49ed2d0b87976a326651c9f3263e4b61e31d45416426147555652b714e4a54145dc628f52cb8e3c2927b99174b5299e929455334b52127a5fcc4aad268e2fca322c57aac93a430322651aa6a592954e66db27a90a6f0b4f92d49ca2a0b2151d554dc45d2171cc5220af899fe9ba1661d147517e9ed5565648b7885555532d1c71715561a772728aaaca61f57))))))))))))))
(br 128
(br 109 (br 143 (k 6 12 0xa343d3f266519a68f20cc2a86b9a5ea102a6aab6b0aba9d49d2f44e8e63889a85b0acc2e6ca3aaea89) (br 135 (k 6 11 0x14529aabcd5391525ea6aabaea4d5fa5557d9cac32914633a163d9332733b4794d5d53555d395c8e32773d59cb423e7aa78a2acec321) (br 133 (k 4 7 0x8f243334fc8ba9b354e53117f2d) (k 7 15 0x1455848f0a1428caa2ca49da8628ab79734b55d4338e6a38e721c6b7d5cd356d4398853eaf4b38cad9c65dd0e52176d5ab76355e5e11e8767d63073478fa44942af25cd32ec1cdc6216c29e912b316698aaabf99c5c9f)))) (br 103 (k 6 14 0x1c6b094a55a533b26aab957948e330e96a985fd5e762e5534e6d60bf21eb6a5aa694a76e32edfb270c74a6072f12771a9628da717121699731f) (br 105 (k 7 15 0x159152a32c5211061c652d4355a1c55ac4a35989d9765352d5316b431635728d4e514752d4b591655a1c55a8d43172965193390bfc52d0e0c79aac25ad0d379094b4d52196c0c1f491154b5518a2d0d332d64258c7ca1906116a34851e27c90d0d4327) (br 99 (k 6 15 0x27a44906599ac485665197e7b05fc9c5bb5ab61d53594c0c2530f49eb6b5b8c2253d599465f821e6b274a56b71a2cab051d3f3aaca9a93a5aacc99a3cbf90a629b8b32e63f0b) (k 7 13 0x12d4cd5329648676aba724f539acaa655d399ac9c4864f2924258bfc9e97e1ac41afc879feb329d762cca7a1832a85864cca1aec5d9870f24298a5aa1bfc5dc9dc650d614dc9090e21d7f294bc5fcb471c9e060b323ec2a1c85370d65fcd471a670f4c4486c2a597f2d47e16c9)))))
(br 92
(br 99
(k 6 10 0x12f1ac4bd054e94ac3093a1e6b6184889633a1ec33da8c21f3d8fa5247d46146489ed3b9397ee315baa9054d53b9c9220a33a9ec9193c0c9c922272a3415354ce1f0b)
(br 103
(k 5 8 0x12ee34cc2fd5689a5297c0c2ae4e8f9035352f89b0c2d69792f3393a0632697cce2ebb)
(br 102
(br 113 (k 5 9 0x20414f0f328508b3352fc8a2aa32a8c9d29cea8721e3aa345194e2bc3d234eac2aca99) (k 7 15 0x3288e5fa7c4f8eab713244c6747c89a6629c9c2264e8fa8c734f88f9d49f13551c3d0e28d1e4cc4b16498a5a9aa4e9f4e499a270f21f17578999470f47d2f5bb6c51a2e8fa1f0b13e93a1703155284af25d1a0d650a347b25d3e25287a168ba7c974082fe2e7f8a38786a81d558559498c1532bb))
(br 113
(br 109 (br 135 (k 5 10 0x75274a52d4274a54396a4c9134d5ac57a928fa7b390f757) (k 6 15 0x15661c9d1315751967170af2acc32fe4e85a3f47087578f4518fe5792c590a32fcc393a1689d8c4c912549274e87a258992cce48fa2e3f95e898a32d4ab30e4e9114d4c5414d49ace64e96a52bb)) (k 4 5 0x10f4b4f429c6787a4f13))
(br 97 (k 5 9 0x2470a44a7b27266a393f51a4f1f12d2a5051953d2263f0f21e43d52aea4f13) (br 109 (br 151 (k 4 5 0x58c7f4fc4e5472716626652bb) (br 143 (k 6 12 0x2724f9cc2aa48afe9ca1d9f62e96a31463fcfc2ccc2a595221d8b51ad65853d5cca39cc3c9eb2e50d5727) (br 137 (k 6 10 0x27d4709e9104faa55e11e5b9d498a7a554b7b0a7ce648ccc488891ec3dabc734f89f2450e1cd565fc9c4f5573085b967334b5522ae4f0f) (br 133 (k 4 7 0x4fd3326a9e9359c92296c5d31) (br 135 (k 5 10 0x2a69eb0651ac69dcb42a53d96ccc57a7654e9e53d4699ca44e546c1ac69e8a15ae6727) (k 7 15 0x286bb4d45daff3d0a2a9b494f55599ce491266519635bd773129ac9827c91519775bb1a762ab495053d4c66655ea629ea34f5630bb98cced62ab334eca7d4e7222451d3c4f95610d776f62e87271462df43157c2a9f539389199cb49c9769983a8ca4497e82d0d314f64f29)))))) (k 6 11 0x14729451a1e4b891439024facc4fa1e5fc2c5f894a6b0f262a2a6a9189aac4884fd553594a5e858ab93c0c468fa52a0685a1ebb)))))))
(br 80
(br 170
(br 176
(k 6 13 0x141105564c99da664fe831f5351711f332505531399a2eaec5481a2f3709da78ba4f93747d17ae8753375a0ee75548559465d9c6619b675195f32922e45d293270a44ebb31)
(br 126
(k 5 8 0x2fd4f4dc19a69a493fa0c9c2adb6669b331066d254f93a8b0f20b1f)
(br 171
(k 5 10 0x49cc943d1526681a274f26a94dcc51a2614659c5d296d99a52d924a53f87b8c40d9236d3ebf)
(br 181 (k 5 9 0x1175051f49c9b89bc5d4f49e6a4cd278a85fc9e8252535636634d) (br 186 (k 5 12 0xa699751e82a7c9d0f45d452831529aa0a9ea2a2b37141a6c7d29) (br 191 (k 5 14 0xa6a83273fd0343d4f44d4545d1524ea1cd4a0ad211541a1ca531) (br 196 (k 5 13 0x38e2655cd53f3fd3743d1747ca7b0a9acc499af6a5ad32927ea0a6a635695065343) (br 201 (k 6 15 0x6c64e87ccd534ed3f266a7a7ebcc553747c38cbf6154f93cd4a5a2ab4ca493a1e7fa3e47e2b8124e9a99289a533124e9a9795656917e5343) (br 206 (k 5 8 0x20ca957c41a8cb997b1cd652d5c68f2dc49e9287a6a89a5343) (br 161 (k 5 15 0x61682a6a0aa5c9d3f4dca0ccd0f45d13267454d47ca4ebcab2b4a8329) (k 6 12 0xbb20a6d9c65f93b89871ae733366b67b09925c4e9c4ea2657687906a30fa4b906b71b681a264cd354a6e643c44e6693a2ea3a777b1cd652d5c68f)))))))))))
(br 164
(k 8 14 0x2d5354550b16d2827dba8db1fd6a42e6a8a9d445a763f8f685935454ea592c645e6ab290b4d68a185a69fae31dd4a51d375862a8329e47ec25f8d333c45906cd36ec64851fc68db42efe9f13ba293a66e9699975595350cea19476328ba926297dfe2e7fa06859434bcc314d4beca61994752ea97cd64e49d370cd99d85318aaec9f94d93a4238cea38d6a194ab16593a2e8fa7ee352854e9aabc9d139a8b0aaedb34e8b0f)
(br 182
(k 7 13 0x2c7213fd3740cacaa685a8f3326eb2a3ea3cbc50e4299c3d131478fa1f410d24cb0a7cabaacc54bfa1e50ca3cdd1fba975ca8ca43e0a44e2b291c61a6c24ca825f8cf3356163494a24772fd3e38c4cacb214a5155d9852f59525335595921c7352f68f31)
(br 188
(k 6 12 0x51444e5e4866fb55351520a8aca497a168ba9aa2a2a6492f47d15b193b535174a61f8527e41652a6a2b9d30a2ecdb2fccf1225db8cd22eca2d1e5222693a5f355959331)
(br 194
(k 7 14 0x206b1a8a97a672145d1550482ca4a2a0a8aa9a114f9485298793e0ba23d14fd5349f595931f0b4cee4299a2e97a82416534319248499c5d1554ec7372066da1649d3342d294544c8d2a2c844557a90ea58d5d94f38cbf1274bdb638d9e69135c4a0685a5e8fa2a212bad29fa99b188fa174557494a83355959331)
(br 200
(k 6 13 0x32721664cb455f497a876512fa2aea25f4532d75594549991f97a6f4116590a2aace74ae91349e861ff4f224bf22a7d979fb31)
(br 206
(k 6 14 0x41676a1a66414b59ba27212671518d8aca42425ea7eb54153559515a3935575223fc90d1c90e35631124d4f92149d29455765959331)
(br 62
(k 5 9 0x1934d6345eb33450e32266a42da4a7df4a523e90d9515)
(br 26 (k 6 11 0x559b76126e8a9435fe5253c5d59662bb0cabeaca12132d157d596c2c925e5fa864550322a94d3c5d2ea8922b652d6c34728294c3c51ec25da1e43d125f9924d) (br 218 (k 6 10 0x53d2f47c99c845163ea7a5f3f242a6cdc8f94d9bc548fa1f4122a82ca4ae8ff4a69e595122ec90b5aa1d1dc66495d2cb3528aaea6ab2c842f5b705334cb31) (br 212 (k 5 11 0x45545485294c44dc655657cccd05a2933a089bd157d2d50590915948c919b5d66485c866265) (br 224 (k 4 9 0xa29213265e99a2e8799432c5529) (br 230 (k 5 10 0x2872144ca2c7c50d7d90cfd2f50497c55292ca51515595212f6c69a921c68bd514754d59331) (br 176 (br 94 (k 3 3 0x47c64c5d29) (k 6 15 0x8b937acd14fd41515594226c933ca5b4ca1ab228b6e8a1b25199e69d156a7e8cf82905be899c7c64cc6cb2120ab291490a8228f1f45cb9a6ec4c868a94a0a8ad749ba668f9faaeafab2a828aa52f9)) (k 5 11 0x1351146d484bd26a5eb2471e549097aa0df44166a5ee0490d94c0b335d)))))))))))))))
(br 68
(br 158
(k 7 14 0x398fab333caf2dcbf16aa32a45996e5785aa3d46559524a54e750a3b18d31566dd8d6642d4e8320a9a8ea4a59a2f905348428cacda395e9f0db5a94e34ccd33e2e50cdb9397d36d0594ce428cfa619292ac948851d6429aa3db62ccaf27cd32adb2595852153566965614b54d58e34ccd42d4f0f)
(br 176 (k 7 11 0x5bd032970f4e487a724b57d505713add4a38b55f6729789f90d944b5414dd3ebf9334de8e2d52d596731520a504428ca1d4455a97b71488cd19e6dc14699b26dc5490d946de35634f85a921599c667105b6acb430ce4fafe8e2e2cc97b1547e7331) (br 182 (k 6 10 0xb1a8e97d0497a6e8f9278791f4be72b51435364e9ca4297d9497cd45ac544bcfd50c71a46c636d0b2cca722685a3e94b8c38cb342cdb33afe8e55d6b3f54329cbf4f84cebeb2a8f154bc71c7e7331) (br 188 (k 6 10 0x1b441a723a8d482a2a5a9293fd4e36e9e4d22a9a9f450ec6b5aae7ea9a5c53f8509c8d59d614c2b22759aaca09a6709b0f4e56a1355365ab8b23392d62b49) (br 194 (k 6 11 0x93a5a5f52d3286930d6a2825a99b4d2a5353ac3d1526a66aea4d4ea8aa7c6da86455055f6d64d50550d2f3f482acaaeae291b196350d8d1b66799b7f29b6b1569b9ff573f53f31) (br 200 (k 6 14 0x2d45557515414b2a6aa0b02ae95da1a5e7e9154155d9c849e7297cd4fd6557d57493a4297d944d5b9634699cc5692651499c88ad2506524ea18eb4cd57d5d565878d49aaca4d4fd5949cc56927d) (br 206 (k 6 10 0x535433f49a9fa8aa0caea867ea44b290a9aa2a9f20ab2abb3929687a42a0afa4b5419a941ba89f4e62a24e8a9759c99c61c3d6b49) (br 212 (k 6 9 0xb56555d5951520ab4885b2aba8acc44bcbec5d2d43eca8a965654a6dc60a65122878ea428b891a7543eea7d) (k 8 15 0x75bacb5654549ca2b310b550569a690f1a975685595a45aa723596abacaaca25b0f4e66a27e2a1b6619b263acc859b68f16a8ab8c38d4638d063a9714b565576723598ed430cdb42cce96a2e484c331cd9598cd3654e5948324539718834e49f5f959174c0d34a3b726867250732b8afb65654751274861e3aa72b513e9cc5692650fd5357d4b5464c90a48a2a5c54d4b57d3a94d9c89ac3d395d4968ca4692d4e6fa7525aa0c56927d)))))))))
(br 62
(br 164 (k 5 10 0xa71dca294aa38a55da2a9cafc8f141535654d68e5d94531c5ed1e32acab4a6b4d87975596733d) (br 170 (k 7 14 0x295852c46d115351b68996653a9e5fd5c23d4f2feaf6b102d688a49cab40cdb3923efd2522a6a69fa83253391394796653c3c29d3254964bb2a9314a68a23e89a52a0be535262813327ca6a593294d25236cc98ba0689acc89a068fa9c40a3cea29d5711743cda4c74a8f91f54d354b3d) (br 182 (k 6 13 0xe6b2acc4d69aa19fa9cb8c8591371a9c771065d9929cafc468a224ebd3e5212527ca4345329455e46a48454a4345428c92ec42c3c87d170a152a0a16ea644a93248d5d498e14ea50d4d4be6b3d) (br 188 (k 6 11 0x8545494a9c969475a6ae7ea9a9c992e30c9539b6771769c992bf169193852a7652d290a1e1e99335429393268a0a264acca723c32742a6dd45d592bee15353a836d1e5f9c6832fa752ed4b3d) (br 194 (k 7 9 0x564a1a17911c41488238b24324e2c88a922ca720aec52a8a428b323ce24d52710b2ad1f433f7220ea8f20c3c538dba1ad67e93525e5f69a7ea0cc89d6c649ca0acb4d4bcfd5d8b323cbf11e97aaea6a9c995959331) (br 158 (br 82 (k 5 8 0x8f1b65f94d71a0c23eea539d453aec164710a333b3f91216474794f0f) (k 7 15 0x8298a3451139be8ccb62aca825917a414845eb3290e4490cc6ca652d2286b5a731f4c51717f2729b214beca852d2192a0aa438883212f50b752420a6b329c8f4848d388bd2092925e9cdf68a751274a68e44ec65361e2bcbf2c497a9d9335)) (k 6 13 0x44c94d3c4d62e819fe9494a89a2a2ca36a429ad34fd41b8c3288a5f539534ea429174bd2944e6a4be2ab3132528fd4bd06264a5455769c992bf08a9fa9151cc9286734e5c68f)))))))
(k 8 15 0x2942ed4752d35393f42ad9916b21073419224f993853281d2d4591d46da7c8b83a2cce4c91067a266db3b89119c752d433d1ca290a5b96a58ce4c971a3c9da5e7fa164bd0b9093f8fa52296abc4d3f3fd1fb784f5a651c4d29a18a342cbb5bd578ba9c4696242890b4cdb31cc91620f94630e14ca34cc331cc936ca6204b5045324cad6b322d6428d214228aac2822993713296a4288d2164241b088d1b4b52c4851545597c4690a7330e7a28d474e4bb325c6b3046aecc75294e334a52d48b518cf36d3e27d92bf))))))))
(br 126
(br 113
(br 127 (k 6 12 0x6720c75112aaa3a4b94aaf27ca712e2aa99a694abb14993a6296a3a90a321ce3ec30e65787b50ca6ccca566afc52a3e0bb90cc4955553d4756a2855546562252b32d5354755ad3) (br 135 (k 6 12 0xad2528f962c70a561ad4549225a905105ad9ec6b0f69b5ad8eb928eb5899a196223aa561aec5264e9e9334e63216d7b26e3e4f652cd23e4b51d5a99a58b4c93a6a5a91249d394d51d4a59adb) (br 153 (k 5 13 0x39b0ccd19ad3131335625696a5c92e51898b35764853151c52b0d7e2b4b9678bb142c32fdb727) (br 155 (k 5 9 0x9d96298a42c752ccf0f6d307b50d3b639765595b58cab52d7e15b571ed9f27) (br 147 (br 102 (br 93 (k 4 5 0x2fe26546972945ca767b) (k 6 15 0x2629da529aa8228ca92e48b1ec8f276af0f657afcc333e8e6716a619d44d8d66d8f69da0ca0a32aa9731d)) (k 6 11 0x2b4505552c55ac71124a95a2958651ad44f5312c58eb91f298a863d9311ed86bb0b14c6b6b18b561a96bf2024c5125f863922a32fd5a4c54b2fd72cf0954f4bf5a986db)) (k 6 11 0x2b4338f6b911d5c89b22d5a4ec8b58b1c4f4952b4a15a8b56798e2ccc758b4c51d369d9164b93b9f9392c696276b169b3426c7b638e645a96c3))))))
(br 109
(k 7 14 0x698fe4c5764ba7f53475452629e99b2927a5f94940497c657a5496f515624f56a66c5c56d3fa9a3aa2a52272bd34cd92749c99a6ba3d454a62f33161516669c880af65a2f4a930a586b69fccc66ce632255198e9012a4cd4f6530f050913310a398ab2a0db54f5257a6193150d8509b98ab6a1a82a7db55518719408bf35cb528651af5560a15a97a3eae3494e85e99b312a65327)
(br 105
(br 135
(br 153 (k 4 7 0x294892a6b31428ebe54d0f6359168f20329) (br 161 (k 4 10 0x4f49ea928097a64cb5394d5172eaac99b1d) (br 173 (k 4 8 0x6c9932d0cd575459da731f27a9dca51d) (k 6 15 0x4a49ec7cbb29a0b1a6c7d2d529f2176955253d414b159cec29aaea8a9cc7d174d51d4a6777325aa0a6a10a2cd77b7aba66b9ec9c7d1755caacb51d9dd8d6b))))
(br 139
(br 153 (k 5 11 0x4042df6b69d6650e9a7c99f370b55949f515664492e525f267a0529) (br 161 (k 5 12 0x334d9156c38bb47d3b58cce5794eabacc9ba52a2d34a4a7af915a97a7aa5) (br 157 (k 6 9 0x11d1932125ac993d97aaf5315a57916678a5554cf5d8b133c8759cdc9ed1447d5516793299423daaeab) (br 177 (k 4 6 0x12d4bc4d6d69693551a5f4b) (br 181 (k 5 9 0xb38094215cab5893955549b0cdd214bc292a7a065e55a6f53) (k 6 15 0x55c97b56bb4dcab1562b4b314a56e4ccd3daaa339534a4ab51955524735dd4faba5f4b0c99ed57a5e2c4dd2fa5e0c96afec9a5eab94655894956a364d574be977b29297a6e4d5374be9773))))))
(br 127 (br 140 (k 5 8 0x4b6fe9cac72f25f472f6b7ac71f1055657a588bb2c59a2ccb1649554e55b3b) (k 6 15 0x15b614f452d2f2557a5148550cc44e55aaa8c3336924a9615dd4d9e95b61c27ca3585375e956589874b4ce631f17a6ca5264cb49e8589933d9d84be965dad56b12f3398a93211423e92f56a931d)) (br 153 (k 5 9 0x34f3b4154d54c2b4b39daf68f4dc56e32a2cbd29) (br 155 (k 6 10 0x13128e9c8536f6c9aeccd9dc649eca51d0b1c999a64ede13e27e4ca4cbe962cc9327cab52e86335934b5632ada352ea71f) (br 157 (k 7 15 0x2c698ace4798f194752951428a8f0fcfe1b98e2737f33898d4d4597961a184da53b716256aba9cb1c97c995d334288fa808ad3de4f3e1625594c66a9c528f6c3b7839922b364c599567b2928ea8a90b26a5286c5ddc9099acfbd859dbd6728aa98cf7f2523daa7934be971f) (br 161 (k 5 8 0x98a9729484272b79ec6bad9211d45f6fca15589e987294be971f) (k 7 15 0x4c53d16698962b58534cf4c4ce3fb56c99cd76adc652d326b784b98e9b5beb62589bc5896a529ea6ef64bd9b27b7b358a155c7c0aba68399026764ea6a3cc52129b3d29b39186335462b7272904bb5ce551e6296a8a56a532f8fd2d1d))))))))
(br 153
(br 97 (k 6 13 0x1312cd5b16a8b0da4e9665a97a6b0bd7ca5ebb15e274b52bcbbada9a4667e369f2c9294aa97eb6a929ea628cb3454922989274c52947d72cf) (br 81 (k 6 11 0x258b6d7a58f6b909d2b5f2264ad5996e45d273fdb2bb166bd2fc44839c5ec20ad97a4ebba98ad4c68a9491ecf1315cac2949fecd) (k 8 15 0x14b604972bc8792eac9174b51fa5917464ff47e7a4665e46642394b958b2497ac64652f64af427aff579b2bf16b2dcd69091f4a51743c5ba5857b24b545b5c9d89e9b25fa25194c516cf0b15292e2553d2c52f5993da69f298852a85194c44c93e14c7b4bd2e555f250e62b9668992a45c9534d243312cca55f94d4c494acdca16b4bd2a9e8d690acc4b97b4d2dca4a7a56be493cc5ae13d979623fd7eb327a5cd34509062c566973e59220a9099ba717256a628ca436b64c2e63249d419ecbd9ebb)))
(br 68 (k 0 0 0x0) (br 157 (br 89 (k 6 13 0x2c63294a4298cbd0f25e90962c925ea5b94bd1494c54b97b648b92f19cc735b3c2e4c92c58ea58b127aa5962c98788fa86a4a62c752e5ec3) (br 85 (k 3 4 0x262d933cc3) (br 77 (k 5 8 0xf91427cb34c918e9725e93b3c58e5f31296554a1938c722d4b8fa1ec3) (br 69 (k 4 7 0x98d8cc931ccf2b44c5622b5926699ec3) (k 6 15 0x12a58a94419ec974c4a68a9a86b0a84a75292e7ca62cd1274754aa692e98b943192e4195ac717287a864192e7cb2456906cf2ae9fa9650d552864e15ac78f8f932494b361ec3))))) (k 6 10 0xf71f4bd27156b5a970f24ea59fc17af91ee4e25a5ebe61ebb15a51af649eb6584d65590f5db1c21f7b3d9272beb6a5976c90bf5852950a62cd)))))))
(br 91
(br 151
(br 137 (k 6 12 0xdb62c8324d3b28a94a2c325664d9ba66b36bfac66da5c45936bf8419ba9bb1a8c2d59228d7a5f9863259b03) (br 129 (k 7 15 0x98c552110d4c62aa2ca44555a5489b14abb5a962c70d994a9696ae4e5252364e58aaf4bf14ab595a4da765db0c809664b93b988639166c9764bdd53121498b9498a734594a5a50e3ac905acc7a3a2444ca662a4972cd) (br 109 (k 6 14 0x16350d1f2a694894ae4bd364b53351f39ccca381bc7d3323e98d1d6351d2c2537350c6799cfc275454a666a5a2c972a6285314053d948411dd3a52e1abb) (br 89 (k 6 13 0x3da3e9db1d4b08fa2ac72fcc92f4cfb649ea2ef64e4990f783414bdb58415398ca3e9ea92c73949ea92d99d8b94a69733) (br 157 (k 6 12 0x1ac2f65d3347ca71332944eb0cdd18ccd4a8418e6c92528cb0cd9508c33755a1b33f0e6a193d4ebb11f4e58e538638e64ea3b631baa6ded769b) (k 6 15 0x13f41463dec4a56b9f93d2b51d376f6bb2929e91f4f5164555f416d606bd3d43612528aab456986509af015253d18f195dccc4653d26f435dd8c22a94ccd77532feb1a3e5251f9992e45d2c9b))))))
(br 156
(k 7 15 0x324bf29655d0c599763762a988bb8eccc5d99b3b2961473358d3f52d864da761cca330dc65583996b334fc4fe9671a66a36dc7c30c9b2ecab2ce761b666c7d35a58c3475192ec63ace662ee870f28643ca32ecc725c5197a5f9ae6dacc2e59a5f9b73f8ca6617b05596622b2c7262cd35cdb8f8aca7b3f8e84d5b48c9f55519a1f57b312b62b0b09eca51d638b14c59303)
(br 161
(br 143 (k 6 13 0x36d0b57ce3a5ac642d3338e7e36ce333a8c324a9599462d4cd5aca3619570f16f4f45f3fd6385af638c839d8ad5599a0b73b58d8616fb59ee66c7) (k 8 15 0xe33d9564fccd14657976990cd9f9bb7127a6b97eab19b3b85863acd3f2fcc9336071d27a7ca7e19a82a7b0b27a5db0e5a53d1d9a8b328cc32ecafc76670f4c46ea020e6bb28cbfa2857aaed72fd5647895276b323d8e16ac72fcdb7182956a6cb1cbf0bf2be6236966c93360623cc70c76ececa32acb30a652e7a31d12c387c8428cc761b16719569d8b348456a96c922455afce316f1ccff2bef698a765db1c5db36066dca485a9655d4b1aca9c2c5f9aeab518db42c4a5456db1685ccc36eaf7b216649874b5793b2aca29572128aa5cce1e334bf3260713))
(br 176
(br 171 (br 135 (k 5 10 0x13b4fc2acb39da7ea9a172d13b89a83192eaaaa0a72ca51d) (br 129 (k 5 13 0x13b9ea029f956c5af72942c9fa2b0d13166a2a62e67131b266c849999a4ba2b1d) (k 7 15 0x334254a1649ba6c9b66b99b214dc555658ccb499a9e9bc544dee255993335639dc7496a625a99a275291c6499164893a73334b50d94e9727196a67998a5af62f25a454cc96a750b123210936e9f2c95785796ac9093175925cb64db126cd4b838efe19c3aad68e416ab4b26ca392271aad7b42d47131194f52147616618a32bdc6ff))) (br 129 (k 4 7 0x14b57d332f6c5a7f292932d25a86c546499b13) (br 137 (k 6 14 0x47d4f11f99af6b1a2c266b56b8b526d930f1926da5c262a3a664c942b52e5ae5f98671a8c9ea5298a3243d335cb34a2a529da4296a16719294652d87929bd92129645d7d0f53e66af) (br 133 (k 5 9 0x27a80c85554c5372625556596a6f191636397a254a72e59a6d9af1f25b15) (br 135 (k 5 11 0x47d86599573b2ec9da83194b52923e94d2c1466b5cc832ce3e5d8db52e5333) (k 6 15 0x6496a52a626399b214dd2d5d9673b2c6a594e71c7ca58b3908cd52e2a0a945b369d8f6a58b639b0ca338e3f330809ce662aa4fd2ce34cd46db))))))
(br 181
(br 166 (k 7 15 0x2e4e351485a1aa58b39d89ea033b52d6d8193b52e1e324cd8990144e6721266a7a762bc9728d031335cb362609740d6b132ee1b314dc998db2ad0bb7ac62ae7e4cc869c73f518e5364cd4b8719573b1673363831c5b6195689ac73b226b9cce1f1f12147d314de16618bb30cb39d9372bd0b7195743ca989c6440e6aa8a829baaa29289a6e718fcdb15a71db66715) (k 6 11 0x23b3326a4cc71cde3231d053364226e995c63b0b4ec90a02aaa1a98a2b0327a15e66a065fd1ca395e81d4e624c6762aab2a7ab938e671323b0f))
(br 186
(br 166 (br 143 (k 5 9 0xc338c9993387946d739499b6444d0b57d3327b4ba0b3430e7642cab66ea6c5ac671a66c7) (br 137 (k 5 15 0xe7330e399a7a9da2a9aa3296a42af25c2a5ae6197aa326696ad464c0ca8a52cd) (k 6 13 0x85a06878b3cf677211039dc35370735254f5b66696c541925fb166c94266a96a8c0e6e99ca421f214b676718e37f90b38cc72ee6f19))) (k 7 13 0xa5ccd3b2ac5a51d9ba8ea588cb756999a5a29f334752d4d62a4cd4790c2c28f3d8ea1abba525550d8ac0ca4ada9ea2a2cc715e4cd326528c86b993412465a25d5d40e43132764ed86604a32d4cd89a970f))
(br 191
(br 166 (br 129 (k 4 9 0x6397e66992a5c85154a513) (br 127 (k 4 11 0x96aed060a15dc86e6a9ced292cd1f38cc3) (br 137 (k 6 15 0xb533430cab42ce3a5a76a9a9eaf0669934764d4f38d5e7319a6da5c52d9a42d7e7198623ea3d2daea35ec51d8c8ca5a1cc8b2749728c90b363e2af070f) (k 6 11 0x276b1a96c328c13d9f93f4b38d46db14753e429892196a96296a32c6c78fa2b0b1194f5458f9019486698645c7c5d967214b676b185063edb2ed351b721a589ec7c4798f214b6170f)))) (k 7 15 0x86cc4aaa8f1d06e97256d1652484b154d519e93d486768c9215065a2825b6a74b4ec19d5e17f4b26cab51a074728e81e0e63134fc38d015bd4953e424665a89a2a4ee3b0b0a38591d6d8c7e5c55e0e270f29e71986ff))
(br 196
(br 166 (k 7 15 0x47c87a2a38e3f331194d52d52e1eb1a6671b6c1633d40531908a9a433f51d3d50480aa6bccb53115e5d98f378c898b34d728eb1b1e3e8ac2c1c74b53d7b1c733578c9878c94592e4b5335a8bf30ce35191925425d334aae52966c4c2c58e649b24c59b03) (k 6 13 0x9a8cd4766e264bd41666a5a5a4f5019089bc64e32b4dd8ac2c99a8e9fa168aa3b030b34356d5e521949219ea329685f9c74b2acdb9892938e671312d85986a59194b6270f))
(br 201
(br 166 (k 7 14 0xa599a90a2b3312131ccd5dcec4ed4b6192651936718c2a7f4b5cce34ed6f2aa80ae671ccdb71f1219da5a8fa52b1a9647d2999c3c8fa8aa5a769a91f9891f8791943da16050196a6617e4798e71d24878ea5d9af1940499cc642464a15462b0b25298a5a9d93b90c0c878b54592e518e335cc957a06136b94a59b13) (k 8 15 0x40ce352d3336c9dc2d0f1c638e5286c4c71a96999b62ad3b8592d485314ed0d4a62642d13878b9aaa9ba030b2528ea43032529dc4c8cae70fd893352cdb13e6b9931343d0b2666d919405498593b8997387ec7b255499cc499a27494dd732666d93b4a626878ab85e778a7126e26f0b4cce344e321c70344e62868bf36e0244c71cc496a6289c6762851534de328ea7696a42253314b48ca9f3b8990b52ce37f89db1d132fc85b24cd8193b87a6481a8ea5a7699a168e859c2e3287a26ad))
(br 206
(br 166 (br 137 (k 5 9 0x21b0f1ae5e992af25c71a8c869c655ad503098b2a55594955ca52cd) (k 7 15 0x1c659cec58d8ea593b619471f29690a2a296c34ece38fccc14658b5c9fa59c699b6c94aaa23ec314936d86b3465352acbb4b67647d2999c3c29f311cb3d406429b84d6c671967475cd834fd3b4de323173f5cd3b4dc71d2e3e2926dccd2d8ac2c336f6a3a9699864ced7352d3390a5a525554362b03)) (br 135 (k 3 5 0x2528ca5b131570b) (br 137 (k 5 7 0x364cd17a66a7c9115e5ab244ce7a8cb5c2be529da32ad) (br 129 (k 5 10 0x101136559555de96bdca5492530d42c9da671d11da4aaa98a1b15) (k 5 15 0x52c9b4ecab1ae669774fca153d6d404dd526429ba6a4665a53d374d62a4f5734dcab4ee3b0b)))))
(br 166 (br 137 (k 7 13 0x324b5274186b5a5a2c36d3b52cab54929514ab4586d956a94ec3c2d5926d9729706b5ec4ea2c7b6b9c65f986a31424cd0b6b93353db6718d75e94b4d53324cb564abc26273276a652d7b43cc5ccd7255652cd0af6499b03) (br 129 (k 5 9 0x151bdb16a5cdc98ccc405692033d203499da67214b4aaa1b15) (br 133 (k 6 13 0x14eb1285019a93b989732cce354c6bd5e6f19053d3b3352dae27545365b67193b4cd316397e59d4f31d3166c845e931668ad51d0f16b63639af1f07336c6ddb6664665b15) (br 135 (k 6 12 0x28aaaca49ec65354b41773d5254f9082db0d5326c6daccab8fa5b3b13d5551f4b677630a0c7db65da6a4f6434b13b27adb8fa5333) (k 6 15 0x142d1a0d6390aa69ba62969192fdc659cec4ed636382d8e653ac73b54d4b619471f2962ccbb5ed4b90a2a4ed4b2cc9328ce38fccc35d0127e660eab8aaa4fd2ce34cd46db))))) (br 86 (k 5 10 0x5dd3f81ca49dccc81ab31d1598ec2c2ce1661c650f09740caf94a3313) (k 8 15 0x38cab0dd8ca5a8e9558ac2c8e90d8ac0c6493e5cd33465af13276a5a270f09126299b5cc989896c653738d3d40616324c3336061633d5b4a14050d227198781d68e48ac658d924cdaf131336b97a66c2c6da170f1926199b03e28e32669ba5a8ea2b0b2969d9870f0a34ce8e4cdae87c4c8e99280c0fb285105595554f54999a5a4b62a31cab38cd79090b32485ccca5a668b12655a16a3192978989dc2ce37f89da66c72fc27e62cd25290a3ac98190b52d3b242db8789daab194b51d4845e9b24b533465ae488b564c4c4ee1671bfc4758e5f9ca4c59a4851d64c0c9dc3f6299)))))))))))))
(br 86
(br 151
(br 137
(br 157 (k 5 11 0x103054c0c8b25f1a6cccc514814a50d4671ad366c205a6e507f8192f7f) (br 69 (k 5 9 0x13349c56d6b619625ab4cd9103598b54b9f2c90876c986bf) (br 77 (k 5 11 0x28c2c4913261a408b5be86523c816ec9eead49a295756d4794b4c6796a69c9c699466194f03) (br 173 (k 5 7 0x1ecbf23c2e666938b9b1a8c3d94e59a5c1bc8f5192e538c332652d3) (br 197 (k 2 3 0xa325d27) (k 6 15 0x266a349c9703954733b3e27acd9e5c94e2fea3b3d8664c0c408ae4b91e33d1f60e1a94b4c29e06938b36992fbb05ad66cf374b929cc98192e9390d4a5a79b))))))
(br 129
(k 7 15 0x2845d93645a774940447af33d18e7faa7432a22849ad469261549b08819e8c732602a1c753727aa4aba9c942a692258b222953f1615d8b6c5a76cf8ea830d52c61946639165da9650d014f4a5aaf0d4e5662f93d4b84ab1d129f89dcf49dc354b67ca4b5848aeec24da962f6d5a9647b4cbf30cc79b87faa58524cbf297376e86caecb52f4bf30c30d764db1c619615db3e1b15)
(br 105 (br 161 (k 5 8 0x4ec5f5ad4b2ec4998e5197653d6c52c4b619275d98ea50f65191ec398eb3) (k 8 15 0x7f9274f30c639fe94d6c45e7aa4a328b22e8aa336b28a7f96735e52bb15da4a72a08975767a4f4bdace53d363258d932c71955e1a2849cd858128b518e97b4cd0d4f6522e70d13659cde2e4648ca9b0d5264f3b24e55d2714a5999f9b18ecfaae93eec8aead364ec9617c912c4b313659cecb620c25acca890529c8315d9e5994a9bbd9194349b9031749ed611525ccecfb56938ae2fa6c4d8bea7a761b89ed59515ef3e23d2999a4e5bad8a54547d161a7a9225e32a10cf17d425892e5154a48c34d70ce4a89e4bacd775309cca4ff16a9cc7ec247d7d4a527ad8b330c9b33c7f9b84d88f8766f19d165d8fe411764d8b15994e572b75f868a2aa67fa6f1f49e934b)) (br 97 (br 161 (k 5 8 0x12949d1f3db1d4b4ec29a29b1cf61224ac75296e94abb) (br 165 (k 2 3 0x80a5333) (k 6 15 0x5447562d6747d8e2d8fe519ca7b22a8c9274558e64a2c8c8b19ea5280aec9391613d3949c598fe419361daa58e09ecf375773b1768f8679babb0ee7753))) (br 157 (k 6 12 0x2322727b25e3e94b1c528912c49759850a1a834cc20c9eb36794e14c7b4cd432cca19fca76c8b350ca16eaec176b320c636397e539928b18e679b29b) (br 81 (k 5 10 0x2fc439fe7b17f4b12e94a86252c75994223248a84b3679ba19cb10a69325c4987e776baec8b) (k 7 15 0xa79fe43b1c6385f58ece33c3b2fc3db75421f5aea187f9ed661296b98c6b94cdd31cb31ecde50cee50c7d0cca133cfebb093b3cff5d83fd2959acea1aec4b63992830b190eb36397e465922edae8b09ea928cb64a7a329eb3c9ea92a09155894f4ab5d7693)))))))
(br 161
(br 143
(k 7 15 0x11318ee31666498ed3051a0a7b699278987b37428cf6d3306c761d6c18e829ca7b618b3898a371dac17cdd1ece56194e4f9662cda671d2c0f6d3375867185ab4cbd30c87598ac9ed8e0b6c336461b4e4f3b1466c94b16da69d92c58c93a72a3639ae20a31e529c8b59eaee890be6396b4d18ea52cda61664893ed31a67f28c9d1b27cad4dd899c6ab0b3638d92d5470b)
(br 142
(br 105 (k 4 7 0x2953d28c3dab2558ea5d946b3) (k 7 15 0xbb214a928caf0f6244814397e578bf5990329452c2d4641848a344ca95761770b40d56c718e86840922a0b1e1e9b90f9984ac9d3359d3d21cbf719fec30c751ab21f457a8441545415fa7ad90b317c995d9274cd373fd8685b5c619ba599f2c9))
(br 139 (k 6 13 0x2f46ca1eab2d4b30671bcaf4ed667c94abb1662f9127cafce31121294de674b4ecbb2ad6649d3d4cd4ad30b1aecb344ce399a5293b742bcd3599f2c9) (br 148 (br 129 (br 68 (k 3 3 0x2cc9ab1cbf) (k 6 15 0x34cbd2e4bf0a34f4f65d956c7166c90b32bc93324b931cbfadb165d8b3a59565f0a59ed9263d3464a733f)) (br 127 (k 5 8 0x5fb0ca334c51b8c519ca6c87669d2c699b271aad3b) (br 147 (k 6 15 0x18e64c36eac29ca544a1aaa0a9e9554153d435a354cbf5b14ba0aa34d4fc286aa82b7435cbd2fcc7ba90af9) (k 5 11 0x5f8bf5990661abc54a8c15242accc93d98625b4c518a3598b369d2c225a63fcec2cda6ab)))) (br 154 (k 3 7 0x3da965ca167cdbd45) (k 8 15 0x31c9eb645d94657895194b555458a958e7296f54dae31caf2d592c30c7394f6a583ddbd8b2742968282cdcaf5d87caed06498ff51ccc2157e5a91e49847b0cb924d5e5581fd2a58b0d76518a69ec6195e1dcec4a96251aed8e2fcc723c932d592e30a3a0a7a4f4a3534b1638dd5f8a0cf4b16c9930313d526b627a38aaaa4d0551284b1a69415254ad329a5ca964eade5368a28e1634d494f434d56bdd054b93a7713))))))
(br 171
(br 156 (k 6 11 0x24e2c5059da96d324e8b93b45d673322e86a1e5564e8ab8c415555e64e869358a9458ec0c26649c153d8ca1e8ea2e719930b) (k 7 15 0xc0942a89512bc6bd067a50553a4a9f2742cb8aa255683132829fc5454e769ac64316adc0c9354d4b142a0962aeb4c58b8e4e8590b8ccdc58aa24f54f525131f9512ca168b9a962471185a12838119ea12c56d8accc86af26eba2aa8dd29eb9a66add56822270d5b6a329063c0e6ea3a668ba1e85a3301))
(br 176
(br 156 (br 130 (k 4 7 0x81a9e69a7687ca463a2e6e99e6998719) (k 6 15 0xe52f4cf35cc324c9b2ac649fe8ba1e57b8c9fc0d0b22e8fa533d072a1667c7d2945d0f4b266167338fa7e8b9c681a16a325286a3a8c8dd2aca338cc98ba16bf)) (br 140 (k 3 5 0x859873734d13) (k 7 15 0x7152d550d745a9685d7c649ae50a82a4c3ca4d1d4f21634d59342c59334b0a9265a66499f134167628b4b171a094313565499994b2c699a7e85867a59c46c992619ec7c699462033d52667170a32fd4b1a7130c3c599c545f8e334e2e2973d4163f372aa5043d1325caab69194dd324c2a8842e14e529755113a08cb1538899a2e9bc5555508953960329)))
(br 181
(br 156 (k 7 14 0x565012c63ec313d8face6b91f5987b498adb0d461bb1731cff49d77330cf5353393a2a8e84d957538ba1e45d0f49d1d9d899c5e96d30c93762e7fa2a31d3d28cb18fb8c2cd765c8aca7b1f4cd0f4758e5f9930b27e9990d5564ea5a2b03) (br 128 (k 4 13 0x2973754da6719931730cff40d0b4cd1f) (br 168 (k 4 9 0x4357935e7ab6c9d1546533) (br 160 (k 6 12 0x2962e50f9995616ac3116c771a1689c7c1634944e66a5a9f15071cce3e69af686cdca7a6e47eda34c2cccd4b44d039ec9c93a3f19) (br 184 (k 7 15 0x49c2d692c29bab6ccc2ce6a8fa664486eccd1f1732744d193893b5153f24f3747d33088bf44c7198eb110869a669559d4b415132f28c912b1188fc699924553747d274d4e2412928c89bc348fa2e89d25193747e6112744f164ca9244cdd999655d) (k 6 10 0x49d3327ab48bb40e9247ef28c8fc8c90393a3f7724e99c3c93a7a8a9279a88fa1f493753d99e0452e2e7f93d8f88ba3e30d25155a53d9993d45703a1))))))
(br 186
(br 156
(br 81 (k 5 9 0x4dc9d0f3fc458ff4a577330bb8ba1f4b0b14551f63b8c29a829132763843c9d9e6ec0d0b) (br 71 (k 5 8 0x43d03282a88c280d6442e32a4c142f4c32cccf80cf44558eb1) (br 61 (k 5 11 0x1864d95671a0685a1c8aa3ebfd2cbc93342e32a4c1480aa33d266a5a16bf) (br 191 (k 5 10 0x186719a73b24ea7a2a2c5018fa2f6354c8fa1e9aa2b4b40d0b) (k 7 15 0x1532b635cb35dccc99c0c6ea3f3b42c38d032feb6a58c39d9034d976858dd296b8a049996b5120a912968c97f0111f63a8ab12988c992b1129598bd33cfa6bc1440aa258a02bf01881d6d4b4ecbb206a5a6d0b19246566b3aaa52cbf8690b34cc36ba3e530b8436e27119e8a9f2b8a048290e911668a9f2b140456465052fcb8a045aa67512448a9127cac467c047f93)))))
(br 128 (k 4 8 0x14b1a7173fd0f4cd0b26685c7d19) (br 88 (k 6 13 0x49c63a4e8791f3b40d0b4dc35d127ccd44ed4b1f97681a1647e1f330a3699ca5e91e6c97e64c5c23e6642eaa86c5469a1719) (br 80 (k 6 13 0x2536d6a53b615793751919f93a768f9159990d94e049d935d088ae0667c126e99935c0ec48fa9e49e2699a6e4cd1f52e2a47cbb52e528cd04729674de1ac2af26ea3351) (br 160 (k 6 14 0xa7a7a6b8b9524c9aac9c2a4d9374b95567685a971f13347e9315227194a48fa669ba268aa32311ae8f88fe9ca3999779ba5271) (br 56 (k 6 15 0x4661b274cca49279da8a47d1549d1969e6e64c1fd24a3615452e4dd999199a9275fca3bb94f712324cc99dc74e4d5194f547b14a4454c29726eccd35b8a5381) (k 1 1 0x119)))))))
(br 191
(k 7 13 0x1c73b44d0b57d5b1492938121b7127ea5d0467c06764ed4b42c57e9685d067b1f26aa0aab1510b9a9864d5a689c64a5a261a73b38d1340d6244d0d454aca074950886af26bcf49eb16a3c4d6d466a22ab3b44d4ba0c9c5195e6390f45ea6136af396265553d81ca42ab273fd15ad8aca0a69c9c8cbfd0f2b2699631f9d887c65153fea60cf699c71f43d35456961bb27475158188ab1cbf3261739)
(br 196
(br 156 (k 6 12 0x47c4d64e8ad6c8bd4c4dda74b23e5b5194053d3d859d6d4d25d153e51633ce330cd327ad75d93d40697330b14f64e9993752cb14d62a4f63b030f64796a5c89ec650f5651d47d8e7197e2c5930b) (br 71 (k 5 11 0x2e457d7747d2789ace82d04505454a53389ace82a16a118eb123301) (br 81 (k 5 10 0x819fe9fca50b216a9a7b172271947c819134195f2729e9ea025565333) (k 7 15 0x8693e99a9eb118499e85815448cc0486933d0b0227cb54355db8aa280a522c4b1a2681a2c89a6c99a06bb17e89c2f4e5b49fa3e99a529ee849e9847160499dc48fa674123f01dd99c87aaa46493a97414cd4224e99a9741308a1c08ada674138881a26a5a66711ba86986e24cea24a51f466024656743486a32a160551407267b))))
(br 201
(br 156 (k 7 13 0xc74cca32e4c9179556961f57e2337182ab224f4922b193750d5572223e6ea1b71c09c440d461f50d555675f89adc57d5b555606963034946493a1e94a2b5582a04ac90342d4647e96216619a69dc655582a4415585c650f49d1f6391949d1f6990b6b992b1127ac8c3588cfa597f01) (br 128 (k 4 7 0xa9a072942c8bccc9da6685c7c9a94b19) (br 88 (k 5 11 0x2972742d17465454fc93cec226769fc7c6997671a168191f37116a5a7644e165da1f33) (br 184 (k 4 7 0xbd91f45d6aa293551889d55853766671) (k 6 15 0x85a069fa7687a268c9378f91343d1f376665b50d949274fd0b4ed1f22687ccd29c088ccdc4d693332769aa6781d889bc3519a8a849aa6694889c34dd466a271)))))
(br 81
(br 206 (k 6 11 0x4cca714b1c64e94a33410e28cd4452d0393a2e99a528ca848c8c745666b123e8cc0423ec72e5293fe6631dc617655a96cf31c93a92dd8191d47e1739) (br 211 (k 6 13 0x4f6c6819414d6a6adc9d3f14f56e4e8b94f56d138aa5287ccc99c7d0b0a9b8cbb93a7e7fa2e61a3e2ec8b56e664fe0647e1739) (br 166 (k 7 15 0x4553926671a171f2ab271caa293349f0aaa919c69332737729ee24f5334d529c09c44e6ee8693949d293751918e6e99e82a24792e494b66826121abcada9e8c28cd4481a1ed0a8aa0a7e8ba32556528fa165250f614dd5551f53d2999a848f8e320e4e0fc85c3e66b1099b4d0b8f99e8ba3301) (k 5 10 0x458cf374c335d77330ff99d2c47d8ee323a3764f0323a8fa670b))))
(br 71 (k 7 15 0x33cc3324b92e65de4e94ab685a3257d1f49e2623e93c4c42b38a931cb982d0410a4e96ac333c69952bd152c9898af43ace82a8442d03639b2b10c38ca2f0121e8190d5555140461ac899a17195260a1f2814067a20685b1d6339) (br 211 (br 41 (k 6 11 0x2c644ee2c0a1e949c447eb647d139da1741404aeac44ed5b8295b5b6b2266bb42d5b9e90b5fce444d0b4cd5ba0841a6751389034ce022765e6b705277592b73d2fe727b) (br 31 (k 7 15 0x20a2097e89d04aab1a4cd0344ee2c090344d33a89c41e6b271a1682a265fa849e97f012324cd1743d3b49d1947d378297e233412c6caaf2c09c4b14067a2f6c5ccc8bd8c93a2e8fceeb25c56360c99ac6afaa77b62d3b42e26672b69daf64393b82a7a8597e2930527682d653d2fcf739) (k 7 14 0x1198297e49e2647d1349d1918d04aab1a49d33a8b0244c82a273329ee2712b271a0685a268297ea121eaca7a5fc048292a5fa269e88a913b89c44124e85a1a8ca3e89d045fa26a12c830edea9ac73b24e8ba337b42e1e565532ab134f6524650b2fd59ae99c217192174f4dcd78295b3755547d375b6b240d0b9e90b5f90f40c42e32a4c145567682d64a8a033d2fcf739))) (br 206 (k 5 10 0x2666ca32a0a84a09c4c713338dc499a3e8ba33012b2a09055050248a0339) (br 156 (k 5 8 0x52cbf415592962ea0a9ea045fa0b412b282a4501) (k 6 15 0x6156d21a8c9334ed0f44d2947d19d0a848a871c3cd921f3350e04a0a0a6ea329e8bf52d053753dc098456d67a09c4c71194cce3710b3999338fa168ba3301)))))))))))))))
(br 81
(br 151
(br 137
(br 77 (k 4 6 0xa91f4619a6b599c5399e61a446e96283) (br 177 (k 5 8 0x17a5fd846bae4a0c345c96a6797e9312c6697e8b) (br 107 (k 6 11 0x4a52719e6b0cf35e4c35dec5496a5999b5710d23d29adb4c2b6cd51e4e4396667986699ec30c9921d6a5999a8b) (k 6 15 0x17e7b34c16b5994ecf3d9725f9864a59aab9a6e5081dad8b72dfcabb6ed5b26488d6698cd0f6bf30ccf0f694b4dcb5b1a661929668ea419228b))))
(br 129
(br 102 (k 4 9 0x2626794abb48498ca498c54e51729ea871d) (br 99 (k 6 15 0x4051d272205218e8951dc8948a02419ec679861ac231dc833df2c5c9525892c3d96c8eeac9999e49e6d8b23a2c642435318ab3e948b97f8b92fe4e61aec2cd7617b7b62cd69b) (k 6 15 0x2028aa736b52d1d2ec3d976a5af4285865496a5c97a5fb36c598b2fd3626c912a4b95da96dd252e512726c69294b95d83494abb2f4b93a858662a1aed224c5297289eaec4dafc52ae63ad9)))
(br 109
(br 153 (k 6 12 0x2ce322854393a3e8eae4509ba4484b598cd6b8b33991747d1d5c880af4b347d84264bd57e324664e47e2b5322b451ba938b95169e2ce0329) (br 165 (k 7 15 0x54d4367cc3b083792f9b50e9eb9943db95b50d7353ec6bb47cdb8328a63baecce4b94f2194e2e4c313ca78fb5c86a9298931a7ce48fab61b30db086bac76129a94a249b0ecb0e6c7d98d1c5e92d4857701) (br 161 (k 5 8 0x14ac335d4f22e9692d8ed8c35e528ecfcb1a9ed312954f0a0f6bba7a7b27) (br 177 (br 173 (k 6 15 0x1170675d98629d7a34cde45c348f24e6186e1d90119d36258bb2cc3b31926238b30ec9e6b94e47ae4499166b91e33a029d) (k 5 8 0x8317ab35d9262f499a3c64b09ba2c2bd57e63151315da9f27)) (br 181 (k 4 8 0x34d3f2e48f58427e59af63249e2a4ca3f53) (k 7 15 0x6ba72a38feb9172b5153a3af4ada8e3fb0c6b9229ca02334c3add5d8719b35d398c897a7833d6d86bb0c59af1945527a998b61949467273f29e53e7293a3ad316a5e8a98de53d6d76118bd419576cd3608ce2c4fa994ecf9aea7aed66142339ae1ae33aeca757e1a47d6c9b61b46475a77b0a99df3e3f85e9875bab880d5f2655f0e4f55b9f9a773))))))
(br 105 (k 7 15 0x4f54f2b74918f1908fa3b063f94e67831e8e8b99cd716a72afe49e8e6b9ac4b1365bb58d722f6bd58419226ba6ef62459f131c9b574749cd71226ba6eb7530f649c6badd0ca7ac24c6a67fa52166b1254a1294d92d4bd868d7396934b) (br 89 (br 107 (k 5 11 0x2ed5b0ec6333a9645a648d1194f57619e9645b3c87) (br 103 (k 4 9 0x8ce2c33ab6a588f4f47c8758d3d) (br 110 (k 4 5 0x14a4baecb191e7faf4bf) (br 95 (k 0 0 0x0) (k 5 15 0x9925c8f21c252bb1764be2d6b56c4b21d726c952588d645b1c464b9b190ebd))))) (k 7 14 0xc749c3749f9ed8f5b073639ac6393d6e94abb161225736b99a5fd2c49e868f89cb1ce535cd624eb92a4bd33cdd284cd3d8b5294c72c4cd45843c069625d3f45c0ce5f906cf508f92968761142b3833a424ba4c8d6b894d843dd3cbfa1b741ff21515425ca5a8bd245087d408dd4e8d75c82499a7d59d8f19163535aeb3a873d1ae5fc057733))))))
(br 166
(br 156
(br 133 (k 5 8 0x4653d47d3123e8aa66c715b53d3d4c59ae32fc66976db) (br 129 (k 3 4 0x1632745529) (br 153 (k 5 12 0x101554a2972399b7312626e9125c8e65549d38db7273fd0f0b938ed66dab71f45529) (k 6 15 0x29ea3a7e7fdac93a8f9b0bd33cd78b956bd9fe93a7f53058aa2988eae393a3f5b1a687d2c6eaec8fa1ec325a1515c93a5561a94d6ce39384056bb9d2ce38fa2edb))))
(br 147 (br 113 (k 4 9 0xaa9d41ecab2952a5f9ba2c58ebb17655a970f) (br 95 (k 4 10 0x1030b91cc9d4f8964195686c4cc3) (br 158 (k 4 7 0xbb20d032ab0d35caaca4ff) (k 7 15 0x2825894294d556d13330d135c98e7fd244a5766bac73118e47c34509ae2f2da142f91ecffa492998a1a4137454d295da92aaa1e869064785da7f536b9ba5316a5899a30d7263a245c98e2eea686a534f)))) (br 143 (k 6 12 0x37454e9280af286a5254d0d4a4ddc2a246b97a6c9a62959a5658f611a6559336ddcc3fe96558dd859476dcf42c4a5669666e96362d8ee3) (br 148 (k 5 10 0xd338c39555a5c4cbb1ae89a9ea3cccc74fca5a7e55bfc2ed9a2cdb303) (k 7 15 0x434e32c289abea3a9ec59c67fccd411634cebea38afcce2f3131d3f0c35583766761405354e8cd404bb2fcdb375c62826ec2d332030363881cc501a291386c846399a80861a9e71aec6bd6c6e9765ec2e1e819fe59d4f43e272d)))))
(br 171
(br 161 (br 133 (k 5 9 0xb9285123d94acd374bd27a9a8af90a724e65ac7) (br 109 (k 4 8 0xbd334e3153c29299ea9e71c9cb09c693ccd3f) (k 7 15 0x40cd344d170bf4f6524a65a34cc338e4e9f858653139992744e06878cd8bd6c69a2e898a0a8f1343d17ad9ac15594b34d935c4a56557d173e59a638998649da67f8dd8198371d2c509ba6b8d75c97e638d731d86819c6ab))) (k 6 15 0xd38ba8ee32ccdb30d5b1a74b11d4a56b36e4f333fd3f093d6db6119adb34dd718e345e970f1312aadd38ccf93a7f031336396a5559b0b))
(br 176
(br 161 (k 7 15 0x5554516d5968ebbabf314f41ecb33761e9fa661bab1c3e16819ff2d17e668c4cf533a3ab240d47829f32107c966bb17699d6cab879b6172c7394db3361613ac7336071d0ab2beaaa9f4b899314fcb3366072906d9a64cd8663a26b657d47b4aee42d299f8c718e4a90653942bd3d8cd2d4d92f4c738df22c6d935ce31feb1b4cc759c7c2edb2364e55e97e1b2b92a4e516644ad5ae296b52f5a717) (k 6 14 0x4646d98e669a74f5ad4b0cda59a663ac671c7c2e5594063e98ccc8fcfc4a6669fbfc34cbf2ece336d6a4cd7a5cc5c94a3b0304c4ea4eb1d725f9012fd7a47c8fcc59b0b))
(br 181
(br 156 (k 7 14 0x17f2747d0f28a639725f9fe35c8ca028f1ba98ae4bf61967330aad4d3350c5dc364e8a8b34562e22eb92ad0d8fb6c33cc715266a3cd7939452969b434ab8b8f987b4c2628ab34bf33e2e31e3e7fb8c262b920cada6d9a5e97e47d354c5334558f0b0a0b74cf9385ca2ac730e3b03) (br 66 (k 5 12 0x2628fa6b5327498b8c98bfc98a3b451c6a11868f9c66dc345d9c65fb746997b01) (br 76 (k 5 10 0x12742d1743d13071ac67b1f0ddaaa023fe7b3323b4910552e4e34cd789cc46393a71a1b21) (k 8 15 0x47d1d21e8faac8f2748fa4272a6ac722e8fb8c72a6b0d3fc98a6a515539e93156cf93b8b33e4ddb98c734dc62857e49d1f2433f19b3126290a3edd155af8e38b97af92e93118eb3294f917a50b7438d3f5a5313d8b56e9357c974422634f1dc66b8c90afc80cf4719219f8cd988bd7c8b5515ba5d1ae24699865997e35cc334ccd38cbf498a53e4dd3c8bfb18ab638ff4350f4c51345c66c7c4fd317fa1ac5aa727d88c32fcc59c65fa4c529f26e9e4c2d8c55b1c5150d909033363a3363e2fd3d93ec78a4d481a1e89a3e98a429aaad5f2aa9aa1c7fc1517ce9c48ba1e57d1799a264f63e5150d9095523cc754cff4353d4864f75))))
(br 186
(br 161 (br 110 (k 5 12 0xe3a0941a4a7b275144164e87ce4719fea2ccc5064e858e387cb486c4c71c7ca2a1b21) (br 124 (k 5 9 0x2846dae49494286a24a8a433d2fc284d393a428ba3e6397ee3) (br 82 (k 5 8 0x132388995c9133d099244d94a88fb1cdb36573551715065a90d247296a5e98701) (br 89 (k 4 8 0x6d9b33d1ae699b74f224e31325491a58b1cbf) (k 7 15 0x4f463afc284a72a59a5598e6997ee31725f9b263a064f59a2a694c04a15250d2d2c89633d2feb62d301285494f50dd792943742153b8b0290d249528463c050dc993d284b4a430d5270a1c7494a461a9f014f6ee89))))) (k 7 15 0x15353dc65d9866dc9cff2a65d9b71747c2aae32ecc32aadb9392730c9ea02d3a3a3f5b1c64a4c33761e9a9fe8bd2c9eaaa6e8cd8c89752d5b4a57256e0333082b1ccf3764f031336397a5f95b66a2b0b))
(br 191
(br 156 (k 6 11 0x47c699665d9b74309a96ae39390f9f8db8fd6c8ca2e7fd4c36ce38f8335b72987d2c6ea6230e7e31e87031724e9fe4fd1f50d8e5f88ab35c647d154c4bd2edb70b) (br 76 (k 6 12 0x374bf719271e58b43e26699ec949fe719a6afd2c5caac49d4f81a1e8b9aebb18b2fd8ea99fe71c2c0f32962ce3938d38fa16db) (br 66 (k 6 13 0xb11a65d9865fc3454a7a9525286a25790b3869136d17ea11035d97a7197edd28ec1a96ad97685cc45d9af01) (br 196 (k 8 15 0x87a7f8127f7b17f8d0652588e2984a2cc7b19aa537531268dd4c483b11865f9a67928a869ff632bec5906c711f43e9621d2193a064a458cf5a938c61aff6247d0f49d5d2ec7340cf2186bfb18719ecd330cab2ed0b639244883ea746da3c832445642d213c8e3b1955595353958e1d4691944ff02bdb1a1dd3d38cbfd88ac5d9b7631f2529e4c73888430c3b2fcc22697b08626dcc66cf4bf38f6211c6117e4b1044d3c90d29d4134cffb18ab638bb36c63d3c771a666b8c5cafc80cf4923524e8f8c343d0b40e7e53d632fe6225b414c521285ba19a7b52cbb36df25d) (k 8 15 0x17e9e8cd2c5122548936d6c4d58e71a1a94cfc49e1a949ff3124e2865296a4298b745d9b6f929e335c66395f45e1a7f8e59491338d032ec4858f0b23e85b6f4e37466cc4f92e8d935cc32fcd3334c73d87197f4b1a68198eab2ec6c99b0b12993a2e85b6c718e68197631ccd8590b6de9c4495150521285ba284cd988db7c9746d9ae699b272a06669ef62555515ec8bd9d735955f0e340d5645d763fe1649d1742db628250b7466be5312e871c9c7340cbb30f0b216dbd394552d5127b5515281d9d73564f7b1ec852e92a0aa35b4f54f5557358c98d94b1a975f1494c4dd19a89c28cd718e331ccd30d7e4a6e65e5659eec78a71)))))
(br 196
(br 161 (br 110 (k 6 9 0x1415452117a6b98f4f2a298a433d156a5a4294a3e6ddcc24e879ec6b42cbb63b8c416067f9864853185a26bf) (br 89 (k 5 10 0xa59b6d33644f5b2a79c6b92ec3d9b6b9976a7b5cbf1b67fd8c5c9b254962c7) (br 124 (k 4 9 0x6d98eb9284b99766dc353112d98a433d2fce3) (k 7 15 0x544914849528458aa3554050d18e5167a71951245212ab711af019f9452fc6d9a6e35cf5e2f2b943501d08e35cf2643d1f59caaae33fc29555b490a833d406ee2a290b233d406d27b22e31cbf38d5650563a5871c9db6858c736cd734c5fa84e51c663b34f7310715ca6286a02334e32fcb94c90aa5)))) (br 133 (k 4 8 0xbd1055c9664db1ce32fc8fa3298a2acd) (br 129 (k 4 5 0x33d311873f52c6399f33) (k 6 15 0x69af7532ec71c9d473fd3f43cc311929f27456a6db47c94a028c9554d46bb6e4e6192769a3f5b23e87a2f4b11f988b1394cd8c8b325ca5cc57223f5b4c60333))))
(br 156
(br 133 (k 6 10 0x2f4b128e9fa5a87c155908fcfd5b4c57245536cd13350d8ebf07b2255b4c5156684fb357ee30b198a325c93a2e5015e8b946576db) (br 129 (k 5 11 0x14193a2a8eb74554754153593a524d63a8a91d4a666c7093aa489265ba5a97acf) (k 7 15 0x43d732fc47eb6a590112eb93757631cbf35ccf59ccc26d27cdaf6a3a867fa1e464f949d43ada3e56c7b9990d4a5532ad333fe96d309b5a858a675b4548ba968fcc59a5f8bb49cb147d8e2fdba16a63c9d1767b8c556529a9358ca3ab98bd336962cab8d6d8f5dc5c6b649e4d7b29e49ab76338c225c74393929374f91f298c9e66177adb4d2738ca3a7aaf9c74b4ce3e1c699acc19b6371a67314562edb)))
(br 76 (br 99 (k 5 7 0x47ce51c656e067b23a8fa4298c2c93a1e85aecab) (br 95 (k 4 6 0xff42cab131949fecd38c4f906dd) (k 6 15 0x17241943274cd0b07b22531295c64e91f4b6a64f531949fecd1296d9cabd08699c9f29d762557ad908f952db9495649cb3a98ab54e267fb5c3daa67fa966d956d313d5e9c6dd))) (br 66 (br 206 (k 5 8 0x4a48f274ff38c949c73d17a5f9766e9c66dc345e9af01) (k 6 15 0x9aa4e7fac52130a7197e9e8fa26cc419a7124662650b12d662891fe2f4cd989c6950d92c66244db4a79c65fa8434d035e97e5d90f6192747db70d27a4f4e35d97a2ed7edd17b01)) (br 56 (br 226 (k 6 14 0x6e98ee3135b8927476aa4c6cb8b2429ea6b0d156a5a16ff2aaa8ca45250d4c48698e2f16698904dd252869ba5320666a270a31cd3335c631cc33757e45d1f514aaca6e65e5655467bb1) (k 8 15 0x4145faac69b8cc716a72a6a8bc3447d5685bfc72ca47198e44ce340d5649c55c3d175d894c9d3545db62fcbb31e17a711247d294b5216e965546627c9742ecc340dba638bb6d9ae698c72fdca275b231cff669ec5f9c618c754a4ab63986216bb30db62ad7336cbb6b9a6285315559a47d171c681aac9e9c693a068baec6c99b0b12993a668ba16dbd3866a2444cc44892a6c8e32fd6a50b749aa8af92e8c3176db35ce534c5c93ad918e7fb34f7b126a262cd34cc7719735957bc590b475fe8695994844b5cc3186bf25255b1cd333438d035592740d175d871c9db6334bb2fe17a70cd44941285ba515f298974b2a8aa5aa25953daa88bd96e645d29b38cdac9ef63d9)) (k 6 14 0x1514353d2fce3129c98bf50aa2669c7312ca1ae771953d2fce33dcfc98a028692a6d09ad05014fd315c9a66c942589053959a8905582891254a1aa96add04aaecdbb2aaa5aa6af9)))))))))))))
(br 76
(br 161
(br 151 (br 109 (k 5 10 0x21a4e97296aa694aed3310d274baca5535dc9cd3) (k 7 15 0x639ec6b17b49e7620d8e3f97e2c2a14c4b9668b3284bf1fdb22e5ae53aec3649d31d295d8d6930b329cf69d85c922c92fca531ccd5da97032a69b9fe949129e95b474f94c46b92653a26c21373fd667b0a71fec2a7aed421fe6528e539ae894c692d30c3acda713)) (br 152 (k 4 7 0xdb4f54b4155d2a693d952d) (k 7 15 0x5793a488c735cdb59905de8da5d53dd0ae438d670143481a168f90b45d1f59ddc858e51d58e6d880ad4b16999a890bf59d8e23b0b2ed9a6b9b681cfc2d51286be4718c935a764192655864c75278192747db6dd)))
(br 166
(br 151 (k 8 15 0x10158d312426698e67c654b4b4a5c5d27080ced4b3998e2e5014f576405161ae6e9652694ccc4c4c18cfa3c3549193019090d4053d4c65208bb1aaeb2cc64e1630d8ac0c6b91e63a72649154a58749d76163194a4a123cd7bd927ad9194f5612c6cfaaf31574a79d93d818c74a666185585fe9ba5331a5b4c4343296ab92ea8aca49d5d8b93aa722eca92d48b6b85d97e7f5a521418bb2fcb980b6c2d59216adb1ec8b6b9ca2a4b52c5a713) (br 128 (k 3 5 0x6d194851d4e5) (br 152 (k 5 8 0x154cd1a64f62e96a1a36ccd4f64eb506d8ba16a49034f64e8cd545796a69a4e36a3305) (k 6 15 0x10d3751913d41512b6aaa5c632395055c90386ac46170529172415158ca1ba111f5cae26ee04416329e9ba3961b51))))
(br 171
(br 151 (br 109 (k 4 7 0x2ccbf29c9122b3916a45b5d01) (br 137 (k 4 7 0x40d925caccd7131ada7694b4cbf) (br 105 (k 5 7 0x22e94a24a89f258a548ea52a10b19dab699c6422f6ba9a76ada9731) (k 6 15 0x2fcb10a4ccd6b458663196b3d87bbd87fac6c7ada96a9880a9f1d2329ea03339dacc63ad622e06a9a4c6685751d3b6394e9b)))) (k 6 15 0x33cdd4550f4d9575356d4b1c693a1f3b2b69d9625facc45d277192645d673326293a5a94a1a8aa1edb10593a6e9fa6698a2a8ec0c2ce3299a3a8ba2b0b))
(br 176
(br 151 (br 137 (k 5 10 0x5cacccf2fc3da764593651d4e5fc0c364915984bacd926694a5395226d6ad3) (br 109 (k 6 12 0x538fee1ac627f194a515a993f12763ad9732fca71fc3fd8c3fd4e96bb02d93b6361d4b5da5c5fa2c598a1255014f5155d97f330a55994253952668735d96ad3) (br 129 (k 6 11 0xcf31e1a80a6e98ca443549656d2c28b56ec742a2bb52d474e6622d4bf4e4e5374c786c542d59e5397e4e9a6262b563952669b321) (br 105 (k 6 13 0xd7142b4a7a2cd2a4e5127ccec6bd6c98a328ba3ed5af6b588cd4d5156676add8c5253d28736bd9175253db5e1c2ecc78ca3e4b6929eccc5964294985575291b315988e54e6934b) (k 7 15 0x4fc5cd9e5f9b263acdc307367ad27ce0c9d8b635ad61ad2e18f192e45ca5a8bd253d405762846b9926cacd17331194053d2a33b5d8a927b3345d8c29ec6139455162727b5d92eb399d6c1b2b335ca14a4735da4c2cca14a5155d841b5cdd3649335859a624b99e6c99abb31e77531694c5925f99e668bb22d47406674b2c6598b34c58e33e969b))))) (br 102 (k 4 6 0x9f99eb9544554e31921731) (k 6 15 0x8bb8c5dccd0342c4f66655a16819c6325196999eac9332ad036e9ac2f4c92e666455314760671a168718e4756b81a2e85afc2e58e5aa06719a66ec144356a5489d1d4b55c9badb)))
(br 181
(br 156 (br 129 (k 3 4 0x2ab2742c649a71d) (br 105 (k 4 9 0xb571957173fc97aaa8cc54989af274750f) (k 6 15 0xbf1925f9ba6798eb314b4cd6698ab6565925f9316691f43d534cd8e8ac2c5988eace673b2ac1bb3358cb35c88cc2d2f49ea686b6c31e3e86a1e2ed0f8b8cd8e8cd3762ae3))) (k 7 13 0x63acd3f14c8cdcd4b49d6329263a324f549172bdc65763fd162e55331dab49ccca3a7aaeab2a89018e949406428ac0ca7a7aa484ba77197f893d4d1e52e6e4c54963b4c8a91e4e8a9ab6bb2fd4b868bb26cb35cb6c9ea06999a713))
(br 186
(br 151 (br 105 (k 4 9 0x13731cff18e0c2b325ccf6499a58c64256a33d) (br 137 (k 3 4 0x2fd0358d33) (br 109 (k 4 6 0x1b30d4a48f0a52d5764899ab9) (k 6 15 0x2929eacc9ed8c9ec9d4b12e4ed15638b954c405665f92ab3b1c7f25d7631c7f98ebb418c7458c754cff23c736ad2694ccc293212c61a9e8cf52cc980a2a26ea4d45bb03)))) (k 6 12 0x23e94ae49eada8946486972456326edc48cae3a164466a2a868b55c919455bb511baaaa1a8ca444556d44aaa45632868e55cac45c97a5f95b4cdae6d99f01))
(br 191
(k 7 13 0x21b632975314b5766220b21a4927475299ec0c8b84da967b0cc94cee06b316361d4b5d9161cd3b9fa4edb2629d8aecc6965754b565514552d52519a993154d0363b4c51e0669c4c10f5dace7604bc65773bb18cd33cdba9a962aa45e6280cec4ed7b2ae2e87d4d4b6991f4a437529aac9cff43c5564e7fa2b5b54c8fa2b4b7193f23ab323e8bcc5158584c58e69993274550b27b1d4a60739)
(br 151
(br 137 (k 4 8 0x59916e551cd70976d917634ccd3) (br 109 (k 6 15 0x196325a9732d56d8aaecb12a4d93349d23d290a5484b55d97e0fabb1d4916cc3445d295da4e2eca766ae4a3a729491ed3) (br 105 (br 140 (k 5 12 0x2c49cbfd370598fe6bd44a1bd931488489ca6bac6bd336d2244655898f5318f33) (k 6 15 0x12120645ea67fa84ae992b28aea4ebb35d472bb4f4e489a98ae9775322cc7b188ada551574894e6b64dcff4a696594ae913634e677311123ea6258aa33d)) (br 129 (k 6 13 0x33cc72cec1a9eb1acc6b044a7ab329ef67b192455314ed8e5994e9b1663d92e4a6628a8b52a4bd679ca2cb315253d6c9373959216aa7a8f314f59abb1494f5764a59e6693164a2c98a934b) (k 7 15 0xb19164dacc830914c5212d4a92c53f5989b41b1cbf10a3a9314a90d5a93d72b2450a329e8f998b34a4a7a98b642e4f635a96364a94b94f71d8b23e9ea933b63867b0ab9c654940480a2f3d059b1e329ea027b17250a529723280a7a7f5d820459b1e329ea02bb41858d3b59b1c8f27aff4a51631c8b4a416632a4a7a808d74f4e694aed2733)))))
(br 71 (k 5 9 0x819c68742c999c64c6173d10b38d8e699af050e340d8eb1102a8a6258b342bd7a669a6db) (br 61 (k 6 11 0xe347c5d9b7330d38299a5fcec9da670b40c4a559376aa3a90a4c60a2f4cd8a93372e4c9892282a2a72a03bb) (k 8 15 0x3a90a8aa0a72cccd322a8590b8fa3ab51765ea066e9c6649a69124e7fa3e999334751f5661669956c72b2aa99a82c3c81a6626ea645db6456162c77d5ee7643c4dd4d6352d3b11649ccc63aed0318e5e97e4c59a64c2c4d9c65fb6f2654cdb2e30b2f73b1535756352e925263ed19635beaa58e6ea7adb93e795b6448eafb495b559574a49ba8c9ae98adb6519a8cb9498c1453e66a993f819338597d9de9f7667)))))))))))
(br 109 (k 5 14 0x1b259a5c17aa6a9495a39069c9425499a53a3a2451d4e586d3) (k 8 15 0x639ec5ed8f5b58c66859b24834742cc3b2c762aca5b3963cec162c94b97a6789cc64dd4f549638c5b1c5b3d8c9364cf458b12842333949d1563a7493a728a99267b9450b3586115638e63d99ac316d266bccc2ccd730e664d8cf0fec393c4c2c58e729b231cd96792e41863acc2e4a52f58e66942c33d8c730c839d85a986cf33516126d58a6dee8ec72cd37030b0aa248aa57a25592324d907b72a944b92abd598adaf69d8914daf542142bd07b44b94c9618591c49524c529424aa2c8e92a58489509ac35c91448d72461a24d429b5a85a88d33d66c38fe5b30c6b22d4ed3))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, true), (132, true), (141, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, true), (132, true), (141, false), (101, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2.main
