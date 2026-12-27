import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H4` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4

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
    ClosedState 116 238 (0x100280000000000000000000000000000, 0x4500000400000000000000000000000) ∧
    ClosedState 116 238 (0x800280100000000000000000000000000, 0x104500800000000000000000000000000) ∧
    ClosedState 116 238 (0x280000000000000000000000000000, 0x4904500920000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 130
(br 96
(br 109
(k 7 15 0x1332fcae88ab3ad69ca864ac9d4b5294c5324b469ce56145850d579eccd394b5314a5bf1328c959424597eff27298933574df8e8b94765a9a8952ce530b15a9f97313b851dc4ad84ad5997e5e569177431c47f15a4f966d32fc9ccd6572527254a6aa78b32dd3553c8f4ae4a89a530f)
(br 99
(br 133 (k 4 6 0x161b3abb1326689afc4c96ab3) (k 6 15 0x4a4bf32d4b0b962a6a34cb58ecac5e65a56a7a24b2b8ea6b270da4aa8a69952a6ada96a3a49c94db4529264ab14a9a9953bd953b88b54ce564b4952d6bb13))
(br 149 (br 103 (k 4 7 0x9a98a69a862e5294ac949294e549870f) (br 82 (k 0 0 0x0) (br 98 (k 4 8 0x44d4f06f2b4a721d6658952cb) (k 6 15 0x12512a24e3a89a9cad2e4989424792524b0f599714d42cca192a9e3093245a3459af29d2b53e53c8d274ad54b2caf09d29d66568ee549a6c3)))) (br 154 (k 5 8 0x24e679296fa5b0b27a4e652a68a935e5f0f1665753d33d2a9890f94a7325) (br 84 (k 5 10 0x44d0f4a44dcbf33e3a978df33d4f93a0e87cfd5d) (k 7 15 0x49d333fd0743c8e96a62896c4c988d294c950b43c83a1687cfcb6a8acca3b7b36893c946fc4d0b43c83a165696a62a1e6bcfc4753a629670a29c8ea26d3314496a6df4a90f44d0b24a83a1687cfee22d299a1e43ea72547496a729bc4d0bb38316da9fc951d44ebab3))))))
(br 98
(br 86
(k 7 15 0x489023696663cc43d1f44cd8e1ea9463aac63a0e87cbc9899540b1258858accc74369249063956698929fc9d334ae73592564aca5b8ab243d0ba4a7e37c98b2c9ba4f591a74986854d2b9cae2186931324e95c349ca1b25639e44353f6f8df34d2611586a9)
(br 91
(k 7 15 0x5d2749693a8127e9ba6693a260f45d574a4a2690b4ab8a75b227596b30796fa549ca769aa6208fad9166ba4c65accc34ec4ad0e4e2cd3b50e6e50cb38589c9732d1672789c34576267f87a939272e525968c18b959c9d4f14f93a8296c4e1ac7)
(br 131
(k 8 14 0xa72bcbf34c5395e55962184794e54a5749d4b503210811746735c45b7e433f13990b12ac9733505ca535d4b6429f896b64b595a555111a4e9225c902558ce5889330ca512a52974909025290e8f6c92543d394c5134a4a692a96c8461d749ccd44585b92cfdbe2d4b91fe9d0a69765acc4a531504ba38889a2a909134a6ea5dae84394a5a5b92e963214acb69623494a48c5513a68cb37c714e8a893a5d2ba491a66f9b2bcd34daa9)
(br 111
(br 137 (k 4 6 0xa6aba96b1c2fe624e52d93c349397eb3) (br 133 (k 4 9 0x5391e4d853e1cafa797f2143c4595263ca527) (br 127 (k 5 10 0x15e9fa4a9513b4ce2a93a4292a52b3166bfacea7996c70af90a4ea9) (br 153 (k 0 0 0x0) (br 151 (k 1 1 0x10f) (br 155 (k 3 6 0x14a54c347d2752d) (k 7 15 0x54d4753c8b255352a6a3931c3aea54d17214549aa42a9a9f2909d0e8a2aa849acc9d284bf2961a4a9524358e28eada96b5acc54b2cbf2a74f9a90d1f445a3643270adc35255999e5fa9ea1cfc26ab32a5214fe4f3b)))))))
(br 159 (k 0 0 0x0) (br 146 (k 6 14 0xb3484c71399a94f4dd57a6a7694cac95ccd2f1665052f95c3cff1165a9728698e10f4992eb920566cb12b6c895c348d4b6723ca52710cb9598e9ba66979fe7b) (br 101 (br 137 (k 4 6 0xb521ab12e458b1c4349d49aa4b3) (k 6 15 0x29eab88b30d4f90cac90a5b2f14790ccd2913a46a4296c9c29d1657445aa34d1b49d548a91269d1728d204b159c3c16b395749cdfc6f33d2126ab0a730f51d5795a769688b1849cad64f0d)) (k 4 8 0x2432b4a5272b70f44cd729ac7))))))))
(br 108
(br 92 (k 6 12 0x43d374cd0b90a4e36cb32a52789add2b2865b9534864e1664a9b6859f8b350e769ba664d5410ea52a143f93e4a9ee572504690a4eabaa910a959093987890adcd32564a89c1c92a7ec4a5654a272f) (k 8 15 0xb51468396a2428aa6525146a74a9072546728d36bb2dc5bb4c93a56838a936ca553b0c1332b9295212a992760e20e9d2656e9c852c944d52193a66df41cb761892a0e9937ca35dacc8a890a1ab72d4cf93a5e2ecb583a26d7125868ba4ae3a34892c346d24b1d5090d1b4a14884ca1b6324eaba5e95a0f3f21a8b54899c4cff1bf2724f6148490d352b2270713f4352b4864e83c942064295cbd3a37c85d74accf49d47489a570d5a92145513257074bc13e43a74b52664e83c952abf))
(br 90
(br 107 (k 5 9 0x4952724a8aa6e4a62693acd1d22a89a3a9f0a3166cb2de4e9ba3ab18b72e4cb476270d) (br 103 (k 5 8 0x86b2c4593ea998e9fc9c9282aaa4939528b65cad0b) (k 8 15 0x8eaa442c6b93a4b0d2cc85a6a4fe4e94826ec6a88cf130994a4aa9fc9cff6f889ab51d979512725cc9e4a44c9523c8695a9b5bb1d431294554959a6a13aa7c9d372fe1a4acff2e4b363b0c7f8df5bd5f938b0aae9cc9d4326e56a48204c359c3c5cc95159a82be87a4d7d3fe56a9a6b631355265e8e90f4d60ebaa2c9aa3b515485496e4dc4c95c75253fd27639395fd475146f2fc2ab0e4e5872e4ce2fd164ec9c546721532b9a95b4ae6292c3d4924ea3a86a4a829ea724e6568ec4e1acb)))
(br 168
(k 0 0 0x0)
(br 86
(k 6 15 0x2d23ca724c8b3a492786b2d3f2dcbb2fc59b0c9fb7c858868e67244d275e50d3c8ff4cb1c8695212a54c4ca6c3469c958e5d97e61971254a9049b4e570d2870b43db613e61c34c72a596b9)
(br 84 (k 6 13 0x12130c4a936d317ecf31c5e69a4c889a1e909f58d0fb4d0ca8d1b493a430d428852653acb1a66198e2263cb3269a349d658c333e5e5189d226d32ecbf24252b0e0eb9) (br 82 (br 92 (k 5 15 0x4a89c92ea0a7c9593a6e83a2697b5cbf30c44d6e49d352de4a97b1ccf) (k 3 6 0x17e51b3cc335cc7)) (br 80 (k 6 10 0x1f50d08b2cd0d659394fc894359e6ba349527485a26928fa9e8cb868c736ccf4a8c333ccb468db32d3ab9) (br 78 (br 92 (br 109 (k 5 14 0x25b134fd2143c5053b5ad3726d43478ce3d895a66d34ca1e5bc94a3) (k 6 15 0x32c4796e839463e9624853206b0fb16991f596b32ec7fb0cbf12759a6e83a2697b5c2a72593a2621b27234b70a99164a99cd5969f041e4ab72c5a65d97e95)) (k 5 8 0x14d1a669086d269a794a45b9be4a97e6b8f2850bf598d345a1a99)) (k 8 15 0x2dc9b19c4596651853ce61acb2ecc31169a986df33cd716e27ca34d521435964d5be32d9e252cb638cf5f9ae850538e64892eb72ecc308f4bb2d6624a2ef0e96b2ccf29c8f4f85395ed343cc3494bb6d89294eb31464db2cbf07faacb159b4ccf16e126b31ec752bccf929252dd36c70c743e4a51b6d0ab91a64598e868699766f9ae61acc659064da2d1a1664f9b6d730ccb1256d8eed325a46893b1e4224ac735d4332e1a855c902991ae265a66399e49d0d44c2cd334ae4a4d4b324a4cc850b44e0ed32ecbf226879462ed2b43e4adb13649c4ccae4a97b1c92b3d7295)))))))))))
(br 142
(br 108
(br 86
(k 7 13 0xab1030caa9a296a8aa34990da81a944350e1fe873a90336d562d4a74f9271dd7d564ff4cafc5dc995f90a4dadc2fca32dcb340c3eb6d52928b5454b74954dae8dac924ab8a1a5396ed30932664a8a8af5285593e7509b5593e538c254a356ad1)
(br 90
(k 7 13 0x24ed14d50313f5fa26b74ac49d2b4788f3267a26d7e24e4dafd3249d0324d4629d6f250b749d7ea1a569aa7e2fcc94d9ae13d468ea71124acaa25d24ea8c953f68cbc4fd2b5f93615646e245453f46e74352945f9565d0ab2e86b7524e95c95a24f8a347d132ad66df)
(br 134 (k 5 9 0xaaa9aa18df50e6a132bf2bcd330c93ade4a9d1254ea866999e85) (br 138 (k 2 3 0x85534b7) (br 70 (k 4 6 0x16e979be851466f96e42a9499) (br 66 (k 5 11 0x40ca94d521099aba5e6fa4abf24a6fa86b3256d316e4d952c924264a94cf) (br 62 (k 3 4 0xc91466fa4aa5) (br 58 (br 82 (k 3 4 0x16ed73444c942c3) (k 5 15 0x16e4f90e4cafca92acaf20c22d6e4c9466f95e8f0715fa6ca134cd10a32657e22d1e419a2c3)) (k 7 13 0x9932440d2b409034dd1f4aeba1beb31eca329c5faac4cb0caf68c941a8b72ccba2ae4a228439565d34ca234cd264cd452d3230d46142c33265e22693acccf30cc96f897a26d730d6ea504cafcab34c6fb0e4a978ca9a9924d4df2ccbb3254a6d)))))))))
(br 104
(br 86
(br 76 (k 6 12 0x4bc919962e91943945296b232e5e4a87f42c8992ad31adfc31ca9439153cab248cc932e2630c3eb2e5e4a9dc528751666ba592a32e5f270ff324aa244a9328ea9292a8d) (br 100 (k 7 14 0x136b691a6b12b49e8a2d515ceab64aa06136c491ab69ac9d2550343e0c659512a52743e545159644dbe59c49296875f04f6568f575672ce2a2ca65a289d57545928a2a5a8a9846d1454b4d25e9e95157d4342cd62688fcbd9f6454b4f4fe2d5434953b3b) (br 84 (k 5 12 0x115154952d4a1820d8e57a1cc336cfa174798688736c9f8f9d424f1f1f4ea450cb3a8ca4a96a8d) (k 7 15 0x12ac7234b32e26592529545219710085a59496d353d0611cd442ddc89294ab3254af4d8cb4be3e12a81145230a6944d61492230a958f1908fabac8aa2c130cc725aaeb22a89025d8c924aea76a6e242068a2cb2f5354a1e52a5ad6497a8a388c23c92a0e67a4956d4f5596749192a4d4b50209a96a048a10325254b5455592e8c1126b3254b5468638e32f28c9521c564e2c10c296a04b0902aca454b09))))
(br 90
(br 96 (k 5 10 0x11a297239aa170914a290ea4908d2aaa584d645918946b32168729488a89) (br 111 (k 7 15 0x1551ff25584c4881baa4a26d274d55db090b2349f8862b9127113a5dc099d51682c919e5592a126953027d649249292fcc9614bd81dc964b3a7eaede49aa7e55712baac2175612c8735907524489ba93f38a4b290c94a4314cd57516c60ea5d12561226a22ce7ea9) (k 7 14 0xa94a5b125254df489d8c548949d561249271a8498eaa932481ca4ba192490d45d4acce57c425473540d2b3891f3fd1315e5fcac47a27033dcbc5d50e3597e5f54611b71206ab4eccf26e8fa06a38483d28c5d24951205712c9831444ad2747b3d3b648a1c0d2b5756d94c953f12643893a5c9b28c9d2a59224a93112873a8b0a4ac94a489946892a51a3249323446d9502cb)))
(br 74 (k 6 11 0x1276f9325191992afc4ca4a35b1c24d52c90a2acae61fc554c989185595c61215552c11463a8f22fc8f549564095e64a74265092a57e6399315) (br 82 (br 111 (k 6 13 0x28f128942444a12b32665993ea917eab25c59abc4c91212d2754a12c733c24d526388f5fb2420c7d23d52cc869aca12c1) (br 96 (br 132 (k 4 5 0x23c7fcdd1f1063fafc4397ea7) (k 7 15 0x586ab991355348f945d0b3271184722dab2a8adaae66186d14e04a254c64a68751c4368e28f1f5538917e48c26e4439eb4da1dc832e9994650b3ea642a83883a3ee2552690c3388c22676706a26d443322cd2534679a4721fc1d1752742c691553359)) (k 7 13 0xc32ac449225498ebf2bc152c32ea462749b44a64264a96199223c475f9c443956469327b11f23d6667952559861133ba06bf30e5ea311a38902519220a2b890248c64322acb32bc5231ca72cc722ccd2424c722caf10e9d234a3448a31c47b6489d2447f0e4c915463956598e264c9c51aee3798f1926d3325))) (br 78 (br 138 (k 4 7 0x2aca9264549865194e59b2c59992df) (k 7 15 0x54b2430cb32e954539a65495e2aa6437c995f81116509265822a59675055e2455d65412e8ca228558ca5d288a9165091e4ea6250228d93350891e509599562655e2a3711a7610bf4c91a3ae244c833190bb092db29dc8190a42345d84b320c875174b2510b3468ea792242ccba3a95d24633890ba3ca5e30d465f95d8ca67021648d1e4891889a9a64dabd9325)) (k 2 2 0x494cb))))))
(br 100
(br 101 (k 6 13 0x13d4bd132fc5696e5fa2a2fdfa2feba9f09d2b4fd59cba5fa26aeaa4a30b52b50e35a26ae946b31521099dabe9d2347d4f84993e8728d673514393a562a4bf28cbb1f4c34ea8b21) (br 107 (k 6 14 0x609465796f352a454c7d2f12f57e6b2723e99abab3acd131555b9829a8af928c126cb74956a1469d4a94a52cb3a1ca314abf7ec0ca1a4a51a46979434be3e89b6c24efd4be6721) (br 95 (k 7 15 0x33c958b728cc12552581842aa49b42db60736fa4b3b4bd5f9aa429d13230e5ea692b28d552771f23dbe61467cd64aa513e5794637d2b4ce429a95236d2b13faaa56a948575455254d53a1528aa6a9d368c319f7d5452552abafd1fa8593f9396e2ba4cbf50b2dcd62dca92b8c34fca30d698c0cfe4aca95753f40d3aad) (br 103 (k 0 0 0x0) (br 86 (k 7 15 0x2166d10e4fa04952a432a8709a96a6497a875f4ed024bd1325f1521497ad5451fb853695231d3b11eb334d2b2b12a18f1f2cd0e51d742cca9a594d9e8a918535d147f4392550cdf2dd3b4a8ada6c932de5f3f18224ca9a295150d2adc89b1be45abc7d30c4aa1f0648c8aa8b5d254a99d8468fa36d75852a69adb06dd0d362bc9f30e5626c9321c4fa54a3599414ce2703) (k 7 14 0x26a21d3b4a44aaba9928d6b2553515094c948b30d1a1469092644a153254844a14da52cdb10b212a4fa1b49dabf352a5215289395281a1ca35abf41268d264a39284acfc2252b2b206959b44a9475d13e4a947355ab045192a7fa26b7))))))
(br 144
(k 0 0 0x0)
(br 86
(br 96 (br 82 (k 4 10 0x66495928fa9994e61c656918f09) (br 40 (k 4 13 0x50eea754949da54851b5b6619a66598f19) (br 46 (k 5 10 0x466ba188fa84dd59503954abaacd142a489c4a12aca54b5) (br 172 (k 2 3 0x79614b5) (k 7 15 0x95116d2e4b72cca12a914d54b33191e41b4ea2d3b942552ae8e423e50865d14fa75254544eaa6f2461ee55213d3a90aa9cc9a93c90384dc41b63f6eac2d74575951f6ea576ca38aa45d55249152428c26d175aec65093a8449d42d085194252a4256b89))))) (k 6 13 0x4ac9facc4ca129fc3448840a1c97a265592ab744ab20fd439027527d521dc6d1ec43a12891d4bb4cb1c3f49f63afc1128f2cc6b63b0c31d0246889b1cbf30d3231cbf30d52df))
(br 90 (br 107 (k 7 14 0xa919699acc2764ca551328cbf5856e27b4349d6160844936b0a548728c93afdfa2dc4dac299165694a64b0320625e8b545521fa97aa4922c92528d234dccb4be12184c1296b33524689996264812fe4b0d) (br 101 (k 7 14 0x2ecf4bf0599784146936939fa1f4650bb3d2fc4cc4d532b046902afae32f186bf116a354a12accd4112ac9328744e564266ab30fd5092e4d92f10513549135b81ac4d2721cbf4cb1c28c35946712b6652144aeb2a14cad21331354a130d) (k 7 15 0x27a89acd3521a13a9959a6abf132bb32e10e4abf4a9958c14967a0997e982aca1c4cad294a12548992a5129544d3d598a516e7ea853615248942aca1260a948124e2b976992269f5fb1c4ad3d599529aa5e7f843a7ab363b0c2a65e5192792893cbc9ac94818a9165599abf57e424549228d2954ecf))) (k 8 14 0xaaa24990cb3aaaaa91123ccd48c8f222519c49339486bb892b166b597ec733cd74c9295c45fa648a288509668b18e679a695a6469cccba951b626b034bd1f6b8d3509968d0bf29e6a699be21cbf57513548bf28d1359837f0ad29a68517f351a72595884c948512534869288bab326a928eabf0f6aba26d76d8928eabf2aa2eb571eca74283ac247d22c7b29e6a464994a64ad730e06232aca5333232acdad0937c2fd5284a32751452a9d0c7256124264a3793223dbe4259e2126d0c44ca557130ccf508a2a7e9accd25265ae4d42fe32b48d3254244cb7cc335d4ea5)))))))
(br 134
(br 154
(br 88
(k 7 13 0x4e54d23e91a1e244a32a4b0a9a9d618692147d5394b27682116c4aa54924f395aa12cb2548aa4e2832b49e72d48a51647d0a7323cb122fca7448a0b2cc331d52246c329d72fd09dd5d2d4fc61d36462772356e2a22cc32d64eb7)
(br 82
(k 7 13 0x89424a69569d895a1693b7d7e146db6182fd2792dc55f2565fa174d6385fc94b73f54d6b8df254bf67ae423e43b7d4d2dd7ea5aa42a4b9425be37ca9226c228a8ab7e9a4ad279c836ca3a8a7eb925693ce50992b440f2b8a9b5921d4b23e85afdbe2fd6ec5)
(br 64
(br 104 (k 5 9 0xbf52e7225739ac912494bf45612b51be929969d2b2c5) (br 98 (k 5 11 0x10b49d1f50d0e50d3f4dd0faf95912549626e267b7c4ad3149d231aeb2a5952cb14b5467325) (br 84 (k 3 6 0x599866b91f6597eb5) (k 6 15 0x50d2507eb3cb244a129c88919f092554b929b224692a72d75b92b6f96661884c957e47cbf6252b17f390a391a7a5fc2596b5))))
(br 52 (k 6 13 0x17e752cc5d64a29a59d4da8a83254e90a9c8db2547d0df6da9aa5a732546ae4a916e429724a9522dc9552d2546b1437cc332d253151ad1) (br 46 (k 6 11 0x510864a42492d45414e8fa428394e4b6945895651ab93121ca82a91725486cd2d1ac50a2a0956274cb28cc32a4ab4698ad1) (br 40 (k 6 12 0x6f9968d3f4164b91b5966397e37ccb46ad40bfb8a7646c949ea165fa574d3f5729d0b55c89c96ab946b642fd3d5a892ad4cb2e51ad105cd65893651ac5) (br 34 (k 6 10 0x65a9a17eb92264a7edc47e8e46898b410bb1e53d16e92b6d724a8872556a273592e58a10a42e9adf4e5b28d) (br 28 (k 5 9 0x4397eb5314314a94696adf18a5ace43451a5ca7a548f25fb2cac972fd) (br 70 (k 7 13 0xb92a4d11c437ccb6286fa725bb656a2d57218a5cc7ccb0b56fcad2368a13590208f2fd214545b6b7a4f255c8c229a92ae5a22e5032d6124485cb7d4d28db371196628b74aab23453947d593654616e55912b9345b789) (br 160 (k 5 9 0x548f2629725bd9c23eb5b3a8c4eae27ed2cab9a33d) (k 6 15 0x302b9664712a59142539344658893652a19e6f97261996b52549d365462e4a92257e13ab91c4d13f5b7890126db5d4bf928c29d31492a55720934e92ab93ca920795ca74956c91371)))))))))))
(br 160
(br 88
(br 143 (k 5 8 0x26cd3145654a55696a26cad2e4cf62ce46299f43) (br 149 (k 6 14 0x15f4893649ce4a91758a4eb2c62ab4a29324e94b4d14b2599551596699b69ebf42e5596294a5693343) (k 6 15 0x2f2fd32c628295594f5facf36d4e4d9652b25cb144da7ab5658a534cc56bc8c6596e594a53154396c4c53d61615135298b391faa1cdc32c65bf64653e769ba1f15)))
(br 76 (br 90 (k 5 7 0x1951438fa2a3f64626d4395d64a18bf95a6e4ae268aa4bad) (k 6 15 0x16d535612e8f32565489d551510b4293a31cc32e94357c36a6c5525a9fa769ba470b18eb75c8daa6d6b5855750d1548cb7ac8f2a52a4d68ba3c953899b6ac85d17f2506d25cbaa528b595cab4fd)) (br 82 (br 90 (k 4 8 0x89a6edf455233f4b71465f97325) (br 104 (k 5 12 0x1391b74552e569fa6edf4545c8d32d48c1c8d228dad5c98b2524a968a314572ad) (k 6 15 0x8744cbf1746916e7ed65491394dd0b43d134552d5bdbe9296e7913950cc595a169fa6e44c979689b314bf928d751897495235bae42fd134ddbe5196ea917e17e755355f6398622c1456f3cb7d8aad))) (k 6 13 0x6f96f393f44e4f2174d28508997f2b4967250cfda48bf35d1284ad41744562a741bea344ce2428df6293a4f5faa9196449861567910ea9629b6ad0c59c8acab485274f234912d1))))
(br 166
(br 88
(br 149 (k 4 9 0x173892147910a47a77795647ea644cab539) (br 138 (k 4 6 0x1ae9b9592a67b2343d45) (br 137 (k 2 2 0x4e537) (br 135 (k 3 6 0x287235153d4ed39) (k 5 15 0x13b4fccb212a5842aeacb2e4bb15aa1a9ec529465b3cc718a52b5e7e4fcfd9b8ad294c59da7b23)))))
(br 82 (k 6 13 0x5490a4ca8692a772b40d1324a6d9ae678c735d2562c8c639be62ab4264a94e6568988d314a991b4450e46a2a76346729ba270b) (br 164 (k 0 0 0x0) (br 70 (k 7 15 0x1fb47a2cac2b6569ca76c5277315945c9a29dc94364a995a7a92c553740c6d9a3131fa5699610a659fab92b6ca424cf32f4aca8cb30ca3688ca1ae43db63cae64a8a8b7344ad4958b230d9344c590a6e1728534465316470b) (k 5 7 0x2165f923495a2ad24a4953ab910b5c9526ca14fd)))))
(br 88 (br 178 (k 6 11 0x1864ca9f274dca7c550f44c899fb2125a7ea871f0b9172b6a6509968cbac862a2a3aa12cba4a7b23) (k 7 15 0x63a76629a667947432864b67690a7a87a262e656cb13d5cb124aef2fd14b50c4e5164c96b3b93a1e899278a93b277433f63e27aa1b2c569324294a5aa9f3995d642866bcee4e9ba1e89a2a32cfd4e65696d4c33cc5a1a924b6ae14669ce543524a196e9ca77211a6909465bc4c5198e69c9eb30b16d96ac226e9dbf543ac896dc451d0ccba485aa87595f67b23)) (br 172 (br 70 (k 6 12 0x1434ed3740d0f44d2b455211b668a430b48c4a851b2d6a4e94232cdb56853aecb72d4d730db2214a3d15a299) (br 64 (k 5 11 0x691e4ad424958d291b4450cb73f52342d6a4e94a5690b21523275a299) (k 7 15 0x27289a5690ae4344b99ca2690c2d235244590b6f9e5091be47dfa3f4b722644e628aa57475a93a21e89a3e4da56b95285f90e6f98eb5568b521495275b2276a52149d6885ab1c5cb3cdb272d93446fa869b9b66c9a3130cf5acc44a9b66c94a4e9a321858ad36465c847e99751456469906394657a55724e9a228aaac7d2b4ed231bec53454a69))) (k 6 15 0x12723676a9a46b4c950942ca921e85b7c4b56e7e93f44c51e5a9fc7d376f891a76fd9093b2771f146a5c8e4ab918ea294e61896a4f0b6f8b9515795a5a2ad5246fa4a485135c952c5))))))
(br 126
(br 90
(br 133 (k 6 13 0x1490b32fd8e6f8b364ca437e533919e2ce526f993354cc33d354093246cc55127e5c8a52c58e31cbf2a5be18e59ca58a64c7c152a754c4fd5753c0d9e569426291f26d8f23) (br 131 (k 6 13 0x65cd5394c421d291733d28cbf598a321cc10759aa7ed737d3e146c92e4bb3052f2fcc3316063152b250c92ac995993e4a95315) (br 129 (k 4 7 0x53c219268f26c62b24a714f5398acf) (br 145 (k 5 9 0x954e65729545254c4564b92ecc153cd4658c95f65629e6b15) (br 143 (k 6 15 0x6388143895a7f312648d4a9465fca451b242732b94aaa8aac44fd43526535927e4a95258a573b0a927d462ccc7ac88159cdf304c74a962152a54a4b15fcd45898e54929325352fe572f) (k 4 5 0x4d4a4e1c9d0a99a9325b595295932b))))))
(br 100
(br 143 (k 7 12 0x569366097e9794a17eb1296428b162609724d8b96b93328ca55f92b56a7c296caae87d94a8a4cc994bd238a8b3946cb2fe6a56aa49293329458a427d575259aab218b5d4965226616b313252925598ea2a4b32957e2472d4955ac7) (br 133 (k 6 13 0x314b34d49fcf4839362946293b712075f33c9f91e995f8af94a9dccc99575672126e23c9b41d4390cb49a92140d8a105595155d5fca55112d5698b23) (br 131 (k 6 12 0x5c55d0bf4fcd44f96443946819dc8126a5fd3f9d85594acc6f8d3b88874df2aaf8ea31483224cb132b92fe8e20669d1cb3a68a9274992148d0ea7d948a92065f2113e314a55b4995496715) (br 129 (k 6 10 0x18a832242bd8a44cac9b0a92e535a7aba2dcaf92b5c4d4caa689eb6a5694afc9aacc4ad8a449361f4c54b55b23) (k 7 15 0x2cd474d4c715a5998a2ce6a59c5932cc5a3cac10ecb4dcfa479ae45566564b93147d266d750e8e35d3750e7630d4f4ce5215e35976c52ccb90595f98b47054d75495349d6290b2995c849282969b214a5414958a514a54953d569720c51f4b9a79336ba872193cbc4f65654996628589465491e8b184c350c7d1625285d9f44129552c5045b169eaea6c9913e62ae64323)))))
(br 98
(br 160
(k 3 5 0x63c2c85a4ab341d2b)
(br 82 (k 6 14 0x1615a54508b2058990ad20c34091721a49038c972524b94658e598a4c854554d944664231d1995a0e8aa4685d34102368d74592a79464b99096637d8f59) (br 168 (k 0 0 0x0) (br 166 (k 6 11 0x10748c09b91a2e422425cd1cb69732334e564a5334550b5983ec8d0b6392331d3381ac44a53190a9241e568198e75) (br 172 (br 52 (k 2 2 0x1bec7) (k 6 15 0x9d2ac55a1428e9dd94aa2685a2e8559142d1222a9345d4090a2042d1748536ac41be4517562951be83a2a1bf298fa16b314329d626bc0c5895e2bab1458c22c5bec7)) (br 178 (k 6 11 0xde8919534f47f2a2eadac0c84bf179de9294ef2a4eedac0972485195155247d236391f59891b3e06b1) (br 148 (k 7 15 0x30caba597e1535d4b642752969797f7d10e97a425f8b4928bf2ba96c84ea4bcbfbe8e45495614fb6b2b214bd4b409141688a2bcab3a9440fb4b22d2f485025d1956b45d28485b6afa4dd474ed214cc4868ebecad0314b8fa6f23466ba48490d75855f6729692b41d471bea7abb1fa2ac4a290ba48b123edf34c9595a0622cdf53d8e69) (k 4 9 0x2d216aaa3a8f3214652d22b45))))))))
(br 92
(br 88
(k 6 11 0x90a32d337cc32942650a3694a56b1c6387d2b59667a7c2434742d234d5a65d9211bf356789963a5429d9f03)
(br 76 (br 166 (k 3 4 0x2165fb1cb3) (br 172 (br 89 (k 0 0 0x0) (k 6 15 0x91a0e85a76d3214bb2fcd737e42a2a545f45d214a590a72a28954be32c72429898261a0e91a8a8c9af03)) (k 3 4 0xa3b5c5fb1cb3))) (br 154 (br 52 (k 3 7 0x90b5cc130ccb34cc7) (br 46 (k 5 8 0x7911fdca5e391be516246f9875906513d57679aea5) (k 7 15 0x23432cd390a5e37cd74a8ab33d4b71352c485497a1681a469392118f1f48d4a0ad644f95237d2a276a6b5cc331cab94ecf52884cc94a28c8dc481d0d465236b22d15729dae6199e6387dccab21ad1a391313c8921e45924235a5e4aea4369839923e9394eaba5683a46cca96e29c8d7296b24ed590d68d1c914659be35d4a51))) (k 5 11 0xa7909866f8929becf57cc363966548b331d5151436a4339ac92342e9aa5))))
(br 86 (k 5 10 0x8ca0e246c72ce3e8a84cb132d4f519b8885b1c85accdbac915a0ac4a9) (br 88 (br 101 (br 70 (k 5 8 0x4d51504d1f4899aa2b2108fa29153e87d48aa48fa42252acc7d219aa2ab3) (k 7 15 0x24e2a4794e5298f9294ae0f351358fd14a098e22d5244c54233719589f9a85094e8b28c919092b4d5895046b31890ca444cd5415989116667904a14091547d235058e23e67d1c67dcc8154a14449420f29ccd545454fa6d1153e9159a822e2a7d5498e7513d565418a8ea51d41aa91f4a58908f3e88f34aa66a9d)) (k 8 14 0x8ca66a714eadc0d152cc95a328a844a1442ca4952952d85afc59aecc108d41d4e41c90c2c1f6babc8a1cd6671f5989527c8fa568cacd8222d86d312b58c95a6a95266a936ca094a4aacd7e23293acc8f23290afd86df23e4191e47d19485155988f2cd4a4a4ae9326facd2a12b4f5745492adf12a995048f92a752957ec726a90a0640eba4ca825298612354a2b3527c34d2a9b8a391c8426b4f11f3d91a528cc0d4ecf)) (k 6 14 0x955149d0539967d3ab0aa28495f42858e699d44c9145117d4b57556532999752ab28b340d2b46ca4958659d6474d17e4a4a923ed7262a2afccb0db654d254a74ea32cd746cd429b196b94e46542a5)))))))
(br 98
(br 154
(br 78
(br 100 (k 5 10 0x4114465294b913b1ee0e43d0b6f8955b997610df548df68a074d12a68a07250d254ada3e97285) (br 70 (k 5 10 0x8fb7ccb345031a2819b34b18668a9645d9d2f1961694a69b12949726cc843c8d287) (br 82 (k 5 10 0x2a4b88ab90f0730552aca92d10b35bb645f90edf) (br 92 (k 0 0 0x0) (k 7 15 0x952fd4b49c164d92e90ac48e22ac30a1471494d2174211c432d072eb1238d6432f3ac48e2410c8ccb225d1c5892a685185ab49c5a37d071c589196690d2854972a37cb732c6596e3886525b68fa1b2a0c952281)))))
(br 150
(br 101 (k 4 6 0x64973212eab390790a96b30b9588eac7) (k 7 15 0x266c7345032328a8b5ab6b1dc4cf4a63e2c4872fd3947d4b95a4e4854714f672fd2756c48686b1c7e16df11a308ee2948129a428d24894ab18c871cc8b8a76a6b271240d2b9c838a9b215d4bf949212eaa390a9540d7307095ba923b39039797e51491294b990adc52abab6868722b0a94d091b81163456d55d8c85290a5891b1912469c48859a28ca9495a48955ca52c1))
(br 166
(br 70 (k 6 11 0xb120e6095e92cbc6fa5e92a0e2c59721069c85154660e484b121e1e485fe85acc2dd926b9b3031074954e4b9366094a55a5ed1) (br 46 (k 6 11 0x232a92dcb920e3c92b455be4664a1c56e60a942fd562fc7e690eb29116698a52ac93216a60f86a6797226e96b1) (br 62 (k 6 13 0x91aa4b32ecb910b455be3d8e2928874794b60a942ad4a439a45499e90923291759788211e98dd64243aba751529098e81923649033259e41e9657972b1) (br 22 (k 5 13 0x17237c713054a6d0857156445145290a92dcea6090a5c9a452972c9) (br 14 (k 5 8 0x1d4368f65ba94c1214b91964288534cc1574dab1) (br 6 (k 6 12 0x5c8426d060a966d52dc43c973591721166d528e40da39233590c136dc5155d54a45145290da5290a5cb24369926788f324a51a95ea58ab26c8524cc952ea6ca972b1) (k 7 15 0x1d58d4544660e9296ea51e4125be47996a92e464a1454a529c99248d212a56146549326a6e088b67972b117221e85a2adf4947124ac141d4a28879564bf21cd21a65222cb3214b9648cb214c152ca59835d33cb9325626d)))))))
(br 70 (br 190 (k 5 8 0x189324d924a5b982950d3305664aa06b10c132e1e85a0e8ad2c8c9193652a819a32f) (br 182 (k 6 11 0x2b2b3204d140c4595e313292e4c98396e25243a9cbb20eb32e5964e64b211964cd0b49d1559a561e4c9365a281d2c8aa0e1f46590a5ba0e8b9088ab7cc934cc159a06b1) (br 206 (k 6 10 0xb2ce59964589183810c2959a25ad6487a4692d445ca4a60dc46c88fa47594a887a16df23ccb3056242d23a589cabc649b2d358e435d) (k 8 15 0x2e4d9464c111637ccb2dd07c49891e4e260d646454b48eb3390d39c9834512f34972a292121d2f56e4a565837112a819926ca72c8a9647d27acd44649b29c9196453923ccb305622728b24a9cabc949b2d3273639099117234b0490b2339ac925306975d23232d07c48e2d89829c9393068a25f39a88b92c545624c1b8843c1c94b0464a426cd84b392b4a6b290ce6bbbd1b142982a8898a3359c4a4a41c90d8494b0490c96bbad)))) (br 174 (k 7 13 0x1212c4489722e5633910325162c117e262814a9a260865a05525c8d24e5291028c8db595b4559a45b982412e5625d1595148f2dd2a328414c4ea348b1489923d05cac672204485194a5be65ac2a92e93464881325431ed91192df3052a306965845d494cb4a5392e492b26422e45d23c4795f390a9654698fa16949538cb05627d) (br 91 (k 0 0 0x0) (k 8 15 0x15edf4e42e5293252b072e2948d2c11e4cb0c132e1e85a0e8ad2c608a9073392e5193a989504ba28a75349194e52541ccb409932f11e6583cb7ccb2e8df32d0752cb340e720f214c652948d2760ac443a4236854c85254e43c97eaba869c8491e52992953839b502296909f48118ecb288649a307296ac89cc854b564f25fb7d4a22a51d968541c2e77b3911f42ccb21672839b56221d592fc322b39f63e83a46b16087d0936f91e26d962a582b10cf4ec876fa0e60a94bb6d)))))))
(br 138
(br 70 (k 6 14 0xc92cd5d2b264a5ab112f44cb114e589b46c9145928eb3193c195abb4d19258a54ab2c2389895895d6491910758e5e9992b9da2691a2e9b21) (br 100 (k 6 11 0x5a8cb0a9a6a632f08197c95164bd2b2b24a41d2d2b4b732ea62de92b310a52cbf44c9583852d352d5165e52d131372f568af33dbed124a4953a9785297e5d9b49d2c45159683aa69b21) (br 64 (k 5 12 0xbaae2428df56a0e978fa96afab1494acaba6395237cad2a69341) (br 160 (k 4 5 0x2a54ab331c245b2a48a9c1d52d1) (k 7 15 0x2b632174876cb45491b2b4a923cc846cacc2b5252de32c715383aa422687a474d23ca6ab4b7a485169b1911e5bd26421652f25e7fc658e4a8123234bd331b69acb0db0754832e9a83aa6fab10d91e69a4e95a488911c5664a98e18e5984536d355d0da63ab495588ae9674d274d359)))))
(br 146
(br 160 (k 6 15 0x20e9382960e2eb2443a769ba56d94e6ce918f2d11a29fcbc2752d68afd1f102528a6a533f4ec94cad27a59718f8d94a4c95faccc7) (br 148 (k 5 8 0x9d15d2754d87a3f4b1fe1b49d534c983a3ebf29b2f) (br 166 (k 6 9 0x97c65792e46c91659836a8b19638795a4b990896a8a90c6490a46d968a9452aba5b95a5fa0657566515a2c9) (k 7 15 0x1ff1951d23242b94e4d9242c4a329c9b23d0f26c9736d2060e87b7d1345d2723c9b2ad2325ca3421c7590a1e2554b47c23475b894aca92d576cb219d90f2ba4ec868e40c8b3451f25ab293b21978d140e46c9))))
(br 166 (br 150 (k 6 12 0x5256216ed95292f64c8490894c860e4a62685acc648c167c0c9c8515c42952491b654aa08d294992d10999a2a4cbe2685a428c85ca9313a085fac652c7) (k 8 15 0x1be47996a91a2c11525996e369362d152909f4510ab33d52609743694b0e559aea4211342d8f5d2a503484baa11534fd0341e5240cad5767285881ca52b4e53b8c8df23ccb4bcb790ac444e564aebab8a7e072249622c4a1948f2aca326ca2e4233e06485a28d068c1c5c952df172b790a3299a9406d89d04b3958c2b5a369672b94aba9f9a2818959fe89b7c30c9724d520faa92148d4d9765c966cb2067fade42c9)) (br 170 (k 5 8 0x1632929541324949936d0c141d3994a8264d74485494e5626256564858a4458983455b6532d) (br 174 (k 6 12 0x1654857115a2a56341089a7e9d9fe85d5d82485b1838c7344c1206b121cbf21f21257599cca4b096e56b245c9829ca922eb073045fce65215a812c6822eab092491ab5932d) (br 178 (k 7 13 0x273215c5033445073a9c982b0db460aeb7d1a221ed149c97cfe8223ec9236628cab42e519624cc9728cb12a590a0622c9ca32df638ad584c103946461304833968844dbe9522cc340cb314ad1648d8c84c740c83a5e2891ad108db6923891a3754e4c1948c720ea2922948c952b46832d) (br 150 (k 7 15 0x2c2baa932140cb323e4bc8789df40951a6c2b11963251958ab4c1be856db48a15a60d15513a8648f28cab4854082cd03b090a569a2c9468c93054b711be6095356d5725ebcb02b8a15753068a1828d5f6da9cca465a0e139529765cb7ccb2dca49859cab58e32c52ce50b41d665b5454a49112245145ad1a436579524c9569be4e47783a95a341) (br 86 (k 5 9 0xc918eac863a06722f2ac9e5a21672b345926c8871d5534125e364c72a62683a1771) (k 6 15 0x13929642819a3593242a4952cc60b1cd15c5034e65252939a08cb64871304819a33946df417457e43393042e9a2bcdd65252846ca6e241d614e42e5794a60e9c9b6836d))))))))))
(br 138
(br 90
(k 7 14 0x9893b92a4ec930cbf37ccb040953675642a6cec956859b24b19e8faaeb1c41cdf648cb3a8a937d6252d244c845b2cb3648df585234beb32b097a829b27aa893b272a592274a91f54ad10fa32d2f37c6f9a3072e846b2cacb7c9e93aaccbc6f996469929eb8b07388849be5ba0f6d4f50a11627acb35d1aa8aa549564d9296c335)
(br 108 (k 6 11 0x36ca915295a644da4ed10a964a82689d4928b329c59936d12869a35cd1968549374d3e9192ecb756a942dcbb56a341b654ab4d72cd922352734eb237e6a95) (br 104 (br 74 (k 5 9 0xad2a4515891550956838ab54a54b245790a64946b08a9afe0f35) (br 86 (k 7 12 0x25a4882eb2d2f1d4faa288ca445e5193ee55815b545a6a644da9a5dc91a26c72ce32b4a9230c9184a9448d134d907698a6a823fd4483b4c83aa435b389b31c32db54129b45424a5478576a293c94a3b7d071363f952afa5b2f8f89b1366124d66c9) (k 7 15 0xa3504e228cab2e90a9798692a04939523e92246491a6a641fcd357841425461464142455618b3aaa8fb2c7b23c994bd52c90478d66b9944d11e995569a136fa30c9d3e8af30e5a4d5192a44669aa09190e54d4266a54afc3f8fa54abc59952c9152c383859ada32aab2d26a2bd929d5347d6f84cd352d26d6d0c94eb1a96c9c1669bbfd2f4ad23a6c664aa5))) (br 86 (k 8 14 0x16e46b2c6fabac334c658ff465be57d27979194be9ac720e6985664edf55d07234d3a3a469788d26cbb2fc59b4c5fa7cc7a6cac6397e97a9a43d6e469a64db6c4dd3349d1343c6191749599274ccff47d2312aaec9491d342dca957ecf2f638df18699c1c9dc942ce8f4d15292aae65a3f23145a8ab2afa7aa69532f959415349191f23d5f2665ea6a6c47d5d18b32c292a40a34a92664c5852564ab5b4db6c9) (br 82 (k 5 10 0x2fca108d2e87923509a6b7c8518eb728d0712d5b54d41ca6c957e4b48d12a38c9566c9) (br 84 (k 5 14 0x64c1c29a086c2429f4a4c24996588f254bb5b97e6189930cb7699b62dc5352f45a12cb265929d) (k 7 15 0x28cb731cbb13b21e4ab3096afca733dbe35e5e2ecdf2fc90b5e0eb1046a5b0728b25648ff5652f5f94e9906d9025992adf5f8264b2b355459a3c7d19459b6d864bc7d6b9a61f54b4248facf2b26a1648545c8434a12534992c8fab36592f494af36c9092a4f94d9a826e568fb7d25265b684afc6f892932b728cc32c4bb90a56cb64a74a690a20642264855952aa1)))))))
(br 90
(br 137
(k 0 0 0x0)
(br 158
(br 154 (k 7 15 0x639b3254bc2cc6b94ec128c54b2cb7ab8659832ba1854b2cd797865cbc6f98265cad271b25d1ae27ea956596b1b083eb24d91033a956b992c3c5c8ea53a5e659ae3264a19681a770f4c6530720ea190f4dd753fd07948ab4eccf2067fa1f295464b0925291a0f0b) (k 5 11 0x5f565424c7021e5681a4684a36da5ba87292523a97341))
(br 162
(br 86 (k 3 3 0x47d0f16f41) (br 146 (k 4 8 0x68df56d5745d16eb6abb29294a896f41) (br 174 (k 3 7 0xa1a72649b2acc7d29) (br 182 (k 4 6 0x5897f1f297274a458a968d) (br 190 (br 54 (k 3 4 0x424b92549c9827d) (br 46 (k 3 6 0x27260a125c9f495) (k 5 15 0x10b2a502b8d24b9424ba92b292139d324a52c494a3452b42c2ce42c4fac292ac1))) (k 4 8 0x4ad1f40d074a50b49d09))))))
(br 170 (k 6 14 0x2cf414a47d1714c61e84a1693a3e949925892547d592fd292c6db350d164932948c1276b8957251c45d4a42fda2819d4b19aa746ca524d4993264b5d) (br 154 (br 174 (k 6 15 0x1391432e851892b1176c228e7260c7cb723f292ce4a4ff4dd3b51929a597f251464a8c158ab2a5c8c2dd3952e47030c94e64a3263e94c1c4e63e87a470b) (br 182 (k 7 15 0x10f41d2b42d1f09c9925cc1e4a69c6b33e1221ccb4ed7191a1693d2c212549f50e94893a1d2964dd46093a6f96f592e29d8a940e4685a6243d0b3064e8f83edd46d9486d6493b40cff0a732ecf2349d1f4a48f9275946a8c93a3e425964d88d53ac48fa0684a1694962bf) (br 78 (k 7 15 0x1345d05fdc5722e9026c99294a13251022e92258a5432d925c9b247d2b21cbf2c4956088d1d4e2254ba2a29fa82a1ab7712ad3b92e745c8893258525465608e22e4652e884aad3b92a53bd11284a526c99d1f495195821c6c2365094a4652eeb44247d2948d388b14a481254ba12a5f90f712ad3b4a64b8d) (k 7 15 0x47c6fa0e29ca5608c12ed2c4d9ae5c854a929c8e561504ba345024ad2747d932f19e23e93a724922492c24a940909304a92e4ba526523aa8c108e2325022ea544a93653ac4496a254529a588728e7235ccb4e65e588b9172c8c9485b8858964b91be97a724d18295ac93124b814a492dc4496ce8f96297ce481a4e9c962c8d841349597d46fa8d)))) (k 6 11 0x849728d2a22cb234ed2a2352748d3ba5847e8693a76d140d465f58d1f49d97b243e9924c868a5697c3d1fa1871274ada892f47e4e5bd04b6a8631d6f29))))))
(br 86
(br 172
(k 0 0 0x0)
(br 158
(k 6 11 0x49c32a554a90712b1932481baa8b712da83a8a81a4e89a4641d93652122e4eab2d041664aaa307514a8c2592a094325)
(br 162
(k 7 13 0x171524db6565f1f49c326e22e2c96565f130c9424d9229574bd0736909367823250232d0768d042e4a1cfca0b463e839b2283a954d0b36627650c9346274d29aa4c645457d9792f8f9478791943c68a3440ccb3465e5fa96aea1ec9a686da7eb8c7d0324e5bc3e8325)
(br 166
(k 7 13 0x5c8ab192c45899244d19b29d41926d5244509b19916a8b462695897a76d11b5498ca9484a32325193688a325a2850c75cb0a2ccb76c8968a24890b1926c8c90ab49c5a2364489b25cb453243e820b384972464f24cb451a28d2f36c849723ed7414fa1cbd4b1976723cb38492f83b459325)
(br 174 (k 6 12 0x2128cdd448e3e8ca27651958f87fc7d0b156ca48d474ec91a8e2fd4b9dafb09246a3a76b888b6d2e2439f64a98a92c90bab1d2b40ceb41) (br 146 (br 160 (k 6 10 0x2e45290f8514a22dc4311724bcdb294b94cb4426572127979b6996897421da27516e5c63e1160e878b920f6d13b388ea4ca95a2c91224c892b496d3c93b655651148524ea1b0b311f59281) (k 7 15 0xbea04d12dabeb2ac2da4beb2a43a7622d84c6aa6ccb0a2a73140a5a6952da3d441a2ab6558397a8e919272de764ed9240cc70d92175ad112a68b24ea13b98b250217242b448112a68902c94684db44d90a52e52a409a2c94cd94344df5c88d49d69608545694cdb6b397e7fa7697c7cb6aa2b4c24a8c1d9371)) (br 160 (k 7 14 0x614d11224ca62811925889a288c23e88a57c8b2dc512ae922164d8cc6cd448b4ec6da16ccd94da4089b0ab89c2d2349d3b68a942e58e41e562cec7b28c92e4bf30e0675045c2aca3a8c7528c940864a12a536972295a285) (br 100 (k 7 15 0x5f42545d5b53226c8d49ee2d084ca4f2f54d4742efa9da95b51be839515252b9514b750c3a48b91714a862caa96a2751625c70aba9754ed89076c24aa628506db7c9f2cc52b44a3cfe3e4be0e22cd11a32f48e2765) (br 178 (br 76 (k 3 4 0x910b3689b2a5) (k 6 15 0x27ea9b7d4f29c8cb0c1445537261244721489daa7b98c9b2466e2d0b444a9866e5a1689746198e819d4364b368a3463966186a512a9158a6281)) (k 4 7 0x2a8fa8494748cdb5292b4914b6d))))))))))
(br 100 (k 7 13 0x8d6d946b92ccbf12d2cd3641d23a68e246a4ed107a4e91a0ee1446ae2c2914344c723cd72ce864d89d93c841ae4ad7e7f10a6f982550ee5d9169b4e92b2433b21ccf468b926cb33ecd41fc91a6d27968cf21d1a95) (br 96 (k 7 12 0xd1b689a7f1543fcc396c64b71a25089536d728c895286123ca348491942503c2862426e21451cb6228b42b4c650968d342551a2e2754ed3aa68fa2349d35b4d8494d424d22354d3c87d5349d8c817e6b9b7736d1f67335) (br 108 (k 5 10 0x9b50d272dc3452161632a18bb485365bd34465275f4da96d942ac874e9194869b35) (br 104 (k 6 12 0x4648ca4283a3ea3a472d1125ca3426d279688924e994ed0405fdc4613aa7690ae5192a2b8c253b3513611b075ca462bd3f55c4ed449daa32d51632465212e6d24648d1352d17226d7e63976134d) (br 160 (k 3 7 0x47d4d6399e939b535) (k 7 15 0x31cdf2aa8e4ba54a3c844ed2f48e32a1a4e31ccf4d93bce93bc6890cb479426fa6d18e59a062ec974a88a909748d0ab33d75b68cf2151a1b73b37cc3186754ecd42cdae5f9be13a5d946db6199e4850948d8f4d))))))))))))))
  · exact (br 106
(br 101 (k 5 8 0x47c4653ab329c54a322a5198a8b38f94ead2964995297844a66a989ad429e6a3a91f56ebebd) (br 89 (k 7 13 0x12b43c87a3e62a1647c87a628c8c992b150bb3a1c53926859154cca1c7d0b3590b2a46624d0b292649ac824551f42c9e4d52d494ba47d1542cf34b13e4ad4753a5229d258fa2a465264ad0f3258a28e83326172110f27c93326525153142525a384e95aa92bf414662a998c92b61713) (br 83 (k 6 12 0x20cab274afa6a85a2c9705590a26244adac91352d593489d2b5528cb141ac5b1ee262992641abc8921e43e9627d0f4a92d42e26c122a928a92854342e26b5) (k 7 15 0xbd4a489485152528fa2a4d61625c7528681a270f12ead6284a51f2f50f5560885a528744d6aab1136496a5e894a5a8cc0c535452fe94cb4d71317a3ea5a53226c1ac6a196c2b75324294a5b8344c2ea9f433598c4a60689a867b28eab25256b22b28ad2e91b4649693628a94d454cc649a262450fd382ea4f2244e9ec52f4b58a8c958ca596a9350c32642aca0c456628ba8690a5296c4e16af))))
(br 138
(br 100 (k 8 14 0xc52d46196627c3fa1654a94ba1524092a5d6296b5d15e2e835934b32969ab14628b4629743d5282eb14a35ad34579865f8d34d4aac2c7f282308eec5528264fea327cc51dd2b2d26a4d6a22a848a8e166990b4d4d347d4a618698f649abcc314abf6284a91f6d10b09295525aa74529321e53e4a82554a988d243a8cafa7caf3f88fcd45195f0b34d3a3a8a5254971dcb362af4a99263b93e659662132d47d254dd31518c52670b8990e11f52a1298b4c551a75f1c498aa461b165e12e5952647b4c8727c54b2d2aad) (br 94 (k 8 15 0x51c6314c56a1e4fa8c525378d8ab2458129666147206e2a0b6452de4a6a8349968b329c4ca9347204ff0f37d988aad04becc6421494c57e90bfc8194c2c2124cab44b95e834acfe2bcb31162fa0c5916651ab52b6c8a5284ab3a93ad3146a589f14a7510f519067f29cd252cbf1c87529cb214e87a8d533c898dd59148652262a4d1d8d27e133514e2bc852b489a94a7255b25147d4c450a46525852d4c52115a2ea8f414d4f2c5) (br 148 (k 6 13 0x5d496ba4cada268da96afc2457e142bf2cd0223285a44551f5329d1a454a169aad413a819587a2fcb2aa92f30e1e25a8148a42c5) (k 8 15 0x9da5f192330b21669acc7f8ad28da6c32d4a49b22449f2ba4861a3ee24928fe69b644b4ad859a7491224faa54a4352d161aea5a86a94d217e69986a53ad043eb024887520d0f30d4a464a9b88a8b2cc35692a994ac488fa4bcc35690a4644ca1258d558cafc599a6a92ac464a959abcad2d426e41b4e5e466425f952c31228c8d254b154b4d312a48b58788952479958c52d6e24b50d153470ee832e29f3128ca930f1532b528bf254cb2d4eb35))))
(br 134
(br 108 (k 6 12 0xc52d442a8a486ca92a648125a234a3b16b2487124b6e231521b2aa64869a698a28eab2b4cc58b896a6290d1c599a76b20616bd) (k 8 15 0x90892a6d0c52a9b5119a50d7e51cd4a594650e428d26aa90b928747ac8899d8b92fcb32a54334c28d725fa94b5a08b328659afe6a34d431a69d1d4a1a9d7b1f112156bf1534b3366a4d479466b262479093b495654a3335564d2a692117ea0a9b391257956469464a9528b323e872b24e96656ace7929a44c851a2b739124590ad1424699c913c879174bf21d6547cb3595a48fab6695eb1443926a58add34a6a6b19233590c5ac9a4626829aa244fab641aa43aae45cab54a4e48918a1a54ab296b411519c969a3cd5022acb2ae2b314759cd4b92d51a2948d2b4b929a20d4abf2b25cae2cd4c9472043a94a9aae4692436928e9a94abc98b3913a26a657b0b))
(br 146
(br 98 (k 8 15 0x12b51d13a695d2eada30cb52ad9a4eca45593a968915a55a27447d565f922cd94844a329d4e461b366a810ab2d4b39ca320f6a734cab08f539820b73955b34872552f9489aa5f0f51eca569292b4794669a8d11a2ad9545d534ec44d06723348d2766a26b39248d2a684bd0f4145d474ec186563a92256d35b23fc879bc87cd632a511e534358f64291e9d22649cb55e54dbe25aaf275862449d2557e2948f0f48d1756624d2f1271321cdf2ccc35689d25c2755f134bcdf2556ac9) (br 90 (k 6 13 0x23cb3948ea4e866946334a32c91e59ca4a553a3e8d059a36528fdecd92528f8b3498a3334bf53866ca5532529d2ccab35) (k 7 15 0xc32ac12e4e946c32ae528fa345d23e811865f9a68ca6499a6a30e534d364aa91a44d66508c32cc69a329d0e2275395c6327517e7f22469a329aa9e662fcc92cc59dec64b4e3e14651d6559972d3465b2a51924ea322634753864a2ed316669d063e1d5b2ad)))
(br 150
(br 98 (k 8 15 0x51cad5846cd04511b2b0d34694d42b5b234a72bd4a459b249c8528f339b286ca32a514469a6ab29a95b22e85c4d92610d3274b3338a7489392f5192955a2cc95649dc56ab28c9125954f4e489364899b244a968228a9a2954d464d208ea7a446cab4bdcacbeab2a3ce57a245399484babc9d2b5031cc9337cc32fc47cad5292e49acd937f12e4795a949866093a5e9be1e48748490cdd135994b3352b0d238a4421e2ea3ab54e0cd21d1333ce43cab5568d) (br 94 (br 108 (k 5 11 0x51c5c5224194e4fa5656a5446da6a1a175511a4acad69a874509599c912b4836989f2ce16a5) (br 83 (k 5 7 0x1434cd0b5e49a8b926617652749a9355550642d3f29) (k 7 15 0x69b0651d17bdad7654d54314a59c494e45f3353b26a3910aaaa6a5590c5596657b2c2c85ccc51d4546d468ba6a4be863249ad24aa8cb796861642e666115b32546a184ab2466a433585ca469a862b3555fc4ab26524a509a38a32cd6334d438f8b9525291a657b26169d))) (k 7 15 0x13e4cd4a14aa34cafc8d14a95b4c53b2c4eaac4a54e6cb0c428aa4aa6ab91b24aa8a656aa19a5c9671f23ea590acab42bec2c8fa8ea719ad90b38f94f7152852c2c9d3645d2669a4c485515490a75c892a49b2a52668225f1f274428a344d4a4ac2d92ad)))
(br 154 (br 90 (k 5 10 0x51c7d0b15ea9a862754621ec511ea727ca332d9a27cbd5fca509) (br 102 (k 7 15 0x28ea71731f1730b0a59c912c511fda8a1af4ab4a943b690f5b4ab2758a122a725c952749f2ac511744ea1653a6ebdaa94347d4da4ca44a55153a3e8598b310750a599a750b3143a8cf29aa88f9d452b16723161f19) (k 7 13 0x13128e9d56d090c95193e28c8d8c6bf2db214253b29242958a3254bf486524c517b7aca45eb627321999338fa9c282b96244e8eac95543ace6422eae0b3ebf28c19eab2194c2c2bcab4a8a1aa71b47d7e535ad6342967217d9287db42fd929513943d1a5e94aa728eaacde422a49528f3729e6214f3943e32c5))) (br 132 (k 0 0 0x0) (k 8 15 0x4bc8fd1e72bd5345d52a9797e2f4468fa5ea1627291b2629795b55559453a16b5156c5949324a4b5a494d286234ff50cd3539b262ca68a28f4d20559099bcb3aa28c518b45c8ca42d652a6d567252b3421495252a15e89ca5687a9c87aac1eacd1a505592a54a51c53ca4d93146993ab2945948429728d1d4a56c8bd294a334cab2e6161b28d2958b4d66c8456469a6a5218aac9ff29294314d92154a4c95594d359b19))))))))
  · exact (br 98
(br 137
(br 133
(br 96 (k 6 12 0x45c4658e1132d8ba625660a54ab42b4ababd6f37cbf47eba1aaaf34cc78b863cb4814c69223f1754d492dd673929347) (br 111 (k 7 12 0x2b4c915f49d164a51f49ef631ace2ce93a2c63a9af44595e25a5eadc4f69eb7abd922bcce4192213d5169e91a4e8b20673210f245a5a2a7275bc9cd5d6359cea339054651519d222a7275bd67464989528ca6c99a4e6b56b1c3a8963384dcb533515314655a4892952c58c672f8ab97c9717d4d5f17) (k 8 15 0x5349cd4c57a628ca8aa6c5cbfa4ea4ace5fd475784e60a8aa3ede21ca52ad7e8fb1c514a0a2e57cb5059caf4a90b39ca9e4651757d5ca991963a934316b4594e23ea7116af2ac23d6b4594eb3a48af1164e5674f116d32ac55ccc41a8e4894f2bd1f9ca9e422a49d13130b5622d1aa9abc23d164e84092a45a355357a6c57916d30af13d574094aa72ae2e252a4aa6539168babd1f21d7a51d6708f9bab6a9a4ea3a2c6f47c25a98ab4911d57f4795757a3f170c7ab4911d51f3363b54a786f29d665ad4d23d1653d2a08b2ccde47c86fe4e54d5f88b5788b2fc45abd7a232912b41ad6a37916a3abd8eb7)))
(br 124
(br 96 (k 7 14 0x5994ea0ab49cdb48d14e5f9395596f3d2735d27b552728ca4b4d27a45d255396629ca52557e5bc1420e528ca4a2ac469565ba8422e7a932da46a967227a932a45fa968e5054d5b499c951908d2a4ab3e8aaaccf55ac714a5c9625488f539660819ece556d316ea3947a2853ce67aa08ab2fcb7948559a65f94e4991b394a60acd) (br 91 (br 100 (k 6 11 0x12f17a485315169a46ef231a2c5ea8b4111e37a5f33056d362a9cad428a8b2ce9a15a4ed3c8f2fcc725) (k 8 15 0x14d66aaab694f1fd7f9e9051b2bd2520a3cac68d95f9317e534bd57d14358a65997e2930515f3d15e46c9482e4c4f55f459c9054f5251263da0659d1efe5342fd16aea8299ce44693b25b889328a4ce7a82b2739b18a6c153d4959351466a7aa6d1eaa67116539625a8c724e98a2c22d024e91a44ad4a782a322069994f4dc9b2ccbf23e72384b1a6a2ca79e8b529e2a1c4b353455b6449d5d4cd168db864aad12f4e67a8a86f13982aaaa6ad48192aa7668bfa629ca9e93a370525e8cc55c30f)) (br 141 (k 6 10 0x12b23cc9192ad2ae95aa694a8f2524a495a670d345395e699c256c145395f4bd8f26c5d51e9a5f9a6cd) (br 86 (k 8 14 0x1334e4a728251d231576b29c93d3c8f91ea7a5f339ca2d190af29d2f4994a22c79274932955624e9ea66872344cd4a22d02ab6388ba9697a06af2fd336488b16ab32fc3da6647a9dc325266a094e24e4a64d342ad7e24d4e2c45d51c7b24e9acd0b1559264b93622d435988b53853a056a4e93d4c48ba9e998faa096b390fa5ad5c58d345594b25638a54c499a4e98aacbf0b298a9d9b051565a88b4ccb563897a1cab5c64a494b52cd33648b8b065a95725ab95951cc9a694f15) (k 8 14 0x4f54d1375360aa2a7a2acd31793d1ece44b9568a92c5f952529564e9192355e69a0d2b095cf49d2355e5fb2457c3c95831916af07ea1accb56489e9d469caca68db5508b5794d5997ec94788d1346d1f434d9255d3495aaa2fd928f2494d4e45951d2b0595796a5297ec929845d9243abc9331c2259295accb5069cad063aaaa5351764a3cba08164abcd329a4eaccab25e94a9a41917506724e8d3958af4bd1764a3cce11aaf29cb32ac8913d234ce3a906a6aaa295928f274e208724c8b2050aaf29cbf2acf725)))))
(br 129
(br 163 (k 6 12 0xc72dc5792e6396f2f29d374cd2b029ad4b34cca75b88b4cdab290b71bd16608af53a673109e8a68b5cd2b08322d5e639574f4cdab21) (k 8 15 0x2929ea2caa95a64ccc7d0d96a91aa8a9a2fc95535932529e3ece44f5c2a297a64a4b310c72fcaf2756a3791699843e7ab54cc5161ea75b92b4e45b8ea29d9b0f0b74e8faa68f6c9928384ea87ad48b334a74cc99cb5256085b96655a2c57966559575b9932516e59957336aca424a98a52912b50f5b97e538b54943096ac12925a952ad24a99add8e43d2f2665a94e87adc5994e2ccb253cb344ab5c208d9ca7ab72529ca562dd4f2fd2b97aa7256c8a4a522bcc75f5599592b96d745b88f26d565995f2512559896ab33d5bd5e565574f15a57d662b5564bd5f5bccdab0524a98ab69486154c8d56d296a831a3cad86f1524b47a0c1ad5a9710252ab29b12520d1947a4c49b058e0ad47b5457c944995ec1599550fe49a67391266ca66b7ab5563054f17))
(br 130 (br 139 (k 7 14 0x13660d5ba7b1cab4ac14e599a76f2bd4f4ce722aa99ce430896a9d24a997ab4489069593956c9453c899c95a2b66292aaa4be6611f334bd25b78c729cb3adb0429c9ca62a4a04a4daca4df6ca155526cb394c6de4b527ad8539568f4bd5f99b54b9939524592a55a25c9120c48e5c498d6c1adeada664bab5662a4b325f5b4d9394c52555d4b15b2d3655edf) (br 149 (k 7 13 0x11b21e8b1c25894abf11b6aaa456af49326c97094a8f4f27a94ded396aabc0de92a8eaf31896d3252494b5116bf2bc12d834791657d3d822a75b60d154cd475688f13ca3abdaa4f51597b1c33833b564a21e6756845b54c15349ea6694c951eb3) (br 99 (br 169 (k 6 11 0x1d5be53d4b49557338e3391520833952d156fa444991635967470a524e7255d2fa3b049ea62a086fd249217712b49391756951cb20d6a0ce4528bb893c92dac952ad) (k 8 15 0x15aa7ce417385664bd9cccc97a8ea5a8299cc515272bf9732d1c19c97325266a5a62969954f5659c8caad29eab49eade8e273955a6aa2dd734914f9ca2a96a4ab1aaa25e92ce563a4dec30ab2ce6668aa4a968bd3349b2fcad24a6128f3d22a92da4b9a4dc49784d97e9ecbd5727a18666acd3c99cdc3ea9f2d18250af32949672494b7116df4889cd44bfb2ab4ca5154f49edad41aa897d3d3d494bf29e9eade8f5d)) (k 7 15 0x51c9143c69ab4b924a9c90f51e7a4c6d22dd720fa3794e45b54c112e3392549d2227a8aa4d5b19cbf2bc9b25d5a56d254f51527aa7ca61edfa9acc13653af659a0d0f245aa2aaa4a0c9143dbe272a4a456e5d420936d5116531ec87adee25cd4f26c71122b7b3898e553d568979370f1be59a44598bb9628b6fab6a6bd)))) (br 149 (k 6 13 0x4864a2468b2a4bda0a9ed50ad46c8f459525eb24478952f6ae57d4d29636a719266a5c22ca92f59253a6c94aa6af8a2abb29494d94553d9194adf0c921e4a9ca4218f49502df126d532652b3) (br 94 (k 6 12 0x4bd1f49d491aaa7aba5769a97a3627a41a9c9eacdbe37d2f46e93292e69e937390ad37cb3aeacf3116e0f29ea9cb36f8b78d8df46cb7b993721) (k 7 15 0x535926ca368b5b9415364a08f45a32a76a88b48dbe4a46aa2d56116d55ac5b91f4d50d1b4955e1aa8dd1d294a82754e55b54df54c8492a6227adf3265227b254e414eb7684819e8df4481bd26b7b7d3614eb7a78b764ca519a98c937cd51456fca6420ad92a535329aa188992c868eb3)))))))
(br 143
(br 124
(br 126 (k 7 14 0x20c9b24c9ca94aa9194c4b5568634ce72ab09329d3348e2ebb2fc92aa25a81a89630ce549494bfca62e14a5eab4bb8a8aac5d4f2ee32c7274465150eb6341a8e2c4a72f4b59cb3c58952455515245ace5254f4494f2b196aff599154953d485764957ec9) (k 7 15 0x25ea3aea9fa4ec15ac3fd2b51d8290d0c336aa2aacd5399e19aa733e56a39931b4e45a956a089322cbb2acb16091e59c3c4ce5e879ff3d45c64a66aea4209559a474b4fc42c862e8dc9495a469285fb1d2f29cc956895b3cbf2ae3715))
(br 135
(k 8 15 0x5e99270a92df3051b0b12569ccf5be8dca4cd12a4fe5215f9eaab2995b5446e7a668baa551b5842ceced52dac1129585be6aa373d336633514f574df22c6face6a19edf4fd6b9d8df35653192524d5475757f2ed6b3e89d51d295393da08245664d99c59a2c2cab5d3d675866a6a9e5be19aa714353a82d514e45b3cdf8dc8436519baad656d7f5ac2c4d56256667ad73b5045dc8dbe56c5452e7ea1a8229cbb2aca4d0cb39a94722cb328659d064325)
(br 127
(k 8 14 0x2aca724abb14a5ed6724d625f947494fd5593320d4e18c934cd2f49577210c13f47ea364d8bfa66c12d526a74a8d54bcc12b5772b11b2ed926a89b24da6558bfa7a3bb55295396aa917f6a9fa4ecbf4ce4a0a6d5192fd306d6496862868cb54fd9584ad5547b552550e6a2feb5b546aa146aa3c6a9fa3251f2590acc1f5aa0ce569f58229f297e82ed0654966d550cc1998ad2826a9c29ad25692e52992894acefd2b56ac72622ccb59a659ccdaaa19335ae362cd2b7e86aaccbf214de10e2ed2a58b54ad3f54ebd)
(br 138
(k 7 11 0x9ea7691c65172a441922569274bd4b59054cac9158a2f7d2e2ac9592c8f25494745e92bd1625291e484bd679366f9175252b4f5212a5765f890ced5f2f65adc57d276a2a4e9ed6566c92663ea8e4ce5e919215262ed5)
(br 133
(br 86 (k 6 10 0x17f4533463cf4589a65f84dc8d4334d8e5048b5995952cb13362f2d13f9ca866a9593362e639531908bac4c92f672566929ea62fd) (k 8 14 0x28633ad6b311e486865252915731ae921466d67d272245625ac8f278a92f4b3438914aa9c296bb3253959ae6b18b31ed6331853e4c7b5fda71713a27f3152519126a1a7ec1c867a5d56b48d434e4a7a761e53fa19272149e6a163419235da8f7527eb1993432428bce68a17a8ba428364c7317a2c54763d0c9317a63c8e5adf22e548d317ec712653ace722cca945d7631ca9a3b0458e6aa39924d5474a829cd39aa553f526aa2ab351a6c9245475496b29c5fb7d7a2159a1525ea9d6b37daa28669af4354dfa3a872196c6c94a625256b29cb55982954745d74948b334cde2cca545d3c4a5396a8ea5894aa7129a1ae649b7e421935d5ac6aa9c5d9435fb7d7a4a45da8edf129338eaaaa2cb56389da9ea5ce5492c2aeaaaa4cfd37514327121934b5673e5647e4e5594092f2d0c93b94f25b5667afe5fccfa4ca62efd))
(br 141
(k 5 8 0x4845ad2590d1cbd1165aa672b19e69a665acbc5e9a73b)
(br 163 (k 0 0 0x0) (br 139 (br 148 (k 6 12 0x439566a9626493f8c93fb6a4b95106919666994e559dc24ec62b3635981fc1af6b99454e65691dfc20d49b1afe5cd4f52d259c8a92d592cf) (br 146 (k 3 4 0xb917190a5ec9) (br 140 (k 6 11 0x4845d21c918a524d23699be5559eb15f4cd15a34ccf2acb331c41ab4bb52d64a29219c9395252f9592f485765aeaad5) (br 144 (k 5 10 0x54ac58917fb0936a78bb52903591225daaabd292d51364983d14d71599be19cd56992d27576c9) (br 162 (k 5 8 0x5242b2c718e59b7cbb336c60a633ac54b26e5ca932f335a739) (k 7 15 0x325712c2a78bd596ab590a51755d204bdac8a717a2c94e79176964ed234accab1264ab2b28d4bfaabab1652c942576c2610a7298d2b8956cf1665eae5622f5592aaa5ab2a7e165e2c59b39159a791252d2f3367349)))))) (k 6 11 0x4acbe94ab5cec9096663d949098e9dd646fa669dad6b2abeac94ed518e95c8c5998e5d8df2475d195bea8a6ad3e5729)))))))))
(br 149
(br 146
(br 129
(k 7 13 0x23e969e99b2919e61cbc55e53352927c9b2334879fe8f3f4d5948c3296765756950d552af3d3665e14f47a5ecf365294f47b9ac145face3fccf365354a59b1927a97c8426aa6cbc95336a2276a6b55353e67a52551335832773d52e5323)
(br 135
(br 89 (k 6 9 0x126a6a6a8f294ad135a592a4a67a4e5793652982a42d50bb56ca6216aea18934795ac911a6194a4aa42df) (br 74 (k 6 15 0x214c95a94a4e9aa931266322c8316936529465aa42919384d947abc9b37c9a8dfa9b06199353988f37cd991935a1a9c14c77294a76a8d54d5bebb) (k 6 11 0x53d2d2f414cd15324d235d94e7712314f5356c8d986538a633cfe7a30c8f82891d9cdf26c61b3c619375356e5e8b22b21)))
(br 127
(k 6 14 0x24e9fa5f5b1ab514844789faccc12b4a129caf6aa5266897a67495a47eae529638b95a48923e430512a26a94a555e619f31b)
(br 126
(k 7 15 0x6999a8b9666392f60d4b4f4cd29d0245cb361869cbd8352cbf8a8cd206372922e90a8ea50a72e4ad28e998daa530da68b9664084dd415b6529ea8e93166699262e4bfa3a958f0508f4994e60972598af61882a2b474cd4af925e526769496652c41926619a72f8ba42484d32fe36c9)
(br 138 (k 6 12 0x9d2353d26cbaa7aa72ccb50e157cbc97a7691861df493a68b5274a564a3c648a7429ec5fc6c29592ad) (br 140 (k 3 4 0x25f5b4cd21) (br 130 (br 86 (k 5 12 0x17d24c4e4893e54a3191a6a90249d6d3313352df347) (br 106 (k 6 9 0x1a14e67a94894b1c81a3abc459294aa2ea713f4090e4989e14d435789347acc27902bea76a389557a5ebb) (br 96 (br 148 (k 3 5 0x31e7e8ddb4cd) (k 6 15 0x3e5694e46057f4fd2f49d2631aa6294a7699675b13d679025299b8312640a5e2a659dfc9cb3cbf4beb7790f94e66aa6ccc2bcbb29cb35c88d53dbd0dae134df347)) (k 6 12 0x12643916619362d53953b3c52afcaf0952cd4a49902116c318c4d94ed30c75291ab320493a5e93ad9355053b4be7a55d2f46e521bcc7294930cfb4a72a4cd49bca6668f)))) (k 4 7 0xa5d6c1777da5adb2921d2f))))))))
(br 126 (br 124 (k 4 6 0x91a9cc32fc485865392f8ba66d3) (k 7 15 0x129499fe91e543fd23589145f99a545150cda8a8a336d3294cd637d1951f4cd2eb45588f643974162cd37e5275069ac46f9a72f94a0417253df4932a25cc8d621a64999b29544eb4d1164a8ada434d698add358e30ca78aa66a522e6f94ec68a7c18df3caf24392356ece2ab5137ca8c5e5e9093756d4929e2a4bc9394a66d5)) (k 7 14 0x1bf5b545fe43ccd94d14545fe2b6a8bfe8a94b548da1e9ccd4536a32d28a66a6b171be6a95b154cc66a869da464a45d559a7cd44e66b33608acd6d51485336ac0c8a8c31ee6a998a691a29ca545d9b45555330cd99cd5829795af9)))
(br 152
(br 140 (br 156 (k 4 5 0x31c8140cfd242979fad5) (br 135 (k 5 10 0x6ad3c45cc340e9e9fa36ada9c255032a66aa68cf7c9216ad0c29f3545d216a9beb3) (br 86 (k 4 6 0x33606e12a46194e7e8893859af922ed5) (br 72 (k 4 6 0x26a969d4fd1fa96a048d) (br 93 (k 5 15 0x129204a79fe9da6ed516654b04b74cd2f48c6fc5d15183033f429d6ef9) (k 6 11 0x1031034d9734f22ea71f2bf13548517859f23f60645d1540cfd3e6aa40d1b4bcdf3fcfd3e71a4851731cf93fd03bfa0c4d97e40c37d665fd550667)))))) (br 135 (k 6 12 0x10313f90a2e81ac240e9e56a9c819bea7a6c4d8cf326075b0326caa3cd52a326074314db9afea7921a1a06256b6b3) (k 7 15 0x4d431d024aa429a8bb292b4912ad25abece4cf81c141163f92e63ab4b72ee0af925e9da8ea0a52fd14d14e5faec5998f47206ad82bfc64a732315a648225aabb292ad165526a339829392b6c92ec97ab5f3171fe7ec6c54c4ad9d2f485fe8da2f15)))
(br 155
(br 140 (br 124 (k 4 6 0x45d434bd1b24a999258b9c24f4c35359aad) (br 127 (k 6 9 0xb737c6f84ab7d2f41d8cb1dfc3549db7cfd908d5304bf81853b54c12fd5229f573f4df59aec494c3819639f952ad) (k 7 15 0x1170cec695a5baec56dc48bdfc45e5a9aa451b16e638cd8bce4a184f5593daaed5136b75d8c6b2b35094a9a52a5acd486e32558d222c4a496270b3452afd5a4f5212fe73030a956a371512222e8dac59148c69176b2246d331d4a45d0346daa3554d29aa55d9212fd3d3554d4be7218e59a06b11d55afd))) (br 127 (k 5 7 0xb94d5292533f282aa972c4c8448976569696a9930317e326424aa5215e6996ac9385f315) (br 138 (k 4 7 0xc94a421592568c92b646274d393a36f9) (br 141 (k 4 8 0x61a8699a72a395b052424aa2efd) (br 163 (k 0 0 0x0) (k 7 15 0x12f27b3b3646495a0f74b59d213343dcbe07174cc1aa97aec66ab4c94e6072349c294f9325298b9654f53390a4efd0ad6e5122c2b9de7322c8d25c9f26c951596724a4d5121489075506fb78b73567e5797ebb112cc8b27cab4bbce6061769cd94932954d54e662065faec7cab65e244f909155ea6a0ce49f98e7cab64f05))))))
(br 158
(br 140
(br 156 (k 4 7 0x28653cbf819432dd6663c2d2f) (br 135 (k 6 11 0x25f25574c337c2ae9e5b9866fa3c679be9b06fd3d1b50e4253d1b40c5369eaf9fe5955fb1d0e6a948ad7ca9ca6ab653916bc9294d64a2869dcd5296f9354a5b2b3) (br 93 (k 6 14 0x4d69e5baceafd0c14f37b555d2dcdf2b6870b1aa56840b54b737cad859f33f1665f9be354ada1a4a8a9f27eccc40c6a9bea756cb39f97eff17e61cbc3e8d51ecdf538f9634a2c2e8723) (br 86 (k 5 8 0x206b12a4a9a7e54891c95338194ed512381b843fd233eab21872740d337089b29d9af9) (br 65 (k 7 15 0x2369dbfd3348cb3aba45a7e90c2c6a9fa91a770324699be49fa367fa2a819fa7cd547f9f291a0640cf9aaedc819fa7c92346d2f454c13f5033e6c7a90d54953648d1b5390b59e6c819fa7c921166ff40cfd3e6c78d2065567e48d3b9098e4bd2349d257cdfc555fa27ea74cd2f6a89491b3f4bd154cd2349cfd6fa4b71) (k 3 5 0xa940cff3f4f9))))))
(br 141 (k 3 3 0x43cc91fb21) (br 135 (br 144 (k 4 11 0x5bd4c5bb166facc8329d7f59c8f40ca6a8343) (br 129 (k 4 6 0x414ff48ca1cd459b54adaa691a5f29) (k 6 15 0x54c5b6d3430a1ada5cd4f3237cda56f824a52a50ca1aeea7d4ef619353b886c9729c99353b3929596ba37e921bf4b2a74f0a730d1f7350e6ab3))) (k 6 14 0x14353e06a5a7617eb3a86bb99903978f99389fc9d2fa3a73053252115737cb75991e192a3be4ff31d219389098ea9bfe6617ef997829ce1a7be64715))))
(br 161
(br 140 (k 8 15 0xb34853346c5766a968830f629d6e60aec9aa452a162df46cd52b5521aa33aec912b5660bb2b5394d97edf4cd8f0b18e548c7b1859d8f1abf9592ccc7aa8ce3a94f0b2a94d563a7f2530ca929d5aff053c9d574cd859b2954bd659a8aea54b15992f1bf0b33d7990c3c6a9fa4a86ac2cd956cfa94935485392b4fd4a54e1919aafcff4a54d252cd29b6735521928cd485671aa7ed64aaca667031214ecaccccff4beaa33499c955a4cd2f5da1ef9) (k 7 14 0x64b3c97ccd7917ea7a424a89cace7e7c8912eca4ab448b545da72d914a23c7b355229cb3e06129488f70397c14a3894a454727ead598ad35606ff1b2a4a9ea38b2c154d11e4dcbcb2a9e9ccd60611e14a61d4d356f93f6ac1444a9e4da545060a9ad2d6613aba99f6f14d59d1e430f48c87856c144dafdf243e431b))
(br 164
(br 140
(br 95 (k 5 7 0x46c9ac2d1549c9fa5e93be49c8f95696f0323699a52fd) (br 89 (k 6 10 0x3f55d4b4a691556aba96ac458a1c93a9f5921687c8499a7e7ca6a8a8c18593b7fa1f67122b197656a1e9c93943d635b) (br 83 (br 173 (k 3 6 0x13f46d2d4d4a7ccd39) (br 185 (k 4 6 0x6fccd454e53f27e99a734f) (br 191 (k 2 3 0x1394b529) (k 7 15 0x242bb0d537d064dd8cad4e46fc3c3f7524fd234cd0ba78f945d03358c14e51b2b4fd354df418fd2dcdf4dd9c9f9754846fa6e9e53ccd48507c7266af88126a8b1fa953e4c24cd35b499e5ceec8dabea9a4648e7e4fd23358df4d8bb58cad4e50f1fa6fa6e9faf2669c9aa7ea364e56e6f8b75c49125aad4e50fa7e8c37e167e9f2948ad4e6462174f4cd538ba3653d1b4a61f97)))) (k 7 15 0x97c5c9799b2525e58b7c858b13352f4957356a72878b7a16ad2ed391bf0f4d90325ebb48d0b33c6390b9c8cd4952f56a1e8f29885ab53943cbb2f881a4aad20666a5e7ece481aed0f358ad4e4bb43cee1fe9799ed525e93a06fd37c2a4c756ac63f67287a3d074f))))
(br 95 (k 5 10 0x555392ecad2de07055147ea671508330c737ca431b) (br 89 (br 135 (k 4 6 0x2dcad26ab8a9a94b7c0fb4b4795ac9) (br 147 (k 1 1 0x14b) (k 6 15 0x5ac3fa7aaec7adebf8a5c152125487478de31e9ac15bf1716b2e4c340e0a90cfd474cc2ed7f51c5bcfe0a53cad4ce2aff))) (k 7 14 0x46cb9aa6505f3174550f24f0322a4555a9c9925cd5b879173fd0f48c5d98e55c0d3622aad4e4c943c87a4631e069b358d33fd232dd0f37c4555a64a7287a3cee4e50f324ad22e97a4e81a46879be9b41d3ca5a42a3a7e99a4645e368a9fa7f96554cff48d4d4d529818957c87ec5c7fa9a94a6b033e6b6a7))))
(br 167
(br 146
(br 95
(k 5 10 0x48672349b27cc14fd46463a668293530e32ff1359d9f2a8a66939392b60a554854e4bb9099303)
(br 89
(k 7 15 0x10f1197fa7e3fdfa3f62e27693d9533819654554787c84a3a7e87a0699d9c12b174a55d87a428a9fa9fa7693a661929cc5d3b81d2c25371489274ed2915da8c5e724e5893e55a1bf274ee8e165a9ab6df2529fb561f05)
(br 83
(k 6 15 0x419a7170a9b0641c861e8b46445d8387a55153f48ba328ac8d333fc8ba66a3a46f91b22453948d9f03)
(br 65 (k 5 9 0x21f2122c82c5cf91564b95f0331c81a0a66ab44162e979fe87a4656e069b) (br 163 (k 0 0 0x0) (br 59 (k 5 10 0x10345c294b581a2e9122ead22f3922e9ab250f12f49d17a9a966990f918bb2ae069b) (br 53 (k 6 13 0x3fc8ba468ca2a7e9fe912aa671f2ad4e4c943c45cb7a9a9654d4b978c6399537f85ba2e56d4e1e918af31e069b) (br 47 (k 4 8 0x9115d5b22f392b4c943cad90f40d7648d9e9b) (br 41 (k 5 9 0x3e4c745c67c0c20b2f3fd0fa98b7dad5b3fda69195b2ee069b) (br 35 (k 6 13 0x4651720691173aa92c45ee6672de67dfd3922ead3250f0919999e33afe5699287e2c64a1f5b24e87a2e6990f91a069b) (k 7 15 0x2e7033fd171fe81afe912073922ec92070f4648198e8b8aead103998aa9128cc0d2745ccebf99256a1f8b2069c99287d6c416a6938bb56d7387a2e31c4fdaa56aee062ecb731e466999e9b12264a1e15f0318657957171198e1ccc7b9831e5e69ae6ff48c8ba470f18e5dc0d362f)))))))))))
(br 83 (k 6 15 0x45d214e5294cc1bf359fa8a569172ce7294935355452b64655e670b217150ad91be44cd829c8cf7ec0c9aa5296bfc24258b54df304cd9a94d5f5455753533672334d537e530f) (k 7 14 0xcf42cbb27287887a3d9a4e7064b535ba8bbac9173fe5f5b0cd4beb67720654ae47e9033f52237cb75da1e950ba42d033fdaa3d90a569be255672167eab68b2a42aacf7e98385c5cf9272266d52b5564b88b14c7d57c0c568cf4a5fa8a9f2c747a0c24e6721699a3cb95896b23cdf2e6424e50f273832e559ad8c137c9158c6faed0f4aacc4ce16979f2304fd818c342dfebf)))
(br 173
(br 140 (k 7 13 0x1398dd746694d4d50f97c9494a4aa690f97a6b1726adf13b55d274ce0630dfe37e16bf092cfe068a9fa7f93f53535858aacd4ad4b6363f470c0d1b99a1e9ca9c569761be911033e64e3e666ad4e50f588c13f4df1fa9158cbb43d2a37d7eb3) (k 7 15 0x43d1752ee70320ab3be48ba067cd84ad07cc164e8d85c95b053e49adcc838b8ad18c8f20e1e14f1743c82a2f2781a6c8ba4e7ca6a99a061be4e4bfb0e7f2717656c5c49d7f4ed225d95aff51c81a7f0f82a2a27e99a2a879feadb390f52d67296b3a2487a6d2ab30b315a9cbe4c7829fa31d057f89fb3e061929cbe636bf))
(br 95 (br 146 (br 179 (k 4 9 0x1154155151c3653982a32a69f264c0c7e9f31b) (k 6 15 0x1392ecad9f8cf4e4912b42ad66c1aa74768c4eee6a3e5e4e24f0399a5f050cd31d2982bfc7fa5e93c647caba63a42a59fa97a671513951df29fa6b1b)) (k 4 7 0x46d2f3f4f93fc46eba619bf7f2167fa66a7)) (br 170 (br 89 (k 6 15 0x5b9be7ea547eae4a7096a8b4b54d3f8ba76a3a6651d337f856c1519455033f57552e4e54d1929a4fc8382a537340e1e40d1728ebaa9727129b9a070fc590f3fd4720aa3a42a5dceff25) (k 5 8 0x3e5171f30326aa8a8a9f8e145cfd4950399a7319)) (br 179 (br 146 (k 6 14 0x46d3f52c87a5533465153f4ff48c7fbe469aa68da461dc953f6971713f4b69a7cc0c4567615f175fe96272f9416a62729dc15156fa7e514a0a6aa2d2d5740d3f87882ced0f7f90fa3a66b3) (k 6 15 0x13f4ccdf17687a5487ae415a6fc2e5a7e9f2abaa68d90b3f51b45e662c74d456463e66a1bf35879214fd0346d0f4d672a7)) (k 6 15 0x42e728795ab127e99c848ba4f5928e49d3351d3f27f1743d0390887c850e2a2b791f271ff3f0ad7fccca9a771740d0f8285466a9ca7ea2c3d153f4f94ec87a8f274cc99c0e9725))))))))))))))
(br 137
(br 92
(br 130
(br 108 (k 6 10 0x4b48197b2f25a2cd039ca8aaa97d9ec443851e3894642c942bcd357d276d952504a34cd7b1b133494a76d9660de9143d7a2732529e06b7) (br 133 (k 6 12 0x164bd09f2bd8e5f9a67099aad28c99a5a98ace31e92b72e298acea989f167398bb04167332732d6d9c343) (br 158 (k 5 10 0x4aca713a2dcab275a62d5825e89f2acaf49b6c539a65fb8425eb723d2738562c7) (br 88 (k 4 8 0x7cb4c51d325195abd14f4bcd349e66c7384bf) (k 7 15 0xdb24e95b1ce117a4952b57c8d92b96ccc9b6698213951c912b666db4ac77256b345ca96984cd5aaea5ac12fdc2a702fdb7414b449c56d0db7250479f281a5e59adca5a19525ed245bd2747abe4969e3fa5ed3999c29d)))))
(br 146
(br 108 (k 4 10 0x15adb3a96e529564ae2f1143c56a1ee1) (br 143 (k 6 15 0x27c932aca726db6699c21fd8ead06d2adb663a2eaead42751b45d926098e70be4445b6a493e599927cc250f0c745e22cd) (k 6 13 0x34ccd0609bead34d3a14f11504c966cf427ca52d4ad1272b2ae22709f23368e13b114bcf9a686695a95a8f113e54f33)))
(br 150 (br 102 (k 5 11 0x1333917eb72b4c10a29655d485b62652a958b142d8e8bc445566629e7b03) (br 82 (k 5 10 0x18e4ac2d0940c8f94e14e5fb7c538ea1ad1fb29b2ad264b785a06bd) (br 78 (k 5 10 0x58b6c9f4442c5b6852552b42464c0c37c992de1681a36bd) (br 74 (k 5 12 0x4193e64af4b1565be5f565a19830b40c859b311) (br 70 (k 4 7 0x989655d0c913e57adc9985a06bd) (k 7 15 0xdb2657a70a2281ab4649c21762231d1740ecaa6841932589230b5ed542ca9e994d95edd4195655654d5047144449b2449a3e58a655a1ad1427ca4b1e1684a06136ad1e4a727c915e9d4122bd3a8ca16785af5932174d4bd11aa9f42c5b695a066382b47234cdb30a7a22e69a8c912aceb0b2c4a740d7a85)))))) (k 7 15 0xa4a46b0c45212173104ccb1c2a1711bc90b98a32852628590b9ca33555d47c890a564ce0663e150a09f53c45314e6ca3e4c9aa9333252a2aa4ac8437e430b40c6998e64c24f95e91910331e868f92a3ec44849f2bd56cf4849f23246dacea98a7a4a068bc4422e63ce62319111538a3c4562f9143b191f69c859a053d253d8884ac4632cd56d14a513d42e2264888c2e9a47df2b5))))
(br 145
(k 0 0 0x0)
(br 86
(br 95
(br 102 (k 5 10 0x6c91929c7d9ea9af94144666653845adcc96cc0d0b0c92ae16c7) (br 146 (k 6 11 0x7cc9c7f3845a96e47cb7649be8ca746f9b6a72ba9584c90e55c9c7f132b716e97a8ee17c8994bd41151abc745bb2606d91f315) (br 130 (k 5 8 0x2f4b316a22c3ead54e5853d4e89d60b6c8592d1f32742d62c71bee1) (br 138 (k 5 9 0xfe54912c73244bd1b6c884ac4b563992f91b615f6d98f275bd3353dbf0b) (br 142 (k 5 8 0x256db384c931c1d45bad5b29ebe44ad394bdb23f94f031314f4b8cdd476d98f0b) (br 90 (k 0 0 0x0) (k 6 15 0x3e50b10b09071465276d9824cd2b649c26386f992bd1b26fd749f286bd91f54da75ec9faf8df5064e50e6edb286939339bb1e16266db978c732612326072d)))))))
(br 78 (k 5 9 0x81a049927cab1be4591e87adc8a8d5474851b3258892b45cb182b4c7095640a0a929a66f962c1) (br 73 (k 6 14 0x47c8ec2d150a4a07275a9092bd5245b54b10af354913389fab91e58b6c47b840cec95791e87b64df152459aab710abaaaa3252a2163a5aa4a82896a4a1799c2b13c8f47dc24cdbec1) (br 108 (k 6 13 0x27a21ce151cb72664a8e8af15f0b968f98ab2440d0e4753d4559255ad443cdf8ea7a7ca2a96af42bdaaab96e2bd2b45e22d3) (br 88 (k 7 13 0xc934e22858a32f4c1384db4f885b1cb712aaab04db3851e4e5438f9bf2d045add0b0fd6f37d8e7097a69c145343f5bd1f639b65e89f4ada66fc5423d6f0fc93c7d8e5e9be17d4315cb731c8b698d346546d5) (k 7 15 0x14351d4192a73114c5094f51d1929e9526d9c2f94b4424b545d5eb7a9e444d54f5a750ca38f8c14f88bb24c12d5051a62dd1ed54484c94aaf53c6a8ce2f98e4bc7c9f1825a9aa8930c2d2b29e5b93e20a438b555a32d53251315))))))
(br 83
(br 95 (k 7 13 0x2a48894747d3d7c8a346c3a93eb75e826d3f1112cbd29656267574de06cd2bc968f92f5038e8cd2f506254a92152295b642653a8a92a4949b2150b136b75a8b7214995e962db0b52c5b620c954757a23b0b90a56df) (br 94 (k 4 8 0x8496e7091d2de16d537c95b6c70aa24a96ed9) (k 7 15 0x465218789d4f925284b129285a2e6da0c8f92c8b8e690c7442a7c47cada6d523a5491511f41a3a4fb552b699bee111512b92a7a4ac1492a331169b6495a1e4fad46993a2564ec15c229b3954c88a0a9f2330f4746fa1ea3cac88c5daa2564fb850b37d6ac1)))
(br 80
(br 95 (k 7 13 0x4753d4146da230b2742dc996daf5152226dac48596a2af1d4ad3a52b043a8ce4552548a56df0df8aa1637cbd58912e127a3e83ac144c5f295c750342d6a4554520b254f4b54a895c1492c753ad903fce5113061640d216c93acd) (k 7 15 0x37d334549342c47d261bed544b1c2dd6f0fcdf47ca54558eb111d6a82ca06d544845b55261aa9328dc224dbe24a814ead42749f5ab6c8e8b21ea1e818df5b906d90af47c5f6aa2a5b9124e82751d6a96f0b6c84fb5562d310f6a8d531cdf4996a8f844b549f18f058585f234b734cdf4eb046096e4f85bb54a330484b7d3a354df8a8a337d62bd))
(br 77
(br 95
(br 140 (k 3 4 0x1b285b34a5) (br 146 (k 5 10 0x36cc75a9c209dabc0cc766ca466c7c7f11d4e9324a855c0d2b6691d4ad6ad91b315) (br 152 (k 5 8 0x85b348595270c14bd454669be7f0c92acb742d9a96a2ad9) (br 74 (br 164 (k 2 3 0xb737d11) (br 176 (k 3 4 0x16f47d0b1be5aa133d) (br 182 (k 3 4 0x95b7c58add1b) (k 7 15 0x5b90a888b7265112cd549ea969ba16a1899444b2599118fa242d5b28aa1642cfa59a3e710aba4e97d6d83212571fd0baa884a1458a65112c8df59ea466a3a23642a225913a719ee745b90a889574bd1b446ab851be5ba36888b746c82c467b79)))) (k 4 5 0x2170547d151624756a6697b3d)))))
(k 6 14 0x19d12b547498a528acac9f11f262a7a929ec2d03425aa254891273d23ad942d155a8475b32552b246ca3e8a91128d62474914eb4c6f9aa52a0a4162a5bc6b17c6ac7e16c706ab651f45662bd))
(br 74
(br 95 (k 7 11 0x7cb34a54145a97b1517a6096e2f4b56fa230b0c75e9526099a7f05bad5b637d7a8c9522171d2f592193034acbd42cf966a742569d0da96a660a37d7a13292a8cab668bd21d6ad9119526126fac2858e12dcdf829055a97ab1) (br 140 (k 4 11 0x11d4eaa68b9624450f4c65285b54a5454d9) (br 146 (k 5 11 0xdf0d331ce1324b544ca4354d344c7d150b74adaa6996a9d1a6d9) (br 152 (k 4 8 0x890894f52b6a96a93454d9) (br 158 (k 6 10 0x20ac117a60916b716a589926cc441f50f21e61a7a3a2dc8f458afa9e8f9b3114150b99b5427d0f82a3adf) (k 6 15 0x1334dd2b90a5a848a791295d5652d5035a8ea4ac2b1364936a8ca95d14b52d636622a4912b0a570513344945545474cec295c746fa5715))))))
(br 71
(k 7 14 0xd54550506f916c1364b12a5aa1f4d934d3a354df364c73256b3d0df448aeb13296aa0a19269c7d4a8a8d3324b56c8475aad320a51b04b54ec944542dcab44c2daa20a894f51f4549ec2d6a22e90a56d5309b3311a66384ea16d560c6482a2a30464a2a9d23ab53367a16a66c7c27d21669be6496a9d10e4296a6499ad94564a1b2b53246cb366213a6cb3632bf)
(br 68
(br 95 (br 102 (k 4 10 0xf94e93e5aca5332944c96ad947d0b) (br 90 (k 4 9 0x81a643da2242a4a4cb6cc115295b7cc7) (br 82 (k 1 1 0x11d) (br 88 (k 0 0 0x0) (k 5 15 0x1833d4c4e11b21033e63a95b651f92a928ca5a6f9528a9929d))))) (k 7 15 0x699b25bc944a4b14f86fa3ec1294b12a622464a3aa60fac194c96124f48d5751d8789ec7e16d50a5929bf15040d3e8e91987addaa47447daa32cb48f9be69c95829d20688a12354df4f63a2faa498f4318ea89268d27b2792884b54a337e2ab5095cf5255242a69298addaa7089eb044c92e54922b7295b62a4996c89f2de6f2bda705))
(br 140 (k 6 10 0x12942d1d10b6a952445b213ed558b4c58b1c22f334a46525287ac50b6aa4ac1081a427ca74d9669628a94abf) (br 146 (k 6 11 0xb536c6a8cec92dcc116a4888fb4cb752b648e8fa295a61832750cd323ab76aa74529164c946294cd37cc94e85563a8fa74c913257946b5335b23662a192668aa388fe9d454fabf) (br 62 (k 6 15 0xc11aa6fb649309f2a56234cb1324a96c92625245a1ed537c96b053b3d0a34a46137cc185a2a214b551515335b222a9d2d42c4d96f90abd334ab10b335153657a6096a429564ea8c9f9e94abf) (k 5 8 0xd51aad911a9306f9330b3657a13299b649098263c2d9a3656abf)))))))))))))
(br 95
(br 146
(br 143
(br 132 (k 6 8 0x11d4a46d98e64d0c2768eb6e8650d334542468699a958e7f11d52a2a948db28d6a9b1152d4cf7c895454b55998ee1) (br 126 (k 6 11 0x4fa5259b24cd286c713328d5b9aa861c2cf37cc97c9662246b52cb7ab6a5a4f4363c74147474a59e66927485931b28f15) (br 127 (k 6 11 0x2ec4493a53976b51764cd434eb243e4649665ab6e4ead04314c732ccbb6db0460b842254a509725a982568ad5db1c28e6aa198ecd) (br 141 (k 2 2 0x49ce1) (br 136 (k 7 15 0x15d3e5353064cb24a1142c119e63a8e474e21763aa1c9927d3650d339a94726b1d9389f31d1d70ad44ec542cd925a9824859e4758e70a94a49460e26496adb304d952464982f90c655b1e861d4999668ab6cc73664e266c7364fe70ab42566a51cbb90864a8e8e8d7434cd8ecd) (k 3 4 0x1925ac9ce1))))))
(br 108 (k 5 15 0x2569da7e3ec0d2f49e3a9d09d8ea84b9222951434ad334bc95889c2ad46d15) (br 138 (k 0 0 0x0) (k 7 15 0x4c9f297a4ecf424ff06f6798e5cbf43f57611e4453560c0c81a5f093f59e6198ea50b0aedb663ab433d3d8eaa6474bb4f66a2de5267494a7b4359d4f09594cac8e95a4f97663cce2231e5e4f427d9f1193a3615d8192a4fa929a98f294f5fe19f1d174a57eb341762ee532b3fd9ae1))))
(br 140
(br 138 (br 108 (k 1 1 0xad) (br 88 (k 5 15 0x2b4a726e7eccd09095a769ba4ef94256639a1699b7c48a4e7ea123f4ad6db0c6f9fac7384cf) (k 0 0 0x0))) (br 126 (br 111 (k 4 7 0x555453e888cac91429114aac4ad) (k 7 15 0xb12654527c81a5481a927ca75210fab29314aa8aa92944a94ab9099a4e5dc74ff1434cd2a42a8b29819514cd1f28b299584c98256a22751158506953932a7a5495a4f450998f986a57c8acc7d3d4ce42cd0952957627a29e52754cc95a67450a2cad03ae93d2a8a74ce3695095458f248976ad25e99a528529562db0991ac50d327f1f63e2b31f5369e53e7a16295334859484a94a991f576c7)) (br 102 (k 8 15 0x52cd51d4acac95bfc26a8ecac8ec7d4549e665192b7fa7c9ec8454d434a53226637aee22c711146d06a98c627d6b53c4fccc4aa2e6a1d4e12949590852ab5112733363c2c255325282ac7d29eae2747da6a527510a4aa64a5608a1c749158423d349f5b91d12c1d599859b25d266a5568b930a85256655758ea54a52bb4518b9591d4ae873588c0c13eaadac5d14ea69769ebfd113a88a23e94a2d4f1465ba9cc39a856a5698a36a716f4f1fe5ba22994a93749d2ba284454e4c9471f30d4af9) (k 7 15 0x7cd749912b88a1733424595f284a16df1354ce567f899a4f11534a350e06d91034aca927d096798ea53845891d6c9c237c8fbe5113646d93e639c31d4a8c7304c337cd93846c9c31db291d3850a132c7474c33854a10a5dac488b1cc130c7ca12df384d91c299a16444e16cc76aa37c859b355162851c2a5a6888a554918e959c22a5b31da28b12bcc156484b1cf930c84b7cd93846f8a2c45b270c767aad))))
(br 126
(br 111 (k 6 14 0x418a631946b1d1c99cbc64cd45584c956b932506298c6a58b5518a9999671127e147395745ccd5314a57a50d932877390856a8f43254535cd8f0b17a17a4b2949bb255a0ca56af6631d) (br 100 (k 6 12 0x26aaaa8aa927cb6a6e9d06690aa32c4b345a663ea24990a32cc714588ad256d1475b1c44da7854c45592f51d4be663356d4dd32ad143a79464452127ca34c87fa7e66b9) (br 99 (k 6 11 0xb91668b14a5ea2a88d3c224bb2f4b1a1943298c6224b1b18a559ad4c1ac6598cd1f4a5568632cd422226320d72565632ce6299) (k 8 15 0x2673550ca18b539cac29ac6a1cfcf91325aacc474a52652a20c8b25299484a59585ca24bb23639a9d3e21ca514ac989ba18a639946a723abb286519fdf2172a712950a925c9fc755eb35152747c947146a1a671b5744d6ba50d15a38a350e362b33551515b9a67554a87092958cd45c66aa493e5daa5213e67a58c8316a4ca425497a60a8c7ce0d339889f935484a94fd39a1b06525212a53999c442468699c6d72cf))))
(br 138 (k 7 11 0x133292384c97f9f31b1b264a8c6da661526498ef936e5e84ab4708b0d242f6c33d284ad2924d6c256e2470a6b2f0ad419431b7cb7c9789d2d47da486f90a44ac4e112a3a90ac914ea496651ad67a38542146c92d4c715293b655b11) (br 132 (k 6 10 0x50c7cb849e89928d1b4a8cf36d0a52851cf68abd2d4304e12d6aa5e89f9f24eb2444b1d5a2225ea869ccfc4452f5a97adb15a5ebe67b1d) (br 136 (k 7 14 0x85b1d2111e8da5e298c6998c73e68627d473d172c6aba4a48936431a8651ae5499e8c92d495a5411e7d1e53e538ea67956b966cd419295384d9aa814f511f2892752b555a99a2755b29ca18fa3896a2d52a53947550f964899639b270db55a1595e6663e9be2a5792256a950f936e861f8a62b4f66fb8e51a9c6696b91296baaa29cdb67b1d) (br 124 (k 5 8 0x24ead2631d053d0d273865acd2928ea63352733d) (br 141 (k 6 11 0x3fc4aa9244cd428e1656cc44d53f85b3450ca38590b2659a52c8428d7a15d4d546bd484db1b743858bd528db4ad5b2d) (k 7 15 0x990d95e96a66a8cad0c7474a72d4cd56866ae51d4c9469aa5343098b6cc78e89f66b048e8a19b264af4a52d490a6a4d686b3b3546166b19462668653cb4b518e60c7b58c9e94f439facf1d3355a286ad146b526aa1b358210a4c92b2d4a4488bacd6c69cae73128e339929ccf4a10c7286db96ab45e91294a7428e5aa52d426b6341ae62c29a9dd3da193551c75bf0b)))))))))
(br 126 (k 8 15 0x2233347c29cb742ac459a664cd4e2b28892b52956b312b45d6252a563e9eb4c265f258a9a47e8a3287cc7d614452a92aec29df288a9a2b5a6c130c554b38b9322955561859a647d2569b9671730c2cd323ea2f6f495655d85db0d259e8a2921576cab1444f90a445d12b2962992ca45d4a7c9845d8b2a2442ac5322c48930d3c7c9f63ec7176589514f4889631f63b7c1223ebe5655349ec444a98eb1aa8589f263c7cce4694a0a999926b9c7d2340d76123479374f22e2967691c7d3e24297a954549672cf) (br 84 (k 0 0 0x0) (br 82 (k 5 10 0x424699b26d212953e463a66709a65393a40db240d0967c94275656c99e4be6735) (br 102 (br 146 (k 6 11 0x4f4bb43cff1761ac5d1f48f50db245c67a7c954e8512367b1105d9b3512753d889ff4d0cf286bb2544fa762299) (k 8 15 0x2aabaa1e81ac54513d4aadaba93333cacc7cb8d453daa858aa29ed56ba304b7a2be4678fad2a660eb7553853a873349c8bce431e924ac7e8a1f49511f9fb1aada7a0db632ee669cd16ba255755165b1129295856a64a74f5f2614c745cd9428a7a2e63a430b2bb113e68a216ada64c745cff3e6ab4d1628fa7a26d5b4dc8f47ccf146609f43e94e9e25f4f3095b42c28e9e4451e3050b30c7d3726ed628695c44b73049ea3e67be447e223d91e24d465bb6c1d4893e5823d95b3656e9f5388dc7d2b50d2f2dca18bb8fa57110cf95a225bc0c53c2e662569993f8fc450f42e2f35)) (k 6 15 0x15d1b6f91f2ac86a889c24c9112e8f9b2a9b552ca81a927c8f9ba9d4619a6638da8521281899889f2952134507cacadb37ce15d93a266a2426662568b93e4ac45b325))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, true), (94, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 95 = 1 := hmem (95, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, false), (131, true), (104, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, false), (131, false), (134, false), (104, false), (101, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4.main
