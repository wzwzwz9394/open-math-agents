import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H4` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4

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
    ClosedState 116 238 (0x8000480000000000000000000000000000, 0x1204300000000000000000000000000000) ∧
    ClosedState 116 238 (0x40480000000000000000000000000000, 0x9204301200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 137
(br 96
(br 130
(br 148 (br 131 (k 4 7 0xa110e48972db3146192e5b95e51b74cd) (br 146 (k 4 5 0x36cd3296c315669a44cdadecd) (br 186 (k 4 11 0x155172234ad2157959ca1689ca30ca1669a761) (k 7 15 0x296a7a8d7b0a168a6ab725aa89ca8f08923ca1376f262945b688f3167aaad5c5be76b3aa6a7a5618b9760d6f29cd328eafa7167285a2b89ca9a862942d166450aa4bd396af9d28aaaada2de2ea9f471cad1a573b4d52db0e4cb7aa2968a8aa56f4b6af8914655966545576d8b96698b7f)))) (k 6 15 0x24aab2f28104bd6579224a95590230d725156124e54ac2b96d8ab24eb96286dae4c366961515a7412349d))
(br 144
(br 98 (k 6 13 0x23647a5cd519a529229f12534543b6949a293d3452b0fe31a254f3e89752cbe2a497578b792f4f52aac3545e2084c9f4ca5792244acc9392266b4c5ac8f4394b5ad1b579476d9a6e3) (br 110 (k 6 12 0x1274555edb15e8a9528f8a951adcb59225ad1b5794f6db8c38d292dc8f508fe5a9155895e51b0c234a332947a7a7ab3) (k 8 15 0x5d515394729a4cd0d94385a2f98636cd266cf4911ca28c51a468f0e552e368928aa1a9a6aacc8daaee39e9f45d652a2a8616a6a9caba865a2ced150911a4a330ede4ba2a66cd49aaeb2928a3969b2bb0a848a851f16ce9ac4a62a5666aa2a849dc7ca5d9ec24d5592a4995a45a66aa4a8a95d86d61ac35a2452e52b5ab2af8d551676a39f48aa764eedaa159eae5153d4eca5a77358d91b29693aacd326a2a52755b0e86d10ababace95a9ea5a924f4a113d4b722449436915e59b2549a69492366aa8b41af84fd157b5254f2252d50c9392ea5d06b252c59b6cab19a9f1c6b0a24b0a8b4fa3844d2c64ab34349c64d1d4f3666b25)))
(br 124
(br 138 (k 5 12 0x2943bb08ae4e95694b4d5705794b6155db6ad334a0a566457d506c2d1) (br 158 (k 4 9 0x4d5853148519a5cdd43eb655129545) (br 160 (k 4 6 0x8510768adb4555454d45586be49d5735) (br 162 (k 5 7 0x52c689428509f2872353da23357216b79545695258b35) (k 7 15 0x2b4b934465296c52141a73a586da366aa24edb30cc95692215a3690b69544b22c2a4aab8124551328913895534cfa668ab2daac99b61157432a6a5aa31b6888d876b9904691f4af3358a0c293b6cc53357335)))))
(br 148
(br 79
(br 102 (k 5 12 0x50c6c244775c9126291e69942db1424794e7b0dba693a83172929124191ea3) (br 92 (k 5 10 0xc21ba4ed52bc9723ed10ab548ab93b6c23caf2ddaa2bdbaa312eb3) (k 7 15 0x394d5344dd2bc285b653946598a110aa5accc5578a129caf2cc6e2d16662956534a5a572541c50c6d0f451163f8a16d94e5594628d6620ca32cd5e4106e98b816a52720b2a24a9ea24dd344792a4a1aca8a4b166558d66286ed356146c6995e83906598cc59947512046999d0e551425595e2bd664cc436997c49c50a36af6d94e46d276996e519a41ad1f285a234e4aaa98a91)))
(br 167
(k 7 15 0x156239672515e539666d956b70aa96725a596dada8c698929edb695947a715f5dd73a5af66da562ceaa9ac29cf65b946b32929aa86c39326ab6e2450941aa89599ca392dfc599a629f4e5b89293ab338cce5185fc48b32aca3bfb54719a6bb8b338cd3ad8831dc972ddb6326bf9479b56d56516574d2aa599bb4ecd555af6ad8b325cb71dcab6dc1cbd9b65592b9d92b4ef4e51aef57)
(br 145
(k 6 13 0x15356d4b4acb8848d2e2a429679ad84619b64b96651dfc4f52d5ea6a72a9252535b0dd4539a659ac2d507f2bc9729cb338e9664ef66d8b338c5992edba9a57250876d9535994707)
(br 189 (k 7 13 0x2843d8b6af12257a5caface838b7dfd759d955abab623c1b29ea64963e2776165c8915253cf4ada5acc689ba52d27ba93354e4a2844e91e894288f2f4b32e4a92b5ca25a9da7add334e5aab0c5097a3f972555524cd5754d2752d5e20d2e52d4ee313b55d4255d5a5494e4cd1f55d66d3) (br 68 (br 98 (k 5 9 0x11f0ff4b3e94b47d72ab0fa5cb6cb710a729aa54accd3) (br 114 (k 4 7 0x615254f43595746cfa8fb4423d86cd166c9) (br 138 (k 5 10 0x355a26e95a7d292157415f52d689ba6b0dba495a6ea3ca594d274ce2454d26a846d9a6b3) (br 146 (k 6 11 0xa147d672ce978146c6e99b6f296a6b33330faac8d133696336de52e67750a12ce96b0ab28f8cda08a9cd557a6a7a52e6769) (br 106 (k 4 8 0xa13744c94e4f69654a4eb917296a44cd) (k 7 15 0x1614b53d3034d1a29e83250a4eb7b4db689e957325b54dc699aa49338384292ea499b33566c25265b352da9eac2a58a5d85072da669734d3a8299469755c6149d4b5348a2836d5353d2a8d12845eab50b75)))))) (k 7 13 0x2ceafadf336ad5749d532679b13daba66a9c6c69cac9e98a3756d4b45998b3dab8a4a7ba1293515060e2836d30ab6cd52d2b33d8d93d0aac55469a56441154a6ae4568aa91336c225c8faa6ab8f645acca738cd3236cda8f4e4f4c52da96a7b57141b6a6a96a7b1b2929ec1c62a7b4d2762ccd541db695e9fa65d))))))
(br 138 (k 6 15 0x4cd2d14554c96d86926acd45849aa3e91a4f791aa55aa5a2ac8a93455a48eaa36ccd34cd530a36d4b5ed664a28cab14b92a469ad4caba9b27a4d048d2c2a99354ad2d49556495aad9) (br 154 (k 7 12 0xb7aa671c9427479ac8551a4ba8d3593349da49612874996b44354acaae968d88fb2e71d7c38e9693aad235c6d2a894928c972d2b0b4a64a1462b352796d0412257902ab2f549448621576f54cd5a7a46524dd49e5ad9) (k 8 15 0x12ba6c94e52d5454f55f5655351d3b09da496135451e93255b53d918c59db4455a9eb0aa22ccd391859a0e6da5c619db64ba96a6a81353d6a94aa9615721aa6d94a4b99ab9b0854a4e66a94a299a6506d514a554b5485688a52d69247da71225c99a89169c2af38d5258a16359365490d1ac9926c8db47cd13670246d2b59d23dba5c23d1b1b2abd291b517028506aee5124f8649b3850e3b49b2d1526be324d95ea9b4b0a5284d1619b64b93e69946524228e243a9a892974f55c9c4f91257d71536d238d61a48e364b364b41)))))))
(br 108
(br 131 (k 7 14 0x54ade4292eb5a56c915e3dad695ae424ac95795a529625a8bc93aa75e8a129d729b15e2192e399721cd4b334b92f4cba5d36b722c4a5659982d85b3da9c39a32c9d1c69d93a7cce763546493a579ecd65bc934d916a5acc32e7322d6e3452e498a3ae4b725d252f566db) (br 106 (k 7 15 0xaf454b1294b52e48aadc4a942294892856e2bd725a926db0a13995e15f5b295724856a58aac91916448892b56ad313d39a96284ad5793d4b439d5d7f50d524650a4ec3d9772ee8f9deec5be77a71219d8e55a66a96e4d7f28f250a79d925a3d5d43698a127456942a51a44593a7d5b92d434aeab250c856a21b815754b12d4f519b0a86a92d572b3) (br 141 (k 6 10 0x11923a555514cd4b94aa75b2329eab219b2d52e824f642928cd8ea945685b96256cd5a28ea42324bd86be44eccb886ad926b74d9aedd) (k 7 15 0x10d1731d0599bb219da32a0aa68a85cced53968930933ad547c9948528ea7a97159486e94b6ad4f8a90a9eca52d14eadcee56276ada96b31214b4e657aae86b716652a2a52c5396e9b4aca0962db1414b62a2094aab5e850d476bd0a91885c988b2ac9bb79338aaccb169849abca734a37696b709b4289e3995e4bb1651d164a50d54e96b319326d6693b4d922f48515694adda215e9b17a94b6d9b25))))
(br 90
(br 124 (k 6 14 0x14b2ac6ea1a8fa8290a66a18dd50d0d476aeb728aa18cd28c859a8b0d7caba08d3334dd32642276d328c992dcb93751f2f4c986c6ca6a36a1992ad0cd9d8c5172a495ac93366aa097b07) (br 92 (k 3 5 0x107354992b50d) (k 7 15 0xb73556d5844b513492b50d156152c3314cd12ec950cab5b9590992a58a9721ac921abc942629b45367ab6a1ba110da6e4c6492a6292385142a537636598992a419254ace762cca13268293c3464cf4ac902488d25993b54b75ab21)))
(br 114
(k 8 14 0xaf2f4b130cb325a59c1c9691d48d599285c98aab83b44d546c30cb3a3a3a1725492555d42b33344eca159b24d16a84ec9b59926c92f4d13360e0aba9c1d694ee371915a448af6499a2cd728a8c92b424d664fa46b9388558da49a46b93252268815f23455864b98ad12ee26d4b59b264a314cd324204d15867aa2a675b0ab6b9aa629a664da6361aa8dae4c3334389728db245cd469b291192c44f4a14656691b24cd345aa62866986628d330cb364d34599aaa6cd64a29a52ac5193263721)
(br 105
(k 8 14 0x47455be4669672128268855545314b394aa4992c44ea6aa8a928cb269aad0995898a2f4ad1c6b18c8cd94969264ad25323145a3a46a0c55a2224a1a8e45a57232cd9325192589292c462992589472125719a6864a24b1464d14351dad8a92b464a3268af45355e51aee5eb34f64845e96256c654a324b12ac548a94750d42932c523268a8a62a1abd7cc6ca693223ea95999a2b525434918f622d672164859c86b213a434c54f441ab552b318a56a2491145549224eaea90a5ac933652284a926a9dac4c096248533549358a8a92052196acc56d2d5792a5895a5391259b2632d5)
(br 84
(br 87 (br 106 (br 140 (k 4 9 0x49adcb92cc40cb54116721454cd) (k 6 15 0x115122508489ed071b4dd285726890748d4b3758a285662859b292c4969a2c91566d8c5335157196721)) (k 6 14 0x36d4b61ca4dd35cc52e4c91929dc644cce6459864192611639b4556b715b4311d68885255553165286929505334ee327c8c9156689c6c590c6c8c9625c8a12c4f930d9a6e88b38cab688b33159307)) (k 7 13 0x14c479628fa4c8330ca30c5909a2226528ea3218b293451d12b19ad94a484c57cc6c12ab92dc51b0cc594962295158c992254a5514c57cc1c4854661d0c28cdb252a6a46935ca4246562284d72dd92d5))
(br 81
(k 8 14 0x5092ad513a719ba7cae44a52558d338a8a5a2822ac75b4ce5a10e421ab1524a9d22a6e94a91c85620c239a4f2d27572d108d9f54368af4689235ad16494ad53543a5892a862f21c7f55b0ca1a2a5249b92a0e8d9254b52724e99dad8b26693d6cada671b8c846d7261a446aa9a8dd048111b41c9d5c97a61a846195e8389b495075b9078db4652142af29c57ac74b12cc32dc5796e7b16e9b29ac2c6e42515292d75726a99b16a5c1c9aa434328a9aaaa8ea424cd218cc6df2cd)
(br 78 (k 7 13 0x90962b70f958a52345725eb6c1f4b9254975b942529b69338c47842a9c5899c5b8396ec3172a493551c356d68dab73319b3b49e3213256a0e6ab44a693256a0e49966b9948cd2dcb330e422528ca3a90a66b73445ec6c15b5d6197a66c1df22e4ad0a756c938d91e4d5254b4452f56e8395a9b2f6c999a2d8ad29e9693b0d92af) (br 75 (k 7 13 0x50ca4f91354ed338d8c5838d12c51992a44345418dac2314e33460e5069a92cb446c996491e5989dc6d8a36cab10cc524d6f211af152421ece327cd736e36214e226d1e36ce34c88da526b0d69523c479cc47ab62e47d56f2e1f31b163258fa6c4da667b2d6a7b7ecb8ae4da0c935b857b8c9f2dc58b6e0ecd) (br 102 (br 97 (k 4 8 0x324b10b62c52933a5a16c7b57c1d4311eb7) (br 113 (k 5 7 0x46d7258a7c46d075ca4258a9c688b96aa364a60eaf) (k 8 15 0xaf7c922649725096252c6c9f1625098b250c9484d15796214e7c92dadabca58d88c9627cabe0e9b1721b4f94555e2188d886575146511f44a0eb923d362bcd13d91b24235926344fa47a3eaaa6ce6325211ac991ec9e1ccd141adc1cc435bb5c2642dc1ca0b557246d2541c99588d10d17cc6ca090258a42d5578968ce99254a513eb1162431724ca42255a258abc4f5b8b1232909634d1632517a94c1d36db))) (br 138 (k 5 13 0x24a45956c38395a4c8bcca5354cd255b9aad11aab10d135d6e59987211a2f9) (br 144 (k 6 14 0x6ac6498a68d1c86d3c68992d5157432649a8a55368f2518a688854ed9224cd1a1c6c26cb364893284ab3e58a689cc8d8b36a93226cc35bd2c6194348da24c8b12cc996ad74688f66a93327) (k 7 15 0xd194ac2a0a6a8eb24b10d18da0ef91f218a68c1d2550d631b7332b63455983aaea1a4b81a88f9c99293e696938a8967294150d3e4b1466ba910d5184731124c84521e528ca152768894a4481545495044db44689cd275c891344429664594d4d9878109bc09cd9349d932d)))))))))))))
(br 142
(br 144
(k 8 15 0x246a1b14a1b4450e473d1c70d246a7a1a334e5374f918655b4686a30d31dd52b398e2769aa52a132495b0854ad4c7325ba53cab38cdb6886d98a3892aa90fa99344d99e8a506cace7645926b59472338cdb86b545849dd24598beab2ab5c4999f9bb4385868ce431a774358d865c4b32c659cedb6b71b60d1a298e4cc8e926eada30ece71ac21a30b2ecc336cd338e7a18671dac1e4d9c29499f9f271aacb70d9c28d191949344d99f9bb0b0e3629ba6caee8711093ab9c63654ab38a5b1b4255d1258cb9ac651d5dba1a75759d63506d251567918d1146499a757594b2d167e57d51314a515721d719fac73d5841953d5d939519c6dd18ab7814783e3b17875ed6fb08d7b396fa8c8c34cbb629baf9a18d3314d51766a96ec9192991519fa829da8491b661b1b)
(br 102
(br 124 (k 6 12 0xbba1a8c524892e50248bf49dad6b19b64dab65193d28cb927e8650d77072dcb08e2489122bcc726cd36898b1b) (br 108 (k 4 7 0x1238da6c3555e245414a56e5ab6c63972bb) (br 140 (k 5 11 0x4fe66fd050abcb76d8a1518b929489264c971850a82af69b549a9ab3913f99c9461976ad9c707) (br 100 (k 4 8 0x13b8d96f3d49492ca492a7b39246719a749) (br 104 (k 6 13 0x9d933072dd251864c93e19525264c557952515355c8c35bce44d53b8396e9289918669a34654b57d456736113f9cd642b743495469da365bd044fe3669986187072651b5dc9b34d5b9da6729) (k 6 15 0x30d5b28cd346d331c68da7699ae4314651e5754d44cad52d16b9114620f61524ca3daae81065409441d73a268bb62a45415ca4b39))))))
(br 109
(br 108 (k 6 15 0x224a12942aca08e2a8942b348daa47d271cd23889232cc93839078dae453d3db193d9996627685acd1b58d335cadc42d069997259aec4e5573f525445665ab4c4cd6ed1) (br 104 (k 5 9 0x272aba22c31234f5aa2a6228d93328d6e9291149586af) (k 8 15 0x375615551f27aa4a72b88c530caf34d0e56d56a924655a4e92a8443522578a2c44fd20e5791e7eced3361899aedae5b899a36bb28a869568d96eb5628c528d114f50d46da6f913346d5a6998a3f4d51766a98b5b34d3346d5329048a5255a1a3caecc334d392a55a4cd3b2a4b76ac649c90d2729ea32a9232aacb4a7a45aa2763fa7f0727699c6c939568dc45765449120f9d2768b9a52d08daa5752ee7a938dd9c9571112748e234927688d0456be56ab9)))
(br 158
(br 108
(k 6 9 0x1430a54fcf9a1b4c41a86b188314b431ad764ec6b4d8a1b1cb54eca569c6ca1a4a9da365dccc31da626c6aced6723)
(br 90 (k 6 14 0x102afa2e315491b6a20d2cea9351204cea93615cce49dabf4115623d7f2ad4346d8e5b9766290b2edba2ac5cac238912a948daa619a711) (br 114 (k 5 9 0xa96489192ed149d734152442d336aa4a83c6428cd38d98729) (br 84 (br 180 (k 4 11 0x28a42a524a94a6aaab615c55112a9497341) (br 156 (k 4 9 0xb8a2268d1595154750d1648f26eb14579a6d5) (br 192 (k 4 8 0x79a2c45413254946529) (br 204 (k 5 9 0x2c30b41cc334c83c8c88ac691a7664a8294c6d33) (k 6 15 0x46488b14a51ba428aad50dd36d542e4c5344c331cd35bcbb88a927c99294d146262294af232519446a3a5))))) (k 5 12 0x1a269864abcd36a8ca1a2b8dd64a628aa324f9a284c9baf94a5193547cb250a2e4db39)))))
(br 81
(br 193 (k 6 15 0x50d2963c6d3311963c2c85acc5cb8c445194a58edd2d485a36bb246d72327cb4c939ca0736ccaf858d655d0c46616d546d8ed10f920eab504bba1ac6c3) (br 186 (k 7 13 0x354dd2ecc309d4b4ea5c48aa2b1c61a4a719a68dc442e3395ca4b4124692a36a117671986698d52b4dd2ee17194a45d95e17343554ad43519639236b9a6f9236859ca4cc85d0cd3216ab2864b9371b638e542d6e1cb4326d86d1) (br 200 (k 6 11 0x18e5996ae32ec3e50755976c358c9c9f2949fa8ca4b3346c889ba509a30b0f9272b9639ca222c7455ba5d96a2e4c7465aa1f250a8288d0c5cc8d86272b92b4a7123308568aabc72b0da367) (br 207 (k 5 11 0x27292ccd6346c46d8f0b1ca91a166e91b2b641c8d4f639ae5996a5d98767) (br 214 (k 6 12 0x48cb34cc63c2c4e4af5cb8c4e51563b74b52ecd712346cab639234555ed10ab2ee865ac8b1d646c3055b0cb338cbba186396ae32ed17ad8d1998d14a4f94463631d392d4bb375173461759) (br 221 (k 6 12 0x1232ad1b11163a830b172e30f94652963b74b52ec91b5c53d8e5594e569394555ed11fa2ee8691b0c344b57197661892daca7d6c92aee663e52944636464bb375172726eb461759) (br 228 (k 6 15 0x18e6b9ab232872d4952709ab2ac735cb535573390e3b3d0499a4685a4e50d3348d1b2ad8e549ca42d6e10755d0d23619a6d123669a4699be42dcdd24ac72ed3985c6529) (k 7 12 0x1434ccb30b963c2c4e4af5cb8c3e5194a58edd21ab52ec8da46d714338d1b2ad8e26691ce51557b442acbba196b1d646c30dd5d9aa688af95618cab5dd0d863e4ad96a7c9674369863ae4dd2eca134c4e58e69b44b5718f944507435258d9392d4bb3751727e5296e6eb461759))))))))
(br 74
(br 179 (k 6 11 0x54a2a72b445e4b95668683a3e92c44999faf924a9a98664d252bce35acc32ecfd99c643552599a3729) (br 193 (k 6 12 0x4945c9124c99269b4499ca431cd12b4c92e5aa83a4b1920e7ebe48dc448598669a363552546e66a39274968759) (br 200 (k 5 9 0x5a9a634dfaf919341267292a2a0c651120e7ca32888c9a0a5359) (k 8 15 0x10750d250b9a8b448da67290fd9997616664b5525699c685c645a9a68a8d37ebe4a097661a4e71a371110e31a4a57483a4b51689331aa5da4b0b8c90b38d1b8891b7c87ea4b3346e53590d14b5f2b8ad2b092d4cd358c85ab26824cce346e5288925344b927e96a371111785986699253f51799c64f911b99ca6b3c913555d3b10b72d0632585156893346e521a3354a5f246e224cc92c2d1b50c688a255d06b3bb1a2948b534cfd7c86aa4ad356ce342e3248d1b888ad494496a2d126685c64f927e496168dc443f4bb496668dca6b3ad071b552541e324ce5246df288888a1a8da0f3f49c85a0e88ad74f4d499d06b39f))))
(br 67 (br 186 (k 6 10 0x2d72356c5ed173dab6b5ccd1b0b3344ad639725ac2c619927eb8c38e86ad845accd3116c39990749636464d12d61759) (br 193 (k 6 12 0x99a867b56ca1a4a41c2c9346ca7aaca1ac6c3286e313fa1916b1861b167b24cd322e668d8a1cfd1b4cd2585d653b) (br 200 (k 6 9 0x1a664b8ca1b0c9ca4b3323268c2d1b0d92d6164da3646d5650d1f4cd864648db1c5c942a0a528cbf5c767) (br 207 (k 5 11 0x4cc932466ea0f6b56c63b8cab13f5148f4b62292c2d1b08b5ad39496664e52531e168dd653b) (k 8 15 0x4974f7b999ed5b50c4b622a1a4b0b26d1b07cc6e8659aac14f6b5ee7eb1853aac539276ba196b22e66c31a261a324e5194451b63929465fae324a31cd318e69bf5c6107b5abe4fcf941d574361892b4cb5092e9d173d916b324ac39994341d258d888a72b9222c7464ada7e6eb461759069ef67b99ac6ada86444b9464d1859368d9432cd565ec29d56b5d0d33619192228db1c8cbf5c6494699fae30aba1b0c699869c9fa92ccc92c6c2e4c788a3268c2eb3ad))))) (k 6 11 0x41c61883b0cd9558f9365764fcf969d0c444d171d6c699265b9865dccc9686adc66a998e5929259ca2f0b1a25e6861933986a4b1b))))))))
(br 147
(br 97
(br 96
(br 71 (k 7 12 0x4ccaba864f54347c7658cec4f6766b12c999554e4fd55e7692a2c1ac7ba18a2d0d5392dac244894f5625a97221c45ac505569495ec48693652d4f92e54a47c6b2d553116e32e5432b09e96bbb1ae764187f2bca321686959ca588226c72b042dec563fd0c58d4dc6ab) (br 80 (br 87 (k 4 7 0x33a86e354c91a9680a76aaca4ab) (k 6 15 0x651acb938d2920c52d63bfa4aaba2c6da8c16f3da864f28c8b4e8d6949565c9c68708b13cf64188b34d0e57276a583db8c652e656158d638d064ad254594667)) (br 143 (k 5 9 0x9d294431063daacd32d68b28c1acab43855ab4e3418436bc7b4588b2ad46c7106459466f) (br 170 (k 6 14 0xb4855c4692495754f5059c94994ab5010db5d54b3346b4e97a5295e52d054f55636d46d108b568fa5e9625a95e4e51148946dd06b1ed3a549465d956b9) (br 161 (k 5 10 0x256c73241fc574ce8aa9aded115e51b745ecf62bc631ec7f55976e31465d956b9) (k 7 15 0x9d2a55b49256a9c953d375011c483344b91399e867344b9b68a36ea021bc7f21c8b20e9238d5331cab37656928d1374b92969dae641d25011473d49420c7f5697a58952559772bbc891a673d404559774f494439572be99392e4d1404dd139569bb491473d15a999bb25e09f46d95691a669d93b4ce7a80823d8cc719c7b55e5654d3392ebc44a929e89d28ca5495a24f5ba274a32ad724f52b4975e6b))))))
(br 126 (k 6 11 0x172a48f7113249eca5191625093b80a824acab41622a5088d255a4a972628954acdb8c9454a49ca05419ebe45c98a4a5399ea021ed3b52e86405411b711aac8c282e38c94988a5315) (k 8 15 0x21b6b21b4b2ec48d3d51602828f95050514ba0aa32927719a6ab42e4b1404b5448db2c53d7c8c72bcb56ea461b733177432d66dc8d47392866d9c695a329c9052149a91f692b51526a82b75a237592242a580c945d94f09c7b08f2b47bb48b9a69f2ab0a356a9ebba18d1a58a7a3f5358db62ac8f16a47ae4a791f55696a1b1cc1ae2aca0a6da9753958909632b22c9b52c8c88b5691eaf296aba863daedc651ca5d3d7329f55404a5d0e4711)))
(br 109
(br 81
(br 134 (k 3 5 0x579a671ce525) (br 143 (br 105 (k 3 3 0x54ca99bd33) (br 90 (k 2 3 0x12144539) (k 5 15 0xd1b1633e41e4da762dafa9911bbade5368eb5a725252d4e6b641666c1))) (br 107 (k 5 11 0x5b27ab927292b34a93f4b52b699b0e21919494f24ea5a54c7e238febb) (k 7 15 0x9c9aad14a4b922a7ec64465722e5254647771860ae4732eca52bdba38da256d2a4191c689825c849ae495344832388c4a5414b53d3e52160ad68c8c12e4bb34d198891145521465aa15ac17e8a0a92c1445194ce4a7d25290a227e95352d234ce922932928b11ad853e8aa6a83114d5053f6aa525338c9534ce4aa1))))
(br 61 (k 6 11 0x931725d911334d5305a631d6c2af5b5d926e30fd525194954251f5e56d6baa8938fccc6094d4e51126d72304fd5ec8c889fa999774b) (br 51 (k 6 14 0x2d4304b53f6662d916b18e691a7c3353e931625a92a568ad49b4c7ea22304fda48d5305393f5a79e860d4d3392a1aaf16a7c8d134e726690a8895352e4a2526baf5fa9b) (br 171 (k 6 14 0x732921722b8debb1ccd72ac9b25e575312b58cfe318959fcd6ad8adabd161fd564d8af1f473334a526d2ee313e4598237b4c16b45dadade4c56bdb06b19c62732b4950d68ea693) (k 8 15 0x26c0ec6b26d5e6315e7322cd720cd312bc1a76ab1a6bb15b26d6f69a9ed188720c9b95a9609d5b2ad4f5bd2b718aa9ae86abe464987e9aab509b5add44d99ad319aaf0834395348d4b5bcd34f92557b07260af1065589ec1a9e4d6f48c6aced33d394c4e6b664cbb54656c1ac656d634ed2b6988cb55452e6661566b9263f9514f93657d4d831aa86b4c95ab68fccca617657b4d6325d330b92b35c9f03faef4e8fab6a387716c7f26edec3d4d632228ca4a86b4c4f91657ccc7f6b)))))
(br 113
(br 93 (k 6 12 0x10c3f2728ba235b5ed6f5cc888c9929fa2ac7f4b11639921182cd374c94b866ab35360d7307f4b3fd5cc1a2eab895336b6494fd999ec668fe398ee57957431512752d639823049d4b59aa3) (br 85 (k 7 14 0x2e4388a950d1f165355ca4a4052150925284b94488f1f53d10e3ea84772b4a569b0411e50a1ca56095abd0c13f460abcaa296c118250abc97b68c12868a112c1264a94e45495f214a4fa304b55c94ac512e52a2a135579727924a9cb4ea191e874f4a5a8695c85824e850c834392252b0460ae4b151850e96445398f8a521eeec1548a5455a6d1) (br 105 (k 5 11 0x2245792688c8d1511e499ec3b2b68b1ac56d239cb164554d92a229b09619aa6534a5455272b) (br 81 (k 7 14 0xa1a1b9b51d531436698ea58892592656c5ea3d7950d0dcd96c1f50d50c2dd4e96c1e2c3784e3f4cd31cb52bcb91726f0d8cad250d47ea64a4966b18e609aa668c1a6a2e889ec31eb69984ba59aa2b663e0c43a524b6896a8b1725a9395e9ba4e5a29b) (k 7 15 0x4399a49d0ca1cccc1825ecc93133830fec6a994154c93a1cac306a1a46871e495334f649d6cad91e28ead3da2c18ca60fd16a1d2c292a7c454d0a0dff06a9c9418d2f57246ac983a0a9b43358e63551130496126dd96eb6418cdd2d8f60d8b48d7b5cd630c1eeeb68f2c7a70d131696b1d5d16af125668aca4245a3cad9ed8e9b)))))
(br 145
(br 77 (k 5 12 0x1755554666a421454a546359aeaad6d7b9ece51118efd) (br 73 (k 4 8 0x6b99a56a8c6b911315a66b18e1ada67b22d7b) (br 65 (k 3 4 0x4cc6b4348b) (br 69 (k 4 8 0x2b61da662935b21a1ac72d486a7ad3) (br 81 (k 6 15 0x15ac7a195eb990d971fd330a49f44750d0d4cd8e579ae17258b1c9ca9a7eaf458b4cd135c68b34b621cd1334d335c7616c975b19a5a8a7a7b5b578adce5ae304f66b2d6a6a8643543638d550daf4b) (k 3 4 0x8895aaf1330eeb69f))))))
(br 105 (br 157 (k 5 11 0x89534f9272a694aad0c1a1d564aed6a6aae5299a5db04306ab4cd0e5299a15a7b2955ed5) (br 153 (k 6 12 0x614a551d155364a8c9013e6876b2a6a6ad6a1d6c455aa4e9394951e356862d6a9ac7a750d4f63caca2902a9a52bb) (br 149 (k 6 10 0x2c6a64558f115148aab4cbb7ed58992b5768ac9418c8b1dd562850e6691f4f976c12428ba228c84669a8aa4d5b4395b4899ad5) (k 8 15 0xd68f95728d379b14747d574de2c60aeca38f64469a609f2444c12b576364d115a20ab7a2e8755b0460a22f9d591f51cc13e456aef174328ea9dcc304bb28cd64e5362736f20b472ef461774f29e55dbf7651f16b9947242868a29ada2a50f62b85ea389630aab28d6951cd65db045662282a4286d3480858aada286be6876b063a4d1f0a52451f47a19114dd8c889826a851a24c19c866a0a60ce51147860ce547b5888b0aacadaa6942a4a250d20aad20a2db44a6a8f3da1d6c8b)))) (br 149 (k 7 15 0xc9314a51424a8c124d727eb34d9090ad4c56a86ad0c8b18c7f20d825d97a54cbd1ccd52d458ae5b254c7320d4368aac20c9354ca63d94d2d71f24e861063152699dac49dfc2b69a6ed0d76c70c63985ac7e864989327463d7318c9d1ccaba992757126558c67b0b954d457c9535169a6ed0d76d72a63190649831d4c41dac638c729b4e935fd769b) (k 6 9 0x3068355c30480ab70635d0d531fa929559c892b5cc1334c75191930482c954db59054949d31e8733)))))))
(br 102
(br 157
(br 133 (k 6 12 0x8cd4c834cc16e9ba9a67391194ad6eb1d5d4308ca876f4b557a682bd63398a719484bbbba7f1b304d5) (br 97 (k 7 14 0x2c4a1a329ca7ed12329f8dac9153290f93265a25b6127a99b07538ca0a32457992509525b8ce490a92dda23519250a142a4b7689933994c1c9ea529c922589426488f31d298cbf44a5394b50544847a521ed3aa72dc47abca4a94a9688aa9faa2ca5052c2a4a8a94c8542c1) (br 105 (k 7 12 0x23258bf51b03dc65294854348d42d509194a998d87cc6d051a250a7529609297e93914b196aa9c2928914ad12858246c99234a56296a46cd53f55e8f07cb23193153d8da72252a160aec8c8a1464b17e8a6aef1947e369b) (k 8 15 0x47e9a7c94b190a58fd5468d73bb839907215048fc65a354e9b3d16353b2f072527e8acc653d8da42464c55b91b13f8d98f1933e4dca4186329e982628cc35e324a9423e58b834188c94cf90a6c155cfd25a9492a62982b71398cc6ea63242989d2c6aab920c5bb5c3f6320c9cfc1cfd46e5282a8494b166626a8bbe5495053918b2d41462a9321a1aec5fe7abbade63c8c3551b3e5627e9525e96a11e4b9cc5b1ad531694fce62dccc4b90c2e5324a91e5311b4a45b6892916dae25d1e3452a835b8431233594c8c949b198c7e93354e3255e9ea49cd5e464b1adca9c1c94bf5361424a93a832e47e96eaba37532d68dccd76db))))
(br 162
(br 104 (k 8 15 0x6995257c54973e5212469f94a54d332472b47949485594e46dca547250f952d5b51d0cad831b8c7ba593e28c831ad4e48c5794f4b6185094a54b0c9727e5629c47d3e21d3d53cac7b23e94a563594f5b699493e454a2a7ca433924225caf9cdfd755ac53e5290a73251464fd5db6c10d6a5ad62b7296d8a9ad6b1b6d4361843b0c9729e570713311496de45b26763485b6a18b923cc35ac9b95adc12485246c194860a7e91ca479928ad98283a47294d672252c1614a54fd239089aa8d2b50df31b) (br 80 (k 7 15 0x183290c15d4d594ad3550b7b72bd5c467948b325129595835958441cfd55c4d60d2411e6a9832b3154f41c3060e7ed255594ae4b104998725a0819ee25e9032524b4994b249589f69e4a27f2564895b241e9ca25d9325c2af2b692b5498a94a9321) (br 146 (k 6 13 0x479b9555415398b39585693224f88f9cd644f8e651d419cc84a9abe90d24479495398b29087608f64b8d330d1e48d3624cd36b9214a4b2123b897b39524e2c9) (k 7 15 0x48456c972dd2b2a51e177293f54ec129283ab2b11626d90290982f903065699c151b9ca5a11f609ab2da09073f45d0c8ad2b8ce6da4153f7e9aa5c6aa9114635a463da668da5671976c1256a7aab419489ea8d2b236bb14d94a7adb7cae41fa60c8d1746df2a092b48e6a2445d9a671b054d9494d23e94d054996853a16579295257671b04a4ade42c5))))
(br 182
(br 144
(br 141 (k 6 11 0x9aab254a8294cfca0a2ea50c5548bb28ce5509956cd349ca569e9792a5594e682565399aa52c12868fa32f92ba3e686b194323) (k 6 15 0xc509d5bc8f2d4c734ce30e32853d5796b0b2ee86a31c66394647c94286a1b0a9242da2be8a714361306ca932d14f549315c64095f55d2b47b04519866d92b26cdb5bd1eb70c14e65729))
(br 140 (k 7 14 0x42cbb14d23d2a3eaa42de7eada72615a5a6ae4c91358d9faf915535c7d549f2648c4ac933a7a8e10b1b41c5d4966a45e7251d39d89474e7222728f2731f272d7b08519533f2955b614f9a0a449f9728f885948db4cd0b9289fab6aaca50b253335342f67ea6cd6362b68da16519c6af10b519b62fae5aaa112b4553f9284b8bf3f56ca526af98d899ab697456721638da8cdb30e0ed1) (br 124 (k 6 11 0x3056f31cb947c41d1b43860ac31b47ebea6cd517107534fd6d93f9589ea93073f646535418dca42533519555595a224cbb30c875358a9ece42dda315) (br 130 (k 5 8 0x3064b4127e4fe565d9a641dc62ecd34ad41ad9074966729) (br 138 (k 5 8 0x4d5551032594b04176c150d249cad24e6c24e64a4ae0e0f2c141cb7a4b446da16d9) (br 126 (k 6 12 0xb9284c99f854d869a47e8e9eca494d246493d0c354aeac552653410c194ab236cbb6cc94649726ca8339) (br 148 (k 7 15 0x132584c583ae52508f264b7146d546d72aaa4a9123654aaa9c8488a251ae5aa92d048da9292a844085dc952249542c9256a9a6641e36d91335dd2b4fe4a48d3f8d8db30e0e30d6ed111b578b9284b0a6a50abcb76d8998afa9ab6db08abec6d4623651a84c51468f10ea7a9da64cd8b60d7b2677354c539532b6182e66a5ea939f18a3320576c1) (k 7 15 0x2be5e8923cda46288f356d2102a697b6944b04b4d645a5774fd07af8a229c914382176f555a232a75992ab1b31d7a8b96557d5951d174cce4356e238d82b089fa46635c471af48753682c909fa9b5324d43a0a72d9))))))))
(br 177
(br 140 (k 7 14 0x5342e555a69462644f28d2641c2d5b36d3313328450a8c7316e8315ee38585319ce327c832dcc7958a126499a56b12a4b725ab96d92b69b549ea427ca564ad3da08534e6c293e971534f69a891266dbe66a282f956e671b08f2ddb6b59832ab413e51795a369e89ed35478fbf48da6707) (k 7 15 0x1466dc6d232c283a864d8b098aa48db5cb04d5a0860cf460973496494d41d431a26daab1b7c9073544f63683a469b42db32d04097263cf5f2525b2256c1364f94d43667b23a0bf452ca1a4aaa6c9f2282c141da31520e2e51560c1485a7e42d4a7c8a4a7a62b8c38e568f2929d6089d5b8505523059248db2bccf4142a3609f34306dcf4c5a69f32b8d9434d42dd2a6ccf5ab21))
(br 172
(br 97 (br 161 (k 4 6 0x4d6c2639c7210e360a9b25) (k 7 15 0x2ec2849394b6c94ade307295054d66ec26396154cc7b58b613aa9a526b23253653736d97733129839762ee664ccbb4856b609fae311592a7230699d855338c55d423f9765b94e54ca58227e99ca55383caca6a7271894ccd2b344a714ee3609fb4b)) (br 113 (k 7 15 0x4953522561554a9284b90af928fd5cce444a7a50973491222e4d55084d675551947d2e53d495832912d928c118325a085e98283c967246d3511465132954965241d2531e0ad10c1929252d4652e4a1a4883c94b99c8c194b248a892d05294d496d363656d5353547839297e857a84c95049a952b11c5ab1926a8d90595a865345395e4cb04c99293f305a252d43a4a3321) (br 105 (k 7 12 0x4945194e508892842329ca347b04fd1fa732a62a4c111ea356cbb99847976c195ca42c4af689422ae9fd35414d6324a67a10e2fb064b1b142142c12be5246e4214253a8290abc8925653ac6322bd2ad5) (br 109 (k 7 14 0x12b62d475ed6b256d9aaf1b56d4b3064fd414f51f4e6b6b5a162433f55d4b8da8c7ea364a53d13b2b2529ca7b1b3989ca3f4b4f55b5194741dcc9c9392365cd048fd1d7a273474c89fb44a108a4eb0652252c141cfd4e60b531725892e5d8b52dcbb3985b1cc2877646ee6ada8c9325c5caf4b54389513d6089d58a3c8ca82a15789cae4893456704d94a32a1a79194a4d13e5af33) (br 133 (k 6 15 0x991725a95e63b544a9724ca0ab70a9b06c99aca6a2e2314d5b8c9829c9614659390a8c35473275468312a5391b509465c982bb11b2dea6106b746ee69b) (br 149 (k 5 12 0x15324c8314f93119365394a5213e6369289b2556e62d7726e0e236a12864cae582bb) (k 7 15 0x296a6ca519485413e44a892a329ea1c73538b56b93d579146894d8ca7b7d15e43b1ca995335d7d31d461b27ca4541119c9929464b6afa82b9172d70f64c9295058251a86664950548686bb2526385dccc2aa9ee0d6b51b273f8d84c9771ba987cc6e8683172508871cc90abca190650aee369311f56ca53e4adc1ea61f252a4a83d4c3d94a7ca0ea324f6654d5f52f269b)))))))
(br 167
(br 97 (k 7 13 0x4e4688f2a4a7219d6f949338c9494e51958993250c71ccbb316564ae96998c727686b70c5509629299231d6b253338cbf45ae464a54d2ee66a1c1c28da2449215092552457b4457a24a171895b4435a2451a0ea11349599e5222502c1) (br 113 (k 7 13 0x12d4cd170a1aaa62ce64a7ea2a314a1a4b044d5479c93996a0a34c96a8e82d114192af2b092a5ca9250b2492a7a36c9b56c359374b4ad0e24a83d54a5d9cc52d8adb04a5d5c60bf4aaa7ad50c5adc1ef2285410a3cf8cec1a692564ca420ca736cd32ed824f5495190b4ac9f983433164a50d354f495495ab21) (br 133 (k 6 14 0x1152e41a2b09cd3328e72ab89cc55695364a5c8b760d3328dab19414518c14091950cc148d73410d14653a2dc5092aa336dab21) (br 105 (k 6 12 0x192fd18ac132648c9b5055b3d95b26d46ab9032908929d434c9331a248ce4b1485435189f29c4394ea160a7491a863d9197e9cc908a194a72aa8b12be329e92ad5) (br 145 (k 5 11 0x83a7c485aa7eabc455a2354fd266b7a8ea0b6c509af5b94a42a326c93) (br 149 (k 5 11 0x1ab56c182775b8f64392f3320c9324aa9a66a18c55b8c5284b960941305fabb0b73f5769b) (k 7 15 0x1291472d0d531505556524a4bd5066a4fd754d53d5253951e4a34a4eadca396d4c92ab76b48460cd6b99762bc60aeca6ad8a1314b983850abc972dc1cd42bb3d8b71ed07418509ecb74993914d94a728cb6d8b56d47330a0ca5214954628d0599d2d43)))))))
(br 105 (k 4 7 0xbb1ec1ad5e8f9771b1525aa8cfd) (k 7 15 0x16e92c7cc1b2e28e3e4d97625c89296de466d654ece466af1b1398dd6c5ce369291ba9a934b1763d90e4796e4d87b2dc8f355272b0b9495466a89b56e3723242649a26c89296e9aa7a932365b95eafa0e330b))))))))
(br 107
(br 93
(br 157
(br 126 (k 5 9 0x4041ed43598b6a6cf494a374b0b35698a5ab6d05) (br 141 (k 5 11 0xa0aaaaca9a9fc6436d598ca5a94d4cb7899bfaa73d232aaa7ad34cd43) (k 6 15 0x829621b6a5a428294d322425315882a4253d388cd4cd330eaeb59192b50a3dce543032e0d4526d3990a6a96986a9a6694894b0eae484d94ae86b7)))
(br 162
(k 6 15 0x11b18a5057248ca4a12c446cb1274a5314b52456e4294621ab728d53211467e87b5bc0425a94b7501434c52f56e7ebe45264a9c8d336e429485ccf63711)
(br 182
(br 144 (k 5 12 0x4f4ab95a16a1a36b7495112928698a5aa646c9224e9eca3) (k 6 15 0x9c8912a49eab2d95753988a2a828a9b6e332b27251cd48accc13281435b29c98a808d93151588c9445db60f65bb6c9aa553d4165628cb799ca494a4a36ca34f6325350b6c9434e6231b))
(br 187
(k 7 13 0x25b5316f5b0a61596e2dc5b9fa73b984a49d5ba4f06445253f4851ed6b2dd864955d2d62d6af756ad8710cadcb49da9cac60c9cd4e4a4056e568b988c2c4aeaebf84ecaed6ad8f6d313d88911295b652d3f43553398a51ed0d6992149546435071b)
(br 192
(k 6 14 0x2d6a72d45d6b485253064b6a72b22e95d2c928b152d2195d0c7eb4c5196ea1ccc6da430b2565854b4d451ac5561332b4b5195c8b9aa72b34d33948db86886a553529b252ca86a963759)
(br 197 (k 5 10 0xa8a5a94a4280c94a5946fd2b685c4496a434321628c999294b7e96b56d0b889254868656e3759) (br 202 (br 172 (br 141 (k 4 7 0x21a90a553512e90ad52521aa5) (k 6 15 0xf916195a3292a5a9a90bccb4e465255e50ba9adeab0b74e5252664280a743e65696a32b913f959a699ca50d)) (k 5 11 0x4952d2a6c1a432b56c95d2cb5aae298f6d31295bccc92a434318395a87111564e9730b)) (br 207 (k 6 11 0x21690a9669b26b594c959a67b266b5ab69ea42a5a16b72b653666a3173a58a327eb799ab63074f57d4b4ce166984c94c88a4a7b9593f5a55b1ec90a963759) (br 212 (k 7 14 0x1111112b6a64a6b685a6692b6c7ed9c99a4a435328896eb1286ada1699cf494a4aad92999a86a325694a1b21146404519fb194853a56d534d45aad7615bd564b5114652b5c92b4ce524ac889633d465252ca9096aa58da1b59) (br 172 (k 7 13 0x13f0c395a9685a8625af95a55b4fea6b7aac4cc6b28cfd8ca72808b75bc7b28e429d15a8c8a8a5b2b466224cdfab917330d53959a699ca424292d2d1756db70d050a4288d34da4d5253d895cfd2eb490dad890d94b54354b1b) (k 7 15 0x2ac9d4a52143451966444af4fcd3147534092b50cd342d56404f94e8a34865286a444ea528688ca16ab2752943522550af97a811f290a746c98b29489a495a7a9696190a663e53a86a946295aa19435192b50d0b889fab9)))))))))))
(br 90
(br 128
(k 5 9 0x11f4b5432dd111673327245d3f7ea22d311159b0c28d3b9c89b8884e56b519ad3b42dab23)
(br 108
(k 5 9 0xacc6ce691a6cb90c62e4e6a1aac8690a8a95a10a56cf622d315ab3)
(br 100
(k 5 8 0x1664da64b7354ad24291a92699870d1664da5661a36fd)
(br 92 (br 160 (k 4 9 0x216918ab42cdb8d8db95c45354150d) (br 164 (k 3 5 0x51cb453aae8ba5711) (br 134 (k 0 0 0x0) (br 130 (k 2 2 0x25739) (br 126 (k 1 1 0x11b) (k 5 15 0x2cca330c14f51c8cadabd1747db661956a1a1648d392731f42c55b6e362acdb95c4535)))))) (br 156 (k 5 10 0x434dd1553770253f2a48871376b2a2c4533222ac9226e8ab4d50562a1ab1) (k 7 15 0x25655a16a1adc50d6e69c6c36cab5486daa67a4c8a322d42d5047b14ad18a912955215a9e98aa934b323c82967b994c9811123ca46f2287553748d9fb3d4b521ac85698aab23d5348e920b130cdb6295aa91e68b11))))))
(br 108 (br 105 (k 5 10 0xaf15348d33928955653d7ea222c55ab30795795a54962c907f47d334a8b343892a3eab3c962bd) (br 89 (k 5 9 0x1fa56b269299cb750c0e54ec84b15b9252b4b7649730b14f6064a8897323) (br 85 (k 6 13 0x12b1434364235a969eadcd116eaf2c439a86b9090c2c87a19073b0b72be862f4af41895a981ac79a6adcaf17c7b398a5689621cd731b) (k 5 15 0xc614b85aa69e8d6b729caf2f4e62dd0624a68c6d1191a6cb90b15b97293)))) (br 114 (k 7 15 0x2c46a95a589528893d8c929998a5958a51ee36b7136446369da5646da6859155592b4cd0b5bb443f48546511548a1a46a4c455a25691c456228691c4491ab32568b0c2145f46e7e15f2144a460e6ab20c9348d2ec50b7809423ca0a5888da1d3d8caf456e6616ec39d9561872946656146b59a2d550e46355192b61613d5558b1b4995653351ca50d1354cd41295471942e36b9) (br 105 (k 7 15 0x44455a8d3b09b2ad1b518ce4c88da8d0a4e4a1a47114ed86d114a2c495c6495a8691c4586ad22a42932af16244896a8b3d2c50528a91c86222644caaca52c4af8d8992964a3e491285017e8b156b144c83ca733d23692c855e6191b548ac912792555a58b243dab61f2952c5054d88cc6d254390526d1e1631b3f4ad558fd61af454dfa28d623f53d414b12657a4453b325194cd5ab3) (br 87 (k 8 15 0x121629925c89295ac92e5115987320c932cd3652d3345c2c2c57264a422f4954856624a56a42a6c2d114dc8c2963da449d4b5724d9665ba8c41ab699848e7aada3292b24832f441add36a18a52242c4d699adc308e69ca96b951c6c54d9728cd6a1ab62c6afa9e8aa0c25a7323c834494aadd0c62a328b9729385aac549625681853936cb446672a5a445b95a8da74398fe55926a95c8d55984dc8d5324a8dccc99ab62da8c5190b99adc4893a54ae5a203fd548541533392dd6b55c58c9492a1b1b3f57adb) (k 7 14 0x4292954a5a8ccec5b9065acc54591e49ccc16e4fca561cf49b54a0b2b0ab24cb330e0213ac32cc50b5494af455b1552db0629725ea32a9558a96dc6c1cea631916419269983f9cc9b22cab20c93354ad275b659a5c2b63e928c39988cadcb36d84f56194a664ce32b92b636a3)))))))
(br 97
(br 157
(br 131 (k 6 11 0x10a9cb04a92d4418e6bb2565d8fd2d4c12a4bb9e86097735ac85b9362faed2ac916e2f8b15786da7b2908f94c15823e52d4f4c15ab7422c4316db6829052c51948d5ed1) (br 126 (k 7 14 0x2852940450b049ca66405494f4a92f652969298cb6c6d9424896208b54976db80b14b918a60a32e51669ca828c93d7c91958894ab48f2e582c710194a32968ad29cbb2a4a4aea9b9e9424ad51267414e519589355253d47e96c9) (br 96 (k 8 15 0x58cad3310a06aad9cc7c36e3e0a98fb6d331b699ac672a58b991c042a4bb48e0299a3f3d5044ae82a2a6a29c892e4c73767299aa3052724ad4f6d8f2a1889152d18286edbd812ed755867b2d0a6688a2956a13445095edd468dd2dad113a63c1565524a52c335b48c72de8f9e9cb210a0acca12965d9b682d5482aaa6dd5e9e135525436147c621594b6c29ea42a5cd4309530539512918a5a3e95a928948eea53ca5a0aba9b7554acaac7e7329) (br 156 (k 6 12 0x18e57a1d191764395edb176b1414909628295e548b1314912b5012a5765aadc43a42829a67b162689525a8db52d5a82a145895e2bd0536d5a5a9a68f) (br 161 (k 5 9 0x1525796a31d77210c7516433515f909a280a9b2b0b1c858e5ac7c3e63e5d646ad) (br 91 (k 6 15 0x25a8cabc2c5babb2d432a54ad29d394c751642162348e29e95272943214d61a96972808a92ee334d) (k 3 4 0x3e53348d19)))))))
(br 162
(br 149
(br 144 (k 5 9 0x60d652948d41202629ca60d3431ce53069a91d0ca198b3929aa4a7325) (br 158 (k 4 6 0xd3203051fa7cc8ca9a4a838c1aba7f29) (br 130 (k 4 6 0x83ca539139a68da2ed3960a0f01) (br 109 (k 5 9 0x1013e4509634796e41b0421d82d30b93d91a2356e498be3faecb5) (k 7 15 0x5d91ca9575151ccb54e44d8928d77f3d88f98b7f298ce317536cd77ab9775b983a18b719d5750c6650c9f4b1f2404f9a5974a1a4a8389c855314bd7ea4b7f24aa7d0e968706d295078093960df22950748d4d92a2ab1)))))
(br 165 (br 145 (k 6 13 0x9cc950d3f4f94452124288a737127ab79fa92a73292529c9fabd1294e63e86d340eb6bc7a3eb78f9446fe2eb6f64c34585b79c76b47cb7b274f5fca79ad0e5ea9b43) (br 161 (k 3 5 0x629a3354cd25) (k 7 15 0x4a54f374d1314b9142b0a7a4d529569a2629295cdcc2396f5ad0e21c8b378ce232d63397c569a2629725328e8facc5aa6c8aa3e2ce8f8d6a319d6b11925c587b2dd4f4f5673327294a6a24a90a445aa34a529860a529ca6b7f53cce614dd2954d4553524b21ab886c95354ced6e3))) (br 161 (k 6 13 0x27eb2c4501222a4cb4f91f3354e49ac852553492a729a92191a676b0e3909219e9219aa729994d4e64abb) (k 7 15 0x27f2d4851f1a629e53e7f294e53545442a2a9cc9488a4b1f6d86eca5394d5154b4e334d7629f8b2ec8fb8d575306dab325a9dac8396e629393f44e63ea7d3494a9b256d91f45480c97562528ac1d4f5251f28f6149716b5ccc908fd495214e49ca427523ea787edbec699a1c28f0760a722864a699fb2924a7ea725caf42a4b994a7290d35b648434ea6b1a9edb4d93927286c86d723))))
(br 172
(br 161
(k 7 13 0x734e55d21a54a736b26aa08e654e2d4b1a2534a541d418085ace54d525354f5f32b0a4a835d2ca5ad44e59591f9e9a7654b55c5059cc446e9ca649a2c594b4acbb638a3398afdad2b478a120aaea6ad15589ab05c686c842a272aac99b1c13c2b60aa27eb8d0da58c9156c13f57620b690ce19e4cdd2ce7325)
(br 149
(br 131 (k 4 7 0x22c94ac26d972558bebb) (br 91 (k 6 12 0x45b042a4ad948ddb089d6d8e6a9aec47971a9a0ab5292107835cd33a6aa69aa8253535af91148501344c18291530652c7) (br 96 (br 71 (k 5 7 0x5ad1155c3e692a8a6a99c54a9a661c653d7d53aaa3f39) (k 7 15 0x8b2e4a5aa67f0e32ad1669a1cc70bb5ee9e53d3999ae62acc7a5847f674bdd9ec294fa35a3eaa94c0c7a4c450554d334d4f98a91158521549761735554e736b0a18a8e354a962bf559c99c252afb8d16558892854f57)) (k 6 11 0xe5568fc8faaa5307d5699d5714b5cd3f5ae2272911ab9ec536227ca2a8f23e5ac7baa91547ce4569a67291f25))))
(br 105 (k 6 12 0x28c8f23fbb11edb5ec671f29b2ec7ea4a2727e9ec5bd473da3ef61432954c670f9b9a3c4788c6b6d9773327e2ed154666690dac3f54d5ae6763) (br 153 (br 165 (k 5 9 0x2535516650aab4f051b26c13964a7ee2c94a727cc549ca831f) (br 93 (k 5 10 0x272929fa6f2bd6b41c66d8b1acdea31ba64adcc7) (br 109 (k 5 9 0x22b252dc4951f9c9258ab049c8aaa3f3945582a32a454982fd172b5) (k 7 15 0x6ec1cfd494b7abe9f9af4a51e62d3f5ba0e1c62192563a1c509e4951ba68b37053d8c12a4fd29a7eb94b51594d4e4304f7251c6fd0874f4f68f183071d847b043db16b73f507258b71c67b2d9474e56757c9ca2a7b35dec17ab7be672829fa4e54d929413e62a496336b)))) (br 165 (k 6 15 0x869664dca4166c12851134652b0aa639a1b2521b210b360c7c2829ca8ea6b0551454fd92a229f9250a6c13f486a4aa9b2e9fb06a399ca4a9f5794892a92c19089ca7e3f14e3ee3) (k 6 10 0xaba3cb5154851f0c12bca92d55631c7f2a4b54d9474fd764b5190c194a32968a4ca56f4f2721ba692f49b94d1c92c7db753))))))
(br 182
(br 177 (br 153 (k 3 4 0x4151f46515) (br 154 (k 4 6 0xa5a82abb04b70ab23e425ba5743) (k 6 15 0xdd41e2264a0282a824f5f32b4fd194343e6568ca8f152869591ea096e2972b50ca5d062321296b889b172db52e7a4357a5368e44515486564367f23))) (k 7 14 0x16f576528cb6ce34d45d9835947ea734d51cb72aaa36dccd6b4849ca6a8aa674b10da0a7e2bea9da4a5b264a9ca6a99d0c2679b14641eac2d50e4d95c5f15239946af6da2a2a515b5921525111c699dc4bda5c8c7ca223074157d3548e9624aa1a1d795360a0c7888bb469cac1252b79097f55d6b2ddb72b))
(br 187
(k 7 14 0x2de5a8cd4c2feb5aaf4b9282aca6abd2e5290b8cd30a5aecd3bfaaeb587b62d555ad8e26c90962935bcac253935fca37e8fdb58c94a64a24c9ea577125729888438bedb5acaf83c8c96a428f8ad18e8516b4547e414a6fd2d629b047e842e05828aa3cd58c171d5c1cc7549adc4b443214912748b49c1e5641c49ade8fa1c6daf695dc483af6464ae9763)
(br 192
(br 177 (br 144 (k 3 6 0xa198a4adba9ec44b7) (br 140 (k 2 3 0x1334ad35) (k 7 15 0x64cb4d1414a6aca96a8e2574d57d6ba1a97013e4a185094e42b04dd3e657351b6a19053e65733101a6a827c8af838c92d33d505fb2316752d05809a24b5f31f24683c3448ce3a4907688ab435f3150aaaf34195aaea5a86a394352e7e060cad5234913a952c34d8a608f247e65799ea2a5353d8f89edc4b4d364711))) (br 149 (k 6 14 0x214d32b5252dc5ecbba187e2229326cceab96e10e4193667cf925c1ac4aa942629bb051ba7ca7ec1a474b0f6abad65bb6c50c7b8896f21) (k 7 15 0x16b0fd34cc1949199a8a396b6c19e5296b8c54c55d1d5fd5b96cdb16bd8b5c44b79098b66d219a842a253992d0c2c4a35d8bb2bcb70b3ca6e6aaa8db7331254f539a0abe3e66a57c304fdafb06aba7ee3396521465bb0729596674b27a908a32c521c58a1dd567486d6495494847edc488ca4a1af69614641b04b534c5717cbf8f651abdb723)))
(br 197
(br 177 (k 6 12 0x13f719a72d50d1952c57515bab0638db682a972b256a3a6a96c7cca951505157ea224ae0f2328e50d1f20b49889152874b60c8422d057e88b83907414e32da8733) (br 92 (k 5 11 0xe31aca7438ea5ec8c919cb292473307b26cce2dce65dcad19) (br 82 (k 5 9 0x4ad33495191f28ca743065a8aa22b4a33a52cc5a4f9a19b695a4721) (br 72 (k 6 9 0xe315edb1366dc8c96a7e9aa4a91d0c9a9355047ea23292f6474b0e6bd87b4fd7669cac58543a5a5733) (br 62 (k 6 10 0x12d21b294d47ca335524288aaf4924a8c94190a665e56996899da571949715d66a484a9bf56b44557a4ef483925a18bd4a6465ecbb95a67a9) (k 8 15 0x15d50cafabb2b2525ec8d33146339612c28ccd55d1e8a72b935524e2869072dca33986d95fa58f4574355e4cc471527ca335520233a5a6b1f290a32b30ad549927cd0c2dd2ac5434aa2148d10e46ab44eacc7ca3290a5495a6cc51765192350d334af5228cd1314a12969b2347a26cae23355524e2869a43212a42a746514e3389a810ce5ab8c7eb1c2babc4aa42519cd0d1a62153a494b741d2a52d2b4d86b43543519545a19cb0a6aae8f43395c714348396e519cc52d6b2ecdb1e8ae86abc94a925892154921649f28c9548395))))))
(br 202
(br 177 (k 7 14 0x83c8ce325a8aa4217b3d4d53f91b6c91aae8fa7e8b2ba91a7e8aa3290dec90a476b11171aac4fe469ad2c4857b9e90d9a97b96d0cb5915465b7330c75946788ad6ab854abaa5c46864551e544c9464f952d157e88f2e46eb1d6e4560f2b) (br 149 (k 5 8 0x1254e4569ec60d6b5d9ca50d8f111155895fa58bb6da0afd10563972948b136ea6b7) (br 145 (k 5 10 0x17f71961dfb2e99adf4b6ac28d825a9a609e3996a8726cae2f97f28d5edb29690890d2e876b) (k 6 15 0x3045f2bcd39496f9aa4a28e5adb20e33b8c2c4a35db562728ca4a7b139b9a8db7335ad211159aaca7ca22306abb8e524a56557e674b27ea68c94e64a4e471c866a998f92e490b76bb28ea9dee5b43))))
(br 207
(k 8 13 0x16b09b5bad62bc9b51b6c5adc74b2d633b4c29a7b28db628e97330b79ed7f41ca36db5650567485494fed664c94c956b44697230d690b06419365855327288d76fe5e55d1f5553d863decd32eed72b12b52d82c99190ce53b06d6304a622ac14789b51852e6b013e495a6696d046d9c7152828ab27197e854aba8acac95cfd4b27a47c8452e569fc7c22d264f63eb796f43c8e2252d1f5b93d455194fd3316a549828acae0f63)
(br 212
(k 8 14 0x5ac28e5a8ca4adb0ce51982d327e5bc7364cbb3264a485119ca6a31cd31cca324251aeca3aa77b96d0c6ed7b4a5762528ca4a7b2e6a36dccc8c8c116e2fb6d215d8db415215486ec159136d219c9052c5218a95f54ebb2b2421c68715c5f2bdb65bf56b595d95c8c91871cb51948441c8c8cccdb62333347d2148ed61fa88a0f2326a90b8d36a192d45451c85194d48fb4d53559050f9404e53f67a4f706588c141cfd82a42a9292bcaa27ca3290c547ea8683d765763)
(br 92
(br 217 (k 5 10 0x4cc36cbb609ba9f9f32b464a5a0e6da572326a8c9b691a665765648e9763) (k 7 15 0x38ce51564d9b72d1b65da97331f21ed7b55d6b52eaa4e4b7304d64e4fa52e86176c15098b2b27a2feb3dc4bda58a9b5a566dc8d191074456b91952305196d93554d19558fd4149ee0cdb1fa83d765627ea196f2b4d4959665ec8e9763))
(br 82
(br 217 (k 5 9 0x25ad2a32729c47ca329d2cca19a691a57211197eaae90905888ab4ae8763) (br 222 (k 6 11 0x26695a4a4ec0496a471134455a1b21242f94646d8a952d5d95a2a8c92b50d3d4b63e18f4343642625693e4752f6464556f36e6763) (br 227 (k 6 11 0x40499a42a92228aa9650e4291a67691a28896690d2490be5190a93e58240495c65fa0ce5bcad23889334ae0e27a7ca96ab47d334ae8763) (k 8 15 0x44495a6690aa4598b0d0cdb90a2a1774338cdb968bd91a67692226893a59a434925690be499a1b192467191916ea9455a552e564b52147c7198f2b21b235bd4b4592b48d216d92123f2d4ad36455194b521286a355d8ca38a95751552e562a72b8fa42445072f6464ad4d5ad0799a87db25a8aa32a594d52e6636d4b958448f2549f3434ae4236c513e4bd9189b22caecad154642dc8f5ae564ae871f0aba1a57211b733242608a25ec8ec7d1))))
(br 72 (br 217 (br 167 (br 232 (k 5 8 0x1b753176cd92558ed74352c9aa52a9caca59b7331336da5723) (br 134 (k 2 2 0x50d25) (k 6 15 0xa9a52b79567198e538dd4673a7d2cab4afaae964aea5a9cde494ad2aea8491a424e64b431b68cacc80a42c5))) (k 4 6 0x464a5a8f1155d0712d55a5743)) (k 8 15 0x1192568ca3ea3c455743495c1c4b55695d0ca09f22974124b47232cc98ea3a1b3524323b8895d045dad66dd1c92c4706257414cd3548d7a2a6db0c1445b72348491d2c90cae5249443b8d2b15ed3558bee6c95d4c4ae538382d3c55e56b39214d6328fa0e26aab4ae86868dd464a9ade4965255929718e34a7a6a1266b5a9652d6b91d9c90a5296a73790dda59b64d956b325a88a4638e422025da2290da4a8ce64b431029092b948bb484b571b14a1c369fbd)) (k 7 14 0x22339306829b645502274ca39d4d6f28699a964da466657d54d4395b1c5366636ea64d94b91a5729121a1a9695aac5499268a229c92d94a2a49642e324272c346951527f9352ea65592122ac1718a952d936392d17aa6c8d33b7a1b63))))))))))))))
(br 92
(br 157
(br 145 (k 6 11 0x2dea731c809824a87b25706304d6202fd50d0743a720677e8956adfd07a58c758acc3051b2b55e27256a36af47936db) (br 89 (br 93 (k 4 9 0xc9314c72643f1ed4330507) (br 133 (k 3 5 0x4146aa7a58a7319) (k 6 15 0x478c13d96e4652dc9b545496a5654b4f4b16c97a6098a64bf44063e96d3410e82d3e528ba333913d2c6323250594c1c142d923e8caa4b56a8264a933a1cab2728f608913056e25a6096b4783b6d43))) (k 7 15 0x16a4db6ca74ad0b31c7eaec29c3310e365b91947c42d6f29c6d5614e27886e18a747ce6ab9598e0e68f1fc9b12dad8e6af6d85694d55d1b609fa535dd4c1b3a31b25332641ce72b0c5324a6bb20282c2ea623c8dabc56aec5ddcdb7830689cd56578d926c4d9ce16638b56dd8c6c939344f98d84cb24c112a58b64c75d8bb4b50585d0c1cc39a3ca1579071b26494c735da1733)))
(br 172
(br 149
(br 113 (k 5 9 0xad0ad639a311264d50a929c7f5583daad2e5d8872949963b04b5) (k 7 15 0x83932bb0c12a4b536473558736d8aa94d77530bb2de9685841ce6ab2eea643a9f830d91b273559b7631566d93e23c7d555394d4a14a5b2365ca6489cc2d8e53cc931cd915a4cd54648ba4ca85769303fb04b53655663a3662d35324f94157743050b04d923c936d92e6387350d8b53d7733))
(br 141
(br 134 (k 4 7 0x13f6ca8264a33352a6a0a8739) (br 161 (k 4 4 0x2ed5113f9cc442ae6af9) (k 7 15 0x13f0d5549b27298271ca460bf53558cad9c625ca5304dba9cb53313d4fe226ca6a24cc11ccd994929364c97e8bd344c97cc7c4f54594a829aa727e9f3071414cdca2c64490e57a8c7b26ae326d8e5d9922a4e56a9b719)))
(br 133 (k 6 10 0x54d939caaaa4cb464a3f0113f9ca829e93f24d6338d5396c444455736cc9354bb96aa2354c931dcb19) (br 161 (k 2 2 0x4ccbb) (br 113 (br 165 (k 4 9 0xa7ac2aaa3ea4aaf2950511) (br 177 (k 3 5 0x4dcb5174cd1f) (k 6 15 0x4b5514f54550494cfcaace5354651747c5d95e5349ea3f396dccc232db99dcd6b25a5a545a3a829ea723f5399f87ea0f29506664fd338ca2f5b))) (br 109 (br 153 (k 5 8 0x586528ba3ec15ac8fa7a306028cb548094f94a3f39) (k 6 15 0x9fe0d9316127aabcb67f531614b6a7472a64b68e54ef73917735161a9c7ca3aa68fa6b73465175ad63086a8ca3976b354e524e63f4b)) (k 6 14 0xc128c6b4e443a829ca0282a7a8ca3e2334f4e58f2beb656f168b9ecc1aa68fa0f4b1b28c9076498ebb)))))))
(br 177
(k 7 15 0x62c53acd5b5ac9326c51a0edb42d170146876096ae36d936ada8636e472d4645b94b414b1559366dcac6dccc95a0a64a1a36c6dcad352b695ccc86c5c51a6659c7e0214396a2e9edbd353f50da89233250d3f6922acdb7c8db0d131ceaa6c8d1746c9fc7e2345)
(br 182
(br 167 (k 6 13 0x274a1b06229a9f2869fb234e53315e5d946176b7b06a63f482d6dc61aaa6b6d05998db91ca44cdb64e617190bb2ac9ba5a0a1829f24c872ac9b2ddb72b) (br 130 (k 4 8 0x304e3374d145d494a511) (k 7 15 0x13342c7ca467e91f88a1b4b05db065268aa231c85b5455b46224ae027ccf44a4b363a6631e165a9ca4a517719765e9294041d49d4396ec72bd824a4f96e9294cd2368a8c4350141d112b57610e57952b797627ca494a4711246f96096adb)))
(br 187
(br 167 (br 149 (k 4 8 0x555b6bca0a5310e4f956e30992b4d56da4d23) (k 6 15 0x1495154188a0e14636efe3da83119ea6a7c8a37ea1b234e4ada9617aa08c1abd2c60d4d2371ca44e616ada5319356d1946354aaa8c57adea656c83b6e472d)) (k 7 12 0x1c6a0a369cab71f1c67ea373545c444c95261641e372d28e8fa7e306961a2b48af6e9829fcf5078dca415abba9953c18ab36d2610f29415c72b09eabdc6499118595b52d075996227ac72f50720ed147cd5519113e58325a8745cbd6da1b23))
(br 192
(br 167 (br 149 (k 5 9 0x26cab2dc5d96e559374b1cab10c72d49f71936559830516a4c9236095a4d96edb) (k 8 15 0x16e518d528c57936b7a98a6a8d7f19c504c95986a238675fd8b5b7189eaacbba1cb42cd5e25576304bb518bb3648396e378ee51b06a6182db4f5672b655e0d7b105addcdc657cb0e0d73182c1aa29fb8e97292b6a59762b4d54e5b7330d13542bd4d6a9ad46436d64993628c88a527e9227cb76b090d34d2c51d6d662d50720ed90a32ccc254b05b7230b53967aa2a8248e6aa4a7282a670b05dd4d6b4cdb64d61719)) (br 87 (br 148 (k 3 6 0x1392366da473d41d49) (k 6 15 0x1a33321a60a7a7ec6d1109b2a53ec89764b95350ce636c975acb431cc141cd136e2264a92a0a729a9f27ea1b23)) (br 77 (k 4 7 0x23691a56c716a58976c9344db) (br 67 (k 7 15 0x1ed3f63ad66889eb1cd58da66272c737616a34ac9f1236393925d231ad825393ee314e48c4338ce5a58d644616b3166a1a56719a2ab1732e6ad8a498716218fea338c41d3d38d461b88627acc8daad82db) (k 6 11 0x2cd82db18a64aecc71c623c971c685a7cb551929598db91a1a2ccb5435231be2c176c7354d1518c7176a31ae7a82888aedb673)))))
(br 197
(k 7 15 0x399c6b9aa7294646daa61ab53518e72d50c4a50d1473552541a5894d2c7b71ad63f53628d076dc8d0b296719435da17331c62ee8691a672b1c65988dca4f9404a0c46964a50112388b1c4a4bd8d95691b44dd5194940428d522ae8dca52b4d696c12529aa2e8da56bb1827cad5b64456231cdd82a1b45)
(br 202
(br 167 (k 7 13 0x4069a526a6a1cb54b19b5354760db62cd935ccb0e0ca8a7ee3a59832727eaec5da44a7a9ca429adb4154b1b78394cccc1ade9990d519c64d868a8c51dfd0738eb6b58a5b04d91829160c609b296994bd6dc8c3657588ade9aa670b146ad90d177535ad336da17190ab4cce3588ab26e963760a2d4992b4d52ddb72b) (k 7 15 0x25664aec49aad2331c3391eb30bb31e7a52cd6374d151a0a222bb6d9cc2479f4cd0b5189c8e691b1c9ca46c129c9f71888c2d5b5994338cd15584e43faa5464793e55b05b646d6b42d2b2d69594e4fb8c6a9a271aac85acc46d3f48d3360b6f66871011ec914ad8e5e9ba689b69b10552666689f28da2245ca4d2d330c19ec6e5231cdb27a83ca5353e4fd436461b682aa4972ee5aaf))
(br 207
(br 167 (k 7 15 0xa985098b5b71851d4d77291296dcd51729ad9abea08609462bd6edba9cb56b0c9b06546bee394d2c1aa5355b9cb6e528ccccadad631d4652d6627c9b28d076dc8c999114d6470b126918c1354fd6285db6d4b358faaa85360d5348ed638d23183aa92f333d8cf2b) (k 7 15 0x24ca5acc2cd82db0ad24db662992bb31c3d93e18e6ac6d0b51888c2d6623ee334556047d6c5338d4641d662cd56c16da1c5996e2ddb6558e32cd763715663976256e348cb30a5b05b7334392c85a5639696828bb6d9cc969fa46cab2ed0b9e96b52d2383899ca52d80a1aaf11b48d2b6389c9771b2b4b7648e5689b69b))
(br 212
(br 167 (br 149 (k 4 6 0x5d8bb4add5911c64d95660c144c9826a96edb) (br 133 (k 4 10 0xd13567272c65333052344505) (br 145 (k 4 7 0x4d9462a51157982db152aed6d6b) (br 161 (k 2 3 0x5dcb56b) (k 6 15 0x96d4c4b6a7832a6a3953c1a7f935eca0aa23065280a0a7e8a6cb55b88b8c94a82af828e5adb146bf8c594aeea6bdce49eaa71727294c645dcd436d914156794a2e9adcd6b2b65d8d54e5b636e3333))))) (k 7 13 0x10b4ad0536c31cc17193e10d639ab1b42d6b518e3345562229cc2cab5982cd52279499cb05b68710b2ed6b46d234ad8e649a26da6c414d1524fd3e6668da2227a6da0aa925cbb9693346e522173d36e46af))
(br 217 (br 167 (br 145 (k 5 11 0x146a1b26c1d2c56d467b38c9b4ad0b0a388a0edb) (br 149 (k 4 8 0x20a6d982e360c2ddb658a0b531fb3329743) (k 6 15 0x54d293555720eab9fa88b8c56db65d953bdce4a9dcd174d4adc656b15794d2d431394b5b6a1ccc9aa670b))) (br 77 (k 4 9 0x14643a5682acec7162b3b24d116adb) (k 7 15 0x46d11237291b65a9472d1b6a5c8c31e36b587b48d6b71a5628e164ad0b4984e54647b04932bdb646d0b4ad4338d562e671a0e91b6cab2730b59a1c6d8db16d662cd565d8dc99a168ba5a9196f59d4b56c99a975f5ad0e4b0e35596663886b6d052c55e5f1013467a52d0e18e5e9bb0b2acbb51a0a2d48da2283aedb673))) (br 167 (k 8 15 0x64f065187d192b31b6c5718c128c1dd826a9555196edba9851aacbba1cb4579455d8af51851abcb7b0460946bba98bb5ecdb28a628aeb167a82d6dc664d5f2c3835cc60aa27e95119f3658706abb8e97292b660e965d8d5155316726a983a6ca5b7330f6359c63441cd5ed531c53ab6324d699acce3a58a31639b52d364d50db589f26ca30a959b0428daa60abdb72314b5be229aa0a9ca665dc2cad9394a4a1152519115dd4d6b4cdb62ab394ce17192165d8ab2ed622ecb72aea19f2ab26e960c5639a2e326cab828608f6abad69f15a6aa4c871c639926abaac9b2ddb72b) (k 7 13 0x38c88a92a0a730b0b9b1ce5355464f93d71c6c719a2ab4ac2469fa8c8f27cab60b6c46c5ad93a5aeb234ad8e2dd92395a26da6c29aadc05493f4f99990d4f4fd8da2245c9e976a4d2ca4a0f330c19ec6e52344d536c17aa3d2e7a83ca5353e4fd4364627a6da0aa920a972ee5aaf)))))))))))))
(br 87
(br 162
(br 100
(k 7 13 0x732472524a9e9624f480b552590b4c5395a48d369322c494fd6281968669a9f212c542304fd34d4e4daec47936494bb6294256a6a8089b96c2c6a86b9e8dd28501286284d33769ed52172590acc48cd69d93d3f52569916499252863687)
(br 104 (k 7 15 0x29a874b272639625ed6c7cdac485293e4c2ae9439c888da5214e5293e50a39c6c8da6d3b05894a6b2865194e4b0c6c1a468ba5891a42829acb1a428bb589f28cb12f4a58d88728cb1ad936e309120ca160946478a1ead8365c5756e369daac5595a22aa34f4874157a628854e492c54a958b4cb3aaa4451b3e8d626739595234793328d4910a90c95421f454b54855891b54c7328d335b892a3c9b1f57adb) (br 124 (k 5 11 0x80a0eb52a4b72ecbd2365ba0ec530451966dd0a16096a6e976db) (br 128 (k 6 11 0x12971a7653ce3858e323cad11a3d93eb36db046d95a4dadc58aec59936558b171b1c85976c527ead8d5284a95989298ead354f6d3) (br 136 (k 6 11 0xc7244d3182699ca27ac12ddaa7d252a497610b43cf54b25aa0c85524852249562c51a662b0a92ac21294e692db315821b6a5a37291b72354ab436d825a976699212c58aa1) (br 148 (br 144 (k 3 6 0x1796a58240cf549) (br 80 (k 4 11 0x51b6d23a7a0e71b04b71829295ad5314d3) (k 6 15 0x1b623cb36a67a3760e1f47520ea9aaa92234859283cb74853295523caa8fa47b6c71a361e4852a57ac7568e32acbb62b04629534103e91edb6098a729a68120e62a4a91))) (k 7 14 0x3c99127eb3251764d98250871a9ec50d523d8a6096e3ecf45bc355218325436b3211156096e42e4b4916e535155890248d225254f2473d0ab638596a9766e9b6084515045236d4134c94a1cd4569ba6a9b7154158339)))))))
(br 172
(k 8 15 0x1294e4b0a4a9aa32968ad9aa675aca369d4c6d97645539adad690b8c5d8aead9154fd1128286c84bfb3656d46bbaaec1ca5c74b176495a64866a8bd0c51d6613d3daa6b3ad946719053e4e3a592954ce35d8c1272498e6a3139534fd94ac26a9ec46542aaaddb7330c2ad2a6c951115b15465aa22f4360d5622ac1345c70b2526482ed67296d86a9fb29535a617a53d4941d672934c32652bb99a16a187ead683ccc4b5aa7eb4d0b192bb8c9435251918259b6c60aec2a55d4e5aa5db4e4223cab54d0d8b886d0ca98c7418e64f5a6a1dfc60a0f9f45d5f15364e3283cfe373b)
(br 177
(br 157 (k 6 13 0x2ce5a30642db17f9e93d43a969095b6dc8c9b133b98d129c5731d371b50c3988350d838daac9988b398c12dcab2331b50d0612f1b2b5370b12d27aaec85aa485172b686414a1a1593575fad3) (br 153 (k 2 3 0x15b41d43) (br 150 (k 3 6 0x55b8d4356d2316edb) (k 6 15 0xd93e485a8e9aaba42d5da189ab8e964d9666d9a72121669c5d1910b34e433d2b6b5a9628e16166ad936a364db723))))
(br 182
(br 157 (br 130 (k 2 3 0x1214cd17) (k 7 15 0x4a4f93446155594a6a4a6668b97f53d0d91a364650dbab6c94a6a26a94e5494a6b6929eabd4db636d7743e4494a1aa6e0c948bfc8d3346f5e4a51b51d5fe0af24a551324d13e58a46cd14d6873d13531d0d91a374b143466362cd4348d8260cdb50d6f21)) (k 7 14 0x1c638e8638d3985aa72508b9f288d2d6756e7269c5485c640aec1a1aa0d2dc6699830d16098ae385c849c9b2a8aa62ed5b8aa3333185146aed4db62ae62a7a8ad6dc61555bb6cbb1675b99a43291c699aee354e3359772d9333d8c75192152d3626cd328ed64f56bad8e354c9d354c98585492e51b04bd2d5b723))
(br 187
(k 8 13 0x96d4c56e524564ae3484293254443068286c841479b9ca4ac98c1356af2971d2cad95ba59360d74b16d5b26dc62f47b28db72308bdaea63f56b91b4c2cc32566aa98b259c8e32ad395858b908c19c7219f8ab2428ab8c8ad4e6a3552551d3d91c2c55ab62ad762365baed0b0d546e166d9215ddcce660c36485c6f06c9aac9b1b26098abb418a7a93214b49cc644aa0a90aec47b6d662ec8ca52fd242968fe8c919a387badb548bab458a422ed299ea331b698fd4e4838f623d074e68eadacc356c27ea72db136d5c6e473b)
(br 192
(br 167 (br 133 (k 6 13 0xc532429c83285192b546498a1484c94656662b5488a2e8aa0b532b645e86c1aa6ab13992a2a31642e3) (br 113 (k 6 13 0x41cd522a2cc6b3165231682c1252990c194a2aa11765a98248d2d2edb66ac049cac450cc796a2a928d591c44969331b7234550e4b6f2d1183a5a4721) (k 7 15 0xbb5ac908fd354ad69cec69d6c4952d07b2cd3f6a9472169d0d4b27a4aa0a6993b4192651977331834ccc7a5ab6344d55ac639ec6b51906498a34d839bf5433552569c8c60aa62b4a937482985328ae40b04b734c59af6521a23592ab734c54d2328d42c12b4b51356c90a9ca5a90952285825a926b36a9534ed4b55919485234961adb))) (k 7 12 0x90a5a32653612ac90a6a94a2e91c347ea5296a470710d6d9635b2e6ad9232c3292965bc86fe22eb354eae2ae5bc868f3d2528ba434912a3c90e5e4872cdb690c643764248d21bf85dc8435c8e8e4b6bf43))
(br 197
(br 167 (br 82 (k 5 12 0x115435494954724b4345d19287214ec559c65d8b36dcb4a4a027ca3333) (br 72 (k 6 13 0x20b330bd31e46a314e9b0b328c5ba5af6b5936e31aa71c2c71a766c98eab1c6bb0a32c5054292530967417265d952d32d65196edb) (br 62 (k 7 14 0x11592a329d94791d05332d32d13b4ced2b8ca45052192a22abd24466eab8cd464cbb6951596911466aa554f99a890c9511a4e5448519a0a665a65a94a6a3f511a4880cb53529686d5492a2349caf44b4aaa48d21549215d871cb5254d5294cf2648d0b4ce2ba9) (br 52 (k 7 15 0x62ca51752464a9325455114b5191a64d976859b6d910b71a76999766d95c9296e83a870d10d6da6658a975b0bb38d835893b9090b82ace55d6b1ecb728db7a926630569428e6548c55d90b4ce2ac994341eba26b4b25adb2c4a4a230510b71a76999766d95c6db6458a975b2869ac372bbd) (k 6 13 0xc929288a327c99258d7471a66971b669a66a92ec5d52a519622cdb682e4c9aa8699d2c3756635a1b15))))) (k 6 11 0x485195244650d525b6829434351952642a59a4525b658a0a90a967d1b6919215991b3f43db55a64ce969120aa4a1a8c8c152642a5))
(br 202
(br 167
(br 82 (k 5 9 0x2228aa1b23464a8a968ac9459cb436d4b455aa4e8d3559238698f21) (br 62 (k 6 12 0x5a4d94a5212526c9846890a7321691a6669aa494a224a642bb0a3416025891968a239313590a22949f34b1214b5c656cf969a664fd5b85ce4a595b918bb99a1715) (br 42 (k 7 11 0x1232ed534cc2a4bd8c8d528dba28d5a3e5214aacc858875350b2cc7a4e54b6c8e311c6b2bd5488a426c99241e7343094b8e96126d538e1638d3b34d565db142ece3b09194886db552528cb7908bb36e030d) (br 32 (k 7 13 0x187307611837d1f35318329111718f944519b086b284c5948d1a98f4bc966a190b62f0c699b65da16d914e5ea2a570ad464dd598d65098b5b1c66dc344e97649936519564ecb356cf96994b28e461acb3434bd6d86a98329264aea72792a5c638cab4661691) (br 22 (k 7 14 0xb326a82a84c51064daf24e686359195989ab6ca352cb15098a3d14e4a8c1569ba68b64a5a764d8e35d8bd6d95c465665098b5b14258a030d1765192d4cdc69d8f96994b28e46284b31adb6354ab38e1691) (br 12 (br 72 (k 5 12 0x63a1a4eacc9326c92a7254b4c4e9a6bb2ac94a4696a66e31195994235a1adb15671a330b) (k 6 15 0xbb42cdb1c6bca866e9a23586b4d95338d42465115988d628f471a76374a142cc94d9766d95c3f52a21c95569ba68b645998a50d6c69946719b70d)) (k 7 15 0x50d334ecbb42c92aae3297adb139444f94a696404d19e90b829622849b222b36d8f44e8956a8d363b6485a66a5a7638d3638d762f5b6570a3255195994262d6c519a6719b70d20a5d9264d9465593b2cc7b56cf96992134c790f2a39192148d2d4cdc61c6a126cb34347e9ab7328cbd6d8519b6d554cab246e34661691)))))))
(br 82 (k 4 9 0x5a686a4c84fd41490a032d16290c650d) (br 72 (k 5 9 0x12126a9cc35074b494aa28ba5a839635b1b690c643464343) (br 62 (k 5 10 0x5255b2369ca9690dfcade5caaa96c1939adad747296a4ab7171438dd7c9ea0ea9939a1ab757) (br 32 (k 6 12 0x2f666b326d2346cbb162adb4c2c5a6c1aae5eb6c60e8ecfafeab882c049537490c656635901466aa42d1b2acbba192162882d85214061a55) (br 22 (k 6 12 0xadad6c1b6ed3cfcadad74717b5f1675710d6d95d9ea4258a0ba9123478d6869669b16691a365d9576d8b334521414b1698b336cd32f90b36c8334d232cd3669) (k 8 15 0x15b2e6adb06b5b6ed3cfc487066bee6b5d1c8da866997b5f167570c14055d9e8d390a0a22d622ae69a3cad1acb3435b7a914b4cd6691a365d8b1699b62330b48d1b24258ab6d327a82962bb2d66997aabb6f526910d2b6724f5238d9fa5b8bb83a6c2ed5d9e89b2acd39090da59195250d6d8998291958882acc6498abb24258ab6d32727e97aabb6cd205121415668d8d95d8b32f5576d90d485052c5a62aeb346cbb36cd32f8bb42cdb34d232cd3615ad314b59c8c58c6c8b119599a30b20a58aec4792a3595759a1adb232ab1a660d739f9735ae8eaf835aceae5f0b1478d648e1a59a6caa19)))))))
(br 82
(br 207 (k 6 11 0x21a96c6d2321a8ca9321167972428dd7cb5c5c8694b42e4a9ea2e8ca76354e3998ab36e5a1b6d5274ab31d0d2de434f) (br 212 (k 6 10 0xada872d45ca1a168ac94435b6b595d85c8c85c843e65aa4a328693d8d8850d154aba4bb54b73064222c832ce473b) (br 167 (k 6 15 0x101296adc450d0c12cc9d366967eb27250d9919a67ca8f1545d3b46452e4a829f28a90b8cccc34eb69d9c656d3b559766dcb436daa4e90b36cd3559238698f21) (k 6 11 0x21e7abaa0b2d4351723286c6c46e7a86a32a4a861077350d6e60c84ed97f435b68d9a72320286a32a494352643b3))))
(br 72
(br 212 (k 6 12 0x46491b06b1232db22f0521a8cc8448d463547cab7392b75d2a5a67193b558c1314d9326161bab1485764b46b5548b952a11527d232b3435b74f) (br 207 (k 6 15 0x4346da431956c59e5d170fd8cd7c5d64a8c892ca4ab38d425855d45d3b465294e52dbc923b38e3598d32ed0b2dd8a41d2586851b6c59ccc9086b26d466dc8c6aa4ad325a99b8c6a95671c2fa34f) (k 8 15 0x2f3615cc91c3455c1c96a0e58d6ca3d0c909cb191335d9264d9465589dcfc9dacd5b3e5a6297294852d4cdc60f659d664dd2c96d6d3b918c966482d4cab156d5246e3858fd5f52d2327d5546b1825a96ea1232b3435b74f0bab6cbb99a86a58c1d2cdb91890c8d1585f1c5992386a0e36ce5486322c6b648505a194b56ca32522834b90a5a56e66e31764d9573b13b9f93b59ab67cb4c26ed61ec4eacc9ba597fada772326a26c5f508d64d4fa59a1adb0c5b090536ea628cdb6a8d136556495c70ba7ef44b519aa886a32db2c6b6a188c8e36ea027d2fab8aba5912d3e94b4e4b379156949c6a121663a66499c65dd0c48632b32165db149ca8292a6b0d0d3a9a42a1a76a58e39995b52e4654ce3859351f5551c6a12cd0d6df469fb3)))
(br 212 (br 42 (k 7 11 0x42c6b20a90acc99d9c85ad65dd0c5db150d0b7306422bab346c9b2ee7a554b3435b73b242609b23f5764855248d3342d0d8a9114a72634cb32ed4356c90c2c94cce722acdb42d0e3046e99268a5c82a42a91b260aec305b658a0b93232baa4282ce6767d) (br 32 (k 7 13 0x56d2126b0b50cd32173348c5d952db0fd5d521429294857656d3342e2a4855256d0b4ce73d10c14850a48552435294857656d3342e2a56d3342e722d15242e728aa1c354c197adba993571a4236dab56d6b9189ca4adb56e66a188ad4c9d22ad522ae3859a42dcc190a0a5767a354fd30460ce5b63157618290a149e9b682a42a90ca62a0a90aec82ce4fb3b) (br 22 (k 7 14 0x6a92d6dd4c92ad69ab8d211b6d5ab6b5c8c4e5b6adccc5dd0c4e55d456a64e9156a921455c70b051b4ea62032d455255ad3571a422ac7b2ccbba187eb6e6656cdb91882a2b532ace3356167d04b6beb5985536db0672935254b516a613964221699acd1b26cdb2ed5d9e8b14860a484859569727a6da0a90aa4305b658a0b931826ca42bb24282ce4fb3b) (br 12 (k 7 14 0x54c6d976adad6e31b7334854326690c2d2315b5adc66da422a4b32ee8656e6691915274ab38cd585f44559b685a1c35496b6ea656d6b71a4236dab56d6b9183d96edb56e662ee86272aea2b5322ad520a9d18ae3859a427505d2860b6d052c72625555314e54152154953275055d9059c86a96e609cb2110b4cd668d9365dcf490c146a96a829425ad57aa96686b6cd33b) (k 8 15 0x36cbd9b65d915adad6e31933348543115a9956719aaadc2cc9c8c6d95b5ed735adc69096b2ccbba18bb4555b998db91882a2b532ace322ad585f443d9566da168724627460a142b0f4d32425898490a0a73d29012c4db41521548b1485055d886a92db2c505c9891e4486c85059ccec146dba9ad656d6b71a422badb6ad5b5ae460f65bb6d1527abb56e662ee86272aea2b532749c952aea2ad518ae3858aa8b38ca9286b6ce51b7830db42daa5b98272c8425e1691a364d9b65d9975e6bb3d22e90c167669))))) (br 207 (k 6 11 0x14b54d5b5ad97236b5d7d170a32049da9956455934e5aa48e52638d1284b124b0144521719014861b4f) (k 7 15 0x5cca5a82a3aaea9abf3d43490a468ba53492469cd6c9c977431b65190528cdb4089aa04922b89ca04ca345354e8d355939273931b74b1a7156a8ada96db4ccadc8e5224a908e6c9a2a54b4d236392514241da32925a92c4450c0420ca76093251c85c638d2336e1b4f)))))))))))))
(br 157
(br 72
(br 77 (k 6 15 0x41459a647b242850d66da3c9c8f659adc2c632aa8d38fc6c16301464f925ca9394d95e96a5b97664bf46497707) (k 6 11 0x3e4d96dab32d1591e4a92268258a030508348cd33e58234daa314dd8dc84909f30d0b131e368385d8f258b4dfb19))
(br 67
(br 77 (br 131 (k 0 0 0x0) (k 5 15 0xb543464ab459859aaa5090d5d4e4850bc571fca7698b56dbf420c6b639929195627b6f29da71b)) (k 6 11 0x831a26091b558d123d8ed325c20282d0c8355c2c46da61ccc54196a4bb6c69c8f64d4d8ca0218e54c65017ea8656a0eb3))
(br 62 (k 7 13 0x46ca755c6298eab48c50cf93f58e6297ab30d93049d5b966db1565994e1fa7caccc546cd12f4e64150a54b4c90982485b2bb0c734cbb9c939216b5b1c41aece55b890963191a71f163550c75292e4869a91cf6362ecd32acb8b1cdb7e8c92ee0e9b) (br 57 (k 7 13 0x36cbb09990a962ddb682ce4698a16c86ca32bd2d5b664bf45596e5d8955ec6c5dc1c2ed591523ccf469976db8c87936ca8b654196a1a46d43177077c86a92ec5808c73e50168a0a176c736d57344c516a5b90d3758e6898ad516a4d9a636d7662c6e42a5) (br 52 (k 6 12 0x2366393abb0bb4186623ca6919a6db42c4cd8e629b646481224b12848c912d9405aa8395ab3059aedb2728b32ed922ed2b42d232cd8e1fa9541521698fd2d45ac1cb76d9a29b) (br 47 (k 7 14 0xbb11e3393952cf6b5976ad55c184854e505699762d5b6fd054c7d0b5dc6b639565dc6d07062a0d435587f2a49b6984586625886d350c971ac9b2ad8e46486c6c60a027142c9d1a7215d9194048ca02d52b566a5) (br 42 (k 7 13 0x4fa1aacc74cc4ba665ab6d230d53f58e4cd015b9b65e98ab30b13f4ad5994ed320a80a3259a1abb23280856b4cd9374d1324bb9c8bb5b86c92ebd2d4b72ec6c9f2c7325fa2ecab21a9eae66308f5569a7cb4c3c9a290a0d238d8c92ee0e9b) (k 8 15 0x6e8b156ce458a0a6dbf45dadca69ba91c6c5dc1c40a826885aa3c6b0d6b347e7a46d23a585dc6cb7908d18289d13abd2d4b7345b6296829b7532cd231057ea369cb4c336d1a246d2b6498e5d953b99662ed06162aea725dbf447e9a7cc6c59ab5a7590b19ca3620cb35b9fa83d1495a3e6c9824ad2347e021b6d11a262d04793e462b046dc065a2ec639524b976a7912951e4639a22a5a6b1166689a65db6e3246cad46501868c128683b460a31cdb2d4a1aecc5053b4d664b8b33758e6898ad50d93950631566b715663847a5db636d76918bb69b0642a5))))))))
(br 124 (k 5 10 0x1216997aa14050d13369b1486b1c28cab6098ed121add) (br 164 (k 5 11 0x2dd2518296a2a90890b04ad50ca98ba0ad112d6095a83c04fd0d392a7e908d13164711) (br 180 (k 5 8 0x142b0c95052b250d5282a2ad124a8da5a919234b5523cc441a64a496668ba3f01) (br 60 (k 4 7 0x60c850d4f4176c526e42a94446a98b01) (k 8 15 0xd346d232c54b8889ea9e95cb43d50642c504159947aaadb6098b0111b3558e7286da4282ea5825bb450d0b790b743064236e02486220638c44771b04e534da2242d13750d5486ec851124d6490a668b90128e9a3760a5e890d051142c68c146a98280d34689bb172f6b20b76ea7a50a4a60c84629ab01dc911487326902edba374bb3058a86aa64210554c8515495a24b448da22832152cb162aa622484d122296c14629d4306434d2f4d389))))))))))))))
  · exact (br 141
(br 136
(br 107
(k 7 14 0x1192245a95e448da992e4314b99b88ad8e562846296ea9354b9ab8fb18abb2e65e32ce59f9cc9e9b6978b72e4fb26ccb2ece62dcbb2e4861733d4bcc753044a7e4f4e6a924439ad4af559215d9b62d47f27cbb65d0c5796e6a96a1b5524c92727e8ea63770878d5845bc7d72a301b4a55594ea96295e27ac55d99683)
(br 142
(k 7 13 0x2b296d0d2f4fd511439fa8aa8a82adb142b32748537a1a8297db4a1ab2adaba96a8aa8a836115bac98559d3f9bd545666ea8a8aa0a463c946282c590a5efb13f6da4297cac59caed64dba1aaa173854ae7e36e8331)
(br 147 (k 7 14 0xb928cb515aaa96a98972c7176e50aaab4b9639315db8c2ad8eaa9725d942c1071ad331a5a525c8b9aaa323046d2e6b226e9fa8ab9554e52d6eacb1635c4e54ae624bd595a6aa8cb541caab2b5731aeb22ad6222e96579552b54b4adc62557697b14989854f8c12d6e25da6e4b53195aaa515554ad5a8c8b53555edb) (br 152 (br 77 (k 4 12 0xb509515ca15a94658b2ce32e4bb1ca6ab1ccf) (br 87 (k 3 6 0x14655b54bb36cc7) (br 92 (k 4 8 0x4f5765a8bb51b2c51b54cf0cb2d576c7) (br 67 (k 5 12 0x916593e539464cad4db0a0a2522c131462b3cc7) (k 7 15 0x1e51919e6098a2d4bb33cc1315221b66328d5348f3e0cb319c64194628d4b63c58dc8c9821f28ca446e551c691851264cf18a288ead393267a46c6691822eccf112c131522144cf0c5af99e94a44d24b0e5588c530497196bb395225f0cb2656a67976225822658a3154a7312b55582284b15d9ca7d))))) (br 87 (k 4 8 0x3146aae4ad2d4bb1aa58b045cb1cdb) (k 6 15 0x314e50f2ad4f4719964b8a2a449bdb6aa2c95533cce55736c69455b4c1356e2639373052f1f2c727ab9a86cf5d98b2535f2655a9593748c97a4691232a1a6ebb246ad4aec6b9))))))
(br 144
(br 152
(k 7 14 0x254394e33fd2b6092a792c2718668f29b58d64959ca60a24256c13c858d64d21cab144a44959763152522582991c6314d73ca9a1cb4d55d354dd3f18a60da48eb1379448cd3052535cd5314a8ae2aba4aa6e644dda532a1077174a54c9220bb6598f955889f204754acd7285aa72c6411295ad5967195e638bb31caf18e5b95ea52c4b54d59a31cb5678acaa31d58d2b2ed8af9)
(br 142 (k 6 10 0x1515044a52da1e14c2beca0cac67862be4c9a19437dab2a895195d840cfa18ee5daa4a1ab2b4aa3613ec7ccad8b6d) (br 107 (k 6 11 0xe2a5c2a4acd33cd519a9497950d295a58a3363292a845a9aa579763e853a869bb6c39906ab2ed8a315428caa43d820d133d4649733d254d996c9) (br 127 (k 6 9 0x1414ccb19974b62cac669aa658cb335933d1564d9514fd064ff264fd934994699c942ed9a5593627eb1659634accb6a8a125c41a4695aae9b32d9319) (br 172 (k 5 10 0x494639526aa4acd19a162d2a4acd3563272a94669aa4898e648cd31e4aaf0bb5299ac5) (br 177 (k 6 12 0x4f51906528541629793267a2574d4f523504d58cb3462a32910669ca63ad28933d9229aaea6e9e9aaa0b36323249dc66c250a6c629f61364997662b267a276afa9aa0b3632af) (br 87 (k 4 5 0x9b5fd3b0f9669b6bb13d49536c9) (br 102 (k 5 15 0x14e5bb6ccb3ed8a4dcac62aed714f491a8319494465434a4f95dcec50936c9) (k 5 8 0x4c8c531df254a32bb394544e555e322ece39ea4a9b)))))))))
(br 124
(br 100
(k 5 11 0xb11195c906cd0a19aaa2a6a8aa0a5a5546561485594b18c8b121d4b92a6c5ca3acb)
(br 103
(k 6 12 0x2ec2d52228d5ab19772727698a8a54a6c5d927565314a89326d0e2ee5eb92c2c8b022ecb548aa2988d63c8ad51a5f1d11d25d72638c1518b92c23b8e3314641cc9f98a329b5d98acd)
(br 109 (k 7 13 0xa1294ad0b598a76b114a2955a588e657aec9295a5792593b040c244ab23cc754d504555595863aa93050e4c4a952b14264a329ca52dca92bd2a4c4b12a4c12bcfa2d4af2c5122c4cb2bcbb8c85b94e5dcc45dd354550453ca58acd) (br 102 (br 98 (k 5 8 0x2045293e265773113e5dd35451123cd042657729) (k 8 15 0xbb23ccb176b131ca8ab2a6a829a89aa447117a579e4819883c9033115f1d4570a244a9bc83ccc481535414a6da1765295e81b0a540b126536b7162cb31caf989f4254754d4b5b196348a3a14a5e9629ab2ca795a242829ba6d6e28d7a5798e12a3290aaaadc5ea94a331c4ed4a42ac59626ca7276912c5771912b4dd3bb0955a8af213e95a3aa6ad432ab638d566226265a28a31ec9326c5189f5dd7d4d1773b9aa5215e5da544509faa99632b9)) (br 83 (k 0 0 0x0) (br 99 (k 6 12 0x1552e44953526e4e16251c95195454a2c52f26c8fa82a37f95e4d5295cab45c92f52936bb1511733143aea5185acc65f1d) (br 101 (br 96 (k 5 7 0x3fc51976ad0bb5194aa131458cec1467f1acbb9aa52b9) (k 7 15 0x9519444a32b1162a126c5e956a512a24d3eb912547dfead22b1d04a962aca6aaaa44a5cae62147312953ba09315565a2b35d2163a8aad44ae628eab22e51d2d4ad51a5c26c98a4aa1d9c98a874b4a82e52238a56b214ab92b4bd5184897252cc54d514a6a5699c651549562bb)) (k 4 7 0x2ceac962af304a925ebb))))))))
(br 140
(br 100
(k 6 15 0x58cb913f270cf47d3d19eadd052b4dd9a33d5b48e5e48cd615267c8c9f29cd720d0e495629b0afaca4e930a129cb9668cf97962bb162cb)
(br 88
(k 7 14 0x4f5334c4b91724f5fe9daec9d92b7fa74988d23e91e578ff4eca52e55a3fcb9958a55db1c518bb63b8ca70cb27d232c9125099d0b254db4cc9f62a176713327d17655aa82c8e23edc43caf64a42b34244a74ac9f2bd9a5b8cd4c49f5d8a697a9db3596db19ab8927505334dd233fd3e5dd272e5313fe56d5)
(br 80
(k 7 14 0x14623aec8709128ca95eb6c5b9566d8b957b5408753662bd5d4b92b533519b6cb0971d89e128a212ecb1ec9b27ce333891518d727d5e2bc955493b0a55d5551ee9a504ff8a89bc5555989334de0e730954997a46b2ca6a527fa7d760da4ad557535572cd)
(br 84 (k 7 13 0x35ccd36c6d9aa638d55c875554c72e59a337227125296a5699866ceec3811b66a95e0ee53b54ad2f4cf2edae7f85b8fb5518e5ecac5e8a538b5c9f66d04679aa6da046b9c62f4bb6d955294952e59a91) (br 72 (k 5 10 0xe52ba5eb345199e33c9f55487669ae32c5793ab1d54cab2851b2dcab9) (br 160 (k 0 0 0x0) (br 68 (k 4 9 0x5e9aa35d2b33cc7334af5ccc45199b61) (br 64 (k 4 8 0x679aebd0faad354394672b58e4bd7657946b9) (br 60 (k 4 6 0x56ae4354e55c9c4638c733ccd2bd7331) (br 56 (k 5 15 0x254255765193abd14ac7394ab3546dab4555a5656e21ab5ac283a5e88aba86d2f54a729aab9) (k 7 14 0x4aab4a53942893a3349d25461528ca6a95a1f6bb4acd72b4529aa110bb27d2a4e95a254ad329aeb29aa311766b90573511ae2547d604491859a48d4a6a811ac7584cb5d8cf4fa5428c7f25d3e6b95ed517663a56a53957331)))))))))))
(br 152
(br 88
(br 92 (k 5 11 0xcd2f4c51223fb2c6594e4b9f64daa697cac24d96359f6c718e5e98ae514d4ed96669cabb) (k 7 15 0x9f1967198263aece513e0b29b5d84891e55b2ce5354c74a86642d65aec9127cfa62863a54e3314935914a8a87d4f94262922334c7214a52d4a131656728cb304c7314e5b49e42ec711b52521515668fa4a9aa6098e62a6466845b347f28c6695ec10c5668d25793652a0c6096a6396412581669165196a6399ec61e4aca2a624799ad8d22244ff2949b26acd26656315ca89))
(br 80
(k 7 11 0x4acc53347738c3e95e6693e4bcff3365672a246698a6aa64729776915e26ce3519763ecbb28d825e84da8c951767193767658731ac9311d959274fb2c48a8c4d93eaf29aaf9329daed9a1dd6132c97cadaeb91964a8af6a98ad28c5356f24ae9a388d519a9f53497cac65aed8329)
(br 76
(br 92 (br 99 (k 3 5 0xfb28c2a8ca6296abb) (k 6 15 0x17909d1f6b8d55396ea3136af16a4a94abb09f5195e95b8c2cb04bd16a295764ab3caa8fa268fb4695d27c5923aa8ada9ea056a2e2acd54d52a92acd0815d9268f9564a97ac5)) (k 4 9 0x14daab34cf538914ad1e7d224206968f98ec5))
(br 72
(br 148 (k 6 15 0x394fa6aa87415f48d322314cd2a2bcae23168ab6a3b91c791dad8e3938e23146a9766799a62e44ca1e866994553551ab9) (k 7 13 0xb7234f27d0fa38c79ac9c4c5071316b269135316c62d5ca36ccd4be568909f29c9b2dd9a3954659c930f2a32deadd0e6a57cafa989519a72a6ca72bca3918bb28dfe4dc438f2668f44d8b5559c67638c6797a9b1ae8ea8e5eb9))
(br 68
(k 7 14 0xd531457a7cff4ace512e93b1a3887a5286696e7199c9f9589badab4cfcaeade519595852966d0d3b8e87b2bc5794a8e96ea36b89f24ca70c135cf24392a9eaac9b124a30c75194e3d9564dd9c558f64dcedcab9)
(br 64
(br 148 (k 6 13 0x2bc2a28ea7ab6ae38fc88519c78f0f6d219b454693d25462b34a3d28d7474c5133b3a76e5438e2b9) (br 92 (br 180 (k 4 8 0x1376717c4dcec9baec9f35c51a5f1d) (br 196 (k 4 7 0xda83cd55f1af2f1cb2313f43abeb89571d) (k 6 15 0xa8951c78cd2d55138a4f3526671cecaf98b2f1cb23027d1a3c96addb5b3548d1d6693b54cff48ece4ed239e91d97e6438ca350e6aa9a763964697866d463bc9))) (k 0 0 0x0)))
(br 92 (br 74 (k 7 15 0x25cd726d1d4ac3d95651aec668971aecd2881f526518f6512ad778f13633523b0a7a176934ce575b09f5da465192ea532666c9c2d4a32eeb22d4a3348a31c8e535cbb28804559964ccaf9ea5633d3633e0e1131e52a4e5847726d07c98afbc87758507af8cd9588432d6a4d9565197619eb5334a331c67956bbc789b24cfb2aca32eeb62eca352a4e61) (br 70 (k 6 14 0x6566c746694a9395e9f35c4d5a561465514b55e5376689e35aec5d89b6698e711567d8f671976c1) (br 82 (k 5 8 0x24cd71aeb531c3edca4fb04bb1aa475ae475c65ba8d2f) (k 6 15 0x4d5276692e579829f35d1d18e60b94559c6c50a372a565d86299e668c5274f9f40af439f53e5391e1e52e4d9b4394c53caaa711466b9566793eb5)))) (k 5 10 0x5da96b24688d21cb5349c44aca7234f27d3143eda529))))))))
(br 148 (br 100 (k 5 10 0xb935c97a831d49c21e4a9797229ca9584715067a48d2f56a6c9e8b966a5ebb09d3050e3ca7acb) (br 96 (k 6 12 0x4f4a3334af49cff1727da7a92aec1b6af3fcb9bfab43346697663bfe4a296ff49d5a9e89f0aa912b49eb55737124a569738d24e8fa762a66597651ae5419eac2928a32edfee525e2eccb669ff2b) (br 80 (k 6 10 0x1ae5d91d514e2a6b1457850e3ad50dac0b22c5bc897a7f2b13b4348eda32cc53346527666cd6c2b92b525) (k 7 15 0x16135cdb282408e33d0e54ad453351da0866a8a8ed052d1e502254cd36cbb48b146aa7a274ad474e519e66994329c43d17a729526798e62cb49d9fe8eda48db089d93b516ceabaa73d3036d1467f9c6668bb9dada8ed8502145c8a5a3551b79574669ca628ca8e94b28e5a46d8451561c8db522246b4db4baa6b614aea2b9)))) (k 7 15 0x579fead0b2229caaeb1452ccd5455f3fd5992ada335594ee7a79624ac9254f5635c64e7fda424ec523ca72bc6293ecd9ea2a4f4ff56942a90af4ee7a24b27634ff568ff95a242c4912a4a1669ae2bcc793a3a0814d51256cf45495b55284a994b91a0e67c953649c5351292942cd47526305960cf92b34b14bd3d31576c9)))))))
(br 99
(br 145
(br 138 (k 5 10 0x14654912545394c9622258294ab453d9a619397f95593c644a52f4e5fe618b1a299b25) (br 136 (k 7 14 0x3ecb324c9b51ce31693e696ae95e2d4d54dcc438c9332c9b8095a32c9b3ee56304af2572d5556351d3998ae42da62ce42bb1657ab57345056bece328d3212e9cab4c57c890beca3548871cca9262a2a5d3918c9ca64cf5cc7450e962e447572bf2552114ab16585c90731116a1a3d472716a28a5ab2a4aa1c4ad34a5b3c4aca57229494a8aad2d5522b4b97c894ab4832cc654c451ae5822632b52d62c3) (br 142 (br 100 (k 4 7 0xcd2fd212f6b193f9797e90acc4bd0e66a42c3) (br 124 (k 4 6 0x3cd443ca5e66a04669473118b21) (k 7 15 0xad354cd10212eb7a76668e56567319a8ae4890a7aa253d514eec75d25d394b4b397f6f5ccc541139a0aa45494a33d726a8c332ece278b9354b52a4ba30cf226ab92a4d551887264b92a57e605272a65f0104cad4a93560321))) (br 128 (k 6 13 0xfb4ac9b24ccb272c32b6c594623c8b28d937d99727089264c52bc6aa6e6226d2b53d31618a7cf5354bd374e53f197472ba659c6a3d0d4b93c849ca96296a50a31e69697a6e631f) (k 7 15 0xada5cf52d4942c5615ca4b39166c925ac1296a6abab0983291ca418b99ca573111f24d4f4c4f62991e2b6ff4c65e0a5549925c9ec531627c9728f0a79329aca97a67cbd8627e8f8adeac5b1ccf7a714cb124ec3aeedda3ea3a3c93a9e989673d93b5dd2747e4df611eddced3149dc61069b22cfb56c54973392ea4195ead17245b95464c4cd15aa525693a7228dca56ae456be59719)))))
(br 125
(br 157 (k 6 12 0x4852510659841d0481585215492b2b47b12ac32cd7221c6b0c35995321335921968358c654308350cc36692a15ec5324954c6431d) (br 147 (k 6 13 0x1314fcc1090df48b4960222d25568c13a8b95da8c5295e5c8a3c650547d1db191f58f264046b474bb519ccc997b23b6bc18cb5348f4c4c1b1a0c2b5626498247572c323a98a9b43) (k 8 15 0x1363d90e476f6a5ab6b318c73262908a0a62b0d64ae902a0a629520264a63213363b6322266a2b532529aa729689aa73635b586528b315ab926d3d415152968a202a50bd80a329b0a341536b0a32b9988b93259a2f6baa1c6b28a9aa8ea326a953363b1f12d56ec618264b0c28d53aca8a98ae4cd8fcfc94a4a90d0c2aec65154f1114dd8c465251531f45536732aea62e45c9934d14b5c96331454c14fd862f69fb0c64b351d418b9514cd49498c76872b)))
(br 113
(br 143 (k 6 11 0x131484b124ea28b998893ab5314ad4a2b58628aad1ed371105919e5616254b35069cc64a299b152524ae628c85cd8cc54ae231d) (br 147 (br 138 (k 2 2 0xc123af9) (br 142 (k 5 13 0x16980a829ca527cab4c53341f5551ad434ae029da92949f29ca22b9) (k 6 15 0x5cd434aca58ad958c12c4a4a8aad528c118aa92eca3398658f695c05474e4b1aecaaab5722b48f4c5864c5392b53657c452515e7c93b2bcc3588589332b52952224a9669554c57319))) (br 155 (k 5 7 0x2328ea236313154e2290a2b4b23a5c91d62aab2b) (br 157 (k 4 6 0x9ca7e30cb995c65451814865f1d) (k 7 15 0x8ce1d9b2236b2022eca7a7a98a6e2282a426ed3966d8b22e336308ca031d416c75b0a598a8a2a45063290ac59a4c430577a79634e52d98c45455c8b9242995ee3b2b0c528b554c425e6261cae22928f98ad2c8c898a9f8b2428eaec8edaec6ada964c488a434f5151d95d1c21cc34c5630a6ae69e294b198cae229299a4ad7b5be3a57d0c8c8a92c59a8e83363b2b4154b5c95f3f)))))
(br 149 (br 101 (k 6 13 0x232a55151d03c912a51f545242ff12122632cd498cd3fd063fe86b10afa4e62479273148f12731888b1a7e930e7538f8bf12ecd8e91d47e86b905ca94e6a1906c1) (br 97 (k 6 10 0x15123ac632a50b19f9822c62a52ab44555264a6c1e49d4b5522631958a545b858d344aa1d29889fe2631149e0a27e7b20a47a3ea514a58cc6324c63ab9) (k 7 15 0x152589728ca9488d345897d64cb1c651d5ccc417319415275b15b150832b4a63da8654c315572dcbf39d8d431529352a8a9d8892551920c9350dfe18aa9264ad2fe3aab06b529064ba2a17a9911a49a3ab99891d514992a5569b))) (k 8 15 0xb9398aba7296ac72f599062cd3155d2d9bc648c92a62c845559d1ae329098b2750c286b94c4a94865f1d0ad0f6a59772f88a4a25e5d956ad2629fd3d618e8ad2e456ae70115a55c763e262588b15499319484294f94fe331f262287514c4a997a431d0b947e32464c1aaa3aa1c9e762b5312e4957fb0c9ca622952788a4a49ccd9088fa72b92c60a8a96649d4f2e4cd9f8b39b824d0f114951f23eb9334519724a99a93c7686172599067cc644aa4e90c76764fc4c5354952747d53589825ccec2c4c18fd0dfecb)))))
(br 87
(br 145
(br 109 (k 7 14 0x22c7b1538ca2a38ca74a622c308ca2a514ed864fac488a2a8bad4509625a92254b54a79869892e548569124cddc93af7a3634b1889018ba4a494898ab04264892a4b111254ce49f286322a5193e5258e9398bb34244a912ab18c96f64d7f50d4f4b53f58cc34c602609194962abd) (br 100 (k 7 14 0x2527faa71929e9dac70713aa29ff1d0c5a7a769383da742c6de8f54d292e632a2893a4d7b1cd631ac8b8b8b9335212fc998ebec2c6b3a9e2c6776f1ac9329e32a296b23e2e484bf8ea6c458f67d951504c14054545e7a3594f3fc439331d41d175f88cced434dd4f2031d3fe42b3) (k 8 15 0xb923afb30c314bd2e4bf3044651d61c9cd6464bd2e4c12d86196eb649d3f45b8c9b28c41d3f5bed64851dbd8b60f2158b71941e7616d7b4cc8bad921142409727b10247a2c8ed6d4611eb5c651541c5c962a34d9194a5474e5214551d61847c64b91195ca431d45df6cd2423592a3057e584205422e49d5994e419ec2e4a193927bd9ac4c8f28ca2d46284b9172cd2d45a90224c6b5c952b34d84ca9b6b56cb3a9f3b1199d9152e4b54d93745c9c5ed8b56d3625ad617259c66776f2aa598b645cfdc6d5)))
(br 125
(br 100 (k 6 12 0x24f3b4d54d2429e89322c83448bead88b6089dc84872fd67175042ce7694a9a19a58cee7e535414a64e10e5face2f1912624c4397e7bad8a145d3340459d2199af6872fd671d) (br 102 (k 6 15 0xc51649b23d124aa7a20c39a66a1cdd424c495be93b4cca9b09632122ec12628ba0a60ae42c51e23cb14fec22c57319) (k 7 15 0x284adc5c90c745688bc850515250a7f112424ac058a5a88ba22a322f05222955c97b58c8accd534ed6e5eb5cbf304c31154851724294a4b01445825896a5b8b122e92a63015e8bd484a12d5116b91949d86db)))
(br 109
(br 153 (k 5 10 0x2625090a58c652150c42a6b05474354892fcbd8090145672948bb2fc5e97e6aace3317) (br 147 (br 161 (k 4 10 0x2fd424a8c156913114f5252731722252a431d) (k 7 15 0x14133ab2489f2a3b2651c646ac451d14256911aaa7a38c81355294de3252537465558ea2f5b30661dac4a9422929bc455a446aa92a0a30d6b0fc5364ca38cd4c17ae31cd5330d9314d6b8c9558ea2f3b)) (k 5 11 0xabca52d4d5371453351dab939b1d0c166c12c4d7354bd80993a4a722ce333b)))
(br 113
(br 131 (k 6 14 0xc52dcbd2ec62cc5292645db050126294b34989aa1ac8728cbb809f31d04794f312664fa844f8a52cac4a96696613ed55c8a12c4b95d898a4a89194952e4a95e89cac44cd4254b3587191526a98315) (br 153 (k 5 9 0x125669ab154742ecf930e32629fe3e63a2ee2b27) (br 155 (k 5 14 0x49e325491958b34b324e88a0ab92dc8c9625caec0cea1c9daabf2f4ad222c10adb271150e4ec5) (br 157 (k 5 11 0x2959a59972489765ec64c118244a7e2aa50b34bb2e4bd3563262a3b27) (br 161 (k 4 8 0xbb8899a929fe8ec9d05) (k 6 15 0xa4dad3d22a66d6c6b54c2b5862b635957194757256d7b2ac6b5f9765e911495156085dc648cd6d1d668889fe9ed6d8a18aab5ed5b26cab98abbb984e59a6ac652519a6ac56a727))))))
(br 97 (k 6 10 0x80c75054444551d4659a64ccc64a323255b54ca394a5a2c62aa1c1c9e9622531966a3a46505939cb3b) (br 85 (k 3 5 0x93b5cc141cff) (br 81 (k 2 2 0x45d07) (br 161 (k 4 8 0x4a5398b8d780a3a83a22bb) (k 7 15 0x9cced458b9fed511959c6b22ca2cf49dc84bf8b91916c6b4b52945cbf83b24d712199aa641d6345d2762c6b142609628309950a327c9195c963330b9999275b22a163338bd4d9a4f52724e832428ba0eb30c13e62e4b5298385fc1cf949e328eccc9996660a0f63266499675b0cd2fe2e7fd4d9258d535ed2708ca03174967a14e425bccdaebb107669ae9b)))))))))
(br 93
(br 136
(br 139 (k 5 11 0xa1ae49b49cd714f2fcc158d724d98a25aa5455aefb1964152f4f5af2b232455aedb) (br 125 (k 5 8 0xad15a8eb2cc131490a7ad718d2149b52d9e62cbc2e54a4b92f98a2b2b) (br 149 (br 107 (br 189 (k 4 6 0x415264bae490a7aab14d4552737) (br 147 (k 4 7 0x131294975cc149bb6d21) (k 7 15 0x55aa69ba52314e64152f5cd5ca9a6e949726707ca04732e6ae7f25c4a4b9aba5e9bedca9a6e41572949534beac72aee39586a98b94dcabaaec79f26ebb8fe242ab1ccb9abe4c28705ab9299e8812adb787))) (k 6 10 0x49c93b2c9694749d973147449d3147596bf18ae524e32e6272b04484b14bd4f1833112b27475c6c329e94a5e27491938c198a3adb)) (k 7 14 0x24ecf4f5612c6a989528d594854b2c49150686cb242978954844c98652cbd8a1753d48497a42c36097e294b165b8c61850d2495315314643e51956a626299c7f18a2c4b598a3291938a1c9e3a50daedb1728e8a19c6cb939ca679ae49ca1a4ed7475b737))))
(br 138
(k 7 15 0x52422f6354692cd1fe994a4569367f86baf4ff2fcc338d42253312a27fc8493a6283a5e4dce34a6567da66a11164ca459b1904a9466da455a4c8cb5096a66be42b652508cf8ca42a907fc9596494595f94e598a0ca459264a914e59d2498953553e898a82133494d4bd2c32194b347f89f3fe527cb2d421f2a53fd5ac11367f98626ea13fd9ab1)
(br 139
(br 153 (k 7 15 0x3e47cc74909f2609ca6299ea518b4b51d3992d9da4eb19274b5635f98249d3b72855195352d4e56492758d0562ae44dd29516a24592960b344f5292e4cd15ac52f5f217af9406b6464b913af95355b528f92e59e2e4ad2f4569bd66d7) (br 109 (k 5 9 0x13b90855cee32a515294a728ca425ac748093b8cb5ccd) (br 125 (k 6 12 0x12ab9232648a7d4d8350c8092b635c9194859acf26e5595926602549625c93d33ccd8ca9449d2654cc641946971726499ac114f58cc1314c95ca3ab3) (br 149 (k 6 10 0x1cd724da7693a3acb0f925d075ca4e8eb249c9626093d4e5f22e5378c97b24e52cd13d335f20cda1be529464f6ad94ad7) (br 157 (k 7 15 0xde6798aa519e9b14a8c9f2d749c6786494c9d4b8ee0c5ab862d5efec9a6e533f956304c92843e942669929b2ace633ca519e7cb5caaa932741d4c669ae2aea62024aa92a53e4cf2c4c1324c5418a139d8c69d375fccedb8adab9674bec693d0c9e9194a8de2e4d6908a2a6e679024ba6cb1962b96498a608b947491658a5972675bdaeb3) (k 6 13 0x67a6c9718c529ae93a8c2db4f5c8916bacca893a60a9609ed7db94f6ddaf69d7f4dd8b29e9bd2ccec389ca3ab9244a5336ae4a5394864f43))))))
(br 131
(br 140 (k 7 13 0x2aa59d446499661cb433c9729cc34a9628299b571665b9924dcb96698763262584b15c992618baca4b966ccc2dd625c93127699a849113129542b12e59a56d1d1633b4cc4cd4248b3498ae596e32c6a79299783395aaca03514b676db) (k 7 15 0x1571fe66ccc968cd99b8c6199adb2ae41b26c1b0e49a672b0b14054a4d99266d2c18662cbcdb336764ed37719b727caaa6e67a1a561459da5696a72f90afb8d2b33d3b5ccc54119701326c619ae3163a1b6ccb0bf254cd36ec72bc385fa863598a6199b2b19b3b1f280b6eae0f96da025c993434dc80b8edf1d))
(br 130
(br 146 (k 5 9 0x504adac8ff94932c14e4b499f1914a9899a61982b1) (br 140 (br 103 (k 1 1 0xb9) (br 109 (k 2 2 0x49ca9) (k 7 15 0x136538fa1f693a6f4d25c9993f3108f5b508a1488e33fd625cb34e5142aa9299889d9389593aa525d3138d367d850aaa989673b49c98cadfe394ad1cc9b40872cc4b3266fb5cb2c508bd2b56f59902489729394d959864ad964bdf6d7))) (k 5 7 0x12b3ed67167370b14cab29ccc5610b1b349d3954349)))
(br 140
(br 149 (k 7 14 0x4c962cd26cd72e4264912c59a17aa1658db3ecd72f41268b50962cda68cb35cdb4cf26a527697850932cd2e4d749d57a6a667b09320ce3a6a66970db359634b5574beaa32cdb5092f485aef92ca728bf2552f14abab34db508c34ccd63e8cd08ec3abebddd4db60d2faad6c334b12e495c2b2a334bd2c4db2c72faa9cb31) (br 127 (k 5 10 0x14a4bb34c34bc909212c429d66ad9066b649c65456322d9a3346b485af3b) (br 125 (k 5 12 0x1664d8de58ae419aa79ae9b21531a99cc64a752919e33dae6499b331ae5f9866499b27) (br 153 (k 6 15 0x94d6c64be451a42cf11672cc42a694b5d1d2e4e32c4bf172c9598cdad8db38ccd7c9292e55367cbd61) (k 7 14 0x1530734b6a694c9ca892e9c8cd35ce54e6ae0d6d72c4c94e86f1929b334b15c957948b909b669b66b90659acf53b193d484952c4db324cd93cec93ade1936b89b679b6b370c35ccdabd4d7319a98d8cabad7279dcdccb1865f963244b94e59a162cb2f4bf36c1ed31338aa45b364ee3)))))
(br 127 (k 5 8 0x4bd2199b5c7c972cd266c924e98b2c4c4bf6298666a42e3) (br 142 (br 125 (k 5 11 0x284b952a62d730cbf32c4bd7280a42cf1315cb3426d011372f2fd66c9) (br 149 (k 6 11 0x202a095264d6c54972a5196204a1245b66489b5f95797a420ceb966be438df25593294a0255d334b57331) (br 153 (k 5 11 0xaaaccaabe4cf56c80a4b8d1f3a324a80a15354c561) (k 6 15 0x215314d56115556d4314fb98c5405374956653e8661deca793656d5c56d8e5f3b32c50d5b94850a9e92922f94864edb1f2a0a42808db3365ee3)))) (k 5 8 0x5292e67ced35143948b9ced439b8c371cbc4de5ea6bec9da62a6a532b)))))))))
(br 81
(br 153
(br 97 (k 6 14 0xb556c8ad2c6b16280a325ca3a10a93a7ea3c651547646585191724eab53d8f89d1724ec8d2d4a450a63194560ecb08f60a3254b3c2a51948a728eb341cc8f8ca3a8a91d4664e50e5edb) (br 109 (k 5 10 0x91cc45562a8b8b1356332710545d22a3a724fb342b4a548596549f25a99b1d16e6696ad7) (br 101 (br 107 (k 5 7 0x1278ea32224a53e62eb91aa45d7256acc5653980972b5) (br 92 (br 139 (k 5 10 0x9133e8727c4392c8093f812536d71ccd4745099b27) (k 6 15 0x246aca8eaf90e94c6429eb3a7e72d74973350e9ca4e47ebe94c741c6a52ce330520aa3850af54d91a5307)) (k 6 13 0x8c9827c88ca02bd304b1355233116a48836912875895952529608b530490a44d23984a50e46902c13549cac4bf3e9193054b270f960a329c96a3e5191c56250b34252ad2fe025a8ad335f31d))) (k 7 15 0x35452963475175c9fe284b93ed9a72afc5284c443225f71d2032923b2347d175c8b922dfeb315b52d72549665896a458b92d59a58d7a22cff5f95551cad4050760b8c60a428c91d7c91d29566cf0b53599ea59162dccd2b49894a29632a6ae5f6d7))))
(br 147
(br 113 (k 7 14 0xcb3342aaad295825897e51cbf4e4ad5cc45254845e85ecc5069295a306ab15172589525695d524a96097e304bf679352449b90a4b0117a5f95b668bd58947404915cae62f4bf1965fa023ab5458b6ec71916a56d43252cb2fd722e59b1d) (br 109 (k 5 10 0x1295149d32c61956b52c45ab54cd0ab8c962bd24a508aac451751d5ac1) (br 125 (br 102 (k 3 5 0xd516235e6260ae545) (k 6 15 0x2b60290887295625ab2c992a40da408e29896248df59650ae45caf4529312857290952bf094c551f45ca565972c11192e6ea36a928eb0c4856a0871d2853552d72d7)) (br 145 (k 6 15 0x2024894b2c5213fc90c6515c593d554b927b19ba87fac4bf304b93688bac4cd2f4bf305062e63acb23290a2a668da8eb0c8e88ad1c9f4e51d4057ed50a95a97a6095acf) (br 101 (br 169 (k 4 5 0x1631147ca393f8f92967d2d19) (k 7 15 0x2acb94a4ff24a98a9e8fb167fe4c5cb86c5a527fe8c8289899e60df490a8475889fe8b921294cf8ed0c60a7e51ccfa5dcc88a2e8e8bcdf4b9514ff1727fdd6968cdac90a3a41542668ea5f4b95258b3fe968cd8caea62a4a0a2855ac297e9e8198ea50aac51e228faef8ba5a335b)) (k 4 7 0x2b48f2fc1dc7f8f90aa5b5ccd))))))
(br 159
(k 8 15 0x20290a328eb6cb308cd8d9a52a8a8e97223adb1ece6e31536fd495aec24a55a9e911474cd159516228e99acba191d52d1959865a86a5916cd514156cb2dec66799b1d71c7c80a8a82a4a908b930ccd8fbec2c267a046527529515866a8445964cd3d455c85cc64949737753d45668185396598666ae5458ec8c65a0a32cabb18555966a9ae61c553da59255542846b65850b2ca761c651d2cce53564619a619531d48e86ff23232c998e9254552924a52b6caba994f304dbad8e333498bfcb9a5a862b6a1b6d8707)
(br 183
(br 139 (k 5 10 0xb6b2c5cd8365b5cc1d144e596cd19b6354c52a3adb107265726d99e58d9b23) (br 131 (br 165 (k 4 7 0x1313fd964e59a67c8d15) (k 5 15 0xa2a5a9c99ab93fc9d65861a3c735149d6d99f2345419ecb6acdb91a2b5338d43)) (k 8 15 0x6726d5f35c9f09fc18d757d56b5aa6972cc94abe4bd6e968cb2c52d5398a8a2e58258d753059a8eb8c172bf4d8a766982619113059e17311484cd26266c648cc559619b194551d6d828586988b6b2c995cc4461c7ccd23f15a5c8c9ca8a9e94d4b5414f54591861c8c2335eb627cbfa793d23ac7cc68e32cbd304c333696a1bec48d5353d963e686272669314a521305966189cb2cd5918f71f129524e34e63f43a5a8eff)))
(br 189
(k 6 14 0x1394852d56d5319aa2a3f232a6ff53c24d6b65957430ff516467199696a9e8ea868ac1d170db91aa6a1cbc88a2a196b935ccd3ee3e197294bdfe32e334d78fab667b2cdb8ba0e3fe474b)
(br 195
(br 165 (k 7 13 0x294b9131263053e5971f12f5c93165c4433421d56cb62d298fb0cdb0cb2f4c130ccd8fa86fb06acc4c31964cae6229099b230cd2ac9ca7acb30c32df294c8e3eff19a242d726c87659b633647170c1b2ead90135b2cb336ccf91a2f07) (br 139 (k 1 1 0x123) (br 131 (k 3 7 0x56d966d99f2338d43) (k 7 15 0x41a3a4b2ac273cb0ec5b4393f5f28f6b62c51d96529665e9826199afb1832f4c34394e668cf5b1826786d99f6154d86a29453563a185392a5721731966c8c5f4e3b58e3c592dadd0ca3a8a96b164651f5ae46a9bfc485c65f96667819e9b25926e32cf1638cb333c5bb5aa661a8646511475b72f))))
(br 201
(k 8 15 0x2468bb6ccb3ecab15b26e3e136e397a2e4bd176d84f36e467dedc979ae9aa5a8885ad36bf30ccf1364c5196190e7fb2c61a3aa2b6e461b656cbdc632e865591f7d9fc28b2354ce38fabea79fe83a2e38cc306f1fc8f7192653ab6db97e7c445b6354cf335c6139a2ada58662cb2cc5c97a6099e6684fcc6d6e38f86098666c7d437d84c5294e59661c7d4f50d217f89cb2ccd29f1149521262a7c0492c564629ecb33cdb1721dd966db5ccd8b821cff6599a67c8d174560f4b)
(br 207
(br 113 (k 5 12 0x3344551d66982464f9515014451d6dcbd4f22a245392b63f4b11fa5bfd07) (br 109 (k 4 6 0x2968ecbd07163ad931514c3474ff23) (k 7 15 0x29e6b33c0f8e655aa63f9394a531a49635fcd715917db9854f4da0cfc1b46df99d531fc97c5c7c36982ff41c599866785c9aa7fa8aa0d752d1fe8ece48cb3515658a7ae4445aa4ca0f3116747d968abfc455fec3186cf25298b36972313948d3d8f843a7a2eaf9ae47cd7445151ae66c5e96fb)))
(br 213
(br 75 (k 5 10 0xf9444e319b233ecff36d071b72f1729199e6d99b17) (br 63 (k 6 13 0x3348741cff65b36b591d30d176dc8c36e5e7fa0ee30b4b2ce38fa5e8bd0c8fafeb3a2ea1bec10c7b8f91f3364624697a8f1f7f9232ad4336ce383a2f4b) (br 51 (br 165 (br 139 (k 4 8 0x6b1d8e6a9b2ccf48cdb) (br 131 (k 4 8 0x876596667c8cdb38d15) (k 6 15 0x12350d1141491d1d5f3ecff088dd41fe80c8d6b54d1120b17a11369e9b43999a6b9ff5f6596b12d53719f71f))) (k 6 12 0x4bc9357d1719eb587fd7483a3ecd4e5156594745c436dc8c17a9b36e5e47ea67fa0ea7b8c316c7ad6cb8fa0e8bd0c2e2c2d858da3a6a21afe2f4c13363e8ba86fb)) (k 6 14 0x14b8fa2ecb196b5ab65390e5fa96619636799b2323ea5a868b99a6ba5efb30653b6c1b76397a3ee3))))
(br 219
(br 165 (k 6 14 0x19ae336c19c4f27c7f25d96599832adc71f0cd8fa86fb1c665bfc122d5586625caeea299a8a894a72989ab1f7fc8c668b9274ff91a2b0714557d6d5dd966da4717) (br 113 (k 5 9 0x83a0a8a8bd2fcdb8ca432f3fd4314757d964d9571f) (br 125 (k 5 8 0x5053d2469ca7b1f15661d7c9ca7a4f6474745d43) (k 6 15 0x475ab2f2628e99a335aa36ce6a293a5c9ff2345cad9171f2ac535475147fcf46acc646cb2b697a2e6da0f43))))
(br 165 (br 75 (k 5 11 0x12d26266b04e311f98a8a8a99b2328a6099afb24655a0a6bbfc6babe6dcbd070cb5c99e6d99b17) (br 51 (k 6 15 0x454c348d43246619966da87114142662292a2a82d1d5f3ecff086182ff0dc9b659ae679bf57eb62626bb2d663d8cd272ff918b92f4c1335f71f14553cff91a2b071ae31eaf8ec7354d96919b717) (k 6 10 0x97a3f312e4c335cff24a50a7223eff3ed0745d3e23e60cc471ae48fb0e022467d91f7fa0ecb24683a2ecf568ad47dae7f))) (br 63 (k 7 15 0x97a6a96d1c2fce54d986678bf30ccfb59113351d4551922a66a3b1f1395c93b07232ff6588aa2ecd30d1d515b7232ac6d8c162d974309b19f6b36e5e4be867fa0ee32329ea62a2afe32cc130c61b363e8ba86fb) (br 51 (k 7 15 0x66cbcbd0bd97a9e19f2fad96c4749b97a2cff0c1668cd2f5371f06ad1c434d9665ad9f2330c4e68ecb93d2728ad1d9791b4e28a9ec8efe4569e1395163f2353d477fabe48d2d4751583b2c57d4756da362d9661a0e8bd0c2f49d5165e4bd11a9abea1898d1d2f91a2edb26adf95da386de0c86bf8b92f4c13363e8ba86fb) (k 5 9 0x19651c47dddb72316b47e46a3bfd4314554ccb919c6a1c1d171865145eb8d4724db72f))))))))))))))
(br 147
(br 75
(br 85 (k 5 10 0xd535ca753256416a6cb18cfb36c6b996679b69322a444ff405825493ae3) (br 103 (k 5 14 0x246218a6b9aa6399c6cb18c2b5c67b04fb049d324bd65a0c4f9528b05ad6d532b5c699a4c9b) (br 107 (k 5 10 0x14e662195312ce6cb1ec54992831725499256a4c9b18a5e96adb) (br 79 (k 6 14 0xc119c7b13a919b64cdab1fc4347e96958a64cee60b63315a53a9881418b92b526cb047d833352d96fb) (k 7 15 0x285722e4a18094a9090224648d2643ae5ca6a94b4f521649015e98a40491c449e92a82ae4c95a850ae4c52d4a54859a2d4bd1c69d09d38c8343ab421d5a7d0e5ac86dd4e92406d2a533421e2282ae582cb)))))
(br 51
(br 101
(br 102 (k 6 12 0x13922e5254248c85290a9926d510695926a9a3c92b8d626184326d7f1910558942a4a5298ae427cb18aa0a94a2ec1) (br 114 (k 5 10 0x15a5e97f01242a4a32a111947e025090298922b9324218a6318e641a46a9986c1) (br 96 (k 6 11 0x2b4b92d4a12c4a51fc30c91568c91ad055094a8b242928c927562829729e94a38d428f087325425c94abf02991e870a6a52e666b187f90e8645cff4564621cc69f) (br 72 (k 5 10 0xad454a514ab122258a54949934b36d2108ea24795e539809425c992b5) (br 69 (k 4 7 0xda99a468aac4a522280992b5) (br 66 (k 4 4 0x485292430120250992b5) (br 78 (k 6 15 0x2e53922452d7555495415725296a6ac4481484495594e5918c8958891928642b12b290962c91125fa42588b92c449d6d4a52d2191a7f01) (k 5 7 0x12115a4754301142a4a6226d2352e22b922280a569cac45699ec9))))))))
(br 103 (k 5 11 0x2db0d3b1ac7309d619ec2b4a561a0c35a3c2326baa58652a2c3dad645a4699a4c9f) (br 79 (k 3 4 0x324c518a66982db) (br 107 (k 4 9 0x9322aa5a0a90921549ca5ab0c6197a6696adb) (br 97 (k 7 13 0x20aad294bd0f956962a9116c12d4bf142809622b5525e8156228ca75720ca2ac44ff15a50953156087cc75155ab8c29a9f9f3115494a7fa0282b144a62a7ca4614258b8cff4a6328eb34e513f48e3a2a7234fd4d3e632c9) (k 7 15 0xe345cb5274ad0fb549623296a4eaf4668958b687256a5b342750e6b1cc5495a7b718871c6d532423260a84a971b351641891a9ac917232a8acd4d8445212f51971aa47ca42929629d22a88b05b6bf24c8f))))))
(br 57
(br 114
(k 6 14 0x20a90a96a118248a3242916a527ea699e9d1ae52d2b54c95c5c4290649efc5365aac9f1535cccf65a769b202534a55497260992c3101484b94c53f534c1659866498a535aefb19e1ed3723)
(br 96
(br 79 (k 3 4 0x22adb324cf) (br 85 (k 4 9 0x1232b0a5276023a90621d22cb36c24596cf) (k 6 15 0x14b1145423c875296a5c84394b2152c5717c7f50b2cc5324d5186db0a565b3c4ad233250e5c96a404c948d3a54906284a945895a1c836d9f6bf)))
(br 90 (br 100 (k 0 0 0x0) (br 124 (k 3 5 0xcf27cab26cdb) (br 136 (k 4 10 0x9b9054851fa1aa6a5b2c67b0c44a2aa5b6d23) (br 92 (k 3 6 0x4752345d4941531) (k 6 15 0x163315754fc9d1216593e5e97e629ae7198667a462b2a5b2cc527cd730ccf8f96933d238bc049ea02a9))))) (k 7 15 0x2f4d532427c6d9c77f1f8e3298e33ee869791f631116297a6a9937518667936559ae7d9b66a9932d043b14d56d9ae4999e36c7b55cfc619265f9364f9f6559ae059809aeb9658bf35ccf27cbd2a52330d926d955404ab27ca520499324cf2a5aa9d038cdb48e2280a0ac5548c364a2c6199612a82ae59e4f956529926d9aa35cdb354c518655cfc8b3255291))))
(br 45
(br 69 (k 6 12 0x13ecb30d9ab1080b2cc930cdb58a742fc8f2c49b71a466d92f1ed86a9152454f9619366b8d73152235dcaad246499fe71986b51c649986ab) (br 102 (k 5 7 0x102a927cb11b64f8b165d8c8c864aa4b5a09637513e55) (br 114 (k 3 4 0x67b0c64b2cab) (k 7 15 0x12333cf92224c962649f22e4b1324f9de8893e4cfd59e4918c9679f3751927ccb53f17264a222ac7b35cc348e02909622c62a9d27e2b5014ea1444a2a679f20f644a2acb35cc9354cf36d3a911864792638c8f4d89b23e46958d57d93e559b6a9))))
(br 39
(br 69
(br 85 (k 4 8 0x55d5b1c66a9af2b1863dad74b4ec6bb6cfb) (br 103 (k 4 5 0x1524e94ae313a6497ecb) (br 95 (k 4 6 0x1c6948f6c3196ff0c950952cd) (br 107 (k 3 4 0x252c336cfb) (br 109 (k 3 4 0x38d29274438fecb) (br 125 (k 2 2 0x2b4b5) (k 7 15 0xa92d4a11524aa52cd394c52c64185ab0c5318c61a0cfe0cc36218d62748f0c318cae874ac9bd8eb6252c320e3e2d52999b2c9485f294589dc5a9fca29aa94ccd969308764c77ad95b58d1e58c5623c7e2c68f9588faba9629b5b978b12b458b04cd0eaa6ad59632d26e3)))))))
(br 165 (k 5 9 0x15ce30cb55dc63fcc6315862b4c34e8c354aac61972bf) (br 153 (k 4 12 0x12c7b958d69db0c933ecdb1155a99acb35ccf) (br 177 (k 6 12 0x12b0a147b2c41986fb21c43b8c1b51565b36919c69309d61b6c659c66d9f6bf35c27596cf0c12149d186b5172936593d2fcc5718e33edaa4ed9e24ca5245b6ab) (br 21 (k 6 15 0xdb5f95697a748f21c6da149325e91394cd08f65ad67d8f69590e32d6b1ed26719b63ed7e23d2b36dae1265fb2d6b1ece3678cb54d6b3ecdb38d5793) (k 6 12 0x1625095acb38cdb35cbf33c719f6ab05c99a93659c66b99e2a695a4d86438cb35d1e1ec8f1c641b0465b9441a755643))))))
(br 33
(br 69 (k 7 15 0x30c9f1192b4a140562cb294d73545f9f66bb24cf1865593e479ae6a8e330cff26d7e678c335c9f33d92a913723d4a48d29324d54f9562a4ab6797e33cab439fe2b4cb15a48b6ccf32586c10949fec354832a5264a84935f93652882a2ecb24cc35886097ecb4fb345f9293fd867d956e5) (br 114 (k 4 6 0x62afc91a669db0c67aac488d64287acb) (br 102 (k 4 6 0x9b2e4a132c24d9661ac4305966b99e9f) (k 7 15 0x1429097acb35ccf20250a42c92c458b54db1aa58c5431586679f618ac327ccf649aa6b8c52f4d56daa46a9ae6499e618c99689ca5aa6c6525404db4ea14918d77c99e528b13562a6d9052c462b6d52910916d9926785c906ab6585cb2ccf478cb2e42e4b1659928f2a48761848972cb36d3ec1))))
(br 27
(br 69 (k 7 12 0x2fc6a9fe2944eac4c191929b9963418b12b666cb04eb2c7b4be462fe6641b6c106358f65717e3b4e92f1ed02304ad948cb7fb0cab19a15bbb14bbf8fc53529adcbc1b57e2bd5d862aec36d8bf2959e14d571ed5625ec355cd533d36304cd2d596e3) (br 153 (k 4 5 0xfb142cb35ccf1966d8c69f) (br 165 (k 6 11 0x36cab38c55986719e4a0a23751573f22e71cb47f9b6558c940586405c691a7448d3630cdb5593e911361d9f66d93e3d956a91173ca7ecd) (br 177 (k 6 12 0x254a15fb2ccf019a758633dc6418cf488a636d2f14d5272a6c275966da7c20cdb1fad62fcc338cdb21d96215772c686ab) (br 21 (br 114 (k 2 2 0x3ed23) (k 6 15 0x153247756ac889927ccb46599e43848cfb4acc641b2cc338d7e4f8d533d566da74658f66d9c655986c11824fa7ecd)) (k 4 9 0x2fc9f26cab15661b04912144db344d956a9))))))
(br 21
(br 69 (k 7 13 0xb171b0c45562cb294d7354cf05f2b596619ae67b24244c33fe468a8c5325f26784cc04f952ad4294ff38d965f99e5584ad1ee3324db33d86c10cf609324d992165314a4c13257e4f8c95a8ff354fb38cdb58b345694a6193626cd77d956e5) (br 102 (k 3 5 0x589f2649e4c1) (br 114 (k 4 5 0xd733c3699e60b2c65926ab) (br 96 (k 5 10 0x534f906cb1ecdb38c8f11547d35719f641aac5594a5c8c94790ec3) (br 78 (k 6 15 0x1625f93e636fd3319e35b0c27d9695a0c7b06d33d96b58f6931864993791a6c30c83659ae6abec6197a5f943679aae314d659aa67aacdb) (k 6 11 0x48ce324dc32deb9ad6a9ccc38e628a94a679f3632a638e96e196b54e662e4b1324f9b1ef49194a38d9e7ceac529f375222649f32d))))))
(br 69
(br 113 (k 7 15 0x30ccb294d533c618559ec5f48c89294916291e679aaa9262958ad20d314dc5fcae2292a46909118f9fe33d372acbf1532180b0461a6a4da2a8f86597f014e4f98ead4284a94a62a30ccb33cbf8ca3acd) (br 85 (k 2 2 0x9319ec3) (k 7 15 0x4e93666afc4e9124d9fe5692252923454a55898a15a8714c635cc9b91f6320c91a94ff6086aa8a7fac52930460936bf668b13249d23c58a2264b54ff5ab2c14c6320d636584eb2d261aa4ead53621c9b5fb6c294ad304a945485203454e87f33c874091514256d151e2b4e5334c12726da9699a46a9948b58f72b52d2318291a96cb395fec3)))
(br 153 (k 5 10 0x25b0c258f68f09d3da4cfb11d5fb6cd729a8a93a66982cb1261d996cf196465b69f) (br 165 (k 6 10 0x4a4e32565699232cfb80a2ebf1c6202c348d3a66a6c7d8b91f485244cd3ecc69f091122c365866629aa6d848953114951f455570fdc6ab) (br 177 (br 151 (k 1 1 0xdb) (br 71 (k 5 11 0x9b95a469d9f655b0cd71c69da46cf16250896239561d936419c6cb1ae67a4783) (k 6 15 0x13a61b6c6197ee304b3ed86318d5559ae6793e3f063558764d93e2467d98c9b2ac36a2a67a469338cc3438619564d9069d1365c8ec4e9864712cb5334c15f861b05196db2c2d4cd304bf659c653))) (k 6 12 0x12b50ca4a23751573f2227c9932d10e7f986c11555665a5b55950d47454f22ad82912143e4c96acf29f8c360b347195660aa421d964d89b61956e5)))))))))))))
(br 75
(br 153
(br 109 (k 5 9 0x56cec2c62a92a468ccc48ca2a8bb345a99b1d0c52d5012ce3a8aa32d7) (br 113 (k 5 8 0xc115a9096a2e4a566982cb23a475579da9ecf182b3) (br 89 (k 5 10 0x15260ae4ff23e8e91d5cb2413a4ac5d0547d195c8952763acb11d485155a8b9549fed7) (br 145 (k 4 9 0x29f4b4f4955c919529218e88cae51d4e59acb) (br 101 (k 6 15 0x12d4ae029ca0e82a524aa32b912a5ba431d2942563a82a0e1f2b94762e8aad47ca321e53f5cb34404ad4acf95299a4a572c1) (k 5 10 0xa93048ca5282a3eb90cd2b52641a4a90a2ad73266ba7c6697a6098ab7))))))
(br 171
(br 113 (k 4 7 0x5c99aa2cac9b23290cecff) (k 7 15 0x15352d1713d19b2f36cd754cab39856b3ca736c5caa688a4a56a42d70ad679ca6d957174986aae566445219fbec8b9b61ae60b6cff59cec336962cdf645c839aeb39db2ca29ae2194e35cb720a9eb2c58aac398466bb6d2636ccb145cba4c6deaea72b))
(br 183
(k 6 13 0x4451517256a0a8aacd963353b71c7cff15365ad6318db59c5ca9c1c28ab948460cc4cd4ed96539b62e531599ff232329086599afb38e3e222b9514cd4764626a58a4a969734b83855b8dff3f)
(br 189
(k 6 13 0x71916559673b56cff4bc498cb29dc6b99572b04063b3b56e0edb2a6d1ae659bec67c8c2228bc7d7341d2b659f66d91f4ecff41dc62e4d7598b33fe474b)
(br 195
(k 7 14 0xdb0c99569395b2c2dcab29ecb95ae683a3ee32cd532a6fb090c7545659f66d94e599ff230a28d59899acb3fe46b984dc7d3f0cd5154f65cacff2dc91a2b07719f60874f63e9fa9e53e46839f671ae49b35d674b)
(br 201
(k 7 13 0x20e76a9b6ca991fb98b959becff0d74999614e936d8a72adf6318c1ae6cb29cff3ed072b1194165683aa68fb8c33521659c66d94e7fc8c1ed9e669ae65847e228ba0ecba995645db63188ba3e83ae4db26c8fb5d6647cff41dc61079d911a291f5dd4f485079899acb29c4e60e88a2edb3fe474b)
(br 207
(br 165 (br 113 (k 5 8 0x484cd4549899b1f4ecff1014e6468ac1c1cc8b659567f94f2b) (br 145 (k 5 11 0x5caee2e6763057753d079899acb0431fd969f136cf11f5c8db4daccff) (k 6 15 0x4bcd75fc5332c1ca669824ec7d3f4ecc793afb23eafcad97532a69daacdb1f66d98c65936445075c9aeb3))) (br 69 (k 4 9 0x95ab683b2cdb3ecb338d23) (br 57 (br 145 (k 0 0 0x0) (k 5 15 0x27a4adcf06d59263599e8fb2cb312697966db0cb95a3eb99fee32e6fb11f7d9b6979ff53)) (k 5 11 0x12335cdb2acb33ec3fdc64bdb616a65956e35cc9395aa654cb37d890b2cdb3fe4643))))
(br 213 (k 7 13 0x11f1535ad7356e0edb32c66a7a6da5f231b66b97319a6be0d3d65cac59bec117d9b16bb9af5310d967d835d971f41c65a0e9d9b717598c5c7d3b3fd0771810d7241e6266b2d3b29c98a76db11741d72b33fe474b) (br 165 (k 7 15 0x4bd7f35c5322ecb08a9f288c7c35e3ebbcad072cf1765d4c1af5395a0e8b9539d9feab306db1f66d98c4d865a5e64c5d05445075c91f6bacc20e65e9eb914b3b23e83cc4cd65813b83a7b2d3e4c59e53883ae46da6d667fc8c98a4266a2a26d8b8fa7651531336567f8a29fe66a629c8ff3376ecb94f336cf234560ee3) (k 7 12 0x10659becdb1febfaeee316b718c6b9cac659b67fc8c659b632cdba99c6918e38e90e325fe6b96c60db6335731ed2f4ecb37d97335c20f06cb0cb2dcabc1b6cfb9585dd5f6594f2b196c5c7d733fdc62ccdb919cc47d0756d966d9f6919664ad5b3fdc68b))))))))))
(br 153
(br 63
(br 101
(k 6 8 0x5ca845ca54b11868e907297235ca742d5392757264b9461972c10932fd422325ca856217a3ad8c371c68735d3ecd)
(br 109 (k 4 7 0x2c52a478b55fb0cd716a609629f) (br 125 (k 5 8 0x3051910eb90f61b87b43916b1afc5ca629f13ed7) (br 79 (k 0 0 0x0) (br 97 (br 165 (k 3 3 0x4146bc54bf) (br 157 (k 4 7 0x1194742ce6b47a5e3dc7c19a9fd555151e3323) (br 149 (k 5 9 0x4d51d0fc7b50c98a3b572429ca62ff282506ca55ce65acfc8ca2b47) (k 6 15 0xb121cbf162388a9274a524871cbeae1f8a5569820c554b8cce4791fdd87fdad2f2b4c119c8fd5b368b07fdad52608b923d3a5299a7b)))) (k 3 4 0x45a9633656bf))))))
(br 51
(br 69 (k 7 14 0x294619b66a9feb1186c90cf6194a192b33ed2b23ccf314c36b9fea905fb2e3a6da7632c9f2dcdb33d4a45d2f4acfb36dae6191d719feb505997f5b33d3148e3a529ae5252946539325967f8c93fcb141586e522a2767cb2cd533cb752867c1d05619fec1) (br 96 (k 4 10 0x2dd174edb66787ca3d96a52e48ab0cff) (br 114 (k 5 13 0x4bcb71ec6b52d071018fa2ecb1965fa0c47cad2324c919fe80a4282b0c6498a4993e5f9aefb) (br 84 (k 5 11 0xf664accd720ce31874b24d2b166419266297a6493e5f9aefb186db) (br 72 (k 5 10 0xcb33ca536cc935432cc530cd7809315c9f2649b6b5) (k 6 15 0x35cfb1728ea42cb1727c90290b3c5c9024ca427ca94db354c90a5254b724cd738d1252542354cf38d3248d175c8cb27cb72f4c333df227c9332cfb649b6b51923256a85))))))
(br 45
(br 69 (br 159 (k 4 7 0x11f215214547faa4588ff54a2a9d1fec1) (k 7 15 0x3247faa42c5867d996e5304549624fb34324c52c4e52d58630ccf438cf2dcfb354db9d8999884a65eb3a6eb36b9fe17ea96693c8e91d438cb2dd9a10e8125452e5e3da0ee323e91a0e9d23a91a6329619ae38dff870b36cccb36e3a36d9a9d8b36b907619ff57)) (k 6 12 0xb732c0d6871c53a41b0c5bafc7291e608ff20ab94eacc2fd6647a542fcd77d9b65ba4c474ff5990e4996e6da646daae9f))
(br 39
(br 69 (br 114 (k 5 9 0x2c4c931464b0c619fe934ac6797f230ad2fe32294c335e0264b2c2ccbf2dd318e9aefb) (br 102 (k 5 11 0x7fa52c30c92dc652d586bf33cd716e49b6c0baa9618a15fb8c24493589494a542cb) (br 90 (k 6 10 0x2cc659666da1d3b1965b9b667a946599e599b6d711e33d3ac32628094a8eb8c619265f96e6b992ff) (br 84 (k 5 15 0x59b24b1314d523c83adccf2fd2b08f6499e5fc8c9336c5b97efb0ad619fee3) (k 4 8 0x46b0ccb35ca5354cf17e3b91a7d99ec9))))) (k 7 15 0x3ec5b97e679aeb936cd5126919f6c90d7449495093232cdb33df24150745d7264ad47c9924ea149f8c9968b73c84aa42cb1acfb36d3a911663b91e5b8275665fb3cf64187b12dc649a9620c8f24e5623c932fdb62e48f36cbf35df6a91665ba56166cf2de761870113a48ae4c96584863ab34c4932fcd77db942a5866b99e5f96ecd))
(br 33
(br 69 (br 159 (k 5 11 0x2155d45435d66919b65f9454a586719fea92525b9f264962cd1922c4f9428bf33d524662a9d) (br 171 (k 5 8 0x2c6c1394659b6d9c748e9b73b25697a5233dc6c31aa6d8a933df695b5cff) (k 7 15 0xcb33cfb36d9a8e8cb36f665f12c378765f96e1f93d33d1ec33fcd70c352cfb97a1c618324c24699ec34e8b76b9fe324d73fd9a19ac3608b1163392147314a619ae7fad44894258b94619fec117e6796e6b91d35d4a4fb373e1f071aa49d618c1b19ae7f8b11629cb94919b67da6e719fea91867fa62c11966b96e6797e4fb373e37))) (k 7 15 0x8f3ec47d967dd8c478ae3d9264b4ac9f096498f6083478ae6bc7d072fd961268f35c572ccbf7d9b636d1720c934fdbc598f6418cb36d6e4f8dc0de3babecb499065b8db3eccb59cfc619967d9524ecfb32cdb1ad663d97e5b8408da48b2cdb4993f57))
(br 27
(k 8 15 0x8752cbf35ccf36cfb17e4a8254666d9868735d42cb1424e9ec35d221ed3b3ecdb58c33cf683b95522fd3a2648736c9d17cbf60acc658c56d86b32cdb59871cac6b264b332d06b722e91a564192b6d87b50df69f1aa678c3648b19ca2a398d733cb72fd2b27d231aefb17edb0ad619fee3549310e6c3187152a4ff60850afc2a5426296e4a97ec335c5f96e58a7a3bb2cdb16efb669072d6979fec34ac9f167231aefb0e6326969cb2dca8b)
(br 69
(br 159 (k 6 13 0x202829ff214543fd92719ae7d9b6678d536d6e5faa4324d5294b1428c9548f94662a9d186989fec12524a8b1659f630dc66d9ae678c9264b55f8db3256ecd) (br 171 (k 6 12 0x24aa499b2922ad536c5fb8c8eac66b9296193171cac12c7319f8b8e8d54de623567622ab724c56d6e4717ccf6bbec5a98666a770719271bfc6d99b17) (k 7 15 0xc916339214731925f99e3259661b946b9867f8ff9c90a404f9324e6b50cf2dd4a619fec10c15b97e659c627db641d86cd024d9a8eb2cdb2fcb32f8963552938d2f4386f16a72a3d290de5497e18ccf4790ee3618b723dae56cd71aec338dfe17e5997c455224554a38d9b6328a1d55f18c5f33d02324db33d3a12c6b0eccf17cbf1ddc694b0cb59665bb5c5997e6b96e4fbfc3f87)))
(br 159 (br 89 (k 5 11 0x4b1214055225ecf489824e9ec6b27acb0c197b6c52972fb) (br 91 (k 4 6 0x4ac6b1ec9319acb256db) (br 65 (k 4 7 0x10795b0cd733c50b2cfb) (br 95 (k 4 11 0x11541f06a3aa6cb48cc338cdb1b67d9267b) (k 5 15 0x1ed0e1f8ae678be3b89635a76c335cdb38c2e526cb))))) (br 171 (k 6 14 0x8ab6c3046ba751ecb19671b3c1825c9929d214cd2d51e54b0cbf0b94e92236cfb275523fd82b30a53553a4556a5485cb3cbf35df66da4c66a0e67966499b69f) (k 7 15 0xc913e791723cdd48bd4464cb44057a5a9327c9726493e9d13a8513e2e4c9968c31ae359b6b324c9f4ea446b99e5f96e4f9262fcd77d986e50c3294b94797e36d6e4fb045b93ecd0b3324cf335233d9063354b71926192678aeb323e66adcc39d9152327c99a2cd831f172a29ae4999b176583251e2bacc93172cb2fccd35df6474cd35c9330cbf32d172ddb76f))))))))))
(br 69
(br 171
(br 165 (k 5 8 0x35c66a0e7fb8c9d9aeb30a6cae2a4ae0a4ae229d9fec3) (br 125 (k 2 3 0x16324cb3) (k 6 15 0x9310ce6b1b2c0bf8c996cd51656e310523a829939523a8d33f7f4f51195b0cb30a2a624894a53cad5b719672f3fc41d8655866afec332e573b2b69ba76db)))
(br 177
(br 159 (k 7 14 0x1b67d94a2cdaf371aed52ac6194a58a02e33fc6a9ae959566d8c33fdc67daa429596539565b9b66b8cb36cd72d58630d7e67919475013ed929d26243a469d91541507619fec10a5284839028fac4c1658c1162cb29c5095260afccf7192f20545475214dd236d9f6cd) (br 136 (k 4 5 0x48c609cb3126c9ea4695a5ec3) (k 6 15 0x142c348c7c9824fb8cab155525f29092f4ae631504ea9acb2ccfb2ad374be3e95a47011fe95a5e5a499525592a459b063f050e398945334ff91a57071f717)))
(br 189
(br 159 (br 125 (k 3 5 0x65aeeacb34d7) (k 6 15 0x23ecb56c932ac252a12544e982cb324d7618c35f94e30ca7418d730d572b2fe5f99653a7aa2a3a4acc152dfe83a3ee32b6b5a769bb6c23ae333d86538ff598a76d97f23)) (k 4 8 0x3ecdb13cb319b233fc7fb8c979fec3))
(br 195 (k 7 15 0x3fc5148ca3a83bfd2961865b0ca7419562328eb0c2a59abf2ac609fea771cacb336c4659a355458e91919659c953d7fc8c989aefb1c691883aee43b8c6348c9b3966223e91a0ee33ed9a0e38fa5644647451c6a2a533123ea2a53592ad860a11ad864d93e539571f455071968a94f237f9af4b) (br 201 (k 8 13 0xe3196679b7232cca2ab29daeeafa467fb0c589924c4a530cd72627c992ff5a8c335cff548c332575668dc59a469d843b8e62336b3abeb5a8f1f145dbcbd861c6cb30cb72adfe30cb36b93c335965397e67883b34ff71ae66b91f1018faef3b1c694cbcff619fc4055a528ff5892356d2b52cfb648fb48cb330ce33fd522471d5653b19ea520e55b0c59986d72426a9ae64bfd6a48ce356531246c320aff608953fcbf18224cd520562cb13260962e320e91b6c9ba4641bed9b3f) (br 207 (br 165 (k 6 12 0xd727cbf32cab36c3549d4a483a42ff6593e5f99f230cb2b4d53154a325366bacc80883b049b9899a304ab2fcd57fb8c32d6b4bd6d4ad23142ff8f925829234ae22c3) (k 6 15 0x32d073fca71264184ab34cb619ae30d7e53cac4651161d6cab2cc8c85f99698c65015151f2427c93b1d95ae6e32b69b9c6c1b6c54858c659a9da8a464932cdff230cdb9a46fb)) (br 213 (k 7 15 0x2cc631fe979b69dae6c31ff232627f99ae31174dccb48d663fdc64ed233fd8667131334ff71ae66b9112ad053fd867f1866b9fe3fcc9399115553d2b5019c8a535cff428f98a841d2394a8a7fb0cb32ac7fb8cfb54895c754b5653b294959f6d73fd3a16643cc53b20a83b0c82bfd8229691a725bca4ff0a129586284a93057e67b8c5b98257c6321d62cb246db3ed9b3f) (br 159 (br 102 (k 6 15 0xc9a2a962554b32d392de521424acadfec31425f92a65a0c2c4b56597e67c8ca71feb599630cd7ada4cb5a3a19c7f29c485775095260afc58b2e564550541e96adb8c4f646db20afb) (k 6 13 0x11d14a6ba3ab324cc338d23192ff099888cf7c963150d53fe465594b4dd8348db630e563fdc67daa4202cb2fd5a529015a8ff588a952cfb64a7438cb321e624550541d86415fec1)) (k 7 13 0x3251744494a2264a749d9ae7f8ff96aa461a46e5192cd0dba1e62bba764ecb3aeea3c8c5156bdbcbd8632c97b0cb72adfe20a7faeeb3b0c532cdae4f0cd4c460a2a83bfd965f99e16a7295a6a98aa526cd759841d2365bfdc60e3aca8a94cbd7f57cff22a7fc8d3b6199c4d97e3fd9633465956ff719aeb982c5963dc7c82cecbfaef2b0c171a532f24697bfd867f)))))))))
(br 85 (k 6 11 0x18a2e51d65931475b72b4dc609aa21c7d0918890a8cb0c9d475971f115609ca8c94a5ca3b07182629caff) (br 83 (k 5 11 0x12312f50d9a649ae831927298266b0c1832b62d6b52c3b172609ed9a6ab8c106d5669224e96adb) (br 95 (k 6 12 0xb1a84b92a4c166cad4b083ad63a474c19888ea0ea166b2c66ab298ac665bec8ea62db12b3ed2f549f22756247592c3) (br 103 (k 4 5 0x274831317da4ce3126cb) (br 107 (k 4 9 0xad11547cff5497a2a55a5296ac3) (k 6 15 0x254a91194ad969d1968305896acd9584f572218e6b52149139458b35962da4c32ccd32586fb1521635493a5a8e63dcac5b15acb49a96e30a93e4c12c586db)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, true), (132, false), (129, false), (135, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, true), (132, false), (129, false), (135, false), (105, false), (108, false), (126, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4.main
