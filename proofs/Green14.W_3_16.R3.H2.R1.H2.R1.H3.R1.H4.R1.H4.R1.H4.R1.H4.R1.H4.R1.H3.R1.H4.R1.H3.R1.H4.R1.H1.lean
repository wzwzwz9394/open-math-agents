import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H4.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1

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
    ClosedState 113 238 (0x4000000030000000000000000000000000000, 0x104120504104104004000000000000000000) ∧
    ClosedState 113 238 (0x30000000000000000000000000000, 0x4104120504104104000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 115
(br 105 (k 6 15 0x938ab2b14a4697ad74e49f055936bd26495ad64299897cae2a9cc4c2d53989a631b272a7c749c85da949924cc12d62aff50c2f2635795951eb58da7a59a5f05) (br 99 (k 6 10 0x12116abb20c5ea7d1d0c12d6429991b50672243474e64f132bc4f846a454a5da72123714e4bb5a93960c548b847c6d2d4cd6a89a724e54b05) (k 7 15 0x9c97acb2bc1465ba95ae4c966618cf2dcbf2ecbd5ac541ad5d25c9d8af919fe8fb5c2965a42a9a5eaec48d3747e5a5ea7b3927e93cae2a242d717a36aed2b8b94b28d3322b2789a928e9794ac23c975b9466597e8fc4d4345e36c1)))
(br 56
(br 94
(br 105 (br 150 (k 6 13 0x3fd394ad4149c49cb2a59622fcb16b8b3d7893e8c852c49f31cd7c58d998c2d210d92c662484b72fdae28c212dca559c5c63a2a5ba4e4c62f1b) (br 160 (k 6 10 0x45d6563d4921683a2f730fd528fa3f1fa91a0fb50bb89a2e9c93944e4f4713641d664fd0747a863ec6c8d97731) (k 8 15 0x1ae478fd44a144f672449fa60a94d518b35d9d5c4fa2526ca44892c48a2250a245aba523a7fa36ba8278327923a8da14732edfa224b9aca52eb235ee2949e62a1aa7d24475908fd484959ae3ac54bb14e444989f449223d0a32c50a4484f9f4224a6308da3ea9422dae448af47a14d53c81bd223535424d0644a147b7d13e23c9326d0a5883cbf4495146d23cc16454a652668d848c6c83cce8a574855bd6355d4b1226bc1c83c746397e6bc4d1b7e95d49c3f51b44e8e4fd2cbb4aca5a4e95cde4248d1b1fe9ba478f13e5ddce2a8d))) (br 95 (br 127 (k 0 0 0x0) (k 6 15 0x13e12d52a45211e51e35c85a3689a7dfa3f51524f1b297135196253b1c1870b7ea428da2a51abcb73543683229d0b2c51b3f5159687a1f445244b1354f225a912244fb54b1be8cad9)) (k 7 14 0x3fd170898b85393e4dd1d3d2249185a2ac71fad723653b545d94e458a74692b4e4d7578bb4e4a5638af29c9cb1cff30dfa2cca52c6362bc93245b3231416b8ff42d0747582454ff41c8aaed1d579461fe8394ec135dfa0f291a5a959471549c539471342db2ab)))
(br 106
(k 7 13 0xbf1d612af11569accc30912469d9e62aae8c234e4223612bb1663ca0a2acbb368ca3a8b33eb64328aa368ff0da6b91eaf09b5da5616d3349daeb32ad1a234fa24c9b25a9723502c117e123151222cc6d825993e08d5fa46a095b5ad655c5895665b1522b1311a3fe5b095d885a2e989672d2123cabc4f95657a4da6a5)
(br 108
(k 5 14 0x14ebf3ca4696839d8539828639a65bc150ab120515244da902848f2993ac89)
(br 96
(br 166 (k 0 0 0x0) (br 82 (br 117 (k 1 1 0xbb) (k 8 15 0x55a7628cdb4995efd1b44d5b441dfa8acf42bd065d83b8d34295e8fc5469bf5276b8bf20d228d1aea18fd8fa7a2fc9b46848d26d747cfa0dcc72350a79036956469dd1e3f46a2fc8e1ddae1fab689b91235418f99417e4b9569122e831ff2b2167fa2a8da2e438db39478ab204539ff2b22ec5a0c4197e753e858a2aff42d1ba1845f46a38d642a0c75106911fa8d936bb8f85f90e51a5ed30911846d698fe4b95f0b48cff47c9ca8228c7749d0b2352e566bb150af85bf5af2d)) (br 58 (k 5 11 0x23ceb57841dae8eacd2e11eaf3ad762bceb51a34c3057a5c5b28c4d46ac481) (k 6 15 0xfa282698d21515e318aa3446a5a75a04126793eac425ad74751a588942acb128c8a962af468d2451563d9261e52d58902758599ae479d6af2c457aad1a4d1540d51a6d1364ad5665))))
(br 82 (br 107 (k 6 9 0x4b44695e5197613996aec7942c5496a82b713b5962a9c93945cff41459c2e5ad317e8f95e428d350485cdc29cc2bcc142ca7585cb58e47d2d2bd76fd) (br 109 (k 5 10 0xe68f8f2bf25d3e414853ab1c8311a3ca96a0a5abb) (k 7 15 0x5b41c28d1b3f65a75abc96a8229cb38289745461154853acea11ab3224828f275a9d2207924526a72148d3ad1f2bc974fb1c22a848ab7fcb4af699d6b712e758852bda6bb11e1b44f18cb6146b323d315783e91e9f18d260c2fd3ac3ca0aae9d69691a9122e4c946bb13147c8f1f4fd499d64b5052349a9f63956bf))) (br 62 (br 70 (k 1 1 0xa3) (k 5 15 0x53c8509042a3f05145914b523639b611f4f8b653b1c935f98667bf51d242849fa67956a3)) (k 7 14 0x46b3cbf30ca309aae94e69a723683cc8509212d746b1c2ed2b1848a0c8bb4746a4752b128c74acf22354b14e9c93ec710635b4c9594ec32ed0a34caa2e8c733c31cc333d0685368d32ec6108d25d8e6197669a14eafd)))))))
(br 68
(br 106
(k 7 13 0x4151b69a3ea90a969c9c415a72d2642f53e5f94a4c90624e8b94ed314f232acbf25c24a65771525a0e89a468fa2dca5a262de0a6d2ec4d2cc8d5488d28c7d1b4c34cc2444d05368972e89f29cbf2264fa3e85aad7a1b50729d551f5322ad071f54ad9)
(br 94
(br 105 (k 7 15 0xbb08f5f84f95eced1d8e23e4f0b12d97952a297e93a424dcb749e2aff26616efd485157f9155f94753d8e31cb193c4c41863a6efd44cb7a3a4e959771b0a9244b32369f24d6e18790d556f55d3f514aacb51b2a696d1d2b6592f2c51342c5c2cc8f3a8429d4b2939214a5416445124e794883511c595fc90a37712442c6427ed550707) (k 7 14 0x8ab1cc329689b651b0fd23d1d24ca7091479faa507bbf8c29f6398616e47aa4478ee5ba7ca76c833bf4ff57afc5d849b2c8f1ec6f41c474bb7ea5a99a2b2363a344749f23b272bc8b6c847d2b5b94f1549c6c9fb135d9fe83996ab))
(br 82
(br 99 (br 72 (k 5 11 0x554aa9661fcb385a468da1228c8f5f8f32d134eb) (k 6 15 0x6c9528aa128d97e3ccb454a127d3f4a98ef233ac42c9691b1744da63f57f23ca35f9d69f12d1f4fd2128ba269f69a46590fd212cb28c995f9d6bb)) (br 101 (k 6 15 0x146d32fd0511f57916518aaa631741509698d38aa362dca745db21fe8758d772d0d33665b6d122558ff2fd1f418bf4fa565dbf44f9523a9166c9f42bc6f418a93f5768d) (k 6 12 0x91a0a8faec425152a4eb5b8b7478bf21ca723d072d84c91eb33aca927d5e137969fa3eadd0a49b4c1669120d6e5493e5595e3ac46d17414635b9472d0b727e3e93bf576d9)))
(br 108 (k 5 9 0x1d6b72a4ab28cd322ebb1523c8a329cb313ec717e4baa4793ebf4429d691) (br 76 (k 3 6 0x6d1dd1f4690afd) (br 70 (br 138 (k 3 5 0xcb2ccbb3acc7) (k 7 15 0x4244ae124ae4231cbb25c92164bb4ac1a25ca312cbb4ac4a114bb4ad61368c72fccb4acf2fd0af41cb152da6849d60ea338a6af24c1d57e839fe2bd3e3fd0695976cb06336c7b48c933a9d629d062bc934f8eb5db1c51cff3ac933a8af4fb3dfaa9181424519e5fb1d)) (br 138 (k 3 5 0x7fa56cb31cbb) (br 142 (k 2 3 0x850a505) (k 7 15 0x11f33d524892e519770920e8dab245d2f96a12d33ac6998e34c9736c6995682b3c46d2d69a46c72ed0a08736d7e758cb4b90a75051afcab3ad962c4b73b89a194eb2dcc742a7c639b6830759f4ff65cacbb5484159eb1152519d6b72cc32c6d3ad52bf2ec42b4d22fd)))))))))
(br 44
(br 87
(k 0 0 0x0)
(br 62
(br 117
(k 4 7 0x25e4159e60986b5264d9)
(br 90
(br 89 (k 6 11 0x31c96a6693cbc6393e67d2c970c28a9b213f073fc9e128662ec842047b609aa67a8c34ecad0af26cc1460986db) (br 83 (k 7 15 0x20c853322e93c4c7911d49a8cb121624ca32162e2160ed31a6b709dc4cff42dfa226d34de4e3f4ff4165a44d05849134be2acf07b3b83799ec111d2da168f1ed261ed0a48505454b14bd3349d2396b1c93a5a41e122158e5bb6c28cee268d228d26d514a979624f96e243174552f4ad1d4251348d8241d27535aad9133455136c98ebd) (br 77 (k 5 9 0x559864fc1c4fc5c3989e51adc3060e96a3e8ba5c97a0a1043393cdb30982214f2c717a699b6ff) (br 71 (k 7 13 0x129414d92c433cff5194a489564b89336445a7ca528cab25c5f8f1468296213e55c4c5d28c939b2b14145f791b222ac73665a3fcc741da60f2c73fe122c4a38dc2c8d9b2304d984a2b4d0b7609b20e68abfd27365076991b52d276183c8828391a9f25d8f21) (br 99 (k 4 5 0x2796e9310a6791a9f0cf4987b104b697) (br 75 (k 4 7 0x93b0cdb28c9f3fc6d92789a0acf) (k 6 15 0x20e7f4bc1b3fc61519625592249adcc31aa469564597f15c7fadc8d699b661a7c11534a15464591a58a3e4891555926cf)))))))
(br 94
(k 6 13 0x10a49d1bae84f6ba79195551b2855067235c9e96297c5d2327a4c616ff46e5a5645993eff23d270c29c8a24193ec713e4993659b5e2ad30d38a9228d0ae90b394b51569946ab)
(br 106
(k 4 8 0x245a68f8a524556c10a726c9f32cb369a0ad9)
(br 96
(br 85 (k 3 4 0x9a8ace52b) (br 66 (k 4 6 0xd325c365a6918c2791b72d) (br 105 (br 138 (k 4 6 0x1ae8b8d74e58e7fa94b3) (k 6 15 0xa296ac432a640cba5a569fa3741216919fe84e45fa3286d425392138dbe8d74e57daeaaa28d2f16251a5f1748cfd3fd0918f1b96a951d)) (k 5 9 0x41c56fac6955ae84c94a489af377ea3a9703aa7aa58d7519b6a52452f2d))))
(br 108 (br 72 (k 0 0 0x0) (br 66 (k 3 3 0x12316f5516f05) (k 6 15 0xa7378f297a3efd829ae25efd35da6b1051a960a918feb70a322c639e54ab3069ce4835b9ae97204c3))) (k 6 11 0xa7639867922e0a469222764992b48e5b5b25a9d94d2f69bf425a3cadda63f56234d6616296b4c6f13d69a12969e435d4e972358ea5)))))))
(br 94 (k 5 14 0x305fa44e366c962b50731b4b51854a3f9264f8a53c96242b4c295a63f976ab1fa8d) (br 70 (k 4 8 0x1766598ea51d4b1214eb) (br 106 (k 4 9 0x174699020bb2152c8a9b32f1b56b2d4154d) (br 66 (br 130 (k 0 0 0x0) (k 6 15 0x278f2979b629c39132612e22ecc334eaa9cc55297e81a29d29474391ac772647a159277716b5854e62afd4a4d92e8da1b423c9b29e2a75a525da686d1865ab5)) (br 126 (k 7 14 0x174c336d2e5989353a045b8ba4d9a4619b607e7527c61639e40c23ca9d8e59869985760f2c734d6aa50975b88334d762ed66d90775d99633cbb30d6a911374b8d95652d32da62456a196d33688f16a41a94bb102a72ccea75b04699264bcdb0b34c6ae24e92348414845d8fde4251065991f651415c6ae9da3e47eca9cc556a99) (k 7 15 0xa0b04b708314e3d609662c4ab658c131cb12cd1e45d6f2d1766088323ccb24da6559b431cb74b85bcb576364cb699744c8d2488729496246cd93ad098e858a64a5368909398da1230a2a5d9a66ca3c6794e349b2c10b14bd218badc6d96ad434d0911e9da7a84975a0b665b05))))))))
(br 38
(br 62
(br 152
(br 117 (k 0 0 0x0) (br 108 (k 4 8 0x1fad30f4515045e9e52d13eb5) (br 126 (k 5 15 0x10523419d2930882248a23c8ea349b62c586b50791852158b4c9924633cdb2dcc35a956a9) (k 5 13 0x2724f90596b4c558698ea61a3c5d1ec855a89982c842d6724e57b1b3551d))))
(br 176
(br 117 (k 3 6 0x3f5153653d19d1d) (br 142 (k 4 6 0x3029cbf45594ec1264bd) (br 130 (k 5 9 0x17d6ca7b3911a6a96b091811a659ce49ca6eb5589b234902fd) (br 85 (k 4 6 0x4691658bf441a4ec113ed3) (k 7 15 0x33c67a7c2da569ca3cb316a27c528ea4fa734b8fb8227d66bf11516b096385a9b263a97154245fbf67e16d4d2ce6627e9dbf53317ea5c251b55093ad62a2369ca4eb56c8aaaa4b57ed0416a9f235478fb82d7933aacdc4256a5f87ecfd3346e8e9c85eb1d3346d064fe572316a4253f29739454304798aaf49cb5460bf6aa226831d43f6269f21c5a91a5297ab124e91a0f4bc58992a4b13f4a52f566d3)))))
(br 200
(br 32 (k 7 15 0xaaad4d5236828b147c69a3e8dad50596845a94d50d23c9b6b50d727d4a5ab1e2a2d4b17e8aaad4d541613710ab27d6a2d4ab5e9aa82c84938b53fd05968bf2675516b2d48e2a08596ad505848b52a4b1152d77ed640f3155aa5a2d5b2528a52dd527e933411fa55ca4eb) (br 66 (k 0 0 0x0) (br 117 (k 2 3 0xb5414a5) (br 130 (k 4 5 0x2d45293c589aa5290273) (br 106 (k 3 4 0x115424348f2b524ed9) (br 94 (k 5 8 0x31ca088f1eccb90b4cd92428ea3e7fccc8f98e485966096f1b) (br 82 (k 5 10 0x31ccb13eb7012e5a93a82d714b042d5a66c8da60ac46ca0499) (k 7 15 0x2954932588a2bf1bc791224c962ab162d306d4cd5d278b754ccfa5855a3c48add521224f9dc2dd22248a24985254982cf3988f2ac93242a0a464eb504f89475549329495914479588a0a138d0d3a12c5295aa3494c740a55240922639b2698b7364c1144690a56b15))))))))
(br 212 (br 8 (k 6 15 0xa94b48d504456b2949b2a0a94468a2a08dabd3542fc5d9cae2a08ab2a4d9909b60b69bce57158ad44cc14eb090a0ab54f91a6090227d622054a3055616eb53f48154932758a491) (br 72 (k 0 0 0x0) (br 20 (k 6 12 0x96a6693a36c116b091366090258932fd11b7e96a5e902a917a52a5a1528323e5ea5a9f1d56a2c4812660ac709f2fd6a82b645057a7ea5a484bf5aa0a156b5364b1304a52645a294996ab4ceb) (br 117 (k 0 0 0x0) (k 7 15 0x6d90a6aa12b512d5f9564091a5a93258bf44b521425394a67e2ae664b64e4b636c11214a67e998829fb594a52d5363693b64bea5a1ae8d1d54a22a84a428316e9f1d56a364a5204994860ac71524551b2f4d52d4fd4250527a97a0b2db8897b07154173214abf1e4871fab14153d576721b24f956b52f4a9908b5294a92f682d3))))) (k 7 14 0x429d6a91b246a6427e365b92d2358e6c9d6a51fab14149c91b139478f260cb62a2daa7a9ac5dc539c68aadc499a4e7ed6562182b13a8b74548db06ca2aa9caddb2b516ad50e4dc5414a62a1ab551d642bd)))))
(br 152
(k 6 13 0x12118e6996e42cb496b54485994b56b4d2364be8a34d4b4dcab90af48d47427249cf2288d2752156a54a522f4756cbf412d69a1562528ea7ec14eb)
(br 164
(br 117
(k 0 0 0x0)
(br 94
(k 3 4 0x182a52c48d)
(br 126
(k 4 10 0x59532288d2564b717522428c294ad4d9)
(br 142 (k 2 2 0x21285) (br 166 (k 4 7 0x15f2cb5584ad48d41434d1b5a91b2d) (br 158 (k 4 7 0x12d699b241612a2a94d5) (br 150 (br 106 (k 0 0 0x0) (br 130 (k 3 5 0x851b4a51d4d9) (br 70 (k 0 0 0x0) (k 5 15 0x49d1746cbb16d62698c236a3cd930411b489a68f2058e5d8c729d826ca9417ea52062eb716285)))) (k 0 0 0x0))))))))
(br 32
(br 200 (br 94 (k 3 3 0x4845491afd) (k 6 15 0x27a6aa528d1d4990eb54a144acbb0d32db29550d32dd08692162a2e9b2214da0695498315a69d6b54148a9a625a9ec54d3665826c90275932a520ab1)) (br 236 (k 7 15 0x33cff17a75afc679fe75b2c558d92f57e15652afcff33cc727cee7591733cff4d91748cff18e771fe9b3ad07aa89f31c4f9dceb13e9b41f166b23682a0e272c752d1b0cf278586a97a67296aaa0c8a9d49fc78a5438428c258ad48d414bda6a3a75a3c7e8365832d528c16a97ad7) (br 107 (k 5 8 0x152608da3abf44567a1a66cb065aa51fa90af4d5) (br 143 (k 6 14 0x182d5214b10f2588bf1b2309628f214c1969591d4bb4e5fa2145da1290a64b1a6ad5050b58a9b2a50a91d48d7eaf4eb) (br 71 (k 6 15 0x428ea1267916d21968da304612c69ab52342ad523a9324091ad541449d063a8d34f90ea54749088d7eaf4eb) (k 6 10 0x27ccf3fc5e94a75afc679fe5f9d6cb16e679fe2f4d93ad7e19cbb4747527cee27cab3ad9648d17106ff3ad071764f9dc7f9d6bfaa8b73fccf27c3a9dc7f99e4f9d6cb41f166b))))))
(br 66
(k 0 0 0x0)
(br 200 (br 94 (k 4 5 0x548b53a91b211523c91afd) (br 142 (k 0 0 0x0) (k 7 15 0x27aa9264dea2a18ebf364ab115b8b02d396869c54d9b6a94eb0a5969d62962a751334d109529d70525208a8212371605215044f8da5494a2996929304292c475a669ab505245424922589a72d4254a75a0a8d13d558acae275a831524284a833d4a5524c85b8ba91144c12643c8a260932295a9b2fd))) (br 94 (k 4 6 0x1279ca42b51b45491afd) (br 142 (k 0 0 0x0) (br 70 (k 3 4 0x529331513d54932fd) (br 82 (k 5 9 0x1b2609032d3ad051745c5595062a4a5b284cf4b1) (k 5 15 0x5c421368c228a9ab51a4349d4308d2fd304272fd5356aa0a64812c505)))))))))))
(br 32
(br 62
(br 94
(br 142 (k 2 3 0xaec6d27) (k 7 15 0x34b5426d4b1be421874222e9f16f5519c8bcac42a66d78a915144616943c8c228d767a35c690d730e853d9685a984ea2d562d30b5216420eb5535e2a4553d968a24b5293c92d0c562c70834acd78a8d34de4e8d8b59086b8ea95c551b918d346d2196956c110b5fa3e12741c5d07a39154b53e4552d95883b4cbf6b9134852d47c63a5b0b12169a469fc1eaa34cb52fcead9))
(br 106 (k 6 14 0xbf13654d1713c7918463418939588f984512053e364511a4eab516a65a3413ed91d57e55a64418ce3a9ae1d4d73b8dac1) (br 90 (k 8 15 0x12b474204eb3aa3aa32dc2dc814b8fe54962670d951a7c19d172dcff959219c98f5e54d8e861595152c4d94f91f4b4d924c6c92660c2c60c84ea8f16e0ea33a3e61144a96385899ceb60a6c26d62349025b9561d6cf25a8ab4cd91b233a6675b06563f52742565364eb8e849b0451204b11a4ea214db11342b1cd93acff41cbf2dd3ea707f338ea4f88296ecf36cd93acc7162909d63cb054e3b069c24fd34926409d6b2831b04eb16e5190aa9126810fd2dd9e69982698a89f1a45d2ac6997e6d99e609d6931264f9573b19e60c7c699832d3091b3049dc2442e7739213653223048584a7231c6198cb493a3663c7c4258e27da69358853b045d204b128c693a8a329c9f11e4fb4ceb18251afdb283) (br 130 (k 6 13 0x7934ccb424b71396396efd2fc4f68e428fd6c8d9aa86cacafd4c6729593ea915d4e5fa96a123f5521aeada3b39424bcaaa16a72b0bf5b2b113d2c5528d1394b4fd1d58e558c71b2d75b8a95fa94eb) (br 138 (k 7 13 0x1551e5410cb5f92b919d6a93040ea9713929d2f2d6084f952d94ed2d6999649d1b28c65926d33f4815f834d2d6089747d525f902d725a4dda73917e40a7d8e75a9431d4a31d966793213b47d2d6ba952b1d5828d) (br 142 (k 4 6 0x5f946609569915daa91ab1) (br 70 (k 5 13 0x2aca74ac9929441ac496a525197e4d94e5593247d2d52962d70bf265464d94e759d49f) (k 7 15 0xa72dcc308b28c995f8796452d5543d35c254b8cb559d6a908a5943ad54794cb0413649b4cbf2ac51aa8558b49ced65ab118211636b644b5ae6125a329d44ad2345d1b6c93eb7698c16588dcb4655892d505551394ccfd69a4629cb11e51f96b5c96a7d8e25aa0c6c2c65ad311b96a82fd5f8d7559d6a5))))))))
(br 94 (k 7 13 0xd35ac9c2dcff49da6c10b15a9831b17e938a741d1d46e66d9063b4d37504b52fd523a91a1b2b5157372350b21117699b245d2b90a3e45e367fcb46996a368a2608f24ac832ed4a2acb52fd5229d291d51afd) (br 106 (k 6 13 0xd92e2a92048aa5a699b2a53043654a548f43c92d3654a288d21b5822d090ae21eaa4da6085b4d264454c11ecf43649b40a7a3a94a5d094aeccf549828d) (br 90 (k 8 14 0x132408c35da5715212b109b5b89214481294791851e6083920461304b1a69b446d274be2e8988f26ca71e4db0b14cafe1275c7417506175315386cac52f1e4191a65d96c2ec854d478309b28f3688319c75035832d1b65397e60af21524d94f651289b10625c834c94e4d9dc4d88c3108f4c9d628902931163f9264d94e693a8419dca51e426cee1d9d52d14a31062850ea4f14e4d9269690adb2a4c20ffb28ba47c311a4eb55102bb23f394ae2afd) (k 7 14 0x9c8d38a9d64e5275145d98269c567a0a73647a36b043fe863663ecb04196ccb609b236a3e5a2e91b2372d1762565d9072d60997153ad1aa51566b8930c16ba573d555521aea9264a78aa522fc41b04c712d1dd825489334d2d5f9565bb5c34cbf3ae262fcd33ae2a25b1f82a36bb528539962657e5da94eafd474539560bb55a5a364cf829d6fd535524688f27c6d5348d5898285)))))
(br 26
(br 62
(br 152
(br 117 (k 2 3 0xb536499) (br 108 (k 5 11 0x793f52dd4a0c3d1fb550bf29d6a96ce442d6a46da69f1d45e9331d) (br 105 (k 5 11 0x13eb5215053f4d52941cd942d4a5416722d48d4164227dfab1242a39fb7916a829fb1d) (k 6 15 0xea58a52a91294b4ab2c5528d294234a928d7e5e923528554797ea7ea9665394cc8d264a582a5ac70cf09fbcb1cc227299a36c749ca358a52b5))))
(br 188
(br 117
(k 3 5 0xb536499304a5)
(br 130
(k 6 13 0x21469ad48da96aeb64429a65a9aa6cc8414ec74cca334d626c8d246827d8e656d59928c20e8e506e295c6d5232cc7364b10c2d352bf44758e678754763f09)
(br 85 (k 5 9 0x1524894a51bf47ec9c4ae6693b0451a4e8ec248e93ed3) (br 105 (br 142 (k 3 5 0x84ad48d2f499) (k 7 15 0x14a7ed4cc745c3493299a362f4d5909b27ea7c2a4b14f99c7e91a7516a58d333657a7ea446c91390a467fa16848911a5fa8a8d52f515338bd454fd3a91342d3e8bd542148d145622fa852433b3656a4c8996a89f1d54a155ae89136c85335ed1c89a364fd1b9ba16978bd9391567a2f2b)) (br 145 (k 5 10 0x4254b1fa8e8fd63955605415756a6ccfc9fa571528e8eccca3a3b1b) (br 70 (k 4 8 0x32d1f54962fd162a52f4849fa1a62a14562b5) (br 65 (br 160 (k 4 6 0x1153f45a9fac70d95a9aa4c94b1b) (k 6 15 0x26e23b374be4eb9a8e6393b5ce36a695999ad41b35d5fdad5b4bd5348da7d2b5ad2c5122a908b5848b563df48a9fa3fe66212b545d8f55)) (k 6 12 0x4887a43aaaa9132d52c4a52f4479020d59d9dc63c7c932148a982bd4892f33d1b42cff9590b27f1514afd3643f59e5b9866aa42639b31b4f884d563ab5))))))))
(br 176 (br 117 (k 0 0 0x0) (k 7 15 0x10b7d1b3555041e5525590a698bf34cab2aa292aa51588b11a6d91b34152bf43067ad0a525894a8d11f5556246c7463946429b269c54556ba12439144698a8da429b2bd1024694a5e899294bd6cb54849669b8bd2da9a296a6a3b0923efd9488317b2b0d247cf29f8a859a3f6d5544fd754d6c893a66c728c93b4c8fc6cd958ad41e43f56ed92154a469aa4e4aeb656a1b251bf46cc6d6305)) (br 117 (k 2 3 0xb529499) (br 90 (k 5 11 0x28d6e7f99e28d7e63a0c468f44d91a6711e469571d0691fdb226cb16998e9f) (k 6 15 0x5f956a91b5455529490234a34d336454a2a368a21b4d234c8d2ad824b5556caf455529235fab104f99411205522c51b05264415fa849056c88498240cf4752123c984d996a948aa42849b2d5))))))
(br 152 (k 6 12 0x236429ca8a96b4c46d27414a59ca42a2a5ac70c734d4a2951a31cd35e8a54a4255e56afd14a2949b96a3a7e8b53f50a4cb64eb) (br 164 (k 6 14 0x2345d1b42946d699564690b2d5351d10a9694a46af434d4a6c90a5ebf4848529026d985654a5fa368b11a57aa69173665ab50fd4b54a469626ac14eb) (br 188 (br 94 (k 5 7 0xc124ed90bf548ea5291afd0d35491a428aca156b21) (k 7 15 0xa68c13667ad52142fb459eada75a944c84c90275d94d501c97695aa4818a962849d74d23ea6df4dab50658c55212c77148a2348bb5c55531e3e498c72eceb34cd930491528498ba30a44a55a81c8eb8aa52a92342d62a69a44613650afd0eb4bd135a9fa3a91b1d)) (br 70 (k 4 11 0x34c454267a8aaa52920469264b1) (br 94 (k 4 7 0xbf2d46caa4549d4512c469) (k 6 15 0x26cab27c368c26ca7a1eaa46920499304b141440bf4751b2685654a4d97e9622e882bf4d94267aa5)))))))
(br 20
(br 62
(br 94
(k 7 14 0x34b541296a20cd78a8d726c32d2c2e86236d85522a561248a22ca3aa2ab51e4d21af4b4c42d13e6ba6cc217e6bd75812d52d58b4c2a6369393d2a67220e4796eb59089ea628daa4512c65a20c5135e2ac7036c1cd523cb735c9f6984d8ce8eadc7520e8ba3e9f5a820d1ea92cc9f106a34757ed90c741d067f88f98e839c8ff95a3a1173fd3649962d3235aec1)
(br 106
(k 6 12 0x12e479365588118c8b41a5625c9b3a8612053eb50a3498ee8f9968d1b26b9824550932d02a512b8a8ea2fd0720c9f295b299)
(br 90
(k 8 15 0x1d5391465bcac619d658a7c28cc14b8c734c67479361d44d8eb394ad1d12c3d1869f3bcec5195625cb3234ab0f69f26e766919e6388eb1ccf34d1e11ec734cc3838c74556e51858a0d1d609d69309333c832e9711fd2f2aceb4789f5b8fd1d6978fe8f2dd7e455b61d51d27d8616275a0d3927e99a72939d71d60c7c3c8aa248498d29ca0c5bcae2a1a4931c86d5fa51aa4511a4ea136d3304c25c52f305622c43095258b4c3fb1e632d13e25c8b23c4bd3e49a8d7e7587f6192b47582d9)
(br 82 (k 7 14 0x3f4ab518e62a4ab4b916cb0fd2c52f2ad962c65a2c4ab49b4c13ed348d6e4bb64eb0b1698de4b97e75841d717eb2c46d749e9632d24cd93ad3e27ac6a52cb24cd91665f9d6759cb1c3ac935f88fafc479570707f1b63e189626cadceb41b0412e4592d63b04a307f608ba3d946bf2acb38a96e2ac8d17e774153b20b2d7e8549632d69831c2dadd813ca82aa96296b4c58c1422c7760a5db2d7) (br 126 (br 88 (k 5 10 0x6793f3b2b660956cb156979831f1a660a5ed94b411552110c7309b2608b529) (br 96 (k 5 11 0xa90a3264ab5f8ab5bcac8f9b6349b25197e69a5ad715255946758aa831331d) (br 70 (k 5 10 0xd72acdb33d3b08fdc67a30cb41d425dab1a20c63a7e9f4b67a8aa5655b2cb3) (br 108 (k 5 11 0x4badc9b0f24bacca3045a7e91a37410f52d5f8651260a4b48b35d2ea9) (br 101 (k 5 9 0xeb2fcb716e4f9d77117e3c9d7b3102518b72052e3d13e7f17e75d6c5192eab) (k 7 15 0xb0ee5372ad2315755155dcc14eb0c331cd7dc9dc5f89ec7e0a758c45ba5e5598627cef7304197e75c7cea30b1b811554163f6509e8c3053ad8e61cec3fa5e6b8c4b0a196e33d6346196f65184b61d5053ba632d)))))) (k 3 4 0x24284aa499))))))
(br 94 (k 6 13 0x1267917e65863adccb3c8cb23c9260a941b475698939fb79594d923d6a5593d23cf207520c5f7e9a68b5faa423c43a4cf2b118e608d2588bb3051b061bcbf5528d) (br 106 (k 6 13 0xa530434cd9304f236579549024c9b434cd9529264f9523d1524cd343654a4c9533d152349023645fcf54a5d1331a5828d) (k 8 15 0x20c730773c9329b24e97a0e899d623e131d0b14c8a2349313c9025d162264da8ed344d8812a51e369155b9832d0ff5b8d90f58250d5547d9613e612051e45541644eb2ca35e2a6ccb496df4da1b23bb2cb723c47ac4ba455391b284a932d1af3722a6088f84afcab32235d4396b4e7aa50d92c65a1b32d4267b0506145502548bcc553247d7923d311364197e2a499bca622fc9ba18ff59aec659ff2b23e2dcbb304a96c8bf414ee1830b4165ad718e3b8b88971f23c7765a7d4a0eea516c8132c2d9963b924510b6659e46905f986b58f875ad4ee34a645f88aaca67c7d3b4b56a65aa4599965db64eafd0bb3085155565bf54d12d0c4cb7ea0b3d0ee83926096fd34d2d659d45d9ae32c311ddfb15548d23f4cb4c8fd4f4247557ec7c47d4a310c34927a8acb495976cb1a582424a5475628d))))
(br 62
(br 152
(br 117
(k 3 5 0x5f986b536499)
(br 108 (br 142 (k 4 6 0x52d6b394cc9916d3c8ca55562fd) (br 79 (k 4 7 0x12d9cc5d1f0b59cc6c8da3efd0d530d6b07) (k 6 15 0xfd2c62ba42af4b1264a535418ad7528314a3d0835a9624c94b8d2429fa5a859fb5516a28952589326a9fa2c4b52644952ce42fc9741d52599625297a6a88f41d6a75))) (br 105 (k 7 11 0xa55e56513e90ac458a438d25a67d742369f3083ca7d624cbf457d33528a9414d529499b28a52671a32a5199e9f58ce45e91a6a854933213f6f20bab5c6905356ca0c2fd234bd29424cc2b52a5628316a829fb1d) (br 126 (br 82 (k 3 4 0x116cb08d4fa72c7) (br 76 (k 2 2 0x1a4b1) (k 7 15 0x23ab532c968cf31f1a6d41120a31548a220acf30ccb348c6986b525d05409d4968e4618d225a8db3cc730e8424d1d47cc22884fc7ccb54de4a3a3b290c28516a0314b76aa9144693a8639874204fb2c62094d2a9bca528d1860e49327d8e25f052acb72d4cf5183909552b1))) (k 5 9 0x1234e40eb550eb4b5ac848dcb42c499429395ac141d672a514b27)))))
(br 188
(br 94
(k 7 11 0x10742da6b5028d75a6c10b75a9475ac5bc1cff2ab172970b6984be0e85ad4bf63c84558c130d6a5048d3046b944696984fad428a358f15155195a61448ad54655f84f9070749d1f44c93a2b0b4756ad9)
(br 106 (k 7 13 0x25d7d1955548c1a4ea2044f18c8b4193b3665623e51b653eb509f2aca334e76498bf27cab8f9966ca4424ccb1a62a8d869186121a4cb69a3427cd730872a50aec851b4541120582488da1a42d155b299) (br 82 (k 7 14 0x1a64c962fd1a6b516ac8b050916ad93ac849d7550a928cd34ec51b2ceb5fa2e5b9ff2b17e758b11b582305321b2cb408849facb204eb1ca0c24c85638bf117050c251c24556127e8e5963f5090843921493699d66c85a9842d0e465588849b2cb40a7c30460916518ee818a80b4c24c90297415b25048d415fad7) (br 130 (k 7 15 0xcb2563959441a8e4fc7c9da3e484d33ad26b291f1cad408a2e812fd0455275b645125e8398633d6a69109639b2679d6810d26c8a25c51d30a1432d1f1880f48b7ea4269b2cc2348759856a8d09aad6122d48d908a32d4a91462d6d4add85fa296548c2fd0a254a15b2b110a2a5fa15d52c62fd484816c9d699) (br 138 (k 7 12 0x1551a4ac9562ad23aa86517421c88bf48caba08311dc69469d6a92aa958ab4891a47d52c114647aba758697e861364aa842c11fe693aca94188330469b885fc7d2f27e97c4d0b3acff4f8359dc195833b1d69318e1ad828548861d5d3b26e93b6656b5) (br 142 (k 5 10 0x5f957550a336e12aea26244691851f7e9d6b523e47d6a75a3499) (br 70 (k 7 13 0x48aaca31d60c4611a4ea2fc7732c4ad966912832d7e758c48aa926418e610c212aa4736592331e3e49ac44f9224091b4fcd349c408eb2108358903093ad2649d3f4cd213ad09c08933491b29b09484eb9d84d97e7520c7ea449f3ae3eb5) (br 90 (k 8 15 0x2c4c115529d62519442a5162ccbf488cf9593e3f52742c47c6c8db0460c850942d5c4f8db30d213050a6923641e9669a7e50491184a5d758d93841b1c58b04d390893a1683d2d3748e12425274aca0c4d23c085fa4469a368327ee69314b5561246d2748555ae981b6cec163093f521a3899a4283aa85fc246398321182fd4884d97efd424ea27e99a36cf4fc7c2138d1543d41899a0eaa1fcd32fcea4fa56d9212eb) (k 7 15 0x750eba5156655541a4316ca3e993ac851554b8ab9b33d4d432cd989a3e85d557e07230d55561d422cca41956918bf48cab3b90a39264da887221967fa1652d1b6cafcaba09d6a90c75557e5546c8a3b5585a614669d5556b1)))))))))
(br 176
(br 117 (k 2 3 0xd93053d) (br 130 (k 6 11 0xf26587e9e56624b647513f46d39b28479465f9d7426cad4d52344f54a6aa641b48b2145118e791666996e67a8dfa4e56a1063aab6fd0a6ad9ae4cce5b2b1) (br 90 (br 89 (k 4 10 0xa336c25ca523c933a93e33a3a5f1b6a7) (k 8 15 0xa71fe835c52b083498b14291545eca162fd45d099d8aec557a6cd551d13641a3b1f08319db28a8a258a3c83a56574a5cac8aa0f1662d2f3fd074f94b49d098e92727d1d8f93b5951d47c97a83153649fa76a594b7ea3b09aae3c45682a59074fd2b4bc9dbfd17aa94b564b14bc46d27418da8eafe3f6321227d2b8aaba5552b6c9634d20e84a2a97a567fa2e13e67d2cb110633a3a4fafcdb4be3e4251d45f82425154bd2b3fd1747f5f37)) (br 106 (k 5 7 0x8a9e46d09347cbd8ab044a5830913e539025297ad9) (br 94 (k 6 14 0x5743c8a26d05169a140fe9989f518d7369e5411248d1443a9a5a7151a646956c10d4aaad32fcf2d9) (k 8 15 0x2aa972ac9186d174690f57e505561969d9142ad3e253caa48534c5f9a634d5627c7528ac447d065986c90a49b4c8aafcab22b236b8d32fd3e1fe47a3e83115699b21e41160b5c6997e9fbe89cb64c11396cdb53d0cb3c862249b21a65497ed70443160bf6822ba4998263c544f8eb09106072d3aeb66aaa50bf5195623e188d33d1963b8d31517e2fd23349d5520c18a9253d1ae6593e7917e65a054a4c8959062fd523cbf5628d191555622c51b1d))))))
(br 94 (k 6 12 0xb514b4f47569aa4b103919552588a2c705a9463909552248a258a3a48b6431ca73a9ae8e9061092258952c1) (br 106 (k 5 10 0xd948b04391443a9066914e919155aa0460a34a508fb661299) (br 82 (k 6 12 0x13ea3a563ab2cd71dc419269ea8e958936bb046ba565a89f20cb5549d6d92c4a0a647e9966ca5281) (br 90 (k 6 12 0x304b114494a04a39068e922559624fc7c23cb748982588a245529409dc2dd221d5a1608c158a4c549554a50224b643ad9e6c8a36998627c9325d6e69) (br 126 (br 88 (k 3 4 0x1537156529) (br 76 (k 3 6 0x1b341624eb2a571) (k 6 15 0x23e659269114491a041248a109d640825eca82b2c773ac721292d415232fc65a0c8d3aceac68b29948d3ae2a94aa413f5954b651d))) (k 0 0 0x0)))))))))
(br 152
(br 117 (k 4 10 0xfd176268bada36a9ab54148d) (br 108 (br 142 (k 3 5 0x54d6b394ccfd) (k 6 15 0x13951cd735423d52599623a8f25396a5f95652af42fd4e529743a94a6aa372d061528f22ed322a50afd)) (br 126 (k 7 15 0xa0a9296ad446af45ea8aa4a942ea9930a42188a2484d21d48d1a446c7d52428611a57a11ea29849952de411e753086997661528b51dc4524861ad49734cf23489da3e49a9234ad532484311a6f24291a1a663984695ee8416e6991e612054a428bd21552391ae5da3b29) (k 6 13 0x9c95216234e865a908b11c882cb521b285e8ba46c86f214ab1a2a52d311b49c9ba966997f215ea9a162bd1d65a4685bcb54a8e92d2960ac7))))
(br 164
(br 117
(k 3 4 0x182fd5353d)
(br 94 (k 5 9 0x9f29d0a610c26d09f2acd3428dab11a434cc25d8d260a344d8d32d4bf30872a5) (br 106 (k 3 5 0x2d4a56ccb53d) (br 130 (k 6 15 0x5f9565b9b2959766117e5992481245fa36475244491435d9865aa50c248a342866d1d65aa69098e91ab1) (br 70 (k 5 11 0x2cc94aac6398213e61244819eaf294a9455a6448ac51d) (br 82 (k 6 10 0x185654a6fabf296b51135fd04be96ad3109308611c8c12cca72dd176c89734c830c15f936419b45d9965d58cb45faeabe9b23f57d2cda642c6c98f1f2ce5a91883bf6833d) (br 90 (br 166 (k 4 8 0xb12e87a698dab2c252d) (k 7 15 0xa59b648d7f0946d1744c8f88f47e26979b652cd30c8c4d073ad5484a36b342f42204692147206d9852699136539a41dc6924c5d3aa44850e6f227212c4d5936c9ca12608622893948afc39b28bf94bf4849026d35a34284bf4c123c5d3a85d5f4479d46d588b71b5b32d)) (k 0 0 0x0))))))))
(br 188
(br 94 (k 6 12 0x1565ba467fb051d99883c9d1d45e8ad30a593b641a55230962304da2a4bb1a4c146885982b52359d4dd0b21063ad4ab11647afd52368ab2d4d3428609841283218aa4694a51a1854afd) (br 142 (k 5 9 0x5f8eb46d4d899b6b5053a14751b61289ac458c148d) (br 90 (k 7 12 0x176cc8ff9fa5669c551b106489770902e9d5521d4834ad3234d22184513043ba444187747aca99ab8471acd211f6555d0a26427966cf1553ad9ebf2ec4fe2627d7ec30ea52922c18fbf4d91268f8d610a9f2ed1e2ed362a46ca0430a3d066d) (br 106 (k 5 8 0x6ca2b6d0f484d345d1156995752d3f34d336089fac695c55b33d) (br 66 (k 4 11 0x15653845aac5d2346cc14eb54bf54d2c4c1) (br 166 (k 0 0 0x0) (k 8 15 0x1b4eb4f46ca8a8a9d603d34e2ad922b41095b2c8f48c25055167a514958a930460ec4d38a8d9a2cf6fa45482c24ba32d1f11e4898265cf43048124440aee2a69db4eb46a940bf3ae7e9ba0e7fa9663aa5962ac12a7a48ceb188322faa435d524d93e55a7a51031658ba2ad82911a63e498aa82554c7d3211e46b2c8b1dc930c72dc8f3ae3e34d2627c7faed2b659844acc2d90ee3651f3acc2c10ba5fa261dc933646c8b649b4f2246893a09d691083415b2594eb8f8c749a654afd)))))))
(br 94 (k 4 10 0x14a3aa529eaa48d0845491a512c46c91a69) (br 106 (k 5 8 0x244992a496ad5211594865a3692d9eb0456521968a9484999eaaad90a9968bb09) (k 7 15 0x2062a4de133d3ac1b5826c9522a4d91c9620ee911690275cb45d08f2dc6cb065a1e9d623c4098247a0cda2c4914a535535718ead4b28ee948b724c5d488a260965455294086dd953223c6c926910e43b9266c922a91b299204eb52bf456541555b21221c89254cb5334fd099e96275c1417154932fd9e9d68e8a98aa5219649a44eb08aa920529529628d)))))))))))))))
  · exact (br 115
(br 105
(br 130 (k 4 8 0x638fa44c89a3c7d2556b1b16a63c8553) (br 161 (k 0 0 0x0) (br 152 (k 0 0 0x0) (br 127 (k 5 8 0x599cc842ecb52f6722dcb59784ce9e9bb5cbb608b72ac95264c12a59715) (br 141 (k 6 10 0x4cc52d5915f2f5aa672b26a48a3a90a7226f1d4a52123aa4ce56a0954e53e4dad4de2f4973044f98eb59991d525394853313) (k 7 15 0x3052b2145aa56992ec95976b723a5db2c5a6d65aa66a0a6f391762ea9eadca3a695b20d3b97c9c95a52a0841a3a91a57154d582304a52a44fa568ec559616eb1863d55413a93b535518e95195c552918255cd65eab8b516b4f504658b553ace28d43339c8914ad39938a9274992d423eae278fec133c2cb5267ce64313))))))
(br 99
(br 130 (k 5 11 0x2724ce3aab8ae9f51730c4dad4a923a9aa866e2d54d4d4c34cca18f8274f63391eb55e6931b) (k 8 15 0x4dcbb26e1365b997872aaa0a725ad5e5e30cb59493b2dc45a82cb0e22cce64232c2a4b165c8467b06662728b2dd4b93c4c182afa829dc55334b5279c88aadcb14d69a2825aa665bc565f1f16a61a6630e3e4ceb64bd57135bf927c7a5f5d11d27d1e4bc97a6d6e60ad497a3f3308fbf8a3a0d4b1d63ec389a631b50c5551d58d454fd33978a326ca52a447438a7c9b5e8fa429532165a92121504fa2957a1264b966549d5219ed5563475820c190b2c55506b1a3b2f9691d50cbb9382ee428ed0d2d2534925a49ec62fd768ecc63717))
(br 96 (br 141 (k 6 11 0xb54ccc32ce5e56b4ceb28ea5f2b1865d97f1f16a278a92c58657d6e57cb72f8b528ccb97a3e4d51d5fc4d4307d23e5aa2a2a50e4317) (br 164 (k 0 0 0x0) (br 138 (br 176 (br 90 (k 3 4 0x24e9ba731d) (k 7 15 0x4e53f5454512748d4b535aea8ae28e977910f44e4bb5656d544f2a2e9493a2e2af3d5754d6b9769cd0449cff48dae5da3b7d13228c9c8ea993e87d5486b8b29c9067d2665d9357d07d5f4521e9754a5351d4285191e289f43ea957b55)) (k 7 15 0x12b44c8f3fc8ea46958ab25448a9cb335d1d998998b2c6d553d31b1352d4610a2ca9691d552b9f94b4acff5795d2ad3d56d1393cbcb391e5d9ae5992b554bba587d6753d574a8cb4b228b2b58cbb35c91d56ee5e571c692d2faaea5a9d42d5c566664ccbb8f92b0df7d282931324ad6ab7939515e47135cbb7fd34a0aaa4ac9bc7d132c94d4752de08a6a3bc12094f4cc5ea5aa6d04e339)) (k 5 10 0x4dcbb32ca1a7b572ae9fa4f2f051dfd6f53cbfab93d0ca5aa76731313389a4e9fbfcaf)))) (k 6 12 0x28d2714b44cbf4dd1f4e636aa91b44d1f5bb0ca504cc15158d94e20b1b5b852953171fc9e8d6aa93254c55962951b4757e6ba4ebb))))
(br 152
(br 56
(br 106 (k 7 12 0xab2cd1b33c5f54148d0518a4224abc35d5e9728e96a424e91b4a51322f634f90552d13484fd95b4c25a919871f2adfa17e69bf5334fd1b24721899218baec4fd334b527a38851f4b22bc9d2f4b33a9174a51b41d3e4b5239591346d174b576d9) (br 130 (k 7 13 0x21463a5a9d0c3428c34ebf43f53a42aca7909d2344eb4e425343ea42d39c8cb5353950e5a4744d5145b94632cb4639a69d1d4969f431cd312e42969268d81853e8e4fa72c718e57a6e8fb2c44d1fa3afa47ed69ab3c33e728ea56c31393eafdfab10ab2cd1a4ebac12f81b1caf48e725f93955d43968272c7539465597f134b43a90695c8c63c7dfaa5) (br 142 (k 6 10 0x67a748f9866b99e2c4d72ecc33653a851d61fa81a72969d78542af44e52d215a68f9212ae0e4b47581d9491a6e5f9d735) (br 126 (k 8 15 0x16293a570b25e838bd2649d9ca565dc8c4f97695c6c1e455589124e92346c654684f90e1ac8728d5d4592d538eb61af4919a69b91a5165ab112d34d625597641d86a142e14199365424ba74eb1233ad3a5888a8d1436d1433d3a8aa28491a363acd93aaf4cb7516335e6e27479a0a465f9d73513e44d1b47d766b895976d31767fa26bf2ac53a7a3ea345f9a6652368fcb4c21a62ec655f957411ae8d2372de48752773220cbf27a3ea3432e822907d85a368fcb42ee82999949225aa38bf89a3e9f4ac5e91f5fb5cf20f36d2475d247451374cd4b89a468fe940f2a72670ace879b6df4be94ea7a66654b672a5) (k 6 11 0x69a465f88a46903509d7451d434d039ca94a1a4214255c0cd33ad961b2759971740d6e49d3711a5f9a66c9d71723e65c0e372d)))))
(br 68
(br 106 (k 7 13 0x2268da4e1471742d052fe5ad313a28ccf2cca52f4a0a5a46a0a9d3089dcc94224e91a37331768b24696a0a4ba9d5246cff48c4cd771f41c8f94696c1451a0f55a8bf49986596e2fd76fd1ff338985f92f47d2d49e56fd5c6361425ea36bf8589f46d27838a31472d4dd232fd2f44e2ed9) (br 94 (k 7 15 0x42cd955c42c5cbaa9a42c6c195a0aba53db41ea5a3511653e14a15292721691a374511653e14ca53d3350485a0745aa863a5665c8c53afca13a8a732d234b448d1699b4d0afd0fd41d4d23eaa3f47eb64cb3a90b1d) (k 8 15 0x2da13b17a2c0c8ba468fcb45b92e579766b8a6a5e83aa51a4c93b213ac5b882a9c8b5493329d050a7134ea32a0a1950530aa51a2aa268ca3a8a30f4c742b65321a65dccc2fcea82a9c555753aa0a990b747d965d8a72658e20c829d49f67a15622acdb2dc46d3e95b4cc720a428ea95aa4991961d58e699d6a1075234a9aab64fa47c69adca92ac45946549b6b12cc578fe51952bf11b41d1f6353ec711f5b98e5fb5c8d8b68cb414cc9929d0e44d1f2d94934d0548ca759aed4a050a0b1347d216badc6b9a6bb26acaaeaa294ac73accf4ebf47e9d61427d5d48d275b235caab0a828c7428c73ebf5631d)))
(br 50
(br 80
(br 137 (k 7 15 0x1393549cc75051863c97a4b89c9dd4152575282a4d4d275a976294ab2dd33354c314a9734cbb9e88eaeabec143cb22baad4a0cd53a2d46a96aa929a56d3fd58eaa98a593e66f2fd046d55fa0eafd9a94a2a71d49d6a30c752d5aad90bd639b2eb) (k 7 12 0x53539265053f4d506bbf499859238e92f50e2e49d1733e3642d17415ab5b1a6416067e82fe3683bf53516b1d1fe2691ad56c90575d2446ceb8ea0a5e89ca868da9ab72165a3fcd717a699dc3ed4c5ea35277e8a3b65056a8b525a9ca3b536548d49ccf3ac9b3711d4b606475a618e93c2d070bb91c151d7e91741cd56c90b45dd6a7))
(br 106
(br 108 (k 3 6 0x264bd5b53d234fd) (br 76 (k 0 0 0x0) (k 5 15 0x26abcaca13e40842611245112779164691d5297ead48d1faa5)))
(br 94
(k 5 11 0x58af2b2ad50b21364365035ab0b3916e53cb496cf4eb)
(br 130
(br 117 (k 0 0 0x0) (br 88 (k 4 11 0x5ba148d63c8490ce52d12d63c0cbf33cc3) (br 129 (k 4 8 0x1394b4fd54b1cb736ccf) (br 105 (k 0 0 0x0) (k 5 15 0x14b4fd994e5335458ea92acb32dc63a2f2d18edb2fccf)))))
(br 82 (k 4 5 0x1b21d49f63bf431dfb35) (br 126 (br 108 (k 3 7 0x2fe3a3a9524291b55) (br 78 (k 3 5 0x908d6348f2b5) (br 76 (k 3 4 0x27a81d5485) (k 6 15 0x23e9da5a81d549a8d0db5394d4aae25412aa96dc49aa5b593a847503b6a6ac2a9a611a6f22fcc323a6154cabb3ea233cc394ad4144c254a528517e8d)))) (k 6 12 0xa68ba6d97f213ac5963634d3b908c7554cf5460617eb56c93275c753d103206318f24291f1b5acb48d)))))))
(br 44
(br 62
(br 117
(k 4 10 0x9e8299e8d97e5e986b536499)
(br 76 (k 2 3 0x82a94d5) (br 94 (k 5 8 0x5956b390d332e7234cc742cb49690b4d25a3acf49ca36d5) (br 88 (k 7 14 0x18e8189b28c8f96ce5556254d584518498614fb1cdb146cf2ae96a3ebf30d6a22853936b5154a3364eafd05a94693bf503b0a9b35093ce4d92352d7eaaa9ea6aa50b7aa23093b4b67223c6732e96c74cdfa518c733c8b19eb58189799e83af24e57908bf44fda57ed85a705) (br 106 (k 4 7 0xc379135297e939535b2b5) (br 108 (k 4 4 0x17e4e65ab525a5991afd) (br 70 (k 5 14 0x18efd089a3a81aae8fbf5274147ecb51b678475faa6a0a96a3c309ed8e25a81985a6b5) (br 90 (k 7 15 0x89a0685aae8fa52fd4b52746c8e867278f213947595a88eafd4cd038284146c7996b1c44dfa8d88ea76fd4152d14c6763b6c1266108dd46ae949a4a88eb2d26f1f7eafc4165a08290cb496c15352ae96a06fd214c225aabd444a186f24850510b2db2849bf5054b49ad305fa4f1326d9156dfac3) (k 4 7 0x852365197e599b625b391d58efd)))))))))
(br 117 (k 4 5 0x20a6ca34135faa2ad42a96abd) (br 108 (k 6 12 0xb330c999165383fafcab6aa34791b5351fa8508b226a77ea941e65ab508da0e6d1d4855556a46a7b1d) (br 60 (br 130 (k 3 6 0x12d0b525ca358bf53d) (k 6 15 0x18e61b2ab15a8b55d652a28b53abf46d061bf56a36cd42eaaea96818d458d558d595295ac753d053e14578d4754f5faa503a94ac728cd37e96596869ce67abd)) (k 6 12 0xa541485033cd351cb5453543ac7672b524e5e92d154968ab553a872132b5514a51b562154751b67a155051b1da96a26aaa750e43ade42ecc730e264194f3d18a52fd)))))
(br 38
(br 80
(br 117 (k 4 8 0x20a850c733d1782a349d2f49399e8d9b2b5) (br 130 (k 6 10 0xc72be72851e49d2d48bd145a97630c8b29e53b1cb523ebb25861b1c638af1f2730735ea64e47d1d4d59e85d8c51afd) (br 142 (k 5 10 0xb11af2fc2b2a851d44b5b23ab7b552726c99e9aaca9d0fd6ca34bd) (br 106 (k 5 10 0x13d48d2742c5ab62e4b324f672fd2468b96b4516a8bcb47ec6c83a2eac8fd979079e8c32d626d9) (br 94 (k 5 9 0x554a55149d0a99e52730c5d5a85da5691d54ea1d68afd) (br 82 (k 2 3 0x15d1f52d) (k 7 15 0x11724e67c6c27cd71279cac479362c28fb4b1772f2468fe551342858862d911348f2a468b1aea145d0a9a68ba469f6aa364312a4589865da5a851f4ea2aa5d9234b52947f2a44d2947d0ba9a4ec724ec3129caaa6d35abf4227556c51a3a8da4ecf40c334cb17ead4d98985dbf54591a3e8d8555476392346da6fd3e889a3e91a36fd5753b35)))))))
(br 117 (k 2 3 0xd9474bd) (br 108 (k 4 9 0x1a65493a851d4d52952d0c2a6a5ab5) (br 106 (k 4 7 0x4ebf434c8b7ea4293a36b5) (br 94 (k 3 6 0x34cc747475294b5) (br 82 (k 3 4 0x12d25a829b6b5) (k 7 15 0x13e40d2d53c142428da569f20e7fa4c9b7eb4c1d5fa8d0418ce47d134fb1dfa13efd34c69c160e4d63627c5395647b4d6e1ed1b2ddb61264f8eafd1fb0511347dfa8dcd59e18e67a0e93bf4b746d86b520a1870520b357e88f51c63ce43d08f308f28319d6a9d0851b5fa469054ea649684fa466796e6d986b5196ab0752658e229968d7e93aa9)))))))
(br 32
(br 62 (br 106 (k 6 13 0x1211fa256fd49d1ba8921bc8b1d54eab2ad425c7f5f9966183d1179c9064fd740d1554242889d556a529551d57ad9) (k 8 15 0xa73acc33aa84812143aa3b350bf4ccab10a2ab4ca3aaac451d2b9aaa4909d61a65fa9ad923ec707536696aac0ceb8e95747d9518649984408c22523eab8c79c89b24cc231d52b10b16794263986757e867a3b3940c29c69a0d3785a0647d378ebf43f66e31d071b96ad41d469a8c5d2364798f2d5aa3416e839ea56bc8204eafd1a7072a2b2add6a185651faa94283aad51a4c863a14b518eda95553672cc8852d6a254bf448dfb2d5884e67a588eafd2d52d50875544b575c14968cb3654716b3931c659b2757e8fd36cbf31c7582a9475aca2aa75d34aaa4275a15651d63a2154d5565abd)) (br 158 (k 4 9 0x2dcc72ec36b65faa54743c94abd0a97e9b2d5) (br 170 (br 117 (k 0 0 0x0) (br 108 (k 3 6 0x11654bf52d354a5) (k 6 15 0x58e268fa46fd05f946fd5a94a82a8a5e9e4475fb2d061ad4d57ece4215fa968214eafd414a59cac4a959529))) (k 7 14 0xeb8ea8a9686d9d5fab50793aceab2963050b57e8baa523428a759d4a57e8baa6952bd16a6cb5458853a6661a0a857e8a094efd52896a8ad90956a365aa294b52a4eb5e8d423681c75450d951cb56a655530c72ecc328ceab52168dd15fa162fd1fa2ecb4a9828311a47e9e4a95e8754a4d30fd3ab65aa469d76d))))
(br 26
(br 62
(br 106 (k 5 9 0x3f49d0c21852934942b50935b54d5a94a27d4234932d9) (br 94 (k 6 11 0x139308a24e4d2b5234eb28475139536aa185035a8a1528692d425144a1b29b23acb43acd94b6aa2a4a1528db3d) (br 90 (k 7 14 0xc4af2b8d34a52359d12b4e571a694a46e1495ae3952c648d519cd7434d3328d6247d95a8d5428636909176c89ba46546ab3b2841ed8e99c7dfa2b74b5560675c749c9038d85f9866109450a75fb2d09cb1e429689cd44549437933a429429fa6651ac5fa31c69ac469de565819d705) (br 142 (k 5 9 0x852aaa13ac8d1147514275cd4484eb9a92db28ea9d069a145398699bf47ea8d6305) (br 78 (k 2 3 0x1351d4a5) (br 82 (k 4 8 0x12d1a6558a35f88dae296a3e9f4e58efd) (br 70 (k 5 7 0x48d526c962750b1545fa909d7050a9828fd3a9b32d) (k 6 15 0x63a6b3d4a4753ac23e91cf60a1281e83dbcc14c29493f4b495cd5953a891a42ccc14659d66797e75aaaa49aaf2d316e6398685364908aaa46852aa57543351869995251c14757eac4699d699))))))))
(br 117 (k 4 4 0x5543aaf47ea8ab516b05) (br 130 (k 5 10 0xbca14a507921442de4b153a8223ecb36e662f28561bf4b5) (k 7 15 0x2153514144d4b619625d8c39a8aa4ccc30a62d8eaa742bf40bf2ec6275554851a658ccc10e311a4eaa77ea3463976998d3174bb3654ea525252d55819b29991b40cd99c8619e4a90ba288f29d05d3c8a242ac5faa2851a74d996ad496a3a186312a5fac282a5392c4eafdaa96a52af44e9322f4af2dcbf1bc2fd5ec37e89d4a56a20c7515499235b2d5))))
(br 20
(br 62
(br 106 (k 6 13 0x50bf45b9869d13b5969aae97a4ec690d31f7e942b52aa5551a9e9fa528618f48b1549d2d44fd7542284a2248d230d32d9) (br 94 (k 5 8 0x2426c9d696a3b5513996b122eac275ad45f4d99cac2a5) (br 82 (k 6 11 0x11346d236992b1d5854b59607b28ec69ca7c4fd1d8efd1474aca17ecd413eb8a469cbf5514cd2d639a705) (br 90 (br 126 (k 6 15 0x1ec792c49f23c89a36aba4e20cb34de3e96a3acf13eb72852b155818c796a7650a56db25a8f942bf27656cb19688f5e4b14ae0650b4caba763b942c8893c7d3b2862623eb6c3) (k 5 8 0x1033ac50a3e486066c9d71d1055356e4791b40d4634f132d206909d735)) (k 7 13 0xeb548639867550bf41d4255484e8794a49d2abf543350c73ae7a3a8311239ecb4a1142751d77954932a882858ea9484c334ceb4e8bcbf4d34b4a14684e8790f772d2942fd18e5193aa6984a91557eafa13b855557ddcb12b2a9b2111f42d237e891bf4d3c4cb56305)))))
(br 158 (k 6 11 0x25aa0c0d1d4149c879aaa3ad317aa525ad50bb5293a30c9d6a8551b46aa767217e63a94f22348b1865bb5552fd25a46896a94da4e9aa8eb64eb) (br 170 (k 5 11 0x4a82bf42d5fa1c94a7911f7eaa4d3595291aa5a94a3cb64eb) (br 182 (k 6 15 0x4e4a52dc2a4692564f9e4ca947395ab0aa28793653952bf46ad9554ccf5a91a5e9394b48ac2acb1d13252cd44e5a12a5794a5fa1d499235b2d503c9d4b17ec14eb) (k 5 13 0x25a4c89d7e996790fd47545355051a6a74dd3ab2ce4829aa7eaa41e5fa8eb64eb)))))
(br 62
(br 106
(k 7 13 0x1322f2d350bf5211869d2761854d5eaf2b28694e84990a9d8838f984aba768f8c4349244f9449da3e4e8ea817e942b5069d54c2a091a22685a0f555a94a4e94d0b31e96b551664e8ab3d0244f8c54209f52cb35192e36afccb30d32d9)
(br 94
(k 6 11 0x1033ad465b96556ccb8dce469986639d685081ad5214b4eb428ea1b275ad457d6a969423ad96731d23e8d828862b559496d563b4d090aa263954d93ad2daa8792a4c73654b3d)
(br 130
(br 117 (k 4 7 0x8d45c8526467a2e5f9863aad49d) (br 129 (k 6 14 0x8badc51d0b48490d8d55475fa296a29689bcbd4f9cb1cdb0a32dd5b9ca5a2c52d47ca942dfacf23e152b1428b1469324e4fd4b52b47d4a3f542cb) (br 105 (k 4 6 0x12b41d232ae9d996fd12665c8432e2f2d) (br 90 (k 5 12 0xb708fd1c47d06ada1689d8c8f94296c748ea5b396391356d8626f1f42ca744d9efd) (k 6 15 0x25aa6ac49925c9d23424c9f2c696aa454a3458a6454af23aa84a563885a5a8fa3ac72dcc39fa66199aaa72a92952e21696a3ac72acdb2ccb72fd462c64b6728eb1cb736d3a1531f4759efd)))))
(br 142
(br 78 (br 154 (k 3 6 0xb5a8a6efd264eb) (br 66 (k 3 7 0x6991e50ac4c32acb7) (k 6 15 0x5b91ed316ec730cd99c8421e492c491b40ec24b50333cdb34cc30b1b6b22c4ae2bce95fa75ad585))) (br 70 (k 5 13 0x792c59e6d9b23657e1ed034b58eb51142c5fa759b2b09d585264a1) (br 76 (k 3 5 0x1551d535284eb) (br 88 (k 6 15 0x5746994255a1442894429433509b16a722dd4736c93a681d2e822108c72fcda2a87a29c3d2fca23f5031e4d950ad46c8c275) (k 6 13 0x1350c2508f247d034b51b284eb678c76d88bceca5c0ca14b565699b241d1b284d93ad8606923e72a6b64c73ac50bf57eb5)))))
(br 126 (br 82 (k 5 8 0xa910a4b91651b2c2fd2b89a5a4bd3741e3691b4c22653d8d8d51d3e2d7131d672c7) (br 90 (k 7 15 0x33cb730cbf34c81a1694a3e44d294851fa691a40e5a4851f9ad1c05a24b6a61655064edc41e89228861a5a69aa2833084a20c550f4a114563550d32c5061625dd09574b51fa893b3911346d9e1ec8f638aac4d867511b234cf2fcd39bb2232a6794683b692946cbe2dcdb34cc326cbf286262fd2d4a54e9f186699ff2b) (k 6 13 0x6c906a113eb10eba6aba284a9aa8ebd68aa9d74d168ba850698a255ac49d4291415789a5a90a468fafceb548bf4b51f2ccc348d4228562750a3aa92b1d4853ad524ac8d91b69a7ca91524e9d54335))) (k 5 10 0xa3b1d0b21242273175b81b66ead9073958d2b8dcb4eb))))))
(br 158
(k 7 14 0x16a9d52759327561420e1683d147ea5a75c141d68a23efd0c37ec4ceb82a741a629d8e310e46998e79226d97ea944b5418184ccf355699d652af4699d66cc74968d32746993a310512045d619565996ea97e88d265b2d5)
(br 170
(br 117 (k 4 8 0xbd18e5199ea2acab54a4d9) (k 7 15 0x4b63a82c0c58c61aa46dad6b1ce4ca9467989a5a1dd952363e0f296e54771528d91a3a4142d4e4790c44c8f25d1a742132169d48d10a5a9e43c8ea5197a4697432d0a5e8ba46945622ed5328c28cd3428aa2eac472fd00c954510aa28a14d57ea5a5296a10afd4b63ad9))
(br 182
(br 117 (k 1 1 0x105) (br 130 (k 4 9 0x152b51b47954ca33a962fd) (br 106 (k 5 11 0x61c4d3a91a3e8db42bca52fd04b9d4832e8a24c91ad9) (br 154 (k 4 7 0x23a36499536267fad4a5) (br 142 (br 178 (k 0 0 0x0) (br 194 (k 0 0 0x0) (k 6 15 0x1034b46198efd3c9a506451206750f58d0ba368a21ea74c4dd6720a33952d2d54d036cad48d2f59516a9ca5a45))) (k 6 15 0x5ba864de36b50174ea5893a1e9dd751634ae27531523ce54a35a82e8a29d2c70aa283b9d4811b4391325ad4c36e554afd))))))
(br 194 (br 83 (k 4 7 0x7e9ab0b4146ac5c4d50541c1c9aa0b1d) (br 101 (k 3 4 0x186fd414d5) (k 7 15 0x264c34296a52bf53526a4e97b1d09d2c5fa75c146cb54264c32d4a57e8fd2949d9a935274bd8e84e962fd3ae0a365abc709930cb5295fa9aa3a3ae0a6aed46c9d62c4d99c92d3a93e3f52948e8e3f5aeb8a3a20a7ece45ec7437b5c9f23a4f8bc416727e93e8e9dc619325aa0c0b3709930cb57ea6a3f4bd8ea0a6a92d355353f51d9b92d252fd1fa6ab64ebc88ec639a6429fa2352d4744291afd6c9d749))) (br 101 (k 3 4 0x3f4a52f4d5) (k 6 15 0x42d1747475c14d50fd2f6724a53e6b9393f52d8ecdc829fa3f51d6c9d7490819d71d5152d3f56a3ae0a4e91a5297a6aa0c819d62d5faa695d3f44c8baa54766a3f4eb828fd365ab13)))))))))))))))
(br 158
(br 80
(br 106
(br 129 (k 7 13 0x27caf41c579564e92245d1354b3c4549922d2941d0b579b254a2ecb25a8a9595150744d27999334b52949eba13a69cbc4ecd52b4a52747cfa44cff49cd756c69b2c9b8badc8391722d5245c8f42d46bd) (br 105 (k 7 15 0x67ce4fd1337fa7e4be6e08b7fa7e6a5ce73154b45b99f2b139454bd89c9d2922b230cf2accb1228aafd4e3e841c54fd4cc2c3649390c4885c2d13a549965eddc999b28a966729488aafc9d2a4b3969371712342d292cdfa9397b07) (br 94 (k 0 0 0x0) (k 8 15 0x3f92eb72ac8b2cc2dc8bafc8b9f9073fd174b84badca732c8b2acb399b6425d6e41d136196614e4badc45b0dfaa91392a56e6789ca6aaea96fd4a57e32e2e85a8c44d0725d6e4adb23650b55946364a35994d42cff2268bb657e67c9c4c85154749e468fbf60e2fcd71fa30d335065b1f23f078291f49ca7a4eae92ebf2cc53b2e16af11f25caf5b94628d961aeaf27d7e2bc18c775b95e459176197e9108b48d8c127715fa725996491a6693a3e8bcac30e3e9194e7fa2e8307d5b95253956599865fa568ba7db315))))
(br 94
(br 117 (k 4 9 0x23ac72fca72669394eb723e93c0d0b28cc3) (br 105 (k 7 15 0xff41c4bc934fd8e2a4914f97e206938da4e9528ae8c454f23693a54d84c75b88ea569cc55275190383c5c63889a723cb1d963d9460a5aea8f394746d272aea74a983a2c0955d154a99c8a32a4794e47b2de2a2bb396265a7d) (br 129 (k 6 11 0x8bbfca711e53aa413e2d96f1729e5abb1151e563a091523f895d54314aaaa2b3922ab728e5ac735d1d) (k 6 15 0x13947458497d342eaceb2d225d9744dd3eb893a710d64ece491a82b727e85a8d8e6b9871525e9196ea1a3e175712e232d435d9c53930e2b2d))))
(br 142
(k 6 13 0xbca92d9244eb424197058188bb2d394245b9e5a675a5507082a6ad920a95d152745453a66a5c0c82a6f093ad6e2bcbb3650949c36cd931cbb82c0ceb51830d179cb650940e0e9d)
(br 126
(br 78
(br 105 (k 4 10 0x13316e58966579d72b41d234b50b) (br 99 (k 5 9 0x45a0e85cbc41a2a5da069bc9c82c7d2d23ea3a7323) (br 93 (k 4 9 0xea8ad05054b51f48c6bb0ceb) (k 5 15 0x28291c2d4b3ad0944d1f2dc91c1c2064ccdb9ba971341d1547d054b56e558b75995ed7))))
(br 74
(br 97 (k 5 9 0x2163c905848aa9723e4ba1691a6683a4e8b1238fa8e1533f55e16939234160eaf) (k 7 15 0x4552b3ad2322a14669cad2f25d278997325e94d261627282b657391884b64af2663e75afc364d35f9d6b115641d034554657875c4d2b455a6919b6b7226919d62168a9172b4a5233ad7e4a68e4ac69c8d2913994c25fe27323838972664155584abc8b3ae3ecb))
(br 82
(br 99 (k 6 15 0x11347d0903f8f4659e54e3e91648d2949ebaa791347e13390879cdc444d1f9cd8c89a1296a2a22e3e9f23e84aec5391f4c91ed7) (k 7 14 0x84c7d0711548da6b712241916ab1964592eb12469689f1fe53a1283abc4fac4ab65b64db1fe83acc34c912bd6e4bb5c6b92948d15425a6bf12350d272fe2a20cbf1c4cb8f96f2fca734c8b898ff1565fc7e12bb))
(br 58 (k 7 12 0x2168a8bf2ed15b48670a55275922a719651915194a763922759bc47d8e69c244548ac9d1f63891da5a684a64519d61cc97244a33ad7e17e5d0a741d8e671ec5fb2d5231cd72a49136cbf5987325a97154913ad862129cb1ceb28d627d) (br 54 (k 7 11 0x4bd334b48192e2055248c7c48c8c31cb734ceb898d331e6e47d334ad2365994699966198e32cc782c5406a675489f51d2b3ca124592e2fccb519691e5074252b48da735054afcb123e91aeccb828ab2a5a532aea22c63d047f9af332662a8d) (br 50 (br 62 (k 6 14 0x18e4c8f65ba9c2a49f2dd8e3ad7f37093afdb2594b72ada675867174a92dd8e31c8b61c4c9c9334b45534d154a4eb4f84247d2d4a53548d151e8963ae5634ceb45522cb) (br 117 (k 0 0 0x0) (k 6 15 0x1fc8f35d7649936d929c5d8feab1ae558ce9114ea913253956d3152b31338fa0ecb1328494e59952c7))) (br 62 (br 130 (k 6 13 0x18ea5a6681909398fed91860e681c7d2d48d8e790f2848aa972268aa8c5f9869109f6396e599865f82240aa4eb) (k 7 15 0x4cd2f4b51f123233ac2e862489715359115248a9b415a76a20c54d36c2535a1409d6272a6ed4eb191a6a078a132d9282b8ed45f996619e4a924461952813af2a2fceb2ccc746c548fd949f8c7b192b48da631c1a92e91b4d153c92b4a6122268fa7e848d55335)) (k 7 13 0x10b41d092269ba0e91a8a24699576d2b0a821bd2247e135519634cc732d1631c5a69ea0afcb3379692045f90ed91965faa4daa44eb5385517e6387a2e8aad94cc5447d07177236ca1212d53902c75492231dd705))))))))
(br 150
(k 6 10 0x4bc8a9d6cb11f6ca123d91e32ce20a79caeab716e7b18e712e25c73a2c6b8976ea2126d1f672cb8aa94389754e5431ec639c62a6191f3ac9c86a38c5453dd5655156e9d)
(br 82 (br 138 (k 7 15 0x459b5b165b4d0931c268b24ab6465ae217663b2ec2a185bb65b10f245a465e5d041b2d431a65fcbcbb750ca488ea3c8a742465244795b8bf368fa34cbb392125d82ab2da62dcaf164912ec5d8ba55639c422d96489ae2dc2e91b754e4ab2cdb27b1ae5f9a6175396ca3c29d76598bb25c7f5f865afd5e07a2ea86bb176836c82eaed8e99) (k 5 8 0x15f392462ee6681a568ba3ed92568b8e24acbbb0a8645d2b2be7309)) (br 78 (k 6 11 0x1153accf25691a3e55c999774d4e612758af30c48daebb31cd33ae2ab70425aeb78acd4959b2859d62cceb34c9c9aec72ee2a9aa8c9ca3f07) (br 154 (k 5 10 0x24ed33653330d099581f4f284b4c973653e2ddaf15) (br 130 (k 6 12 0x47ca9099c7d0745d966b96628d7ed91526d9b2589662a54567c0c5148fc0db25483669acb0af58d9651d845adb291a662a84a34eb) (br 97 (k 4 8 0x91b2e3e85a4e47abcb7) (br 91 (k 4 8 0x25ca32fd0312f45d234ad9681b4ceb) (k 6 15 0xa0a8e5e75afc9c8b23a93e2bd9e991468489f174cf234671b28755c97579d625ceb5395240d0934c8729d56cb1165799e33d46b3))))))))))))
(br 93
(k 0 0 0x0)
(br 56
(br 74
(br 117 (k 3 5 0x60af4d942505) (br 130 (k 5 8 0xfd0975f98627c674c93ad9107698af1d596a505fc7d1348dfad5) (br 142 (k 5 9 0xd31a65fc5d132fa3c889b4d7a34c55091151947923569698d35e94703) (k 7 15 0x15f2b4e49f13ecb30c5393651922958651e52325c750f2915048d8ab0460a742fcd3b48c11832b46ac4304f215ecb36cab2c4b30ea48b05faa52ea2669093e792aa8a0fe79489076c84f91ed34e95e27c612747533ab9ce4d98a8839fe4f96ed328c245a6cb236060592456e47b4d82bd03aa564fa964bb4caf90a6a27c916c85f94b472168fcac9f7e8a29b2488ea4852f44d3e959fad32566caae06d5))))
(br 106 (k 6 13 0x13e7925d664999620d4a4893a1178aaba9f2ac9b2457ad309759869a7c9b29d7a2cd3ad9079234bd488ea9185ec84d940cfda392733d0b47d1740e56c1) (br 94 (br 97 (k 0 0 0x0) (br 82 (k 3 6 0x95a7296b4cc10f2c7) (k 5 15 0x43a8c4f90f1749cbf23c47926b769922538a3235b22ad1f45cd32358227d39639d715))) (k 7 15 0x5052d2fc758eb4e9333523425aa0a748d6093275c5459986bc891b1c67b4ca358902488c724c23e832cd8eb1047b65a6b736cab0fd42606cf0fd6c98ec34e848d2b7e87ed1d17aea5a84ac51a75c1428cfd2acb141c8aadda617e55a8c7325d9641496a3e47dfa9f25a25c96afc8d4fc542d9463092e5f9d58e16f2b16441d1c146409665b3902767295c565ab49d582a5))))
(br 50
(br 62
(br 106
(k 5 7 0x2ccd908b5585f5993b4554ec112b48dfa455822cdb2a51b2bd)
(br 94
(k 5 6 0x9ca5ad32fc6c982758eb3065b55085cb5a65597ea5)
(br 142
(k 3 6 0x97a65b29ca74cb)
(br 126 (br 44 (k 5 11 0x53b1cb72cc8b0d353a8296a465f92334d2d52966c10c72cd4a4891a5fb64eb) (br 32 (k 5 11 0x4556530cb30c730cb7418cb9ca566baa48d0d9699567591ac110760891b4d6e35d3963966a5) (br 188 (k 7 14 0x1a4b3266a5a4e819052fec675875afc3d9d6c32cd1622693a16bf1b29ac8cab18e6ca34eb9f8b331d0584aa4419d66ca744691f32d03534d9aa91f2cca740ccb3a890a9b555a70a40ccb9a8bf34eca75b045f96e2dd2e4e9a66c83a9858235c7520d32a5) (br 20 (br 96 (k 4 7 0x115644eb5554723e44d6f2b25a4697ed7) (k 6 15 0x12d639b26b99e618c72de4632cb7558cb0631f21282cb4d95f905454d921682d978275aa4212c2a2ac72fd528d0b73ad529d0d35b89f2dd8e212a91849934d7ea5)) (br 101 (k 5 12 0x2ca9aa2a758e53e9593541502454b748aa454b64a5) (k 6 15 0xaa9553af3ab2a7696a061faa44e966d9294829d76d1ae488eb5b1b252cdc2a49d2da062a4c1275b24994a83)))))) (k 7 13 0x6c9d665a5aa92c5070d39ca122de5a189248c2d8b2c1fd2b3665e2fcabab85fb5d2ba1b044bd0695a6453d55608412dc6c98e848da991e4beab2b6b07521a6c12acbf2cc992cce62aa5272839918a991968b71a6c141ef29d)))))
(br 117 (k 1 1 0xc1) (br 96 (k 7 13 0x35d4725e6796ed35048f9966c94ebf23e95a1723085a5eae1dd23939a6506061a6a72fdb24e91a05245afc14b4c2dda6469049b1523e295b247d0b7e85bb4d4181b5420e858feb332cb723da64694ebd) (k 7 15 0x17e5b9660911e9fab72fc818f2b36a93a5889c9e4164b152672555149d5eb4c2ea8a848998a85cda68fc546bc0e7209182956cf35c25d2709a298f91f65afdfa22d3748c9fa669caa305166d36aaa40995494ebf7e986839965893a528bf30c95906998a8bf20eb36a9073557ad9))))
(br 44
(br 74
(br 117 (k 4 14 0x29c9f28d132ccb72fcd32f51d3650542515) (k 8 15 0xd32bcdb20a6da3e5fadc24da63f46157859956d32ea790b73cd14af1a657bf49181b5415ed336cc37ea3ab11076a88ba8cb327d7e5595e29cab2bd8618682a06fd41ca558b6424e5ce6628ce4207179c8aa99d15a64e5b21a681a8e2abd0af99a4e5b83662690a46fd13f28d263f90e47a4e67c5445d2681c744e54b49e668aa82bd6988fc4caf2830b24e26aae48d5e2963e2bca36cc54bea168bb5457a3f1d5f88bb650347caf2066c97448d55579551e63e484a3cde06555b2a4bf481c752ec1))
(br 106 (k 6 15 0x2de2685aca9da3ec1294bd17a5993ed912614936aa89f2fcb7529222cd324557ad317a8d0992ccb72f5a723103283156090769aad05) (br 130 (k 6 12 0x27649c4d2d2772347c2dda641cb76397ea51565b97e8117e23e95bf5628d0a33adfa9106d52a6469) (br 94 (k 5 10 0xd39c9e496b04d92063665b5511418543698d32ad83151d4eb) (br 142 (k 0 0 0x0) (br 70 (k 2 3 0x5fa9499) (br 76 (k 5 9 0x1391d52e51a82c11b45987a8a8bf3a92b52bf4b1) (br 72 (k 2 2 0x45445) (k 6 15 0x1d5234b412d6ba2e971339cac297a4ed32ac1b7574b9a651afd821ae2fd2d9cb04a36396648c95b04b32468325a8fafdfaa53ac14755594ea2fd4ab1)))))))))
(br 38
(br 74
(br 117 (k 4 9 0x19e93a9c7ea0a6c97a9c9834f4cd09) (br 130 (k 5 11 0xb124491a3e2c56f4e49cc8d5e48bf44ec251511648a948388fa0eaf2ad9652d15619394557ed9) (br 95 (br 164 (k 3 5 0x6abf4a5474bd) (br 176 (k 5 15 0x4c986a0b650915ecb2dc579b28fbf4a29418ab04b14d4a51fad52f51d) (k 5 8 0x455093f4d92766c9faa923aaf0b72962a5e8d96a869c2d157ea1391))) (k 8 15 0x1214cc8347449cd745d82305065bc541ff3349d06fd16e3044e982b78aa6a7ea3a3f529295621e515275415e85b9fb1528a2ccb78ab04b1182a518d90847e3672a88ff32caf2ddfaa2b551d05156652b5cb7608ba305aabd2096f0b760c54a5242918c1859218bb5432d824cc744ea668aaf722227391965b9831522b3518258bf51d09f2bcf23049d28962bdb0899af535355093f692d308b216af34dfa1965bb54b1819b2528d33657a2a49d2f44ad524f9ae5eb4c6597a61b6430d52fd1fb918aa3aab))))
(br 176
(br 117 (k 2 2 0x2f4c1) (br 130 (k 4 6 0x6ca748d13a2772347dfab1212a5) (k 7 15 0xd913927d523053b1508fafd527559417e91aa4d3275fb350bf418a93a93ea50d99c85b8a2d31a4d931cc18a88a3a8609b22952acabd14a6093a2760634c8d2fc9d6c84f9069d2fc8d7eb548aaca4ea131d)))
(br 32 (k 6 13 0x2f4182d35e9d7151147559411553352340b79c9824cb4c6f2362aa5075ac481235fa1b54b051663f9865e94a34c8d2ad82d5) (br 200 (br 106 (k 3 4 0x22a93a06c1) (k 6 15 0x11d0aa174b70295496653956c15ec549d042408f25e93a4505f90675aa499305fa750609a675115fa8e93b6509d35dfa8ecd40a248bf56213b034cc14204b1c482fdae418ea565031560932a5)) (br 117 (k 0 0 0x0) (br 130 (k 4 6 0x4cb6481234a52ba84b12b1) (k 6 15 0x11d046b2a2e8d552156c15e82d4cc544c915650a934dfa7518e9193269cd49d139282c117e63a64758aa94539b24f9325293ad5)))))))
(br 32
(br 74
(br 117 (k 4 6 0x3f51d2a4d92f485a2684a3ac1) (k 8 15 0x7a2dc81accba84aaf90a8ad308369aa42079d525a6c119661956d90fa599ae196a930cb1365562a4d9a085b9631307926461ce98321698c1276d32a46936646fd1826c8ab226d348dfaa50835494a2fa45d23aa8f26ca5d4b6091a12665adccf07e57acc65b0445d82d969c5499a4e6c9212ead55451507d6a9e451166659363b91e5196ec12c5a655af428ad360869a465e91ac18ac748a9fa6d9ae34d663f5622a28bb4c616a88aa127ecac8a9a969a1339109659b669986835491723d0730cd50a3c7d5e83b2db305))
(br 106 (k 5 10 0x2ccc30815b966a52346992e469562b68d29d66c108d23c931ccc12cc9b69956bd) (br 94 (br 178 (k 0 0 0x0) (br 82 (k 4 7 0xf2308ba1e58296b4cab) (k 5 15 0x454d908f24c9b234151445ba86659e4c18a88ad31832d2aceb0a7609d675))) (br 142 (k 0 0 0x0) (br 130 (k 5 10 0x2cc8fa56b110648e7212a56a90cf2cd528d1391250735c756395620ed331cd75b87f2a566a5) (k 6 15 0x1829912ea90554798a8eac132cb74ba94454d94c8276c78ab04cb2a49184fb2e2ab722ab352b4cb11526094aab152eb041b04b323efd52cb42ccab60a2a5489b966455fa8994ed732c8327d4a8d))))))
(br 26
(br 164
(k 5 11 0x4cd2969a3e46bf51d13369af44c9626ac1482c8ceb)
(br 188 (k 8 15 0x9aaaab117e27c3d55aa46991555a74549b258a34548723089f46a943f5156094a2ad3a81b5434cd9304556a9554ac5193e7faacbf05246982304a2d38aa52bd474425521fa34aa284902a9469326a8613f54b053acaaa822ad1a4188d20c752455275941235556085057e5591aa933a6c91ac118246badfa2aceb4e9412354a34cd9304eb12275ca57a67475534fd206991fa6ca94b13ae0a40c3651f304c2548d25154148bf445da655a75aa1d6bd2663a95) (br 176 (br 74 (br 117 (k 0 0 0x0) (k 6 15 0xfd33d0348c5b946d31329c9fad90bf2ad52c31a6206d323ebf7e9b2b2b04b122a9d1b2a51332fc5fb0c89a5291d05fa3f68ad54741a651609b234af430db26a96305)) (k 7 14 0x8fa2a918eaa91239a8eab122a3aaca9d18e608ea58a3428d7e559a6a5206272996c9fa304d9468d95285bb4cc32ad3ad50a92c5a6305565fafa454d54682493f151a6820a855b04a2bd13a84c74eb1aa4254b05)) (br 74 (br 106 (k 3 4 0x3726c8d2fd) (k 6 15 0x1a62de067e9b2be9d6b2aa4c12c49d1b2a5139365655f552529d658c151d1a6609b2758eb588d2bd)) (br 106 (k 3 4 0x304a52f49d) (k 6 15 0x75af499474548a924ca72aca35e9d64cc5458932750ea8ed948aa743ad0934c9d7e9328ecd46090b41d1f48dfaa5084c7d1548c813adfa4c8fd0f539364812654a1b2da9d651bf4996256305))))))
(br 20
(br 62
(br 188
(br 142 (k 3 4 0x2748d454bd) (br 106 (k 5 9 0x4e9b252adc990d3364c24c94abf30ca3aaa4cd03959aec11826c8d2bd) (br 94 (k 4 10 0xd3108ba6c8a2348830a2d32ad8275c5521) (k 7 15 0x365093ac2073526697a5691c155231cb12654a6c9821565f93f61e46a9062c10e4511a6c2504819b2d326661a1295c15234e88d59451304951a65275bf452982758b70953f55252afccf30cc13ae56304a5aa841aa454a346c8d2953049d338a9294189b234b05ae19661aa4eb15))))
(br 200
(br 106 (k 5 8 0x13a4aadc990996ca2abf2be47d062fd236bb04c31153c982bd) (br 94 (k 5 10 0x69c55210a331c511a62a6cd848aaca4ad34155a696956b288ab5cab20d4a4ab04eb) (br 142 (k 2 2 0x2c4c1) (k 7 15 0x1032ba45e06d9424eb04163ea9dcae62a6ca31e7634d2b35e0610554ee565658d331cd752885d95820a5595ae95b4cbf25684c15236cbf41aea51548f9d6919af05555fa60cb4548d930451204694aa0a0aac14e8d74b4d92045f4490f5aeaaa5635d550f52b96b054a1faa91a4eb15))))
(br 224
(br 176 (k 6 13 0x1392662fe4e94a46fd22691cd432c9340f7217e951e4d5294c16cc54819b23688bb4cc7144c18aa52bd09d6c94a58c151d424eb) (k 7 15 0x545a60afb1527484a2aa5595351fa4693a60cb44b5653657d5493a4e4fd204992fd4a58c144ec740a38a92a2d4a6721a7554b4a545582a6af44faaa2aad35f469a67235071a4553349eee32cbd379369ab54eb))
(br 236
(br 176 (k 6 15 0x294551d5415955507e9e48d14b416b86098ea5aa8609e5559c8eb154d4235417e9b2d513258c146b8d348eaa3a860b4c519ca52bd4748aa0aeb) (br 76 (k 3 7 0x115475b15f5416258d) (br 106 (k 4 5 0x2949d2f49cafac1252d9) (k 7 15 0x1a675af48a8f240a949d14b0516525b71425213ad52235414a4792054a47d27485594252958bf51d14a4aa3a5e9d62114a1d6a92c5fa5d1fa8ea0a4a93a485625ee245ed342f52ab2a3a9693a555394762a273152f54ac1))))
(br 176 (br 117 (k 2 3 0x13545505) (br 130 (k 4 6 0x2657e5bb647ea1232db2a51b2575fab1) (k 7 15 0x2a42a52a451d41966ca06451d55240cd9304694ac548aa75651968f8d36c8d3b2849a0c5498ed90c16e4b78f9266cb5c758aa9417e91acaa9305fa257155954b350a332dfa24c454f228902cb69a0627db2d50b2aa4d90ea6b8790c449608a3156991a2a48fa0ec15591531d7e94af51d))) (br 106 (k 5 9 0x69afcd912ab730c28cd94545169af434d6e9d0d32acbf48d1f41891a0f6747d55339aec1) (k 8 15 0x1b295594aa9865faca75152364694a91a2558275c54b2a7485a0e2fe3e1d64617e60a0c60b5c758aa945a5293ac75a12a92549d252a0a46a57e91f45533350c79c8f217ea5554557e91a4e84e4838aa95832d0d9424eb13e419565f90275bf42fdfa2a8ba4ca355230cd94e8a90c43917589204992ac47d5240afd4a1338fa46fd3ad091098fd358958c14555b275a2a60c749090306116b4e72758ab1445595425594951a655a94eb608daa82d32fe9abd)))))))
(br 107 (k 6 10 0x1858261b64691562957e69bf46c963050d31e4ab4153a8ac742acbf415fa81b54838d35b9aa14a588f2d323582bd) (br 143 (k 6 11 0xfd474a503cbf47a3093ad520a33cbf585fa84aa4bd152414d527d7e5895551d3927d865eb647ea2a8e97a91b0499a12eb) (br 71 (br 117 (k 0 0 0x0) (k 6 15 0x414bd17a2f54152d7e33d178289fa969dbf64669cac7e9b26997a82a2b712565ed5455a46304bd33a933917a8aa72698d955a4648e0a834745e94a5893a369d49f)) (k 6 14 0x19e7fcac3f4cf39186754746ca7c95a3a3a93e3b23a24295bf5150b72bd069ca563aaf51d699094ac67a0c9f475562f4c312e95b04b74764641d172dccf829d66b)))))
(br 62
(br 188
(br 117 (k 3 5 0x97d34829524ebf4c1) (br 130 (k 6 13 0x549ab151326aa9a8ab6429b514553a2654a6ac0c918c74ce3ea882d2549d309aa2c4953549d6c851ac4a2274d54c8d22578722a95d8ca3a4695a7552fd2c22aaa3c7cd74d52b42dfb09) (br 142 (k 1 1 0xbd) (br 94 (k 5 9 0x48b4cd9156c10e4b10d513f156985b94ec1559155f9444549560855304696aa3529) (br 106 (k 6 11 0xaba46a5a7e998515f48d1a62ac11567ea746592699a2ad3246b484c8d2fdaa91548499a08609fa832449f2884c93ebf2951ad919e658d35992b27d5703) (br 82 (k 5 10 0x35c621087530a82c1174425155f956918c1594d90c4392a682c8bf430a126c8d720d82589028d) (br 78 (k 4 5 0x276d32aca90d3364a2fd) (k 7 15 0x1a65f9b2c1055186aa4a8723488fac42d489326c823e909d5095fd54aac8cab255522546905a992a682fd25612a58a4655b04d37e9b25112a0db1832354d54ea031228c2128ee8f92a40932bf2ccc705ab08a2349b24ab062a8d))))))))
(br 176
(br 117 (k 2 3 0x13545505) (br 130 (k 6 13 0x2468f91afd0408724b8f2b723eb330d3a13a811e46932cc34a91ad91a6848848ba9cadc4facdb2365094ca944e891ce5b247dfab1) (br 142 (k 4 8 0x2556560ad23ca748d0c131e2ab2aaabd) (br 94 (k 5 12 0x17399952d30a969c0cd904fa565ce722ddaed31466ab64f21e449608d21a679156c128c5529) (br 106 (k 5 7 0x11f8ab04505fa9d1261e45520596d316e4e9a70325641881d56722fc552653ed9) (br 154 (k 5 9 0x30417e755892aa08bf48d52fd1a691a748fa4627d2b35e2aa5) (k 7 15 0x1532334c1e8f23684a2e95295364609524a8f2b112354834aa52a4512a3a9542343c8ba6ca5582174bea543a92a8d54c546ca8254d945f5412a62ab2a743052e5591f5f8919e5a635c8327d1a69491b646c862c1a0889a162478d4e74a7908f9b2cae34928dda8bf34eca18263c7c34cc1418608f4ea4fb2c60a4c152d36ba724b9064fb662aa5)))))))
(br 106 (k 5 12 0x91364550b7489069d1245117a35c75288ab4881ea5c1eb4cbf074751545d40b04691fa8198299) (k 7 15 0x12a75b0499364555233a92a75aa42883d4a953151553a86c9d6a9254511a62a8d1fa75a741d5fb2d11696a2a468fd2352b51c6c926d760962305024ca942b3634fd2d425fa4a8fd5469a152fd505094c8a94e8fd1ae3a8ba992054a0a2fd265630513b1d1213645d147123ae9a122d3234ab3ad82bd))))
(br 164
(k 6 12 0x19683a268fa06d91b3090bf5293a2fc94b4d82fd1fa156a0bf53a265a62648117582235b2d520a46c74469b2a0af4eb)
(br 188
(br 117 (k 4 11 0x54a66538c24ebf575364bd1fa84b0481) (br 142 (k 0 0 0x0) (br 94 (k 4 13 0x5d545095a7212c49d364c11d43922a609448d) (k 8 15 0x57a346720c34cba4c8cb46aa4919a66c86b9449917e911844cb6682aa91ac11a633cc324e8fa52bf5144a63e46c8d52655556448d01ed8529a0ad246e758211a36a64b11a491515616cbf46092334dfa9d1326c941555821161c93294ac3417e86146a9422ed3909176c94b1b2468d66bc4d1f7e889a2ed32ae06d509d81a8a6c854c7d2f1338fcad0b48dfa20419c836ca647e8ea41aa49d8a8cb5356123e6bbf61305))))
(br 176 (br 117 (k 2 3 0x13329d09) (br 94 (k 4 8 0x1339ca2aa0b4cd92c41e45d145416991ac1) (br 142 (k 3 6 0xbf424991e62ac1) (br 130 (k 4 7 0x3f430c9cafd324eb64849b2a51b2b1) (br 106 (k 5 8 0x619139994ea0bf46745d7eacac113ed90996995703) (br 82 (k 5 11 0x608f45d23432d432fcb335cf26c9825884542502fd) (k 6 15 0x4b8d25d23427d3919c834cb64424a75f8c355841b0cd991bf4146aa2c6512668228cf21e46d174511236b5953c87526735288da4088146e75fa2346d11a5d265b2b2b046c9413f5829d11a6194eb1))))))) (k 6 14 0x4148d0a52c5fa1a5b22446945a66204a90bad961a2e451232fc8d7e9b24dd17818fd45e0b951aa40c61bf515595825e8154143d196451b5b234d044e9522884ebf51d608d3091aa8ea64eb))))))))))))))
(br 164
(br 74
(br 142 (k 8 14 0x2d54f52d1722e286bca6e85167395356a0c2c6a72a2ad5324dcd317e47c5c9bc4d831b11748da651858add0729682b4c26586bf36c514488dbb553562c15a85bad4a312e5ab053b090c33ab1a6349a9492719e8394b8fd441a481a88958d12746d9e6d98b69985295a8d30696790769ad53a2aa94ad45396a84afc53e2697b4d8234caaad57afd091589fa34d3a4ac4bd2d5525e82a26a5b4cdb5a83094d58a52b50b569a758303) (br 94 (k 5 11 0x6cce55130460d5434d4b3ae268391f2d4c385a4e2570b46d0794a8afd10b7eaab41) (br 126 (br 148 (k 5 8 0x4aceb40cff49d37127a0a6f0724e2d54fa585ab3ccb75a6f1f) (br 141 (k 7 15 0xa19425adb59d3029d8992d4c34ccbca874162d3b49ceba391f0cfa09d633d6b3749ec62d422f032f26e5ac9d1f3ae5735133b1ae295d1442ca12cca3ade6e4dd4b5d63e15f9aaeabf2d54b4de4e34e0f09) (k 7 15 0x6b8d79cafcff14f3fc7fcce724dc60986d729a9b9af3384881cdd4b53cff29e7fcce6b131395f96aa09823549ca6abf3accf272a09b67597eb5306272f25630dae5068e8385362683cd4a0e745ae34a6e1575849379c9d727272609274fd7e9b8b5a59d64ce0a099abdaa6bc144b93ebf32c6c8eaa12dca5274c1105618c35fad6131f))) (br 90 (k 6 13 0x1329ccd4699b6849b26188319c33906c19a86a9d0c120e6a6c986206849d735b69225d09d82d1555093a731320f1b698d34de066ca1246d0742cdb47cbf30cd96050982d348d) (br 82 (k 1 1 0x8d) (k 7 15 0x30423f094e69abea8a6d17420f1b1418da7e81c7db24ed394d53328d1334e1211b6c94669a066d694354a3244db6954545b6c14eb18229cc39a8d93069aa094d8491b36ceb20e6a962a6b4c75b3c46db2c382a7455426a9ac12ce122fd4514d5fc260a8d))))))
(br 56
(br 68 (k 6 12 0x54d87050ba4693a2ec8494ebf31dfa75a951d1224284b9a6b721248aecc34eb54699fa6391a3a8fd2346d275aa3094a991414cc6194f0b3fd1796a268eaf415e69a14a58297ab1) (k 7 15 0x89b0cbb40ccf14ed30759369a96865b64af8e84d212488915bb1c84b3c15f1b54db2c33ad3b0505fb648dc260a8d3fc1d46d3289ac28d92460a226a2a0ac3282bb3acd34e8d734cc72ed0afd0488aa753ac394a5faa525aa0a9a948fd8eaf425e81a0e82a3efd5792b48c26b2a5b452aecb4a5ca513247356c92d44da6d5))
(br 50
(br 96 (k 0 0 0x0) (br 80 (br 106 (k 6 12 0x3f555103489132d5a5352ca81ce5051fe539755049a92379265fa4b4b51e92d1d49a16b2d615352e891556fa23e4b94e7fbf45d0ea4d2d6da2fd1ad9) (br 94 (k 4 8 0x4e52d0b58ea8aa0a529cbf4eb) (br 126 (k 7 14 0xff50d1f0736c8da364754894a4b92b0e44d1d5295aafceb0854c91d4d49c9d7652756a13f373649bc75053aef236d2d2fcb32ee1246d274b6824754ec723a4391b3acff5f8a72d54f4e5331dc5a93b1d4248d3ae26d323e838ea7597e14b8d92e75afcc736c8f93e5b93b1341d6ac317663a12176d922529528ea5051acb) (k 7 15 0x8da12538589b25fa64b71d86998f3933a9cc6e271d10342469a0634d63391379c974a2a73898ea74236ba92784ac49d165696362c4db84c75295ad342d45aa1636252b50bf5ac5cff5b9972d234eb10333d3a31e5a848b1a6f39424654459ca8e959229d4b56d6c9d63a842c6c6ca650712d6cb2d1b0505aadc8f32e5a4c91aa5)))) (k 6 11 0x55a347518663a7434cbf3acc77e9294686996e6597e63bf65aa50bb7e91a3690a6c87f22cd90ba9152b543ae0ab10d92ec9ba86d331e5aa0a52bd)))
(br 44
(br 80 (br 117 (k 3 5 0x5aa8afd4b4bd) (br 94 (k 4 7 0x69aaaa0bf419091c2aaa0ccb47e8da3a96339) (br 106 (k 6 13 0x186fd12930dfa82a72912720eb394d5297e894bf69a634914a65a8dad40deb729cb322cc32fdfaa685a934355565a2fcaf46b641e9fa3f49a2cd1ad3) (br 82 (k 5 9 0x4cd234251b1b5950ba5aa72428858d9972d2345fa86498c72ecaf2d46a22453b646cca70afd) (k 7 15 0x212ae8135b542b646ca24bb0512f23729364b15acb430db26397917ed92c5295556b1d09ced55d82826ad65a8e84dce9b41464e4318dcb46caab1d5a9d432cc331e0a2dcc79ba5a5545f8a5c25056198e6993447e72a0a6a188e41cde46197e26863295a8c730c9c89a23f395052d476aa84ad4d93a8c336bf46c89a948551b4ea4285fb646c934892c60a8d))))) (k 6 11 0xba2690a3645d135ab2d234dab0a2ee0a5f9050ebf47eaaa6155596a3abd1fa3f4a32128d1b4856aa3a992c4eb))
(br 38
(br 80 (br 106 (k 6 12 0x4e87a42bf44e893a3f397e89f18ad24e636b50752656a13e89ad4ab14eb74293ad31054d58d5a52d0f65620672418b5234ea40cff41d172353ed9) (br 94 (k 2 2 0x16afd) (br 82 (k 4 6 0x448daa9c148d11e25ed335d0b2d) (br 90 (k 7 10 0x2364dd27849b294d34364ba36a74176ba41caec6d1fa6836add074ec141746989f48ad2858d8856242453b391a68286984d356f2d03ac9d7f54d7e8385f91e57c9d073ad862d21a909a9c7c53c9d1b4a58e44da6fd) (k 7 15 0x552124272a8559484cd440f0218f039c8bfd754d0b7639869d54db20cf2ea9a9cadc5b99e9ca14429b499849d70513946c639d68582cb4849d6969d42650782842c6e5a8d05d34d411559d9a8bb31d5382896aec9d2bcd330c829a696b1ceb428554bd4518e5d86aa9c14da2ecea5f88e88355212a29d58517629d8f052151afd))))) (br 94 (k 3 6 0xeb1d504a53549d) (br 88 (k 3 5 0x34ceb4291b05) (k 6 15 0x5395661c146998663a747513a8d0aa458da42884aa30520ca7364d31b2ab33c3660a2eaccc34eb54911ae5fa0e2fdaaa5))))
(br 32
(br 80 (br 94 (k 1 1 0xeb) (br 106 (k 5 12 0x226fd46cd30b50943d3a94a17e99996619d5fa44a9a2a90a12d5adb4bad9) (br 70 (k 3 4 0x21529414a5) (br 82 (k 5 11 0x6d036e751f23f6d9ca823ae52fd19d7ecd428253bf4b5b6cb555) (br 126 (k 6 9 0x2bcc734d4b4b5053ac47d765798e41586969d7550b6a04693ac5d1c8c32736d23a8fd545d9a7093aceab5) (k 6 15 0x519336d5541d6bcad6ba36adb05040d0951aaa752aa8486a855acb40e98eaa829c8b34e72c6a8a93a060d65a2c56584e740e56e2e8d23a82d424351145d1a5336d05d5361296d556b1d)))))) (k 5 11 0x8d84a6a6c8aa42b543565a758eb0d95460a758d4418eb6d7e91aa50eb82ac45b55596a3abd))
(br 26
(br 80 (br 106 (k 5 8 0xfd1fa9d2f294ad42756e559666196ad910ea594689ab2d3) (br 94 (k 4 6 0x4e5550ea5296a51cb45aaab1d) (k 8 15 0x36c4e976a33644a60e4dd078d91b8492f8f8c313ab53ad4189bf41e89caeb9d6151f4e8a730d2d42cd49c8518ba8126436f5a2ea44695a889a96519b558ad59d594da9a8a341c5d186b2e24ea25fad2c41e8b1204da22ad50a46842b4ac296bad2aa30d555a975fb1d016b02364b184e750a2165a2a8d221244944b57e8ba47cfd4b46c95e8398e67ad4da47475aba84bf46d3a8bb18eaf2ad7922484ac4b31b2969facb33d1a24475a2485204550aa429132d2354b05))) (k 6 12 0xeb2e91a2ec89b4c8d31ceb7ea942e8ab34d3a13abb33ccb4a51a82b551d20a4163a9910a7594ab111796a3abd))
(br 20
(br 170 (k 6 10 0x1aa9ab64a52c4bd3ac2e9326a8bd2248eda4317e8fd59672414a58482a87a3abf4d5294b56c9d6a1) (br 182 (br 80 (br 117 (k 0 0 0x0) (br 132 (k 4 7 0x26b1d5152d4144ebf48d) (k 7 15 0x1ab6916a6acb45a85acb63e899658e9aa1d60afd25aaea9aa2a3a5297a6a8baa75a63689d7e92d2f51d1b4fdc6acb3905d5a9aa4e83d47512354c72949d4a51d0f51a09f3a96eb50f4a51c889234a22d5053f49d234dad9))) (k 5 10 0x2751d2c496a3a1765ba94d582b643f54a6ca3a9ae0420afd52984246d54753a3ac24eb)) (k 6 12 0x1d82a948d4747513ad523a992c4bd3acb4a5a4b4bd0bb819a69d635659c8b55a4190c4348bb397e8a6a751d3f4a58492d2351d11afd6c9d6a1)))
(br 14
(br 80
(br 170
(br 94 (k 2 2 0x3f4eb) (br 82 (k 0 0 0x0) (br 70 (k 1 1 0x105) (br 106 (k 3 5 0x3643a90afd5345d) (br 130 (k 3 4 0x8f9d6fd2131d) (k 5 15 0x12d10ac49331d0ea2ea5a7585a5038ea7299a1285a5a95a3e759d412d956afd))))))
(br 194 (br 142 (k 2 3 0x851d4bd) (k 6 15 0x8d9b339424eb82a8a9d214d51054ed344890a4e9124e5021c8a234bf423cb728d6a28cb163448ca50a658b57ecb48d1aabd)) (br 218 (br 182 (k 6 15 0xcace41d4811756aa2bf48d2954d0fd224d996a52a6b55351716ca13051392643a902b2a528fa06fd5aa6b1d2f4eb) (k 6 15 0x894e9393acea4c86c914315f50a2ea9a46c14a521252cd4aea521d4894a49d368a234bf45a9b24893e6bae2d5023cea2e8db3927361424913f4995ac74bd)) (br 206 (br 94 (k 0 0 0x0) (br 106 (k 4 7 0x514fd1417e91226db32d4a535) (k 7 15 0x6d4b4eb14540d094e4992465d8eaba3665a2ea757ead4448d915d265b2892e8a23491d5b52d3a9d62268d9b2759d4891a5fb0509c9fa6c9d4892126c914693ae0a1443d0a2fd2446d5aa748d139425fa2e8449760a4688aa5))) (k 6 10 0x4e42e3655aa8afd16a469fb1d1392656b351faa51d61093a8a2b2bf4eb5a91b051035a8915a5392949d7e89d2d4a52345a90648975b2d5)))))
(br 94 (k 2 3 0x42cb51d) (br 142 (k 3 5 0x6c90a993f491) (br 88 (k 4 9 0x31a143d144751546d3aca5) (br 82 (k 4 9 0x429bca7829d6fd1091560a9d3548d) (br 72 (k 2 2 0x354eb) (br 117 (k 0 0 0x0) (k 5 15 0xd51746198eb68ceaa30520ca329c5daac4fb645db4c34cbb96dc4cf30daa9d0bb2bcbf8293a8d))))))))
(br 170 (br 80 (k 7 15 0x1472d16a99a5e2d63e96bf44252d42b122c5321d529424ba21483a5e95a3e750c75aa1244975fb1d01c8ce4495484aba5150dfa758fd4e509212893acbb0511f7e81a5324594efd2245d2c63a96a528d16a6c88fa5a75215fa1a51a4e4bad50d59691aa5075594897e9d6bd) (k 5 13 0x20a8ea3417f093f4454d492428d2d51749691a829d6a52c43f65aa0a52bd)) (br 182 (br 80 (k 7 15 0x2cab56163a2d66a6aa0b1b08f28e5a16b2d4d54d10689a6a9d235aa2d48d8e86aa9a5b962b52460b030a5a071d535450db2d5a8992c2174da4ca960a06f29cba4cc151a4e84e9d489204a5041ad4ff5065aae9748d6ab648d92b46cd994a72236a52d60a4b5294163e2cb398981d43dd68bab2ad5850eb058ebf40a39c932b0c754d5142ec152d0db34cea4ebf56a46c24eb) (k 6 11 0x3646aa3a8d0ab25cd3235aa8ea746c92d2360a41d1347dfa94a6aa52c41d45db548fbf65a8eaf4eb)) (br 80 (br 101 (k 3 5 0x47484986fd3acbd) (br 65 (k 5 11 0x20e9d4d430d0a2ea0a3491afd294d51394e9fab51fa5a9d6bd) (k 7 15 0x9d1748d474bd132fd3ac849b27e9d69b2e29c8962f4ea2f63a4f8c3425ae232727e88736ca348a3a4f8bc2f4fd9c8fd488bd8e93e6b21275a241052e9052a8d2b7214a34ea6a5289d28c852656a5e9054d5aa24455064310de392d45e96a511325a9a5fa3b))) (k 5 8 0x274854d47502ee13054eb54174758291a6aa94b125aa091abd)))))))))))))
(br 170
(br 68
(br 74 (k 7 15 0x69a5e51c550713283b644257e54a0e8d4d4b12943651a2eb54eb1a690a12759093ae8a17e35a0e4263ecb2ccd7075a2c618fb3d524c8a96c85ba6b2317f1347daafd045682d37e98610afd6c9aabd1fa7597a819471d) (br 106 (k 5 9 0x2dcbf89bf51f10aa6b64699b27ecb47e8b72cd1747e06a6c14a2a5b29) (br 94 (k 5 15 0xcb05352246b2d8e69b031522ab705baa62b4522a3d09791ed32ee2a794750714e3791632a5afd) (br 82 (k 4 11 0x123153ad094a5131f48d4d45650abacb507) (br 70 (k 5 8 0x11517ed94242aa5a17655848bf2aca70b6264aaa6aec969154b44a3d6c9094b552fd) (k 7 15 0x187152131d1154263ad90b72a5b27d3ac1234d715415962a8ea5a25679425234766a2fccb3ae0a14bc0c4d0747cb09d71d4148ea174516e5d98e4cc552d16e578af698db58977094288ea0a84a6a2dcbb31d0b79082de4fa3516e5e4fb5362463d04ca2fd0925aa90c76c9524897eb31d6b117663a14eafd))))))
(br 62
(br 80
(br 106 (k 6 13 0x4d1d626979134cdb281a0a12e5ba0a459fed9918d98f9658bce44e4a389a3e81cd41e48b5a9034cdb329) (br 94 (k 5 10 0xc728c8ab4c7b0969162ab1e2a45479245a6cb3acb48f2a69d665c7507) (br 82 (k 4 12 0x698fe3992eb72ccbf31c4f90683ad535414eb) (br 130 (k 6 12 0x1faa910a548f24891545e729988fbf612c7054adcfd35e2a5998e268eb0325699a3e2e2a0bf48d2162a4550b22a85c2507a6889a9b2f22659a9a85cad239c95d5e5098eb649ca2eeb) (br 126 (br 138 (k 6 11 0x3fc639fe5a97e5bcbc53d4b4cd3b4fe271d063afe6e979375b9ff232067f9d743196619af2b1865f98e5a9d71f) (br 160 (k 4 6 0x133179366272f2663a8726caf323) (k 7 15 0x27ea5a6654d6321c97a67379c831d6339a6c4ceb18f0325e8fc1c4fe3e95c2c2e8ff41d1f3a83aa56d34fe6b2322618e699fe75366468fa9b09022ed6a79876958581a58752c4d93ad030d94eda723ae8d7998536dea5937aea0675da4caa9e2d6baa6dc5d52d2589d63ce967e1a7074cd2b47e131d1093fe3e75a0616a75c7d038e91f4ae472d))) (k 7 15 0x2523ac0cd92862560f093ac264eb5f8a35990307b25d0ad35b9862268e9d6cf19f2f3fc9cafcd933ab0a3a979371364ad4b9b8d3178b77d636724acc72fcd930cd3a6add6b150852527fd361228d394bc754ad1f474d381cd4a19b66c97e40d2b4749cc5d23206b6a731f5bcb48d))))))
(br 117
(k 4 6 0x1b2bf25ca722a85b3d17)
(br 126
(br 108 (k 5 13 0x2468fce429d2b2fd236099661a3e5993e54c5509) (k 7 15 0x25c91a3e49accbf10769a463c8973fd7ea71268197ea32069ba46305434adfe6360e0feb78f9b626e8f91b15504bccd483c759e216cf12eb741d8627f1f5fad46991a5fa6445482bc91547c8ae447520779da915684755e73224715505094d6c2a912b5b89f5f9664853529d8240d0b51b546794b608c1998839fecb4eda6b1))
(br 106 (k 5 11 0x40c1563bb4e429ca44c1216d91b34d1214d5a628e1234e0647d076ce344e5a66c9826197a85) (br 130 (k 4 6 0x15485424548aa42b64215a66cac46ca12a5) (br 154 (k 5 8 0x23a9da3e3051d484db2568eb4e06474db2fe12b5) (br 138 (br 143 (k 5 11 0x5b5415351d4b9165fb05033642fd821ac9740d6eb5) (br 137 (k 6 13 0x14d17a818aa409b32f4e4206c132ca5366faa68b5364c15ea3b6123a979fe304ab2f4c36b99e290abdf58219ec1c68c1266da2f4c14a69a3fccf6594d2f65e8ede46096a5e9b23049932dfe9799e59) (k 7 15 0x2da5e96a4692ea091d2f57f1725e8b8ab26666ff42c6badace97a8ec8c6ca726086c8916093265bfc32e2e81e044cddefa58d776046598228af73a2127fa46c1264419964cabf39b6836dfec0ccd2f42e9a304b55352f8ecdc2fccf45c9bc0d82365963653340d3234c3fc5c975bd3c5199e6ba0627297b0e3fb4c51ad56f55c65cce2e16a9d9b2d322e472b))) (k 4 7 0x2ca94b056b210b2af3694856b0317f09))))))))
(br 50
(br 80
(br 106 (k 5 9 0xbd2d481cb49cae22d507b2a0a9aa8225691cd475bcbf4a0a6a9691ad9) (br 94 (k 3 5 0x5bcb45a6f296a82fd) (br 82 (k 3 6 0x1155b9972d41499) (k 8 15 0x69adc8f4bd6b1529a3ac454eb8994e9bcbc8aa2e84d0c256126cc1d6b1d1d64a875a1515424badc63a18e75c54bab68eb050eb5b986559135d89ba7e97c54899b6829d61cc7447d1d6c87335bca120bf8aa12d31a64d039424995f99641d86d93ad2a30cea50499a3a8fd948faca8ea6ba113389a3e4fd338ea12a0de49f916204bf1ad73698c761c556afd08ba06b73f56b2d1152442663ad982a12838b31798aa3aa7115476f28b4cc42a64999338ad0431db3097ea5a8d))))
(br 142 (k 6 14 0x4bc47e06fd41c2dd3b97a6e91a2e5960ed336cbf0a5c7d3b7ea128ba0ec3083bf54d69af4b11965ea12eb) (br 94 (k 4 10 0x1214e469c0cc10308f2d3304eb90a9aa0bf545) (br 70 (k 4 8 0xb3425faa9354d91664d9aa4550952b04b1) (br 126 (k 7 15 0x40d1f29cbf206b33ac40d230bf2c8d7134ac60c7ceb8a95740d1f12b8a974451a6428d34d5050920684cd6f233c69a2a22a8284a6b7923f91a8ad41ae410a62a0a4ea19e8b4cc8fa5c6bc0cebbcaa42ccc254982a6923a09214e4ea1968f9844d1d4c14e7422429cb4ea2d50a75f952618bf41cff6590729d82d9) (br 106 (k 0 0 0x0) (br 130 (k 0 0 0x0) (k 5 15 0x17905b9164d9664b94e7fb045ba16c35a8975f956305a6105915e55315))))))))
(br 44
(br 74
(br 94 (br 106 (k 3 7 0x6cce5454fd03304fd) (k 6 15 0x1234bd1f3ac4794e5f82d65f6b4cd468b87fb4c913ad9661844d4eb534d831511747e2b410b5284bf8ad341fa60cdc8bcae2b4509ba2ed351997290b72fd17698819d71f45d82839871d)) (br 142 (k 7 14 0x2647592e5fa47511845792e75ac458a843064241cc18489d90725d5e8fd44a892fb51846199e8fde5fa19f7914b4859f29594db2cac1818cf2fdd6b50fd4bd9e2bd17699863ad9610a6589b172bd0348c25d5e6797f1f60c545898705) (br 70 (k 6 12 0x34d4d57a1228c792bdfad545484a842ded53f54b454975f85fa52d54555e52b64b1151134b1455414acbf36d097ea8ab5) (br 126 (br 138 (k 5 9 0x4fe4690a5e75afc699b260996ff0b52fd831f12f4dc4ed2eaba6f1f3ad6acf) (k 7 15 0x47c2fe272f0ff89caceb0eabc9b2a8c0d070eb8fa570b16b4ce72a8c8c91a3f0513991a1695a3f0920e4e62682a134d15999913978972dcaf2a3074ce474101859e5f9877dbc8d32bceb5889717f1f2bd03608750e4699846995e608d242a0b796ac8482a06839372dd3341e1345)) (k 6 15 0x14e10a57b052e33caf4189761996424915f8b5424cb50c55292c40cf4c94e61ad62a819b2588836093460b5505)))))
(br 106 (k 6 11 0x17b3911769903ae95e79107aea8a9ca6aa6ad44a62e1231f45e072d10b41f1a8f8724884fe731341d054b51fb2af2fd1fa46a5ad9) (br 82 (k 5 9 0x28689c5447c4d5b90a8acb5050cb8aa0e8d22abd) (br 130 (k 5 9 0x534639d71d1865dbf47ea12488a72ac5191e65afd076c9628d10a75) (br 94 (k 6 13 0x1fa113baa9a912d5390aaa33f62ac706f29d9651bac1eca32dd6a83915a08cb44d078bb4c7e9d6c3) (br 70 (k 5 9 0x2a90a48c550921275115514755f9155755e429155152d5db642aa5ab1) (br 58 (k 6 15 0xeb3665f1d1093663b071353914351cb45d9862969fa7296a828aa12c72ec638f2bf18e5db6c89906c33ad6afd) (k 7 14 0x11748d6e4ad0345d472d3ac6ca6aa6932b2af284a8a9691f26696a3f650e5792725c4f2969d6b15a91f4b5355e4351395c4f2969d6b12ebf4269b2207793ac849d651a0f292c430ceb42b656b1d1fe6054b1394ccbc33d5d2ea3aa318e61bf56b15))))))))
(br 38
(br 80
(br 106
(k 5 10 0x13951479206a6a6ab511781cb496b641b3392734d5062682891ce6169685ace63efd)
(br 94
(k 6 11 0xeb245965d0eb65d34658f7390d6504aa1225daeadc48d1fc6962b293329cb530d5d8a915594b1a69152c507a29154ae82fd1165d8f248a9a2dd9d535d71d)
(br 82 (k 4 7 0x19620c91a9c553516e65cb48d) (br 90 (k 6 14 0x4a5391b28484acd6619b2b74be2b4d213075144dd6126f3991885a6f1340d074d65e42cc395a3e44d1f4269a63565a092b25ec730e2afd11f6248bce54d5b92340c13d5763c7dfb2d) (br 74 (br 130 (k 5 8 0x11d17efd424979ae3f49122c735fb642fc816ca34eb) (br 142 (k 4 10 0x34c9115e3f916428f284922fd40ceb) (br 70 (k 3 4 0x2a440b6483c2529) (k 6 15 0x2662fcb7918b78fce45f672b8932a081230c6a30ea6b49031092a90a54b4c59986d9a68912ec5448cff8aa0683a13453ac2dcc389a0e81a3f35)))) (br 58 (k 6 11 0x992162a48a128d1521024fa9c513ac99638c72bceb619635d8598a49914484a830518e429048ea1296ac51afd) (k 7 15 0x1764cc549cb648fc2484c755d0365968518e91a662a48a128d04cc55394250a5d16e9cbac1bca72662aa28a08c74cc552d129154246a58961425412460a22c8ea5a91a16a716f3328a96b0c699b65d853b1c3261915b88f675a644dcd789a8683a06a2a165a5618e93750e2b5d16261976549b3094289c93284a14bafd)))))))
(br 176 (k 7 14 0x993071b1541441c609d54720e4651535414eb40d0b3fe5622cc12d4c3415098f85f9d6a92564fad62afd13323f2b132289029f8aa0a6aa529ad340fd3cb4cc3364418ea469a6c18a9aa0c13c8d31594af434cbf3ad823ad631d) (br 200 (k 7 12 0x354552d460c546996a758c12a4b53ae42484a9364549b323a085597ea9504eb186b58abf42d43fd6a69b062a9486097e42c85aa9aa0b4d1d63ac91144c18a9152e848c569a1fb15a0a520d3216aaf47588316658b4cbf3ad821a6c13ad7b1d) (br 212 (br 142 (k 3 4 0x17e75b04609d6bd) (k 7 15 0x1823069a6cc54a53ac50e9a5bad40af20e428497e613048d3671a42b546ca0b3505f96a75ce57195a1216a99ce6462bcb53acc11838d2c6421525a9838da08a9256b516a293ae2afd0413ae42a085a9825b9046096eaf3ae2a304d9242411826cbf5aabd)) (k 6 11 0x30c9f5ac54d5414699aa6ca8e2c4eb3a8399d660c7d37418c16bbf4609625296a4a5aa82a342e91e5ba9aa2a82306526aaf420689b4cbf6090a589d71d)))))
(br 32
(br 74
(br 94
(br 106 (k 4 7 0x24283a8ad940c61bf46c9fb41) (br 142 (k 4 10 0x8706124da675adca727cbf13369b5cc3) (br 148 (k 4 6 0x1d6b70b323ca32dda6c1) (br 160 (k 3 4 0xc31468f96f15) (br 162 (k 3 5 0x18235cc19594315) (k 6 15 0x60de41e9d44cda661984eb05562573699b209bacdae498ee479465bb4ca72d58261c5420c8d35cbf2862b4d))))))
(br 142 (k 6 12 0x819d55127681aca25c8d2fe3f152764ccbcc263e23f150610e59e8f9b779818c1b2ad469915595095aa8425d335a9a6b10b145d9e5f982eb) (br 70 (k 5 10 0x2a5ab2125682c2450952fd1327ec543f5aabf2c490921535fa528bf34e2ac10698a93eb5) (br 126 (k 8 15 0x2d55123eb1284bf36cd50615fb64699823056e618692859d2128aa16d95f8d92d4c13ae3e7fcac47d07424eb9a8615464217e5bc8d07a2d1c2849722ca35f94e4dc873fd071aa8fafd5e7586c8c2a2afd626788fa56af618d32fceb609d4609fe6793b40cd99b9334bd218393355d03072308eb213ad054246cc54759b3398f8c33ad428315e5085f956429437917f8d4555242c84a3e8aafc99b0db2364d32fd82d7) (k 5 11 0x8f903958b72bd1f36cbf30d066b85a9ae8334cbf60c5505)))))
(br 106 (k 5 9 0x94acaa92f2b2ad4791395aa829697a2268fce5452472d3aaf2fd05f986969d5fad9) (br 94 (k 5 12 0x790d2468f62ea9aa28bfa08752c65afd28c3c8bab70fd3ca5307) (br 82 (k 2 2 0x4b48d) (br 70 (k 4 7 0x474ea8290a2ec45afc858a952fd) (br 130 (k 5 8 0xb7265071867591d47ca93ad8e47d76fd0cf8a8ea5d) (br 58 (k 6 15 0x1767591330d3348c61c550747d6a47e1230e82a2bf441d0347dfab6cd4454d93ae5e4bec22ea122068fb1cbf35dfa1a66cad4c383c7445d434754647dfa1762b2d) (br 46 (k 5 10 0x49932c72fc536568eb3cc35ac544e447e73097ea8a96a3a75ac529) (k 6 15 0x1153ac5fb64b1978d93ae8683c748aaf24547a58830cbb535b2968d98e8c3186b55762a84a050a75831cd78992d41a6e852896512f6398715348899069ba14aafd)))))))))
(br 26
(br 80 (br 94 (k 6 12 0xb50b581acb2d25a3ac74ae869254aa1887a1555d489865ac542349534e2a29c6f30c953aacafd0aa2ebac2563a5aa52b1) (br 82 (k 3 5 0x165354eb4148d) (br 106 (k 5 7 0xa92452d5348d1793a96a4b6cafd0ea96a9a4696ad9) (br 90 (k 6 14 0x24436d6e4a45a5a667c54b1364eb97850e53033660f1d4e46c9d61025d97e63ae6619740d8ad343fcbf31cc38a88f896ca1547958bf429a9c947293645a4a539256a32e9fb2d) (k 8 15 0x1d68a9543ad096caca8a9145112f32c34a662a4bccb36606849628d1438aa0689a8283a121d72f32d6141e3ab69d44c9965d0a74246f3a84a4247a1bc536c83d58902424b1454a2152619a66b83ca9cc363976750a7424f23d1b26b98e848af4b5865142941424b10b161a12852a821c692454e244df152ebf48a854a126cc551a7581328ba12555a47969c54eb8ea6a0ea8a9ae6c9665896ea726b41079214913ad962ad3329cb12cdb26b9bc58c2447d0757b0dfa95))))) (br 176 (k 7 14 0x1150d991a268f8c3425527591f424eb60841a564fc55095056a51562fd6b4234fd1fad98aa0a9a9ab4d0266c157c7e2a1826d99eb581a0a296819038ab05fa758eb58c7441a067582ac554d50529474d534962bd) (br 188 (k 7 15 0x915ac550524248e564bc753fe2a82a1642ccf81860b2c69d5c5ac0cd9898ff48e86182b52fcab415094d63e2d5d6fd060c54a5b68c15a915a6915828b5154c12c4517ea341a50a2d48d34d8230491ba8919d73322a4546160ad4a730dfa34e9a16e5fbf48fd36822d4eb30469948fd6aaf48b94e5797e1c9861543d1743ad9e5e986615a8b52888f9b65e97eb53490230d323ad631d) (k 5 10 0x10516a82a348a8af2a4eb454ea6c962fd162a09b22d4513062a6aaf44a5655a8695e8fd3ad631d))))
(br 80
(br 106
(k 6 10 0x20f2942d2320e16a51ca606bd5349490a8d22e7fa46a18b55753322d1781cb49aa820bf89a3f3951491cb4ea0eb134150747c83cd48fcb6cafd08fa5a75139504ea957e91ad9)
(br 126
(br 94 (k 7 15 0x1a4952c2758315e561da9d43c952758912a4ebbc937664eb587024ded244d2bb8c5426661954952d62b4d12b8ad149bd048f9731559f30e2a4552347d07c6ce422a79504aa47539504eb650ea2a8ba4692aa6a8ab12ca5896b2d) (br 70 (k 7 12 0x48d0917e538a7d0c75414b45d8ff29d964dd132a489a86a722d1f638489544c9757e31ca3150264324aafcbb32caa4290204a42a2c5fc24a2d924622683954952149994e8492a5d266518e91d82a5ab1) (br 90 (k 7 15 0x2dd4344cff41c1e45115562302b8c7491a3f354b742226a0cbd1f4b71a47509506f213f1f42d2db288f9754b8ab1c25e91c4d1f63aec91a5a84a3a8a8b2c4d0b50d1547d8ebf22648d414b51d63976db1132563e4751f2560ec3) (br 58 (k 5 8 0xbab32c4eb2a4538eb174694cafc4b91f41d5ec314e548a76391f35d2d3ad863fd4347d7685) (k 8 15 0x4d515144811a6658d935cc722c91a8a8aa5ac31b30928a140a5412662a4b463986b1634393651510991a6e969450a4883925515408f450e0a31c5322cc3204998a85d9bc8b30d5d1c8f223ecb18f371a6b7a128e9d713588c30bf22da665987151864ce846598669e340f2994257e658af61b645792e69a8a8eac4eb4a954488cb35cc38a9a44882fe72cc9d6d330e2a186549237926509428eb26e69a5a75a15625d)))))
(br 94 (br 142 (k 3 5 0x63c55033ac969d74d) (k 7 15 0x11748c8bc0ceb5d418f613ac75d4d692359631d465746b0f27592b615b889cbd4312275b2c63a8eea0b7639966b1546ba3f7330e731505196e46b1c51aecd32d62a75d340a39ba576133eb9987398ad1507)) (br 150 (k 5 10 0x17518e6ba148f094872589b22d23e95b1a589756e1b32b455034751751ad48d) (br 70 (k 6 14 0x85639462155248c542c2554c90ad905d2662a6ca542a49150cd982d15094a48a8a6de5b248a124ac75070918a90a84a0ea5) (k 7 15 0x143425390ea26e89b2e2aa50cf97946a1ad507099b4c0d6d32fcc33ad6e12675a0cbb4c946b50c730d6a851522ecc342499429d7058ad344256a8f8b5426bb3503c8f5092145d6995e758919d640d133ae9ab713f2d2d333e2a45d43819b275cbcb0ad2bc8996391750e522973725529849b3075a81e4816c9d6424eb16862365793ac72588a28512f42842c26c2839d44a8857596184b6a10b09bc9760b1d))))))
(br 176
(br 94
(br 88 (k 2 2 0x47529) (br 96 (k 4 7 0x8e8d933906b516a8d0ea1eb4ceb) (br 40 (k 3 4 0x3f4852d4eb) (k 6 15 0xa0ae6109e43c8e4751745bb3e3d8ab4c3c8aa47546fd2140e4359a5a6b523e4790a1ca5251a0e6ab64eb))))
(br 142 (br 88 (k 3 6 0x1e933214aa28bf4eb) (br 90 (br 117 (k 0 0 0x0) (br 129 (k 4 5 0x59529424db1178aacac1) (k 5 15 0x182af23c9f33cbf22c978fc551751507052e2a94b063e83c2441ea233e2afd))) (k 4 7 0x68445d2e5f9a71540ceb))) (k 7 15 0x23e5f91e8317e34b5d0518d84889b047928ccb2644cb64690d7365837d1b234d362a4560a8d4d4267418993f2ccff2dd0751c609625497e7513342c8f8397e95a6e839189cc8d372fceb19e5f982b5535054263e34c469e4510a75f9d6a911f23d069583d4fad62afd)))
(br 188
(br 142
(k 6 11 0x15e89bf4eb113484978a248933033ad9e44d4340da63f586b51a65a91f57a0675913bab1240e9abd)
(br 94
(br 106 (k 4 7 0x2fd5e286611a5a640c856c98321) (k 7 15 0xb50a2851a5751a64696a2d522c113389a168198930c308a26c98247cd734df45a91a28923b56662a75bf4304c35a97e35cc169d3448d2b44dfa2d48d34d82a6d041d6fd62469b062b4516a2d582349d729))
(br 70 (br 130 (k 4 5 0x485154243563e6b962d9) (k 6 15 0x2a4512049734d238ab045b58234ca455d4d609fb0904c902bf0eac18ab641077d90ac42e93213ecf34dfa1064bc558284a52a2ad45b4a920d82a522e304d990a52d5)) (br 126 (br 143 (br 117 (k 0 0 0x0) (br 138 (k 4 5 0x4197ea917ec113e5f982b5) (k 5 15 0x137242bf057a448327d95115356797e60ad5230bf549b3051825ac254d))) (k 6 12 0xabcdd438195750e172151450e073542497a66958b51a4d97f9d7151573665e7f8931ae6e3fd474dd2fa1c8c6796e24cd90cb909b295a2aff4bc97b3d1e365af13)) (k 4 10 0x16e4798634a44aba0d6a5fc5505)))))
(k 8 15 0x1154144d54189a122d64291a2a2a4cb30d153a857c854d589356cbf4609b2588c132c835296a0b3c6c84c124284ca4d96aa0a8d36a75a822d4af3ae2a34cc1364fd6aaf448d658aa0a213073f56a3048abf4eb5ec742dabeb05758a8244690a4a92ec569a24294a128d6aa6a02299c248fa5684cd4117421486096a2d522110e440e7485a8c84153b93ac526c811a08810e4512a4295ac55fa0d2758be85a759e4751a453150b7348ba428f329079304fd14b557a454919a6b28a4eb1098fa0630485b2a5275ad4990523490abd0148a24cad4858484bed4b8845fa75ac63b91)))))))))))
(br 142
(br 117 (k 5 10 0x1274bc19f4d4e63691a4f3722f2b17e95a5e8bc4d1f) (br 132 (k 5 14 0x196698c73f4b52763699cdcd726f271a71740c5b9fa65a531f12340e8b2b26ea59a707) (br 126 (k 7 12 0x9ac4c5f81d97ed336e264e4bcadacec4d8e15e5bd3cb4ad5338dcdc4de26d70bf53e469b9ae95a072729e6b8f66997a458c72dcbd32d055389f2dc5b8f69195ed32f4db5a86395f2361c1c2d69691a6e4de0b1f) (br 129 (k 5 10 0x29d3a1f57ad320e5e8b745c97a970714b4a94f434ada66dad49ca2aa7a96a6939a1a7695a3f05) (k 7 15 0x12f13318631ad6b58d8a34e4b52758f3735c8da872709cb4ee622aa2a72d331d339bc5c15f4d65ed352d238acac132c72eccb8ac7c3025ecdd1f58e2a9794f2f4a7c5672455962bea3b4d4b14d4e54b8aaca9acde371314552d3a2368ba75396995e52ca59138db4d6b0723691a2e97a3e5f91f5d8a2c548ace50747d8f05)))))
(br 138
(br 149
(br 117 (k 3 7 0x97ab249d352347d17) (br 166 (br 130 (k 4 10 0xaf03167a3e6197ec0ad4a32ec8fa16d9) (k 6 15 0x16d9f86bda65ed347c46d7e17f1bb38605a6b72fcd730cd52f4cb266fd89899add0b8191b61e5f370d94a8cf54d2f5a88735d3761a674b)) (br 154 (k 5 10 0xd318615ecf30cbb82a46dea744c9164dd6a6188dad4d33e93b6d1238fa4efd) (k 7 15 0x19eb529450d3fafa6e9194a6adb42a57e59afa5da3461af46ba36fd14a34cc319e5f986b51036356a69b54a5364fa2d60a2d4bb30cd5296d3247bd25f6d4e91b30d7a4dcd747dfb3913f54d2f35e969189d6360b592d291882d954b176a5276dade96952d234688d34c46c8d27c699d5e92349dfb45))))
(br 161
(k 7 14 0x81ad4854cc8b296a919654a5c4bd3325dfe67a2ed307d294d5276da1b25a9f505276fa31d7a31d1f7e94b18e5a9f4b3aeb9d41463af482bf53e34cc72668fbf4b33923e65891a671747f369caec4a8ff42d277e899b4cbb3656e45cff49d466ab5ceb)
(br 155
(br 117 (k 0 0 0x0) (br 107 (k 5 8 0x12a2bd3a5297ab74bc85a2693a3e52e66fd0af5b99e5e986d5) (br 156 (br 126 (k 3 4 0x48d4f4cd1f) (br 94 (k 3 5 0x2e6d31aab530cc7) (k 6 15 0xc332cc729494aae9fa9616e55a2e7f97f676bd1f15fb3b5e9f1965598e61a0efa2546cb577a14a82df73a7d18e619063aada9d))) (k 7 12 0xa0a52de9f4aba96a2db42dd2a5a9ab4d15e5997e54a345a98ebd2068fa36afa1653bf444cbfbe92f5aeba1a6819f481a4e8dd746997efd2766a5b4bd5f4fd949334bd0345e8b6317a61885354cb234bd3f53e752ba4697a4e84fdb49d5768a25f7f7048d33e9b71))))
(br 167 (k 6 10 0x5d9af41283393ac99a527590552cebb1ae227e99a6a4d24e63a465f9d79d5b57613a7ed054b4167313) (br 162 (k 0 0 0x0) (br 173 (k 5 10 0x1d6a0aae9caa72f57c35da6ff0bb9aa369991b9ccfd27) (br 137 (k 7 15 0x14b2f43fd63998d32d4c7565574fe5e9493f9a92fb8a7c4ccaecbc5293b3526897d04bf57d29535333fd57ceadabb0bb3656e415464d5fa6ab5c10f6755d1fbe82d4fa4aaf71a47d574bd3a2473f52d5735d3347dfa55d53ce94bb6ce4eb) (k 5 8 0x2964be0b4d13f91884db4cba5ce4a697a1977d2f67232d766bd04eb))))))))
(br 94
(k 6 15 0x2571748c6056a699465d952246cee556d2944eadad520f8525283a3e99d9672ae8d55948da1729a0a8afd564548db4d)
(br 106
(k 6 14 0xd924e8fa4653cc34cd6589aeaaea0ea68b290699c4d29a0bf48bd141a634d6a61ccc95c9c5f986aeada4eb662612b5b93e6b99e5599713818d783cd4a2891d767248d0747dfb05)
(br 130
(br 154 (k 5 12 0x3653917eafa7e6789f18e6c99667d1e6ea1c6c8dcad0727e8dc8c5b49d6c93f55dfb1f) (br 162 (br 131 (k 3 5 0x2731b48d2f246fd) (k 6 15 0x639b34727e369c85bc6dfa758b6b1e0623665d1c834e4cf859af3723681a8675cbcb691a4ec5cb7a5e6ba066792f33e363f64675a2f2b)) (k 7 14 0x18d12b36aeb6d1a55d6da2771bc69970911b4e9b284d742fcd752cbb40d0b95bf491a8683875c8cc18f71b4aefa2369d4aeca23681a879dba91b48d07c6897c4d0b424eb26ea7c6c2ee26bda3675c8d431236cc1eba14b83a7f237ece44af1ab688da577d5d463a136520f8d9c9d75905dc6d1f575b27ea134d)))
(br 162
(k 5 12 0x1074cc95c8c4dd4b95a76839fe9ca662fd4b5d6470926e83a5691cd517)
(br 166
(k 5 9 0xb526e8fa564dcd3c291f5aacb2926e49d1b3f62683a3e49d1f364ff5fcd4eb)
(br 154
(br 82 (k 5 11 0x930d45a9f49589a868f94735e0efd0d906a3ebf626a7a8683d756d) (br 78 (k 5 11 0x63a5eb4abf1350d3726f1f48c69a070705dc9e26a1a6e959474acbb8da3e4e51b4ae46fd) (k 6 15 0x40d39604af82d4bba0c4e4e9ba864dcd395a5231d274ad071633e8d35acde364de3e20edda27394ad1b91bf481db42739d5b47d246fd899411473e9795acde36a194735e0f5d)))
(br 156 (br 174 (k 3 5 0xb14a489ad5a516b85) (br 182 (k 5 7 0x35ca512a5296b1f2768fc4c2961681a3f2918d4a72a52b0b23) (br 194 (k 4 7 0x30ca7274a52d5091d765) (br 178 (k 4 9 0x3fe671350c93c250b26f294ad1f) (k 6 15 0x40d1f44cb111f2052916ab13ad2a2d49a1a86c96294a54ab951866d12b47d6a9d1375aa128512a6ca9444d1f4ab3ba5))))) (k 6 13 0xb5ced94955b491dd447d2a40eda27cb3d1cbb20f956356a20e956756dd2829ed25aa12694b37d6370a23f2b35cbbb28bb40cd733ac2a470747eeb2904f9af0794d74eb)))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, true), (86, false), (92, false), (140, false), (146, true), (74, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 0 := hmem (147, 0) (by decide)
        simp [hcell]
      · have hcell : c 75 = 1 := hmem (75, 1) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, true), (86, false), (92, false), (140, false), (146, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
      · have hcell : c 87 = 1 := hmem (87, 1) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 147 = 1 := hmem (147, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1.main
