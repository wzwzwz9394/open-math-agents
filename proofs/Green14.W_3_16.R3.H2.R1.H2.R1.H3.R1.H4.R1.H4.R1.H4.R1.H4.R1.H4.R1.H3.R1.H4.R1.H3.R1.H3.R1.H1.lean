import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H3.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1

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
    ClosedState 113 238 (0x100010000000000000000000000000000, 0x4926054d240040000000000000000000000) ∧
    ClosedState 113 238 (0x30000004000000000000000000000, 0x4120504104000000000000000000000000) ∧
    ClosedState 113 238 (0x30000100000000000000000000000, 0x4120504104004000000000000000000000) ∧
    ClosedState 113 238 (0x100000030000000000000000000000000000, 0x4120504104104000000000000000000000) ∧
    ClosedState 113 238 (0x4000000030000000004000000000000000000, 0x104120504104104000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 99
(br 150
(br 141
(br 113 (br 94 (k 5 8 0x48c58a5e51a6e5b89122c7d4cd4aa114a92952bf) (k 7 19 0x284974dc25d71545498ed15190caad267d3d6224c9bb58b126e665195e2c5169297651c4f93657d3d37688b3e0492e65695c8535514e565a79f59526f5d115255495f5fd575cd6728e5cd3cc3266a7987374ec14bf2969392e5f94129333344549b74f4de0a16d4e60a8c97f4749e4aa5)) (br 127 (br 98 (k 7 16 0x1248292e710e232a44a68e279129559728c92e574313ca1410aab2e4bd24841b38eba30715d92e25d0b8707955a0b6b0ab3d976c087b4ba2225cfa02757d514ae9a3ad744b9f50b33129aea922bb292d3493ed043ea32453128c951a4b0202d5fa321ea4eb30eb232946525d226784b92225f02a8d3475428d190399214f29912e8284292f4d33e3225cae90258a144b902429e53325) (k 8 17 0x50d9c4b952b10972a4c9a9cf43267a58cac1964d92699946224a959d4d4d2aea0c8c7e0ff8a59e56bf232558f2648ab2fe724b952db0a93246b9ec5125e9ab496735e4623e89a859e24aa08df39102b906e1ec931ff1264a922ccd7287322054942a643264aa7a82999712046d37932790979569922c7959942911664caa54a164990f21e532649b4a914a4d9425c8f635e464b88fa849b5759e853ec1432c9b4ccb9528d726cf627238b425769a7d1728b172992ba2655333598b34b8b9d74b926cd72854f4ce469d14a24516b288b09748ca545e54459150a2147519650a94fa2ea1aa15651967dae8baa16662fc9892edb2c53d1c44d97ea32de4abd)) (br 109 (k 8 18 0xea929aebd4350532c3eb1417e5c8a2855ea8a9287d2a4b98289d05ca2e9e22ed6a0a66929b45162d344e58a284c92c505274629427d1bcc34bda4b49724dcd747d8a8697c23eb982a325e98a17ad74b82658b4d5f9eca0a665258a1f57a624c94664a53d674cc53e83474dd5f15eafc2c99cbeee2169929e8b17f3321725d085d90a86a0b4f25e85a64499474111fa98c6b194725c28bb2a4416724b9768b0c55d92e549f6d2a50439867f2ed331761f17a2f1bc3e932619768fa786f5f95e1755ea1a928972a54a8299962d3ca7a8665cf45298abfa397317a5298a5dd3c23cbba7ae6b3e1c62cccc397c8c5293a1e46d4e58a2fd114766e3149d2f4a94e63f312465493729f1324b1f82a3a10a4c92e5191ea58689710a48a469923e8b1328cc958acf) (k 8 19 0x214cb4a63eb3a6eab5dc68b4264a2247ed629abd474c599cbcc315e51efe2ff05434bd5f85eafece4cd4359c68a8327af850c9d1925eae292bfccd512ef673465e2a686966a1c94d18f90d09b61c14a09a20b3535dd433464a3469224b2304ab317f3386a94528b93264a32cc35493abd0d15ac8f61d7f5dd6755ea6a1a6654d434ce8e91a22c51058f89b32cbb91a861235365e539990511f674bcc6856bc2c2e63e9b868c355321a9bc954a8e91f2cd8acf))))
(br 113 (k 4 10 0xbf434791f48592c2d1d464e7) (br 115 (k 5 10 0x65c751947c33e72a186897ea32cc8f33e5e295692cd9713172a08b12956b34596166b93264b0b) (br 167 (k 0 0 0x0) (br 137 (k 6 11 0xbd414c520b412465fdacd11a33453f97859cbccb4460a2c50d34541528ab48d0b4bcb9ad6aea32cb4458a32d7ad720a61b3cb7) (k 8 19 0x9ea8f05314bd4444892f54565314a13ea3a5f93182d04b294a62a3a82957446baa724618aa72654250448e0a993c8991392a4854ca83052f57f6b2624b95f2acadafc5fcac30b41ccb13675294755d555161a56d994e4b95e93962c944154a3c93ad1105658bd29491c15161668b378cb091a165fe66d6c521aa515d9197e95c15321976b16b2ce235342d394bc979059cc8c21aab65a3291d0d4e48d5d2f495aa705ca854ee6bf85f95664d153db3a94c51455298a24ca332c52ace7f2b0b34c59743929715958518592c2d4b48d43a0bfc2d65fc2d633454b65856d45316a654e6259b2d4b9296ea1c7c518a32cd2f8292b2cdfe4e52b8fa3a3fd1f8682232b519670b62a8642d5b50e46cf30c4c60a9ea92264c3979054f52f2e6918b650dad963144e55ba9a1aa50935fcc4b330e4a2f51d31622d7))))))
(br 153
(br 141
(br 84 (br 94 (k 5 9 0x19289a833d38c5a5413267a71a94851931d26e649c725) (k 7 19 0x4dd4d324e304d8beaba9aee4f96e6193d4e4bf9186d514a4ce459d742cca3368b39ea948f9427d1423eaba8507d2656650a75fe2cd7928457a9485274429f62e2daae95d5a67a9cbfe2654d2345d964945797e9fc1e161134292e91946a147c8fb2c1b55d42afdb6274a571c145293a32c42997176ba2624b05504a571c346589d495af1d)) (br 156 (k 7 18 0x4dc83afd19332b98cbd755ea4850a14b909595a9ea49729d07e2c9f55d7f92345d96525378582fcc59b9497fd35236d89d1f4a571c1453caeabca9a2ea4bfd425f8a11e49d529728594f4bd966dcf4628cbaeada2bccb5ce7a8fc948c8e347e4aa6a82bd0accde16a0a268f84acbf59c1523505fed5) (br 162 (k 8 17 0xc925e5051922f0565c2c4dd1962817e8528497a09930d52a4a9ea3a1dc42c7c9fad2bf32e0adb08582a329298a35525316babe847d0b05494c54a541a69694667b070858295da0992ff04890d6bd5e1944f36d96a4a160aa0a4ae31aa8e84ba7e8f98aa135c830979ec1ce39b8ae9a24c9ab414f46b932a4c351d558286babca924c89547d73070f2b4a924cbfcdb14257b8e0a20aa0a5262c1d4735ce38c9929d) (k 8 17 0x2825ecf4c5246a094a859416ac351d20eb9a6f252ba5353d5a54983a16314a16dc14e3050a933d6a98a8e84ba94958690b41ce3829054356d428a14f483a26859feafa6ed50d52e4c57f99685951535495e60e71c14c9ae8a527a8eb555f15d57daaa113d506b236d7271c1452b271a0aea867a8eabed54346aa94c529a71a1665aa2c68aed24792644cae67a88a3b050a18294ac9c08859c70d1ab3d1c71d23b5f18a8ed048e94a86b247195da0a228ec16ea15329f238387d71c14bd8c91d435050d59e98a35e1a8e992829c6970ff36e4650a6e64a0a71aec1fe6d9c6b9434c94460a5e88ec1519628a0cf51d44cbfabf0b3fc254c583a17056ad76d29d))))
(br 156 (br 113 (k 0 0 0x0) (br 115 (k 4 6 0x1134bcadd753126292af53d) (k 7 19 0x98b5535315231456aa229289e897aec1462a0b23505970b0d56ba6b1347c276465f9415d42a6b3a75d5aca9ea8df4268a7ab735a8aeb8d82807e53cbd0b54d3b05aa81876f27d4f2bd42444af5990b48d965f97232d5762c16ba12f82a829ba744be0a5fcd68a4ad5d9e9234bc2be46a0cd57a05cc16b35d4f4bd4d64b071572565fc460a9297aff))) (br 84 (k 7 17 0x1965b9c7751965ba0f551ff352225184294aa2c2d964bcb748dfe71c345ea3e7f9c72525eaba4a196509720d6cb2e4a13292a9d2ba7d13a52cf60e2a6546d69d8f861a235d4f50b89a2e20e5b94697a22b32ed237fc1485a3f1d1752156150d9671a5e28498d757d47622e7) (br 162 (k 8 19 0x262b4d7ed697a57052fc929aa25e95a757685bfc32e16ada628fb5c1425d6a98a2ce95abb414dd19196598d529ca1409722e52a2e6562e6bb052822e4a15d5116d450972652560b351592652955a6e8cb153a3fd494bd259ec1c14665acc974bd3a9ea62e738c85a4a829ce719074dd113251947d173fc88a3e8b993350cb20c952e4a183a3288a3e8b9ff0539ce34e925414e738cda20aff4dc85996d738e1a42d5b4ad1f38e3a85) (br 78 (br 180 (k 5 10 0x10b44d432dd11105554bd9ec1cff1aa65a22e738c5ce46829057fa2623ad56b94973905839c751) (k 8 18 0x1aa628796860b07222a19aaff39ce313d839ce71d8c91a0a4bd117fa2642d1f44dae55535414aab160e62579525ce71d44223052f433a79aca52d5839076b8d57f9ce71897a22ff44cd720a62a930739ce3a8ef427aa0c14bd3160e355fe739c64c497bfd1335d072eee738ea3a510747cff55a466492320e88a3e85aad196a90705cc1e828ca235d42e0a7195d38dce868e738e3b99246414c53560e989c61234153165a570b47d173251313185a3e89b5c2acb9355551ab239aa7a648315a94c90a50ab335574953260b072eee738ea38d23a829237fa266b8aeaaa9bb54c5464324d56a6ba7159d1c66a5755988a330583951739c781105444c9859354f482a7a4fdae0e7f9ce718829930b47ca1bfc3166a9e9921e4c982c1ce738ea375)) (k 5 12 0x1232f54116956d7ea096982a46ff44c4361692a3e89b5caeb9c344ae9f46d6a94a62c1ce3))))))
(br 156
(br 141
(br 106 (k 7 12 0x14148c9f9670515d5797ea99058ba5e8f8d15152546517415970b25e94a96a0aba82c4c1372330e6ea19668fb3c2934d5953d49632ae848a834d17525574bd4f57e5058122e32cf33d574ae97b2591859a54992443ea848509720c9b254a1a4879285962570288a760aff) (br 94 (k 6 12 0xa12fc50a95650694e94a9520e5591730e465f9951905fd05198395d45e1617da996323465fe17e6526e91a84859b741549c648c42d5647d7f412cf1938d0b2523241d7e4190ac51874d) (br 98 (k 7 13 0x1412b2b3d74a7aba28285aba8b3694168d342646123f41a6aba5d26e419428ca741e425126ba30b4a15e45eca65a935d18422e30e6561aed04da574ba15d659e4fa44c4ba4652b6c4f98557596c094257c1d3b051a2a08db2c4a12bccb17485ae8cb2151f20cfb25) (br 146 (k 7 18 0xda1b4d736ca9aea843c9625c952af19649942689230f3371853c9a3412db1915eb0996b9c148597951c7fa173d3c879408794ab3268df4e347cda17d91cf50554891aa5194149a2851f2e835d0bbea7a6d254e32a4faa50a1464da0faa12a4b91760a2a4b91752a85) (br 66 (k 7 14 0x1c65e4d70baa161c6da167fdace34c8c228f6b53c6538d161426bdcccb596834d04ac5d3b9d0ff35c95b2ca7d24e3a69f42e84ca2e4d175424e8ff58952718a92e46a45d411773a41c9704fadd2383a8458b5c65ae4b2b8cfb5d) (br 82 (k 6 12 0x479665ca744c942174f2be9522653a71dac498f25089338ca1b59f4549224e9ae6d9c74f09d38d96a48792a49d57a221e54232d75524a13ec5c5cd4265b3a4e8fb41) (k 8 19 0x1e49135cb1099504c35982d0c46191422a448b8a345a044094542588ae86240a84e228511144228a3851843122e618c2a95c8839b6c0a847f9b6af0289a43150953494452a71a748b9321e8509c71722c9922e45932b94e8c22849948934445522a54215271ae6a10292a4e350d25114e9745484aa9254a84b9196d738d3a650d630c993c962574a4acc9538c2c516a08812c62e12b8152511619c6a14e865111599b630d429538d526d099368ba20e2eacc5196ea1549621e45d1857222ea094f2bd86a12e47f8cacb1425c9970b09195ec350b6ce34e9d4244a9146389326d5087a285260a3605426595d53e93071871329240b5c4095232c8396e6592aa928692ff38d3a7d)))))))
(br 113 (k 3 5 0x125514854d4e7) (br 115 (k 5 10 0x4dc9fc14bf0b3ae99f132265dd0c19e9fd758d82cac89a56bd045c2eba68a9ea4a5692a873d) (br 127 (k 6 11 0x1175764685b552b51491cd5252ae27412257acca94a90b652ba55a7f11958b5aba8ca2e446569d22e95cf59705) (br 131 (br 146 (k 5 12 0x829b47d2a616284a92bd86429969ad74bd12b32e0a5966e5ea333d) (br 94 (k 4 6 0x12b123aaa335d53c32c8ba08c3504af91a5735) (k 7 19 0x61a9f05123a0a562af5b42d2b2a661861d4d4e95de495d054f82a74bdab665a5611642952950ada4685a852a6d13433291e74911b4a9091aad0b3c9168555d42659f4658ab1d4559529314f3795e47b0cb750a74276569190a65ae4b4891b2ca12bd574e9132cd2342d57184ba15eaba74da2cd22c582d744e8274af82ab35d85d14b39570fa3697365aea9e52cf543))) (k 7 16 0xc5857c15972302571750597054e855e46b4ab612f612fd2b65c16ba12b82a768a2af5d524545632a2b1d760acb9e88b88ba82286ba9d1f597055158a5753d9288b9973d4957b0b47c2560dacb55daf054e848d3f6bc14415aec5ae97a22e356baa4b5ca92329baf67a0bf5eababec8c4eaba3557b414166b13057c1457c96ba688a4b567acf))))))
(br 162
(br 141 (br 84 (k 7 14 0x4a93a97de497da4e3674b49c64ea4f7d1c62933713288c9d2a4ed740db4d95a5e71db4529494ca233d0cb35cc3859c70d107a693232d61534994ea2233a22933054286590b0b86c742fd3714d5fa1b413254a8e94325) (br 78 (k 7 15 0x117186196a4c14c98bb5c265194fd5da094194a2e4655d5a4e0de549142659a4aea644ad1f4aae60a197692657920b494a63a13294aac52e8285c64a162c1c293372625ca930d4f5425584a92f0d12e42a859252852ae4a132e0a2aca162b6c49d3d8c88b9e559524aec64c904d6d56699828a0a643c92a97b45172858aff1498299d142659ba6293a3ae3) (br 60 (k 7 14 0x20e7f9c72549cda9e8db38e1aa50459ae6d0f51d434db5f92522d375084bd3632c520a4ca5217f414dd05368a1144ba41d118eb544ad374be0a354ba25697c16da464990b218d05175b4d10f58a529c62ba5c4ff52974e3928ceae4992c4a126ea0b14d538d118e8132a514d7e82b6c82926cf1056da16d738e1a85) (br 54 (k 7 14 0x2a353162a34ca849bb8c71b450a64c152517e9b891606322e71abe9c610795a5f6d254e3829055a67a142db33cd75a54938cb986992a502894242ca5695257e0ff36c3d42a92bf3488b49556345499b9722ba42c944190a8b34632c52d2bea6e56529a084cdb49182a32d5) (k 8 15 0xa1434d127a2e9c638e1aa510d529d45050d38d4b2547435d4258883cdc174b24cc167ab6a9a14268c1ccb8eb542ee32288ca508bf36e3a2861ac526ea689138c4d1374bce326d360ab684d528a0a568b2645445d60532a09a34d628326a2c0d34e3929414dc45d5d505695c9924c99d71c1485b563a1562957e82b6c55a0acf146d72d2e386a1416982cf4509354a1c6a586a3a3a8994750d62882c754d175aa1c705174a5354174c5a699271c94649aa62c746d905679ae71c350a550ba216979c74d5c81750b0552a4a0ba85628294c55fb6c529730b0c514495a08ca489a2ab1b668c14e386882ad286a94d59e84ac9b5c9327192268a93058e99261))))) (k 8 19 0x12539c86a7a4e90531506294894fd4659aa61ab19a18a1a753d73b2c1feafa5e9da98a9aae5608fa3b4ba9a4acb41862cac4165609355cad2f62a76e629697b2d46065aaed667aa620a62a753d7fcad66a1c1c4bc82ab717a5a3ed704949560e3a9e946bf4ddaa1252cca35fa6f0d504d5528222bf839971d23abaa5d0d628992952f829ce2228b8a3929970d4744caeb0539d523152539c88cfc7395e9f9b454e0e45daa6653f2bd8ac1c7428d7e9b8b9b2e0b0d428978afdacb965c1441ed651a233732447a3e94b9c28e0a559426494a62a5e73d04829ce6ba5e64c5d3b0b1053246aa761620b0b49441616d554d1950e0ec31ce5fa1652a1ae3))
(br 84
(br 159
(k 8 16 0x35ccf3fd071fe83cd4255434ae0e679ae8bc7423f0b4ae0e88c142baa0bfe572538c65a5671b9c3fcd738e1a2570733cd745e3a4460a23acb2dd2b38dcf6910a6152a13749cfb5d27420ea12e50b1d127ae8db8ea55118281669d4462ea6932688a13ec167a167075d4cf20e8f97edb38e4a29a3ec154920b3d4449d4c4e3528284c9575b6839ff25142aecf4e35e865c2d1338e1a12fa693aaed04e31c70d20b3d117615659eababd053d17ab997754e9652fcb38297a88c76d31b)
(br 141
(br 180 (k 7 12 0x8ba14cb5b511157baa2295175379878520e215fe4765e8fa4693a23051672cc7d5346da560b3d1277f8359e9b6889c6a528294894cf62e61ada0d73fe7b751874db28c9429411bd17529c6bd17a17e64997176b99e899c70d) (br 186 (k 6 14 0x11d30d41594284c99ed757a719d48b97a4ca1441cff5099232a8271c9423c855095e88a54574c96b99e71c346497aa69c6a50ae93aa4c1cae93a3297edb9b9655064e9794b05) (br 192 (k 7 15 0xa19284f5292fd2350b2271c96ba6490abd12a5ea7486a4aa512f4293a11ea12fccb47c28d9f2b6da26494852755353c1f50a9293b4d54491aa3492ba53cc32653aec895d89532773a92a9a52cf60e22e4eaba50cf5257f9c705) (k 8 18 0x132a6a2292aca6d1f424e6d9edf4839b71d10725e824f541a4ae64dd0751ca4aae7fd069a4c9796253d5464a88d74aea4a88e945069aa4a224dd4720e535895b4da93d049bd2511ae8db44c92aa3078ea14e30c28c9b0d5caed24854452a29b5d2149944491854583aed064e174995367b072825c9970b19691972db38e0a9d0368fa4ea654d9ea2216352d6d5f95741414c91347d1413686d829933d929c6a5050992db35cff9285099325ae9c614264abb255963abd2ba12b5d6b93d5759e899c70d0a3a82496a2a4a222163b5d5f56d4340cea16ba92d060e282a132db67d38e0a1fe326ba71c950d5e885a2671c356d2f4c94154b99))))
(br 180 (k 6 13 0x2d6aac1c678a57f9c70d20eaaaba3fd5da08a8b3a5d9ec141875518665196854ac9525e9ec160e679ae8bc741499edd56121529475965ba22e7) (br 186 (k 6 13 0x65c1c17b5d2149522298c14a583c8c5297e9e97a41646a1bfc4452528264d457a22265c750d4e94a51d312949d4be0b0b27a85aaaa8a1a52883a235d4360b1338c89911859c6e7) (br 192 (k 6 17 0x12f5244153d4a45756191cd53a27b054aa4a5297b070af5460a85b3c85a3ed71ae67c5c088cd6ba9ec1e0b13083aaf3d51d2f4452b82a4aff38c9790a889c6e7) (br 198 (k 6 13 0x5097e64c342a29d2153165a5e2835d4f60e41d31294ae9519ec8c65aca92a232b7fc1420f356153a25f5182c7432cffa8af4e32c297a22e7) (k 8 19 0x3fcbd47457c1457b9c829ce719e42bb074448ea1a853fe0a20b0d31264a933d528cb3fd7a718d158485445cf5123a5760a5745768288a630520b3d2a210b5182cd4a51868eaf60e574854750d6b820e42d453591aae5ba5e8891195c14bd7f9c632c854bd1138dce9d0af839fe2545ba8671d461a33d07574ff38e4a4450d44c04eac657a16e6ab997415460e86a229289d85d760a2ba5760a5ec1ccf35d178e961445cf99)))))))
(br 159
(br 78 (br 141 (k 8 18 0x5b53d156afa6e50992829c6bb13d6a98a8ea1a29e4cac2c2cf54d829c74b1059ea3a869c7270851d5118ea7a719833fc6b94271d5d732a230d2511828955e8a4a3b054358a28537504a4c15ab5d28250a0a649793250538e9623a95ae688c14d5aeec4284c98e830d25734460a4167a869c62aeb9a23051d495354e3d8888c151d3550d38cf24148ecf50d38ea3a521a9e992564c938e0a18a7921b41284c9464b9a230538ebb8d1aa48ce38e91d29592325171e49938c576923c94d6493215f89585733d82a22948bd8ca1b81322b9abe15679ae891a2f1d4f50d5091d4366ea084aa231d2950d64871d05114760a2b7058cdd438d114150da7b2abc90d38d0549e82325058b9a2222a0a6e919931d1b691a4e88c1482cf50d38ebb69) (k 7 16 0x5ad4109bc753d4161689a864753d95c1d171aa9aa0aff0d550e268f91350e0ed7196a1a56e738c20ad550d2f899fe8f86aa7b1350e0e325058590b53d434dd1f739c7751a2a09057fa264ad134f505839ae50d2b739c769)) (k 6 12 0x1a4795a49919e6b9fed52228eb14415259ea942fc796ba270d2b234a92a090b3fed2bd38c356465ea82505057f89ea228ec2d9e8993d17e5e943176b8d52953d838bd739c727))
(br 168
(br 147
(br 66 (k 6 12 0x41482a266bc34e7132629cf1d2f4e319232e164d626415fe2b24faaca121665a5f1d294658c649b54aec160e56ca5739c69d) (br 60 (k 7 19 0x10d475791ae6793d4760e285fe4cb5486a3ac51aa3fc9eb5e1aa539ce3135414a512344d2b9a89953d5d98a3ac50a0a46a5cd505446b2b4b560e4f45867b053151d4c50d6b90d444d50b5a1a49a828fb15325baae979aa88a3705325fe4bcd529f11739c69d) (br 54 (k 6 11 0xd1314bd524e71aa6917a891aa3ea64e30a350ccb264d56b89aa5505294d53160e35505325fe25e88ae5497391b41dc69d) (br 48 (k 6 11 0x44ab24cb54c5105868babaa9432dae7faf4e738c41d0b9186a98b0721b0b3fd56294c51a42918a498291d41592524b9739c69d) (br 42 (k 6 14 0xa191a825fa0a4cb548eb142661a2e912a51ae7faf4e738c43535315070a0cf4ba51b54839124cc764641d06354c54366e332991af79564a1829054d4a52f4ff649c6524892e4e3445ce9d) (k 8 19 0xbd4f54939c2ac3fcbabf255aa5e90d528bd73a240ba3292b3d6a97a26a8ea1ad5314e72f692bc91d39cc52f6d26914a3ea64e32821333d355417fa6e2ae5ba5e88a36ff82992898c91923520a51a648ea0a4ca2ed56b8a08d1576eaaaa5461a2295cd475155b4857646a15a491d549acde92ac932d529428d325cb1412f9198689a7b355753264c160e5a57922ea7d24d122268ae5ce71a745e8b2ac9c62f4e70ba8885d509ceb9525591078e94a9aa0a88b24e34e8c428692346d2ac932628ff5e8bd5a5ce71905192193054be1643626d710d91a82648c982bfc3a86b2832f6a98a3260b071698ba82459a2e738d3a49))))))
(br 66 (k 6 14 0x9b9725f9968f8a1276560d591d0465156a4a751f6b99e989c70d12350d2b3253a4ae831d149444e39bc142ac6528450c14b2bc91325) (br 60 (k 7 15 0xfa5298b6924b595e42acb76a98a1b70d4f45d52a5c65a221b70d1751d4bf24296d2ac925bc8aa4950d4f51d4b850b5505294c526579c6e4c86a3a62a0a4cb52cce042e8a53445fb54c5368d5317021b51d1744a1907fb56b210592a835962937bcd74829326aa3a3e98abb38c35e1a2473d445aa5063a4dc7fad33d4be0a649c69d) (k 8 16 0x13d4152521a92a3a82dd4a08ca4354282894628c36a93d4154a5e9541a2891a4996a98a48d495ed74314a53294b4750d49542292accf49ec952f82e04e31aa6297a718868bad5314bd38eba190c535537a584f6bad54750d315422ba9bd249ea65414bce3828a50a19ea5e88c15929d0d16a98a52949113695e9c6254d5294c51af0d12f91abea0c74c913228942349930538d3a9711d62942265755297a137a4a82ac93264c1442e0a55b553a71aec6a8972fd8a225755286ba24695a5495e9c6294c5474d51aaab1c7054e992610a5829a28e8fa6297a314bd18a5dda4d225512167055f50d3547d4c9c6294e314950911649c7051114aa0a71c746494a71af4c53553a6d))))
(br 165 (k 7 15 0x56626c1a865788ed3d9f91882a3b234ac9fafaa7072d6a1c5c26ac52f60e95a22a19aaff20a4f60e519fe88c2ca1a22e738c7188138c4294f63d4257a9288a563a475a525d37324ea2144d2557a42d073fd19628a6a0e59cace329aa4cdd238282bd726488f2bd4f50a23055d4baaf67a53c9f2be4fafe4c69f0744d0b3fdab1b) (br 141 (k 7 14 0x53549504952bea099271855d7264981bac1c50b5d2b1d246293754a54169542649d4428d72852abd1ae2855f1b7238ea32c5035a82adc1d132bf0b29a314b98ea82db2aea0b8e6e222ff282a4c1e5620e859ff4193c1432c6595eb932425c6d47a9e578db38a851182aea0c2c90e3694657b3d20a14f91a6f3d0999ea9aa4899a0c160e5fd0553e2657d7f4161627a7914995a4e88c15fed5) (br 113 (k 2 2 0x41d0b) (br 115 (k 4 5 0x59c4cbb1aaa1a232b2230b) (k 7 19 0x14f2bd2a89a7a82c8c53e275355855ab6a791f2354d462ad66157234149a9694667abd20b1d6188994662a3a4f51d82c8d962b26297a5cb568ed05491573d27a2df736ae830520a5eb26560b32aeeab3a571d4f68707232a19931727a4f49ea3a98aaea3a6ea11e4ab28f056a8c541546504aca830565a230b282ab89eaa6a0c14bd83a226a92b314d5a1a16ff))))))))))))
(br 113
(k 6 12 0xad474bd3448ec8c6893b0510d82b55190916aafcc31aa5fc9c10a54b2cc33460a5e9252f6464e55d2b551434a1414a94757f17)
(br 127
(br 106 (k 6 10 0x2cd2b12e2be471711a4ba46d11964995e8fac440a94266d12949fa68b6c645d2cecec168a5ea145f9a24b93e5e84d95e56b448b2f646910bd6b8f23796e4b91f15e4f966cb828d72f6329d) (br 94 (k 6 12 0x36cb43269e6d8a93ea953345cd157412e7d6b91635e66959366488b65a143092299b149c9a2628a9224c5969924b63325) (br 98 (k 7 14 0x1412844fc9d6d8cb2753e156d72fda2598d736c235662cd5ab494a35e9abf06da354d2b57e6ba5ca148d1488a924ec1430a95a947b132aea4b6706dc2d5c6bddc35ebaa494b692ae439ae4ca9331132aea6623cd73ea4a976da461228709943a4ab3afc6da5c4ca4b272663e932792743e93292b2d672d) (br 146 (k 7 15 0xa32147d1334fd5d468fabaaa45c942548ba9e8fabece42a533598912153395cb4634a34cc9111b7d1f491cf6722bd1f15482ce482a7285665811519edd552282bf534ab29b193253da28d749ccf32c07333d9c9755d335f94555d336b9662cd46db127c6941a2a665bcae5aa511717e99aa4d1266db47e72152285b74125cab34519a28b39575f92eb314699aae4bb6e5aad) (k 8 16 0xb30a94a467ab823532aed9c8b438aea67132cd2edb15259b2c428a54fcb35f48b0b3b5aba2bd9d772665163f570a1296565fa7f171395e55d89a5db61b72b5253f22c45acc59d7448eb69c94b95c5d9e2575d0b795d0455e9a5ba56ad94a9f0586a7415764eb32c227b6928c6796745958b39d8b333e725a4a30da51ce6471765848a64a4d053f574428fa1f4995293a5caf2aeb6c52e7a9f88591ab7176b94d265114cc27a32a3f514ca442bb4154a15190aeada6d2350b450cf1948d5d55248ab5a305)))))
(br 109
(br 150 (br 103 (k 6 12 0x21455c911f4d142946ad2d2a499212ed15055b45139465372a55728d5b2528a68a5f1d1325b9462647d28d5a4591f4dd572a4b71fca392a94459a292aae5b8b94e5ae2b4a54966f05) (br 143 (k 7 16 0x6ba14b49926d1f44f942559ae5bb143d91e5796e9d49459d375f96ead2f4899ae4f96e4318a5697a511726295a5f1329288b282991574c8c76b495336b8d750c93578c52853e28482ab56ea510e21c7726697cdd5e8989babc9bc4d7e41471494bd6bacca2ad26189f2fcd72de8331) (k 8 15 0x2ce52a6eb314da290d48d0a8e8b348d8a15a4bccc4ba654a51462a4ab321692a945698aa7ccd6923a5298b319bafca3097a998691899ab4bd3445a5774cd2ec52962612f6955d3328ca54c66eb72625d505918a52f55e17ab2a154549423cda13cf69892e25cfec5172b4a930d17a54a92264a9919672750d9da5257a969e0a542ad2a4c34c547452c157e10abd27412f4fbbb1505129a7a94264bf6294b312cede12e8f17d312cca52bd4f14a85a66bf9b82a74f50533a6aeea4b1436a66bd4345ea3a5a4b94e54962c8cb32925a549869525ea965ed7))) (br 156 (k 7 13 0x246a0a336d5f4a911fa295299946ad12342a3e2dc5693aa522e8fddc1e57e8c93ab34c68ac52cea9abb4d4f499a8a14256acca51663fa5c2a566b490a91afe2e2264191e62cdd6e57459a565fc5d2557c8b67961194bf4f45290a5368a51cddae45d3d5746b99e5ba2f8d31a4ea9b9f0a52171a45f3e7f2828bda44f5ae9593e5ba8e7f0524abd) (br 84 (k 7 16 0x53d3330e6ea113750a144cd7e6528a5157f4128a1ccb35f906332bcafd1aa88bf20cda99947250a392a7b230a1ab90e11291a166e55d9e2cc8311e2c93248d0abf8b88710eb4a363e5b9172dcfa142b34acaba6e8bafc33c7c1a3459b86f4392b8ba4acf08f3794241add5b0535c9985ba84c92ce8a2cd1f2dc9f82a745c96e06d2357e6ba14b728e4aa508529525235ae1945550992bd) (br 78 (k 7 15 0x124a323e4fb15751665ca944f96e8b9af0503458ad72bcb391a8264a2e82c740af59c5c9f35e0abacf45b81ec855796f0d5094a12f0d20d5a9e84f9ae5b8a14493fa4973378e8a1314ad475564fd170a15793eb335ca52e60a47d934518a598bd23ac54f54512eb7afe9fc15ae193455d45c885509af052f55e35c8692f45315055b93f5d) (br 162 (k 8 19 0x10d3da8469264b112e2aca319e9fa9aa12444ba648697246b44c982a144150b1d19e4bc9427e42d2442a24b99b899973375fa821565a682892649b85f92e55da49bd25125ca161a8c844d34b32664ca8268cfc9727eb72d259a7f17024551a48d2bccdd2b2e62ecf29a9f842afd2e4fd41679860a234a14664aad15a26681a688ba248bae44b942a5a0a2cd229922c6b9665c984c9868ac9330d9e8ad1511851b0d92a942b4992957e508ad8c9193245f93e5b9ec8ba5d0ac5132648bf5045ccdc9b92e8b99f0515e429325cc3410c3d5f95650a33255685ca8267ad24ba1448ad3053251a10a992b5691426bae4c9465294f45091a8cc954a2fc2b4a15fa149745cd7629b4629620f64bb150a23e6b91a688a14c992851b60a2640961a2fd1a9294685529e531) (k 6 10 0x10b0511786ab4991418295aa4b441e43ca654986a94888592647986abaa6b142250a62a92bd20b1d055ab4a582a3a5eaeb3d))))))
(br 149 (k 0 0 0x0) (br 103 (k 7 15 0x8582a4b390a5828bf415aa91142a90a332c8148d52488aeada8ec5c2458d28e5ad1428911524593e4b5a2853e8bf282a928248acc4162f253448ba4a68a14a885faa454acd11a290b1d29268cb55a45c8b27245e8ac29532514959cb54a2c4992d69196b5f48148cc946aa4469f4828a326552146a9a8a945052354ab44ca4a28305428fa4954a2a4a356cb61a2fc2fcab4890ad12cd0d6ac2c8695313) (br 137 (k 6 10 0x6aaf5514750513a5e94b2d1519d90e5b9869792f4ee5b0d0ae9a27b8297a6a90eb313a25ab4c354aa9) (k 8 18 0x99ae7575dcd11a32753d3f097a5c6f4fc7c4fd1f49e1a549a2bf15e57d923557e08e5797f695dca2a729713aa287254adab382c5c829414954a275aa1326590aa52a6598bfa0a6e294b32c60b45105a2aba9d266a0a4a4c931458b9275672d8682361b451f4854940995fa161a65a955211e8721b2f2c57a354852f48290a5e98b2d11d465aa62a746aa5a92967392a5a231492a3a26ea0c353d28b255298a504c59c8529128547552bf1424dc452cc9d6a8d12f4d55d452a74a9868529ab392f4a992c8cada7e24e9bc356d52888a4a42a8b5922589163cfa8b495d458da45991258ad35d488b9284c527aceafa3ea94859c83793f1bcaf919dcb4a8a5194548a048b145284f651922b34ec162ed713a8697a5489c93a54c8e2ec3))))))))
  · exact (br 117
(k 7 12 0x11346d035bcdc8d96e4fa064951b57cbc51c9325ca94fa463f55f1f236aa8fd42d7e42e4e4e51b2f51d11e43a764fc962ec32948ea4a4962e40d1b4ed5f48d0b4bcc35793b2ad0b5fb049b92597a3e93a7a5e8852d561494958ba9a45cb5296065791729616d9)
(br 108
(br 115
(k 0 0 0x0)
(br 95
(br 139 (k 7 12 0x13112ba4a128f93947e62b50652c6629bd945192d2c5764e67e28d379085a947611bcb150e360b32571b1b304b125eac9632d93c94b6a6e9f8bb4fd378f8aba73b925d1f988939bd775854347e4ad506aa4abb28e5a4b67e24a91cb64e84cf44e51b49d2db291323f3706f8dcc56a49e4b1d) (br 133 (k 7 13 0x1094a5212529cd54579162bd2e51a365042356b494be4f2d282bd137a98d74bc35eff474dc6726e7f58c964dd462f44396255d646f0f64b9469312e58cbd4b4ce51d1c579264bb6e4e147371662bdb72722e37250af12e65aa95514b4b6aa51a5d27065753a9294a88b25ca316631aa695941498a34ae8e2bdb72746e4afd) (br 127 (k 7 18 0x3f54d9a9aa5ac9c262aad3c3aa5caf1f5412d65a6a85acb66a09545d2caa9329aaecaf7e897254af2d44bb56122d64f1f08b1f4b5968fd4b61293c8c0b55f6db2d4f53549e3e5ec842ba53aec459829ba5ca37e97a6a8d5304974d64313) (k 8 18 0x14b24a9ccfc53eaa9aa4b1f49c5867ea3851c9638cfe4a11a974fc496469d956bb2be3e2473f2be6e22c7309991abcbb959474ed234d64f0928cb693569595615758eac24dd1f6552728e4a0a392cdc92a6a495b649943a3a472716f1f131256ea9a8fb2f7ec6c98a3e49e7a574bb52c911cc97a8c8baa96b53d5d50509263954e57d1324589922e9eaea125391f5a48a29c6b350972ed32a7a8222c999a931ba9d4979ae4254f21d1e4263e9516193a37657e8575419ccfca349cfd46d7a27290a1266e37355a94b12e9aa7297cfd2146e3a0c6c9d474ee83312627d4bc8d96a48539a0c7c8492149e82d709fa4e931bc872ddae8fd2c84a7e3ea632327e5d89735d2fbf8b7aba5dcfd4b0b75867f39a98a951d564b13))))
(br 90 (k 7 16 0x49626495238da9a84a2e8ea5ab723446a9c2aa592853189a3eaba1296a9aff12540e0e4b5354944129e5e2eab22172d49d3514b83a3685a2e47e5a45e832514192de43a9524c8a926425bf8a72a51a2dcd755908ff29d17518368d24eaaa23e4ab71555b946ff05949c8b3e91a9a93aa789b54951171fc8f12a9aa3aaf5544b9365789553c1c96bfd261b651bfd1d495562bc8f1a5795847f2ad1ac1) (br 80 (k 7 19 0x55c4c874752d2bc595554d66e5594f07f2ae3e95c25234750b46c4bc5e5a12e3fa064de36b722c9e946af11628e12ff23a8da822bd1b42647077eb2c7f92e14189a3696a46839bd4f2367d25b172a56e45d3e2dc8b42d565195ed51176aacc0b7132bd2946e822de4628299a131f49d2319651a5f1746e5a1af234b4af45e3abb) (br 85 (k 7 14 0xd52cc25d330cf2517631a66260d54b90b1f4ad1349c8989ebb8492f47d274851d1ab0926606b7047c9e268491681a9c48c92c4d767e96611693c4d7a85b5c8994b8fa124cd09969355b5655544ce3e95a4e91a4285cb58225abb5b9032659644c9bc7d2142d4d4b57aff) (br 75 (k 8 18 0x12741c2271f5d9665b89ea6657c1cb74fd96fd1338395e5b9769fa2e4fd336b88bce4fd5067b251079e93d4d6424ab540909d53529576ff10e7fabc9f8fa3a24b1f8589eb042c71f23d765193f258b91f42d175989ea4251a13176a823e87485ab0947443a12163255dc5d6e16e4fc24266874863e98a4b1742d972d0ff45cb259d1f42d5e2bdb653885a7c54d316ae4a9e93f8ec1c81c5d96588ff42c46a55ae21cdb24d6640d176a94b26c47caf425fa8ba3a45e4a96b2d6f37) (k 7 18 0x36c425175da4e8dadc9ea421392a13d0ba7a564f64a29921256121830745abc9395ea70bb36c9e92a6dabca77e8aaabe3a212a741c9326c4a8baaf32daa4bd430bb8fa1285d547ea868da94133b3cf53106f5d8e654a3ca327d1f8b91f29d4384a3685b5415f1f7fa2e53b2c15e718f88f4f4af5291f476aac19691d2952d24e96b549690a4ab066e8d)))))))
(br 126
(br 96
(br 95 (k 8 13 0x24a2be133f4bd274f449d163e9279292748d2f33d6a14a9323b232accf84c7c4b53749892cdc4995e94a5b276d9432873747d9e15f3749d2d9191f97c6c116af155a3a6a91aed27928bb25e9e4ad6a4a58d134b152612ff06b90e8b28e9652d1b28f3f069a5b5d2e4f4b9a4c9ea6e91abc92a932d12596a6f1f9384690f2523e969d49554c2c47909495ae4fd6355eaa49f3a55f1e477025453726b55a489aa2c4fd234694baac9485a47092d63e0b9aa94a929f4849649fa6ab5a129bc7d9713) (br 85 (k 7 13 0x49ca31fd0309e5d883a436563484a6a92ca4b12750eff10e49c5ac0e0e8f1663191640dfe117079f90348d1318c4f2cd1d9b869474bb938498d2ff8fa5c22d0e27962a70db5189e8f91d47ca3938b529e0640d0b47d2ecf) (br 90 (k 7 14 0x2c92a9340d46ff204469664d8f6db09351a3c2c946484a3468d2488512352a235b64a47554502af20e6d8fe89a96c30633585927823cea48aa25989a5e12e755448f5187f46c49a06a32bcc323d0249c671fe8189d89a5c8305f46d2693a5a7fa1681a8caf6d833a4caf12e93c0d2acf20634840916a313d5924f13255263d840a8c63104164b64f2559ea7) (k 8 17 0x9edd59561446f1ad091bac90b9e963251fe8ea075524292a3e22699b3cff24adbbf8652b2a4a3569d492519492df492a37360fab3a3f1b40d33a391f2363a26690a133d26e53a1242d099e9d4bab6ac2d24343594f4b18f858d5ca349e168dc9484cd65a44cff23f0323e8e91d81cb6aa4ed2753d3340d1b23eff23681a4e4ce3e53d3f8386947c937fcde96425273fd1324292b5c929fe94a67470ff90a4b5514385a068dcb6829714a07d29e0e5799f3747c9522d2e8306b1bc8b47d2f49d5e2ae8f936599265296232db70749d2e41cbb4fd275385d94e939d529274b17f84855e6dc1c22d5f2f49c2bc58ccd3f92a529695590bfd1b23))))
(br 107 (k 8 16 0x928ff84a4e81a3abb36caf28c2a4a5a092d6197a15252c4d2d5d95e51a842dca350cdc85a3a8196b13a7b42c2150b43a4a5194b2d5ca825096614b213218fcb5769704aa2d865b92e494992bf092971d49c7fc4c89a5b415d92d33d46ab0a12f62644d764b9278e822c9944c96c963e90a12bb25dfe08b4252650c4d1d5195e0b65e9428b1fc970de8491622ec6af85afc52c30e96b92cd16678bf10b3990b1f41d5e2cc8b13ab98182490a53c9929d3ab9284b32fd2e07e1176b4949ea5b0955a7612250a2c636196f1f08b30c6197cb98fa832b2922f972bfb9adf8b95ff2a4f64a89a732f2428fc0d7617e8197667c4d2141d4705) (br 97 (k 8 17 0xcf14223cb741d6b2723e4f8a18399e09a509cd5d12b2717ea910c2cc835fa3e8399e4d96d6a2dc8727ccf4288fa0e4799eb548c6c264955f9060a9c7d2344e7eb716e5cccc4719c4c92a47c9c89b3d6a7f0135291d56b2719d7e438829569f21e0e8b0b733d075a85490a39adca741e0a5591f23d422ac9f45a748d82feae5711e8da1c5aa36b78f8968a250ad2bf17e9092ab516a50a4284d0523938b3af64f54c8b2368f8df0524248646b3a0ab526aaa90a5a91b82a860e4b48d9530567abc47e46a091f5a831add5322e0a5594ebb) (br 109 (k 8 18 0x9b853a8e0a55a47072bc50a26ff2367fa5293a268e92a09792a830b46d1d969060b392897a193798c6c9b9378dc9c2f3254c63693c845790aff236aaa4303037a4c9f2de3649c8533834a4ca9215464a52181aab0725a52d318194b5560f1d151a089740eab135a823cb392ac2a48b3494afa7a7ea1c6ca495e59ccc90a168da7b03099d9d315a997131358dc1e0a4752d16b0316a9712583a0aa355b3c196a915227a463612650ad491398a119ca7196a9458a49a49118d5452934cb489a8444d0b6588b50aa52e1319bc6c92cbc496372724f212372324eb7bfc91c7491a56b1a370557afc8ea36143134ed2d4850346c8f979035782bca193c6c50c4d7e7fa0abb) (br 103 (br 95 (k 6 11 0x54996671b42371f3fccb549cc2ce3654a44899527f22693889a3f3f27c958d9fe8590b1fe6955c3f0738da16cb54a5c1bcff3493f46d0b3fd960dc4729d273fd26a3) (br 85 (k 6 11 0x10b41c12a89d2d6aa08b53f923271625393244d1f49d075ac0c2a2952747d2449f2656a972064dc81c1c9765883a068127d6aa3) (br 130 (k 7 16 0x4cd030ea44c6c8194b1fc8727c9b46e6646d0b4b521a0a12539069d03ea131f548cb2dc93276261bca781a169711f998bda7e931fc8f06939952428fe9f2ce3629ec5885bbc6d3313b1342d2e13a972dca781ad42ce9219d0911a37c6d0b6591b4fc5a94e37c1d269688993a5aa5a90a374757d3f81a8c58e3e1971f99a5e0df1f4be168193741c6f1254b8e62793e5a5375ce7e54a071f16a83ace36af) (k 8 16 0x1d4a321451a4446e4aaa90aa9236899fe47e3a2271b4ccffa39255a6721214f55f254d65a4250b47451a170344eaa26e4aa74a3a591b3fd2742d2da0a5c488af28c954ba0c83a3e20e93dc47f40c93a8e5bcbc40e976725f59359074ec98c0d1f12e9b9061289aa8a526b15729d02429553aa620834991e53a0469d089a29c99bcaa241909032428ec7d074948da7294a0e85a3b372529aa4292d04a8b1a26d552a2745b9fe83a4f8b23a9aa4a3913b092921f71a4e89d98aa3410a0d44754cd2e58c5bcfe075527eb1a668da4f3789883a4c4de524ea54c5a122bd099b91342521aa91b4265a8114724cb0bfcea544724c6525948dd45025906b2cc7d3a9791c89340d2d94aa546b5)))) (k 8 16 0x41d0322c1fd1a50a06ff20a40d1b50adca70b72354742c9f9f88b8dafc55d1b12a8d9186f22ca721c9f23e44a945b24a958de45a8253a342e4de29a122da0eb78286f50443c248b06f22e3e83c154242c9ca3639a1d7eaf11f4f92d46d095b94e236b727d0b5f91b40c48e6627e4a4fc9f8489f45c7c85a464fa124594f072fd5e97236a984b9533f8595627643a7c4f95e379169994f05284439034cd3eab8383390e83aac44ec6a5afca17fa8c2fd0e4b8f648d094956e9d91f29c89a1253c8c21ca54963e2c612bf285febb))))))
(br 129
(br 115 (k 0 0 0x0) (br 130 (br 107 (k 5 11 0x8f9216da768baec1231f475214e4a767a6eaf2729088f9bca15dadcb9) (k 8 19 0xaf25d1716a12d215792d4846ab4a7ab714e5985f44c9529d5212e53902d0d2413575a4d949ca3a9aacb6127e26cc4b2a6a45d1f536c24b6638d0d240828b13396052d5d6922cc89a04a198a742dc978d93a4ae1290a63795a91d42c4b96f1b25a46d399592b9ec248d96e4bad44ae428fa5f3329d5ecf12d4845392eb516a9d2bd9eb903512d694f56e57aeca50b55b890a168d91b89a3eb52428dabca367a6edb1414cc8fa2ca7968a71b6421775b9424bc7d3784833a7c7f25c4f6124ca8eb74bca715e8494ecf0a396e89a5ca76793f175484fc5d374bca72bd46152b754d2f29c9795253c5d76cb)) (br 90 (k 8 17 0x932acff24ea723e90a5eaf12e93a2e53a932d09d89a5e1095960f134beaa90898a5e90c1d5725e964c54322f2152d2f96b3c486524ea5ab714e5792152d5525f2d67ae449c97578831f4395554b131909272de3f2d67b6c2ae0e51c5d53a98c1cb7595296784854e55c1d294bd1f12631abcb29214d5318392152e86a6a5ecf252b2adc67ae6aa14967d0d1f4c65a20e29c9727e57de56523f29aa9435253196b3db71d1febb20e26f2d24f359792725cff45d46585552ab0913b35898968b8965a92e4ea4dcb9d0875426f21d49a2a4592e55d4b6535527642d5) (br 142 (k 5 9 0x20e9ab04b711f3a91f9a93f4bcb72131faaa564ad35a4867a146d59465556632d) (br 94 (k 4 5 0xc135cd513d609aaab152519aaa1) (k 8 19 0x2429e93a51972599573708b5493a55a844294a6a90946d1749ebe304cf35e96304d59b95522f49296909631f0c135ccf32cea32d4a22dab3d2aa52cc52e2663fa127510b45d09aab0a98a14d509cb04cf46ccb3a9554c50a47e6a4248b6aa5c8e0fa53a168bd54d5196aa9554291f9a88b6aa5ca233ca72422ee3e3562e8da5cb632cd712e5cb3d312cc6b9b66585ca5d9e53b04b72744b9b66b94e5baecca1968535cd5424b3122cf06b9c51b3a94a42b049094b2c5218f8d72ccd52de6e47eaa286c136cb733ccb3567a98a5cde2ecc11825cb3cdb6146a867b2cd54bcf42dccf274b1304db8fd245b9b660cdca6a4e8dcac67cc50625e4392e8b93551b2c47d96db0cb5493ad535cb1292b315284a368badc5792e6b899c7db6bb508a4a1290aaa479276794ec1196b39725d92e6d99e93a8d572d))))))
(br 132
(br 96
(k 8 19 0x16d13a5fd2419ebf28eaa32cbf28efa10b4d4d57d5a842a346517f550d69a6c252ef2b594929da8b55f55d1395aca74217eb1a67552c2bcad71a2d42347f99f555f867afd395aa438d268499758f90a8d2fab69956211b5d0d72ecaf46c8c651074a6965b64289913c6ad4eb2510b2bf1f5f57e35d1f9bcf4485174dd1f58937948328e2368ea9a90a28f6abeac5a16345f985589349da4847eea419d585252b54d6da27e5dafc90a963fd464871a751fe5f8751c566318d736ac64a1951f11f33d3f4dd3b49d334b9d42fcab8fa94bf99755139196a54b9ae4ed555fc5e7b2d13d9a8ab2fd23aa8bf2ad2346883d2db54849d2fc45ec3295a9555b65b1d)
(br 90
(br 106 (k 7 16 0x52423ebf644a350521a88a0c4d4b484ea0e47528c34b0321536f22725da96a69a44d94d54292a0d4579535295fa2651db45fd7e518a3485136d4ea269132ff1a2fca394c945f9136781c9322693a3ad25254863e5256d8bc142758d107a4d45022c93254cd44694e4d95255549296909a434964a93a9220d251d25914853a646532d) (br 95 (k 5 10 0x1554d467c952d12392a6a82e3407248952cf928cf3fe6a8290512de48f99e8ea9aaa9495366b51) (br 93 (k 2 3 0x8ec7d17) (br 103 (br 150 (k 4 7 0x1554a54682ce54d0ff47ceb25) (br 142 (k 4 7 0x24a95aaa8ba8c8fa6695a2ea8c1521) (k 7 19 0x11322695d5428627491574fef24cd2b42eaa94851d6d5363699a4e95a168fde42513529a589baaaa30944dac92952e262b22afad606aa7590c948d91b44d179ba6695a429aa9a44d174aec24ae7223f8d25685de64b05))) (k 6 13 0x2a74716954d5f3704e4d63da567f256af8fa3689adc4aa429aa4a96c9c82aaa96c5c8daea15f5547e4292a2707)))))
(br 93 (k 7 16 0x286a6cb4123498fa2616f1fa6c1427f1f2164648e0a11a9f962ff2dcab4ad2748e5a57c94549229192322d2e08f25e8f1f2dd3b09da4a7290a7696c5e0a0c71f55b5423e91c95fe8b847d3bc693529224224af4a4b245a4496955aabf2468d8b7284972fd3b8f85b95242c155d4f51d0bf25ed69ccb62e2fca17fb2c2dca98fa2e41a4e47c8f2bd4247d56c3) (br 81 (k 5 9 0x2370541d5ecf0bf4155e4bb545494219e4f94e5faa60acb2acb1) (br 78 (k 5 11 0x4a846e3eaf29d1735e0ac305363e284b38dabe0acf10b48e924b89741b54ab) (br 75 (k 7 18 0x47d2725b0b46d4121699a72494a18dc144152d67867aa69dc7d0b48d5e53a0e414958bb2cab23e83a364159e4b445d134959e9ec1552b72c4b30aaa5b254159e57afc525221888224872389323a8a8a523d9128dadca99054859ecb2cd52d521699a4e2bc7b5f962d7) (k 8 16 0x8db3c8f29c8d91665a4e8313749d864951d4b59605ba6ebba0d871f2cc1bd77276859cc852a45b8fb2c8f89324636cf35e0aaf105369510e5794a5aa1326d65892c8d0b6b848529aaa5ad54f435e5aaac951d4152204b1f1a4af08b9e89a94994bf95e67d54224394f64a1a814cf4ca9acb430d5e679518dc1552bf0752fd355494a0e71f42d1b4e4554eabc8af9eaa60a2a88da3e5b9866babca49632d428d74588510a549af05488858ea8410f2d04529c6f859361531f5e4a18dc155e0e693a525d55d536a248b542be4a9092a82aa57e58a34ab)))))))
(br 79 (k 0 0 0x0) (br 96 (k 8 18 0x1d529aa92947d39b6c1c5ca771315e99845eaab5049f22b5a093485afeca1565fd95a144e965054bbc96517f1f214af1278faae4995e5e4b923fb55ad042febac6a2633e0f4b3a85fd2d6209a589670745e6f2520e539132831f45d7e9bcf43fd56bd1962d6dac284baed5758cb2b1b33266b19294356d2b14b595b53a89a58c953d85a4617612f659f94626963254dc55d3f92cf62f2d1ae2ad2315eb583a5a2d5852ed2d49e2f1d12e2469330cdb33e0e23ebf0b58f99f0b41d170595a8b697e7513642c0d044ba4e57a2e5ad175997e45e868fcdc4e60e9f95d8bc8e4a216a0a6f25a6852e0eb52bd1726e27f378bafd238e97a16a4197e4bc7c2d4c38f8bf0e44d2c64b2723f2f33c166bf9299f17968c34cd1d4957d2d425a9dd9d79a4a6ea1a4b172bdcf1b) (k 6 13 0x12f2dc1bc9b25e5a9dc5cbd23e7385fcb521214a912eb7152e78bb2c8f16e5c84dd0c59285ce39e2ec304694237abc878f92e2856edb0d54756a8291f4eca132d7f13))))))))
  · exact (br 117
(br 93 (k 4 9 0x1134b63efd20a9f8a6cb28cc1274c3) (br 149 (k 5 9 0xa747d2345c6097e5897a4994eaf23e53a2e9f13a96845b2e0acf) (br 79 (k 6 14 0x5293a20a81b3d453397e5e8a744cf6fd0bf2c58e4ea64b728c23e7d7e8a34a91b51495454b75eb2cc3) (k 8 19 0x4f4bd18e34ccb31e5e4bc9d1fb034650512f7e9830b678a346e2e19e55a171f19e63cbca718251a3717c688ba3e6f2d68b9748ba3f595f485a368ba4ca5bf865c1497bf4bd296e293a0d231050836399646d9e61a145b995fa3689799e8bc14852268bc951a4f5352268bc952a10581a368bb3cc130d3a33cbf304c35a8955153d5e94aaf82648330dfa96a148290a92aa28d1257ea7a951326191ab52f4b2214a52553d274b52f4eb47))))
(br 126
(br 93
(br 127 (k 7 15 0x1a64fcec69a145a95253a8469942cb04bafd4a4e827eaaafa65234cc5fcb44b97e4fad5aa5082951692cb44954a6aafdae11a50d3d2565c7c50a762fca19e9826589aa4ebf2d63e554bf2d64b151154a4b569a568f93314d2929cb596a4f03) (br 107 (k 6 11 0x2aecaa4a99cbcc31fc50afc8e87b2ae90a645794a46c9422d3a6ab0e0a1866ac165a295473557f1f49c34d0f03) (br 147 (k 4 4 0x1aabf11391b1c9194ec3) (br 143 (k 7 19 0x13a45826b798aa644692f4f22b25919053d93e10b056194230d259684cb0c97986919ec9f5ab1ca590e968c382b549d846a77053553ecb3043d93e27d4a132a525ca960827e4ab5a95962aa82a46b5a64776a89f48c6f5aafc2da996a93aaf) (k 6 11 0x4f5ab234a5154752546cc10dea79438d84c54f456af2397897a9e6f21cc348d4b8992d81b1c89898c6c246c750c4e5ebf)))))
(br 107
(br 130 (k 8 15 0x27696aca9e95f2550d1505fa6e8ad5d3f27f2f6388b23a9d4b94b454a751897d5da71312f4eda624a53abc69a2c29d5e61a747b50e172b0c39893b4c63a858abde58d4f4a34ecaf5964a274a32bd6590c1c8e93f6554e4fed626ea199f214ac67c5498a7b0ba7abb03033d2d1653c451849f0c2428e69910a46c944c94242b0d8e274731fd6b214b722e064fd754b41ec8727d163788b42d3b4fc2ed2d864c5494ca74ab4b8abada9912a8b4955f1f) (br 150 (k 6 11 0x13349422ed625cab2fd8656521635b52346c5594695252cf64b0b28c459420d54bd3d3390a4e85c0c8fa4f1d) (br 105 (k 7 19 0x52aaa5253b9a8a19ec4c42cbd1f5b5aa949214bd42efac6aca46a7b2524a53ca429d2585c8497a764953785c543d9562f65e9dc7543050ccd5d9a87d22c50a6e9da7b338a9554d6629495522b7d4de4a2f64226e90c9616ff2624bd318ea169493357642165a58a37d234af92c1c475139aa42959212bc2549d90a16ff4ca522cd1644d4f03) (k 7 15 0x133455314a5274751f1ec57c2c53ccf9d99328cd6207214c52949c4e8de53c4d254751f3d913b5892b048aa74af85a5c355164b96924a512848aa4a90a3b555195eab18626445aa49724aa30b6c78995e132c128caf8e89924ac72a4af30e1625c50a8dfebf))))
(br 79
(br 97 (k 5 11 0x47d3a5494e24d9e5b8831bca12d58f0516e638cf2d6172d1163390e53a0eab06d24cd54b92abf) (br 101 (k 7 13 0xd627aaca124b2d09ac6d2d3e9074694b0511b2352ebf20a19d7e8b12e44d0b5f9039688da5a7d2960a1b88da0e859f4bd2983ec14bd308bf5552d0674b4fa4f4cb050de5ea2a8d9291341d1545b1c8290b5f9257f9058391699a8c1bd1a20f334952aaf) (k 8 19 0x968da670774a8974091646c8b2ac2063e89d2d554b4ceb525a828833da74af13752d130cd6a4ea640f64594f054e8fa559c43e9169283e91653a4b0532882a4d492bcde24c692bd0636882a4d0352837a4a53c142760a37a651a1053e954a90b1264fa6d2954246c33c0c5322c4b90646c94a79689b9ac3313d130670726eaa87d1a4814760a7b20a995ab1c4b92623e3494249c6c8dcbc4cc2ca5a1713639467fafc42d1347d7e29cb72a542bd4ac53882c0d1b23681a8e6b2fd6a2fd1620e7f97eb54b8995548b4b4828d6b5578b72fc96bfd46d5)))
(br 149
(br 127 (k 4 8 0x12d24e57ad52314a5a91ac12f4a590689afccb) (br 83 (k 5 11 0x3548b22ac09530b40c44c9fc0da65493ab72f45bb04699825195e85952bf26e96a068ec9cc3) (k 7 19 0x7f53c53cfb1b1bc2931369a0a994950348c1cca32a56e3d8a943aa6559862d4a922e4614654cde16bf1492d7031bda6274c1a7a4a6a8d32d4a93057f2f0a4ace96a86c1216c35fc9c61982132b5b057e2172715c675a93b1f0d5284b7876112851b48d3391b48c6b6a8a12ca6455ad48b4965e5e8b52ac8d2dd2d609961165aa4b1513721e2aa3c2ca946d7e0b6af90655a5a9996ad52fcbd116cb8fa4eaf)))
(br 142
(br 65
(k 7 15 0xb79b8be2dd5357cfec729caf26ebf27649b3c31e6e5b97e608cf2fd1589cbc4dd2544d4b6397e31d335cd2d97c8c4c65e16a96b3e9eafc0d270c23697a5891a90aa232d2f4ed033ea9634d232acb5416622972325f05b3849b4cbd32cc350c1c4b9362d4994948b6395e31d6e5597a5f89722c83a7586658aaa4a4f6656d1ecb0c55831f)
(br 37
(k 8 14 0x13113f4c58e24d3132d9f1327f4318ea394e57cec28cbd638bd69a7e2ceaf0995097eb74ec5a97ecf8dcdc2d53b32d2d2ad9e57ccc146c733e6e16e5fd253b89cbc2f49ba7e89ceccb4b58e5749ba5f1552d7f2315f196b733d2f698d3574b5508d35592f4ec57b4c57b3ccb30e0a46cd3918855cd3b284bda5c1c2ad9e4cd6e11a50a5a5acc58e0fad3234a115eb583c0c0fa9ba4a96a34bf2858e186652848d4e9831f)
(br 51
(k 7 18 0xb52ac8d24a3e88f95f23204934690748cde96848e2682a429315c6f4bc919ed6a274854144cad41950b1c50af463afc116a1639464955ecb1239b97e4c51b978bf4be262de0651c5f2bc7f1ecab4bd2383b4c4bcb88734b5a88d2369d2bcc7829134bca5c1da65f9332d51b49e5acf13f898b5414ab6796e5fa4e4fcc748e0ec3)
(br 78
(k 0 0 0x0)
(br 23
(br 30 (br 150 (k 2 3 0x11f4c549) (k 7 19 0x414812dd2349c4c9460976399e53ad4ab28caf20ed342942197554951a2bd2a5ea4c2e962508d2388da2d5254697a510a18396e2153b1ad8e2546d2358261dbc5b867982aacdd310c19ba4a98c4d2749a46246c749ccf9da0631cb78f9427d13f898cb2ae6e979374c52591a4e2de3ebf)) (k 6 12 0x6522ab50ca2bd1a96891c4d1f41d6a2352d36d4498af3c91374b5315a8db2116a16a7d1c4bd1289a8a962490ca5e92a3ea0a51a5a5a9844552a268ba144b5494fa968dac1))
(br 16 (k 7 15 0xb4a5c8298482a8cc14d52512382a5a48d2d28cab0991891524b4c7a850851ea846087a5d0a72cc9b1c4996994222d2d22a94942d34b9945a52130c7a30982950bf1748994e579a68528d264d842a5a9726d86558af2fd2a184bcb12b4adb154c942b5142bd) (br 9 (k 8 18 0x25e91c1c13c5d1acb128d26978de2350ec714eb7142bd2fc24cbf4c8c72bc9726cba5bb3c2856e5f99e57946cb1234556ac3155494fa1a89a2e9514552a36b042ad2f48e0e5b882a4258946932466f1472f11a871422eadd8e31d7a5f82acde9914e2fd32930af2fd2a4b97463add9e18eb7284ab2bca365899284bd23e5fad5862c35514645ad52516a8aa64711345d0af5a96e919a65fa546d15eaaa9292a35823d) (br 2 (k 7 15 0x654291a9697f5107b29a8528ea20cad417a3e92a65234b5bcf252110a5e96a5892428cfa428955a9842e8d238932368692656a96b041564994ed3428c22fcc745869a144549434d0a651746d234954b892a14bd2555e2f483b4cbf32d4629295594aac55822548d11a559868510a8aa6455a8d6a3d) (br 30 (br 96 (k 5 12 0xbf2d46d234348e24c8da46dd5a55256511fa8acb552cb2512fa8927b0a5315) (br 97 (k 4 5 0x12d284bd23e939058397eb5) (br 103 (k 5 9 0x998da6697a0689b4c6991a82a5ac7121255262fd474c88d264bab5) (k 7 19 0x236afa5e24d5691c1c818a183adc10a4cad5054b4d3284589327d1163ea355328d26174b19188528c972842ea350e2369712d3ea3e6b2856ec718ebd1265ba4693a3e55afc8a8a12c4afa78af928a325caf45a66cb)))) (k 7 13 0x8522ab5097b4cca968af4b51a44cb8c7d0717f235a88d4b4db5126217a3e92a65234bf2d6f3c915e40c81d55315a8db2102d5326516a7d2f47112846a1505269618a96249091d55a612ad30a6fa51a5a22a8528c6f194958283eb1cd30fa4ab3ca329d6a6124a16aa4d45154a89a2e85fd5481b1ab28c2b5494fa968dac1))))))))))
(br 170
(k 7 15 0x17e67c4d334bcaba0a57c7c5399e6597e8fbfcbd11a6994296a3ea2c0c578bf17ec717f2f12f60d572f58e99c7c52d2e4158e69b3e260af8fced450b58fa6f3319e31e3f2f8a93d2673715f0529713918c733d3d13167c4d2d26f150b7999322ad6a579171f8184592e57b3c5495f1f85852d2e81916cf1aaaf2fcbd28c267314862696a169293b277254f62ad332dfe83)
(br 163
(br 44 (k 7 17 0x2fcaf11349d03416623fe864954f8f9425b10346da65097e4bd294951f40d1b9ba4631c972d4a382de45f5a69197e288d31260a2556a96902509048d97e96a4e81a0b4530c19ebeb4cbf48c5eb1cca254811f4a223eb2ac2acaa2a6de54918e30c9425c9b28cc33123690ca56a21523252b54690b46e5a07d30de565146b14f60a6c5314f54283) (br 37 (k 7 18 0xa150c33da69bc4c52561267314f6269692f92a430518e5f94e89c8c659864399ea5c1c92a5aff0991f5a6469430307d33cb7354cb2bc6f82a465097f1f05b94e67c148d2d465afd234b492a42a6a5296f0491a9e83a276719f8b3e8cf206c735867c4cff2970742c96a17034a66231ca72dcaf3fd4222c82b1d032be3e83) (br 30 (k 7 14 0xa189a068fa0f4b11f7fa06838c31ddac6399e618c335cec486ba1fea92bca392a6661b2c0faa1c154b48e4aa894b9492590a5b1b2269e91b3fc92c2d034f51330d673590563482cf5615b4d2a7a30c95514a52d3e894a470749c529aa5ac4d0318e67c16623044cb1caf18e6195eb58f9294b5654f54283) (br 23 (k 7 13 0x12744cff40c4290581a76969f42fe269794b839fe93a073124683a37672369ea5283a067fa4ea11234c8c73064a40d2748e9e3fc972fcaf26d6b1f21642cff44d0359cd624a82a147fcec938ff90a53034b48d8854ee278b59cfa2d45aa9c8d4a49e9624b4c37120a28a5a5aa522125a82e366215e31e96bf24a378cf5a9872d15e81cdc4ca9e1fc15238f89194ec73fcbd32cd330d4283) (br 16 (k 7 15 0x19491986a120691cb42147db48a250a5ad30fabf0928d653a147722c7d639965f9aa274a767c14275323e986b525289a92b6a4696a7a2fd2317e67c14b54b4fa2fd234b50535892cb537129a5a6e96ad5231325aa9f058f86995e4e98f0529cb54a662004190c4b527442aa54283) (br 9 (k 8 17 0x20aa5cd5595454d4a54517e2891a96a0b3d24682a9a9492d9e9438525a9ea528fa4e61d244697a5ac94a588fd2d162d9969dcc48193d41cfa40d073fe8648d13b39275094f494b524f9d3052f40e3e61ea4919454f696526d224699b2c81a3f6b28ab4c6d4b8291b3fd0396dc45a5034a52146da65f931284458de5ac7e0a2071f23f0546e5b8d08d2d50548ef26146b4f6ce4a52d2cb253e8b5234c329d29988b2c94b530e3e4c54244d0326aa4a5296a7a61d9c8da4a839f44b95e23552c392360a5e81c7c8fa7aa4a5a94a87522d4a134d6915752e6299a8a4967b0523e6193ab28c39eaa32db88b4942bea96d3296bf2168dcb498a36359428fc171a83) (br 2 (k 8 18 0x26e82a97352cb5926b5153529514baa6aa2cc491a4ea6a5240d274a52398a5b852469691f82cf498a5a9ea528fa4e61d2482a5ab28a4cf4b14697a5ac9444cff40cd641d673e91b41d033fe864b5052d63e47d29525054b543a927a9288d274b58290346e5b711694a52146da65f91f46e5a16b315853d4960b8d16a579794c4a1699966a951469865844153a9e963315e5672854e2d52d60aba11a5aa0a91de4c2a7b6723694a5a4f4b1595295e64a7d24a5a91a6190b53a53311494965a4966e91a0b1f20a4ea5a98a878a44cc740c9aa52a4a5a9ed9c91a369288d839f45a87e618b560a531f25a4ea87520a242cd62d4fa98942d323e98afc85a372d2ba53c171a83) (k 8 17 0x1430c7a1c6d273fc8291b0319e2d4faa1c1c5aacf1320a9187d9689726caf2fd6b1f25ec2a3e9392349e7aa4a5a2d652a130c48e7a2d64a29e99cc54916a4a91a58acb252973d5160a46cff40e5b7120644ece46d033fd07a19273fd033e8a4a4a693052f40e3e49d1f4a5234152d13b3d2a542515492473d4952d12a128e2428ca3e8651f4b51c89a46a7a5893b05b8f145e6168da2663a064d5494a52d4f6ce46c8da669399e97a167fc942a60a5a91b073e897afd3724b2d48d058f92747d3d5252d4a5420d330d3a308a558cc55152491a0b3d5145a9a6468618290558aca9ec944e8c3c7d674cc9d56eca30e7aa8cb6e28318e40d694a52146da65f93106f659ab1f2860a2071f4151b9683588d2d4fa98942d30af2d63e98afc8fa4a859258dcb4359420fd6d8fc15078d))))))))
(k 7 14 0x63a0e7fad431d1a22cc7328af31d4b5aafa47d4944ed2bf19e7f91b5f91340d5610ec723ecb50cdc89897c853b4cd497f898c854583a520fa97c1cff9287f94f374cd3b4945fc4e2a52d3b85b4c81a4e9288fc95318592f8dcb411a4eb1caf22e3e2bcb7818c34ed2f8da164eca5c7d2f42d1325e9bc851b5160f05))))))))
(br 129
(br 115 (k 0 0 0x0) (br 130 (k 7 18 0x1214573b1f11cb34e8faaea3a9eb1c31cd333c33eba8ea5a855a8972cc9f3e9168b8c72bce2119aea3ac72badb4cc6c2653f45da6579b6275554749f2958eb704ecbd1b25ca563a8c34caf5b91ad72428983aad55d484a945489468b53e88bad549968bb22a4da3ea94b67ad50c72ed1d8a91d4546792e8d1f4b5a932d4292d0bb3d1f552cb) (br 106 (k 8 18 0x45c5caa87b42dae28ca94f91f4f48accd4927ab6a925190a8dc5c8b96a5c2438d5d5454567ab697a1173345e5a4b4a211697264bb2d82ed2ec13284c93ebb132af46c645799e8388b2bc872de5628d3e5daac598fa1ac8b2658b1f5062bcea305454b4852a475aa8cf4fd3749cb7958992a4972acaf5db4c28e2a9689aa5a8b25b1754a849b93526ea1a932d1765e1f48d4645d6ca94cb64227c36a4eaf5191733d2741e26b5) (k 8 16 0xcf2babea648dafa8511f418962c88cd757daaa56c128c678ae979b64fc1c33db6428cf23f2f50d2b609472d1762ad462a8a7c4851a372d1b6ea1ae5da5c4d2acd36089ea0c6d2ed2b4c81f43d10d8469946993052a1ae959f4a1a5e8dcb50a106c11c48546c60932954686daec9f4ac34d825bb5d3a4ac1fe8d5e49d97a644dc754b6aa2ca56c128d6b1511769982518651268d20e486865bdf498cb4a128c609465760f194e86da96156cf31ca7a18af97b0451e971b2428ca970712e3f93ea35ac745185493a8aa3aa12358e21c932dc8ec1cff2bc8b6984ea4254c1daebd))))
(br 105
(br 138 (k 8 17 0x7d0fa96a8c97a968990b44d464cc949790e2fc7721e2e7f95ecb27a4291a4ab049d93b9789ba26d52dc9ba76cb16e267559bc95fe3fd2f4de16304b793897d54c58bd4b6ab2517b3d8ba0d1b25e4951b0c1a18fe92a37171965e94e9dcbc8da5f3f5f91750d1b9393b4b59e09d2f6472f33d2725e49c6d5e4bc5e9265099696c5c9f99697c4c3e91349d2fa6a7a9697a8299c4b4a18ba26835bcac9b882d0cb596f2f5862e3067a2ca969971795a4ea68cb4b49fd0c5aec22fef3378d897adc5bb1d3f16e60b3e271d0c14962e24b174ba2614a4b952cb19646952a15f8cb4ec97214a12d49d7f89190e559fed52755ebb25e8992a24e9192b8b9273fd17ceaf4495fe95a4e8bd947f93a95a4e8ba0b2d2bd6e27b1749442926a54152b49d135190b0855293b3b2ba4ea3b6524aa6cb582d7) (br 141 (k 8 17 0x545214b4bd17eb539ca7a5e9f8872a57e59d792cca1578af838d521495274b5679ce7525a8296a8988525431a5289ad49d25abd3a9ce2f0bd9295d485456356d828af33e5a4b4bd17eb5339ce3d1264d99e8386b2855e7392d0fab52f4e73392c73a0a468fa9697a590fa8b8bf41d6a284b5899214b5255e84ed7569515214b60a50ca173c742fe2e97a4e57a0e5b9ce226bc9ce8b9ac470d623d9c44d7e979f4a1a3a0c82a5e4951d4152f2fe2e2d4b36784e96696c155e1266b50ca144dcf2b0d5474b55f95e1325295305285cebb) (br 150 (k 7 16 0x35c2ed2b4dc54cf5aa35582354bd658cb1aebd1468514942a430527ad5146308b3c6ad64a276d72ab3d4de5f1713b2ee4a5a9aa97c9d1d39c136529125090ad54745f99e63ad4bd2762f1917a609aa4e9ce20cbb5a898a6e9ea4ad528e6baf49d17e5dad62eff2d6a087d2ce4a4dc294bd3ec9465cc50610a5956b2553492a2ebd14b5a90a54b54929aacbaa8cf304cb9582154a5ec95af0b) (br 147 (k 6 11 0x107182485452157b2516523506574ea95976b522e85a5645d135db5450a0e7fcd42cb5b27eb552cab242bd838c12f4b74bd258bc745da3ae7) (br 159 (k 6 13 0x495194d50539c9d2f53d1cebb0cb8ba4673c74d74ac4f4bdaa8b7958b23549d415766b8a5c1d2b44d1725cbb8e9cf21) (k 8 19 0x105474e70e731e267fa2e45d4783ad48b9aa83d444bd3739c73bfccf899254a4d7839073fe468baa42dcd71cecf899fe35e0e8bb0428c46a4e4a5794783865c1d1348d1706b9e91a236623ea0c9e9644995f55155ae8934ecaf9e9d42a5fe57aed2b6aa3a1aa7d5751d2345191d83ad60a08335e0e5196f054f48ba271d4e89507d4c5063a8ff2deaa6ba572511a548ea2a6aa95b551d5e892c4d434750573c8450d2f27635d7a5a93a8ea0b218b88bcce322cc90cc4a11644f4bd2cae24866250a0cd74760e739475552b35e1745))))))
(br 99
(br 138 (k 8 16 0x12d2f4a12148d1824cad413255468f642947050f64c850adca35e88d82a0c518995aa0a6723e1c65a8c94221689a3e8dafcb70da3388b38a36a15e9618292545c6d22c991c51a264b728d3a11a4ea36c6a4a995aa7c2a4cb46a5a9e821d9654c9416d96491c446a5a4b64a8523e8286d5090a9928d4a4854d4b496a4a42c6c8d91f46892a2fad119d6c4cda995a91944c4bd178f966a1a64a34eaec2266d9871f4ed3a48d2e16e51a75429697e27a9d0b2abaaacdd1fbca1415e6f28e6ea2a7b614860a47c8fadac11795853f9b89952cc189c6d6b1d25a3e8184fa96a4c811168d08744e4685a5c8c91346a75825e94282946d7) (br 147 (k 6 12 0x11341c9460a0f352ec1b6b59b9972d646496328da5a8bc7496a32468b25d96aa511341d062ca3a6baf42771d294bb8ba26e7) (br 150 (k 6 17 0xb732c4952f39d0a5197a5b93a6096b174752350c929ce23e5ad24b2b1a58c94e782a871b2365d94a46dce8b9ae8ec648d8a332d3eaa9af0b) (k 8 17 0xbb39d250c2b4c74a52f45044f89a5dcd51d26eb0a334547e0a5e9ce9d1ce5fd442349d82a6292a3a24a739432863a3e8812ee9a3955c8e8fa6542882a2e73aec850bb20c9f82a5cf6415291b694c744dd4b8ec4c414ce8992e3da7e0eb509d50427e6f4582a529881f4b3236bb059297a73aa45a9ce8eb04026d34ba35c45a0cfa0ea83e344d5351a575315563a852ae8ca9a5196ea791d839072de3e16b4fec6c6a3b0728cb798a760a5f89920a89d348550c98a3e4fc1cc10831d49f3e91aa6c94b6aeaa6a7660aaa57c756a46492a3abf5e88da4b171831f24b1373c845754914d9ba93450850d6ba3ec660a2bb059288faec5aa7d477397a132b554545305438e820e651353a5f4fb052353108582a27555351d08d829058da3289c953d2f48da268fb9e4333))))
(br 94 (k 0 0 0x0) (br 96 (br 141 (k 7 16 0xbf23495274a539c574a52766aa29192bcb745e5a25a5a9f496c7e4a0fa46afcaf45e2a17e839f51fbf9ce8322a969cea696423523929ce45ce796dc45a90e2969ba5b1544d7e8b9155796e32caf73cac45d1341c96b3caf5a8cf2dd3a44d4373c74355155f95e8e93a13261c65cebb) (br 147 (k 6 12 0x91c4d3745d079e8758cb549d2569eb9d1d27a89a3e8b857c8d2d1ab1912abf235ae2327d07a3aa349d4f52d9584d2148f94a8d4b49d5da3b15) (k 8 17 0x5544652322ebf2ae7a368af20e8bcf57d20f45468bb41d17ae826a7b194bc2fcb526aa2ff42e9ad5046ad4953a8724667b254749d1558ba3a7fa26e716a1446b2d51a05ac7d0bb1a2e4ea5ca32bd0617e9b94e5bcfc4f57e4ea2ea3043c7d0b46a7aaf9589ba2611b5791ad6359133fe9624c6921616971065fa2c45d7e4b93aa309546abdae116529364d1d48523e2fd4a8ba344ba757625caf47d2315e9da262bd3f8fa2eb52763b1526a9ea9a9293a73a3a23e95c645f51aaac8cab256b52260952363e65d8646559235aa531d8accc2af3d4bd374962e859654f6324ad0b45cb2c656a4e9ce8e85db5435d2e47d175ddec5d95e3708d9f8a54b9242350e12e3aa565da948b2357e6dd5c52a4a45e7a6dccc3aa8c2ed1a21cbb4b9469d2aa45e56b54762b2d))) (br 93 (br 141 (k 7 12 0xd529444daa3d986b527410a976a997171aa8b9426dcbd271152a54a2249928c91a5c269214563e11a449de5e8ba7c264da90a1daa132b5294716dafc8aa7697a4e5f9b64eabc274a12a60a8c9326597ee7) (k 7 19 0x22e438ee2853e4bb2c51b5c9698d4656d5754d1472dc088d4b48ca866db495d90aa22465fa344694b2d2c28c8b26d1895d0194864a8d2332d117b48bf1046b28ea33d1e88d1b4925752d429232464faad52d511f45d2d6a9965294647d174b50a54c147f89f4c94645cff214b6a7ea8c7c8ccb5aa61ad49d)) (k 8 14 0x1b68d1b49d47409d4ca9acf4f8cf49d170da4693a99959a14d4db8ec6c958579fecf1b53325096a3e8bcad1d25c8ba7e36c30418da96a5725474968db8ec6d9e8528c3ea32a6ada5b51a9688fa9a7d15e6d15e47d1b3fda9a6a348b8db5d0fa3fd17d4db446ada92cb53e27c4f9f44d2344fa4b2d3a89f49cb68fb1f56d4f0fb2513f13c6857a7685a4e49e3f4d22e8fdf445a2e5395e45caf51db4a8cb656d5)))))))))
  · exact (br 117
(k 6 14 0x1258ed953152444cbf92d7447e3b551265bad74d16e60a4b455648fcd4255352656e57966619762558230cbb5aa7447d1b2dcbf2ed6330d6a27d6334cbb4ec545b9622ed8e8f92d31d82a5)
(br 129
(br 115 (k 0 0 0x0) (br 106 (k 8 16 0x2822567a3e81853d65abcb315e99a4e8baed1b210af28cbb3c90abd284a512134c8f5994a5592b35c4f9af4545d6e45c4fa8caf5357a0d6b5a668bc84a2a6a7944c895da742438d5d4851951a2157ab69bd6c45da748fe342648d275af759e8c6aeb3d5b43e86a4aa766a2652108335e4341a6b044f8bd2dcaf6b9764589f1fe57aed2b33d3210e5b9665e97657b5d1f27aa9cde671527e6b93f47d3799a4e4f4c1484bd0b24ba8ca18bcb425d6e48505579562f54d234b4a427d25a3e97aa6966aa20d0544ca6a0a909f46514396a6a82a9a59a3840d348ba6f2d2f4a6a5a5e9943c97a9b2924eacc23d1589a0a5348d2f6422c936484bd3c9f43caea534bd5d62682a853e485454b51f2dc50abc96a8b3f1665bbfd3728a96c9e5614a4eadc7f9669f25d76b5) (br 130 (k 6 12 0x58b3cd74dc4e85797663a7542284fa4a8a3a3acf2ecdb4dcc75a8c752adc16a8acdd214ec4868f4147d8e28f351475aa832b678cf69c6c9ba425291f33e2acb) (br 142 (k 7 13 0xc72152d19d03a1ae145942aaac11455b863a860e5148528d7a4cd6b45e5a14b50d3faea67352144d60a74608c14e9329514745d27838aea4f076797a5d889a9707638b12eac090a4c97a95a1867add43214bb6d81f60e26a4ca5686cf2f5461073aacb55534b0ac64ead6a6a865994e7d13558529aaad6556ea4d555525b119f99a1927a6a5582b5) (k 8 17 0x1070a32653ecf0fb8d09fae9642659ea19d450ebaa6d556314d5159f2b16edb06511e9b95e8fa0e8e55c41d754daa96995b04b6a9a28aaed3543a3a3e08f55d1f3ed1d556095583b1c639fe69946bb14363ad625690d3575679a651d554aca3aaa95d0d8227cc12ed17518a39474fb1c6daecd31454ee8e93b3e372d0998ea6d20eaba86aad758d608b892a3ad9460a9b5590853b1ca309fa6f174cd22cba288bd1d3f4cd1f1fcb729c4596a6594e99d0c28d6aaed3447d6ab591665c6e5abd1826d99632cdb121aa976c17f85b6aa5d899ade56c11765eb2e3e16eb512b5ba744fd3d4a91a4eb04106b5aa93aff6785b996338b732d0660cdd8e0a7134654cd3a4dca755d4ac10d355d4a508a74f47d5eaddaf15)))))
(br 105
(br 138 (k 8 16 0x972ee4f92b27d2344d4f2f12b13d5e997134b65e91adc1972f494b70a5274bd97c2d3e16b2f17b8d8da46c722695913306aa8db3c60a4627723928c185b5c4ec97dfe36999614bcb8d36262965fa5f1b16f230a75ae9b13958609430b6bac73725e67a76a98bd35e47272ce4b8a99167d2858b59c89a77554182d4d52f4cf6725e89a1c5a956579665e996d495db8cdc65adc974f8854b4c12849d16e50acebd16eb55d849a953b16ebd2854110a60c95aeff10a18e7d1b56d4b54a4492b534bb1b49f4c92a46d3a1367d254892757a25663cbd1b2ed42e7) (br 144 (br 115 (k 5 7 0x2bab6aaa5d1c4aeab23cc948d8e64b95d93976c1) (br 130 (k 5 9 0x2741f6daa6aba174b25dad4cb29a5d8ba4e96ad5) (k 8 19 0x22a447915449cbb489d465041cda96d2d8105abed75270f24f928aa3aaaa7d28aaa822d740108a3a8352d15e2525a490f43ea866d92a242e97a0bd4ee9693c9440d7458d34fa1f54d2bac10d4410209f5824d9684dc947d174af0752464a2e83a9cd4b60cb4b2b50faa681e96b255ea54a289a4492a4b47d2f49549d6a9d25c145a592e93cf52a368369023e9869a1265dcf46d5349eced8249c250f47d2caa69b4bb5e83a9e4695154d5e4611656a29d3314b3a89a206cab52f65a1065d93f3d0d74d4b44fa5641a545d96a4d1069a9f53ad5))) (br 150 (k 8 19 0x614f5651768909a308ea3282d135129112f8b82feca3ea4448a2448cf64a113251969a2447d534aa52d670b212a8c25f25614e2750cb2925e48a250abd146998169646d134654891b4942ca457ab126e978aeb5d558ba6695a4e595fe8d892bfcb731d2b49d1b0a392aae97c5d335eb0432cb78ba66a6a8499a2e9d25e6385bd1e6e5d82fcbd2550d3b02a55cddfe51d9558cbb93a5613b97a3c4de4aaba9a50a8c95b051b8585dadc97b0428cbfaab1659c962eb50ff33e5e9589bbfd2b49c5fc2c655a94e112a3142bf4f45d93f2f8b93d0d232ad48992937044d54355195558d3b97a7b174ad4b99b542d49d97c74429566854a4e94ee7) (k 8 17 0x28d0a99aeb1d4d50539c2be3a5e93733c92a6b0745c8ea86ba476ea15b52cab2ee4b5d53497a9b693564eb51073fa2e41cbe73891b9cae9aa5ea3a852ee5e39d076783a89ab2af42ad7a5ad757516a5ec754d17b3d35497a26e7939074bccf1aa9ec9ccba5b043556150c7f33e2e45caea0a9ed544e9255ed1cd733e0e73892cf48ba4aa6a0f1d17695b54e793a17451058b882c5e5e738c123ab58989135e0e958a2c1d4d0479625fad6baba975a2c9492cf4d54ace793a173f17a0bb4eb54e72f4307472eeba167474acbb5e9ce6ac968a1472ee6b4d1776d2f4534fa4e977050a697b4ba3a5642a4e5dd142e97a10b472f4fa1f66a496e251d425dd74b8a0e93977755a8e732c5e9ce752565917e97a0c5e9ce912ed831b))))
(br 99
(br 138
(br 107 (k 5 12 0x6522d331bca72fd4a5997ac108552897a94a72cd8214aa6b062693c94a3) (br 93 (k 6 12 0x5ec6c5ea7a4eada282a52f4b58dcbc56e76a98a11429d294cb2f67e09d2dd425297b2fb388730eaf1310e619b62832f4ecc336e3691c9c418e2b69971f23ee7) (br 170 (k 6 15 0x2465ea52f42665eb5048cfcb75297a2dd6a296ea60c4c44d6a5e99ccf20c46a7a3e97a41a0b2315941a76658c3b6c7ce7) (br 65 (k 5 14 0x28c5bad4619169696a46aea42a849923e5a93250a269f16a4cc14e70e727d1e429464ca74c1) (k 8 19 0x19d535425797ebd39c2dd429d04d9991653a947396e1ce8f2cd4b252644e88f3e942b50a130c992d6365793a998b52f45ea664c96b1b9799e41499274b517ea19f92517f2f33d3714d52d678d93b9b8988f264296dab732e3e47d3373a7c4f8fa96a7a2fd7a4c829d1e65946915091b27c4fa3c995a96430d0b4bce747d235e885828a14e93223c9913f252dd6a670e71ce97a7cb75ea0a4c92525e8d94289a3e9f5ae34c1)))))
(br 144 (br 115 (k 5 11 0x23f2d24a8d15d8da767d16e2e8922aaf48da5e5ba7424c972dcafa3a76598ce65aaac1) (br 130 (k 5 7 0x24cb28d1945750a7d093b295e5969a0ef25176dab50ae9f48da0e4d29a655894e9d) (k 7 19 0x60d5545057a5e712444d225061e8925f842a24514450b48d174e20e8523eac44d13e65094f220c6523583250b7306ba12a8a2aaaa1f48d32cf40ef25081b2d74fa165a14689d95eb2c969a1224f9f57a2964b9771b28e9b962575825ba5f1725e8d9830b96ad43047d5343292e5dcb56a9d))) (k 8 18 0x175aea74650b73063b452942baa2af51d60c9416945a7747475825da8ae733a5a55d3e86da5f4d3283091358d744d6346523b75928a6994bf4968ab50a14293330dce1225da84a4b9d3a5285d93e9d2966a5e82b226d7523472ed6d0bb47963a1af4e792892a9a5919427cbb16c85ab9410911e4fa36c96caa495e50d744e8c69b7250b136e4b4d2c94d32d1569252aeaf4368ba4e8bcd345d274ca2c75d3ecd56a28f5d23458af4a5097a3a3e49522e713b3560c6c2c4c1928a4a7b2f2dc35d4a5a9cf258b83056b952955739e3e16521d86854cc99d146094723494d750a27d2e32f6351e4e2b74d136855dad45f8a127cbb5aa945d9655a8bb17e3ea6eb558947295820b1a3e2d434dd7b252660fab16d6ba618da4e89d60b9e372d)))
(br 142
(k 0 0 0x0)
(br 96 (br 141 (k 8 19 0x3e8cab52148d2549d25ad510792a5a97a3ebd15e4eb9c2f2b3c9d5e4787d5e48f979354563e4541f56b2d4943ea3ed55f9253551f8386b23d1f738578b37925f8b59c73a3c96a2a73c7f6e17f2d3172526e8fc54a3a3ee7d48bccbc57c7c8f1aa92afd071163b8c6e7cd8af23c5ea2b1f2fca3a3ee741f1a0fabf23d2f47d0711e8fb9efe8325a12558925b2cb425ccf969f433d7f969956a4a93a16f255e89baae5ba16bf15e5bcbd1f8a93b125589325792e4e96e65d1dce9118649d6b499b62d52d2cc5ea0c8aa5b1f5b86ac7e7e0af41966b79b8a6ab2b5c5535978b54b45bb55154bd7e11549e9a3ea5ab52349d12ad567925132af4ccc332dcf2b0da4691f30cb75e93a20d672fdcebb) (br 147 (k 7 13 0x16351daa83cf46ad355d19d6657d5053d5341d50aeab7a1ed94bc9629eaca26d757b2515d92a9a4ead4aeacaba9455764a97b9c255fe899ce29cb32fce723d7644ce729c5397e73aeefe4ccc34dca717b131871f276e76b8abd3430e9a96c7ce75165715) (br 150 (k 7 13 0x7513426a4b8d4f48d0cac6a7a5898d4f51a3eaf46a8fa9d092ace9bd1dfe27e99d1e2e8f9062db1f45eaa52e56b526e9d9558ba568fb9c19759556666196a23ea1a2ca72b325122b57f91f4cdce4cce795ab615ed74ae1715) (br 153 (k 6 11 0x9508d4f5136ad555d2d45acd45e96a95c945da4695a268fb9c9b99e6593d6749d0ab30d5e2556ebd8f91f738af47ce72d69da966db5c9796e32e3e73aee4715) (br 159 (k 7 16 0x14b2ee7aa6b549d88d2ad7b254d49d135b6a9ab517ab6a3ee71fe8f8ff2fd3d4ec9d9965e95f2f17e5bc8ce71971faa91f17a2dcbd91a3e73d571a0b78f9cf551cf2f4dc554b75fa6e67c4efe14657a5cbf39c9d97b1347dae4f4a52148f9328d23ebd274e75d94d4ed5925e6b97f2339c32e9ab6ac25b4cbaac7e564ae1715) (k 8 18 0x1734ecbd32ce725c23f3d535254d4852d6de4b9ceaf09ad8e3e679ae9ba56918917f9ce12289a6e6b90673d8d0b4ad463fce742d2bbdc547393a5a8e742caf48e2b5d0535fe97c953d5e93a7385eced354bd434ad2347ce78aaeca693a5345dcf5aa10b255754d4f57a2ecaf25dce47c6bc2cff39c4ed434ddfe2748d39dae95a169aa8c7f9ce8591f2148d2bc9d39dae50d1f4f6aa971ae5797e8f9fe73aee2b5706b9773d6a861b56aaaea6a5345da56bd929355a92f13b6196aa0c7d371af0b1ae5f99667c4caa9ae2f576ff8ad2c5d98d4f41d68eaaa56950ba596a8a3a869da6e959fe8b8ca5daf64a5aa6a48d2b738275766b93ba5a86ff33ce74dd2b1ae95c2e2b45)))))) (br 138 (k 8 16 0x5ba4e539fe23ecb5f8a36ba94e730c29d6e27f23929ce2dca747ce765986bd11399946459864ca7492a824594e25d272fc4392ecb214a74c88929c855e88b264a7049b88f2894eb54539660b2992dd7e0a15cd464bbfd1f26e4dd7e9f89bc6d3325d7f8f8bf4de26204977fa7c5f91b9ba4e8fcac968a727cbf47cb2bb6a8b1a5aa1c6d2308da47574ee7eae9375ea5abf0d52653e4b89f9b89f5fd554ac8da66832ed6f1f29a92ac629a96ade565dc9d864948d9fe92adc32a6425c51cde3685a269f1371373bd5ca14b6368592720c4f22e3f2b1fe99a569796e4bc7989a3f5567ad41972d12565afcd7529ce4e8c35e87911a268da2a8852ca6442af49d6a82665e7fa4e8f895284918d84893a9520d6ecf042c6e9a47d1e0938fd356e23c994ea5ac32f4a683cb62bd4b54d2c8a14fb556aaf) (k 6 13 0x6a91eb509d5acd55d0d532cdb8fcb49720aae97aaf5152516a5793a5e9666ac9c225aa508db5aafc528bd6197ee7))))))))
  · exact (br 117
(k 6 12 0x2447520c8db049f1754bd371354b455056788ea76cf2bd7eb516e4692ea517e93a2e91a5e57a7ad9)
(br 105
(br 115 (k 5 11 0x25d824697a159a5c6e564fc542d64225f2b8ac4d1d50d05) (br 94 (br 141 (k 5 13 0x45c8b96e57a4e15ea391a8e9228749cb783acc93a0e5b9f448e0e8f09f8b9fa9f91e9396f43) (k 8 18 0x27e1854b4e6669094b93c1d1524f1342c4ce0e85a428a86720d6e9ba4eff22a90c5c514b583a2658494c1d1d1af137e8b713d56646d727d2b42d130f260981564c25ac5e2a244b54564e52d3790889983334fc4a5fb4b51521106958af185af1549c539f05ac9e722969cc1d13475fa24e9ba96792243c9848bd548ba3435a72b58a885d2e4214b555293cc55451713cbf5210ca4a4653088228962b514e244e60e272bfac697c1e4e41dfe4dc9cc9e168aa3a49d1d2462f7316a6096e7fa268e87342d0726e5aa833949c89d2e429182bd0e5bc1c83bfd274766617e5ba0f551ac8f252d750dfb4710b06737a2c7f24566498fa47899acd27484fd4548544c8f08f89a4285aacb112324c7b8390a9b6b92f10e6a91f0b20f233f5155790b44cb15f84852759b5c852c4b528cbf8b842a7e909ab174cd3ed9)) (br 142 (k 6 12 0x17e9799e57a76fd49c9b93f46e0e99a5e959075164e91a268bad48da1299a2624d334ad1325d2f4ed237e996c1) (br 126 (k 7 18 0x10ab0d55910a467a5eb0c144b8c28d2cc148a5e3c6b2fa610d7632facca930b0d6252cf1a1c897a7f492bef25653921435abd3b585624ad39948a72de2ab509346d4b25eae24e929d8bf29c9728c8f3fd96c105bbfd07658659636f564bf578a741cd72bcb12ad26a511b44d7e11ec12bc9cac6b3838a52648f26c934ac9f28cab2bca72fd13215aed9) (br 158 (k 6 10 0xcb2bc9cb649f22a50cb31f4f2365331966cc56fa32d1a1af15a0a9422f8d908bee35439c8792368ad50d99ca1305) (k 8 19 0x4acd92428aa3c8aa127fd0cd70659b37d0842d114756089d88a795490945483a4cd912b4985850a3bd9672c0939ab9b37d5a854c85331615a953394260a3646c8a3c88d9bec546d4254a0c2b29226ca737d6a927157364411c6fb394275a2fac12a420af24e58155cd9bead4b6a130517d8aa12a50d9beb573a0cb366fac12a484a6a454d9bead48aa361139ca4e65962d9bea949c8d9beb571a7d0b52acbf2c5262d4d5304b13b8b5354d213eb30b2598ea8f35d5e10784a7e99a4eb529505486ae242b6b54b129454c54c165861a49094fd0546d270d7498ee3495e65c575a49cbcae2aac8430ad505ce849b02b5295151075a962529aaaf1aacb182a29ab49bea346b9b24f87d11ea1967472428ad5485a272b212899fe9f2f2a4a456a09f246ab0915520b2238acb21365aa1af2120f1b12f90c2d0944e0b4d))))))
(br 108 (k 8 18 0x296af35d1b45c8a8a728cfd5b54d0d7529b6519f58210735dfac1355664f830bf56215e53c8d1765a5c46d821e5555789317449d3742d2697bf5465388da268ad040fc532647b7ea7a6510b455faa6d55524f96249c8dabcb127ca72722448f1f4f21eaaaa35e90b5b5a522e89af54d4f46d6aafc57a4e4b8bd8591525ca735e463f53d536120d79f94e8b4cccb28c9789aaca38c312eb183a5e8b9ae1b45d45d3d1f5aa25ca752d3735d17599574fc7ea7b2342d172468595f3922f212868fa7e8ba731b5fc144b95e4fa5606727d1e23685a7c7b24d467d5f84e4bf55483be9f58214793a3ebf24f07106aaa564bb04a7a68c30794788383abd1726e9195eaa92783a9c1a4835196247afc45d469995e9f5ead4e7) (br 126 (br 96 (k 7 14 0x47cff55457b5c94c7425341a3ae2afa6e20e83aa8a73fe562f5222e2b1635298ead483a3e5b90720f474fd3729d2f3a8aba2aaf52d1b418972d471489618e897abe56122972d52b7fc8c57885abd4b296a323ea5c9e8e22aaf49ca32a88fabd4b28ea5a3b2728ee61dcaf216cb4b857c9d371967d2cca3922b8c7e36bf) (k 8 19 0x2aa479270511b232dcdb0752460ac311ebf11e08f4ad4346e7ebf1564996f1f15e55c1cff6587d4ad4346caf05f9d52e55a0a2ad0548c7c41a368295648c1d276184b9229cc1442cff65891555398fafc28ebf2bcce8d08b48aad9e13f19cb78f95ebf6baa40ea41956c335c5fb3d52990cf3fcab659665ba8c20f1b13927e3e478b2af2445793e9722c5fa0ea3659666ba942fd8651af457975216cc8b330e3490885489526048f93fa4df48e994c257de42153b2beaa1dcafaca72b0ac4a5a6e41d39a0ca447d0b44e72565292ab714e5414891f4f941d691b15679364ac9f715354144b96e2451d93de44d52b476aaac8599cac2b120e8eca48f92e5ba4f156192741d7ab5)) (br 132 (k 7 13 0x7d5554d23465c1415305644da1b51a3eb551d15eb12948294a8ea8c3e8da2fd9d46955c6a7a5288ab3a8d1b4a591a3ac11654d4aa9234d10695a34aa94558b1a94c758217e93a0e3693f4d09751e3e9ba568da0e4dd0793c7586b5) (br 130 (k 0 0 0x0) (br 141 (k 6 13 0x4badc9f39cfac30913eb3cb18abd2d37959cf4d23473af42737d484fa4ae9a41d175e91a8e8bd5351d25c8d9b8419223a9f43aa354d4757e1f4bd2351d91857cad47475cec1) (k 8 17 0x5791623cb748a564f92b3685bccca31268f9cf3f22cfa20c9f1ec8f46b3c58c792dcfa27c972dd374ad0b39e9ac326e8b8f673af44acd78aa168391550485cdce717b2317d5362a9e91a97ab848cbf39cff57af71525e8a283155145048d8aa7aaaa8a9723e95a2e83cdec648c234bd12e45b5d638ac7c4557e919cf1341e9616b1744c1ce7d4f4579468d2f5ae282a69f4bd4f52248ce795c55079f82fabf504a5c8c24efab58a9f48acf42e635986b58aaf67205ea45398aad54b39d2b0b7419ce3eb3ac6a7a15e4bb5c8346c8c2f48d8a9cf1341e66c118623cb72fd225e8596829b8bd2352b8aad447caf2353d8aafc958a697b156ba8ee760c9d1d))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, false), (102, false), (90, false), (138, false), (114, false), (108, false), (111, false), (129, false), (105, false), (135, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 91 = 1 := hmem (91, 1) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, true), (86, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 87 = 0 := hmem (87, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, true), (86, false), (92, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, true), (86, false), (92, false), (140, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, false), (104, false), (134, false), (98, false), (113, true), (86, false), (92, false), (140, false), (146, true), (74, true)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 75 = 0 := hmem (75, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1.main
