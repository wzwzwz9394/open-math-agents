import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2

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
    ClosedState 113 238 (0x450000000000000000000000000000, 0x20000000000000000000000000000000) ∧
    ClosedState 113 238 (0x8000410000000000000000000000000000, 0x20140000000000000000000000000000) ∧
    ClosedState 113 238 (0x94000000000000000000000000000, 0x20700000000000000000000000000000) ∧
    ClosedState 113 238 (0x34000000000000000000000000000, 0x20780000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 85
(br 141 (k 8 19 0x2cd310a159c653d09946542132a159850acd520e6b3568a141c98c0d924c4b32b56acf2e40828c94acf50a4a4195a5caec83a06df17250af4b12522ce628793b2f4b3929214a5232d50f5691543d72c111e8895a4c9825c90f4456e3b91a93913465374459ed914528d42569522853b37cad26572489625a966246284f62e9b511222df214ad2262b6a65722a88dd57a23313505234559ed71662cd1928d122ccfa4952a16707988c141ca32ee7ac7103096c29c93d53d2b4e54143e5a89913146419665b91e4f6272d98859c1d1343e4a44e424dd4b49d23474a7ab2c4cb5454e423d133144e22c5) (br 129 (k 7 18 0x4dd2b32652df4c52d0c1284b72ecb516a4eb0c5353f44a72c5366624de5218a5296b3196c440ef312b5495557f53d6b88c9c52d82479314fcb549e224c94696c4c5ba266797a93c1c96a22a7c2c4b5419c8b348c89255314f4b9246c526e0e2626193723366220975c9124192ac96fc745c97a4c8b9224a32458315) (br 137 (k 8 16 0x129042dad614a45d1f898a2a85ab8a92c4bb2fcd933cc52989125cbb1865d97e6c98a67a14f62fcc32c4bd112c55184bb5ca333cbb3151e3150f4cc94aaa9a3652b49cb0cfd3b929259e81e5b2a4a77259a8a5a4725989573652590a2ac113149d7e2a73f4a49b4ed31918a12636924498b64b50c198d5e960cf91cfd1d494a9a9329187318c84c96b194c4a12aac596c444c53d4d51d4557e8c842982bf4ad276491d49d254654b4559f07) (br 133 (k 7 18 0x5998e6c8b3628c55195b3926e4e6328a93791a76187193165a90c445091d56d234ac42cb505485925a95a5897624719445155e9234fc6d45586df13b4e50548d2b649725e90e4ad5962c1c9c9231ec97455ae599be5d86f947231b451c54b36187b28c3da0e51af58e11e51af5b32515115ab398a1348d59d2d419293b4de1e958a4c94af3664628aa8c94b1aaf3b4fd39486225ca0a4962ac1) (br 157 (k 7 16 0x1316f95a608c3a6c8d2729215a2b582c366c183252b5494c4c5619ec96976d39beabd4e6e0df61dac59d27c78df6fcae59cde7b9196f1107b919be5d96f1d182a6a5a95851d871191c3ca0a1e496469e892c8e729a92398aa652846c8d3149e0a4747b2f62307) (br 97 (k 6 11 0x12d2bcc1061224c5a49454b64a98c451d0ad2d6229297319089929728cc549292a62946569825caab0f) (k 8 20 0x30482a6f1550482a8319474a3aae9b8a4d063a989378aa0b0712624a609528aa8c46a4ed630507a9c3c1425695c579ec8d2c4b535dbe6089cc9531838af284cf4946798f496063a19267a73078c88f2649697adf3062a17e6398b2517a57b0507878628d935cb5304c5c4a348a8c1365192b4d7314b52b8d7d198e314d935cc110abd31cf753099629b2146c52449d364a96784cb149d6396b1d88c8c55e2a8386bd4e1e1425ec1c364afac6a2b174954456ca64a82c3c6398a304d92d4c531d1a4c4ad466a7110cf9298288c56474b1be60863a35534762223aa9c44bd24e0e284b94651d8aacc2e62aa0925506328ea7abb)))))))
(br 93
(br 140 (k 7 15 0x54d470eecf24c58e5e5bc149899e5e94b1711131ccd325661639ca5ed12f4c937ccd9f8a3494df8a8ad52c2c28d422a757689be5e83cb03576695728dae639314e53788a7a19a64acc9758d4f1ae6f9a3692ae5198f1585c6cc311585a2e5989fcc51d4b496ca62223d2992867cd54f4f63713) (k 8 17 0x67cdd42274934b8c526cad5a89b9ec9331d7f3b0792a4a2cdd424c4bd5ac6c205452e65a157a99472d2d55f8da96a184e662ad94b2d52e5717504505575a454ad34b4dd424b89311b2d4dd21959871505ccc53d8ba6e939494c6422e4306629cc5d275054913768a6321958ad49d152e53d61c14a9897969174ac9bc552547492d054215a60cad174860a25d3f2cca52f4c730d6a23b3f23a97a4282accc164c2c3158d514a32d65a28e4f98261cdca7a625a97a679872d8889bb44c33060a3051b4461613168c148da829b97a2659aa12e62a314b52e56d4c52b064c6d29988faa49729cd053d8ec0c22e8f223530da5190690c6cb94a45a5218da4a9718667a3688ad65a040a4dbe608ca56d4c3e95a2b54a5499a969a3292e57e4eccf05c96c4c9b4b596a5290b7d473059313))
(br 97
(br 91 (k 6 12 0x2e6771f0c782a5b1145525474bf14d3da96929258a9830f464908c14661e8eccc94a3a1731f4ed118296b03) (br 96 (k 6 14 0x56962911629b152448a4c95350a232ad3294855b0f27a792e5311294850f56a628d08d19561568a326e62639034ed7305105568f25cad44c54e4693e5a952c9) (br 111 (k 7 15 0x27d154ec8a95a2d6c2812228ea32818bd8acdc2d4c985832d2561246aca7293d553d4c60a88d14448c94a8bd2d5378c9232cc8956a741464dafc8d4c626a0a5a8e9138ca2a819932911d42d195a89b4557e27d92b9) (k 8 16 0x58937234cd1d4653b42c949631313a579292524693ad110a469032524ab0a524ea55521128cafc795e853a158a5a8a4ad45ab14d138c453d2e422c7f245210ca495028d88a324f5354852554d19234b9899118193b0e632cdd6115948d149cb0ab0ab28c92333c894fcde464a9225069d246b982890a52b4aab4d4146523488a0a9aa42899212e6864a64b230873791b3f8789392950d37516471121f2124690c15192523faa654973135f8889a53d4d55916521464a92e56aad2225e892c2c7b5ac9b878ad09b37ae473162c7828732c4c71a29d4689fa66a1ca499ab75351443e869c936b92ee5cabe99a8e9f9cd7e2a56aa3))))
(br 129 (k 8 17 0x8895ac52f4cd3245698a5cb0445497414b5608ad4b4b52e4a15e88da65073059227b1b305076684ccb4c948c7b62acc629b2499a2a329c294a918f6948768a84b99697a6c8c55a9826691b14c958d18fca5070ca29ae620e0e95c759223ed1334c14ed1182adc50a7a4a89359915475625b85b96651cb5234dc9196b1d6295a48cb32d5375c97a15b0548d821528b25445a16a720ab724d92df123325051315b5238d93aa14f5662364793aa123ac922b055b84c96ea124c10e8f2054241a8c3893247acd3d2556a11e51ad45a91a64acd8a609234a47b4d491c155acf) (br 89 (br 133 (k 7 20 0x15ac1222c535c9333426e47a372545521505826b9722f58a66a5c4699b2d1726b9326691b19246b2a22969b28c99a499ae8312f8c921629726b9b25e98254ad4172652d58e5698266c1441d251c59a519b2a11194152153e5ea1a264f54562d774752153e364bd235551d5055117b3d0998cce450a5f0583982c9) (k 8 19 0x60a5c4f9ae929828d2840f651c64692a49950b3c2d48d968978c88a952cf2f543113246496a2d6afd2d4f54e329bc1ca498a297392975118e47d264a495499885cd2c6cc6e322d420d0e2346526cf65a932c135c5790e3db14bd33c15e9b254ad2a4a53d97a4999ebf19ea18889b1ac8b1924b59a609ec6b96b3d896358c1a58c14d98c50a2296b3c35cf65c9164da4e0a1365fc94892848f97b192e51d8ac8c17245d1d3518f2f8c93717ab9ac698c66468d883932569bf4924ca15cc24e0e5195a5b9bf194bd2d2631f4860a94a3b33096a5c8322a88a5b4b2fd3e1425fa7cf61724ed2d6b24c4b5194fc6c9b22ebe4388d2660cda5a873547636a12d4284d92d4a98db24bf678bf3248b21e8e52c6b33c324f64da3c8b12e4b51a64ca49d19249ae64713)) (br 133 (k 8 18 0x294b520a4e5155c97a5aa4c24d32629825e9cc7b09383a4a31cb916a934c8c5364bd5688d324933d8c941982af25c6691e5a97223c6b2e582688b92f488982b563a6c4551d83a225693260a7c609725e83cc3c8a96257983050e69c90a8aa5a82a328d6392e5aa8c4d8455114660e92a4c8291aa326d8ea708f11a50d155e8d93a5494a5696232572668b52b526285412d4b9519824db7c37d725698a5aa269982752ebd20ac72e5264182bf2358d2ebd2d48334536d7) (k 8 17 0x5798e6fa2e3599f5b1be6b8578e6bf304d74091556d8e4ea52204c7276d67b10a8a9525f8c7679be8b18e14263579ae67a6c20e7b0dd171ace6258734e68a94972305074750546515639156790f4651d455ae6fcac5e84461e5aa3363107732e65e9b2609cc87a0f335b8504b92f4d9508c52e4bd31cc187896aae88b44bd366325aadd462dcc131c31e5a142b78c96aa31368b6791143dae6f85096ab71424b92a8797a27279235156396aa30975b95a5ab3cdf325271b04795ab53359e33d46538d717aa36f84b50f5eea73b15a2b54a4fca44ee52a9dad2b08baf7533dad612667d4e5625b434cd2b1ce52a3146a5ae57e1024ea8d674cd2b4ed1b52d061465cafc51a76d745828d1150a622c98228c3eb06525cafcb12742e57e60b7d3713)))))))
  · exact (br 129
(br 91
(br 157 (k 7 17 0xa4c154120b394444a87930eb230d4137cc166ca4364a9334c137cabd4cab9be692af4130e5282a871315abca864a9114e452a8b43689135949b916b130d8a2934d283436acc386c845654b44cc394ccc554c534626809013459a9c8d182a432d2866f8d1554839126cd0eea2d56150cdf898c5669574e5112d4975a6431d) (br 169 (k 7 16 0x254436b241d462a52a254c53459b291599bce426adf535575254b51e52a1a7f1313fad8cd52d454feaa52e26297299ba869ca3e156a5ae460c366b151494d4df89a3ea1a7e99a731d0950f264b36530114b1e6531114356546284b9554c53462613647a24c53459b2d) (br 163 (k 7 18 0x1a283a0cc32c2aaa26838a1adea2a1a7920cc92d6d64854bcda5a8b20e41e965b09b92d7741dec18a6895e64ca457ce52d458b75b2ca58a3a297354dd394b533cd868a0f4b25a99a7283e6f662428fd8c4a6b7134cc9ca27ab14a8a98283d2cc62c4cd28d2144c8ab5ebbd2d869b0c1899864d91d538c3324a5508c344d8a6895abb24289a964852db289fc7d13297294852da0a3aab) (br 187 (k 8 15 0x17b292536822c5219cd6d6b58c4b5215156b2ab63a691583880d65059ca232b26aa2a829c88aaaa52a758758cc195d5c506b641e564a52b546af13135535398f9764e515958cad365a152951614a9a262b36524ac9525b05889114e64337126c19298f88b28f1655c49d353955858aea66c7dabb58af44d773f222316728392948460ac683caede4453941f562192bc193904728d0d284f7294dca0a6e9ca4286a6eb74b) (br 181 (k 7 14 0x14d4d4aa9a262c31e9a60b0d6382cac99c4c9a98ecba731f0b995a729ac048993f65d578fc3431c61c3545a0a729ac8490a964ad4b89a8a22ca324cbb34855e83132969fe7caf3d8a5c4d9f2bd3e5353f41cc12aa62a02792965da85872909cc568683a7f1d) (k 8 20 0x50a3eaacccc558e5644d0d36d34a5aaf152af3f30453541455374fd6344657071398fa0e9f860b0c39e2d1309c66a262b289ac693c1c1c94b0699cfe56bd89710d3f41c9fb0ca3043dbb2e83a0e96133cfadeb9b56c3b36cba0e8b0ed834ac47f1647c461b8e65b2668995e93ad8ab929a59a743c7d2b14d64d39cdcccc9a0ec325683a4d3614a60cac514c7a6a733350d7617b49886305855363e5d92d25a95c4c68a57212bd04869454364244ca352d219a91490c75575f))))))
(br 111 (br 85 (k 7 18 0x8390e9510eb3aae9b8431e60ea1035a1d424da7421d055092a8692b4b602c912a82a7290922ad2c4b50b128e2a918b583992b91728699256af4a520c255722555a909625a92b2b4b15eb6452d054861a03f212c5055688ad650d25288a874b5cb0451d5f4d8871e5612c5124a52b21cb14b6025191d26f0d4052ac7) (k 8 18 0x10b48cbd2b48695ac113ec525c1ec9f44c955c96227d922169f62a2c29e8993ea7629625a9b25e89da16a766a4c3daa60e29a9e48d1ac9509631aee3d913a9a16c12c460ad460b2458982cd4f9269da6c63d773da1a3184b18c99a570b63d772175f4388ea544751f485625e94e52b1494c050d4985a94f2324d06c70794b5524e9425696210ec727ca15c96a216c55e92d2759aa3137405424a8a362a1a5fca325a45da46390faf26e95a5ba113631e7685e4c45a5aa6e15124dcc7bb8a310e9b23cb93d94f2169da974765c254ad43ddc5cb1e4619b3b1755553a54a8a66ca5391164d91328ccd94cd4b3c442a4cd94a23012524aa470d838bd2d42d5429cd844e96a4f9424a8b5519624cd5789ae50d8a821e5290ab48aa6a5aae582c3)) (br 99 (br 131 (k 7 16 0xa7c9d334a493d6c4b16d9b26c2cea4d4d830af4f939274768660cb19ba9695aac6f04daae6aa5a5694d7c9c9b25a9292caa0c36b20c55252655c753723b354e5334ad623459aa5cec948aab5e869ec7123d2a4cece24f1d405334552b5892b2ad460f2d14550166b0c2d4d928eea4cca32aece4e511a5941524a2a931d4d5394052b588954d4c54059b23) (k 8 16 0x96a028ea4295c2d471274d6d23450d4d62aab0a7a56c321d465ac6729295a8e4637420da26e972a38a842e5aa34b8d125501374a4a9e416aab3a86a33d8d13149720a90a5add4550a2569326cbb1ba4ba8d1f3912145616a9949404b9b148f9cd3563083339462e4809226c9725a9aef224f4f25293d248588f37b383da54b593223d650552d7f2164acd6a3aa890ab251a0b4922b2b2a6a394743cdd1e49c8ad648aa9a4edbb2152e8627691a4c5dc2c42aa29c8da9696aab62c44484b142aca9a8a4a56a721caf2d495a8685a8c358fa47a6cc7aee2babe37a8e43a0dba0c661a6c91d6c56d4f49e46bb9ecb0cecab276619576b50e1a23ca710e103054a6c2a5a6c10ec36e8f68592ea350d7207e5b5834ad46ab42d8ac1)) (br 97 (br 131 (k 8 17 0x2749c992b5045a1caf30652abaa6a7857b37475bd979196b0d6ab938b9a1c60d0f8b5ec9b99d9c9ca2a1564ec750d4555e549154ad82b128a9ca664ce2a5554517315435522e583592469f94762d334d8f6123d59ad6f5595f4051148ca6a7ea0a0288e0e56a31338a93355423d5ab0973296092b49d3322ac14e9550b999a7e95c55525a89daa4a4ad63b1305d4859da56a726c9f276af2a4a33065227f290a9509a3498e92b2564d86544d856d3462acd) (k 8 15 0xb9254dd23cc52576d5856724e91a2a94d546e8f64767ea6d2491c048e92125655a8caf2d6464851d6e857c844a8ab375469d242bb0af3d86a2f91250aa4b5a693f2d48eb7489abab496a42b28b0a6e9ccb49cc149bc85ba27275195352d453a8e9bc54166c3050bb94f618aa4e82dac1371f53e6a95a728aa53575c854ce442a6aa5947292924a69b2156882a2bbb14d829294862ba72ce53a4ea316282a439320a215554569b8925244a0a64929456c37512953aee93dfc4797253dae1ac11796884e9727d285ba2e58a28b215654b4169247529b6891ce53f4a52db38a94ed1d4b529b09274551d4b529aa8c793e38a9262a9c9da46575dc28eee48583c3a1c374c5beadf27959152bc56b0490aec6095ea599c858cf93149549761ad5e60c87479ec8292a95a968aa5290d5e6e0a3aab0aba98a5ac8e0311)) (br 85 (k 7 14 0x2c3852a48350c2774386a2440932468dab90485824b20d1e839272f546c513249d46245154a60ed120e6098ac90ad44d2e5286d085c2a9e44e56b0b1490a56898a35c9f42a4b9c29492a4b9a7ac30d2725c8b0c4d2194ab582162ad12160c34a16c851ce44dd058ac44ad68992bb) (k 8 19 0x3058b5ac3f519ac7314ba3b4e1fa6c6092e64a2c19d073354b5182e4c923d1d164447723b075dd5f4da7c608c14448b4f95c057235726e95ac127c60b25161a26b41a1c6099266886b0483b4483b244d60ecd919ec4d8cd26e41c7fbb87e9b22cf650caf3b0f24194256853a8d8a5e9216699222251a42c52b4b960c2c28cad1169dc1d8a20a43ab5076499a93050d6186a3c86a6c89a42c515312e0a198f235ae4629365ce3c4798a5c947abe0c3152bab937775acbb92f5f608314b960c9c97518c131495c15213662204852da7ac295b767621a95c1567276a1c4d72c10c1366428989cb060aad276bba0a294d990c44a33d858a0a90ce4584dd5265a8aa42c123aad2b2baa3a5164311858908f251a26c512144d5a88b64c933526bb))))))
(br 97
(br 96
(br 92 (k 7 15 0x153395045b26aaaa8b291350d26aac9599ca821baaaac3352a652564a950d618284dd061b1f1358fa569c93b28d1394a2b5728a86a821d6ea1ba55ca66a5aa734915244cb526ca72a4792c2abb6ca33485a9a4621d4b54549a286aaa8c53c4c8f8fa54946db2d93582cb43c89595b552a82c8f355614ca47d234ad2d5a85aa04311649d2a62a2a5854b60b11) (br 110 (br 83 (k 6 11 0x8aa7293dac3295aa7a1ab0aec5acf6435372318eafac24449caf4af47e474b0f296a0a49d11909633b1024a55554ca31e881c78c793cac6384092ca35a68a4aec30b) (br 86 (k 6 9 0x2744fa225e95e471114ea6f4327651c7f91a862f62685a3c8990e5148f93a8e4ed2b44e52a987b2bc8f1fe6f1f09f9b902a99114252144d1e59) (k 8 20 0x2f4429112153a5aadcbb2344eac436c8b52d434496a26e0ca7921d8e86a252246abc4b4b6b389a31d5e86a8c2925e99576032a15376d90f730ca8d5796e5a869444854e96248f2e5186922aaf216c24ed15146612151236c58cee0e8f06dab290a26379134391eb72c53a4692b41d114e47905b88a25467d13a177111a45dcb45b9768535844adc912f4b11955311264a74811465eb1cfa4ed0b48c9ac4d1e4ee1a9b))) (br 86 (k 8 19 0x111222909652926a3a9093250a888a982a24534ab4dd65516429a94519595534b58888fd142da3e57cd6534914948529baaca82ea45353590a52889212a53582e749396928e4288a0a3ee44949054485ac8529d4921c88a2acaa6c845a8cb114d442a8a44e6b29a4e1411ab4db5654d6424d6525b62282de42c63e5783497b1305b2a44d8f8d25e95edb11a57a8e524ac3291adb2d45aa8e222a60b5508323489325534783791e515048d324589968a36c8d6548f963534466e1924491a8516ca4a7244af4a344556155a991b1336c47956a394c94aa8af439356d94611e899628d54ca392a864ad1328e1223f356160b6109d5143291a85a48db44d294845b9d82248f469431aa1c6fcdc92a86188d32714b2da9e3e5042aa4a0a86b5515244a123d11c9296c5119489946ab5e892c84a336d5f0d) (br 134 (k 7 13 0x3252915e589477365c8a90a6fa248f95e9dd849dc1c02a3291a85a485591e6f9528715cc72a6b78f8519bd072ad135ea769b0655050a136b128c4492932c4d7a496ca6144148942d84898f65ba6e3e57858c9d294151348676a7) (br 68 (k 8 15 0x10b2d074da9294b4cb4524e88a436525a4b46594cd42c4a3639025587d94a3e334df12d5599a46d25994a4c9478691562f58e409f43e9644297a8f0d23250a5ed9c31efe29cdf2dcc7a9a2246c7d37251924b4c94292d32909486ca4a66a4b5293a8ab42d2b28a95a2a669bea499294a3c9b94523d3785aa647d2d898c723c6b95a6e4b8525246a8290a2220e53a86ab4dc4d4f21e9464d99246b1c8108524ebd444f22f48e5fd27444de2ae0a469928f92de46489b94ae2aca42195058894646885454df47885515654d442c8442c46936d28ab2a6a4d65247d2d15654a14a71568f14e47d4c8d28e4b61) (k 7 18 0x26cbd149429025e91aab1223aadca1abcb102ba6d761439c992a4a528516c81234bd5589b5b89b5888f519c41391c64e43cad075596e5793e16e588ff1f2b2594d952831075596e2ad075186f19464a3c8111e6fa0eab31d367d018a6a90ce4811a5494a50a668a32442f26c55993073e8a4a1475334479027d2c81a896a9a4f391025583224d2529324caa7))))))
(br 145
(br 111 (k 8 20 0x5ad6312d58e3e4994b85e3c275634b6c2b995b7f12b8592699d7c42d0e418f651a6649895a77a775d5315cff4f0deaf88fade49a174312685d7c2f90635a1649d3c41d8d0e42c8f47c2e0d7432174f58c4e0d64ac7b36e3e85a1c8f8729eb78fe49a162b4a124ca5c2d336b99cb185f20c7b1fca3a5a6615e9e28c93afe5c22658a4d4f47e7653d5685a964b488d2d6357c3fdbc93296a7c2ca2c7d0e42d6b52d135bd1f1b890aad0b52ca7ac6446968fa1caf7713a55a5286895d8f2e435732f511b78444bfa2a533b4996b4eca399c1c5fd4b58d534ce925aee65ce1a8989365d33a794554e872724a4952a868a32c572c711154a5a8a8a928c94b2e47eedb658896b6d3b6691f4b45a94296b6c5ea237b1295ea9253e2296a3e4a48fddaf6ab2aa4795b0b25b3bba85ea3e88c950da590d4564347) (br 102 (k 7 13 0x18f0b1ed4b4ad4927ea916a6892a62ce4525295392a4d8a75096210e7b0c7539632b36c9b479291cc8f11e8729db728f972524891f770dec751c953b12b24a8ea03635cc82a029d1e542142b3a87494284a54e405629d23b7558e762d4524a1ba90b29515354957a5ac53cec202a13d9473351d5f07) (br 99 (k 7 12 0xd112642a5aa597b2b12b5392b49a16a3d0c9695f6114b95a874d12a4296a28a7b216965194922ab92d6ea22ab9244a92d60a274915246893a4aaa4b590c4458895956b1a9895ca8a926cc946849aa4952bcdd29257ac4bd5188aac4c9478d188c942725aa56ea5185496b49272a8a673b444af82933272935bc2baaecf07) (k 8 15 0x2347b216a727296d9c5f88f285b6b3a974712729d8a47890a55a229c8f508a1344ce344f711147a294e4149536d22244c250d0d90ab4b3a0a5892954cab9c8b59568524448a7305a2c1c8ea6a36d055567280a424869a51455924a29a4792568aae622524b9324b39626dce45095f354cc50a925cc14248b23c9925cc060eb514347cd72855a24311478689ec8f12a6dab55e1ac7112a459425ea3cb5a762d956af83a7435e22838939caf2314d2314f24b51124d7236d4b142478a68714b36e8eb399c99ae7270bf358f685a9c2ea5facf4755c1d5ea32eeb3892a245334501256229c8a1d2d2142cdb22c5f942419ec5f5690167d052c499a8f672ae0e28ca125485102a997283ab56aa9))))
(br 131
(br 87 (k 8 15 0x1122fa74652054249492a338f1259487b4098f8125292d24d61ec85344bf2b4c51d89f142499ec961949d2045b9026b2ddac5b929bd865204c7b5840dad1966d7bc7a2c588270fd475f89ba9ea1314d14e5496685690a951529cafc5f87acd9489bafd59416222fe6617e856045092a47b34ba97f398c8358862db462999c1f11cb18bf0cd262186bd5a663f2aaa4efc27028876c1a028f11cd649dde4f3b28e53926115d59176b22a17aae6a2c4bf2aea3b367628f1d24e6e6ac1358c8b2ad7b0d7eacd6dfcec27cd7830bca79385662b6b5ee6743) (br 99 (k 8 13 0x1594156b60ee69320aac99ab590b4919a42706bd13fc1ad7110bdaab16868fa4a5114ad19ac89cc6453b0626c752b5889b23c255358ca9c9aa128ee0d9a153550b9c6af2c1cae0b3b19a829394a51d414fa29c9b478539ac9323b8326d73aa9834df162c7052765eb34a4a765ed6656b3d4c306ab22c1794f6b93a7e30666c750d446769b9159a84254639af7832be9fd64cd95d0ca4ad6b992b5cd2628d7a12bb9a4cbdc1886c64aac9e7733) (br 102 (k 8 16 0x405094a4230c43f136566d9362dd2489842a9d6f95a87572ee51d33b5899dae864a4ac9e494a029d22b633073f426562df2b13b334d89f13f5344db6a10a347a26b184ea0ca326e6610d7b58d3316aa395a86bd17e5b8d26f8b749cb64ad272329aa3a9d62c4ed85452f621ca42ca9d8ea6a9395f53d279496c55549949538c953959cd4e1377b58c5b1cc7b06c8f2dc2f05b468a4ca54593a9f2e23cbf0de25673c7a9cb7c1894a0289a336925289a328da387337c2d8e662ade673b) (br 111 (k 8 19 0x1374e4aba932944515495271099ba7208f589525fa4c4289a88d1d838e8b9a4d83938db2fe533b1532e68226d2722e6a16a9aa0a84a329360e771309da14938ea26276a9a4c404934ecd78393d0caf9010734e922459464297b35292abca4b5a6f1106c899b611f4e2bb36af8bede54cbf44f569d88aa6e88a7643c1894a85494453b253ab35cac5245f9ec9fb584ed94b2a4c549465ad25364a4852f6564667733) (k 8 19 0xa14442ac9d55f3ac1839a54a726d263aa920d45d28c584adc19d54286a035514d49d1d28d6d404ad4ae144cec229aa12b50dc2a1480d145ca12282db2fc49e6b832922167305958bd2ac82b22c197b2b8084acabc1d0cdb53d454fc95a86cbce495b073b2573751e2221293ac3358982848f4dec2a0a22b920b398a89f28cb711655d0caa8b76d97e58cec116939dc4e3a2dc36f02938db9ccec575095d66a93c4e32524338d625dac5ca8e8b1729b2f493cee66b5)))))
(br 110
(br 99 (k 7 16 0x895e55952509254a4ae4bd0894e92a5e56a5c8448d6328e24aa74d12e4b5a18b92d6c2b704ad0c9b54d6e85a3c5a5534e8b494ba9a74d15e5554d89b5a9055c85d8f645a97434ad46484a34151f3907bb5af65d868a552141676554a7ac343a588aa0aaaa3e9d2f482ae44a9724dad65611eb52eca72e495a8e171103c91ea329caf5e91a2dd9325) (br 90 (k 7 15 0x8f126b9232a2a6a28d19908bb2e63aad0af8ea42518a34289b47ce410753398a12b4712548b4e8a126c9d254879b890ced1347adc349559caf2a4a320e64d92ab759ca193a51c9cd751ea64650225aa6c254945519476c212657d5d6b50c5f99c4992ab7272a8a42ad9b87f204932b5724ed5350d1f11) (br 81 (k 7 13 0x23c7f1433793e16f6895acdd0d1947c9c498b93f91ed71092e686c785ed0ebe2e50da382751d5fb582757d47a992757d47a592d1732b49616a710a4f926539366898a58adc16f33a59162850d23db6af) (k 8 18 0x4852d154a1abc8b02fdb6a190ea593eaf5e94e4d91550a144b5425889512ab132496a2aa157adc414db8a9599684a91a50c555e90c448ea0a21c9541672415135d8855d55111e94abe42ad127a1a665d847ac2949b6af88a7218a4aa2453325192b45095abb5bc2484a3223d5e23c850bb1ec8b47abe4a2b4812f4c508f50e6eb08caaf88a446b942aa94e284b4aa630d34712b44ad19a6a5b7f62499dd490aaf6b117615b856d355e2ec90a6a93c4d0b4789512d3e94e47aec3d834a6b215dab68629c36d0a4852696adc23f4356abca1a3e7247d3b52c68a9eb0d0c455b6baaca23cf20d647b6d0a11f15909434ad2782aee229d))))
(br 138
(br 111 (br 134 (k 3 4 0x4cd4336cb9) (br 146 (k 4 7 0xa32b28ca52a11465bb34ba8f2a88d28ca72b1) (k 7 20 0x14d6751f625394444ad372265f9b6bacb55747d115c8b9bc8b213585246b24cccd94a724b51f23e9ba56bca52a144888ae52b6125247d115cdb43ca520b550a045597ebd5c8a0ac2a8a22b95a4889e5394ad549aa8e5649ad7d29959294cdb64ad338594129ea0cd62719))) (k 8 18 0x4655ebd15ea12c450cdb4a53357aa48ca52c7282226c2224792a5a2126b531cbd5ca1a29c4a5425e962af08739902cd0dec792a8c6695e31ea62bd1931c6698ea9a8c6395f29929ec44972868db0a3a43134ad0b8c8791552daca52bb22c66a8c858a9d64d1a1abcc792a3c588af5e9522f4a95d99a504f619a20963255843e96b1917a3c9565fb444665a5eae547391625493a13aa946489d5d4222651a0aa12c7024dca92765a4644ecb439c7d9a20d4323cbb22d4b0f2db578116af4a91e4da0c6f6381cd52a129a9cc656a5cadc11e9d2f5a220aaccad0b5090536c6b94e4ea8d7213a54b44bd0de2d91ab917a5cc2d8e2acbb29e9bc2c586876b28e85d8cb0a174b2d65dd4c224f24697edb57847d546512b4752751ae56b11))
(br 159
(br 68 (k 7 12 0x21ac1adc8291aad2922a95a8292b1114ea597314d435693b2b5615e4aea53494662210ea1325431423c8ca889ac1e676a1a3c535b9214b64aaf0795b91988a4ac711e5f92a23d5e4ad4e548539e46f324bf5b89294e42a84bf2dd46cd) (br 54 (k 7 11 0x54d3b4ac95a27612e5492be9ab06a98b95263a85d0c639490a63297e94c34b95bd34628c5b0972a4ce447d6a615a25e58a4b51f25b29b08aecac8ed0e931116250d335785092a5babd5223c54b5c2bcdd470de2991eb75d89523d8f25) (br 40 (k 7 12 0xd710aa59762d4ab638c719ca35788554c443449551ce45795266c942b8ce22cab4cd6a2bebbb5caf5dab488a92869531262bd0c5196f334eca75791150ca31fc8895c13d423c91e298d6b70de23caea75d98323b4354c466233b4cd8e28c68add9a7b) (br 33 (k 6 11 0xdb2ad6a2ae575dab43072b51d3b52d6a5d89563c446695e63c942ba6e378575392d24d6e4ed335793b54d336392b54d3344c8f4ec5fadd9a7b) (k 8 15 0x18e439af2b54c6b97f432566da8ea9a76a589d28d7628cab638c719ca35788554c4428d5e638af28d9a54c943f84386e6b8ae8b146db07eab5a8a3ace674dd5e44c0784e1f99350caed72af470db2bcdd76ad16e9ca22a49835694d869534ec7f59c446ee3f8ad444aed70a11e5ae284d73589347adc5b9ab4ad4b4ecde54c8f2ba9d76047a856f5316e21cb7c18b7a9d0c5b94f3b1465b97f335782e623432576b52cc1ddd531a2466233b4cd8e266af2a4479a24a97eb7142a3669ec508ab0feaf2ed5a388ad2d49d09d2ba1a88aecc73351e05db1cd795aa73955c6bd0d462ecc715e51b34a99294913a55a550d2ee3f88f494ae2766f15d4e23c935ba66bb2a623f6b0a71ad0e5be0e8629e7699abc4aed6a5aeea99114e67699b1c4a9534cd1392a869c8bf51b34f635)))))
(br 68
(br 187 (k 7 13 0x5d48c92b619d92989a16df28c485194a494c4dbe57ab44249d2a4c79da171124a37d194b5212932723e96a428c98f1113a6fab67649529a59212b4a349466cde162964ea7696b7ccd89863add112b6574d) (br 194 (k 8 14 0x13b44c3150d6257590a2622e5a28f2d4353549d4743090d0cdb4a55ead2522328510ab2994c52329541676465294869649d294b62621b21514a3a772da18b2a02a3a772d475192324a98b2185b7c242ac92a82cec9dad75336d0b579be63c442b50ab292a8289d1e482aa495a8e85a772d24ea2a6e96a530912993a5a51a23216f8606f6496d6a5d0c90a224855b3b1470b5788523d1128c90a5b256383156f53232416569aa877f49c57a5aa9a4f2514289a8d9b4d) (br 201 (k 7 13 0xaf0c748676a590b51d0cad25a4a52da2b4ab29454a4ca4752158c794b58a49d214b60a4ab7c2767685a8651857d14954155263c444368a4aa0a49d374cd294652548485cb5be51447d295ba2309252a94b496c955e484908cab7444a34958e053aaf19bc98ab750c8f2a72528d9b4d) (br 208 (k 7 13 0x242acaa69a95f5ad0b54d47432b45b50da2aca4a4ca4a5214b58a4a92d82b7c1e5199ba5248a42969054e9462db45255055498f112562ae32abc314e651b34589525cb1d6e17286d1490a5aa2a15752549ba4f0524296b15be404952f549464b931622485092a55a2bcdf10b57b345195e63cb64b4d) (br 215 (k 7 14 0x25a89a424b5275191f4315ead2164b529a2b4a216ca4a50d4852d62945594ca4852a49d214b60adf13b36d0b579be63c444b527605292d694ab48f28c9da6a90a5a8ca5246521195b6b74955e2747925292aa494c24a1a569da23212169dcb5be5ed614ad3342d8e40495315192924aa3262adc8f28a96aa693c942054263a8d9b4d) (br 222 (k 7 14 0x44ca925a89a4215266cb527485474314336d5ead12d4a68ab28b0d14ca4a51d24479335214b58a4a9274852d82b7c8492294a42969214153a519522558f1109d5d4a2da47960492aa49595685a772d252466caa2a0b09253216f85e95b095152d24f21125b5b022696e3ca52a9579454d48523d1128d256388cadcc523c62a877f49c63a52a9a4e90c9450a8d9b4d) (k 8 14 0x2bca344ca91756ad639da96458558f72d2eb2149d4743090d0d5ead21a969294b68a21a4b529a2a146a2428ca5a85b28b0b1294d14ca4747921286a3a913342455a58947214b58a4a92721b214b60adf23a94a5a90961524ad84856d1495595054e9462db4525505548955958f111455ba225692a828bd254c54a4c089db5a52ad23c96a8c1522ca848f3daae32adc85b3290a5b255784a68a9d1e494a4aa915947e5655a169dcb4c38f24650dbaa5b2115a2a9214b6ca32929a292144d374b52782c25be514b723d1128c90a5b2563949155055150125519314a492a254656763262adc5ba3c3c8ce57a5a3d8b3d8d2da9a4f2506d2a48150a8d9b4d)))))))
(br 47 (k 7 15 0xd74ac404c55265a869054366689913293339492d4a65690b7c28c718098aa491e42ce484a725265696a5290c442a4c596a4266c9421d4f0bb47ea72b2568c92a86c4c5f936a98c25cced336f863cecdb4ac874795e2fe864852b36d43276a59b6a19bc8788828cbb31d535148454cb496b3447abe4a26e6baec2848f2766eababd5a7b) (br 40 (k 7 15 0x1212432b0651f4c596a02948958492986a42df0b0c2505509216291f1961a5cadc4b529b08faa492162a03114e42a65a9099b2517e14cc710653952bb334af5b8bb2a4af266a3216724792725a93a433b1b74b25b1328a8092a90cac86a7280a5220c7d21cc72e65b336f842a84950df4e976b910a4aaa6224844855e4aaa55a2a24595ea9484cd4b64a7b) (br 33 (k 7 19 0x1625ea148b1425b8794794ebb0a4a4f3b52d2b36d336fa2256a7499a8c6f91e5396e92b34a4aea99b1c9da66af064ad23298a3ea932d4e4952930513b9699b0142521435be25694d84bca72c55245ec062208f5092b615e5492430d25ab95b8cd545214b64a6d) (br 26 (k 8 19 0x49d214ac968508cb2da4af23e8109932d62a0a4a92d276022561290a1adf18a3891ea490b392c23ea92808af62c4428495b0851a847da4a1a5c87ab710a908a93165b2510a4b58712a41555569be88c255212ba592bbd8e64348749e66df4e8239ae43b7d4615264a745c9532d2c232921569378cc244e90a795d8652432b52d43147334958e2c44aadd434e44e98ea34959a10ead2dd53494a3125a1d2c35b6c56ccd5e7b) (br 19 (k 8 18 0x2548121c5c97e629424852adf1c427d0d314956fa1419496a536125290cadbe8f172a4ce4bc884a869286972b7095a86c2a49455c8bb2bd8b110479e4af6690aa8a4231d592a65b250bb2bd424a8a1254963097210a409564990ea11423fafca9a54b96f8952e686254a72167213a58956df2bd1e2acbb4646399b2b36d4628450a7495176b92a6223344194e47a42af232ac99254cb64a152848aabb23e2fe766dabd5a7b) (br 61 (k 8 17 0xbf0c2ad28d111531853a6494e5490911650aa48cc855a15b05216222dd460a7a8916a948454cb64abb16e33a4e464bf20c5326e964d5254852d8985326cd7172bacb519485279d8bc93b5147d452b33917635b068fcb5219584dadc4f2fc3f1fc9b8dc9b95c5b8af970b720d3a4999c8749e66df11fb5a9ee1b062231943676a99514ed75a592528e8628d2517a51a6e66c716e486d6496a6464b7242ad9d842a9643a84bf23db61b6ad0f2a32fe66af1424d952588955b9461532d2be4acd) (k 8 17 0x106458c5434ba9285731c422fcb92492d4250adf4e4428b9248baa1c448899a712564da4a8f10e63a8cb08a1a4a4a5ca1ab718e2fc3719cc71b6858a65f95c9398f8f34e4af0eb3a4e8714b4cd0e9f6f894d844a54349434b95b896a536152490b150188828d5eb1b352d4864baf2f247d4f44c954a52bb08812f4b121688a86924b52b1c4a32dd394d5295c91f1c4a34ad29809134ee1a0f251b34852bc8b545211015498b2d92ddc5f85fe6496a9e5fe0c94a1286994a4a6f572f5be9c890ced4b42d438885ca1a6560d575b85498b2d4864b93))))))))))))))
(br 93
(br 137
(br 91
(br 169 (k 8 17 0x277514b56912db9a76a1c6d7b12d4569a6fa36a1e3c5a6e6c1d3c4b541a8a8629a68cb5434eef6cfdfc4b5264d51d46f565351b4351d9dcfc5269a9fa762c2a494f62d34d19694d95a3a4351d23b3f161566e6b69851f747354ac53d2b62cb63626a9fb649fdcca5d24a6a7ea4cb64a22aa1182c52b5bf77115465492aaa498a8ccb53b4ae9a25a95ddc94a574f8d9513354952d2b4552d92951a1f1c25a7ba6896a1a94d353552d43495ba4a519435255292d475259fb5c4d54f8d92b4752d6f89694b413764a46d1d9fa92434ad46d1d29325a1e1c2b6a296a961b2ac8abbcac325466824b49d5450d46692a19415852d5263a4b6762c34152d6d29b4914a62cee524ee575706ca92d7d0515294dd92a3a2f464b65659f925145159aa8747) (br 141 (k 8 16 0x23aab2e6c3a869329a9a842a0a3a5351d297414d4f63652d5a4664d54156d27772ae61e824ad2dbb9414b5339493350e3bb3126286932aebfa723a9aa5aa59194852d0a34b98341476bf9b2569aa962aebf8f1259fa56ad8d11a26e9827725a8cda49a93f95afe0c55e82a7a3a53e66284b4d051d9f86ccfd339ab6c8c9a2628eba86abb5cdf2b2db334d1304ee53d4314aa198277183aba9e4bd5935584ad464d115a68b16d33b) (k 8 14 0x464ad0a15265a8ea568c95a2eeafcfd5751e4a4b50542549475192b53b6125a90a5625ca50a3a0c564a4947b6087b476864647ba6919475252b4c1346c2ab0c19b77b48682576563055153cdb63e921b74f9a8a0a3b5f63e6607b55ddd8fa58bb9a4c19b69f5051da38df0d23dd5d1d9dca4535593667e525415664a8293f56e3a94892d2e6a292c1266bd22a60b668e4a51d49535056d352551cfb336d8a6a87214d529476770d)))
(br 109 (k 8 16 0x2a4b51214aeeec3ace4868e93b0490a0a95a52282a7ca53b4fcaaa924b89762cb496a8ea7a83274ad828ed5c2a4d94a422c975f98ac12b486a66ae49ca9a52afa57570fefe29a99a3a81435293d8a9b5c772925867f570ca56a32454ef4727f2b47c941d8a62c3414ed1e4ecde4f8628e286ac292942479944cab45097ad12824fecf194b8424b99d884d4d5f9aa4a62e5a95ddc92a5253e5a95d5d873b92d475294946ea9b355056714d9da4aa0d5d2b4cc9daae5097a1fcfdaf1b2528ea56a792147676283255251b4752122b354eeee4ed15d39574ad33cb9354af0eb382e49da6cb52b4cd050e65cd048acd64edf) (br 163 (k 7 19 0x374cd454a51c4ab11e586862ac16c695f9372950d3f484c28409dc8b29c7f5fc9eae24a90d5ee63749b1254d5154a70aa7aad7a24ab0a3cbf2e5b2c127e52885365829910a5e95624b532acee53a8c1dcd92f58252ab422a52aae4a569bd3b) (br 157 (k 8 19 0x16a54b5cbf3146e8ea5298a2b4344a5336ee7b18a68aad2e0f655ddf8e126173773da5f6e15a19b773d89624cde314d155a5f4e53421b7f234b93d95697cb82f6ee37aae7b1b82d24694b772e4f6971fc6f238cd26ad12acee2940ceee9711d4ea325e6426c8dd464d1969ec52896ddd573d9bdaf1b2363b94f43077528a56b95725a9aa3ab9525193db7c90a0a969554157557cb09212b90d4152b486ae6fa37772af973b9771725594a62c6c2b93262abf574b8a99ed9b65d4ec1) (br 85 (br 187 (k 6 11 0x29ea589fcb515a9c942c3414fd2da988f20cad26ab9434eeb38ad2e4c54b88f69ca355e4ec12a62f4d14b90d344ee294974fdaf1b) (br 193 (k 5 10 0x3051b2378f0772f5828da7c317414fd43abb0eb394e50daf5f) (k 7 20 0x49c27e6092f7f56d9f62d6733f27eb95ccf8c156f169f1152949f3048da5c37abacec384a4b96099268d5cee24a8f50d4e2b49fa9a8ac95af5f052a2b534fe4a029b04a32b6829fd4d1948527476ae55e565fd2ba6b2649c6beae8625cd78de9c4564a60a365bd6746d3e494b3b046b94f4312f1bafe6c568a9a9c869dd2760852b5e378f))) (k 8 17 0x1b2669927711d670dfbbb5cab864ddd678da5c37cee23a4f8f24a21ac1aba366fa8628c8f2644797a374ee3f8d6c137e4e4b4c10c15be6aa0c6d2e0fe35b04a553a7c4c860c9d1e6fa3623d1b37d263315a5ddbe146b7a9f2546d4337d3e37d43c388111a7711c494c52fd826fa7e4e37dae3f097d388f0dcc137c8da5cabb7ecfa9e6fa364b9dca74f92c3172d1c496b0499ab91559c93a6ac1a18c169d67142978d862b04a5455be1415264b5750c5053f50eaeb38ef1b0a9528bf23da749e2adf4995c4fd4d324dd35e4aa186e9dcc959c7f25e361dcbf35dbe0dd96c943c92e5f9726eb0450b7d1b4f9ec334ad364c93b8a56face49452b7dae18a50a9eb3c6d2e37d1b16155682958c1a4a96a1d5c95a36a1e9d9759c284b98d8b95198297182a74f89729cdf5f))))))
(br 153
(br 96 (k 7 15 0x8da86af12e2ba6c4b19a829465c94750ca35ad175f85757c7745d369f22e6f17e37c56972af12e2e7b08dcdd8759c64ca651d1e9e4d4df424694e52515a62a14d92f64e1dcb957b6c53c9b9b94359cae2e68db1f673152e8bc2c9491b86a9f3b13a5193e20b0d4953620a651258ab7) (br 111 (k 7 15 0x1af1ae8690b27f5f4d0d74ed272fe9a2725a86a521b74f67c9b35d3ba6e4c5689ba4f5357c6f4ed47162db42e9a5114d8594764db65f2769385fca46dcb5054354a2fd6c6c882a2e9dd6cc9508a1a690656d4d5f9ec434b963d732f4f24e9194965b15) (k 8 15 0x13749d6b57d474ec93cad0b0dd2962ea3837e2d6751d2745cd751d0c295158b8c7afa9ea38a0b6d4b564cd0a135cc56dab266a0b2d29e57c6d4d9af2b4569ab70b98c98a8295a3156e5189f57d3b12e6badc9d96e6dad955162d750c6d96282adca497aa36e851ca527a68d1374b928e2b3914917b394292228a8528d52216a32de5a1e46cb02aca4f516352d2e696d14a2a5acda69454b43c95e4655996b77265fd431ec94a8eb70f2a34b62a26edb57d5351e7f251a29288bb5c9731c92b44dd588a7ad6c5936b718f0b27d1712d45d6ed7518992b45b8665194f11886d1593d183335a5c7b24aafaa25b567a9a9e9db74316e635a5653dae4b9595bd4f9bd344ed2e5b9af3f6d91718b3f5359b1b)))
(br 161
(br 133 (br 96 (k 6 14 0x29c32a568f08353b0eb3a8e9ba2ec5584628ba58d244f9612754e5851edd0af828ba5f962ad2e4a3) (br 159 (k 5 12 0xafd5ce611a9e57a9c7725a8de1d670572ff1657cdc1bf16cfa36c7) (k 7 20 0x12d276a7cad2125a95a427b0d93364a80a2284a769ba368b8a3968a72b4c590854c9561314b92b49098795d377a59d2b1062b4e6cfa7657e175e404ad3146c953852e74246ca4c9456c8726a50cd96a6e8ba429cda435cbf0f25e8d266932549b2a192ac2445250e6a353da21472b4dd2d5cc5452d2188a0a589115851e484bd1729bafcb15686895b212c63629ea731d46dd))) (k 8 17 0x7b454dd2a6d702faac4e54dae35d4f2ad8e53e9c45493b05578f20a5f95c639ae538ab11555b5ca9982a7c7e0c6f14d4553f30556504df5f0526a74d29add4564e2b854e9a8ac9cee49eaeafa7c505ae0dea64253f53ebe0c6d7c595339adc4e8b958488b45258a84ec44ad495ba2e49d11e4e9732760c5c8888ba56b71ae11b21405a2ad24241737113d92d31521434b92641058a6b9b2ad20a90c454a4e4b14d5212729aa1a2c642b74b423643116e895c14cd94f212c4bf135828ab5fa42c519b506424ac47c5d6222d7ead20a2c48d506429aa2f0d117829175fae582374126ad6e8da6fafccd8ecec375c706ee3abd8b53d6ed38a7adf0e63ace0e625a8ccd2c4af55c5759c3745fa7b1c4fcacadd4640562d7a992515744642dd2c256a56a7b04579af5b8b84748d6e94aa6c846e982b1336771b))
(br 81
(br 133 (k 7 15 0xa7c951d4852d45d3f14f2b29e96c6c90d2c4e53fbb97723e562ef2b20ce61ba539832b4ff164e5414ad3fa794f2585091f2d505394ad37530a123d365051d4852d4af47c32328ea36a0a7e59d4945d574fd1b969194b643b324a9f8aacfe5a222c729d1795e0c25a8bddd9f2993fc582d6ef535bd6b55d9f29d179589731d3793) (br 141 (k 8 18 0x2e6b737e5ceeedb57c3d9262f37757cee4f8bcddd2e20c631ecab63d4c24cab1575b2a66dc052bbb8abb395f62eae5dc4e24c8e6397c0a125c6b5be8c2944f25c7b5bb6c5bd7e9e23153a798e284d11ec6f29e6b5b92c498c65593e23add2947b5b9cc95852b6c6de9c7e14d1fca595acedb4371e4049286c96942ab222348cc528fc53dc36cd8b5cdb67bbb83d94a1fa143694a91264835bb5ca792d528495215e68a5e6734f4b983170dd294c113c975b8de9b) (br 165 (k 6 10 0xd709d35eeea7936b70c19cd4f26d6e37d7c5ba7c344d78a8c560c5c11cde4f88115aab4b87f49c9fa38978b89d18a419427313b771424b5b8b753557285aedb) (br 149 (k 8 18 0x36d5f157530234a43f6d8df571b65097c17e9f2aeee730d123cc54f8c63d82e13f5360c37a845cb15b637d110bd445823d8c552a2b530adaae3bb5eb78fd8fa9f0d57270e6077a9aae60cd14eb6c9f23e4e472ee36c3d9dd771f9292748e2783dddcfe4fd154783f0cc8faf98f69c6dddd5f54c88e0c4f23d56d70d1315562acf637b1ca722a24c9f6e94a29cf63747b2954de387b27d4154c628f668aac6eb1c9da7842aad4524c994a4539429d6badc4d62a5289d2e4c523d831709d304c75b8de9b) (k 8 17 0x2529ca2f4f51d271ae07ed717d0617f46298d725b77ad9673451953d9b1154faef5b938ad9bf272b74fa39bb56e7f5324e494ad345191392f4916e98237ed25e6ee49eb74f11592ac26faaf472729294288aaf3fa9e2c0ef7725ea62729298b1ed5b9fd4dae2f8e60be775dc3bd3e8e35d478be4c8c8bb9dcb735d27a7957a3a7e25a6ba2e90d3d0d4651d49d4729f414feb78327257e7e16e6bd3ea65dc4b56d4f2de8f731294fd39a79ae2dc496eeb3d3ea64e4df56d4fa3a2e3451928f4f28f5b60e4f6b)))))
(br 169
(br 109
(br 73 (k 7 16 0x25c5797e2a5ae3b92e1eca593aaead17e628d725d32514a9568dd4fd1f2508cab648cfc569edaed3b0e14c9f69c6bdae6eab93755caf8a9159386b9ed2f1108f1ecbbe1ceeb3886ddda721b3b2bd574bc6cadb4ec3aceab8bf2b64e1dc8f3da2adf) (br 57 (k 8 19 0xdf49c429be5b97a409064e9324780be5649eb6a11ae5c9e4bf3d883218a12a45f9ec3da3ca223c9f0f7271dcbf4d51c2e4bf6f8f64c81ad0a4c906a15b95a25a9da1b7761d578da9406e85057475428323d6e46f0e16f2b4ed49436ae13a5b9532b24b4b6b87b17e3bab44fa3c5a94a4e8fab79b87b2b64edd1a75b97356f0e496ee15eb79b86bc958b61d37ab925a3cfc29499928264af1dc9f47cdd2755e223756e2fdbf15) (br 33 (k 7 14 0x14f294d713cdf2fc488d6af2dc428468f6b92fd828d9be5ba7cab0346ee1f9372b8dc50b4f272fcd73d84e9dcd72984b69e86a4a95ddc2fb1f6714f6bcf688b5e3626e570ecab12e36982558c14894a9b8a73b15ac3a8e9d8dcd75b83d96ea1275be83) (br 25 (k 7 16 0x23a77772eeaf12e6e037bb89737b384cabc4ba38dd6ba3c35d1eb729e25a4e57a7c0558deeea393e13cdcd74797c6f95ea791a9388e1f9ae5b9ec2bc4b37c5f53e8e15e4e6b9fc086ddee6b72ef372e7471bb1625cbe5cdae9387e35d3749e7683) (br 9 (k 7 17 0xbf37c3dabcb727c4f97c15c1f9b89ba34dd2ac471b89bc94dfa396ed982dd5f37cf9372dc964dd579d8be375ae8f147479324f9fc15cbb8dd3b4797e29e9bcecbb899a78dd6e2eec5a3cdfb393b06eb706e2d9ed2e1ec9923694a4aa525dae23cbf37d8b2dc6ed3e8e12e2f97e7b37e4e83) (br 65 (k 8 18 0x4952d24a86c6d4b0ae478ff2b0c14551eb58ad6f88f5ad2f372fc375691334d25aa5bbb4eb38b7294dfa38b79b896ddcc1cdda757c86a6ed3add2f4f16ea592eb3ecc23cbf25d670dfbbb1f371be7c4be2c23cae28e2ba3cbf9b9473b8bbb4f1b4b97c8dafe294c15b91b11b1781e1386eb74ba6f3b13a3d8a9275ba09c8f57d2e4b5494150d465294dc994954ad70bebb92e1dca169c5f35cbf3d8a12b4bf455bf27) (k 8 16 0x1a213f275f8ae7b35c4f2dc234791acbf3dabc434c505c574f9be6b95e5f0d72dcd6ab060a2a8d5586b95aa55796e18a68a147b1f46f90a57a353e46c57ae4ad3445bb5d3a2345116c792d5227703d90aa52d51a57922236b9314d14f8d74c9fc46dba5b9565dda72dc7b08d3764a4952d60d1c5de6f3f46d5e15f372eea3a36772dcd9e3895ddd3f2dda759f6626e8d95f7771da726e1badd67cf967535372593755d3f9d81e4652acae4f84f372f8792347b13a54b75ae8f)))))))
(br 141 (k 8 14 0x12bc7a7e5bb5d7727d1714f4655b4b8d73654a56e7e608abae725425114050d1aeabc66967921a8ca9e4d697672164f871285263149f2c29da324ba3cb7a688f06b4ad434d3d89759d17ad8931a2b742e7e077859268b8e24ca84c5528c51f55b4ac8f60b3453d6e959254ae2e8587b3055624b395053f23280a8b3b232b9afeb3a4b354acc64ecaf1199ca829aa7695a0c662e73b24b354755b4ac8ea8aa0a4a9aa5655a0c8623cd937cdd31d26b1) (br 133 (k 7 16 0x92a2a95c44994e4df3044990618226d4f929f42664a56d54c5298494fa23911494ad11eaa6294c2e534c11f94745d3b4ad1d6fafc6f945504ad3054d15ab5cdd7f670d12ee57afe4a9fa76496334b12d609be147536ef2d2a4c14e56d92c1423e4a6f9821572530506b102862a52a9a9992982cd) (k 8 19 0x222a5454dd304535498895a928ab18c5f26d83051578320a3767256a4c6e98218ac182a7c3052582911c1a2e6b0ab98eab26c7e37cae23493aee992845f05711d42469ccf61cd3e2b526bf0609be6baacc637d3e49526b1096a8b4d92982cd07b1f58b20dbaada2a609151b4a53059a20d62b704ca94b5516226f9821563648555d79284f71115e9fab4bf92d4a50d3daaec1062cb5295292d4ae9a60b7d7e1453dc44c1222559113d93749c3f60afcd61579ba1b271832b26e315be60cb60a1173dce48f55cdf256c1588aa96aa2c44c14e4df23295a3ab15b880a32adce4abcfca504794f194acc55bd34c166cec496226f9112dcad37d3a37cb7d58d749cdf5fea2848abc9c5f6091155d3937c6ba6e2deae56a231945d279dd2d47))))
(br 73
(br 193 (k 7 17 0x1274a44fd274a53b6d831e7693a6f775acab45d7e828c590c4493a2e29e808a67b14262a96768ab7c414cd3d8d25892da69be88add2526e9386ba4edb57d179294f35d3b2776b5856e22e5bddc5fd943d91e8d88cac4fe6eb5abeb3aae4b847aae3bb6cab19ab745ce6258b920cad578566e641cdcac99b6118fa6a7ea08a6abc66771b) (br 209 (k 7 13 0x971b51514d9d893a6f3b55ee6ad23c4767647a0a1bb4f90c449da4e24258ced4a8ab7c8299ab74944ff26454a54c8db485052648f889934fc8f56921414cd4556f2b13f4557f9c91e4dd1757d4f928db4848f889bf0b) (br 217 (k 7 12 0xdf45d2707b2b672ab84f5b91d888a56fced250d749d175697757cc74ed1727e2245d5f31e4a4a5114158f45d3b2d7736ed6f2b173514c795a76b3a9e9fc2c5292e31d621f4ad2e6ada56c543642132c54648f26d9a5cd5f1cd5709ca7773a7a329745db71b) (br 225 (k 7 14 0x1ed4d3748f9caae4844bb6d05889c16ad115b8b2962486e6a51427b6fcec639ba21b4f5fca7d7d3756c5ddbf69d8f57d6e9ddce42b383156e9dd34972959a1374667657aceafaaf736dc6c222ab905478af8dcdd5f26f4f19a5fceee70b) (br 141 (k 7 17 0x23c9b284bc8dda7f4f5ccb9d6d254ad8a2e73b5061b212168bd9c1b4a56c98eb108bdde9eaf9179dace9f9392333b4fcaf4b8232bc6e88e15caf3d94a26a8eddd4f2bc47efd6b9f82b9be5293e11ddda771d6b4ec4f3714a3d93bcb94fc3aae770ae3babe21a62ddd5707848adb4f57cbbcfcbe2667657a5ee6db16e389325287b5093b17d1e29536cd) (k 8 18 0x888a647aaf3764c992d6afcfcdf45d272429ba4e1b420a6b94d2e2aa536eab46e8da3f1ae7b12745d5a8f9c939ab8568f63891e8d243772ae90c76224751145c4795a509364f5b8b296217b2d486e6a51427b6fced2517715a26622d76d89f9bb392ef119d91713a8b9569dc448ba3c36e7e84a2ead1b68bc97265dc9b5acbfa0a88a2e19b775ad1727e4cbbeed6f2b0909ec4eee6975a456cfd159c89ba9e9fb6c4b98ebf486223264551eb5cdc9bd5d5f45d4f9293b53dbf0b))))))
(br 65 (br 201 (k 7 13 0x1290c11b68bddd1d888dd3067229321464b1a6cec5855953c58aeeb2d2c669bc4b8ce7653d3759ed6af92d4a53563d5f0d72de9e86a333b6d919494a5ab25dd89a6cdd6757f071b14b61db62ad6b36d9f1cc5f4ef072b) (br 209 (k 7 15 0x2570b26ebf888a3a9ab6e36d9a4e95ddc53d4b4adb76b57c85d1cd389b9772c52f1b12f7f0fdb625cdd5550d47cec4d51dbbad6a5abea3886c85292336552c8cac51d9da56b70df0cc632ac39ade560a76b23cdf8596b264b5b044b9ba8f29a88ade76435190a52c462b06a242cb13369b3729b6712e6396f4456e4962f4b4ae3783) (br 217 (k 5 9 0x5ba2f2b2deb3abea7a4f7351ca0a2e96a8e95c2c3064296a5693a2233e7b2dd4b36e733b) (br 185 (k 8 20 0x296609372b53c3069a33ec1ac4331748e9e4cd8d9052fd1d888ac99b1b2cb4d4e46112ba6a737f162bbaff4b4456e03f8d982b12376517f58b5a88add1d3194d2329c8fac295280ac4dfb5b591634b0cca697488c1460b34df3b2528ea560fac295280b3e5fddcbb9628ee3cb28eebfa3ab717e3f14d3071e1f863ac51d5b98e776b57c44582528b4b8288ddc88b5c73a6a3a4e55953529a792514d4566e9cc4505115bbaca35ed7354a696af886a031b2952d1821af1b5ad39b48eebfd94bb9ba609a4406368cac452a342dd2f1d9d91b0a1316eec58e69dcdc9dade56db058a3ab79dd1c29f25a2ac2479398da8e1b6a5c44c294aa6c94a6911b4c65154766e11f375fc535b666c6d5f9697f2329bc6e762d73729e570b) (k 8 17 0x5ac6b8e6c7adcdf1be478ee24f8f53ed6af888dac8f37e2e2ee37282735bcad4711129b6b9b937a5c2c2577f6091e31e6da8f4db58958c23bad34d5b8b736c47a350b476233b04ba84c50e657ab4d19b85294560a9b379294b5861a8cafe1ae5b8663d8c6c7cdc6daad0b45ede29a60cdc9bb2e5797d9f5fd8bb594d2bece2124cab2528c5a6983375fc3754db0c344469b199dabe26e31ebe8bddd8b26e6397e571b))))) (k 8 20 0x334415294867eabcac2223395d6c198f74b026a5c8ca92a84f66ed351d9b89bd354a29aa4a8a5e6af772378f5be562229aa3a57cdd25464b28379ed65a6a532b9f8a2ddd830bf2dcf64f95e29983479beabcdd3fad91b0459a27b23876b716e57aaf3711546eeed725246e6f8fa5b6c13fc1add9f36e5614a8eadc9f8dd7c889be1bfa75398e9388299a7b52ca59a48299b654756e14a6e91e34a3ab716ead9bea6cddb73b2b69dd1c92a3282a426693719b1b24a90d2d3b3d89bb6d4b485053354a0eebfc946da8ea5a431137e2a1b656a0b3757d4b4ec4654b57db690c6dbb0b))))))))
(br 109
(br 96
(br 81
(k 7 14 0x1c4892e44d8ad26d3a558475cd541ec69506528d83ba228ab74694e956448774b5115c89d4d9f41de4a91ac2aaa0e03749ada36959170fc5f26caf3f89cc955b22f2b85a3c0d28f2acb9a48b0ae5292568f26a9cc6d25968ab23d1b88b14a9a365bd27106691345ba490926c8f2b57a19c9b2e48f2b55f0d)
(br 137
(k 8 17 0x58932dd314264b16e8f241a3c5c85ba8ea0a770d41852c348114a34ae4f24b5574edba2b4b9468b92b56a9b17a41d8a112839ad1e2a6d5cd494ced2d2cf332ee774da5c568a9565064696a2828b0cf9316d254cc99d851b8f8136aa972792d63ecbb06add049297294a4f474aeae55454d849ab752596a7c15c7f41c3fe4c56314b90629452d4293d935bca98d896d5d272dec60ee839624fc950d0a9a091a4fae493ab444a0ec54588f224ad26c6b15abd4b4d91dd2e25c9f454a921a41d8a569726130e2f60fcd10e4becc8392e2d2daac2f3292ac52ae4fa494dd25aa0a6a8aa0ab92aeaa4cc94a66a3a834928ea794748683574ee1a21a92aa640a5285252694b58abf)
(br 145
(k 8 18 0x12552454ae50d53c339525aab433a2e21a245ca1a4eac64787b42c8d5048f438876dc6e22c6f23caf58d4f2b88fcb88fbb8bf9177765c673b88f4e5258b89c9299299c18c336e8f246a3e8e52c9d8ee7f20b4720a21d6d6f83a6c44847ab4929f489161c9a9a478d983c353662a5c96a2a2b4afa9ade555793168a2a49b2bca5948df25accadaa0a6a94d252b41d722b49926cb929458a82a6cecbfb26a6abe1abf23e218a65fd1b41c6f91e8da0f772b9072ee96a2a4895f1249c970834392e8f2eea392e93b7c4bc6c4357a9dc1e821dcdf25c569068f46c88c1d1a4952145562ab)
(br 153
(br 49 (k 6 10 0x2948690d339169b15a5296a515933741719d36971ba5692586a36af092a6cbf86925376aab716e2dd2ec5) (br 41 (k 6 11 0xbd2a49d09faa91686ae443516ad1f449492d9cce434b915d0e0a9b5a8a6737e6e4347d8ba6c435254d8ee449154150d5cadc49d174deaad7896ae47d2b6ce4956137e1abf16ec5) (k 8 18 0x339ecdf4f92e45c9d3b0b92fcad338964589f45cf68dabcb713a1fc8baa857b38df8688b59c7f8fa6c4b95e434b907d7e4347d5542bc946e92da2cdc96d3c5ba6f1f4d89da6c4db7c4de4c2fe1aa7a4a62a3eb716c8b46f4627caf1f51f10e584ae5acdf9ba2e9b16c5f9ac76136df22e7b2bc5ba2eb62aa62cdd2745cbf9590c58d4f2fca796d3e3d90e45821afd2e5b84588646952b92b55e03019a3e6b5cd5b4f92e1125f95a6746d5e0666b4ad6e2bc960ce43a7c3ea5cb73d87b10d5b458654ad5304332cdcaaca41f08745c863b1ba56a742ca3e86ae536131292041e68b0d0b721b75361f46fc357e47d2b5248dc3572092d9d4721a6c5b56835a7d8a23)))
(br 49 (k 7 12 0x4bd2c8b46d0b21a4096a2c50b2053252890ab52524b0d4da3615a9749d5614a4c8d258b14a3c94b2962dd5b8dd46c6ea3c90a4e8dab55f630a5a2a6e4ee1a9482c6765760d4712f5b1ed6e2169707c8b4d91b42d5f73) (br 177 (k 6 10 0xc5374869026ca7696afc8f0df9b8279390eab11b2ad8a25d1e449bab707d1fd0b929ba4483fa17252c92545d3b4861a9b) (br 185 (k 6 13 0xa38af3fa165b41cbf2dc5ba6c5f885a8e83a7cb63f91622d1e60d531fd6b42d0723d1b4ed2e04b53d3e549225b2768b153b7b06975b87f2163fa5c85a2d3683) (br 169 (br 33 (k 6 11 0xb5375363d99f2da7c3d8d64d972af13ebf2dcab11f3b8fe5bd2d4f89b4b8295476f92f0d14a4bb144db756e2dd5626cad295292ac6cc357e83) (k 8 16 0xae9b16ab727c23cb95789eab13e9d8ad5791e0ce6b5b9254552d16b1f4d886abcdf55dec1fd2b16e5ac7d0b4d9574b276579572acb78f835abc5f53e8e2fcfe8596c2bcab3ba0f1b24e9da5a06e6b9b97741e8e858b727e3e19c5728ebf25c9f2acb7a594747d4d37c4ed833fa8e8fd2f260ae25a0e9f23c970a923c9f3584ba3a3eb72d8971beb78da0c2b49f3d91e5f96e13e9b8966713f0716ab74d8479325f91a4dabc9f37c5b558938fc57136a7aee93d1c5b91e5593f1f42c3392e25e6e4ea17ab0fe8f927a3a174b16d1b4184c158ab96e93b1e4366f7b5355e26c9e3381b15e6b47d0b2d87ba59078d87712d4b1365b91e671564793ca5b06970b741d3e4b97e5b12f1b4188c15aaf2acb726e3e16d7b52cbda969b49e8e1475789f7bada1613f1f18bbdd1ca3dbd0b16f4b46d0633)) (k 5 10 0x431564e9b28897a8fd2c8390e4f96e4bc6c588d246ced0b)))))))))
(br 102
(k 8 15 0x25c7d12e2dab6379268f12a22a8a24e4aa11064991e2841187f25a368f27546b113247a0e37d2541d4a2344f91e93ac546c50df5093241ca58d91b205468c91541ca34aad44251e2b93a2330714596c957a1cc39a54655156a9b1a24a8932949b4148d0c691a849ba6419ce64b8a6d1d772528745c97919268f928a12d54628c4ba3c7711a4ba241dce6a9a6651a84d122eb391f238dabc41899359374a6aa4a51b3e89f2963e27c8728c990771b4a3418f2a508344ca34cd0a9762839d8d33084c7c52932793992e1ad1f5ad4caad14488f252ca4246aa8f8fa654d85b534b1a7e99cdc2ca3e6505ea3e5741d0647c6589a6651c6d2a097aaa54895253a47d4722e1ccd6d5adea38af630de4be0c5320e448da3d8ae4bd4c3786b4bc4c838da1d54a3d83715c1b4ba0d1eb7)
(br 108
(br 95 (k 8 18 0x22d5a54ca4b90a940a5226e4c90294956951631919455ab46a19cdf2b4b75c86fa54ad11d545c8df41e920b52b4e719225612548aaac815248aa22b9bc84a9524bb7c6f9ed494645a95258c1cb712b88a6a8c83d5357594ab6aa590a9235125a839902b5226322dd726b12e548f224aa92b4e62b499248b132845ab4a9256522a48d2f5192548b408b137cb72b5727d16a0fc949027b92925425325349fc956e2529712699d3484a2492c8dbe2ab290f29f917191474fea64fe521cc639bc950983a84264ca3e92a449235097a0ce4b9162255f4d56899d35155b854e468acd45097a56ca53729a91a2b336f9292a6a5cde0f0d) (k 8 18 0x13b0723d1106f33886ad0976f8890f20fc951e9c90d8da224d8771cc9756aac2d7374a50d23d5a8d84ba3cf2af0e222a5299c6a88a9a9c95a2ea8ac360e509532b4711be88a0e7911c5b1bca10d68da223895b630248e2792a5be9c95b334f81e4a11bd3e73117831074fd8d134793b4fc93a564dc1d392b51b4988f0573990e21d2791b7c89ab55623cad57ae457a9237c455be52a7c8b1be1cd133394a91a6c932bcad41d72b52aa488e23e93a41e1a21a972aca55687d222ad44825d068995d5b06c39c7d1e455552944e93e529422d8ca2188f55d4c4d465554a539dcc8aa6a8da0f132aa868a550ccd72b7))
(br 111 (br 98 (k 7 13 0x22707224a517751d1749e46434732e4b58391252a8c4590a5696a23d46931395a9625290d1cc8f51a5c2650a3ca1224d391a479254995a97a112854e4b5569095293722d62bf10a25286afd7358420ccb4f07454c6b60d0689a662f2425aab52e18c5190d89c8428e5295c251225a589e4914854ab7) (k 8 15 0x1156324e58c8c548a13fd4c3c93a5586d4d4839d5252d54241c471fc3fa666f4a8a956a8cb18c69192354d2b42c7f518f68f15a4782fc1c41c9c8755a4c11e86a84952b5469712e5287b0ca972954228512274a95c9392a55ab714a4b8675885c8fa8ca4b2d4e4da90886a949b2ac99226a12c61221aa52ac9b26496a84b12e4f22130d1f4a49124951996a12a1264951265b9254b54abd156b1059225292868aad428ab1252b4fa2c8d6832a2b1a5a50c8cb3943332525cc4d52474a112396a2349242ad26f19136b95a8918f242a8491a26a9152ad2c516bf)) (br 90 (k 8 17 0x992b44a8a53f915348ab8ea82a32329fab64a895a32a7c6c5719432d144d90e4acdc4392a9d6e921464a14154a4662ab725c214b729a5ca8cda107111374c9424aadc932a65c92b8da8dba10ab744488c6c2b50a2929bdad81554ef392365ba27094b89ca8d1b25e464e410f2b9aa268e8ab4ee4f092729b94d95a471125689a470583b1427d0224d7218b1d485575684193755ea6dd25d1525723889394fc1e53f19ce7531945088356d1426526b98a641cdcb98389f2849b25c629434510631ac6b9a67375bafc519264d87112e6e8e31b6b8b7194715f9154d4b3a3f1915942d1988d552a2331b41d111c542bd) (br 98 (k 0 0 0x0) (br 87 (br 95 (k 6 11 0xb92ac0a6b59aece2652186aaa48c994b542246bca1a514a950a14f72502a6aa359427b19e464c92711222495522a454d9d559ca42ad) (k 8 19 0x2468f55ca3266a9935919471b2768d8244b6bca6f1f2734756ea62f2c7a6e17d4f062192546ec6222a5a4a8dd8cc64a59d2851b999555185703dc7d5b39d4d632c66318354d15474b16e9433309b254a1ada3628666a36badc9322a5495346d6348d3328cf232a0a28d561199c9e49c9352563656a74a9455aeb908f2449d68a1a274935c8a31cc932952a1cd5724d1112a54c951258c2f42d8310d53216ada37230f65bccc934b82a64a8f444b711ea3122ad2d824d2e8521a9d1365ccb44aa0288c24ca16e2d9461cd4a49d4c8f9533f8863191b9189719d265191f999ec256369295a08fb9c6d3b4984a91f1f29a7f51c8f8cc4316c4795a8da4ea62b4a3c9666571398daae56889929a4b16e824d1f5348c6b91f110a691c6c1dc9b12e73a98c6b728d56bd)) (k 5 10 0x4292add1b423d1b41d396ea0250af4b11564752783a724ca22bf))))))))
(br 133
(br 107
(k 8 17 0x505254ac45d4bb9a56c19cc18d5e53d0d331214145c90d4a296d2344adad9695350513a6395e430cd12444df2162a16aa51be6ca24a7a5d1514d4568692a569be0cc61326f95a89454973994d56c2994d56cc6972964aa96a62f4b12e456ad497274a91625a972d9085266366fb1c4491e88932af91aac2bd724145c94b639b257c8c33105a9923c198ca99cc6491163a124e95f43559ec52c9d2bca91be54d9c4e952b12d499315564ba0c32552508631cc44b2446d8e47c8d563255e48cdd5691540495374c95a9065893324a56a549295b4b2c57a1214b5054464644a2aaf2744c95a52aa5a29b0df0d68292aa7528d96493a508acb1d21549254455e414dd56880b7c8ca5725588a72948f0df4956252956c72bd8a2657237c9d0959295a6fd9c52519425be56ac57a93)
(br 111
(br 81 (k 7 15 0x25936a1254a52b4ab07954912246024c92a8cb1c9d2c42951516e5a4ba921032d44549294ab5fae4b51562e4ab5faf4848f248d2b478772c6bbafc92a2490b3e5fcad8e4b51d2d572c528a24a80a332d214bd6393acd) (k 8 20 0x2046312a5f93248d4a298c6c725c3192e21e46a715a589b25c9929f18a5e99a48d192463a8b5628b54aa1ca1aa699ecc4a912b08d79f5dc6292a8ccecb0a324b0a522676a76388ba76a193b4cd432bd14c3acf6f0ad29d03532b691aeea989650e76c75f82594f4f2ce234fa4c5295b23cb52f5262e4c914a44a2a91a4d4e24d3e73256538e60e6c71579da9e91a9ca7a7d267b12622d7e8319a5699229cb94cd8222a52a02b512699aa44ce4ac126639ae58e28450d14a9a5699926c70a199ae57e9b0ae50d7265d4f4ad6126c82a42ad2e58248c7b15ac1182a72a639a4649a5d9258d431ad3b0a5ab6bd8a656c8d6320e8e4b6ee8724a96d9c370234ec9b21c3716d0a3f916a75f85fa242fe4a7d2a6399269b5544e63e9591550d2b4e64a9525a9ca57014658eab))
(br 99 (br 81 (br 161 (k 7 13 0x4acd12be4ac52b44de24cf2468771bd565e9cc3165668972126888bd122e4792acee1d49147a1c4b511b08a61e4ee22477c285c91e872ac6f958692142ae5b610df2bcf84b49555a246fd997c688ee0633bb14231ac5f11517922955591aaf18fd389ca43a74fd7f0fc92edd5e2bc2319e8ed982d89c332ac48d2513abf3e18ec6bf) (k 8 16 0x96cac82a42a5d24aa91f191ba8a8afa5949504a2b7515959159989ccb4b3d24af91c9499a2aa0a961ed3304b5f8df159cdfc91a6648d21a48958c9934e51552d3348e4b750d1a49338089cd24930f2bd2be4b6b25a2a69263c91cb5499cd8495a92426322ce566aa4798b2d2bcbd25b4992d3496ada9c86293723a48b3cfd554e63251d459289fa72a6af26b1633791a8f17ec595c44444af5fb0a17a57c94b94d925b0ab63169c91e62cb5112f656c11564b4932bcbd929394feb64449ccb6331b)) (br 85 (k 7 13 0x4948a8af58e4b43096d357792dfc12b5559c4da76399f51f4c925a6a86c19ec4298a18a688bc2950a68964688f444a468617e2c923434c8d126c89614992c6a1da4a5a7e15a7642a96fe4ac59cb21e9234307ec3ace2bd4cf711095428638c885629a214c9b4c94348cf71b0a1c957e07b46d8ba9c951f48d362868f97a53c94fa2723193917ca7432372354d8ac1) (br 73 (k 8 13 0x464b9455232326d3143dad6970b11f89921c4cabd63a18a7298a726c953146e98a99338a72f4b1388a726d772c453abcf6202a9314b1a2abbac4416468aabc578dea747c94485529c8b133462a4b21428c50a64da8637a3cce244e21724f16290994914c89b4ec5c99aaf3dc6c8aa7291a4a23d5547d430f6389ac478e287ac85c9528726c91a4aa1a56ce3745395257c964207f6b26e5315e9dd0ca19ed7f11) (k 8 16 0x11b10f432862323c0fc6f50d1e4308fa1d6a2747e2594e530ae47859d0f6b2579310e8f1554391e3319347c6088dbb3395d1b918c114d1b23c869b13626d8250c8717d3b2bc3ea6d33330bf4656a5794e4151e4948fc443ec6c2be4a6eb0443a3d36630c10be8f60cc621d835dca615c8d9376091e634d85252b4db06666b052a1c4b17ca72be46286b929ca621cc6304af4ee665dc3310dc324a15e3f4b46c88acead939506968dc8c3e85ec951bb3aab334d9ec19d360a72e5329b3d91e2bcb92d4a7a18b52e4a72bc908d647a6e2273)))) (br 85 (k 7 13 0x495112b4538b6c108760a2c9b9fc6c9252e582a928c48c9320d1e8892523a9691b90a7292b14bd2fd0a2463725d3226cbf26eab92ec52e58210e5056da392521539abb14b92d410ac523cee8caf4bf30546af) (k 8 14 0x494a155460906306673722216c7d16582811824cae4569725a8ad4947b4b99a9308d5a582889b22d695af23d843c5d3ba1b04b5a289926695b05728b0c1a7849d3eee33488b04964d8a4b04d15ca8c8895a8d8495328db34e66091b265112b4c1b181ccf68da5a1fddc47d1e465351b2b4c155666242c92c4bd1b2bf08da4b21429052452156b142fc9b29d0a4cb35261a31b444ad23cc1418874143655a649326293360ae417305256c28f18a5896a5ca225f889286bc91ead2ae47b14b960d14214ad628ad21d5b2e51f60917649a31b4591b2ee4394e4953947a36c52e4b523623cf26296abd2868d939a28d1285022853acd22e4444ace4b96898abf2363598a4b5155cb0546af)))))
(br 137
(br 111 (k 8 16 0x25b5b47c526529aa5663d1f46e676b17759d0725eb62dd6799ade4b55752d4e4ccde304d943d7c4b5825a97241d5b649554349aa5b1f56d6f53094a365cb248db34bf3056e2b4c62e4cd55cdf3b16a41d8aab97a1a799a869a91f476536b0b4d0533a7a864a587adc6c8fa4a96a369addd6e2826bded1d47cbdc9d354b496a3e93a875b26a9692d5fa6c338ee4960e4b48ea1a9292e3da5b7761d6e4dc6ea62f4c51526cac25896a8c97b070892b4976499a14f4b95b29534a6c6d8ab716e56a6c5bb5ca1853a5d5b295079492da9afe7612d2dd6d3b1ec8b2d6a79160ad94ddd079dafcd791a4c5e84b1724edacb5ddd535b8bb87ebf2c41cd974cd7ebbadcd73d8de314b52eeb72f50e2c4bf17e5896e6b9ec6b22d26172a9b153ea3) (br 107 (k 6 16 0x12b4d5baaaab2c4bd04b8949e52d5e95aab929628d97211b3585e2b94e454e6ab5b9062ac225251ec54a951555adc5ba36b945b64a312a18b1b2dcad559162acc637a7643a46b5) (br 85 (k 7 14 0x2b69fa4a2953f4557a554795c86d0dab94592ed906d64ad4a30288769b868a4a3d1253854c342bc947b169a0a9d1611f3e8ca8b1b4375c86524a711f423c634297a892e52e51b0483818569a0aa68512ea9c7d82c50159dc29d0a8b20e3d9fca31528a9294ad492869fa6a95d4d0a5b12bc9a96459212dcec62972aaac250e4b2d6093f21a50aaa56c94214e654916b7045a14ad2361a2caaac16cafcd1) (br 81 (k 6 10 0x2ee1f8eec12d49327c459374704b93b491728d93b2d2f5826892912637c6c9d6691b584c12756ab7) (br 83 (k 6 14 0x1553047d10e4fc944ed830d02715c874edb266a4c0f673668865a82259a731e466a450d2e49d13a5cb04b54d8cd2d5151ac0cac1429224e8732759a5aa6c9e15c60992651ccb9274b524d16b7) (k 8 19 0x94ced2383b6445963253344a90a829214a52b4549dd0c95c1c3da5645c9464906509731b6c9056e98a2a6c53649d2f4bf5a89d194b51ccbf3144319c46d8a4ea5d9ab720e4b96a1532e6770712ec13d8c12d50e10e42b64cd4987323d6115a9aae50d21b2508ec1d92529731b24a6e8b4b2a3ba2c9093c99c54ca91fb4aa6978686ea15152b62f63e97478a525a99c949ab76365cb045292e8386e8bd4bddc8ad4cb160a74d11824950739860ca6fa556c247d6132895097aa8fb194e89534449de492c7e3612d46d123d98292b24791bc8c91f92a5d1ecd2a66093a2b5332551f28636b55ba6c3053612ecd2568dad41798c8fa689cd9a434b960a6d6e10a96b04bf2a4d124d169f))))))
(br 85
(br 141
(br 91 (k 8 17 0x9bda4776ac0beb6218d6afa8cad887b32b290946932d2add8c9a94a2e582a6ab6838a5305079d81f431064e52b51839d0ca6a0e8315ea7b66b1a8ebe2becb9acb590d1f9a91f243431cc52a0e839d860ed28394ae1b46c9b563ba0c4b706d9b464ae6aa3bb91419a4a5296a18c839129320d2a1ac2f47d6f56c41a548a10c286826b24d4620e958666b5bcabc7e975312b50d063994b20c73256a6305467b1436b942688449166f98a9316a8316a634a9354ec634455350e9614d3055ba0d0e425716a5196350e431d) (br 107 (k 7 14 0xf652a0ca694b434fc2563e566b6566de24aada56a1a54b4a9aade3f06b38af2de570d66fadf77a589f98d7720d6225a6b31ebbd6d6f51d4ca58a9b078f23e3f3190e15e889ad6f519831eca55bd076b24223b4325b01436b60af4b2b6b106ca31af2e4946cd0c94d6f0723) (k 8 17 0x4dc7721c97273234293913958a97098388741d46c512d9ca12b50b5519523d932b9146215394b4a362af49284ca5ca9a87074de9690891a3c7b43b24d91294e58a448a5d0c972a61a20d234d8a35cb0453d2b9096224d0e518be28cd62647b0f647d2f531328394a9302349c8c2595e2fa8d2a28c24d1f17896953b89327284af51f4ec2f69ec2a0e95b14fa2145f2647b48c3c8a360a46c5418850867b264a309d95e32c850a13b56d1f90a14f236a1250d8296b151210a4ca0e93126ada3eb38b3c7e975332eada03234d8afa2296a766b15c96d6cb1c7da2c728691907a98ad435823056a58972464c15e856c93afa468715db217a8fa229da028ca558edf)))
(br 157 (k 8 15 0x1050862c5052d8c137ec663056d8d7e82a427318e83a0c10aa4c1d8e5a9075ba4c828c7a68c7608bf4158383d0c37ca2e0e0a2b463b7d635f92a436420a660ce56b23cad2428fb7c9ca6a80a5307bb9070bf2d4b935cc76f9014a60e8d228d731cd13049c95a47dbe31e0f773d883a1a96a02bf21a9ca034b27268c868237cad304629a321149264d92a58256c3501588569be9cac46f95abf18a6891e569be86c863b23) (br 145 (br 111 (br 144 (k 4 10 0x60842afcd935cb53055b4925449a830d) (br 130 (k 4 6 0x25abf35cb527254d259692d4e4f6c9222c1) (br 88 (k 4 6 0x5ea3e51ae45f97a54583251b25a9731d) (br 165 (k 6 12 0x14923f555845dd536c9522f68a6091b2524b392a6a0cd46c9425e91a51d1fa9860af51f526830d18e494a146aa711) (k 7 20 0x1154351d4445456ba09535dcae53cf68e856e8e1b98e83a4f5329e7b25ac9a8b772f6b5d051dba864f17535fc9cded6f5acc5b67430874f4afae3170d316a11aca3a0e93d0ca1ded6b4af9251c96d6ca0a5a9ca8629eadc72eb8f10e53a0e93dd84ad6b53ade0f23fa9c3fa790fa771ca7e5d7741c86a8727d686ca5b411b296a238929eadddcad9ed1dc186ad0ebbc9d07cfafc31c7f41d7ea3))))) (k 8 15 0x458fead1169910a92c444588b3ba5a888939ecfec141c22d1160aa4a313221d255189d2460e1ec9d2f62223b110bd4391d3ba8cc7a225ac1d8a23b0712d4e50a62c95921365fa248393641c7749d815fc3410d1a2c8dab910749d115fa3e4451fa1a5ac56089917e5cb05b2af0974747b48491888c92664a4455a4e8b928688b2ec1ad493519522f44aa96ad484af2c4992d5112e5b2d723a11a9347ca711a99b596b5069a14fba97eb3a9638c9686254969438fade0d88526c8b1cd4f2510cf624c495a4994e4ada8e9cd242931d2347ba1cb4bd292588f74d25aa5926b7c954620a5f943539472516b5f94ea19470d14657a5a8fb158250c3449554e8651a34b7b0653a3e4a8d747ea67b2421bcf651c762231525404688852f57e51d2463eb649abc31543a9b125bd8329cf68ec460ec7)) (k 8 16 0x173631ecc18a1358f6a329a839212fcae9322a60ac610cc19ac931fd46444ada0e8ad652a23e51adc8398251b7ca6946bba12d7a58c7344d75895b41d1506b56c7e2baeec71fc0fd5b5dd8ea31bea92c6a8ab6d907d5564a5697262a861fd46c15f88522292a0e609072baeec7424b535e0b532f6458aba6e43b7cd731cb714ec631c8318c8fa0a4323e6b222a0a6a8aa0f6f0a7458c741c8783a1831a1260e4c8310d632c421ac6bf416a63051556c42a22509ac431fd4612726cd71f8a326507bb90ec71328891ed92d483aa6b749dac5056e589261835b9ad6f18e6090c93518b29ae8d27d3553496a9a83d06861216658ebed353514b4693f11b1837cd751e0c53aae4f9be6bd2ea75f))))
(br 141 (br 73 (k 7 15 0x5eb6464abcada6e8b88c90692b56891ed6e9194acd3746284e4f22db144e60e8d579520b162972af2a5baa3096438532e48f5783d8d74f18a4a9724787e4b10a6691aafa99071b489314dd25d6e2f4b92d4a52ba54a735921c4751944529535354dd2a43d9c2ddba5a95252a472129a9d87d4ecf652a46cd4db1c6488fb356e0f6b74ed8edf) (br 81 (k 8 17 0xd98cbeceb6136c1334866ce663593320e6bcd8a0d6d331aed616ac52a457b044b92acd347062b6669a22f314a110c2c2afc1ad63d9aeeeb713356cadd3e0ebb8eeab8669836f56c5798268897669ac2f58a50a1b335bd4c4cd82669a2314bd334c157c5c4ce2e10d99b56c18d78f21e0e2b687bbc8c0833585e99abc475ba52ad56e2e47f3d8b72e50e2d646d715b4cf1e1f94360c62a1aa1ccd734b4bd4448897a970d62196c35a664da0c4452122a3add5b86b43543267233d9635dd233785ec8c91a22430bc4d8af91ccd0ec7) (k 8 17 0x10715c7755c41a67171334f8e641d7c999333dcec8fad2ada228b86b0c28b8f631a763bb34e661c6696a6c85f6f22f5b34f1f15b15c6b16ad3c7d9a73a989dabe2f2cd2d4c1a995c6090ca143412f5366953435831f418c12c487254b2b1654e3ecd99adc266b720ed6bb9071dc418e6ada66c3adea68ba76df1a20ae831cd3356cb51015a93aa52425893add5b9773787345cdf3d93343b5c182b78f82b6958f8fa8687d66ade6629854d3353d3b66a96b7484c621b3320d7743b1c909625a9a24047718d6741d1711766ccc7f5785796a4395c4312a66ccd8f23))) (br 55 (k 6 11 0x4589635a9695b145e91124d1614f50cee2fd6c833d8afa9f5b65c93143a7ac639a9e560b6d5b1ea70bd3351d11a5b1c9b) (br 73 (k 6 11 0x58b1cb92f4cd0af2b777639be0eec76b8df2bd9a1af776fda7cd9ec6299a2d49d2a4b1335be6b9ac14e23abc4b21d8e8b0dd2fc469635f0fc9ca0f771ba876396b2b) (k 8 18 0x1af2b16cc72bc2c54b57a4e6b9826f8d6958d710d6395e6ba6c5b0be33a2d2b07e3c56e4e6f8ee1373365dab2674b2875b639ae3f0cd484b65f8af45833abca71dd5b4d886a0eaf2f45796b11a588895e8b0fa47a1aada6d4b6388b6fd1c638bf31c5f49ed66b85fa02a71fd33578338b61583e50d4b56d87138ee3348b26e0e93abc26c1f2bc6709d4e0ac2711c7349d2d2be6621b1c39a4edf0689124da9c436395ad7c784cd7eadc9c7f11cdf1dc534df9987721b1cd71f8838d63babc3bb7c9295ad70c111cd7ad843446dec7bb9ec4d8c1579525a8a12d4a1afd9a628669ed2b1f8399ecc56f9ae304cd2bcd737c1f50d2bd82669be6b9ec971728e26c973757a2b6999ee5a888b122e286b69996c419ec3b9428b578869827b22d4e12195916c513acd6f899a22c1b1c2e6564dad5ae87)))))))))))
  · exact (br 126
(br 89 (br 133 (k 8 17 0x52d574cd314b5110bb156ea1ad824ea5b270971cd965a97e5c9aa60860ab6a3146a92fd933f12d47e7f7124a96aae88931193294b456aab2347e7e5dd9c304b52ee4aa0a0298b32a8a22196ff3567f5d1b78f99e4789ec38530fe7e4feae1176768d8b53e66404c95564e17f234ed294b480ccc5fa9f2708f2fece93a7f4b5185cac4a32fd775316a649824cd4b182739392719c8fe1d5723f3f4cd16324d54b85cac49393e872fd7717052e4a8ba7e96a3e6b33c9364896a3e93ad5410bf94a3f17576022e4a9284a327576c70ff1bd1f4fd8eab94193854cf467998874cd760a960c9d334a4bb2e5632b) (k 8 17 0x57a425d93b334ac99a571527e5552556c92976ade1492ab77b1399f95e5ddc4489925dd9ca2d762a958aca7294c56429ac8c4ae222533f2ec1cd5b2eea64e91f154ad3591c0499a4e4b97663830d4f2d58e939772b172559aaa9ccd238892b2ed334bca2a729591e5dc8e2b1f14b359620c9a5aba39a76c71369da5caf618bb33d0113a4b992639772956c2ee9753252499625d99f43658d750c29c963d8d64056747e7633d967317e67a3e8b0ea809224f95a64a5c1736b3589f244ad404f655d16af135574a99ea422a5623557ebb9983391f9fb3ec38a756ec6ab91f99a2c5a9822d94352ce7272865ad5750eb6354bf4dabc5c9526495a3135b5152194aee461332235749d29578debf8bb4fa3f3d2c48fd2caba972f95c5c274c999a525392b31e3ea099692a460eac935c4dafc48c739fa4ecb31e2aff)) (br 99 (k 8 17 0x5aabaa0a4a4f567485772b28c908a12ae3e479369fa5e13a469265592a2e6969fc7e563245dc5d4d9d85d91f4326ab3c7c4551fa5a5f2b87b0c50d7359cc924a61cacbf94895a6e7f1bc5296a5495651afd0f5d861cacc92eca359c8f2fd378a855c9424d76b523c21e9d5c9425a8a15d95664b0e3f1b0b74e94655a4a5f81f521448b238ab29caed011e54a4552146c4a97f1754982cb17e3c8bf1254a51b5f9499ba569b32cab17e43aec4d8c65d95643a98559771f23c9b4accb58ce60a192a8227d6a9b0734397ebb16aaba18792529511face452b236bda7e2a2b5b19173d11e9ba3f4b14a5c956bf49894d042fd92b893e879972522d470b) (br 139 (br 93 (k 8 19 0x2e562ac90e2e57ea5cd49e88b5f90f4909d99a468d9154a51f45c845897e293291a4c9458c485a56338a643d9643e364a4c92252147d163b14a5396319d364b8b5524c12246932516450a19aa421269229ca1349214499217e7b69c87b2c6599c5fa1f1b3b93c46d4a5a9225692e50850ca45fc6cd54596419ccb46d623590e5f83d99632ca4659ccd52751b4598c22c6b4e9922fd5a579426d50c91aa664852afc52ac48750c7e27b37514d52e6ba2fd7552c5fcf4b127a94c863621c9356942a9121358d5304cb588ae8d693ccd0b5f90e9f) (k 7 17 0xc935c811dc0f63f92633a76668d84aa7485878b9368ee24c42ab495a7e87a36b54590f46cc94b84ba1e3ba9cad2c51512f1f608a4cac56906508d647a2d5ec305f516a760852972791ad926a86aa2ca926d7e2d59f0b162449275694a12b99a4e4b61e8dac44994ec92b5522a4c34852e12e87a9cbf21e4fa56b12b582cb)) (br 144 (k 7 13 0x11113755622cb50d3b22aa0cac4a5164a9294dc5896e5796a60976a92062b2313b4cd115da7e2ed871f0fe4592e518a34de6a948a0ccd2951ea632e5618333252a3918a325caf12999a468b61c1c5488935d2b99850eaec1d1c752452b58835c8b4e9465cb0c6bad65249420d3a3c96a5cb0e3e2869ba568fcccb515e6597e5454b8fa2d771b) (k 8 19 0x1474de373315f4dd3b4a636a3cc5391338da9f2d17eff4bc2fe17272524ea5b012369ca5f0725a97c3c91a5293a228f815b291e53a60a3e58b0d335763617e32cb72bcbf80a7b234a5272ecab47c4ea3e9484ea5e49d252999c6d533520e8fa3612e57ca5591e586455374a4a38bf2aacb8ac8d2741c2633365c6d1f053ac4ad659925a9722368b32ca32e57f0b54a833f05dafe168790f1334ee1ecb41e6a8a8a728cbf0a78586ac3e66a1b2c9b9fa7c30c7fc8d16114594d435d241ad166d9e89a9825acf4ba0ff45cf4ee174912d5023c853956a796a875484ea92c335461b04b3b2d2a10f49d1b4cd2954b2caf12954aecb5262a0b048aaba5d8eec32e562116c30d761a4b1b116ab26c911ae21ec34d972b519655aa423e8b4396235aee96292c33265f2b)))))
(br 135
(br 113 (k 0 0 0x0) (br 87 (k 7 15 0x1332f48b2566b1aa4eb5c9997aa7106a784a9ce0e1ccbd538a72b88bb08992553a17aa3d0d1e11542afe3da5e5b9832b53c8f63b0c4ea6c344bd29e6bc555b9190756c8b2f48335d439998e4fa8c95ab66b93620eb152cc726e8e1064da8e8b2f5771b) (br 93 (br 94 (k 6 12 0x2a4b5234b70a76596e730d747c9b20d0e262c11c4ad495195891f9089b1dd3332d471b0a95889f2a4f229d4651d5190b5420c9b9090e1f483284419dc9b30d46c7) (k 8 17 0x236870d5659494c5358dac4a2983051336b9362373324c58a9723658889967314a5b9824994e3695ad520a5250e58a74829628bc6e562366bccc8089d525624ce96276b24cccf47e0b2b9aa2c304a519647e229d2a647d315249b32d2ba8a8f1b2a295b55172111b5195a1629d22f1b2e5821aea1994828f258a742753158a9651d845296e499834ad0599a2f1b65895ccc828f26b90e8b29c4597253a3f21243176a992a91823d8a187ed51ecc12dcd6514b92992b42d333b87342d33539363546b415212661267d4ce869d658909f5454946f42d469f16a4e972509212434356d06284b728e9e20d333b890a9682c6c1ee9690a0b1110682adcd58f890a0a95c6c90a36486871120ab71228aa8d362452d484484faa7a2e45a74485053e94b416668baa596c7)) (br 96 (k 8 19 0x6393e4e825b1d4515d1b275465eb2d2301848b1f56749b1d465ea571309d2e6568b8b925c49a8d8e5eb0c237336596e4ad331462251ebd61ac41465e962cb99a4689d6c2f44d5614093acb99a562565eccd86a719689890a7e4993ecb17ac3588a293a479fecb53d1c3fc98c5cbd2764993a91c845eb1d969592128b2b2f4c7618a9b1c93c852b89c5427636c842c4b590a2c4a9732b16a53af44d46d2dd3a5a97ac761c7c24c415168f94c49a3d571ac9597a7b20d4e22d3e63831c97b39112b6b2951746b11eb118f0565854d253f09dccd9645b1d470b) (k 8 16 0x50b3c99a028ac4c5353c8f08fa2647b0d3a4f9134da1644d0b51ae451a94cb09ca752d8999627292c4d2b32e2a8d8c38fadc8a8f24bc3ac547947e7290a8abd07953a425c99e6b89d2c5212429512b53e2a99c5c22cb73591e4db1c3faf58630cd12f4929164056ec7898d72c461c7e3623c26cd64eb1cbd35ccf12b88a368f8ee47a4ca385ad446d4685a2649825483499124bc49c151380913484958ab2c9b0618087723d26a30a31ee671b13682a3e415966a89326d470b63932a9)))))
(br 99
(br 144
(br 113 (k 5 8 0x125524bb2c8da4a2a597132bc27d3a4897b1913a4895305) (k 8 20 0x1435d967334a4cf19e59996476672b2de3f97e51e9e1e4b92a4a9ce44f8fe4ee9f334e8b512b23c9fd08d5999069d19688a265230c2469624556959371127296c9425566d567c4d2f0b95d84e96abb619392be41d556d9585aa229296eab0fe4991e8b0d645a969d99eb30ea5bb0e271f106999394acb5949762d4d116ac38f9292fd3314b9c90661c7e271b1961969baee664f63626cd53052532e27174c4a797e3559f1951423acb4dcbb99a7632d25446560b588a5f2b4944452f95b0c5e952bb8f85492b2453acb28c1fd1d1d6aec10756088d4ece42734717f44ced826896b25898cb30c97a23338bc548d9862e49d2a57605493b338daeef28b92b49927b7892c6d59a88bb30c97cad1b8f88fcacc345d9f05))
(br 138 (br 149 (k 6 11 0xc12222dcc1a5a728d9accb16788a4a9c9678d9968710b0c960ace225b8b365849997678da5461a2e65a7e136c38dcbc2acb31c525304cb979394be9e495394f99f13) (br 137 (k 7 15 0x4e5611c48546c59b2d251565452d466721575196ec3344b59784296e5aa2c518e25b96a431925509f6496b2d929254bd59585194e4a96094128f4f2a4d1495965c53b4b53d1268cb24a3a5f398dd4c3f88b26c4ea8c5d1c48523e720d6a326c26d46b323e5e23c50adcab146bd2d64a274b72f499aa59625a8ea7299a2c8cab27d184b5608d1494b54ce3767152b49223a88cc953eaa9334de035d) (k 8 15 0x1172722725493ac11012eccfaeab668a7eb3a8d673314ba9a6617e97ccd3b8b92713a44cedfecb27e99a2ec325e15e7fa4c979767fa8c4a88eabf5b15cbb51b0d364191e2aca31467516abb5f8d1495174cd962ec9fb0e3f1b2364782457e448c927cbb5e9a250c9546ab8255925aafe221465596a54afd8224a5aa3654afc428bf2a546aba6eb6146c9284b530424592aca53115988caf494a329d17ed11465faa5970b))) (br 150 (k 7 17 0x146cf4a454d3744d2b929256a9970b2571f474859965dc5d19068a8335576265da5685c048fbfce325226d5b32c9296a68d0c26cffa1ac69310e630c92ee4a8e9371ac89275a245a8c4dd7e7fcce168b85aca494c7e2671c6d59) (br 153 (k 7 15 0x4d56932549222389134a51947daa27c7f6595d97a7447daa65a5e92d144d556958d5598bf4153d5d8a52329d2f5973912944d1d45d969791d51aa41674b2fd131c62297ad48ba2644d374752b85a3ec138c2fcff28ec7b0e5fa6eb3c4d262bd3f4bd173fc97af6b3a57134e939324a6c4e3e0a52a57e8fc15175d82fa2ebf57d733fc7fd0d378588fc152f44dc71b) (br 156 (k 7 15 0x518a33591f4586896a9d1fd5d33d56155504d19ac052965c4cbb2029299e89a7a8fcac4ea3e67cece316a61a969ba0a2d52530c2754d6896b11948834943449d9a9071313a8cb0e3e30ca324a45987055d85aaba61a4b1371c6d59) (k 8 17 0x47d0b4c50540438e366ac5c71d3c85a0242ce35249790b194d51112b9e922859771b4ed748896e978859c71d164914ac5f9c6bb17671d7636b52364dccb0b344e8e64a3a95c9e164ac6196a92c6e3ec11162a52955996ae8bd2a488a835d6658f61492d2616a1a76959c615661c7c8ec2c5a98692ca45aa4a5198682aece38dd4495a266590b47e3671889a175d38c9aa5271c6d3a2169493a80b454f45d5221689c448f38cb74bc4ad1d9491d8593a2fd175d9c71b5a91f2769ba3e51d31524c94751793c2d834b256658c132ca3859c64a4913251947cbb45c244c12a592a3c2ce38dd14445193fd3b6591f4dc8ba7acb85943959c62ed1f4a4459a23056b0b2171717e95a3f053fc8eb8e373f))))))
(br 138
(br 93 (k 8 14 0x485532dd3f27692b2c51d2990a4a88ccca2a5232cabac2c14e552196889829d4a5660b79f95e730ed7b230cb496529b8c14e5525e85bd1ccb4951d4464f2b0734a49d6591627529598734a4ab5e93d27acb216562ccbd929294dcab4ae230b0a9ced234dcab929212ad372ce231f13a9b824d8242aa56913b594a6c21967358465a7529ab864d15614dc42ca64a4dd614a494a76231726694a725a861a4b4b4f4b19592e1973f57caf47d7a4f57949410e608f6a95f96331163294462f1b) (br 70 (k 0 0 0x0) (br 87 (k 6 13 0x34423d163d8608f6ff4a49dad88f26447a4ec1a5acc5ea6c9193760a0ec309959937609372b02260ec1959feab17a8b879164a3689531b) (br 84 (k 7 13 0x41c5fc6c8da5655adc55966d72c229e72bd14e4f97e27c8b13b3326290aa32725d9622e9992ecb2fcb78d8cb20cb7898275973325d1b44d2619240a433325c479feb12569ca74935984fd754f1625fccc9955864a3a3ecfc3ec8440af546c1) (br 81 (k 7 18 0x13acb2028ea726b82fc7721c4f27ea612a48b2479465fe9c91e750811559fa72ff23e4699a16a7132b12729d60acc8eaba465592dd3946c44e329c8fa3253927eb35309164a737114164a329c9391d955474faacd9c13e53c66c6b8aaa24592acd7582bd0bcab28ca72c19189da3a27672c127325898a5b051383c844a63ab4a024cd0746e72d1) (br 78 (k 6 9 0x10188ac29c932c31329ca0ecf0e247a36d10819588cab35d0d28159a2e225191d539908b34ad212252ac1) (k 8 19 0x91b0c4fb2c498995596644ccb0734dca78b9029097a5ab0c5eaac254834854e58956254751acb14facc5f9665599d8333099495661213a962b32ad832717a558c1156bd1565fb44959af175ac6c1ae4fca5533fcab1c6224793926d1330d3f838932c63644d2330d594e4495b92b27d3214e6196e5a96255af49f13341d56a2c845166717102399572b1325a96e2c5662648955c9c42c9f398b330d027fcfc475571b60a2c4451bb491b9c9174ad3216753485174452b12b8c932445929cccc5ea2e7f0398927fa9cbd2c5963247fc64674e5673f0b3256ab8c8b345d2b4c84ad164faad1264c9d1b60a448d91d27cd7948922c91b4fcc32ce72ac93218665956bd2b23fd1f52e7eb314532666859968dc5c49d56a2c858297)))))))
(br 96 (k 8 15 0x133232b147c2bcab998ab588c335cb78f88f95e9cc15772b2050b0bb47d1641cbb42d0544e6611da4c2d1f2c49d4caa425cd72bca344c99a4b075888eaacd785976bd13a5da5a16a8b32c9735c5f916bb85c5c9598645a4a14e92aed2b22cc326692a8b1b8f85993aa7a6f3332c99cac45c7e4e27e57cf4bb1966ba9e9bccc999771b0cb22c5cacd772704faecb39993d5565613a5ba2c952d6371f88898a733346cc34bc93caca718697a371f8c95750cc332d3746c9ba7b1126661c7e2e2ac2749f2f59661957330cb30d1b99d44619974709e9cd965187323655a5d86b111d6598655a562acc34acfa47a9c618c38dc7e0e4e4b945cb52be3a93e22cb35f8c32fcfe27513332828bb1a95a7624a3fc9c9746e8e052249136922ea99e861a24a9a8ac420c5e902915583faad3b4f96e4cc9749d6661c7e2721) (k 6 12 0x23f2129290c5cbca8650a3e4cd4365890afd1f3e93d8baa4829056197e5e96a2fe2ee33249996a52454afc7f8b85f9aa65aa67e8f9174fd1f458b547d7b0b2968291f9097e4862f11))))))
  · exact (br 126
(br 93
(br 143 (k 8 16 0xde28cbc6722c8f43956d10ee43b0ccb25e9d99608ea5b44cb30e8e1ec6898637a8e6b2c4ee2bea395ed122cc343a7c2758630d0e2969dad6d1142cb30d3e970a584a665a86f1845094b0913f25658af2c48725c9d27c7f6181ca84892c5a2b703f63d5f4bd233d8b514b253456e294b32e4972748b3450e3444bc24b51b48b4f85c9069d2d482a8586c70a9928b1c946761d518984398e4fd5e0a8d87b2ac9f458a3a1c7b2ad238489f18d6abf) (k 8 19 0x10d53d21424a1a1aa797f1b11e379873b27c436ae5f90d34c6894f5757848953595c65a90868adc2856f3116a8f21c4c4de2c4b7525a2af2fcab90e57cae372f1a2508508875496a8f1974f1429f0a127eae9dcbd8e488b522ccb5fc4c25f413454f29f3514f4e9725ac852d63abe18f2f22e37030c1aae48abc4d5b643a9cc72fe1a1626f31d7f1b6a59634f052b6c3ba8c875ba46619fd2f0a363a3c23d8e97098d7d9b25c98c8db65155b5886f5065eaf0ee2bc696d8de3da4697afe3690a7a55c9116abf07f53d6eb7a5e152c719d1e4ba862629c6dc4e0727))
(br 149
(k 8 15 0x46d0d4e4a940c3554249aae658d093a58a8490d9cb38d8ab9a31b1a34997897b4ccb52d3f4b646b730c5799615f099fa1a59d5728eb3cde3632d37898d3147372a6165265ebf1862dda2a3851d5ec36d8af2d46f1ecc32dca35f8b52c4b930c51afe1630d572fe2681c9c5a8ab90ea3a4eaf2d5a2236b5abd8615348d0e9d8ce2a68eaf65890962c308348f26c085b2aede93a72af09f2bd23619729d212a796a4cd965caa56e1cd4749d391874593284aa451d2f8d93e85ad57f1f12728d6e5796647d2344d7227cb32dc59d2f8fa4a86a12af689b623f2724d490775bc9352d0d96a92a321291ad697a3eaf5f829cbf84a8d4b22d1f40ca09a20fcad84a3e81abd96ff)
(br 86
(br 97 (k 7 14 0x1428fa2642c9c2fa7e8f91e0e693a74856797f1b13f49c4b1ed1b32e3e4f94e5f9fc338fe4397e53a4447a664f97e8b13b49e3e2431f33e3682842a4e8da52952368727293895214e248c8448d3b3990a9cc160eaf) (br 101 (k 8 18 0x27e66539fd1b40c29d5390a7621d3d9283f9069f2948d2a6b721e3e2af07424bf47d334fe4610a952849b234a98d868c7dfe1a31f46e06af13e5397e27cdb3fcbf57a2c36c8da4aa52355e9124a8494e459534ec4c59e5f96f1b41c8fa0e8d9b70357a5c3793711c5719d6715389d1d0b40c4a6f2496aab3c1d9e2368190346e0ecf3f894a370751d0e24a90a530742d034f8998ea94c1d035384393f0740d5e44d7e2f2a1c950b4c50344dfea3) (k 8 19 0x1071b6ff29caf09529c8f939090d242927134b896926812a54612d204ea205354ec85138189da14951bc99099499d4811ec7f12a8f13340952a38d897c949d9b7270d7214153125e83c0c20b374a6f22e23f9ae4a98c6c81a7e9d8b62a281c852f8dc7d5ecf0875796a5184be367fa173712b5715e51a1c518b657a732767849d9e4391e4bc6d0b3fdb6b313e83946538818b6269bd2d12a96b4499206a367ac41ce3e96926428fe16c932152e1b71b424ff23f135a892a631b3fd1f5789512aaf2149768adc4155e5a94646d0511f5fe6a42a0a9d057936459290753aa44852589ad59eb9034a64b92463e25c599164ac6d269688d9ff654d44b69693a7e225168dc7d5216a4594e935184c5b651d2691a5f1b42445ab66dbfd5ebf)))
(br 79
(br 129 (k 7 14 0xcf4dcd52e4cb29e5a972c7053a82a928caf2e447ad58e14ba1d3d3b4f45ac4d2f67c845a9722c4cb2e4c7909212ad3d2c4af2e4d597c1ca1a5e9ea6f2d172ab99e9ec2c5a90b2a4ab1134b8ee83a8eb52cc45abd9e266af2ad962d4af2658f1f) (br 137 (k 7 16 0x19e4c9722dcdb2e4c333d6a30d227f1625b9869d212528772e4cf2fd6a2d4b930cb74ea5c61952659052d57e8b19e1fc35155551d4a59ea1a52d3f4eccf283474de629a84da7647ad49d96ab9908a5a4c4d4ec8511a449a2cb9295747d3b97b1c4e5314956a6589b962cb26e7b5b89bad4b79798e2d4b1678cb4bc695fb4c429072c4a53fcbf31d9633d073fd374c526a3) (k 8 17 0x51973254f5311525a9732113d55d3b90a533f53c16a51952851a4a163cbc196aab1e4b37242948c734ca3978854eccba7a6ecf2662ccc32dd3a30d8e2ad3b5789716a8b16a54a77332d6459969db1c358919d90eaf848d52fc679869d19697ae65592f9dabc494d130c8ba58f6658c39db1e0a10e8b19e65a5cab8b9294b54b8a523a6e58c875fb1e171f14b9e8af31e7223f6352ca3a7f791727121e4a51d4f52d1f85854963552c69fa17799b8a5a7f258691f52e6a2dcb9344c32d6bb848abe771f436665246395f1f9786396e67986931dc678b963c7c55936af04d4f50b54962cb9087f16a9717224d9e61abc5a96e5ca8c294b52e452aa6c69cb1e53070b569946344cb2fe1a16a46b44b9838cb2dcbf43533848af21a85b4cbf2e65208b57b44b952cb715ecb2fe3eff)))
(br 156
(br 137 (br 72 (k 4 9 0xd15a94638b3cb123ec30e28fafca9) (br 44 (k 6 13 0x3badccf2fc25c8f25493679aa458971fc8b619a624d6547d7eb516a43a4e40cb16799624d6e5fa8c1c54a2d4b74c9a2519654f542c7) (br 58 (k 6 11 0x16acf28c22d26379b69799ec708f639fe51962a532c4fd4f23c7f49d1f33d6ac314a6a88b1c4d34c92a58946bf) (k 8 20 0xd51275a9a651b3ca9142689a6b5af6a596b3d9366dadc5496251b2c5bb0c6a5614c552689426191622cdb5a946c723e2c596bf09326ca367956548d528cd35b9862849d2a4a31cd8e31cd328d7e830a36788f942b5aad7b52c9b36d6e28d96618a12a4a36397e156cf2dcc316ec72fd061319e4e95234ca35b84ab3d6a618a928d8e5f851956cf30c61946c723e22a42b723e49afd062115747d6a5489b36d6e659862647122cd130cb528d8e5f8a3294ab2a4b731cc32fc5a93a398e263c7d062f0bf549a22656a588b15453d4a94219e5fad45fb4ca931d063d11e28c93678cf5496b1ed4b26cdb5b85baa4d365986284b5142c3638cb28d7e156cf146b709354b1cc32fd064b)))) (br 129 (k 6 15 0x31cd108f5a9265594252952152cf1fc8725d660ce979276b5ecab5785492ecf2ac55abdaa0a9679feaf2ad9633d2f63c7d0505925491274a92c53d678751649d21c4eaa53d63996165ab21) (k 8 19 0x4dc5b97e564b3c8d3b579594f4bf63c7c4ee3e51c9c36cbf5653d9293d99a96494a1968b52a4a1949432fd4b496462bc9715e55a7ab3b3ca50d157acca90ab58ace97ad467d2ca5906b7276a5b54938b54255ebf0d1495094ed5ecb8fbfd211436da7a2bc57b2cb52dd4b36c55eceaca96d330cc74f64658c871c49b1b62c485ac953550b1a5ab27d10e8f4f64a97845abc9db0ca92dc5653d5a55ecb13b57b3c9ea5ec78f847d6acf16226a55ab76722d1f29d9eaf2dc2dece2c6b29e9b636d6ac3135494b53a85094a9fb6d594bd3d2cb1e4e342412a49d244b10cb58b82591627190c1c19e47986b12a64a50850952cb30c9eb1cbf2de4898e99cdc9dcfe4648e5f05)))
(br 163
(br 72
(k 7 14 0xaaace8fb449927414a45c9c4f25d5e12657a949551afca10895f9aa50aa433cff47d034855ecb25a44c7911654afe4a13a318d23ade642b51052559e24aa2b3ef225acf6992d2f2af2a57e57422d7f2534d515352d5a8951d55d2b2b28cb2cc954d4153d4375236ca334ccb44ac44ba924a893c7d5e29292a5ab55f93641d2d20eaf589425393ac3)
(br 58
(k 8 17 0xa70af839fed336c4a932448af28c4c8be8f11e4e8d27d5a90d49507047c856b0353b3c12aaf26d9e20e97ad503539a6d1047a5caf26449a6d6a46912263134bcdb25aaf5089b2b28f2bd4a26e92c6d464849ec8d2f2172708d226430353b1c818b7a94d133cd52349557b2c46d21415072428dc0c51c4d1f67892a629eabc98a74d3688d32bd96b1047a5caf5a9a24e9274a9362631336c9e9b6af50886abd075890b33cc753b0c578308f21e8fa5392a9724a3e932a312eaf52861c951b4852347cff0a58fc4d6a25d1f23eaf32d62bf)
(br 44
(k 8 14 0x24ca716e5c97e65a8d030a75756a8b2140facf2dcb930cbf5a996971469799e4794e5a9965f96ed3097b4c96b3cbf30e3630e762372725cb63fd036d996af081a64a329d725a942c723625e8549d5e1feaf818bf186af458a1294579136791b44d7e68ad4cb4b842b3caf2dcb9354bf32d46196a5c1c5b97f1340d0942d2d20e99a268597e97c852920e5fc6da61514c9465794eb910a4c8f25794eb52858e83)
(br 37
(k 8 16 0x35a4d2d32d1f067c6d722656a658cf6191b47d6e850509b48d579161b47d235466396a22c50b1cb54288532cc35d091a168996d8e2be7e2bec62bccb15e8f2469326e365cd373fcbf5188da7e7fae6cf458ff48e66a911e2e4a128cb56391f5b98618e5bc7ca35fd2c6190e5b97e2fcdb29cb7355525193b57c9c548a32a58e47d5f031164e8cb5190748c8397f1b47ca92369dc9d5e21b1b4bc92a43274c53d13bae8a346c4c46c7d8e44d3b20f334bc41d5e5fa5f1b212ff42da62e4c72bcff24299a370747e0683)
(br 30
(k 7 14 0xbf2dc5b97ea32142e4a18d8b69d877659b6af11b36d6e14eb76596233caf28ca75c8450543523e6595e951957ea914e2068dae53228caf29da21548550b1c254a13b8349843928529595023795d49565428a1254a33ead4658bf8fa0e5799e196631dd6e4f549242a4a7a91d9d5524a7d434a1ae89aa4b1f4f5311865199e57da70743486aceff949035ac5f9870b22d4e16e6197eb52a44c91250b1db683)
(br 23
(k 8 16 0x17c8f1bc81a46c724681abc46d6352e0e99a2691adcbf16e53a0e5fcbc57a968992f4b606cf0bf2961a56d4953e3690a7a81a1630cbf89c9c93a666995e81bfc578b3abc92b1e5232c7f1f16e5f8b73fcbf2768fd2c7f97e47e97812784bd425a93eba1dd1f28ccb1976f574c214eb9284c332cb72544aad453a7433e3631e468f9feaf428cf2bca72fc439b70716e65c7d0b4b8af1b6b714e5196eb9116cb13f8f9965195ebf28652c832fe269ba5e17f1b52d3b32e3e52d372fe16c7548a7354b930cb72fc27f1f5fa766d9aaa9226a30bf8d9b6af938cf26cd534ca72a4cb14ec72be0667)
(br 16
(k 8 17 0xcb246859fe1ad9e9936c2d532d515226cd328ca75c8db57996930a12a49726cff41cd328d72658cb5797e871a25c8891bc791f48722ca329d9e21c9534d1f2bd964b4cb2bd7eb10578be97a9e5fcde3686a6293a7a53cbf4be2652ccb8fadc5b8cf6397e57b0c2d5a62bd9e65851c9d7e1a6631dd6e4bc83a4663a4e81abc5896acf3feba0af31e3f1b2ba4b953073fe522dca932c67b1cc32fdb6247074bd2742cff40d4e83)
(br 9
(br 51 (br 170 (k 5 12 0x14b91b1ccf4dd334bc6595e61c1d0b0a332cbf89a1684a5a86bfc6395f1f23f03) (k 8 17 0x5519575594d50fab52628fa86234992d496a74b1ce94c5c95e6393a508d5414854950b548795a9214173a6926e93a4a9ea6345152659625a97e952aea4a3f2f0c73555224d726593358c0c3089d6050a19e5fc6d33549334b8894a64e2847d20b314351f1721754d5a925228aa132b5329aa2fcaf8289f0e2e4a12d4a710a4babd2725aa0a629ea4a85aa436d6a82e1c308da4689a526ca414854e91294e74d25259d23c58a847d4352a55d2d5251f978af28c95284d534cd132ca71428fae44c94e6997268ac607a911ab2a0a23ca120b3143457c7c5aaca6aa0a11c3889b54555d56517253c15251b6b511a82e74d22c4bf2d52a4b54947e5e2a4cb20ab2b1cb181e34a1a9632cc32c4b78997e2271b979334952f83907858869732526697c4dfe29ec729caf2dcbf4fd2f9188d916a925c46d2e3e2e4cb2bca72c60771)) (k 8 18 0x11b42d2f48523243855b490a9ac2adb135243ec942bef220942a4c34bc9793451eb3cf45889a9ea533118e2751a2747f1f236b5996bd8c633d16638c76d8ff2dccf31c63a531fc389714ed32bca934889a3ca10cf839f531ad92d5251f978b14f4db4a48d4a86a953134b52742d1b47e07a92ba818a5a07072fd2f33cc7a090725eae91a6d93f064a55db688d916af40c9d20a92b1eae2c4bf2e4d5344cb7f8a12435d2344be0e7fa6329699232af0b40d4f8d13348d2f8397e2270367899c95137f90d4c53d44d036389d2363f7110799a5e9685fc4d094b50d7f95785854c4d2d42e0691a3f55))
(br 51 (br 170 (k 6 15 0x27ac70db32d8f1350d3b242cf4dc8994f334bc6595e61c1c16a8f4fcbf63a6e97a0f0b0972c4cf36ccb2fe2685a1296a1aff27e6395f1f23e6595f03) (br 184 (k 7 15 0xa1a77254f49ec852d4c5332372f1525197e5392e83c2c18f0535642a4a7a83a170308f42d09434b992bfc2e59e6192563a0e7f97f1308d284b51dcb94f58e52e5e2a60f230a963896aa636578cb2bd2ec0868a123f2369631cd52be071f) (br 198 (k 7 13 0xa1293794c51f1134794241662868bf32caf8f88fad56517ed541423872ca4e9655a90a2344d2160b9d1aabaaca2e4bf828a992892c4cbf36d6a69236a5a166dcbc47d6e659524f5294356247d7e5aa5446d1f82aca4a9ab03) (br 212 (k 8 17 0x658fa47de44292382a849ba4e96a471f24f3105d115524c9a25c93115f1f5a925429314852342d1f8287722dab871aa828611424ea1436cbf8da66a908d3090244e0442ef64cf1e45a5c9d9b72729acf9d26221527bb91a53a5234498ad43eae4a124ab293a9e9722688250a62a9e4913354854945fc170e184851b48d13442a0a9d24aa4d94894a73a69292ce907478b1508fa2c61a9525aaba928f88fc6d6b36d5f2f1215794e23f355249391653cf52d5c852d9f3519f0534cb93456303) (k 7 20 0xfb792471f50c93cc41625ac956d4f4d1478bf32caf8f9095d505a1a1a68599989421525c963255d565354b508e1c6aa0ab283ea62b92d496a74b129e74275aa128aa224bf4f60a9290a4a4a15e49d5a9a4344b992ada9ea6eb392949d4286a63451962dc41285522bc8b184a92756233c41284d15a97e9515e96aaea494b8fcbc14ec73555221c3924cff5c9964156303))))) (br 170 (k 5 11 0x1134c483a9b3b227334bd2d13389a1296a1aff2af0b0a989a5a85c0c63a5ea5a672311b1f) (k 8 19 0x2b71b42d2f48d216156d1799aab284a42a6b0ab6c4d490d11351e3ec9432cafbc88250a930d292b39a215f795251f3d0c2294b55889a4867a94cc46389d4689d1fc7c858c66598e4590b32c6320e5b97e67a3f7b19e8b14ec7236dbce8ff2dccf226c718e94c7f0e2d4a72bc89234992845789a468c29eaa4d21fe898c33447183a3ca10d3839f531ad84c93a5497e53b1d3328cd324eaf978b14f4db20e86ca48d4a89ec853352490cc52d49d0b46d1f81ea45fa3e8390767a5e33c9d20ac723e4be36af40eae2532757503cc9214f52f18f2918e8d09edbc19314a55db68b72fd2f33cc7a0889ad4b114657afcb9354d132dfe21490d743090a8d12f839fe98ca5a62430749c5fc2cff40d4f8d0b932cc38391348d6e5f9254c53d44d03639134b50367899c95137f84e8fe3f71)))))))))))
(br 170
(br 65
(k 7 11 0x26633cbf89cbd0b40c266b5296b12a64a29325979571533342c58cbe4208757d5c5796e54ccd4b91c1c4bd3392a6216ed336cd52fe264cd4b91bfc2dcab9988526697578af32e062bcb12d4b92fd52197571ed8f1f)
(br 51
(k 7 18 0x4b531526164be0e90a262be3eb508f5a9968523e5ab44892344b89757946b10b32c4b591a3e89986a116257a544b469c856a10368abca329ca12a596242a2a5acf15ecb5891f5989734ca32bd7e20eaf61a44b9)
(br 44
(k 6 15 0xc08f28490344d1fda861426f23fd1f44ecab514b4bd1f25d6ad12248d083b2d465792eb12124b535435093ca849516650835472a89632123e91cb4539a261c956a5749740d5e2ccbf51a44b9)
(br 37 (k 6 11 0x3cb4c5a996619fc8b16a8540c2164696a428fa06af16257942599aa6597ea31234250344d6a4694644d1f50b1c89a062d5fe538a35f8ff40d5e242b528ccb2c4c383842a0646abe3e91) (br 30 (k 6 13 0xa34089334932b516a8516ad12242d6468fa26a11a29512d5796a51a42b11625f98648d0327a86a5b1f4955e2fcd55482ec95215aa44b9) (br 23 (k 7 15 0x3fe16839074250b908bf26e26918992be3eb516ad12345195e4bac42bc852d6468fa843ca542e8922a8990bf2be42a8a1240e82a6ad42e9266daa6f22a4b14f495d488190aaf2d4a36885ac7d0da491f4bd4291) (br 16 (k 6 12 0x26cc23c932b516a65a14d12245794609d2eb113d4264630e26a12545997e20aa736c855749740d5e0bfbcc8408c952d344a15a8b12ccb515ebf5494691) (br 9 (k 7 17 0x30e0e1b7034250b90a468988f8fad45aa3ed12248d11f5755e518274bac491a262bcb58fa8451a54579462ba4ba06af28da24c97922562103bcc842bef3252824aea52d345495a85fde46aa255248d1316b1f50a44b9) (br 72 (k 8 15 0x9697990ad48f9b667acc47d2d4855e5194e54b2cbc91265ac457b0c4852fbc912a4afc86a66978a9838bf2a4af91a068985797e97de4899083464a33cbf96a42b5276af8fedc495215a91f36ccf598895892147ca92c5962bd8625f792257e24a90ad454b2c6996ab12ccc31254bef244aff6fd31215a946548bcb3ccb589666197e10a54c8d034855e1533340c81a76af8fe6c30e0e97a16818bc9130740e422bc5f902a98fa2763) (br 74 (k 2 3 0x121184a3) (k 6 20 0x1254dd2f55d4189a62819258587fc954184a5a4bd4120e89e8434de64229d7f3fcbf2be4625c992be3eb516647d6ad1234891075191f5755e15e274bac431d4b214b5918af8f863ad4d530e26a1)))))))))))
(br 177
(br 58 (k 6 13 0x5aa9c870a3679a2b132c49d5e4394ec324e4394ebf1424c9465397ec715e5094e52946206cf36c873fca734d6625acf2d56223e8d9b6af6588dabca7618af34ca4ad57e91) (br 51 (k 7 14 0x2272f40d0b0a3679864396e44d7e57c9c678fe21d5e97c1c86a0e92a2681bfc67916819035793a2dccf4ed8f1f0a726caf5a8af658cf32d62206cf34ca75982b257c9545bc92a82912a93549695ea4ad57e41d8691) (br 44 (k 7 10 0x49c97a0f1b40c90a3e24e3681abc33d5e53a2c5f949496368990d44dfe83a8c99a76d31265395e29d6a21542c713744d215fa0e5390721a90c9d5d1128540d5e2fcb324a5296682ac54617f2144da691) (br 37 (k 7 13 0x5ba272f40d0b16e57a5e9d8c72acbf8999e2fe1681c9c86a0689bfc818c314559b39671446a6a9264bd3b59cfa4cd3d4bd1349c7d24d4231cc386c1c40d5e4593a18657a74a163c7c1fc471dd9e438cb2d4d328d7e49d033fd5e2d4c38388130d4e91) (br 30 (k 6 10 0x4bd0342c8da066395257c9c3592f4ecfa4bcaf508b186c1c9390d92a26ff1035791632d522648b2858f1f093c353d41525579a62c4bcacc53b2ca135552495212bd6a91) (br 23 (k 7 12 0x956da7685a2681c9c5396e5fcbc57d2f359033e9274cd2f8693b4f54b4cd274bd430721a9e90d92a26ff0bf5a9165493a33cb763c7c4dd5749c8767a0e3f893294db3fd5e14657c9d5711c875f893a6e99a5e90d748130d4e91) (br 16 (k 7 11 0x16e6797e57c9c2de368993d44e072f1274ed333790d67a5e14b0d2855f0721a9e8af92a26ff12740d5e459524e8992758f1f049accc30eeb5678b32d5fe4950d49cff40c21d27c8903bbc7d5e46c8b28caf34cbcad57e30d4e91) (k 8 16 0x17e57c9c4c63689a072f0afb3a1a3e943072669391657a06ff1272a55e819164bcb763c7c2dcaf17f134eccf40c5fc2e4e0bf98c6d1340e5e4cc89a3694d9c90a527d252a125299a5f0d8393d0d72544dfe22c65aa49d0995b99e97a76c78fea4858af4bd3b1525fc2d1340e4e59c7d23689a5ea126697c360e4353d495137f84aad48122ca92743db1e3f8d11340ca742e5e4951b0fb21838a92745bb1e3e47d2544c89e246b575ff7111f147275dd6724f571626598677678cb30d0e19779224bca92b528cd35f91f4352740c8fa06ff578679b669ac4b515ec383841e4a90d748130d4e91))))))))
(k 7 14 0x2464be26bf23696a6697a0659d2f89b3c20b57679aa6598630cee2a50e12ab532cab284b32c4a52a52e2bc96aa57f1f266978978fa2691889a5c8723f67359255454d5053d40d0916313aebfc48d1b47d2129d96549214956a33d052d56233cae90a4babd8707)))))))))
(br 129
(br 87
(br 141 (k 8 17 0x14f2ce59af29acdca3a6f2b2833129a9ac7c18e83dacba1dc6322c80a5cd3a384fd464652b7526225b478fc8495a7263c14de4e51d4ae6acf12b58d8f66cde9a8b7a3f412828b2cf5d137639770912e9bd3e8e4dd4faf8528df415741bc9952a8f4f97a1c4ca82808515758ca833b28e56cd53983a9e4e67e958d128f67314b39ba625dc63da4b95fc8d8f80dd6b23a3e98a9e9f83f4b0471be8e6391f83e6cd3242a790e82a5d9e931098f844a64a11bd09639625a92724d1f6897228e63a4f1f4c5196791f2148f4bd76db) (br 140 (k 6 11 0x2fecf2672d2d6baa9ab51338faea93a6f2110a3cace4798a4053a2765599f4b59c80dd4a5acf5d5a89ba4ca3b3c9f2ae430720e6793790a5acb) (br 142 (k 7 12 0x4b521424b520a26485a2aea2b48f5a8a39694f4ce432f06dcf52d9798e9389a96aad2663f3927e4e52d4865e2452d4263e3158ecb1879d93b4bc9f5cc8493f4ba389f4fefa1ad3b25e9da7ed616a84a4213daca321d5628aa5ced21296c3afb392733f2731f4994b16b214e66b07) (br 144 (k 8 19 0x20d9b34e8e53e9a9ccac95a72a314729e56cb15a65cc4bf8db2ec1ad4b2ee8e4b89749aa60956ecde6755b56d6356724784b93f6b4d55336ca7a834765c7cc71ab270cb37a665a89d9b6a72d66228e6f14fa38ef6b2d4a795cbc4ad3b1aa6399656d04b529e5f3708faf4b93325eb14cb1728704ba5916698d6cf08f4d8d65069693a3853a4ccf27f0626eee4cd0911635b0e69b3ca3a3ea79bc51d16ad89ed1cd693b58ada6e8fa4ca5b36c39a6cfa986f33cd30c537a6653b2d4b0dea5a6e5e16a91266a2a7a9aa9697a6e9f4e55707) (k 8 16 0x15aa6cf52b3545996a6386d9779320a6ddfc8f0b5a392f6b56863b44b51a25aab533131679725a98e9997899932795344c9333465a82a149993245aa443a6ea6833ab23cd552d1b73d9ca44a08c7b584b95a9131e9b096587749c5ac6129b4196932848595de72910614e5054893254a139f1221fed77b0874be5a9a9b427ed6a99fe97ccc47a5e55ad5ab1f08b67a5e4ed415353d4d55625e556eea3ce63e54d4710ebfc9e1307)))))
(br 99
(br 131 (k 7 14 0x23c8ba842aa91404aa4e4ca555019a9394050aa925ed112f8b9b68c893c049f54a944094a45d214989b4f84db6c1d5892e93aa6a73213d84fc4d2f136db4c9454752122f1b34d0ab523e978ea4e93e2429a9d42f0f45910a9f5a94633b1490ac68eae4484a32a9395153d4651d3c93d4bc934ecce69a36bd) (br 101 (k 7 15 0x12e4d91f3927c2bea3a7c978fa6e2c69f2444fc4d2d4851b97853d3f1f4bcf68588325c89a4282a7e2ea9091438a51f48990e851b4378fa794f9362727928a915088b8fa9f549414cd46bd05292f17378f622ea0a12a528cd14384862e6f4253ebb09b9e45d6724895296cbd058ba321e44dd3e9c976a924642a7) (br 141 (k 8 20 0xa9152505095d9a25098a5e96b4d25e90a0a6d867c4d494c51f50cdb4788ba4c7b36ccf15ce44e9224989152936274c52849aaa449a26b52f448a951e3506f25d76586028ea9a0c2208f2a52f4a99c8fc8b936599226896a5c97a4d55224448a3d4a491664992e2f90e9392f20b4f21c4e535a3a5e67c4c97c9d1e5312f415355292e405524d91752d2726b1f44c96a3aa6c0519479745493626aa9344c52ccbd4799c25e84a0aa5acd4a2958a5097a5c9c42f4a53e88ca3adb44c4dd2f2114b2f26d6a4bd058b92f1e513415a28512f44cdb5a90e0f32f4148759898d15054d5522a3471b4752d51d5ca64439b6afa6e52468cdd13978a93159ea3) (k 8 19 0x49d3113689b16b5a771718a8996b1d0a96dc7c548bd2956a29cd10de5ead69a45d1db08bb16c9b52d3b36e721525096a5cc4c4dc5d1f47532274c527c4f902b52f4a929cdb0b248a942d4b989a1693a2e8ea64924751742c370d6a59b67344c8749c9929939176a926aa2ad48ba3b2d484ba0d64dc5d0b1524897a62c851f44c89a3a629425397299338915148bcb5213883ca5b1747447687210dba790f1f06f2062e9a9b68fa3a993d91d14e5ac848ec4d1f2166de4ccf2ba82a8a8ea650b2f19e4f833eee9d937214250b46527a1943af90b46513ab92144e6e4e42593ea9a76b5937134b496c9d0b266a0aaa9bc865ea3))))
(br 93 (k 7 15 0x11947e428287b43b54378f647d0ecb26280c6c43a8ec7aee24235d1cb1b591e5597728e52921b5b556155c9090e6ad0c44cb14848765ce426d3b37a3e2e03586e9d9bed6ac86f5646669c5e5e6da7ca327a90a125193d4865e25cd30d343b2e2ea7) (br 105 (k 7 14 0x172529529f9626584b5475e94a5496ad50de588854254a2c55240b2d3e152cb2ccb9214b553c5ca2a5e8e94e2ad965489b484a95e91d5c96a4bc909015aaad1f07242264952751e4587d1dc9523d3e274b523c4a89f4eb556627c6aacd525388f254a72cd563551b41d7242d1911d55a8e4190f0710e83c6d62cf10b4d51944daa27254c5d2d4d50942d196585aa6b134b65eff) (br 81 (k 8 19 0x1ecdb2e44391d5391b18a5a91b4652b1b94e4bddca19aa95a128ca373b037266679d92c59a1c264d15898a8492b4254d4bd1b25d6b13a388c8ad32e262cd0f47af92b42495c6c90cbeae2369da1684a5a8c91b32e26970add4db319e2611c962336d2452b9dd1c95d5c9da568ca9e7e595350ea419135254356935959194d63a28297c6d134657942e02b50b634437256538b67923cde46ee646d19afacc9c8ea41a3a95b164ecf2428ea368c8a74cca5588a72c5a246d091268f29c5092a4653529b394863623aa2aaa5b63d213c9194cd2149d161d612147464fa8327cad4eb3c9b5a843c9c9ca8f1d46497c851b5e97212167ce48f11b9ca428ca6a7525e8491323d2f90a7d5509ccfd1b1e56a2ae131d62c1c9693117b3989a4e27c7520d2b244cb8c8cb31612ff) (br 78 (k 6 12 0x132672b56627d2b58b3c4794712295c6cb18b11e51f070814d64225e2625d2aad1b658a659e2657227d4b25c1e59f2111e4fc4c6b2adaa1329f23d1b4ad8ab5) (br 90 (k 8 16 0x3fc5891623cad689726aa1223d8a7faac4bd2152daa41cd53fd56355072b572117075ea7c2651b4ba3e5c909214993fd3edb10952cdb2d91336d4b256c60b145a7f1f44d09a69662ac831e4b31029aa8e8f14b479742ad6b4d51e7b11e85978812641ad2e1acb64d4e68f075475014b9ec4b9fc404f64c84bac52152d1e8b0db4847b4baae3ba2e93242a5ace361e44f9572f2ce93a2f13097574ea27c75bcc85aa2cc8f25a42d1f44d213aaf2255131c94f256029755c8992a25db690c9c4e6264aa5f175683ca422ddd42de1c4d4e65bd27358fe2dc6d0911345c3fc6d219c91345d199d94b46e6a9314b47a2cc38dbab9091e49e1e4fe485169f0db45a12ab83b3c688db2c52f42517465212428f23a93a3290af4b983884a5498a16db4855aa7) (k 7 17 0x990fa8bc6c9ac1c22d3e8388b27d9e41d4e11e89d5c4fa02974fc770ef2f4dc97a3f0713284bfd56cb0674dd2f4f9368ba0e4b884932971fd9e45d2b53ab44793212b1721c994255ab325645c8726509568970994bb3cab65b5453a2e2b49b27cab6aa3633e0e41ae40678b8fa8394a7f8fe45a7c7fa3d962b493c1d4ebd))))))))
(br 105
(br 141
(br 93
(k 5 8 0x478634ae5eb708f93cfc9710e4b8f6bf12e82a7e2dd6290a5e25c6912e54b2d7f17)
(br 149 (k 7 13 0x29657aceaf9455465eb729e97d1c97a1c5b889aceb7258c72713725b362d65e2ded6bf109b397e9307fb389cd3d6f8293949c65aa57e97c5c439265f8a115ea9274935b9393894b4bd134c87721c9342851c9697e6c9315242dad46cf) (br 128 (k 8 18 0x133589aa50d1424675ba8aa1669528cb12fdbb60d4ba2a9a2c499828c339145264a15b996091abd323ea2ea16393945d7a85165435296150a5352a15f3948d3b4360a262a0a0a9920aa594d33a2aa420ab7ab895a48a91f45323d4251a7624c37932b7579a22dd622bd669d1395fb224a5414c6964e56217ab74ee2615ebf2c49da8f6752e8a4a53929745be931525454e519ba85bd74aba9ecf31d0745eda4e5515254b297414a5192ce588b1c1aeaa5d16ca54499a63752ea42d154b8ead428d6e28d8e6785bad57f2d) (br 142 (k 6 14 0x2c4bd2144ba9642d145792a4897a50892284bd254912a8bd3090b39246588c7a584cafe2e2847b4bcbd4ee26b522f2111718f434dd6a50c252d) (br 156 (k 7 14 0x52c63c1459a42099dd966bf59d2127705a1c5d2f12153d2f8bcdcb3a7e2c50e705ab49d4915f7f91abe25cc72d62e2bd9e14293d3c8290e2d8e29ba42592756f070bf9785a962a167a771316f4cc5f907652762f31) (br 65 (k 5 12 0x1070de20e931bd5e9da1620e92abd1353c8f5b97e939135250b53e5e2fe2f47) (br 58 (k 5 10 0x425214b42666a11794d753511392dd56a465179686ad75292964bc952d24b3590a1347) (br 163 (k 8 16 0x2245aa5a611349aa8a92ca496ac56510a84a0a4954d514b590a3296dc492889acf5d5d56a4953744e42282a9344b52849584a5ba917992ac2b6acea4a9e484b54260e89e343782da1c6f5f92621c6f24d5e21c8f83a2e2ccb52bcb12859e911294955228b194a5255a8d52f4b92d64210aa92d4d1286124654f45e5a2bd374bc5791f07162cf45c92a6e89a86bf4888449d133587726cfa2d4bd479424654f525664ed4f26d275c68610e93a266b12e7d10e5ea3cb328543488bc50d0744d9e13d27a78a344d7e9786b284b35798b49d135dc5f947671f44b946b328451a4e67d0d223d16e8b97e122af21d6d24aa4acb0944d273585fa0e899af161463b936673e848c4d42a192c125515a8b5848b590a5a49459e8b194848b9632d4152259) (k 5 10 0x24d7e2fe1657647372bc4353757cbc264d52d4a95fc5c414b191a2f070a1b58af37926cf)))))))))
(br 132 (k 8 18 0xcb474a3a3ab713ea3a564ed7f13139494b724a9ba865bd1e46c716e63a472716a31d379d8b750b3c2a4ab6792e4f9275f827d524c9a25ad1d27638bf2ad970b0cb2d4b716b5921c9da869bafc9b99e6596e68cf64a15555d252d6733751d0b4ce521466aacc41a72bf26eb52de4e494b728a575459ba9292ce646ff14513f47416562a4a12d4254a52d5b5416561aef62d93d44cf65dade722d4286d695976b7a1830a86ab8b6474f6b72ed0a09f529323fd42b713e7faa421d214f84fa94debb0bb20d4a1c5122952225ca94a932bf658a5214529164b9324fb2ca914e4b89cb2c5b5252d52adc44d4abb1295fa42b56ac5c25293a8d6724e7fa474b15f2144d6a2728ec8d332a63ba3aab45d9616a90c5d236384a521b59973344d4b49c2265965956a5ce4418b7470a1a5a7a90c756f07) (br 150 (k 8 16 0x2bcb79798e93c3547484959762a53d484b5928a1274b59c96b5cd339785a97a4893b211ac95a1cb5a772f14abf6a85f98e514bb26d7a4dc9f58942910b64be6ea924a6ac859632cd54945d9969da672f42c5ca30d52dd6a4588506a34a449f20e4a25c9fa667721d672dd2786a7249d4d32d3980a46354b10a95f93ecb13eb78bbfc9789f555474f417e41a949325ca7a393f25479370b3a3aae9ba5e53825967474dd8e679474ae4f25518548a553b1c27c7b205524bd4a58afc51d37928dea0bfd9616a910bf8ba0c7fad68bd1c5fcadab0b) (br 144 (k 8 18 0xbe3791f0742c93a0a67a162ec5b22d0b8b88f838539565c963074ad0b45d2622e89b552f22eb716a5cc1cd35712731e268ea5e1474748c9325ec727e162d61ca8e9f1524f8b65dade2e26ca314655a3c479fc54946c710625956b783af404b2053f174dc8ca5685926cf49daa9792f4dd2751cec539564dd3b1ecab1315547d4f824ab28d2dc815fc5c94a672f48d2b09f8ba570525e9f891639570b41d5244cc74bc12c6f564934f89321d6e4a9371722e4a93e55c2c5bc1d7a1228e976414954f89f43c5d374bc19c9f4762e8ca5685a9c4f92a95a26b714e5bc1d62cb05493a5a8ea2c8b516523794e42dd6252d395e8952456a20d53551474e555166824d55599849d06abd2c772e55b26cab5ad9ca593655a3e0e172a78ea56196aa933494d647c1d2b8293eaf) (br 156 (k 8 18 0xb71314fd1c9ba8e9db3c89a7a6a9135b84f66e9f57d971728e9d93d1fcbbd7e2e57c04354b71fd5f8b99ea795f05065aaeb7276c3b1ccf89a932f0b79e9629d9572f6b2146b52caabadc5baf62697bfc2f5577f99ea388b17a9b32e2e57a5f071555f5655353589ca41fca78b8994dd9e57a9f2b0ff33e263fccf51e0e95c942bd6f4bcff838ff8bc8c9b93d8b9132ce5e82a471d1569799e294bd2145faeca28a19ecad3b8ba4633d472565da771748e024ecb77f8a18763191616a592444ba9a7eab24a48d37ae8aada99d33b2fb9d6e0e2dd234bd3d45e3b27) (br 159 (k 6 13 0x27cb733c2d5aa13d4bc9689aed6e2a4b765c5d2b18e5bc8c2de2694a468bbfc559fe45d134a6022d4eb070b551d222f485c1cb72b7438092f4ec2856f1345d7625e48c1d238ea5727) (br 162 (k 7 14 0x20248a8e67c650d0c7aaa972f4a44f42dd0b056a85c96a5e9fccf83a5e27cbbcbd96354cf4be77171aa65cac4dd5e63a0a8ca2ea396e8e9772322e9aa1a94a9691bfca3a3a17ed526495adc5dcbe2e1aa8bc05fe495014ae164bd4b4f46396e57c060f27) (k 8 20 0x9ba0e2ddfe67c4d2b2531721a9ac9c98a1a2030744e329197613722d3e679fe41c4c7fc3494a8f170b745cff41c1c86a2f0148c918ee5395ebb54883117434b741d06a926a6ac045b9aa92aee4e0bb93c94a69aa9d48d7489a0a83a1641d2f48cff28e8097727aed2c5e95ea4a76b49254754d23a8cda50a202852447a5a4ff45d6744cc2db9194752511d45eeab3987024d5174c50141d23495525d8bca86598acc2d13a3c94bb4c5015a51d20e9dcd64e4648bdd4bb13192a6b27ab86aa9a53d3b92a828093b9aa63132271948c46626979631727648d1742c674ee8e488898f307809172fd7727ae893c4cff40492a4f0747441d574ee276942e96b509b98f5716d2f25e48af53b26e83b2e261354f602aac1d374bd472ee4695a3a25f0b12baba5f131354f48580c1c83c764f51))))))))
(br 132
(br 93
(br 139 (k 7 15 0x14a8f96a96afcc32269ea9e596862ab214351d4a53d2aa9ea83398f9054f6929699d1dd8f526c2b70c5294a92b67a8297e908cdb0e5fded3f24333a19494349095f99a4743ba97b5bd3f4cec214552e94629429f6ec56a1e72cb2865a47f5148d15a9131426a52b55f92b47e0a908bf47d3b89b545fa0a90a571b) (k 8 18 0x1972327c86a4a3d996284cb8db1c6399632d6e42c4c63a1a1dca128cc74ecbf24aaf8da7a18a4794d50adcbf89c9c30cab21daa51d3b10adb8d843a464a65817521448aa0fe55a250aa9344b5314224ad829aa6296a9d13a4488716c9d2d682a516a46d4d5b5413f8d250d56a15b8c32ac504237145adb47b318b268add2e1ec99a8e90ad29e8eeb707f2ad1a4847f3bb5421ebeb5a7625b2d3e2d49714a5ab549d95691ab46dc6ccb5f84faa4c5344b325c36c873d9871b09d2948325c9f3d89ed0d4d4e682272b5416dab71425b90e12cb74fb2d8f1f))
(br 99
(br 142
(k 5 11 0x494992343e8ea2ccaa1e87536ada4894ea11464491ad1236136b76da42b5)
(br 79
(k 7 13 0x969edacdb8f936b724a9926e294a1264c38ff3d2724b8fb2ca304916b3914aa29c54d94a1a4dccb2be4a1e4db8f8cb90c1c4860e1ec9b5b8a5314a1264a909643ce597170aea94a1264c524a9baa454ae297658a932d470b)
(br 163 (k 7 17 0x48d1f2761228f0fc5350e469ba669381dd1f47a461616a9926c20d1e2eaa62611f0b4dd3315e6896a4cc7c23d524dc4cce294d126c91a4eaf38c94284af2652211ea92fcaf418b330caf2d4ea11e9120c869d4ba20a91a6ea9344a130cc52cc54afcb5338bf38c6c9293b4954950d0d8da6650d0b938931dca189a8c11f53e6e37a46678d8676d9361471b23edb26d06b7) (br 156 (br 58 (k 6 18 0x4f4c2a4ac23895b5c47f1889d8b2a4986ba12a5a1e8adb2d1b28c35d844392e593ca946d244d109e32ca3488322444a9687f4b4622447a36a8482a5a9d24aaca5ab5) (br 51 (k 5 12 0x53d2d5253d50d3355c8dcdc5b90e67a771f27647db707027a858a5ac5c4dd0747cef23) (br 65 (k 4 6 0x45c5a8cb07122579425493b1f) (br 37 (k 5 11 0xc2458613e8caa531446ca343916791b4278daa1132b514aaaa8a928a38296a91) (br 30 (k 6 12 0x9b9e46565a0e5b8610944d5953d4ca94d10da4ca84194b34c8faac97eb518d4f49d29e92838ba6894238868a94a12a59691) (k 7 20 0x2d0558d134255149e9c4c2a50614c9145d1945752d529f469236499465152e459e432b446d132b50ba32d3d2dd4a538da2656aa1117285494b53d52923aaa8a29523264a992913284a3828b2aa24ea656a91)))))) (k 8 20 0x2669dc1ca797e67a671307b5bc7d17089b2c7b41ca346cae92d4a4c96a4e9792255211f5296a549431b0995494f0717ea30db549a25094ecbb19891c49928d254b4cb11e4c94665a5a225795964b71db8a929a4ea7a9923ca314a5ac1c5053d5f9a25795250b2f522652528ccb13296a4a2a59651dc7362430723ca346c538ea0e2a5b8b2f1a264a332c4baba54dc6fe9113b36e3e99a6e85a2629ca12a4af27a99152678384b6eac493292a947d1523e9a25095414e96e1d7156d4a29d42579d596485294cd135196e26691a430714254c7c65c5d0755)))))
(br 84
(br 101 (k 7 12 0x4badc931ec5b95e2bcbf9b8af7f8af8fa2e46c8dabc8b1ecac4847f52d2e2dd0745e663fd075191657a7c4cd2b48d1b5b8634aca527d5e4f57e28caf7f9338ba0c24c7b44b5247d233fc4b91651a36bf2bef250a4441d3d4959d3584a64a9e9aef245d2b48c4a60e91a168b9aeaa27b791046a237173fe8613f554959e88121653792f3a911b2bc9616caf6789316ccf25ea6898f845e7a9cc1542ad) (k 8 17 0x9910aad237052762f244a455514792a9ab0aaa834e49f4784096c9293412e93a37798f9a52d1feaf5685964a9ee4430ea49d95f614c84193d2b4fc93a168d9dc528ef2d51afc51533245320af929329155539479461224c9032519432c149556acc5389a134ee264ad8f9299688dac25056d4b7232908f929464a52b5163765252acaeab6aaa90929a2acb7929aa2af28fb235167ad44f856a57272569c95b1b25c9f8f9912265a46d274cd1345c8d932b091b44e4b2b0b3208220aa8da0b2b508abcaec3390450964a1a91f2852d5a9134289cc6e0aad67adc2448d568ee8694e4ac95a24774e4a723c3f8bcc7d07578ff45d2e8d946831a909a898f86957a5aad15e4b9469f5b857cad554e428d9ead59851d95514a435a2651de56ad5))
(br 81
(k 8 14 0x1130994dd2b8d849c9626cf2263ba7ca712e4789308194a153e102855243c902486ae8da4c9923aa2a859e27d6e1ecb72648ea849f62c1c8385592642a064a495aa0934cc952762bfc1cc8149932a48939e4813b92996afc95a3a2b6a4d1c509a259cdd0d6786f294b74ecdb939375f8a5cdd3f4cd0d4ac2b5399dae64ecdb9fa672512b494ab6796e2ad7e62c9dfe2848b27c992743aa4e496728e91d4fb145593e4cad48e93e41adc24c9f2aca55a96ed10de5289cc96b27fb2e0eaf)
(br 78 (k 7 16 0x96a9ac9afe2991ed54e486c6e3e48d1b1e53d4860ec30d595834b555a296bdc7d2b3fd0d4f91f19db6b7121428ffa28876a92b2cc5696e9ec7e0acf1218d9feb888dadcd5959064fb148d8b74a93989a4248d1b45d21a28b71e52136e5ab5) (br 75 (k 8 18 0x4e4ad0d64c98a50b3d0d16f65916558596448d0ad45aa6b39675729b69486960ce6f174a5153658b655ade66264ad19c52b2c8f9d852a447520c92ab5398dc7c22ccb439b6bf1569d96955e37270674747527d8a6895346c378bb3b6585bab2954f48723648c85870713e4d9562b59e599276297eff08f2dcad67883a4495619aa6888db55022545b8f647b44bf356ca0cf474bf568d1839aa9123a8117e999b689a4e99a891316e6886529cd130d0a839aa22690a155a4a9a444da24920e92a04899b66795aa1948db0db4c91e56a36cf226d106990b54ea5151d07724d7e3290a3a9276d92589a658ab5) (br 72 (k 8 16 0x92ce56f52d0714f33151134756dc3d9f925d28b3135a1544759c8cf41e968b2a2bc8ff2f2bf928bf8e8852b4db96c9c478db5993624c92b224d0e5515e57f1b24a9b9252d4b326452c854e5865aab426f4b64d6f4e586d513255d5a8db3c4f86dd2d2b46d0e33b2e3e4dd0d21cdb0b5a58c29cc7c8da6f2b5f89d99e52ab4d51568f1865fa766794a6dc6e4e484aa9669ccdc5f9aa659519cc7d279185f96a42c9422d2b5f9a23ab5492b3c929578fa56cb7f84e586755148510a4991aad26459d4b91a668fa36a512152d2a4c95a93b5449d2a43a96d11475acffa5927ac8f29ea42cf0d64f94b49e424aad60eaf) (br 69 (k 7 12 0x1256197e6286d93f5765c7ca7236a99566da47270a18db3c4fd2b29d966797eff18a27ccb3fcd133e962baa0c8d0d49527ac8c5264ad294cb33e7a10a8e93ec52b643072969092a898af46db615b1f4ad0745c57a3ea5a7d8621683a36db565216788f2b45951d93a96dab42a8a657e33c93afcaf23d4323b1b093afd323cc958ab5) (br 87 (br 131 (k 7 17 0x46c91a1a8da3a9397366d8710e832aa8ec8ece4775a59f3e4a51d49f2249d67c1a548e90e53672aea8aa08c55566e86a6613d5792a3654d6718e4693d2c48cf2868ad92a4f5912a99a5293a4a13ec5469322555a49d4b3d08552eaaa691d27d8a27d1209ba39568e93ec54686d18685568a29e56b21) (br 127 (k 6 13 0x9912b27d8a4294a4c9a2679252fd6ad5052b455d356724f85296ad13552595adc9286b8f8964a4a1224c53390647d3e2963f95b2c4f64a529aa5f92a10e95a4b29224954296aad) (k 8 20 0x29ecf1218ea7251d054859e30cc55fcdd0d0c32dc5bd7d9613d564e51d6d86192c5d24ca509f4fd86b70c35ce7292b6c4e5995b4b6d9d415bb0e30d0513e59ab6ae27282ab28eadaabadccf9bdac0969eadc874f89eb39b75f29a132cf235aa9c98792d1e9620d1d29642ab435525a59b747a98279978326f419d93b4a5250b555d0ac9a82496974729b398dc7c4854b55d3f57d9e27eb74844b4e24293256a4259d5caba96d515a1b4999ea5b3914182aa290a7294c6e3e51d5f504bf9bcaca5a7656a3a9ca5614aa3d2c95a7767132468de9d94abf2568eb6e37271793164a41495a8e56d6456c846aa4a8da3a56996bf9ba1a28294a0a96b5441a568eb2c1322586b7f1dc61aaa5b391472b6ae51d3727c963e4364f23))) (k 8 14 0x5b9671f48cd545d073fca733c8383b99f25355073992541cd54283595aa106b1f52450a5aa4a3f3f9c94d59442c94a694d2b667392266ddbeae7f04ae3eb733cff41c2de3e5f99e7f8d583cfcff4b0992855a53d7d57d3752672a3856a84998e81fcb08fec55fa64ab29ca59285ba865b270931cd7e2dcad294a130cb39391e2dcad24c20d2a569325091f4d8f8bf4862e23e629aab730e0e10aad17e3c9b689a6424db689a859f1b))))))))))
(br 74
(k 0 0 0x0)
(br 99
(br 141
(br 156
(k 8 17 0x13b48c4a53f5a94a54b6c20d6e6da8c6199e6da472112fb9973658bf4c53fb28cf506764c53b2f41c50b852a375262cf97e9fd9493ad2650b72eca14293a5ab169a5756b4ccc09968fd043fdf54b9a89f9694be76b52f63a2968fd1ccf30cdb29f6b4ee4b1307952952428a7b6b2f2fd6a25f7314a32e0549a296bb2a7e246b9afaa0dd459e8ea0d945fad545ae80f69d6d6eaa2aca8528ab29969b0104bee70158422ee79d53d4218b3753d07578a7a82a5284a965862b3e5fcdc5fd6d6159d5f4fd0116e57c1eca9d820d3a99314a114291a48a52a64b0509123cb5528b54c8914b566548a7a76a4a0e92dfc54b3d69829014cd2997a4317)
(br 142
(k 6 13 0x1a2928ca4c97a45cb926491122a122ebd4297e214f34517e36e0e8b93b544bd89ad428d7a57997210a12964b97eb5346032d)
(br 128
(k 7 14 0x45aba6bc651ee664be2e2ea4cce242a952249c851946d4c897a96a568d1424eaf21442a849322e82d268a11491c143d9768526275aea744ce8a1950529565a0842d155d98a52a92ea32853d426f22c911f50a216ca5d4851957a6883c9c43c9758908b36c7da7a6668a154a14a7d54cb4359414a6262657e09998a532f2fe8a0bb272142e90abb0f34b2fe5ab5)
(br 93 (k 7 16 0xdb06ba59466d89f5f1bc7f2fca197f3f47c9096a9aa5b2f0c23c9424bd3fa2842a8745b4828a7ea1d152223e9d246a236ca314f504de68cbe5a5f9530d147cdb061bc87978a16da7626ca161c4c4651f4e90d51cbfa289d244c556d25909530526296a4a9797e2a5414960b17) (br 163 (br 58 (k 5 10 0x1352ea2e8e22930d42a4a5ca2f2d22e4cad45190b21) (br 51 (k 7 14 0x2d2c08f29d2f5211b4b511a5e8a4d75934e8bd488bd5a98437a46478832fd464f1414bd3544d3747d3aa892590a5a47d134dcb70f56b4b13a499a24b49b5c9454c942489514b44c923194155e26ca12656a2d57a8523e9285a93299cd5214a490c9626a1925859355049aa67694b55186a2ea9) (br 44 (k 5 11 0x10d1652254a5ec652548d1413551489732d16e4cad45a92321) (br 37 (k 6 16 0x495455249696a4d9322d53b192525a971a893a90c4c30d3a1848d54c345fa43170a7a6e82a4b45545211452d24d5e618a8a957e2268f284995a8aead2a2a82a8a43792855291) (br 30 (k 6 13 0xa909d24d172a4db2fe1a8cd148693a54a2f2d147211522e97e4ca2eb524a8290d46525a29656344d9693a9096a91) (k 8 16 0x12d4844b54592aea42aa447a2eb514640a748fa6450525549695d56a4654f47ca0c9642274894a65ba92ca82a4a4368a13b195adc445d6a5065a90ada2797b8d14aa084cd2db3a9eadc368a133b39b65fd1632275512fca982889de52d2eb45928a2aa5052764248440a3c995aa4416f255d4855496a4e93228292aa44ec852d2d752142851849d2a4b5b89214b49d2d71a5d54d4945494a50a1433c8d1850a5d13a710c2a5a4e42952a313a5a9529910e49b2d221315b4be6a5764a274a9868b5266322660a8b8a5504b50a5d9d4156e1b4516b19484a5a2690c9454c15222124aa2a922ce8f56d1f8c8bd53c34ae2c3c7d2f2fe264b49d2fca986a2e2f4992d4a10e4a9243791425e96b6520aa2d445aa75222f)))))) (k 8 19 0x12125a90e044954a2860a4296b5d21a96a4282d2c36d6a5194a509129725a82942a925e5797e4be3e2a483a2f2123e8bad48bcb75213292ad45aa752d4871a2272f41c2e91b1fb8905194852a44be1b452d4a2c648ca2f2d13a5ac8447d12296f2b2c952216e519bcaf2fd1f10b45d2624ed637857d75435dd4a2d5b6911094f12d2856e868de43cbcbf2bc97c7c498de6da445e44c5b9b72f15f0717f1747c528812949a1c8c2908a9485124b521d0889ad6a2c950d486f22d53a911e886a272f45c57c1d1f0db579862957e264a15a979285529125d8c2bca15aa5a25c8b234a39090d49519112b2cb482d44a2a5a92ad5214896447caec4e5ea798683a2e09d27943051952517a612d45a97a50a14436f21951250aa5226716ab493590a5a132bad048bcb4b517a5ac852275))))))
(br 150 (k 6 15 0x23231a8592c2c2830185a868ea320b325ca9a38e23dc2d1992c9c51c8508923f6ad0b1a9ec864b174e42ae92a3b218ba4648d4b50d2586a02b724a4064ea31224f4892462e8ea32cb) (br 153 (k 7 13 0x22691a3e8ece54d50c8ca2e89cbd2519ea30913d93b258d645a02a5c1c26ca989a4e8c8549724e53b1f1174663e691dc8b93645d52bd2bd6e27c9717a7b1868b99e91a2c5e95f5b16f4b15d30d7a9b838b722e8ca9c27e0e2de268baa42ed3e57b159628e9d9969ba7ccf2a667c1d4721) (br 156 (k 8 16 0x85244a92d49d0b34f33c9e9962a4b55b93b1722e57cdd2f1175ba5e244c52bd971f1965f95e97c8d1d15747d6a6293a5488fad4c52082248891274e2252b5244b30713a62c14152a3678bd6196e55d4950d3b6d8aca9aa2cecdb9794950e7a26ea0d94509177316e97ab7571769791661a6ebd89a42575352f66da76a4a6a9ec1e460c35dc4d3b50e3e3463a22c4f5495ba4abb4ee2e4bc53eb645c4d2345e0327) (br 144 (br 101 (k 6 13 0x92a7c4fadc8ba1683a9c83a8c123074150b928b713583a5e85a0a9f244833e84fa5f0b4dd075382a90b751e44f6aa83cfe2ea909b23c935b97a45c8b494812ed3e5195ec5) (br 131 (k 7 15 0x11f12551505549455454d5a8a74ea4442c54d8eae214d22142b13ca942d4b5e89ed8e3e57842952a5af51f2bf362bd1f52f1a2d4b931485a7abd47cafb8a7c3e8f21d4834288547d0227d12468a307d496f22caa2a6ad5222f51f2bc42a0c49485bc8fa2f512915489f62d542aa94ad2856254d49d4b5e8b528aa6af7031d) (br 81 (k 5 9 0x4993e5b84396f47aba7667a4f2513e3b92624aa6afd4b4fd274bd7b0b) (k 7 20 0x10b47c4fd45428ee45c8f11e62cfd7a9da6e97a4e578a92969f2ccaf8f9174dd274be32828a72f48527c91858316c7174642a4c542c2c21552629724dc4cce0851e53ebd25cb32bcb9388a2a9a854ec2162f2f4dd1949c42a4f0b3dc9416a6295b27f7947d0b258b8ba91629cb92a50b2585a468ed0c1b71f2f45dd5e2612e4ec4e4e97a46274478b54daf44f906931071f8b84ec7d238289b24d132be3ab7)))) (k 7 14 0xa94d4b521745227514745da3e13aa8952bb8984e9525aaee2e514b229aabc4d17b191744e028eadca3232a0a7a948ea4a455c7bad916a5cd4b297b3d8086dad63b071225791f45c4595e832c6915a889ad51f5da3a4ed0742e8b25))))))
(k 8 16 0x6f30cee44cd1b3d7c6897c898bf4f1425ecfc9f8ee8f0c3a596213a856d891d2cb136e3280abc30ca982a1a9d921435196d89f9b6696ccaf9fd71494909530543425e43195bc7c1dc2bd1d27379b62949d26d212328f9394849d37ccc4ed0440942589525694a4e936b51625a95a50b456e1a25aadd1e0b7c787631a3e95967415750f2f0a9478de3f9314750d4b65e152cb5889d2a60a908cb27292c14b528698c84b14bc5c0ee8f8ba65a4562579aa5c9254b521568378778b88765a454a1ec5322c1ed653ba5b1715ead32d5223e5494a7b22e2b9b6970f6672b42a4973ba3e8f5a946bf)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, true), (114, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, true), (114, false), (116, false), (135, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 0 := hmem (114, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2.main
