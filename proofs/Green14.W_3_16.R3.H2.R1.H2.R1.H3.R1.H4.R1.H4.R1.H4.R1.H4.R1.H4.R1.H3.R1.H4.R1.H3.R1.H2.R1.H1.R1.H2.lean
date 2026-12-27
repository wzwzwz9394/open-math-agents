import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H1.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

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
    ClosedState 113 238 (0x140090000000000000000000000000000, 0x1020504000000000000000000000000000) ∧
    ClosedState 113 238 (0x140050000000000000000000000000000, 0x1020584000000000000000000000000000) ∧
    ClosedState 113 238 (0x140012000000000000000000000000000, 0x10205c4000000000000000000000000000) ∧
    ClosedState 113 238 (0x140010800000000000000000000000000, 0x10205c6000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 114
(k 6 14 0x4c54d99898ced438f93592894aa71f918a1a6ca7878972fc8fc8e2ec3225372469da1e55b3d2b21e888fe9fa6ec7)
(br 149
(br 151
(k 6 13 0x15b23afe47839b7cb58f95ec72f4ada2a2a24ed2c1c58f87272a8a96df8f835b2e3f94f154c61e83b0c52e2e83b55234dc6f8c32d58e31ca78796e5c97a6aa0eab)
(br 88
(k 7 14 0x5ca4c47e2e92a7e85a2ab32ec44a2a59aac21a5291896c7d2548d6612543d16df2d4af2a60e1e4a98ab0c2a58659a7ebd2449d855aa4c7276169189d2829ab3256a95238b8549a4591e4894ce2a2acb92760ecb10b47d8e4895e6f8992e576d5)
(br 158
(k 7 18 0x94a72d3294c932c2daa2aa2815267231cb5ae95216b5d2a592658d331cb96a9770b176659aa2d58ec8ae69bc4432d3fa3c542bda6356f641e969f9772305aa4ac7324cb85a8ea0a6b271be4453561a169197613e8b28aaf54592166c729d2314a91aedaa2e4c92a59717)
(br 74 (k 8 17 0x5696a5cb4c8aaf41570b47d1569966c713231eba20eb9265be27552c31661beb353d1528a94c7c98a2a4ec3d23618c32cc915e8bd2e49148daa1be9fc1c94a8b1f69d2c2d515699155e8b3638b9265296044eaa5862cc4553a29ec6c33548fb4e97bb0ad699725a9155e90b63863d7586156c720e94a2a63a3ed313a69b0e97ad166b390743d4d48c8fa1e8aa474b61a165e889264b94a4515292e63e5260f4b698b3294a72bcbd2e5aa41e7c5a8b5619aa0a5a8ae33553545445720b58fa2f4b94856b4cb92cec7122bd448b93553213ac342d53911664d90623edf2bcc711656d4d6fa8f4b6197a9194b48daa31e1783) (br 60 (k 7 14 0xc342cd322c6a98663acccb1662ac8d2649d2e44d97257d66a96194e252a931c40a7491295962ccc74dd921664d91e65b1cb96a91f2528131da74b1aa649962cc2cd4d6f91687b0c63b2c63b245cb569783) (br 67 (br 193 (k 5 8 0x31c5dc3c65cfc5153ac3859c5d3741ea29fa5b4b) (br 65 (k 0 0 0x0) (br 200 (k 5 15 0x13316683b0c2ee168ab4c9fc8c918b5264a9244df2ad162188b2a9414e8b9a8a7e969a74b) (br 207 (k 6 14 0x54a2c5d244ab37c4318e5512345586639969d18659d452d4fc9198ed3176658c7598abc1d8630d0b2cd3f32e46222379030b41d1548da767) (k 8 17 0x4fd1f4d469a14c708b619665d97a528d32ed922cdaa30c8f2cd8e37cc765894699be649aa658b29aa3e32d8e4fd3547cc720824619a661cd3558c34ccd36fa5a48d2c9498e8b87d29ccb4593f5989cdb50227ebd22cc7176b3b39748f8b52a49137cab458862a88ab0cd532c8ae1d3a32cb3a8a5a9f8df6994515e4eb0cd3354c718ecb0a7618af4fe462ecd531d6655a16284a72cda637cc765894538fa4491e264d5598c3569964113f5e916639665db3f244b66a9baee6393f8f8d322d0b14e56aec479aa6198eb332c87b0eab1288f37cad32cab23e638a49aaefaf195372088b45cc723e47accba48c59a2c65a752d4fcd3a5eec1dc7d2248f29cad878af2752d99863acccb9f863a2c45ad4ab244df10c4098e9d4fcd34b697ad))))) (k 5 10 0x61a7e26d7ad337cbb2ad170de26aafb0dbe9facc4fd3647c6f4fd6616ab32e5436f8c32951ec7)))))))
(br 139
(br 133 (k 8 14 0xd72fccf4fd4f5544e95b5cc8f32d8e2aeb328dab3d27b45176b7a973715e5fabe9f9374fe833347c6599e35ccb33c2b59e65df4bee84de16ac72f4d732d02274ad2e4bb2fccb35eb21664bb1cbb2fcd749899a4ea32c69fd2c28d533d19e5dafd932919e4dd274cd4632cd7438bb24e9bb1cd71925db3d33a593b50d414dd514cece505374cd7f1d0a3649729397a5f9ae65a1eab840abaadb0acc9e4a2a7b511666799c8b638c2d446722d7653d434dd5f25) (br 101 (k 8 18 0x18b41cd71aea328aa8a7e4eadac3acc9aa4ac30bb65eee528795459e49d51b48b15657533e7f430d75198633c67cfd69a1deca1859a7f4b94a3b8326a8ea529393d2a2c3ade9fcd51d49529a5dcc5cd439aa2a8e8c792dac62d6735f264a51d55706554d7b989d5b566618ba9e449dbe87a74b4cfd51a1d6c9f93fa189fd2e522e69fd2e4f5313e8796220e8aa7d8f43c6bcfd464f50f13ea32c55243c9f5d8524812a6b634a75755453f6f8aaacea337cbb5fccc5654b4f4acae2b19a8c9a0a2a52d3d9383ce1d3f9286aa8d9159e3b3b11e87962aa97e23cd54a4b94fd462e57611e879a57156d3b23) (k 8 18 0x6a9724ea8ca8cf44593a5e952b115e5f93214c6750d762a4af17ebb648a727426566528b32f6b6bb6a8bf1664557ebb6f8b9274bb29cd74991527e5793ea59766b84c976d55f85d97ed56facd473331c6387bab9be56cd637ca95a55d58d574da1e33d761664b897c1d1f2fcb33d89d28caf1d8af28c9617eaf1fcb3454d75b28a4ea528b2ee662b6bd97733a98b314e9723f1512f23c4d91edf598ad2c59e49533bbad343a58a792f9ea92a0a3e92d6452e3a92df4acb3254a933512e22d4654976c99db0c4591f5989b22d5e23d1f1fd6328d330a9a1c3cadabd862748b2cd76166a32a44dabcbb13394ad24a4d254972c35e84d916a32a4bb14657b0d7e4884a51657acc9b4dc29ea1d2d274793f94a6ea30b31de525ca6ebb6784c8a52657e579625c97aa309752d469b1129aaaa34a74aeaaa9aa229eaedab23)))
(br 99 (k 8 17 0x9b2a6b395327e8ec954fa5c7d374f45f9662a4bd2567eb8929a991f43d1d16b2d23e9bc9c93a6e6f23ea1a6e4d9f6d60b334e7eb554f0e4e48e93f5265293a72b5bc8649264defb294b50f26f27a08b5286a59672fe6f1d43c5f8b32f8d63b91e9bc9eba272a5224a11424da0459cf230aa29511fb397f99262bd1664a53151539a9e1459dec64dc4649122c6b29cd764b0b1254b61e8a92788aa66994114349d4a5e962b8abb2585b2d2f23ea48cf5a48f47d1d55e86c3) (br 154 (k 8 16 0x32cc334cb114b9f86f9a70799a8630e769bc945657d99a77290c92a6965fc75111071534387a5a88a3b2f04588b59952c3354c909d1fca9619aadf998ac963335d9594fe86252644619e6b29569c7c5de6652cbf65a7b2713f275461cc8f20c7f13a976195e5d9596985793b0747d662c52f2fc83accee2e539147591e48ed2c98ae32f4f502266aeaaea5c1d0f4751617e619e4328f2891a430251285a64e879518a161ae499a3e93a97294a851b0cb715ab92ec30e5e58af4bf1625fa3a9eb2d5323) (br 159 (k 7 13 0x116a1929598b36a9533552949cb92bd9f2317e5e93a2b6b8a8ab311653abcbf0a75195e5faa4505465faf5920d5204b39cd66a32bc9767c2c6a8d52e57a146bd2dcb92c53a43c6aa53234593324f0b48d662525ca8c93a0f3d13ab1172bf5494b50d336fb2c32c9552e164a5334b4adc745c495456cea1c8d664551d8386baa62b35b14cd7514f2b316e48cb759a563e3553187865c2c9b50c4ac7d3ed3) (br 66 (k 0 0 0x0) (br 164 (k 6 15 0xc1a96a3ccd430a5a76a2a67295985055d4ceea4cd5e4eace4e96c2c2045fb26529caf416654d2e165fc752f0bd2fca999ac6a294b2fe3a97c1c9797b0f) (br 94 (k 8 17 0x5c9ab232965fa671d4544de3a98a7292c2c5a63a98a7292a2b271566a9730f0bf91a76979391732519329859154945a91e61a9e22a7fbfabed3839291232526294b4e3e193232a3254e464c561f530a92e5465f96248d15ac91f20e858a587a4ea317295252b124a8aa6eaba3e93afc91cbea7991275d59152d464a9624dd0b5fab22a52704fcce0ea318685c3c51aec51ab2a590ed3a9e3c938cada57956662566724c4c35454d25e93ce5292ea184914e5a6a8c96a78515992aa2a6a829c8baa8d4b8e9154a491a1f4112a5d9625fa5e22d47251a654992b50d38397687b0ea77b141a9ab2549414bd61649737129648e2a9d9769ba5e17725858a5a66d38f91f8782e63a98a7323495374548ea6292c2c5cc3ebb67) (k 7 16 0x35d734ed432965f91e699574cd2f49e2b2318630cbf324d599a861224ea2cbb91879255a71f266a185dd2cd313d5d9a7576791e2ed7e44533af8338a6abdcca332d5b938b5d2d6f49ccab4e3f0b1526588b47c9127e664e92325e99c9515518a5a9aaba4a9cc8c91cc55f4a5434cd1f455a64ecd34a51f50dbf07))))))))))
  · exact (br 85
(br 137 (k 7 14 0x83ab7351324d56acf26a9ea628d8b34c666c314993a7a9ba7e30e668dd7ca8a7261ad6297279a8c3446668dd649ca6e9f9074f52b2b4a12fe6b530c34ce225cd34999314dd2b9ad1c5e9b230cbd5985eb0d7221e9f8fec75090f51d2711698966c34fd375fc8c4cd7246d7a0f7311b4a6a5d5b48d865d898ab483224952c49b67a573b) (k 8 17 0x53b1ca9afc5e9625699e5bb6cc30c35f91e4d899cb5ae95852cc48f19e639865eacc3794a2f5b6d72b652a86820a56ba5650d068e112d72835b2825acc456ed6c3a66286833d23c4c4b3a096b2b16b379785ec3c4f99f731ae6d99f371aeaf8ff679dc6c4957e31ccf2c661a4ebfad84b4bd61a4ebfb3861afd2f4191e51d775cd369d9419b8b92b6c595b4b66250afc4b662359436723c5f96a25a5fa858e5e91e6dcae1f2309f5fa5e5b8cf2f4c72dc2a55d1846f0dc9b99afe365d93349d2f43d86aa896a1ed729c6fcde762655d37ca74cdb626c8f354bb0ad61ad637979694b3536669fafc9ca5e98a9aaacde4711097c3d2795a766789dc955317a5696e59cadb6292508d7b297a9dd06364c53d504992d4273814c54259b1c59b6ccf4ee4707))
(br 145
(br 109 (k 6 11 0x2bcbd4cc5eaccb730c59a56bb31c8b91626d375794120e8bce4a92257a6c82760ec75b9664bd114ac23e5663a36afc5d76a1) (br 97 (k 7 16 0x21f1315243e26d11135ca545d9164ca26358993b897235a31f1438d98e50d5b47d729b0772bc9da18b4a5a83252b52363e17ab954c8d33e26ad2aa275694a4a92e56aa087a2389528894972b52d89b3c87f26c4dc7caf4b92917aa1acf1b44c9d46acc2dc6745ad65fd1fa5931136a5c7d3d94895234bd52cb56a8a92d46d2c4ad255724c52d4a547504a3a67251726ccf636bf) (k 8 18 0x639168bafc5698ecf13dada0eb7256b38bd838b94dc4596a56d3d8bb5446d26d15f8830a0c3d1795ad61d9168da842dc872e4bd509063da6cd117a52afd8e11f410e49122296afcb6ab59ea311668936137172d4d15f95a2f48b96a68afd4631cbf67c4c47da24e94216e499118da6ed15fa522c49d11b4cabaa092f3e916a108b509e447e96ae913b7ad45a94abf6397a18149e372d11e63a4cd92bd1167acc5dd135094a5a8a1599362229babd2f47c8999495a268f9bc9791147a3454972b5688b55e8b51eca50891a51a49b457e2272d17f5745d3b2bd116789d234b52b697a7a94a625aae434afdaabb)))
(br 135 (k 7 17 0x2f4d9354bf0c74d9535fb3cd71aa67a868fa4c9d92945d47505254bc6ba9a53a3f3b4b9673d94f1af1b2fe620992d5ae56c6d676782bd5aa3937311734d1aecfa184ed472f8f7312966d99b0c5fcac2bc4d98ebd36441ca563add4267892a66bd33c836b817a49a5d5236b5c511ed86db18619ea6a7f2d4cd2b9a8355869b99f3b98a8f13) (br 95 (k 7 17 0x1ecb94a488cc5252224fa4ea0a529ba4a83acc2cd31618854b5536796e09359cb75999e5255998b0cc713ebbaf859926cdb06cf13128576599af530b759d7c989661bdaec3a082dca1a0a8d3324cc3a38a9a9f3151c10533a9ad6a399f2d2675f28f378894157e2f1b04d5168da4c5718c294b16f9a25a9eea62d59e46d352e5864cd3746e8e4f53557d698bc4c46cbba0a8e44d418ba6f2b) (br 90 (k 7 19 0xb7031e5e5ba0d5350ccf8d9269293b8fa2ebb12d33cb78da8c5dcad33020f41498ee9bb3c67aa7111a263cbe3695acc19e3d906ada62772f5ae569361752f59943555334ed358f8b31674b556228bb0c354cf4de622e65a30ccf5f44ed7d372932d9aa8e2ccc333c8d90247aa55926a1876931e5a79266224d62f13) (br 150 (br 80 (k 5 13 0x5d97a63b6d3326e4da9ea3a76132bb364b72f68299c6c599b32b49ca3c951325f1f) (br 137 (k 5 9 0xc326e37d375ccec5e9866b9722f623530b12f4b99dd3447cd4c7) (k 7 19 0xa737d2edb2ccc315a6c9a25897a618b336d4130d2e4dca221461a5cb626c5498e5db5cb93293735cde2c45ca5cf21869741c6c94ccc35cc38da77274ac57d89224b94ba8f2504b9672f8da6a99a571f))) (k 6 13 0xdb4ec599526b9692a57a35ca55dc6d2704db6cbb639aa9fc5c0bb2cd431b9786897a4f9aabb37e76a399e0a198aeccf2f5330a15d97a67c6d2b4a52541db737)))))))
  · exact (br 145
(br 95
(br 131 (k 7 12 0xa5a2d63116b1c3c28682a6a9698a6e9ec6c215420f28da854a12ea56586745c8b954428c28b46d7ac705894e4ca54851128d11a4ae3d426888f15a6546cc75eb4c34c97928b36193151d3d8d8d346e6e236a92858ed9) (br 133 (k 7 14 0x8725c8b34caf25ebb12fb3abea790e67a7e4bd3fa3c6ca70a39766cccd1b52e5e69c3459e1e5dabe9f95e53ca48da7e2668d886692552f56d5e1625094e6914d5b1b295699552952f5dcdc224a1929411373baa630c950a49499329255d4da29c9929652eceafa5e9ba7b255d4ea14e57a2c589ec9b4a92f4dc9fa36659845095e9927ea5a9d4ac7) (br 137 (k 7 12 0x166ab23d3726e5bd1e86a5c869561a2ab54c3c96a2a5446722d2d42896cd55a52aec8b99e55c4cb65112f66e4b5112f51ed314e264691b5422a55625a50aa6855899212a8aac487324ea2ac8b18422c492165e1f85f29996a70c288963175e8a0a6e9fa9d4f25a9919658c5d4ac7) (br 135 (k 8 19 0x4b51112d5cce688aaf535bc33d1649535294959fa5b2925a5ea225088b1fd0e4456eab14a297675e4a192a631b356ada8e2d28560495a635d2569aa6715868ab9ed41272b130e5229ea6d9d57125b392da7d1e361ddb721da709922c53b3ab74755abc286a6b793f4b6528d85cccb62d4fa38cb5fd4f99c3499a8e35c6d292535b57a5c14194a725330c8b225425b9a24352946d624c89cabc9c9128f2728b2655ad32aab3ab69588d26aa3a5698a5e96ab499af49b12eaea2aaf15ab786ade21aad2a6c22648b10a45b2e7715cb3ab7470a6d3a8e33a1c5eadd566152521636d90a192a2a2c4d93248daa4a1264ab4292f2ac979573522e30a155a2bc9945ca152aeca782991630ad2a9d9c8bdcd4fa392d32c7b2832fad91714c612b899b788da1576c7) (br 141 (k 8 18 0x111475290b4aa2a6cbccfa7ac32d0f2288d9508a92bc5490ad9085448c21c8d26caf4d1ca85f2637d27b6722cb7d2a549686c98f954a954689868b994549a25e9b2752ce8699e29f4152ca5cf62e2a4429425e9b26915e639b2951939d23aa0aae6e5b4b3d3e7f25131549425c4ab56892a62a90694bd52698c34bd5ead3a8a12b5732f5110f21fc8b31d42a90f250b645492e34abd2b75125549326482155ec923aa92c51a23aa92c4d14a95924ad9324a95ec549b85dcdccf4fe4a2ecc20891fd5e63977412344dd5e65942b18b8bb2a44bd17506da27abd32a5) (k 7 15 0x28258e7258e6ae1b26bda7aaf15f3f52cbb27e4ba662af394d57b4f465cfd33579574ada6295115dca42e6a7d055e95a8e2aab6a8eaf998a0a8e99abec6a5853eaf414f4bfccda6142852b4a55dc342c4530fc7b699334fc8f578af1a51123d7f5dcdcab99647854af495264a53d8d92848f08fa7ac2aaab75732e82284c9c49554f562c7))))))
(br 99
(br 101 (k 8 13 0x7d0fab122c519526f17a45cca13aa745cea504a354d954291d2c45890ea34f5539a84b2c45890e5ea8d534f64a22d4aa11426687b206a7529461a5791844127e9696450ca5592b2895e91342d0f1e52d46c3aa74a0a4a8b91ea554a5c4757a438878862f8de47aa4f625c8b58c8921c42a849b5b8929163bc3d0326a92c1ca7b169ec5d628302c45f3ec3c3ecfe82578a0c3d5f41cde0ae58c3d079289fc4d5f41d4eab) (br 77 (k 7 17 0x2f4af16312e41dec0bd2e418fe8b978439ba2e2f85fa78674bd431f67e67c4c4c6a23a99aa78cd1474f27842cbc532947b3f8be57c0c5e8be1f4fe0ff032f65e67c1c4ad0397a6e25e7e57c2c3f97a1f53a9a83688f4eb0d251f4993a8b72bc9945c8b4289945c8b42d4aa1) (br 74 (k 7 14 0x64c8b41cc5c0c4a4895e90744db2196221474f2a32f33e06970329a4c34c962d312f06f2660647616779b8859de5614c770fc4fca65b97d0f89885264750958ea511b4d254a74459527f478c3146972942f91f130be3354b0b146578be3f91f035384b44cab1cc3c97c8314e8595342d631fd7c1bd4e45ab63649917d3c1e4a94e85b22d4e85a3c3669e89ade399527f296506732f1622a53a6cc3e0ea1) (br 71 (k 7 14 0x82448ca51af5112272d18703061c1c6544d7a88a5a08c3762e06831e45ea2257989444c38ba0ec934c30d3a4a45922479264aa2aabd328c3264da14742d863794e9d3a86d2a64a1d486ac4c92dc8742941154a9a7b2510e8566842a9c7554d0b2c54aa1) (br 68 (k 7 13 0x11b42c87cac2dca32f84634c8b398a3b1c1c5e8ea4290d52a6b1313a2a9164ca0c50d2b1fe2e83a065758f3661ecff1710a528f634cbf03a7825e3dd3ccf81a162960e234aec636455a143a94a42a8445a7ebd44626147171ec3dc0c42b4d5ea7) (br 65 (k 7 13 0x4590c2f4859785dcbcfe972be3fa5f071132c4df1709e53f163f86f0319a64b3c554594a4aa548a932453954fa36851cd53a2dcbd45cc312e378fea7264ea1bc7f4bd0f2f64a4959a1dd8529c36cac558fe53c1d0aa1) (k 8 16 0x1412651b42c0de879dee62f4531d4854d4a5a78779e88794cb72fc4c529356161e89cac4c8864b9863989d1d485519561626cd6d0b458ab45c6f22cfe21ea32ac8b1fca617ab116e75156459fcbf070b240cfa0f67d4e9462949d458c329e9bc5c2e72f1eca3a7a6ec599f031034bc7fa786e2f90361c1c8897a4b5114c90a27b2f1f8bdb76d4a1b2f53cb0a9f3faba0f134b851d3d374ac7f0a6b989914e6a3a90a2f8972145f4fc7f22d4b130be2bd374fd4b0b0a525c85978231945330eae51c0c4c90a4b89294a8126485a7899214be25ebe214fe1fd170750841d6285264d932483a2a9d698678ee29a7a95cbd0717368d8b97a0e2fc0d56a7)))))))
(br 131
(br 83 (k 7 15 0xa79bd5f29e899868f08b47897af4ad324cb4e9574b0599969d4b9fd6326e11abd2acb72b4d132ca78fe94b253a53c8f4bd2e5851d2acc94a59a0fe37a5e9d4ddb3030851f6c64bc5f33e6e2f53b40d1e193639493a2f55140c7911f6115a64a7696a309d55d42428a7b0c9badcb181937275b2d3) (br 101 (k 6 13 0x46c770974eaa69490b8d8619631b4a4be3bd3c8d9566f15b4ea36495570f0a32a49d5e956599627f09d2ae1eb1850c94a557d0f8dadc4d8468de6490b1b11a812ad46459b2cf) (k 8 18 0x132a140c699565184a53aa32ad42bd0a15eac4518fe5596ecd14655b2481a7621e8717c6f46c438bea322d423b9062752ec3156abb3c30e7630e0622cc328ca95e892952bd34cc92645e8b25192e468ab993352723c993554e99ac32ac4e95242adca550a3c275462f4995694a439525583357a8f1dc97618c334ca91fd6211ea12f46054258a06d33356e67a5412e47b255a558648dead365a623ca086b928ea52a857a5893549423cea1966a92a84956196e364a34ed9e9b0fe1dd4617b6f5b94b46c5097a6cdbc4f4b95d4973ec7869a367faf8b7a1661af53b4791b0956990232636d91a67767a5eb316643a1e6790a12e58b4cab2cccd28c55ac6ab9865995a51a1c699468dadd7a5449d21eab4dc33e4b1b9d95516ebfa5e67e1497c7606d1)))
(br 135
(br 101 (br 103 (k 5 12 0xc9152ae859d527d153554c5568da1b4123686925345568d21a55ac50b) (k 8 19 0x1ac2a491274a33c8a346942b10ce85af422b4745d46c306b33946ab1366884d9065091268a169d334a35e92946c9d56894a744d53a94a36a928d86505333444dc9556971625e9562b4ab4b9bc5583491289906bd294a32ad2e6c9dc26ca3274c93e8c2459862f4a1ab8ee15217946c30de92aad2e7f0a5b3aaa234c32c491334a5478a94e503186971a26191e8bd853a282a6a629ad649aa9ac93661a21451c94ada0629a953594898aa29fa83255d445a963628e518ef2525c6f1352c53ad155abc2769e1bd1e68841a3c95a9aaaa7f972ab4fb483785b30d2e558d6fe14a55dfc3e25cd9274c20b13c9169d3b95561455c5622b7)) (k 8 18 0x531bc9290a8b252c3a0629b0c99294baa822ec6b14d039a92d9289952ab4669a65ea542a35549682969574b66a88b443b90e3352e5b9855d496c9452cc6b62b6c92c4d3334c32dccfcb91719c8712eaf2dccfc5855d3ba0a731517a42d547531e96aaf252549aa4a4ad3da230b5b141565112bb39496b6d1bf8af2a62361a55c953515e5b9d42bcab6496e852954215a5896e6698668a5c5f186689bc67192771fc86a52b0abccfb9a6c23d766190e5585ed4d8b5b88693a4c6c6b717a649dc61a1c66a9e975699e505354ec9acb4cf68c4cab8ee2ee2e25525224a55b8b730cbd335114384e8f31707b2249b9ab0a9294ab717a6498666a1d423248d1bc5f15b298de4c9dc2f8ee4e956c5a849b57957223170a94786bc5a1abcadc23d7a96a228713a40a1a558be4dabda32b))
(br 103
(k 8 15 0x20c8f14357a5aa710d538a329e6e9b15ed10d328cbb9ba969facc9fb2c4b97657996585374359229c9b69857194579465d9a70d32c296763b9968f2ae65ca682495154e45d9663b9968f0a732d5e699665dc3428d5e6ccdd1a21a399669bcec69ae6770a1a9e1a948e6af32d631715a2d8bb3ba22968449326cab42b6763ba228f9b8234de1dd63370ddabd1a58c5d2f598478fe57946a92ccad16621d466c91757a342b5525b83357a5cab65c6c5685896e8f19214d475796f0d12a52ca497aaca7dcd4ead847acf615544352946cab57ac643d1d5f55d172365891f4f65c0c2c49ba7eb34452d698cb2c4cd1625bb4d2e12d9a94aad3457713)
(br 151
(k 7 16 0x17768d7f59a8695c358b1a3371a29b96755d3759c6c50b162ee6e558a9a84d1b1a7e0a5478ef4f284b38dadc4d84db442b5152ed324790b2eda2af9bc0c9596696a869bb169f96330c9b20c4c5595361a26aaaa82c92c4cd344bb9babc535579b957732669bd3e060a19b956bb89a9d4b)
(br 133
(k 0 0 0x0)
(br 87
(br 139 (br 70 (k 7 15 0x1394f50d0ab996a199495a082ce6e65a1b895bd599e89b996a1cf5615ce735512a3296f2551b9ea1b8508f26ccb446aa86a142b3955c67aa0a1aa507b9b93a86a866356614ca3cad432cd1e2cd2a2cd362de81a7e8f192589b30d46d971514e569365997b4fd1e398d3455634fe6e58c9da56a396357868cb2ec7f2ce3725) (br 100 (k 7 16 0x3690b3522a1dc1f28d3d9aa4a751355b50dca946b487f9ea2aa522a8115a4299a29c894dd2b23cad2cca113a21528ad28c85295322cc59a1c335ed041d67aa8a4a5e8a34f66a10a222155526e86cd421a0925434a8cd53d08f4366a8ad075a4550d4ad334f447b169ba1b3510d9aa2aaad07366921a554ad9e8853364a13245a0e24479425699ac3) (br 105 (k 5 7 0x7725414c5f95ab4338ad6199a58a9c13ad15e9429b2824dcf6b3) (br 60 (k 5 11 0x26c1ed42348a55a47728e82cb0f6b32c465adc58b445899ac3) (k 8 19 0x56d1e2f8d6388853b9124a8b733536659675506b56d4347847cdd732af43538b74d8c321ca565966335252b4a514d04334f6528a5a09626c8cd599325b88f29cb35d851cd453a5659a544ab34ad61a842661a32e528d861a9ccb26cb3408e60e2b19372919a5bcdd1b508f446c815e99a4a93a6588f32c9b0a48b5696611b29902cb3648b2dcbb2aac3509442754e13a692551e4d55a29596598b1294cd2dcbb14ec35096c2ed1e5393613a40a1a430f623659862d288b2cb7334be8ea9ab0d42651360d67b26d7353c3f55d4353996598b3334b732d426f))))) (k 3 5 0x156345365091f03))
(br 83 (br 139 (k 8 19 0xabac70d14b296e2abac69d14d3714b51d3b4453d4ea6f034a42757651a5269b56b189d81a6e166672823f1367b2524e8bd34ca92b4bb40a8c219663d962b732ede17669dbf5e52cbb34d036ad6317326d460b87e3daae65a276fc786994681ac74fbf9bc26e94aecd32c4df5f1a6458d33794b1a76f40e9e5f192698abd3d7f5bc6b1f4a12ccb734cc94e8a5aaeb1d3c9ea678f57d8b29eabdfcb3296ab9772b44e1a28292a7ac7abf674ad4f949fc27430cad4e9a445aa454a552e296973fac64ad4353c59a9f635182748b4b929448f669085b7abe4589c2a8ce459fd76334bb30d7f32c52a6aa3a769ba229ed3e068f19a3fa06458cb14cb350d462266491a50a86bd2b4b32dd3a1a47b2e2aca34b0e248f408bd365112b23c94cd317a6496e58c0e6e2c4792ccb732cd3326533f) (k 5 12 0x692c54f4fc10627d8d8b5dd3b26c5fb79a634d6326e7f03)) (k 8 17 0x25ca157c5ea22599428f14268d3d3f041b44d3286de2eea9962d128533afa7f0314f2b8d6a38d15dc4c34d1b50d3744d2e3d906458ee22697438509776f1e4d307950dfc89846acd7726ccb44ede971665d8a15056e87378bb28c8b34c52d034d9578989d46d296595b51cbb0ee5d9bc7e971a65194b40d1b4b97e9e34c53d1350d362f2a1c6c5c587b7a7529658955c56697196599131ed6e879f88d9462c4c35bacd4f4ac9b3f88b085509a2bb334618c92cccb30d032b9292ef4b57ca5d3ca58ab6f28d03ad86951c9540c5bd8f53eae4a6075b1785bab6cb26d033582daccfe57c46c8550d3cada06a7cdd1313b9aa4aad27689a22b35da5d1f17))))))))))
(br 95
(br 131
(br 105 (k 7 16 0x4768a29c999ba5214c998d8d952d694798e1ed6954c9942945475250e73723c42c6d1aa112ab72cc489311128f49846b0c992448b5087325c8b6c8469ad1324a45a3ca142ab49288b0c5420d28da524ca852a2851a11cb8a6ac09ac2fac639a850ab116253966d122e929a247535478ca54d69948508de8744cc38d8932849b1858ebd) (br 111 (k 7 16 0xc34d42a7419b94b4d67e32d454d656131ab9b2b9d4d4b4ac98cd68f25262214cb9aa571505991f35959372b4a4cd54d98c4c284d9524a5b17732cc56ec72b17b58f06dfb56cbc4e6e30cb34ae8a264d93249b2a42c54247a958f170b9d1447d4cc792a26142c98b68f31e570b09b8eaaaa4a8d54966588a925ca7648b4a3d45167372ad5a4ac74458ad2a4b12850a1667919d4b29) (br 99 (k 7 14 0x3f87a15adea591722ce64ba843d95650aa44a49950952b11631bc50c5ca71a849c5ca722ed213e559625320c3724c85926991428ba98c2850a71622592a83b1845e7e2aa363512c61898d71849b498611424da2ea6bd0cba99260892aa523ca36930412264a8528294b2cc2196532288da4d138b889a363ca4d3244d4ea5) (k 8 18 0x509967310c531975344cb311ed90e624a8aa2f4507397a2f8b26a85a2f7da58a9b09132a74b4795342e5252d568b02f9ae832cd1330c2b06199db2509965e90c5e91a5293c234956c8c350996529cd52264b722a9292a5eaa4a53f850d04b98a9b1a8e35d0649c94419270b0a992c7450cdc37ca50a1426bae3414fc3592667a17314f4b190661ca5161522a6574142c9bc7485cf52948c6c2864a61846ec661a26cb284a9a3629a2645986bd52682186bd284799793f4ad4b9a8297414e53f92a5753584a0aba4ccdc92c6db30f12a4688344cc35e8c344d965091d44d171535848f45d2d6f1259b91f3f43db297))))
(br 133
(br 82 (k 7 14 0x8f12e8d91ebd32c9291e4ca14a8a5a949523392d4ccb324ca18d9492849ba4c6bcb61a4b44ca4ca132aec18c8f4c89921966265264dc9353abc98899a5cad4c6525156925699a4b5130f4b262b4a9294cb61a0fe4a98c8324d1347b7cada969fa2e25b4b46c9fa8f2b6cc95e8d37499172366fa4ee629b06053a3a96af8539bc9498a369937d2ba9941435394c5374b626c7) (br 74 (k 7 17 0x2bc850fe49a8450b642a662ad1a657cdc12e61aa49f2b68a509af6f1526b88f610ada2d4c5097a16711214a1549316c8853455f1b06196711214a15495f2912529d1733da62155e24aa12b5bf0d0cf2ce924947b25ccf2cdb22ce225ea3c338a9284fe3652e2cc9330d5e15e8f435be5713e1a68997c6d25d4224caf589132c552c7) (br 94 (k 7 14 0x2a4a71c4892b4a116994aa256d699ca1a968a72c4ad08b224ca1946a56aa6ea25d315bc9fa62a9da89fca52d16739d29314e72a752c2a99b2548ca29d176393386d54579365494e22c532a46129cd1c291b23f2a2bc63a1ab1aaa1415f3715e89ad857cdc31d5257b5d2f9896725) (br 86 (k 8 14 0xdb1b062369628f13133c8b46acb0d2624c6362b9112bd1e33e1a4511258952508a94c8a9308da250c98692d3248d228d435942479675167e1ec97ad8a96796533e1a3228d5b434df445988bba5c579533f33c446eea5cc70a12e6b19e4ba3d0d4c6ea6514b10d612c52e086974e55e1bd312cca154858a5ca92cd3933f6a0da9722c509668daa74a1b2974e46121a8b2a72a14e9718650966a922eca751471a657cdc9becd714be62585534a537ad857ab7374bd6625ca932d9f25141326528d8ca4dd2927f1bbc8af4b4cf25c894793f224972c54222494a5e96b3e1a85) (br 58 (k 7 18 0xf66b6bd7935d3154992509a26511d9f99e98c6c58a3c19258a5d5e309a66fc344f636284453451e515594f53186e549b91e33d3386d5446d52699bf252da86aaa2c4c94b849b1c50ca48fad9394b4d12c44d0c9346cb6d11f559f99e85) (k 8 16 0x8f2670d10d46d921655d58820b249123647aa4b122d1464932689421668f46d5325142689135496224c992528d9ae639ec2c61a9490c8d8b186a526397c51a6850b1c58ca48fad8b68d354f0aa1227651428debc4de3663de4284d12c5a6b1d9c4b58f5523e7e3244c94ea121ab14b95320d1334d9e8508311292ccd1306b3d99e44a14c35484dd527b594892652506f22ca73d8a74b9121650d4ca4a8550842cfccf6494d56d3f33da265044a844b91e579b250aa49ea828eb24d13286fa8491264d92c4d12a857aa4d1564b1928a9264c928446d2d2bd52588d350d1426ca92e9414351a4a5854b4d9a6ed494a3a33cb132499a868ba51924d9226895320d13548df2646f50d9467c950a6d))))))
(br 137
(br 99 (k 8 19 0xb115286a245119258a5c2c4be4492e9513f428a2c2ab6a690d25435448a92c663351524a9b264914214595899254c542b68544886324a28a9344c92a8a9b264954555354492a288954b8b12a4c98a97414e97224955095222515649945887f2c499508d9162a14a9b4225424c92a8a9526c9927514254a9e2ac8f25ca126d162a54f3096f58d574ad4f2569aa5e30a233f4dd2d53897a6f3f56e2ebd1364490a3f9762af314e52b4bc9ba5edfa08dfa7819e241d2145dcbc454c83a93d50a1b2f4b531538544a197a6295a73412834f27298a6ea7a389bb7d4f10a9929c8693f2d9a9414de2ea5) (br 105 (k 6 13 0x13f55d47444aa93f22569535429896612adf344e62f51f371152556647d84aaa6aaca9a889934ad852829eaaf6933e2f0d115a0a9e4de9a67a1ea3a231b) (br 111 (br 134 (k 6 14 0x13d5545994b49455311890754a42885b2a2aaad048a9154c65f530855265f5912f4c6c6baaa34d262a8a2a36549998b396cd4b4aaa969a264c44555665dd4ad0b0ab491717) (k 8 19 0x9fa228ea5c874bd0f25ea0a3a59a635714a56adca6a2a26b3f295695354228473aa8528934a95d2f59854a54ad98895262c593550ab450a1442d5732294ad2145a2c6158b65711d4a84e29b6634cccbb1dcdc878398769709359aaa50a44bb9bdf4afa5a476ee43898cbd11ab897aca575654d2631d0e7119bdbc143374295a4912b50a62aa84d5437930e978ea4ad545494a5d95b319b9941b264d559d9b84acdd676105724cbb4389fa9ead95c3c9fd2e4b56f4ad1dab8bd8a6576ac932ee6e1265dcde2e8f)) (k 8 17 0x68aac0a1a0a9aa3a5a88a2f3754ccc47a6616e53cfcd755a1a8b0a14285b8eb570b717d93a0cfc5b90f5f53c2cd3123f5260d3333d6e4bceb3751ca15493135d2d45817ad72ce825072250aa488a1b5f14b2d48c6c648854d5425e96e56833e83375bc9892b1b283531315568261d345065e2863698d1c5591e3466f3554c3c45a1e68a5e4b5112f453a866e22d1e14295454a5584b18d90d504734dd1726f0f5bc8aa629bccc22d1f3f6ca5c5348933c9725b554758545cca24e2a23c23d0d97d3486aab690d98691f1556c9bb3c999168d92d61c8b9ac3c26497509a2d745d0a19e50ab659a633508986942855689bd052f0853091486a6e50d3c32a3655a6497956a745d4abb))))
(br 135
(br 153 (k 8 16 0x4d5114dc9bc5d25145566cea5aa2b7cbca2aaa92894a2f455d525554f626e8bd152535cda4a52f4bd6c97a2e6b897cb429a2e4cabc4dcab509254be1adf26e55aa6eea50bd9a91b4be1a25d47d7894a5f4512f355d6f2294932248b25c2654abb30dae21a55cbd37aad34505254693557622293454a497a9ea3c6d3725a88a92d76bcc7a937909a9d46d1aca645a8555549b26bd67555a73f0b9b3ac7abcaab2d11a294154d4d51d11554d79b8a5554d7558a2cbd351974186c543662aa4a5a8d94932cbd94ab2235455569a4a68e15aa5d15754562331) (br 141 (k 7 13 0x505114bc2ed17494d1b99cc4314145aba928a98b9a245cd157d8c35c97296d214a9922e9a505114be62831c755d8765c63cad37a0a8e889692e73f33e2e930c2a69328893f33e2e68b4c505594452f988955169ac3) (br 165 (k 7 13 0xab1264ad2fb4ab6a6a63630a152a237514a55d44b7a6e22d5a6497a4c9364fd3e25f3722c8755b645a57f445a349b2615cb487b1a4c29308ba94c273b18934bd475bea641b1cad99e13565a925e99d5322c3c9168330ec631d371cc67a8e2314d539faa4a993544497d4d73a882aa96eabb) (br 149 (br 97 (k 3 4 0x6b24c5bcc48b97b15) (br 73 (k 4 7 0x14a9898463aae438ee8ba2299) (k 7 19 0xa925a7325e279b267c98dcce625e8ad8d79d1963c98df19d6c061a09a263ddd8f4bd29b1dbc6c95fab2ec2cec396e9b9226c9be63d044cd346fca48aab717b19778315645473579b24898e431315295a0d7631e4a0a6b2d5491145db226d8e5da0c2654aa68df494d1398969cdabad8d931c9121863a6e7321d8b4b5775328a9fa629aaa62f69a888df94a2ed3))) (k 8 15 0x4e5114b425b41a3a9e9fa224a53f127378be0d2f13797a2ebeade45ec2a28a3a9e8b1af1794dcc5156192a5a19e8b184df94a22d316d4368ada8a5ba86f932a517a61d34cf4fe6a2ba20d524b98e5da2c53d4a224a5566b653e9adf30e5229e8b4dcc315ba78bda6a7f2d888549a73f33cad99eab9779fa6e4b69f412eea7cd64a4fd4526f354462a3444b97c2308b29b2621a6cd727e565459298b4dd5b26dbe7322ac397d4c5054a67a7e29adf30e52928a0cde2a107674dd7f30e5e50496a52accfc9fa6e98a5b4f0c75156192a6e96aba5746137e5347534544676cb415166e515379f83caa4af37e53171996387345e6e22ea937e52346de37cc741cbeb763)))))
(br 111 (k 8 17 0x26e97a53692c641a94244bb1ecd39bae6b326e23a4dac737b9cfca2945546829ea7e514e6554735cd69d38b0d0573282b9aab35ccb162974528b35be98e2f6a8a969fe0c4ff067320c50535b2915d5b03632b2b19061cd67739b93762cb330e5e0f652d8c832ccc394d6c52a2a58cb4e4c51549b1aaf5b454e6154794186c95415d5b9babe35abc79598ad45586132bb51d1569cac9eab6a0aaa9fa925d446acca4a94598d650cfd155566e514854549214157ac669a7ebcd1555584ca16777079bba94689b31586a5333) (br 149 (k 8 17 0x296364afa0933a38a7a4d8f3f24a68ad2254b3344a54fca7d3682a393353e23370ce5d98e2bd663994761cbc5cc9313330d5315152b32963657d37283bb0fc9b8e661966adcbd6b22a619671b073436828dae7932be97ad78722b33129afa8b575788324c10ec655d5f5b4cc8da668895e53963150d9a0a962364a9aa2ab30d64dcaa4bd332c5418d90da8a957615e8da4c3310c24cb152ab76320d8e434b11aca10fe2b8995da66b35dc5bc55a717) (br 141 (br 155 (k 8 16 0xa2e14b2da53f524b2b12caa9e366b33d04c96365a2a7e596a29ec549f92669a66598b7b4e9e214a5b198b35d4f58d9e2faaf55cd91572cd52578b76cd8e2a083e79bcb49765497ab131e6341086de5693668aa7d340d9b1c55854199e2992669a66a6d1c5156b51d4f4fcb2d262e58d1752682574a6cfd17998cf5053f4c64a68c74499a65351d4c515998b32bcd32eda22cb452cb598b8bb4ce9f1117663a9e2bd6631cb3b194945ce72f) (k 8 17 0xa7cbd3f14b3d0a92bcfe5d99e5ac63a4c92acc6bac3539f93fb79151aea4cfe66495494fd3d58c8aa7f338b8bfab2b6cf4b98b9d5f2e61aff310a5216da98d265e33c9ec54a4cfd8ba38d751cbb29a98a0c4b9b245d769330e9f4108ba5e73b98d721ac6a78d745d066196645c8ba9f2f5d93f4bd3d4c5b228e9320d8f4b266524b3cc44198699d3cc79794f67a8e0af4b8a962d6e8b98f7359e7f5f25292a2a9984b96e7322eaf21d8b59e7e4cc1ae7f17a793f6396762d4fa3894a62ad2c59ed321a2f51d316a7adf414a5ae14b6911a3a94ab30a5a7d34cf9794d1ae86b3e8f2d)) (k 8 17 0xa92ecc70af479575d98e4fe3a57e529b88f14ac72a2bb4de960a5a8aec9aa6eafd1a4c398af94a6ed5b0e4ff265d8a8aee96b308aa2d525555ec3166b3b26abb4c4fd294bc8363a6e1294bd426bb1c9aa5297c3537a5dcc2ce7e5daae4bccf2953f1a69face976b092a9eaf4fcc715e63976aeca68297ae631eaa23caf2cab9cfcc74bcb79b894a1a8b0f622d1e97aec86a6eb5b4c4bed23094aa3b1e976330e59cb335ebe6997f04a9cdb35b63e82526aa2b89fdad7f2dcada7ebfaee579b85cd2e9bddc57a9426537579a66cc561a2bcbb34e5333))))))))
(br 150
(br 135
(br 104 (k 8 16 0x1395250b28b411494e4ca86a4a4953515b392834926a2caa46a15e6b272a4992bb2c77a24aa4924591a479324a2272a4a6acb20c6197ad70a2dea6d13c98c92a549d089d302a8b2439162591a479664a926b49c2a5c2a732496720de9721455649b4aaa16a0a8a22365655415d44da6e869af45153554b88515426c852c52f450cb7536da459575555254d6c235d13a995535c5595ac92aa6bda549a2a6f3f196899ae2c5064d8a9524c9292d4cd4fa19689d9c9a93242c355acf) (br 107 (k 8 19 0x7b4c563142658a1325973bac24d864cecd2acaa2ca44354aa6cd69e26b4fca8a993ba6a6a46a94cf42f0e8b176679966496e559f45796e3b8b74d8c92de9e9927620c71104a10d47d714652cf655d42955242a1b454d69e53c1ad4a32a8b5b525314d828d527d193656d575515351bec34115294a162a4a5136ab6489d4a4a95e832a84775d850a956f3314f546a6b1a364ce1632e9b6165f252c21474f142389478515361152509469b4b8be0eaa1324f64ee62c3) (br 101 (k 8 19 0x4ed0358d1311b9da522dca6309675553137d3c8684da56a9206b72c4fa568959f50d2b78a1f4a1434ad45894d9ca12d38b436ca184579224694256a1a5ed945697bb5214ca206b7a96ea4fd995c50d164c94a68a51d2b9ad049fa623b8a54c53fa38b0a26a7ddd4d4c5552cebaaab5b4b99507c61444775bccc26d2e17744e6a9da5ccf4c55a42d134ad8e2a5295893b4ad56df28aaa8aa994754d5454ba62c313f95a3685a6656c8dc2e8f25) (k 8 17 0x8737cbb34cc331cb724a9a9f42ecad6f97a998a9c2e4a0a1a0a6a9da944ed4b8513b52da54d4c65640d494d50d5553114286a632ba79dca6a622f54a4b85ba624baecbd33cc356a0c192df30ecaaa9655d682534974fe6a18edf25d3330c2954d25d415d97a639de5e153b299485614a521ac2cec5e8bb3254a21adf5059e9fcd53156c4ca2a064694a29656294a61879f135034ad2565c92e14ca294973b852d4d7b58d1b26252caece4945d96e5898f4fad98340d6337c994966e505354ae2610a529164cb24b11354ba62bb26245af44c9625b97787282a3a5f251465592e95a265d9a658b7c95b0d5a8f10e5491e26689a9ec2ad2972953f649a65896e1330d4c513679862acad2bcd314a4badcb124a4594abd29a98a5692b0d429b))))
(br 141 (k 8 15 0x4ecb33454d4745356e9b9372dd662bd4d23489a15a32f51ccb1329285794655986c908f52942a9bb85497a579d4850c90a4a1458c93ea96d2152b4a525e993655d494d145b8993287d1ab0aa5a692f4dc619d44ca6ea54956628285a95454953798b5c6c8649625bd3d374794f504d1898a089eabaa4515255494abb2dcaf1ddae1a3470ad55caf64d3d96504d1494ab5994f4dd132cda6cf14f3a90a30da1a2b0a928a0a1545a68f64bd295048b4948f52a6251d256599ec7) (br 129 (br 142 (k 6 14 0x28a11eb4a934f27d2e3da62d72dca78c9689aecf2aa53529a1985535695269e98b7c64962698b16896e2ce98ab54153c64b459e252bd28caf2ddaf3f18e524d153e9a2b6d22de7e3459f2f) (k 8 17 0x64986aa94adf2a6559a2cf35c6199e33d8e11edfafa7e6b95637d4f5353f9bcd4274a7584c7a795337e7e6bd045b94f4f58520cc2a3c9b1446d63863956a76797568cbc15e9d29c7364956618d14cc619a2df5b8b730cd1152bd0e6c96b8df638af2dcab54cc74fe5e25ea7ab59f1126e9799f291439492934cd12c4cf9f98e14e4793729979ae9ba8f0b2ee2caaa94731cd7b8971528b3dc56d59545a08dfb0ddd922971212ea9cd57555692948a1214d116e6ba52bd16e94ab4639964bd92a498594a96d215e6895a5b94adf1423db1cd7ad91323cd114e47962889a26ba774f26a58a529dd1c53d3d2b4b15391e325a32f678529e4a2aea99526630d)) (br 149 (k 6 13 0x1354de9a59a624d54152b7c295bf3f1419f8ea9a8ab52a62c70af2c42c6ae5395abb142a3b1d4a28b4d56cc73da622c4d33445154269b1e7e9b9670b) (br 137 (br 107 (k 6 11 0x22c324774f4b3a09a261a5c4f53ab0afa3253186a6f331a2999414ce5e214a5abaec5ae5e5ae6e4f67ec7) (k 8 16 0x13f4cd0d0d3a78b368ad699cdc58996598bb2b45d99755328b32b45895acb2dcd310b56b24324d32de2215b56b24d330e168edd4ea4e4d9264d13244e9423a8ca47aa4b104164d8564996589614de7e59ab66a32cc90f61dd424794e56aed0a26ea1192ad2cca92c4b71424bb2d4adf029552c96f8a7265413441538691e9bab4856496210aad5bb7d2e10297324ab12e55a3cb35d86f94ea0a9e9fab44355ab72c458a6cb369b3c5bd4a678a0a7b2f53d371554358b97a7f5714a4e90a45b7d2e4fd5669853cbd3f4dc17ca74b85356d3f5353552d3c10b2f37d2e16d4a989dc4ba6236aca1332f54d4152cf54212e98a850625d3133ca54f4459866520c5334c52a7a3ba851e13a3e8e242952974c4cf12e55a945e90a9894aa14d86f8a63f961a0cfc9f8bd4b94b4f2ad96c7)) (k 8 15 0x1252eea494ab4ac6a6a7f431a35b4dcb394e4b8bb55caf25e6e324979f9a6cf097a5ccf4fc49cdcd3538c34789714a9fa6ea14d92565b1c9297154d49a184baec68abc4b94aa6b1e5e4bd772954d4c666287254ccd19b8af4c463c3498c768ed7058976a3986ad479a213f56952c92c4c331cd14d8d358c5f21c17d694fca564962639a25dd0c57962689a65de2cb3a93735388724cc358c20d9e187934bd5ca998e86a3a98a9b4715f4baa629ecea4a8ea6a633323a94cfd96df))))))
(br 135
(br 107
(br 84 (br 87 (k 6 12 0xcb9174beb685d8c264d1b1e4c52cec6891b39e0c5308592d1123512688b7509364accc456669aa6294c0c4792a93) (k 8 18 0x12519e4d98e9522e928fa4ca948d252899374a62e928a6aab1556e660f2a517ccf41c638720e23cab20d4a6786f448d12251a4a84a8ea4294ab711e3eb2492b1cc33c88933c7522e44a9444a346899e46a546799265986790f897c1c2ad364192a3ea94cf18d8c998978655292e9b2849aa4a7d64897d6d5344d8e102479e4330a43d11c5b073558fe652856e2a6534cc8945c615ecfc29495a291e4951144ea619649976a51d45b9352e922bd08923d6e508e695948574cc93584cf344bb325568b14aaab0a50451677334dd4d8a8bf993156ae6aa9a16504994ccd10994b8da83b0e5e12646906a526a8926a6d8b945654752553594a741074dd4fa09f69a29f4132b3a1062c92e32d06da5249fd854f4a6ca4a883d0495cab0a5b54f12a9dca68a53529524cf889852f4a59893f54d2945e4b1b)) (br 93 (k 7 13 0x12524a7d2143b8814192e3294216e8b1431b2be52266ab11683235121428b54672a50a1528fa46a6420c8d195129c9324d465215429d12530f0a24a42a5cb72bc50a969e294a15748acccc3b9894a36a9d055d2374f26a8aa9e8dccc99c5d12bd15e265465591a5e9354e5152653ad1) (k 8 18 0x8941e8299894aa74125e98a533353c2966681907174d91e49af464942419294991e46d294d47d55b2c52556d1282998af91e893794f45d424c8409e54ab70f69fa626794a8a8b1cdd3f2e65b99e50cbc5e9a31b398a611a8926d4f2ac495378ab2444a2a52adcd113a22d4acb9982362b334d53117b298189294c4890a4e92a6f22c9933d26af0495e898a848d34a2a3c9a24c992c3266499964bd291bc448ca4a9424dccd951937953d7a236bd688649426889d5eccc5e99e689330324d5e0ca694a5869707b5044195c9d15eab0a62b8f6a15b84aadc9925c4a93236aac8d275a214aab658852949d264d114a508a14eaad9213a29936a132586a315e928fa13aab5090311b54e824ca4aab5289a853294a122e0e2066154d36cbd055d2374f126399071710bb1aa7255e84a53abd32586c7)))
(br 101
(br 146 (br 154 (k 3 4 0x21a67d2d33) (br 133 (k 5 8 0x5145322ea78a559e6695ddc516569c973a3a9f5b29eada8e63cc4cf) (k 7 19 0xc1ac49f30d892ce83aaec1af61cca360e7ea7a364fd4f95d049f9264fd4661ddc8da9e56e577114195a976b11b53e8258e7e9cd9433c934a706b1ae64ad875f4ccada72a7a67590bd5893e4fd715ec9329ea5aea57e4c9fa0e2bcdf41cb731c5796f9f33eb763a098633ca7a0f414fe3699d1c53d4653d26b99738d8a35cc939598717))) (br 141 (k 7 12 0x14d1452969e8b90753587292771128a5850d2d2a6a0f4953d459dd0449946c1a273f19d33b45a0850d054a868a55de2e88caca0a222cf452967e2969b3310b535411568ac2855aaeb88a6a2d048b4cd4b31) (br 148 (k 8 19 0x51ca3a2f6922f3f41c5b95657a1a509925a50d5697a2928941c8bcfcea4fc791a8cf256cea1b695348b651694fd07594ea5526299acb95614588c9568ad2a8ba274ca2b4ea1e5412844db46a59959b450d6c0abaceaf25e5424788f228b223ca140a922e681cfc63aae8399f632beca0f667aa4ce89a56d14592ca81ca8a5a76a7a2c9f99f172c6dfc2a145ea1a4fd6352d3b277a36551659575257953e93f4e54752d2b8b898d6d45a7840a1aad31c50a8ab16f8c928666103434bd22d044ad3ba0b2a574cd56a528e9da5652d634ae9e2c73b40dbe8ba660f33141d8735) (k 8 16 0x296abd9c4e4d9a3aaf6128a638b20c341156df10651b44c3479354451522ac73e863aaedf14c7d30d424ee1b2b1559dabea3a7e40c9329481cfe9eb384bddd154fccfa58455732ba16a330c638ee9395c5cb3aaa56cadd9c9aa9b2b2571522b55a28b3aaa50a742752e5b9cede59d9d5545689729458c56ce1e4c93e915aaa76c244c1a26b8ad9c2b65bd053b8a9f5114aca155911555134088d2c452d415762aad92ba6b2589364bb94aa6d261b332b6bfa269997d5bcc75160e19d23efab798f15437525686cd2d3f44e6aa78a6a1aa2a942a50d3e945435866fcd656095df56d4e8df4cd5686c54551d455a1b352faa7d567631e160ee5ba748116f452ac45b1e2331))))
(br 104
(br 131 (k 6 15 0x1865ea722aecaac8c3a890352d3ba2a9226f6330e829acbc9bc4ca4aae23c7d9d89aa3cb71657b2b10a5ec94526831b) (k 8 18 0x7d5e7462233354d3b298af37ee7152e65de66970891445f1ecdf2ae97aaaf245d3b4be1a3ed6cb1b3cbc857b675b52d0b22a9fc0d638b9532b63dd8cc58a6d1c0e5e2bd5725d3f9293f8da3c8d89dadca92acbb2f62a2ec8aa829ccbc5ec96b628cb1097cec87a8aed9e830959b8a2cde220eb375ce1a56e722ad7354553141575455461a2f4b240d5345d1e3ecdd398a93922e9bc55114be6654e6a2f4ab15e8f6746b1924cc357392a6c4b941446b69f847a1b5b4fe4a4fe6a9989bda53f8dd3c4ee825ea928892a5945ec954524ab7ad8c911eaeab6afaae97abcbd0c9a8a6a9ccec52e72b0abb118a885a3c5b9ae7f2b1650a3cdd5ba0c565e99a56a482ccbd339c915525396167622b418690d4ed492f66b13))
(br 77
(br 80 (k 8 18 0x2c661a2741282a4c351145c3eca42a4c32dcca2c4c3368651f42a1b4baca89fa0e4bd959528d5a1fc972c4a9a257a46c94468af30cb71869d1524eaf48d32d541959a4e86491a4e9955b4504eadcaf16ead18e4b89722d52bd32cd45795a5b96245c6f5e89d2a47913a548f30725d867509f23d071b556459464b8975689922d5e2bda62b4c71e4af6686b27c575ba14638ae4695a0849f15d6e5899a22d7aa5) (k 8 17 0x4bd1730c94a7688a2e9aa5eb9869c5d2f37c994966e4dd351b235c960e5bd0b2965634c699ad7322f4f24b074ac8f8b14a83a564d485132a547e744788f3d8da324b12dcbd4b849a0640cd7294d4a0a6b2b0d72f83869d6c92a5f5341d9f791415452b11729b29293a89f99ec91b4b730e6a24e4a324b7529f4364a9669a62ad292a57a274992a4cd28cd36191b311b2948924c9923689aa4ac92c4b73352e2c649946af10cd354d136794b0d))
(br 74
(k 7 14 0x10720e1952e5289955b1cd90be4baa423d8eaf0368aa691642cca483a658eb116e478f64192e2934f4ec5196e54caccba8f2f1b32546e0e25c8daa4b189b0c5594a3f95ecd06f30c8b27672122699487f25ccd244b2bd1be428ce459224e44ba0e6914a3aa24a9669b2579624684b91eaf5e89db4d6354c9319a58a0d0744d9e11a8f44c1bc83194d24693254c1d86ad)
(br 71 (br 86 (k 7 19 0x19c505251f4df49a5e29a26c9125669be48916ab25c44942505174945337c8b64a8c3252651a06af2c4a7a268d9479f88944d25ad892a6b372f8f6505358395e98b4c4b95e4d52524a50a250729e899eda6b7135a08579a6531be4a14681d3d132c51628cb78baf42850a8992f22e97c945594285ad8a344d2e0cb3549662bb2269284ecdf452c44e8a14891632547354960ec3) (k 8 14 0x29434d036f8de4c9060df44a8c8334c6fc0ca634ccb970de1bd12ae8c72c5bf85206162852f475296522ef179a88d335292966219b451d485296364d49fd94d91453653942eb6bba6b8192d3c858f652a7e225632962e988bb262d36f84f8ee55a4c98a8cde4c9872b2829ab0eba94a4c9be4d4a59593b5d52b4e535a7c4c6499a16e6394e4a09e31cd4311b42766a32aaabd494cd23586294b16f8bd2c4c7294854593307)) (br 68 (br 137 (k 6 14 0xab46ecabad04b3a1a67cd45066ab4b0a5291b310196562ae6f4115b4fd07a0a9aa8cbeca505331d6ea535695454153eaa294759892f4c5339aa8515) (k 8 19 0x2bd6321c5f14a92a6a7d24a3796214aa2d050a9ac3451682b487a46cc44f9764395634d6e4b8df45c6f26525a28af2acd331cb6324c726622324b14c4c73a97aa10852eccd07321592669ad31579564f8d32ad6e1dc4e9a624a776393e7d1bc0ef651750a328ea2774a1de4a24a77c283ba1545a6a6252b7c5b98e498b4b02abaa3652baa490256a1b4561535141adaef253b94d4237c1dc9357956439bec92c4578fe6f90ebb2f4c72fcac4b9625593e2ecb16997a56d0d4c56e4ec876785d98e66a1442c945d90e4f98e2156e5517a75295428316e4688529535495920fb294bd9a5e8a517c399a6b713aa92b4b115652b2452962cd2f54307)) (br 65 (k 7 14 0x97a6b7346d4f12eb4a9a5286f37c993b8a5d48df13277b989290a3d9bf0a27c98b1ca73710a3d8ea16e5ecd4759885b8fe4ca36bb3349f52cac6197a2f4ea234cd928bd2a89aa5e35b1ccd4294b072629aa362ec5da1cb12ac9f0f6b734c28ec645d634ed13698bba8b3cbd9b82ed2e4f96e6997b37a793113ea5958509529da5ecd0a144d3b9a962c32f60ead) (br 131 (k 8 15 0x24ac934cb7206c5b0ccd0a32ad92699296697a61d9c34c8d4ed865e93b66cc4a097a6c99266957515414bd3517a5b94e4a15654b24d32c452956c76f8c74c8d34584e98e8de0c81a4aa9a5e8da27475bc40d3a46a4c4ef0621cdf2de8e498be4ed2fb9a562f1354398e4f96e5313e6396e6b61a843aa629294a13a549a6c92c4c39a81d49d51b0ca52acad1693c87234932b109d2c46b63adc505255ba8e9d95ad9152c912b4966ad326292b35427d) (br 137 (k 7 12 0x2732f46d3113729aa73525e99a762966246d31b9897295319a9dc4ce374f1320f652d050db2a7626e86d34aecc66b2b0cf4fc8da6e86cbd2b132a525e99dd6821332dcbd4bddd3f33d2b9a8b2b0a9acbd339c86ca92ac9533529662ad) (k 8 17 0x13f4c48b932a5052a2ec92ecd34c55e6196e6fab49aa4a52a2a7d081a66af2c48db34bd4b8d34ec9311a559276316392a5f536790d1326b1f54a19e972ac5ea342d14192a8a6f2c53598855a95319587d2645d576df26acbb52c2ae64c8bd2f8991d6573110a32875989eca9926988b799a2e2ec5d98e3cac72b6f8d91e4c93e8af2ac9337cb74ca944ed175d9926397a9717652962639565b97a2bc8725cb72f55ad492545f0a18e5d95657926a50cd579765e96e499ed3195d6d424589726e469a65e96f3159c37c99a695549499989172654a266819bc9937d2e45a8469962648a55b98e4b9f69e77)))))))))))
(br 105
(br 131
(br 104 (k 6 12 0xbd8aab2a4aaf35058987354e8e64094337cb39bc5d0b1354786696e8f2ce6ea29572512ba0a4a85c6c5b9865984e97b3564a4a2c8f31d) (br 89 (k 6 13 0x2b4993249d23a45d41a2aaa92a6b5714e14c7d29cfe2791726ea6a629ac4dbea109ba570b9293a4963689a9a8a9378b89d8eb6445c533f89e3793f9291ebd) (br 86 (k 7 16 0x1570312b45d2942aea3a82adbe125513e8de539431d26f174a66a2ac26cab5cd0a6c914315c49fa56a5942abcd64ac91929c88b29c9bab91d4a6928189723d42cd12926516518e640aa64e8a09bd7723b3526c8da3b694794ec324a8da26a791b8b9163786f22cc347af4524d912e45af4d64952944d354751e5049eda4fa22d35515259887d23cc326542b7) (br 77 (k 4 6 0x64a9ccd30cb1065928eabd) (br 74 (k 6 13 0x31c8d11723c8e8d2a71f447a656e17c8f37d560b294932c75891b2047320639a3cdf61a8453b3453b6449672a48fe4d525948b2bd) (k 8 19 0x46ac499364c91b29d14e638f65b90a25ca329cb117ab710ac7a786b2dc44d29a7a9c99b7829d0a51926c7324ab21cbd17ab70855b97a6493e7e16e532ac5b956589924699aa722c6491a993f87330cc929cab6fa840ea42a4a9a902b737d4267853d254ad8e39a36a1274df1bd861951b2152537d561353c932a15899a29cc3649f42858e6699213a37a9cdf6183ea84cd5b8754957a830b7274df509566783aa52a76491a66850cd5625ea2413ac3215424c99e6499a3356e55892b0c89a2d7a8f))))))
(br 99 (k 6 13 0x4ad11495170af58d0b4ad1325303428152063d4aac49d1154eb2453a7e089b2a6b2b26a9bcc62624a7d264c38d91b4dd4f818971fcaf0b19aa6e25d4f3f8ba841871750a069b) (br 103 (k 8 16 0x14711d53cfd5b53c29725475292566e2c67e26e9f94ead47c2c40824ec641d0c299f4a1ac70d16320d3fa196e6b9b94314c651625b993291439ba6a94a170d15e5ba054f171626481a52e53cdc55a6f1d4c55a112ad264b13652b13157264c951c94a76b7a7858c35434c43a9f525264214fa929328f9b8b2aeb414451d4c6271b0494ef3b364af5351d4466e1cc8112b0d4a44ed254fd574a6e6b4a6f1b52e2e4dd5f4fd5b1374fd5a64b6486a528ba3677446163647744486c5e2615a48c5c95264b16facc5896610a39b2488acca329c4c83290286d0d5aaf25257ac62e9b) (br 111 (k 8 16 0x115254972b4588a164858a5c6d569869b20c292570b13b93233aee6e2744acdd0d99937095bbccc81b3a520cda292a9ad24a1264b11773ba18a1a5acc519a24a93652c4ae143a92b69598b38acac45d5712aa111d3aa2a694448562ca48d288d853a23aad2cd1e13150931569a2b70d12b93ab127ec929abb0754d5151e92ab39b94955c98c44599415553d50d57b4c5e1b132529896e5893144c9fad294a631d12e9fc5d5a4451313641a27175085796f1768c0c2ecc32c4ad4fd31958ad344b1898bb2c54f0b) (br 139 (k 8 18 0xa128cc9226c30febb0d12552e29ec2a5d36af09b1dd5e13a4c9364a89b57ca62fa56af20e6f151922855f3f226af942264a09375c4f651502469429d142cd0a32447a244a6bd11a4ca555e364bd32e254979babe7e2fea327685abe99a7ed191d4a72ec58a319e56af3f86f1fc51922509324aabd0eb30ee378a7cdc2fc4c9b2266f136af4b889a866f141a2aea9a92a5c49bd15352570a4ed4357f2611b45256d2af599431f44cd0b50d5eb353c2cd5ea79bd139fab44a9a28992e3d8504b195a369d9fc6f4cd664dc9bc4e7e1672b8aadc5268ab292a4354394a76142af9b85d9626f067a1a9e15943476d25a567abb26c2abc7f4b8af344b72c45a68657dbb6156f5fcce51a5cbe07d2255ac92dcb19f85091a58c35292047d2549d59864ac2652046c8af204d964c343255e619665ba762aa7) (k 6 11 0xa7a7f1d115a0a8e88a9f3311155d3e47a7f31165495313e9325345ec553f6888f599431b27e59a2aa3a2221475254b34d5154fe272b1315395a889a234547444a18da5303))))))
(br 100
(br 131
(br 89 (k 6 10 0x19e9f90e47aa44694a669fc1523ca3cb8a1c9f1fe36d923665926508a1669b29725e9f93f9b937585024fc7947a524947522e4ca9636a3) (br 86 (k 7 13 0x12926b1d27f251358ea4b4b26a52c9dcdd7d92850f0ed9cdd9d8e93f1546767652277254ac92ca55613b8ea5689a53351d53adf13514aa1cf62e9494b1546fa82858e9370ab5f51f4b92a8c2dec5cd53b26b372062e9484eafa32957358ec0c0a325e8365428ea282690f5712ae4a28d4b1b) (k 8 16 0x3aa252512ea113f9a8ea8aa7419542cd2aa4752b4a66a4fe4a3c89aa5ed73441bc7d9fa850a4bd3d1d52b1611aa6f2526e659af154688aa4ad911547ced034a4a16684ee3a97a7b551d4a5830c752baba533513653996b4c553a142479ae58571575a3255d47508f9dae6819a265c5636a907925d2645d154a6065089f1ae831964398e7d23c9b4dd52a523a95a5292a3614f1d23a654ac659af1546d294e8df2a49d13a6fa8492b5d0a24ad724aa72854a29d9aab0551d4a54d62e46ca625e4a25ca5a7e9d25e9f99c2762a8b92f8e8548b2615fe6a94c0c819fc4694240a52478a14ea8d4e2369714e3fa7596282c72530346c4bd1b4a682975744bd8e8dc5c8d92f256b85062a328ea9aa74275468568af453eaeb198e6fa36274cd2349aa53035389d33546c3)))
(br 139
(br 89
(k 7 13 0x4788f4fd1a66a8c97abe3f91ebb14511f374a67e26a7d2643aa6a92ab4448da40af4ce2ecaa364f2494a0d15158da5c1fe363648db2d115182ba94cd23576cf1465eb5c29d125085526e7526ea0c942a70e68cd55a23c6d216751147122a8124aad5e89fc9475454afae623eabbb0924550225d1f8746846d7d6911f872537330ed0cdd4aaf)
(br 82
(k 8 15 0x4f51b4ad3315a6b94f370df9bdcc9ea7f690cb35d7a32c97578a733d765490d46d5a37cb6a8a8aa146b906372c699ae6aba076f0cf20ee6cea066b2bd0435e6eb48af2f4b7a76a714e9b1be6c94e57ab44794e5798ed7a091426f0314d3326f1320d4e47822cc2bd4ec772b53623c9b20c9ba965dd3fa088542548a32bdaf2f08a86853cdcb7a765b25d5e0e2a75d8831f5528d15e28caf5693657d734952b4cd9640d332bdae68c819ad4f0b)
(br 138 (k 8 18 0x4792e359069d4ac57a8cc32a44794641a56bd1854ae8a11eaf2a66e286af22e1a4cd4b40c57a2281a774362d7f5cc9da07372772b4e8af2a41aa74ea18e4e91e891dc40b44aecad7a21a8907544af41966e47a359aa70af428ba274ea5e9864dc8131c9d4352b53a6c23ca9578a94d84d91eaf4e85b2a5462a58e2a49d31d4e21a9b23c579169311e3f916a70934494e4db1ca95e847a8cc72a586d711b27446a255e1698da8b3d4ac9d548af4288f4fd7acb) (br 103 (k 7 13 0x3a8fa8920410a3eb451e89847a147526a479f596214cd4d87d2354ea914e3b936658cb4dc9bb5d0a234a966abc205beaba9628cce29caa26c4793665a8e7e19c554ba0643486cdd5e32d378dab48995ebb) (br 159 (k 7 14 0x26d1329cd731c44d37538856b98c57946538a75697acb1f44f5454a4ea1d5859a893928ad44caa11ead284a331cbd42a5c4b8a30cdaad0d4e51492c6c8eca59612ea731e2629cc728dae3509731caf4d94344d4e11a972bca72f5966b90c4e84ba6ca3216cb44d5a5113a19437cd437a14750ca3aa4a8d3355e35caf2857a15ecb44ca1a9d5a8927a948cb9a8cb42b0a57d3735e8a6d) (br 180 (k 7 14 0x47571575595452915a4bda2508aa2b4d12ed0a10a3a99a204454351aaf26ea1a564199653ab43354ebb44d14428eba508ecdca750465cae8b951122e8da2a99a328b8cf511187293add45165ea1977624aec766e8692f1967b55) (br 54 (k 5 9 0x42abcc72ecbd1374a4ea2a90a9713744d2e0af4e91e86a5d966bcd45797a5d88f3451332d2f85) (br 75 (br 194 (k 5 11 0x4bcc39aa7b514949bd155746c6197653d2c8ea1a29e6e9ea6b55) (k 8 19 0x284d126a928c2ad21426c8f578af5098e5184eb2ca35688323d762b499955351d52553a2417cb7aaea5ae6671c4ad28d4e29f455bc5ec351b658c3479558986591eaf30cc72eca32a49ea8457946adad8d432d3a5798e519865d8cb4dd5f569445690647875215362675552d96515354954e89ef49ba26ad9965550d26e8da8e97b2ab8aab3d4a4ea0d2548e24c86a0aab45398e61954539465498e97986751527d0aa4bceabd9a857a5263cd50a32d3729e4baf1494a4ea32c8b2b45d2ee75154cda2945475294287992e842b51e4f5294d49ad0596899354954e4d475496fa29d75b98cb29e9793)) (k 5 12 0x19619755b98428f29b23c9335e6e19733afabc35cd19ba8c50ccb23d5ead08f5095ebb)))))))))
(br 141 (br 99 (k 5 8 0x4c9868f13f25eca3a94b1320c9494b42e5e51d8342e6e2953f4564ad7) (k 8 19 0x8f137296f6b30a325e6e5da5e25ca3344bba782a4d14bab6261254a68207d54e2e97475bc94d7c8715257d5c25d475495f4f658264d157a23374bd66cf1254549d2951e50906438a5558ab5e98659861aa4bd11a52accfe05354d857353cd1224bd42811ecb2ad4a8a8559f4d12968f67aa4bd30d160cb4467a1968197aa50fa5297b2545482509a2a92252e2c292a14a91a2b330d461334491e509673716c9ba06a1966970a19baada50993466e94e6c4b95626689284b39be4429525264d19bdf4998bd214a5a0dcca7a5e599294353d4bd1625e8568da55ed7)) (br 129 (k 8 16 0x22240a1a9bb7c678a733ca7937416396931d3f33e22595855553533c295691b4976399e99c4e1a14e4193656a5ccf4fe172f14755cc36594e89a76af9454fdae9ba2227e5055d9bb5ccf37ccb9a8af20d1333cbd32e31cab44ca6a6b37b988d2f70a1374eabccf68a9c5795715e63d0d4e31e269b97c548a88aa9d4344e762b5159a84baa4a9adebd28dae37d351573f578ab67853936a7a26df143a2956af9794b0aaa8aa7a7a864da972f63c746fa5e9b8a1d5d3309765ace53cfd2f4de160af52aea3aa6adf1419ba8ea1b1c56b0b2f33e1a2163b29) (br 149 (k 5 10 0x4fc428ea2eca952a6a8a829d5e52da55b2bf3f85b7c53a7e5cd374d8a714ac2cfd1589b1d4b) (br 137 (k 7 16 0x153204505492eeaf0d6f8976b88a95529515b4cf45e94b85169a8d3c20c975394a5e9569b27e8aa6b73142b6853cfee69ea9e8690d4dd04a0b5d8f2f14153c53c558eb18a5284ad2a5be11553b1cb335eae9fcdc26aad29cc3454bb6f8976b89aa2a6697aa717a9b13f9ba6aa163c745493e598cb1f4a529ca130ca94b93f458b38a5beadeaaa750d4ddbf33) (br 142 (k 4 8 0x42868abd4b6b98f3719e59c9533) (k 7 19 0x52ab75f59d5152dbf43153a1ca5490df92d0452e4b3d129a19af4f29ea18a531eb66bd1c6fb0eafa9663cfc6b8c729e63a96cf92cdca5949a2a7e0af35d6661d5d6326f5152e4b2f0d74deee9fccc35d5b2ce5e4be864a67e50c6552d559e94f4a66e4fe6711))))))))
(br 85
(br 137
(br 170 (k 6 16 0x1515753f1cd6310720ebf97f474ca4499ec726b532a69b4dd619f8c722ec74117a262a7575416399e65c0cbb09f97637b5d3d1fd2f27e8333) (br 175 (k 5 9 0x4cd0d2064ba673726f3f51c8da8e98a6e5db3c4b9164dd76d708b40e82505313363707) (br 180 (k 6 12 0x58c97c0d3f57458d4f6b1b225e9bc0cb6cfd4a4bd1d46eea2a32f4fd074dd39097b1e3683caeca1971b58d038a8a50cf4aeca52ab51529cd75dd048a92ad1) (br 190 (k 4 5 0x2dec70c79bb3cd70cf6399b07) (br 185 (k 7 17 0x9592a4d94f3f26a98ac65d98e8db3c27cc7344b79f8de67976d712a3333f9a8cf4fc8962d495376aba9768a98b284d79ca6658d598da1b2f2c24ad2f639394be0645551595758dc1c40cbb5bd1b58e5e29cc735e7e2b4d12ed3e2ecc767a6737) (k 8 18 0x4cc99a344cad699a844fc42a931b4dd0d979314bc9aa6297a5d1b4dc9baed9e4bd2b4dc97cfc9793e9ba7ea112b9fb2d8e51c9fa2c974cc97b1c67aedae2c2b6a6ab2cfc9fdd55d5445267ec72babaacb1b83d049f8b09a33f6b93f56d5d4e51d4ed1b67863cfd3329aa4c6d0d9785867ec746e0e23650515346076357539222c7cfc4767e4fcce6fa521a25e6e4bc8dcdd9e23741839ae142b5a9c4d56554e7e8aaa29ca06b199f412375d639412ba68c6c9d5d82de7f3727e679b2563451b4348db1e5e2c33f46d9e2c268cfdae13329e7e5da5eb727c53b1c8db3e6e26f3f60551574cd27ec75bd1b83e4422c95b1e7e4793546d9e62d3bb39634353346c95b1e5e4d52f18f2b13d4aebab2aeb1b838509366bb1cae93268c6d6319ebb1074fd6e4bd8f034ce6f87))))))
(br 141 (br 165 (k 6 10 0x12f50d675d99e59867c9596d709f21d9659892b2dae274a95e8929a26bb2d4312ab36799b0714758d9617c4b839aec7) (br 175 (k 6 12 0x40d33344b39badc9f32c23e6e09f3750d6665b3c2dc8f21cbd33e824ba8e9499b07041cdccb33d3f41ca3a568288a5ec7) (br 180 (k 6 12 0x35d76659661698e1665895acf1aec70a91dc9d285ae56aecfa4ec9d31c9e94256967374ac59cfc23d6e639ae59cbcdf410bd4ad2a51585329374ad2f33e2a4ae0ed127e97a868b) (br 185 (k 6 15 0x5ea77335bccf4a6c263a62d72cd2b18e6baee6ad3e67adf071496b98e95cbc42a2a25e5e35e7e4f829576d7152b3678d14aca1578cf8398f37) (k 8 17 0x33cb719ed745419f61345ae63cfd2b0cb2c5525e8a92f4a53f850b2cd72f50a4ad224593b4b86bcfc7f27d3a63c1ca4a572f0a55d93328c835b98e5048d495855e89da9341206889e467a35a22dd2f2349f35c2da226cb3d6628659b3c9f41c8397a4fa355a28b412945da65254cd4337161494d16ba564ed2b50e0e9784eec2bc92bb1abb4113fa0d9426341aea7f6b125a0d645ae834d444449b31d20668ad72f9be44a1afe9fa56097294b3b7add9f5fd3f27c569ae59b3cc79b86b9439dd060e2073727cc797e1c294bd1fc8b25c9d31e0e495612c24ed03516baa4d0457682a4daca0aba92d9441e83591155d5954c545a0d34a09416895a50d1c50b12b2af26ca931d4466f7d))))) (k 8 15 0xa747437cc74fd4f151625e98f4b11da0a3c11553a3b412bd8e6fa7e9b08ead29896e67d050d4a68e2dd294467ecb0df5395a29caf37d33889a208f57cbca727cdf31e2b3704693a52b2c54af6829b93f52ca5abe6fd1d3b4de6a0caa4d2d432a6ada86a5a933527e6fa921be9d5445a716a4cfc79a5cec6f98f378e868d2c40d4b2f5a26b8bd1dd67159788b1269717a2f487a5af6a30a5d051d2973b659666793b66b7c54ca365a96b9aca8ea5ec71425ea77379294151413b54b2cc79f9be4fd3b9bc96530727e292c4ad31d4569618f4552d3527ea89be63c96832b)))
(br 80
(br 165
(k 8 17 0x13abea6629f654f55d2557594a8b1711794afa45e8aa9c94b292a9aa8a92c345162e99c744a49d515be2958f2b1455dd3f8ba1686c0c196974fcb38b93ea3a5e59545495af1b1be4e8992958e6b86393a6d16535255625989d5ec1c45d4740d1b42c8e89920c938b9be27e0685a9ca563881a169fa36c7274df58825e2e88b7d6612f1729d5d4acd713f9caba8ea570713b0b4cd2546d7a1ae5392f4b94a59c5c4798e4fc6d7737)
(br 170
(k 8 17 0x28b3b4cd0b26a9ca66292bbcbd1d4e533b796342d5b4fd394f51d63a8b170abdfcb1ab6ab92e0e2e73f55d3932935448ee4c536a7a7a4d5314cefa1b28ea9b3f5d55d4e6a7133124be930d27697a862cd318582f67e85a8f07a9a1b251254f58e9793f5acb358cb1cec2ecc7cbd0d338b8b10892a53dad966bb2dcc76f85e569ad8af2dcbd4b851af4b79fc5d0b4cd31436060b740d3337e7eb4a9b4f22e9aa673d898b2c5d2f1264fc752526ab12cc89adc19495155498ba6a98a3a92af60f37)
(br 175 (k 8 17 0x4cd3f14f94a8b1732a4feca9acad251358ba629293395c345154f94a5e9da62595354fe564fd534a54592c1c515334a62e86c0c5dca2da62e9f8bd10aaea06c72760e20661d3d2b97c6c95aea869078dc4c898a1c5d0b15b8ba664cc0c8f5785dc5d1321d664f899a7f171335d96313538b325c8f24c99ab62cd5e47aec589351d5664ac4c57c0dbe29e0e14a4293b134a4adc5d2524a4ca231b5b95b14aada7e5fe8717435112870b2c6446871b10720e2e868aea8b414463694c0d8e45d252ccb716f0317659c4dae177170c735e074f46c528a45da36534cd251255da9d7b37) (br 180 (br 155 (k 8 19 0x7d10e9521428c4b25c5f4a99a4e90a2153ea70f242a942149b4e4c78ba6288a3a958a785a36af15ead10a14b1737c7d368121882a93a694aac44a94ab30819bd2a1ad0a528522268dd9481dd4a53e9136fadc4294e5289d28d6e40d0b29d5e59b5c1955d0a9434cb4118e8199aa7a291340ca712f170f65893e7d05d548faaee5453e150a0893655f171b2949f54a2953143529445bebb2365d595574a73ab0a0c72aa36970e64bb349d4a94abd) (k 7 19 0x538c75495e1a56259907207455b857967456c8b32dc776b92b6697a44d1b2f76a4aca7a0e95d174a9ea548b8bb8d8a9255718ea1a6509fa0f2b33b1d46d0da2a14215395f6262ec9725e858d844a92858694f4350746d3b94832b3b2b56d0da2d949497d25e5ec6d172faa3c75534a52a4768b7525286a6231cbb2bd3f4365625e95a72c72570d898531f636a5)) (br 185 (k 8 19 0x25f2b26a42aea4fd8e94c5c5455d5de2f0d22f1d0bd9f91635ec64a553275464bd2527f176392527ea1b1c9d45dbf071458e9355d4852729eb1d298ba1b0313d272b5a92a8ababa995b2e6497a72bf8ee9eed57d638aecc52b6d575a9a1b1325e8ba0e2ef2f45c95cfd07b28a7b5d07a291741cbb92c6c4993e25f134a51150d0327e97c5d0b5391742d4a14b1731d0346d5e2bc9327cdf41d5a20685e155d46d0d22e81a1a4fc9d89a168db1d6215f1729c9f41c2562e97b7d6646d535bc8ba1a81d6d475b91345d1b146b72bcb36b86150a52a4b1b0a58dc0cdf26a52a631356d7629c8ba6695a0631e0e8da4a6f2ae8da4b2f0d731e7ea897d7b37) (br 190 (k 8 16 0x29f1b44cadd1c95a8e81b7c4d425e8a6516663a556529463c96b624a4aacca515a4da5eef1713a4b8a325c9d3655a255525394a589666b96e25695194a4cd5255942da364ba958e4e49d24aa95ec1c504df16e9527c5492e4e912a763894a2e85a36c752852b1d5e2549d5891a569665152522685a3645d0342d5e4f88344dbea511746d6e11f1740d0b579176fab49aa75761398ba36a510737ccb4512b5796695668b1aa29c9544aa7454c6d7b37) (br 195 (k 8 18 0xa79369ecbd8ea9c4d2525f1b45d2b16e5393e4a55e6b9beb32a6226c1946a9b1cd72b63681a168bcfc4f56f4a62e9d9174ee3a9985796652c5d474fe568993581d6c31cd785a3a35d2f8dd341323e92a4eadc9f24c44d294954ea51264faa58e22757595625995a14ac746c9d658a318e44a2c972449d11b92aa57a475295151b195755953561c1c1a48742c9f12a9321641d3f89a06a72264fa4a85a958e5354358d3340d5e236cc9b5855750d332188f226aae9e599606f253e5244e72c758858e2e86a2289b7d3f4cca346c8babd6620695d6c89d1c4fca551e26a99ad6e42ca72dca52bcb36b94354c15e5b9dcd720cdf8ba1689a36a5046932af25cd78ba268dacc4bcd78da066fd3423c52b7e2ea7d6d7624a3692e9994681cfd631334fe2e83a529c9549a92a9d15292c6d7b37) (br 155 (k 8 17 0x2141d4de6fa4c4ba1c9f206859252c69fa14954c90725d2627e854fa9c4951742c9f3c90342a9463a569fac627f17a1a6631e3631e06137174adbeaf13e28dbe12e52c5cdf57ab45159936889c2917aea1a624314c4691e46655d4d4f218b03792172922692ce58eb120e12b13515be20e37ca72bec699a7f398bacc45d1d446c6c1aa62b717446061ae3613fd594a6b65d4789adcada769992981a3650d5385a2659b5c53e5e349ae5353b4452f8d93158c9d1a5be23c9f29c9d2be16253352148da960646d4344c8f2c6a8a361dca1a9cd7579bea514535c5357943979856face2e28a2f345b1859d8eba28b632cede4d4a581a6717adaec54d334ac4b94e99c4d0b40e7e4fd332069994f63545392a8a8cd4954e9252a636bd) (k 8 15 0x12f35cdf18e6bc4c97a7f03226b1a0637d669fc5c09e34a9c9d638a35b96622c91274a95e9870712f6b9be81a2651529434c71e46d12ab32273f8b9254ac42ca49d257455bc92c6e0e44c8ba0e81ca483aca85dbd0d27a4fd513364a42c6f5e21689a372f226df236d716f514b3ad9139fc5c4a51b4aa4a9aa8b07e19bc639ae2a35b2cca7cfe2e5153b54d3f92917575454955186853e8b1735e3a2529fc5d0d8190b4bd314ec42a6aa2c744fea685a77258392f1dd3d4e4aecc51d54d0d8994d54c48953b947453e8b03312bcd4636970c754e268ea4a958df858a7b5d5731d478d8df10da88df31ec75b8b82556e4994e4eb1cb1294b32b42dcb142a6a52b2c6396f8db0c52af60e83)))))))))
(br 107 (k 6 12 0x344cf2cc688aabd125085448d29d2a57a5d98e67c6c30ea5a66a71857a67c2c4cd4f46d7a578612957646da303) (br 89 (k 7 17 0xad849cfd7f4e59a46cbe336be17aad95d1b42d1f170bd42e2e4c8bd8daaf2f20ea727c4ce2e4be364cabcc385892787267398ba0edf1174bd7a8da0eb714352d1b4cc5ed6c52ede53cbe2e4ec734bc878392f89b442bd2f8b82cabd2f8da26bb) (br 104 (k 7 15 0x2dc5db3c2a8ce3c94bc195e498a3434931e49d2be7656ee652caf0ee41b7c4991f3fa1a261be4dc555b4fe67171154f62e11e2396953907175d9392ee9dc557a23c835b8bd2dcdf888df8691737e262dd114351399c0c50c5da3c478b93e678735b88f2fa260599787ea791eb727d071b09340d6228c9d5e96f07) (k 8 17 0x42d0d06961c21479529632f898a1c5e968583ca943cac4a92269d81b1caf089c1c2a91232c5c2aacf039f917226a2266319a4894e8a34ec4b3383d91303206934bd5757af489a160cebd24499274a58b84494b034cd5ebb0b189a768595ecf08f5e93f544553354e4e93e44d176f9035783794ea327cdf2756245d3315ebd5b8479061bd4b3291b274af4294b9aa4a44f0a528afadc5c47aae09a06a988617d0631a66b75d888d453f2bc4d4434c6a259d319fc4c24c993b852d054f264a989c6d9ead05519c44a757a54962578af6699e20e8b95e8db344462699a0e81adcb10a75195e5baf55a95089cfc9d31651c5caf5e9be2f56213c2f07c5f0a589a0edf10d3f638af6786ccfd5110c0e7175eabcdf2c4b722ecf2755a9b))))))))))))
  · exact (br 95
(br 133
(br 82 (k 8 17 0x4f4950778d95215d5e6a956b327c2c9664948523cab5495ebd1be5aa82147b5a82990958fa8e93a26df16d4f53689966b523e548935e92b25a98df096a2294c7d4749d136f8632cdb59284290ebb1ad132cd6b53c28ab28292a4d1311249acef6c718e284bd598a9b1cb35d93f671be6395e678968a2b4a8244a15112bcc7282775d8632ec9f31d362548523e9ba4ec71516fa5c912ecaf49941495670d18e6f8551bf511e485244999beaf4988d952af5990d52499c6d7717) (br 90 (k 7 14 0x2631f152bd1494dcb42a4eaa111b0ee3d95ec73556630c4b8386aacc57b1cb4a7254af6621759f6b049e932924f1b3545492ac75991f63e0e0955995349576622cc95679bc4f529216924e5318f88d4c49757d643d91334d8e46cd525e93b1d5d599a267c445e8d52e60e31d2f47) (br 106 (k 6 10 0x2929945c852ba8ba84bd1665e8b36390768a2eaf08b214c7559364b95e24cc34cd42df1552cc8d4cad245d72bb) (br 94 (k 6 10 0x44922ab1164bacca6a624b88b225425c85d44566d316624cb368a669287b8babcae942214a62864a25f0756e2ec70c649666899065585d44586a9) (br 74 (k 7 15 0x67c351715e459a6a0acc9f13153493a371147caf2161a02b555a48d21b4115e57a48c32ce2e478b363aa446cab5987f1d42e87e47a4c559266f1264bb7d8e18f072ce2ea11564b95e22cc35493e24d8eb9149445524893e24d8e698932ad5ed1) (br 58 (k 4 8 0x45d0757b24a111659aa4d11925494285) (br 54 (k 6 10 0x27ca913e549a2650b3548623495e499432515669a8e2088bae4a91c8a9152a125a6c943252eab249854cb59285) (k 7 19 0x2a916b9324a127cb322ea93440d531549924995e50c94678ab44844aac972bc899a6a112657ae4a963854b1d3e153071425c9528933e2e156b92444499ea98684b50d505129921cc92348f2456926c9f2a50733da2851412c95215307152c2da47b1b2cf8b89f0df2eccf4c9225495e85688215116792ea9344913261a65))))))))
(br 137 (br 139 (k 6 12 0xc7146d530c4996b12c935b5335198647da74b16a52d8619f7b24c5cd6d4b5196b699ec1eeb628cd352e7e54cd54be0e1465eb54c759a2c679665a899445aa36a99d454abb) (br 151 (k 7 12 0x662a4d931ed6a984dea23aa7c4cadd471b16a3645710ccf1735b519ecad96e3da3e9989f1ed468b17222e1a6a94154d2d43e36c3236214918788f9846f398892cc9a8851be66d951d1f458855dc459873534546264a3ab7413458eab0875a8a13d8b36795636911469aa156c72a50d4cd4abb) (br 136 (k 6 11 0x5196b699867b0a3a990e4fad647d8662c97a3a2c33d479ba5b1b2363991626e95295463458eab19ebb) (k 8 16 0x51aacada3649c458ce96cd5576b23693a9623eaec324e5266e25b3741d5b47d279aa1a31ecdb0741344b59fb3c34cc33dad62ceb630d4123cd54588b559775f0b55e9496891b9f98e868ab156b71b2cf24ea5b0e6b5927eab867dd55d1769fd564e9ea729b9274f63696851966618a3b59ec9fd6cb590756cc624c9f4b907c0a2c296674c9a26195b45aac6892259952508df5296abb9ad4c1e6628a861d26669ca5a54cb72acc316e619fccf2ee6b4d15630d6b2ae4e9c86caad4b99a6e525335b55b4f5378d84998669d2c49abe619a6536b630e968b1332667e1cd5d45aae6b4715333cc3a5861d2d6b3d8c74d4afcb4af947a5cfc9fccd164fc67a7f374cd2d8d82551651a249310a46d7a59b64688ae6cb1d5633d771d)))) (br 141 (k 8 19 0x14aab25ea5b3cb730c61a5ebd06caae6633cab519a73f16e679865152d59d3797b445d99e6998657841a65413453330e5f0d10625e83b590e69b1c0f6b5399412951518351e7e4f6d25cd6952e2a524d94459f9b1325b93e3d94a2d3116788ecde2b81089b494bada2b675183693ea3294a0c56660d5448daa31115195ea50d9444af51c55062c638992b3a66a34588a94a8325e92a969ea835314a67a8c8accd761223da2a579b25ecdc4fd5b1995b3d8d92f6a7411425ed2d66455492cccf52cc943d863063fa8e99cfc5ae6ecb976286969fa66b31119ba671569c5c27c6f1ecc7acb172dc58d7356d5312e2e3d95351d3ea333c8b99eb318e5799eab032906a95e8a95092e5199e2f5496cb0e8245c16ebda09a34730d7369851aaccf51c594bd4fe4b1747e962dc871a2c333e1f07) (k 8 17 0x51ca3ca4a3d2c6f9865bc7d3717a56c6b5b9870f27c1bf294dd1fc5907bd831e2a59a7e7b28cdf2728ea829fa7a9ac1e965d93f24a9aa530732ec19769faced60de9a9ec37dac9330c47e0e5951f9f9665dd4ec71713752d6652d8669854a944a4d5ad8a32bcc915ea99265ed053624d161aa6c954af22d7654c93a5acc2de2a5ae7ed314b8aaee1ab15adb0e2e17661c5d319382bd56a922cd124c52c5c25e9ab3a2e45e2a98b0c61a2ed387857b55292ac6a9564a4ab5ad27a09923461ec3087a2d4b5cb4e0f33))))
(br 151
(br 133
(br 134 (k 7 13 0x19e5162225d4a0b929d8699a5ca5a38b4aecc73445497268b0cde3c84bacd5b33d072d0dfb9936449a29988529525968bd34468d1d59a08b344e6eab0b9b995615257a955b25ccf41852abc9731cd9598b32ae2628a9294ab3998d914e9727586c9) (br 139 (k 6 13 0x5567253e529e85ea9467d6682b5139b7a8aa598e8dcdca285395e834cd13528da67a0e31caf598b361b24516c6a18cf41976999870f) (br 104 (k 7 17 0x16a6aa2c44a0ec713b22d515a8ea6aa4ab30ab51e8231e5aa5a1fc1296a0a5a62d1b64a6e30e1fb7125649494465a9ba1fad149a09494e65a62d1b64a6e33e1fa318e2bcbb678b51d4d54956644a0f991068986f5048352c57cdcc92ad663549544a0f8f14796aaaacaa283a9a9e90f4b67292e145365a44d25a0a969ba1f7b11320eb6618bb5999ea6a0f67) (k 8 18 0x14a5aaecaf136c909d3a96ac3236489b24e8913649d9388d9dd112849d354d94b8b5285335e5415d8c92ecd557acca0ae6a5a5a879a561454dd4555947594859b24bb1be99cb50fa29aa8b10f6196a6aa5430d6664a7c166a916695206e6236a14452d9ea0e09544ee69edad070a6dd565556e6d4a0f4120e57aa28dde6922cd6344c65166896ec59a869b41f462eed096b37c895e541a4dccb9a6d07cc8a3a8296dcca0a5a9bcf45dd5b25513b9a7b4941f1e16aa28da4a9aac325a64a1f6b19287de43997661a264dc9bcf48941f2a43ed6bca4b67c290f141a4dcc89994969415ae933d149a09492ed0fb5a2507bd898a83734f45052db992dc2a7b4941ee2c714db99128384d91661dac619dc4dae7790c93bb5251d374117525555a0a2496aaaa6ccc94c1c99d3e92bd))))
(br 141 (k 8 17 0x86aa76b5e415b59e5cc696b63cf4d1a48a4a76ab86863aacd19fd04d8831f268aa4eaba0977730a5214b5616925053b5261a30ea62d5a32d0bbb9a7a5a94968b0a31cb3bd896b44b55aecf370c98698e8894959d534fcc71365daf45d9bccb9f6d6525514c52d5a93f54ca6aa6a4a5b0d99852c3463aa4bd254d54fc4ce1a51a7f972c69b27e4deee8221a549769999e63aa69b618a2adb495050d16abaa8b2d68c3d4f2522cc4f56aa5106cdae6b71a29ed66822cc572c659946bb27a4d97659ad66e5cc41941b9a8d4b0a5455415195b26d073722aa5a825eaccc3648b1b06a35cc86d4c9fccc731467b13652a0ca4ae6b3a2c4a706a9a66bb30e1f17) (br 137 (br 93 (k 7 11 0xa8a673527353525172a73d0a12ad8e235aa86d04a088ab457326b3d5a88bcf573509573727a152a4cd4b76889a91a5a99f95618599a28d2d5be31d0da09352dca5534b399cb44ce1a5e477c28458ef0d0eebd31ee631c8698f4121b33449395252d19e8acd5a30f) (br 85 (k 8 14 0x49d3f1074f6666189749d3f27e654cc9d99f074f56b551926885cb24d599ade4fd2e292c993d7c639164bb262cf39345434f549938d19f85290a3296b9729b734f45be6ad199cb44b6925d5394b5519a98b28ec628c4d51224ecb91abd32a0e68e2e7e345490d1a389f3454e67d51adcfd8e10b3f28cb2cb56931d6386d04364cf86ade6a96b5e45a9df0a33cb5b468b1f4992d663a9d852de6a9925cccd122853b27ebd8392d2924b8df3b2f5a30f16f64d8e4b867b461f37) (k 8 14 0xb92d4cf0d5434de67acc5a8b551a6e0b69ba8d9221ca34ba1e6b1b26fa7e2e4cf0d15c94ec90a743ca15c8e64ea6eb52829bacd467b12e267552a647a1b2d505372a686c3d473b0c95c96e20d6a2a6b718c7b31e1e1b25197263b24b513b3796e830c737a5d668b12e0f69da5daf41eaa0f645ad69dd56e655ca8ccd27af8c7436821eccf13328e1a4798e776a45321aa999f3d0bd9ab465a17a869a27b0d699a2ca9cee1ec3))) (k 8 17 0x26aa4d04c952d2949463a66434bd5cd7b41d315255314e9d91631ca754d3668a0e67d0c2f53b3660e54e9a8acce1ec3276c2b7c58d8652c4b54b59ccdbe16668992df9dc7c5a8b71aa5caa694abe4a682b5998b5106a5b0e7628d415cc4595f5f52c6389d2d62a83b0d9250d2533e1f174dc4b54b99a6e2ce7619e9b3445e95552d4d8684398697455a2a9ccc33d15525a25257a4cc7718c99a2caf868d14cea73b87886aa73b13a579473393852d415a86a53d4097a598baa19b95330c6b28661a74a19868b2be1f3b1554556a56c459a24e95f1587cce2ebb))))
(br 137
(br 150
(br 154 (k 8 18 0xb5aa6ab4ec59a9ac30851b5526c972cf16a3693b30c5e96ba14b8506eed09f54a525396a69a2a46d27d9e21a1aa954d4fc36b3f0a5305d5724c9b29cddd2e2ef61645a96bda127d4a1b361504a0ce67e4e69a2d661aa44fae4d9678b529a67b0c2152e6996adf29b6bc299452966d08d3c2a9a37ca6b0ac31be63dac6fd4e3e67ace2669dddd4d33e1e32b3958424e76df4ccb098ea9d067e5ad414fe4e7719e31cd929ca6a2ed62c33f5455ba090f27d3b2c2a0cfe6689049144891c53a504a7549221e8894344e922548a9649f48a268b92644a2449d2a8ab20cd32e861ea5393289731cc942864a7432a5c85244bb5e95b2dc488cacf4fd6ad1) (br 133 (k 7 13 0x2d44dd1f5493749c2cd6b53c285db7cc33688547ee2c7141a9af433d5f37d6b4cd4a428df30f0a5cd854f56a4ceab490c734ed631cbb6f867a62a4c9d1f4ed8699a830d15b33d0aba8324aa35acd7333d6ad1) (k 8 15 0x17727e43c81aef1b27f0d67d04a0b0c14aba9a33355d27a0dac9b99e559338682d5573f50d3d688a55949fa92ab1959faae6fa9615264aaf3f5a6cb0da0d7c27dbeb585aa15a250d57618bb33d5156d3d32e86afab691243eb6a8a7aa527ebba7b75a0d4c2d6852f70a46e82ba9491946798ea4aa7616154aaad34639a25097a194bd0bd32dcd61aa9553a8b5aac81a7eb733d0a5ccbd525a9194a4d849f99e5bb456b1d186284972d5bea08b923ca99555cc3d671614f5bf37818b5152599265bb7caaccc5aacaa9d067e43cad8a5abe94b2a15b561555266b2989595b5a0cfd37868bd1924f96e5eb5aa68c9b2a1456cab33cb7a9a7e2d6b9b2ad5a33b)))
(br 155
(br 104 (k 7 13 0x1224393e51952b323685976cf4fc24e766791ba3a5c9da3685b242557559535a68da13e4e946b54d5662769f21e2a21d2e57e7ed32770f09f86269cd53942e3e46d0f4d49ac7e7623ab518e95355358884bc7d3f33d261929ca746d24464ad4bb25d7aab) (br 158 (k 6 13 0x324d916a37c9f509921765ba84c944903284c95299e2ca9ad2e7f1755c818b38ba7f3321a59b0abdaba6393b53595506069fc6c67a1727) (br 68 (k 8 18 0x54d056b1ab5d2826f4ccdf45c64a833510aba9aa8a9419ac349aa93cd26a6a9344d6d64d6826fa668b9942acd33568234cca364f246a545b9a65599e40cb72ad922ad1b638ab34c935e90331d777305ea7c6386af6639419aa0657e7e8b93337d17d193f40d1726a4d17aa0a568631d3f2770345c4dc88d333cc9126bd2ed0331c67c5ee7bb081ccd4759682a8965356928e93f5366a4d62b611a62ed0b1a76b6554e236ba6f864977354762f85) (br 50 (k 7 14 0x7b4ec9a897a998eab42c9fa1a8bb4c8dc0c81aec28f1533d4d9a97aa9a069fa2f6118ea98ab34e7e81a2e22aa6cd5034cd3f45ec3bb22e4ed268593f43556819764d4bd40d3f45ec3a9192698bd31d3f40d4e31d0337869c3553b5863aa6a3a76ab34cbb42d6a2ed3b6fa2f85) (k 8 17 0x2aca3094331e46b22a518f267a0c81a2e40cd64113e51d0b639535ea068b99f9d1a65d9564551d4d57238814aea068b8b528c795cf3454a7e63a068b9f4454cf418c72a4bd358cf3894233cfa4d1566a9a66796e31d765e8d6388df45d730d22a6791d5c8bb34c832e46a26aa94fd03216c745cfa45d5d4d4bd2ba5e9c6aa22377152cf5a467c545a90a6aa6a5295db491767a2a26a5ed05b15748aa226aa3ab5da8d44ecd9ae97a455525366b552ba9a8da63a062ecab549f45b9a65e89d5aa548245c54a7e8198e8b9f4a09be8ba3c5497a0ea9c8aa7e698cfce9645e9c48a99e454cfaa93337d172d4591765597c6bda8a93e8bd2d52a4117d843c867a0d6aae9be8b9172f881ad4df24d17359173893f27cc740d1753864cd48da8e9da2a9cad55d276df16a64a6a8ec5ec385)))))
(br 135
(k 8 18 0x2bb3947c4e91f494345757a15983ae48123da72256f81a7e45461abb85869ab310d52d4a9989a31b156b99965d977594d5af93150d1f2ab274ccb757ed628c9faac932ba34ed67b13a9fb55659d855a1b6512a7b3559e24e99abeb0c542f62ad122a93e14197675ec8b99a4f0713b2d645d2d275d4caa19435453b83cc4a8b3d87352baa48a99ca2a326a5b1eb7ad70d8fa7e176b721c15d3f99abaab0caaa9144fe767b33cafa7667b545ccb933cca546c24cd6733d5f4ee0ec39a899c35494fe374d0a6d4468d8d3f0ab838bb67c9e6a33e73530c357ccfa196e9f8cb364b5ac6bfb069fadc81d7c5562a5a90d2f4d1559ab3b06cd862a32a9a3560ec399aa62d268aac49d7c32e0ec320f531566ab3e4e0b5d293f41cbdb29ab3b8d8bd40c8f13544c344372f1b35461b1c55a366a96b63c1e6341)
(br 105 (k 8 16 0x16aa6ab757139a6d1cafa8e9daaa12eab436833f1be9fc1c30d332be55d1ca3adc9f37c594d95589fa38b0a9b5f5bcfe6a4d499cfc57e6adf9dc54a094b297850c72e596bda76a5cfe6a2824c967359c9611876f1ccb931e0eb4c5ca3a2e51c599a35745e7615556e76b908f9ddbcc79f94755d3f45e671d0b58197a65976598b72065eb0d0b5c9472df3f5594b4cc5bc9f9aa074737efa11e1dc89b7a7b4741d3f6393f55e1b3122e1559fc754d444689bf159da8647517999030773449559c5e722664fddd634fc30d5927e66c3ced1751cc3af645d3b13e53e9d4332ede56c4bab751536662ad4745ec75f2b64cd3f27d474b96644d566a4d5031136f04a91335b996681ae4c798c7c2d5659d8c3a8299cee7e29aa497a9fced33a3a0e30d3b51e3f1b) (br 100 (k 8 16 0x4ce1aa496b3d5455350ca3afeafa7e5255652451ec33f40d7d1be9fb1c37d4733d3fba93f51eab5393d04beaaa99a7b1105999f7527e85d5444a1b33a0aa232d3388893dd59524f55614b59ec5cb7abe5567e205bf3b22aa4a7a4fd5722abfa7ecb8a940cb33459f27a093f1be6688c6cafa6686a9a344df8ac7c214a4b6ab530ea89539faaf5545676a191555682556671d1335460e5470a58d519e89f99f8b11d8b986a38cf83dbca3a7f0d54e96267072c7854f48e986a9d2f0e41d8522e6fa4e83d2efa199b0af2a6cfc63a7b5158c49d3e6f99e9fd2ee622e93a7c8bb7ccf161b9a06b296159eeb3fa09876dd635bd3f25c4fa7f33196df16381a7e4b91f51c9f4fe662dc83aa4852d5be6b08b2ccc399897364a92dcb530cb381a4e30ca76f8944cd1f23d3a11e9d4b88f1f46d2f4a5548a7295be084c35a906bf35) (br 90 (br 170 (k 8 16 0x27e8bce48597a4466b31454506069a8b954d5247d3f4558e5e9034d45117a7b45ccf4541ecb755cfcca1f4b92f4619565d97a65178bd254512065497a974fc32b3d1520dcc9f93f54e724fd4793a2e5243d922992e4a99aa2a1954155cbd0ce45a5c8b9ec55a073f454cfb99dc4fd27153795666a4ee72a0a662a5354ce3a8ad8454442d42268c220ce42173354d319ca3b99624a4da49231c45c0d6555d3b214a14c855a2d5215731d3f8eacb695e5391ab3349cf30727e284778ba66277592a66b3d) (br 175 (k 5 8 0x55e6293c1cd158445d4954d4281cf45a4991e5aa2a49d9e6c24d6a741) (br 180 (k 6 15 0x2628aa728fced172c31d04fe0650aa64e4fd759889dac2a98e8a94f78249d1dd68aecc7322853d4ec8e8e5594a927688b097d24c9d1d2e731a4a7341) (k 8 17 0x93c6c41d154c53e5ad0b6f99e834fc9390ba38bb528bb9aa5c33d3fa497a59cbb9daac8a93910a599565ecd5a246d3b27667acd0b27e8b27650a8c5eaae0e4e515476c226aa4a7ea126299c0d399ed2c6893583ac222ea154d4742d3b9e999274cf46d3f0e449e362ce7ea95644ce0650a767915d5b60e2853b9ea66839b179564d19aac24d67a8aa3a1536a53d98a669aaa499d64b6a7a99a0e44859156890b8385ca92a9cd50b9eac24ec4d5499eace93a2e83a3c98a4edf2765b9534ed573f0954291b81a76cfa0e1c9a89ac0ca12f60e22a99ce51d4d5a247515b088d8ce5b49250895cc922d4872b09a34926693ce434606b2a76509e4da8c72ad2ab68ca99a0df49d861cd68e28cc38ba162a5616058926b498e90b45c4564ebba0e8de3ca9a2f7f176df1aa9d9568db3c5198e4d4bd55cfe8373)))) (br 85 (k 8 19 0x13d4e53327e9c96b8fa673b28ea1a7e99c7451d3f364ca4fd0750cd48391b2364e92ec99668ac9d3e1a327147072ed9e46c731654ed7a275355ba2c9aa5c9a996679a2a317a5999e65b6447549584d1a3b1e7f4111b283274f99eb7851b1e9f33c8f839394763f7d09ad051593927a384d5524fd04a708ba094e6caf4d1141a3a22c72e43990a45ade7eb7893a7cde50461a8c911731b1526197297364bb6791d4e63f732768e84593b2746c93a0ecf23ca4a4f3f4e53b27f1da0da499a222545267e9d398b62e4bd16d0a0a133c9c9d489332ccc31865cd2d164fd331163ca7f4b1792a57a659869d4b89991f45d2db25051f5dd7c83a66939498f9799f863cfc4fccf93a3a98a67470cf93946b1977bb18e4fe67074f68355) (k 6 12 0x619762f4c3839122ecc3329352972e9ed4c83a7a8f10b51e628ba7254d4730d1727e4e49d534c67e4fe3ac70b36389d29c9128d864eca332d6e5eb542a53ebfa7f1b))))))))
(br 81
(br 129 (br 135 (k 8 18 0xa5ae4bb0a125d612d66a98a82b3a5a94929a9929a5a4ec3266ada7e56c9b2eea66195349ed656cbbc1adc5ad8b60e7e5d927ad85dc9d2da9a86a5b3c4dd5b584ada6eb0e0e525653133d354de2a5bc3dd6c9be0e4e53d0d4dd314cc99ad2a2ca49ac9f221a294b0c9333e9696cec9ba864de76998a5d6e52a0a729a8c932cb59f85c96e79136b5282c92354a515552833714b5766eaccec9bce45aa6eb0cd62a54cd54a59f17) (br 150 (k 6 13 0x187676449bd2c0fab6dd69ec8a7a93d04a09872919e618751b4a55b6ea26d61634c79ec44418cf4b894cfe96c889494254932b54d54516a751b49dbac745c9223a9525291a2954b5d5930d) (br 100 (k 7 18 0x2d46d2348514356d4f1a89ab6a1a4d575aab5a2eb5553d7dc891746d29ac96c8da669aa52baa0c6390aaaa5c5062e4d54159e3a86a224364e8da53732822d6528e8815652914ab99dda49d93b26e2e45e2299a1a94a4e53cb530a26c441a89b4143637371179a8a1cd62a99a6e8693b8d91d436534b) (k 8 18 0xaf23a93a82b50b79fa7a47a9e2e4552742ca721cd524ed056a5b30e45d275f494a4f69068b549d23e8253e1d6a79094aaa9e8b25b5aa342ecf6619110f7274546a917948b78d93b415a84e9aa27682b546dcc5b84e47123e82af22cb3b229d28288dd51b23a88a378729e4e6c2c6aaa4da6b7d16e3552967dcc506c242937695aa0c6190e499be9f8175524cc6d6a971865989d4d53d4e48b987334c44ec5420f3d51e76506631b4a56b4b05326d6e579666397622eb34fd3149c88a631b15e9f93b155a84dadcb309b5b90e4ec993d93eb531cf21ec8727d0626450aecd1468b51726897649cec93d4d2f37)))) (br 131 (k 7 17 0x2146393b4ccb332cb6284f246cc9b9816d52599a2b9b251a1926898f1b32d064b86898f1b32d57410508950b79db44af287069ed0636282772853561ad4324ab142b5618ab65d5437d5246cab345925c98e29e67ced652856a14ac92d5662ccab99d2c68a36638c765c3c5c96aa495e26d1b32c4ad2e2e22e935251b2bda2638364fe57c5d66d3) (br 141 (k 8 15 0x2a74b59c9ba5a92a76d1186a9a5a4fcb09a3831939152e770d0d6a9a2261b1c508549333b2144cabc2156ea1a084d9a28510b4909b3990a8aabc8ac444d91229a866e475294f4831252949f3710a3915151499cf51d9bc541c95d475598adccc1861a3acb59e2b4b24a364cb2bd4a4e84d4954b428855ad059228aa7ab31152433e93291974150ca5cfc5dd4ba0a22a4cecad8a99fccc50c961e2ba2dccb2e49e5650aa5cfc6896e6598e61969624c95a91d30d73151594567ec0a961fede5754b4f91557acda717) (k 8 19 0x4d4d18aa4a99a96c31523452d61cec496a661868dad53a190d34676d3061435566199e63b2c27d415a9416483fa6e6ea584dea34f1128f0a9688cea7a7acf1599b93b0f11587ccd762664cd2587c54cf6189aa4a9489a94e61d2ede5793f99b24a1a6a94ab624cc3999359dc3d964a54b2d64d939a199626ccb9989b32d734e6762d6973f1163d8b54d9962753743444a9eb3ab29eae67629eb930c9f2d6971532e4eccb9993b4cd4b3fade1dd111eccb4f84ea733b4cd5eb369c5c65933619335ba7626d414ed4b09dcfd725a96e09d2b8fe99cec6b50c8b26d4b598b99373b50e2ad309dabca9649662e5a687b2c4e84ead4a19d996bb0d343e2aa5b0e2edf099a9653b2d92619761673330d6a14950d9e8aa9e98b0d33067d0d5b4ed4b8ba6a1de1a63b2e1f27))))
(br 158
(br 131 (k 8 19 0x42d431666f9154ea6a6a94a2a4d95b95e2953563854e242a41ad76068598e8bca45b54f4ee368ba669a93593d256a29254ad51a4d4c7294af26ab54b91726693d24c74d59211b93d253555d044d62e92a628a84a93a64ca53349535a0b4c12ab55c4a945606a491b8b88ba8685ca5316991749c45e371564da492a7299a62858c926ad326669a169ca4ab58b9414c416647aa6b52ad9ea7cee36324c74fd3593d2c93a16565694e62f55) (br 129 (br 105 (k 6 19 0x4ec16f375cd6b52d5f50d669fc5c59a962d6370b435112d2a08b99bc553922b351414fe3685a1a88cc422e61ae52a435414e8b9a8eafab288ac73f22e9da166facd315aca42d4d188a1b2d) (k 8 16 0x12746c9b354af2ccd12ec8ba6a8a8b7294a72bc5ba16b31179aae45baa685aee6e11695176e6455274a54d1aa859318ad06d24dd334d51145527af9175053145535446aa46d0b2364d96737a5a849b94b4fd5f5645daba52d669fcde2e19eadd2d3f9a95b2dd3f99a6233d3f167412ab0b4de4e505374c5358a837b3d5b29f3145430c9b2cd159da7e4fe634b127a0dcc53e76988b7295475654935b29a0da49d917ac8b7a095985915a3cde361355292e59a7e8acde22b50a4ca4b95156193a6ea394956cbf95e4f99f4728f6f59c34565a0d3d378d88d264528595851ab90da3e8ea54a8424552b8ad4d1889555145d98e5ba94b93461b2d)) (br 141 (k 7 15 0x34569505274dc528d532c3b9972759a637f28e31e6e1ef5ec7a7c4debab8a923589593a8eaf16a5592764afea5aee9bb3c99a1aa99a34f087255422b25b94b3b2bc2ed4a5ba8ea1a08c32cc16715142a549676659b2a4d045a85d8adcc2a5964d9b263986454c75996b4b64857a0d3315e50992b342cbb9b82ee999bede2553e2ed5eb3136508a1a78955788d2d4954fc544aa668a9659bad2a5cfda717) (br 147 (k 7 18 0x4ed332665dad41e48aa67416589e61b241732d32537869662d5a22d62e30c3facd8e2cd5d0a564a6e96c345ab4428ea56496b173c8af32cbb06faf99e4f87b4dd5eb318d83052b254b869a36325a64a82c34cc4a1929bc345ab442bd6698b1c5ac5c66196ae95ea4b1c2cccf64a6e96c345ac5c67b448219ec320d8318e68d8d3327868a932d505371a2b5358ab4dc63ad52b0b) (k 8 18 0x14b474dd8e688abccc4bb133b1a33726252d1e1b2d53c6f89dd5e96a18a4a9ca4ad5419ba9f290a94b92a284af5a95350d4a0c2d5ebe2793e67d4d5d5c5662cc9533da32514b94a669a8a0a233326692ad33b42c177334a4c342d434b5a8578af59ccc54e96a09be57ca52526692cec99c2c4cd2531e2ac3648284c959ccd3b142bb9b8444c95656aa292b33296a1cd529276a5e4c85a66a5ebc9da7299a97a12a61bea1366969de1494a6aaaa6e196b92ccb55b69637e673f26a5555f4dd4199a4a32e9649545a1c545954932cd9a58952dc5d9d895a1da5a717)))))
(br 74
(br 165
(k 8 18 0x26cb337c58c358cf2f51e4e94e8b81845a53039da6625cc727e361ec8d1e4872a4994d88ba2a8d91b209370312981c7cbd618df2f4818b65ec1c3998e4ea6d66b514a539265499e2069724d7242d8e4a41e53aa7264df05d23cd14eae4456065ead44e8f24caa58631c54b0e370f0bd33cb512eb328e2f52659b1e162f4cf2d4c717a9f98f4320eb38d89dc3d472171f08350e1eb3a4ea3c6c8fb7d86ab094a2f73504b56195620c8b30d3b4cd1b16a5ec2e9e50485ad45ca36ab83a8417259cee3aa1a6e94a1a5854f224d14352585a662c2a7966449a30b50e3e2d4a12e4b30d14957a4c56a59c2e362cc59a1b036f8b52848aae4c329c53a246c97a364bd4493650ace2e1123caac99364a108b284994992e55ae4379174fd0e55acc9aa8e55ad60ed3)
(br 179
(br 105 (k 6 10 0x16694c2d0343494a170f0c394a1a92a6e87c6c9dc5454e1e9dcd42dc9f8a8da22ab73d98637c8dadcaf838af15e8941d6717) (br 155 (k 4 6 0xb731c2a6c7859beab112b3) (br 135 (k 5 9 0x2d4a75ea2e6894363c2ca1a2ea99318da66c30bd4b94e20e47a2d5e6392945d8703) (br 141 (k 0 0 0x0) (br 85 (k 4 6 0x4cc9997d2955951e830b) (k 6 19 0x13b45c2ce2f3311623b3b54d4f5654950d3f51d17444a0ce515283332b69da2293cc4caaea8bca56b031865997a14e63a2c8392e67a52c32cd6b0b))))))
(br 193 (k 8 18 0x11b2cc98a220d153d164dc0cb317b0ba0ad40a18da670742e82ab067a5d3627cb5599262670b4d53f46d5650cdc30c8fa2e0614f9aa8a93a2e94a7ea0c0ed6ada665585e98e8b30cab346161a263a1aab45c68b0e370f12954d33839292531f4de06505734de3613299b0d7754c61ca468a074187859a2c5e96a9b2076b16b1b8b86caa65c87b258d92edf58f18f6b85b4c26ca1a668597aa0b0cb313661c6d6a505070c72660e94c6d56172469ac6aa2c2e517505291e53a31d4e5b87b50d3b2f56ac3266ab27e63a1a8bc6c31d16619570b878c304c994793d89aa74ab265864361646ae48fa4a496362acaf878c36041520f338baf443e6aa0a3692b443d96615e792f53a53ad5a759) (br 200 (k 8 17 0x4cd1b2628ba2216f292a499a0ad5690d9a0aac8190b2d5664990b46d5650cdc0899aa228ba536b1877b22f5b22e9b81a665585ac0d252f57157517346164fd0d45e370f061aef1f2671d46c5aa672942d722e56922e3aa84f25a5354a485ae5122e4b52853245db2d32166788ba164cd05692064c93659a17555a90b30d4146d07558869a33b45d531aa3551629cbd1bd26505174d898ad5870309961ccc99aac9fa1a63a2e61c6c50606b8aa68b9a30b8788daa692c3d0708da1b3b5dd5398a8a9bc0d1f5341275357d3b2aac327e3e86a4b3517a5aca44d5414cd7a688b35ac5c5c96a68c2da759) (br 207 (k 8 19 0x2dcf24cc0caf2f459a849720e85aac8b88b9876b1ad7b26e06ad9179995654d4931cd145e1621a8bdbd818dc3c49d4330d1b8788da7f0f558795ada428698c3e169992e5ed5b81966509575f21640ca13d8a1498b5285662a6aea1b0b5590f8dcdc1525cad4a122f0f8190f619575511f43606999334a51f4960e25298a6f038d894d4c8dd061e16699a2c5aa6c9bc6e2e0af1e8a232ad2bd2e4d12d616d311724b0b4dc81a2e9993659d556a10d85cdd555582dcc3b5b364fcf630ef6ad937034cca0a52ab0b930e06b8aa6a4a2e68c2ca999e8ba1661c6e1e46c61c7d4d51c8396b29116c0aa6b5a3646c8b99c5c4a5335c9a25ac2da759) (br 214 (k 8 18 0x8fa1a94a37532668ac5d0b1314ce1647dbe839358bd6499a6a8ba7e6b22e8da1a8aa624c6eb6903d5e9a20f24cc0caf2f493a2a92a17595a84cad51a2d52e41d0b55892a9f1750d04ac8adaf71f45d3342d3b6995b5091f55d7c2f69dc5cada771f46c5a9670b37da61670b4ed1b37ccf4b869a670b06723e172746d5647d1b2ccab50cdc0b59aa6293a228bdac61ded5b26e0630e66559335057754c61a672945da65052945e3631d17344c31b2bd2e4b58586c9be5aced5316e33cb74993661c0c61ccc9daa699aac2d6528aa4a9a915a09154fe2ed31565b99e8b9415353b45da661c6c30ca72d606b8aa6a4a2e33c8968c2eb30f) (br 221 (k 8 16 0x2f44fe3a2d29fc764e92a2e8888ba17292536916e50aa499a0ad55f282ab26a8b893adc4c63e93b0c6cb3d1781a664cca1cc61642d3f5593f435178dc3c5a92e508a18d90b58cdf55cdca9894d0d3383a6e30c94d4d775061e26eb730e06283538d889282d94a62e4c53385b4c4552751d2544467a7e59c5c99c2c49e0646c9d8b8b385d044e68294da55f5a868a2f3b54ca0a6aa98c39395b94a3e8bc0c8b93161ccc61c6c9d93b8d926ab09326ca730cc781ae2a9a2e68c2e1e4ed0b2d49746c85a6a9f9beab9b830e769991aa9aeea0c3c8a9532de3f0324a9aa83072a64693e61a9a9dc6c5c9665a9a30b312a097746d418a95557d418395f3654159c5da759) (br 228 (k 8 18 0x9b2764faccdf292665793c8b75493222e92a2a79266b242cb39bad446cc34ee0e5255985893a670b46e6eab20e3291b45ee61871ba79569ba841ac85a0c5bb168b2169b818a6a9ea2a630b26c859368317a93b98cf2dc9326ea622e92c2c67a4c9ba185e96a5bc0e762dc9326e66345563657510726e068b9a2549e4a0aa694a2e9da169d6185a9525b98e9b26641a86ab21a8b9a263952c38dc3c4948ed0d3383a6e47d2926b154360624b414dd298d8b5504a093361ca61e54d735ad431479ba531b4ce2e505254a4a3cc6162bc8d30c2177d1154d3c851b491a32a6ab913b8fa364a6065acc0ced534ce2ebd26a92b442f535988798a9664cad6b2d3) (br 172 (k 8 15 0x40cb337c47e064553f4ce2e4d9664c54949533859251331b26259c2e822ce6eb5099cde1661a828393741d298daac8b8cf2dc35af6930a735b36c5b0c61a2e9b818b70794e9326f96ac324c61a6e7624cb9adc5ab0e6626a869a33b54d3355892b450d45cc722ec38d8639366194e33d6b035c553525170b930d9e44b46170f1565798625292966b8a1a99c2c4c96657c5c8b9673b10732a2ebbaa628cd5724549dc7ca3a771b2830328261865237020a94199c5d7a21e28cd54146d256891b2068da17312d29893a7b1725f4f3152cd6ad3) (k 8 16 0x45d7b4cc3ba9e53d871b24e99a7ea4a628892712583936b0ca45b942a906f37c7b2de06579427916699a0ad48888da67070c5c9d29a4c2e82ab09781a1642cb55992624e99c2d1b559433722e0d54592661dac45ed66b12661dec8bd6c8ba6e061168bb0e6634543558619b26796b4925298a830345cd18585a94a5796e67a6c606a6a1aacae98e68a1a8bb0e370f26ab4847e5292d4d3383a6e4c5374a4116b7adb16bdc7d0d81898a67415cd378d8c316994d4c5be3741878619325b96a8b1ec5aa6cb4dec9f9668aad31b8b93145d0d5154123a879be8bccc59c94b496a5cca616d3))))))))))
(br 165
(br 60
(br 97 (k 6 14 0x42d0f16a6a8a92d6c22531f4550fb988dced5942d41a789d1d47d354b5298a9354b54dc0c4f9535d11f43e0753206a99be23f0354d36b303eaa450ad62a2d4a15999f1711d505394b53a3e9aad1) (br 101 (k 6 14 0x20699ca52746c93a3692c1ca099f0f23e8aa3687a1b3b099a3eaaa4a33e52a929c94912df36454acd921aab9879a717) (k 8 18 0x27caea6c26c971f4a781aa40f699a6c9f5ab44107819a2b54f84a606b55394a4b936499b2cf11f2631d14e6793f2926f178184f8833dc0c2b8de8b94e7627e662a44fa2e9d49ae42d45aa6ea6a18a914aa7498b929449a9c7b2d48345e06c709f549a26798e1a29f0993460639b3d6a12ea9344cf3645aa8641b1d371b1b28389d364b9354306b6a8253a9a8654d5d49b1cd1858939da66ab1171f449a2a36a7440a857241d5622f1f55c8da6285cec27e2a83c0c4da0e63a856ad309f364a18b8d92849fc7d2d8d89d9266cc5e662d4c91932d0a527e0e4d912a10d1af85e25e3e4fa4c52b66160a18fb4dbe20e41cf649cec5051d4a56a2e5425049f64c5cb79299ba2e2d4d18fabe4fc2c345295a922969126cb3e06b3)))
(br 46
(k 8 16 0xcf10b46d7245ccf5d846aa5870f2362ce162cc9626c5eaccf610347a2c7b25d1b0d581a16b3678cf5d986b510d81a4e25c29ae2b58590b33e372d0cb2ccae14ccb3789b32cb33d88f26ca725cb92d59e2cd86c911f1bccf23cdf85a7e31e3642c9d4ecafcfc25d66b3a7e63c6d33838c746d3f87aac8f8be6f89937896234912ecf64995661859916532677124a6d85b4c4a53728e61c3451ccf94c7e060b35a9164693764c0cc32ec64b2c2d62a29cb59f966d38b94733cb79259f8b39bc5e3632c69a366591f1724ccf2ae0e45ccf30d332acbb22e6199f1b878a7a5c2f66226d4f949299c8bd47e4ab5504a988963929818a556e2e68c3c5e868d4d0d5c63e6caac599a26057a4a6ae4a606d3153166b8dfc8d33d365551224b1f55ec268cb61687)
(br 39
(k 8 17 0x26f3b51ca79a6c333c47525bfade20669dfc81dbe6e5ad254a69e67c2ca999ea38558de5329e7b5ac6799e171f12e5a9a2a7c9c63966679a624a68c7d671064bc9c59a073734d4f85c6c4ee3e938c72d616df0c78589b2066394f9ac554d6199f0f1964d98e6189b13a6c9524794ecb30d929b8d126d3330cbb5a8a7265a7171965988fa2e67c0d6a42c9925cb369a1f0711f11669d1c51e3ec333e0633e363246498ecb30d372ec22e0661ad42849b16a9f8a8b99fb4e2e30d332ed1b1875333c26e369aa86ab8784f93667c0cd332cb3838b31c4d512e50885559a65aa0e67a046a9be3465ab08b52cccf41cde2cccf41c2a284d3152b5138b51c90f41cb534d036b0bd2acd52ccb52eccf4d8a1448b3b08bba7a0ea50d38189a2d9b22ad0b59156699a25a87334d8e61d1e1687)
(br 32
(k 8 19 0xcf081b3c6f42c935492e15c931ed3a2cd1b6393347d0b618a76fb24bb1a2679368d837c5c7b33ca76598e29ca9618a9c5ccf30d770f0bd344c7858a7a7e64c7464c7ca0c360633e372d2165989b3797646c4caccbb678cf61ad48f8be6f8a723c97858bd3789b3d8a72658611e619be9d264a749b4c0f64bc7c6f33c8f37e1642d1f0ce9fc953334e0e47c8f33d3f8d8a94fc859768d986c73461eab13350d294dc4de8e61c344a53364a6e5ac7e0654ccf8d91b32cb32368faaccf8391b186679573587843c8fa9af496dc45ed74d1172619a70d10f5e94f869a3671a6679865ac0c4dd2e1869b225566996a68b1c83931475458f99eb3858bb46cc310737e068d98665b2430d1b22e062da9242847b24a95ead4538d924cfe264de2ccbe6fb4e2e87)
(br 25
(k 8 19 0x1334b4c94fcd34a49fa2a69c35372de5be8eaf99e4a69f0b2fe67a9f272a667a8e19e6714c7b0f7935ae171f0b3679a628f1f23d6f33d4f85c6c8ea524ee3e938c785b7c86a6a1daa66885ac2ccb63a7e33cb9913292531f81c3c5d98e61824cd126d9e2f89b59a2a5eaa4b9274c737d92137151a244936b34fda61524fb44699874f0bc3da6d6b171664b9be63899aa4c75591f2f53327e45c0d6a878b569c1c9fa8694a6e4de1a09d8a9669fb4c698d337922a3a348322aada7e59b2453cd181a66b58b8a3a2f034cc6498ecb2ee3e2254f22aa2a86a0a4aa78b332e7f178d95647d176f812e8b20d635a9930326cab32cd32628fc6e0e2528bc0d3326cab2ec8bc6e1e052b1d0343517c29945598e5d91f59a2424cc36391616b1f1bd668ba6c868c381a2f4f11f59ad2a6b4459c1c52b3e1687)
(br 18
(k 8 18 0x45c9f2ac18eab85a2e730e68b07322d174b6a6cb2ec559773316a998bd25cd9859be17ab58bacc4f868a0eb5364c9678b52f4de2a4a73444baf4c74d8c73d88393668ad454b24975982f53e3f9665387e3799ea98f6c919e968de3da5d0f65c0c648531668aa6d6a55b0c2b8a742cde26c8f25cf623e47c1cdf5591761b4c4e53129f3350d2d4a53726f0d09b5a88994c7e0613659c0cc32ec4e9be63976cb04cae4a79f8b98a8d159b4e2e51ccf136c353c328bb2ce6e2ce4b178d8a1a6667a6cb3166cb166d32ae0e1371723e94a2ec3187332acbb2a6a1a2e61c6e1e2cc6d164a94345096a30cb355929698a1194b5e29254c7668128a6aa5ab09be2d4de142b333d070a8b5138722d483b4cdf585036b13e53966559172ccd15ad64538ab5c96a25c53345874707d4353644a9e83a961687)
(br 11
(br 67 (k 8 16 0x50d294dc99a628aa6e69c345096a47881295594f837a6cd1b799eaf8aeaa668c75255668ea7c2ca185ac752534616df15320ca14dcb5818893468e21a652245ab454f85c7c67a9e2a686994bf99e9b2244c606b0d3e171b2a69b8b5972a99bf0346c399be539666cb2cc36484fc54a394f3f2cda60f652995611522f48530a6cd11a2b92356b1710347d8667a665597630d1733e36186c716194a670345cd185c3c19eb523ec943e06558b32ad962e4b32d4ab6993f4c51f8d89cad61707) (br 172 (k 6 14 0xbd33c47d0746d0b4e986639bec92ec9992947e0645e366f8b89954f26cd185ad45d917658de8599e345870f0d185a2a8da0e87aac455258b9869984c94f178fa36558b32d6161331751d0b2ae0ed3) (br 186 (k 6 13 0x5a9a73f455372fe9b969af99ea7c2d27196295474cd6a24da655c7c1a31f33d4f85c6c4a61692a7e9ba4e8fb7c6fa36999926996b0727ea99beb499e40d1f5a8b329cb52655369c5c5d9565296b0f) (k 8 16 0x1294c52d176368fa5ac9487a065aa94818c9294b58ba1f1520e93a2e87cd4228aa328da52d1417b5146d6a46d5687b549ba5233c94d3e169f97f53ccf93832ac2a79124954f4752768c2d294ee3e1a293a9f0b8d8639865ac2d3f4dd272771f6f8a54d48d89d65986999bec916a5393259b4e2e15661a7443206670de6199e8b14e4d98e6195665d8c418e71b1368d8e73f879352064dad44eaa28daac5996ad343e0fad067cdca9ac2449a31f16b2753e169f99613f8ea6e86a2a8fb252d22a8fad461b4e0624ea79ab0b8d89fa36a9214c737c5d986599a24dad4d38b88fa4b5118665d8d1b4fe1e274a92cca52a28daacd343c4c8a94dad60f91))))
(br 67 (br 133 (k 8 18 0x12652c9440ad42854a46d1452926d51426c850a147559525354b524a6a96a270e6d6195691aa4edf494ad45adad02195851d49d5144ba14d549939505334b458507a9c950d45d4bad1aa55475494b5356d64a525365022f545274d54985ed4d0345d0d52e442ac94ad45af1498ecd0234cb54b49615475355262d6d65258559d0345d4b751aaa286a94aab34cb5bad1c31e1e598d1559296984ca6d4f3456b59) (k 8 15 0x99a5a33e8694a6e4d5334c51534d378695333c61aa667ad45a992acd1d378fc0c1ecb32e4df09d4d96645ad4259264d6d66fb26061ed865d84da2c9137cc72ed962bea78de29cc34fc54509725396b3f136b369c5c4de8e4a5414c58667a9e27c92a8f6f286b0a9e2ce4b3f0b96997659cde2f1b08ea3eb523a8fb26065585eb24b32ad9640cb345459c5da65053147e3707053d86a6a6e8fc5426e6a61c5e0645e6655845ccd7654ccf45e370f)) (br 172 (k 7 13 0x2e4b5136b334461a164353f34d474de3634e2a0b5bcad7298fc0c9d98e85a06df2364da1661966639be17661994b318685a665dae29b3456a1beb313649c544994f3f69c5c18667c5d169f8c31b6062acc32eccb46d8e40cc368c3c4d4c7819965991b37cc75589342cab69a1f07) (br 186 (k 7 17 0x2cd1b33c8b96692a6e45e66619036f92949616839258db24bb2169390b8fa366fcb492a66274a5356165d9beab0b9528c35d9570f1665d8ab42d1b5c8ea0cb8b98685a74859224bacc85aad7ad31334dd3526a9fa6eb4c5d2943e064a51751ca58f8c90cb292a57ab5) (br 200 (k 7 14 0x1728d264891d48baf49d3542656a879562acc36992d34cab1cdac85898ae4994a56a2acb58792969a0442e5aa0a0e8b9a641d562ae1e931418195340d0d85a0e2d62ea509d46d335153f4de3a5361a45d1d545799289dacb2547533a0885a2ea51d4b52cb2524b4594b2434d378aa528e9514fd2587a4e43d3f34e2e15664b2d0334e0f35) (k 8 16 0x43d1711a5d8da3e94b2526242d299692d92976b8ad449e822e4c9294b58b94d5061f1523a2d62e939412d61e294b583cd4228aa274bb328b913aa93691b2ad2d52d14a089d46d562370347cbd5ab54468ea1d53a16c54af56a6a84d9865dad446cdf0f21eab09b3daa655986d316a879a65589c5aa5a6995639b590b5f492a2a9ca52b521681cdc4fe76a9a9a94c3c2d61661b4d0223ea290a92cb453b4c85aac549321564ba347d2757d5cc3cd5498ab27e63c3c9dc0c5591a694d55aa1f0b18e4e5154956b17529334dc9b91f5dd671133796a670b13f81a3683a6f4d27e92c5c92a7e96d04614655a8ea1d465a28bd92ca5924dc187154fe9e9ba9298a4b0f49c4cd925a9a7170c965a765a8b543e0669c1e6bad))))))))))))
(br 172
(br 53
(k 8 15 0x266445318193151d338588da4ad157682b525c516529fa2a99aaa9293349682c9236324b5819573718614ecb324b530e0640d1b2ae7e40cc3688499370b54cab30ccb46d8e40e1b0f1413653a46859c2d174a57248932495a21ec55acd314556ad30d38b93383933879111358b98667c3c4fd0f5566a4d55399a8e41d0f5a652c922e83a1e86a634128ed34de0626e69c5cab1a70705293abb26e2e86c3e361870f14e59b4c124994d899c0e9e68ad61687)
(br 46
(k 8 12 0x22e85899a0ad481a361a2b585957371366189b999561294ec0c68ccd76293414fd0d17661c5e364a492b1d17346170f1123691a488ea4e894c0c4e92259c5d7a688b92656ad311ba08cb4551b99a4a8f9531ec8d94b245999e13ab72cd924dd4146d07559032753f2370d3445597261b1e1e1f48d244993443e90a92ae5a62bab88b30308aaea2c5393a55a044d9573f2062aceeb087d16536b31415994a9fb1ca0a2292b456a79)
(br 39
(k 8 15 0x13122285892c553f2262e83d545ea164c9a24956b410c334d538ba1a92a3e8da52506d2c921a92a3e42ccf8d89fb4e2f372369faac33e865dab634517999151363dad6adc5c97107c5ad6c333e06504b74fd0d33c4cd255da7e69987178d8b530c5ab1c99a2d17346170f10baa8aaae4990cb7d69846d2568a1aaeb26822168b90342d0268d54c95056a16a46c0d332669746c8f9be8d96e4fe2ed30d1859beb39b91f3253f217374cc9bc9d4146d5630c5389d34d6e618815ac0c2756e8d9a626d6a55cfc40d5d8588d91269aacb9a99868bb1c88a4ad11a681c361e79)
(br 32
(k 8 17 0x42d254355d0d185a068bcdc818ca368b92acb754d4a6a9322053a2e51b2ae7e282ab45d1b40c9929cc32e58e46e1a275a30f282a6a2a165711b50d31c86aac6cacd4a28294a4aaf30c9d468fac913a42912469415549991315265251f59221525454651b494a7572d314a4c54181aa6ae88b26cab9f93945531505664c53f2958e282b333d2568ad430ccb1668aa66d38b88ab4cab83861a2f432ed5b1a28bcce1e444949338b89b9ac3c1370f45c99d566aa38c794b2494b4c56e2ea3cdc9995b9ba6286d060641d334944966e99c5d4753445e1f1121e69ca636157370a5354c32658e5ca2e68c3c5c9a2d319e59a2e68ad61687)
(br 25
(k 8 16 0x6997665ab64553f99c5c99a866791761c3c69c1c43c9750494b24d34591733cf634cb51a6653457634d970326e558b730d0d33d1787a0f1b0c73451787832ae4d1274756987731cb345cd15ac2c599366f82ce6f0b41d563549d4fd0d13a61b44c72766796e42d3f40d1b63a1aa58788d986599414ec5529494651b42355e619667516685a82a51f59242c32a04d10c38193f639a30f24ac912568abb415a925244991f46d173151941968a8aa74619d41ee061ee2e6387726d6668ad5a679)
(br 18 (k 8 16 0xa58a90da0a4a4946594b242e50d3454e8d8a74359640d8e5b8a531d36236c74355661c3c33d5e5296e5990b4ccb337d5737045592b330cab4687d5c9294eb4c29c61389152688ba6d0b20663a2ed330cb30d38b98e59987ad2c887cc51745463c96e224a7753c9bae87718655995022cccf68ad41039ac7d474552545d0b24a8dd056a4a44da6a92c5ca0ccc8ba2b0742c94a831b6992925292ccc9aa1a45e53030afcd53f81afaa3a52b4c7d1b6483460699c7c2ce171b13f69993179b829d868b99f432ed5b22f3328256e2e1763b14c9b6199f032226196e8699e30e2f1b12981abaa4a2e68c2e1e87) (br 11 (br 67 (k 7 13 0xbb5ad6322b3369c5c4a5a70711f45ccfa188b9a267d0d76ad91799c3c4dc61b2459b4e2e45c9783a1a4dd338893743d0750662504a7a86afab7354c62a15f9aa8e94ad2c94dc20d435dab70f8fc0c19f3721f33496824de8ea690f8882962f0f94c6c2ccab9b8c331d173461e274d1698a4a6c506074f3456b0b) (k 7 19 0x12513685a748d578af5290b46c9b6389b32d4e46c9d5b9863647d59b2432498cdd413460699a3624a88b45665c4d14d94161ad4325414de1665a668da0eab1865c55d09125cc326cd93289a81164619b24b98c6d81aa61964dc0d3346e7e1370b54cab30d8e49cab30d1b47d11495a240e1b0f11a3688d8a8ca14e55ae48d2650a13922d14854553a27e530f62f99481a1e32a6c92b456ad3)) (br 67 (k 8 15 0x47e0699a8e8aa4a8ba1645d3142d25a0a36b51254a4aaa83338b93116b2981a164a492d0636d3252283174a525998afc5c8baab3543483ca60657d25061c0d07afcd5474a5698f92950636c913388a1aa0a6a929034ce3e136b0a9f0b8d8b311b9fb4c49636c98bcdc47d1145e861a7435dab6345179990750c8314f8b22f5b29eb09123b9a2bb15b30c7b8ba6e064954d5dd41282889aab7282c3434cf133529324daeeb4a7e69987178d8b530c529864c9725ab1c52ab71724a99b46170f) (br 179 (k 7 13 0x43459a9e68c949ba671110327cc734616869bf2745449592494b5a091a37a6e266b3455a71708a94b4145d51535254a59269c1c4c533495a645e6f1b09bb1cd1858a542c9929cb58b93132cab42d9e45d870f) (br 207 (k 7 13 0x8ac0d535750d0b546cd34de0619f039faba4f9032ae1b291034ccd169a3619e61c0cd187c4487aa69998659a36574992750d34682505254a5a646c9b1ed6a46c7b9bc5c688b924499345a616668cdd6a4a55114a83c95923450d5768227299a52a098598c0d5319f173461f0b) (br 235 (k 8 17 0x4548f9434cdbe9fa0e8bb4c8bd7c92898c2d6a4b9575516a4894a6a92568aba40d3186d045aa3646d176990b4fd573706555502c28da8bae2ae917a984dc0ccb46cab9f9294fd1763941495a254d0346e1b0f2aa40cd131d1754d434cd1b18e68c2cc38790f558579865b966d15750da0864c0c8342cb32ae6e172851b4751726c9a28d264910caba8ea8aa75a618e9f995615754f09d29f0ab8aba9b23e8da2292b456b83) (k 8 16 0x11524a40cc342d6b5510b64a3e83d7c97094c2d1b64aac4ce164450d42d1f4a60653d3f8da0e253734fc61a4b558bb4c4956a4894a6a917495a2aea1b4118e40cdf45d725b89b5a90345da626c971cc8bb4e3646d5737061c0cb2253996b57b18717408da45d25b897745eba2d4aba98cf45ccb46cab9f88da53534fd176388bd05256895340c8bc6e1b0f14d11b52a8a32ca48daba86d049da6693c5525649375051b41d5615e5b9b261c0d5d54c9d1168d9573f2068d986c718692b448dc361e0da59a74810b329c7d6498655a34912644463692b443e8ca369294553ab969881aa663a7e6509dc2ae2aea6c294cf81a7e532164dacca0a2292b456b83))))))))))))
(k 7 13 0xb3999965d93369c5d37069ccd3f1a7435599e50c8397698ccd1761c3c9f93f8e9479993f4ce528393f34e1a4ce2a0bb99b0e1e1a687ca487cce2e0d38baec6b51e6f0312545e824cd17699314ce1e2d64495f65cee68d1d0f55cb09a259cce5a4351740c6ab0a892baa0a4a8ba8a8ed8451e5a8ba3ad19bc2c94a7e53d0b96885d24a1a9ec74fd0d45e1e43d0322e651498ba266f1b)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, true), (115, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, true), (115, false), (114, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, true), (115, false), (114, false), (109, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, false), (126, true), (115, false), (114, false), (109, false), (107, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2.main
