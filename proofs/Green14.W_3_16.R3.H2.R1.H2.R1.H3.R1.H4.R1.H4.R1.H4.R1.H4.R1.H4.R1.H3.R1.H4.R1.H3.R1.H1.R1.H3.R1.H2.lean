import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.R1.H3.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2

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
    ClosedState 113 238 (0x110200000000000000000000000000, 0x20400040000000000000000000000000) ∧
    ClosedState 113 238 (0x110000000000000000000000000000, 0x220400240000000000000000000000000) ∧
    ClosedState 113 238 (0x1080014000000000000000000000000000, 0x2207a0040000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 115
(br 133 (k 6 11 0x24e8da3e9c91b4ce3a8aaa4bdabaa885799315a2aae9fa7253c7f2bd3f22e672b266535394a53f41d6a64b450d) (k 8 19 0x649731f4a4bb13f2bd5230da24accb63ccc5dc9c1765ca96ee294b5b489d1773d4767e91c8424d963f92127d4e1832132429d6a64b463e136a914954b2ca723f215dc3ca8a6e8d9412826898664cb452c84485451fd871b8f891c85454b67a47d2348551536530d1a2aea5626c3b9173d4cc50da5399524bc7cc092f29909219f894a3f214767227f1f4ce1f072ba2524ead4c9224a53052a2c8af318b5274a52bcda3b90235c7726ccb16b2b29d3e1375b254cb182579865acaca75491d13f4ed3d2775d4edf44a9324696a1f53a32d2b47d535316a3a93a27553454a64214ea928453aec8d2bccb3244a95b20c9b254a72ed5228d42c3868508a9284ee2bca9478a11262fad64b2b02d87645a3e562fdfc47dcc5793e97a0c2848f95d9c4992f27d075b12f549562a53f9991692b2d8f15))
(br 86
(br 106
(k 8 19 0xee9190a8a99a5a8494647d0d4252d22552a71fc05f85c8517434a94b509538feaf2029f22e26501839165390f45ca74f89f54ad4972068682449d5063ea19dd5e4d92e23e204992961e8ca13214d48b4350153aecb101855e87a4c2356554a9c750695395e4baee4222c3aa629aaa529a887525e8a1364baec7541cb136a0229caf5aae43086d839074891f8790b84847c754090b1d52936c844b94f2d0da809373bc261a242849dc80a5a50a3e818b96a4253ebf)
(br 110
(k 8 17 0x183174ac45cbb2fcee9d926127454f5172963f2122e45e431d11790a37191526da2e0bf2dd6a99916db25b17948b530496c5e3229d2914f0b47c8faba4da868b45e430f4d495a2e0bfaba4c51527491334a9529eabc9e9791574130e8a52c7e420a949cab8f95e49c866a1452963e57c8490cd490c5e32217218ec1ca291f42cbb5a9622d51761982304c321f5b14b5113e8ba5e87a32ada570b28261b4ac2a2ea6a8a52c7c2d4a95392e57aee4214e3f9272123e93aee6a30461c866247cc310f4bd4e9392e57aecb196c0c13f5d13f515a85aa9c45aee5a0aa42d746d2053a15436aba1e8aa48cd58509d348a23088b48ad64252c4442d1d5489ac7d2948d116d8a2a3aa90b55493f350b55b9865195f2b938505524cdb651e571f2572748d1196861a9c970c32d63eaf24e88a6e95a4658c1e0616abf8d8b52762f01)
(br 90
(k 8 16 0x35d0129245e3e95a032322280cfc90a3284b048c91f1872981a2284893a2f3f42484c1c2fe8323808a75dcd46b8bb4067e40d8283d949f901839835d12d94a664e977551232860699aba908bb29e2228f038c85272a61a831f2066dc3ca4a57210d781a8e5d94f194465a84d3447d4394a668da3288a1280853c444cd41499334a54f0742449d2b445294ce0e84c066b4522e8c98284a0212949c0d1142488a9c84aec8493f019acf50b)
(br 134
(br 132 (k 6 10 0x46d2b0b7528af53cf55b2545294e25ca55b9a24b5494ed82618d730cbf2dd6333266ad8b729d5b87a5ebb0978bab701) (br 144 (k 7 15 0x16e9d4748d266c12a44b4d14e92d489821a29d116894f4ab4502920c934b8d2105725d90228b1f42cbb5485f97697141649a25f9870748c649725f97687d54c21a288c7d0b4f496a235118668a67752b64197385369d42eda21525dd95559999449943556524be165963e47e8a9516e126a74cd82688d14ccdaa5) (br 150 (k 7 14 0x61b5d0f2dc2286b9150f08ab7ad8adb5cb745cb6304af2ecb76453a305296497c5163e21545588972dd7749094ccd174b96b52d2b9f92f47c2ecb72251e35a670fad8854d54560cdc2673747d2ead91760a0c2bd76ad85da14a916e9d3264632454afcbb4b85da3f352ca9aafa8560a9c16f4f29cc38f91f29e6f01) (br 135 (k 6 10 0x9b29c4ed3a5156557552163494ed83330a74ce469ba2f5117226745345223085c993454e895282688cb455489f60c7c5291a184915453a2aa52aa2a72fd8329) (k 8 17 0xc30fa3793f61afc504d18fa7a12ec185b5ca0986af21680c5c3450a2ed4a9a8651374bd764bda45dc64539ae205075f95e8512e2fcd72bd0a6da289da54850b78fa0e979af4510aa2977514e9554d4404ca0dab711251b48932bcb3a5f3ba0aab4516e3a8f64991b9928b8d10aaa83da2e044d5555154b2eed3750ca618f64991b510b74a90b5d5485389b6b85f53cd75fa145b1a422eae9b87f2fe0e8ba4c8ba5e45ea245d249f86ecb94a29d771f14f57d3f6ba5e8f91f53ced833311f5d935186a79a2538d130e33451864992f5da0369575223088555435c6fa0ad6539a34512a42d753a1866892b5bc7d0b2ed2f5484f936d74dc9726e48a9d2f14e4bc1d8303)))))
(br 82 (k 0 0 0x0) (br 154 (k 6 12 0x1332ed1f127a2a130117647d3749d3f5ad5d45e5213f5ad765fa2f3750d2b8883054e49d1d338484ce9a3d92e9fc7d114252349e032d) (br 158 (k 5 8 0x165555115143468a914248491f15616c124235c68cde22222755562e5554584a032d) (k 8 17 0x13349d5543d072aab29012750b5d09554a448d845a2e9f29e1e83b04839554acb293b318590b5da67212164ae6680c2456d4394a2280a1223e9ba868dca5334751923e99c5ca3a67090b7324bf3ac06ea484549a29093755d47304b732c3c81c5c4e90a32c4454abb01b28bb11999a8e90aa294c3c2fd7694c4499c26ab2d25a424c121299cb6aa47d3346490c2d094052b4d2222172284a4248509dc880a66a926653b6c8da4660a132bb4894c3d2146d0b44501426fa20f0b4a533aa8aec3d214cd1b2fb0b10b01426822fcb129c95a430b21690c1d112669393f01289094ae325ac40e3f4116d8f97e43ca3ada9eaaa872929290c7425c9bd6c68d353b4a6071928ea8a5299c441531f5b92e53aaea3a6e4ad1d93a222bd372fe370112ba3a6680c265b45))))))))
(br 106
(br 131 (k 8 19 0x43d2750a92274a948515a5840a849345a9c212952a54e23aa950b0c44a02538a72742e6a7645018a93aa12a44994e84a029563aac4ca124052a5091553899a4ea761936af126454a95389d2a52a21b1550ac4a50a1478204c237abc9722c491e5515148523a8aa1699916a94986108fa96579166190a1e8145c85514456164daa54e45c958088ba1b1558ae4465362949926d1e6189b579721629b2ac931fc90a9d1611581aca9d524af2144295ea70938aa6a56d2b94a32a1639031d5155046394f3542552b51625c857927152454514b214082652680abc8925c8aac435a9c4ae2a87a858ebf) (br 135 (k 8 18 0x40d3a558ab9094a86aec44942276938e6bb47906a9081aa49d27d1e8704dd1f1bcab4e9227717515c99295414ea131911252c3576a745c4e890a04a9538a513228ea7c551942e2e99a747f12a52902374512055286a9d96af03dc5d034349f1fd9651d8f295234354e43ac44990d11f4dcef214790e0a93bc854eb904866f03242a7aa48b47a7e57a2e53ad4948a11625193a94a25064541ec9355a74831268b284498de40a7ca3a664193ea914758a522362aaf658b52bd37478408de1acab218811444e32d3b2ad0d1ac541746f2062a5f196c5ad68bab6a99569da1a892ce96a429da1b2353b1c14e4692252a128190850d1c5d48c8127e2e27c9dc5450cb448c850986850c5448526991428492294a245750d49912475325093eb109635a9d8ebf) (br 95 (k 8 16 0x1463fc553923e8da2e9f08fc5e2aa29228116a4fc95a3b1748e2a4f54d9cb1c1744d1b54d4758f3316252a660da7929c8123e97ae45390a3c93f3b93ea109724cda4fac45091ac78a89121c8929c9b27c930c329d0a48a865a4cd251ac9329c36ae49190c34499364f8b1097185625794ec74ad2127d3227ca72ec638763ba8e95a5e8b93e5dac5224688aa049f5288ab1d6b0927e8f851c55214243090a48a120f2a1215318aa046d8b8368ee9fc549fc861b0b) (br 99 (k 7 13 0x14d093ced4f4708953a57330ab53a5629d1e2c4af2aca965c549c8a72bd3a5aa3a197274fc2bd4e95997171694fd973348e2a0fe4fac4a72acaf2d6121426195e7720e370125e8ba7e044d652397a7f1527e8da44795092a25e9fc55530d02fcdca12a4af3b85acdd0625e9baac8a8f6ad8feaf2a59620216c7b8aad486aa51f03) (k 8 14 0x4d52106eaa4b525642485151632d86a024551b2824a9425494a588a12a5865ac0c29ca55d99658c353f1f09b2e48f5d8fe4e90d2a50b2554e266296424ce2a96c34535254f64286a570b0dea79865ac0e3e19703242504c32d60629b0380c7e8e07f86a0285c7e7e1768f0954ca4a81a1280b2c17ca553e168ca2a9aa02a793abc2d4a55888a9525092a4560620602cb4e94714a8aabc8a95290ae4456164db0cb5538b53f842d014e8aaad69494acb53abc2a54eb92c52e2d484a1aa54d48123e53b0d3f17)))))
(br 110
(br 150
(br 136 (k 6 12 0x751b485176909c4611355aaba20369124da42a1aa12043690a8909f2ed015aa441165fc04935a94e9910336d2187a4e32caf8b9569d) (br 128 (k 6 11 0x15e2bcb15396e15f4f65d2b9998629d6b1f0b725ca7549154f91f48e072723e99a468aa3647d2715e54c6d23818b72c4c386b5c4f83da3a4cd3c5bccd5d10b4129d5246d6abf) (br 129 (k 6 9 0x29c9ead49915e409569d21e57aec29b85a2ac48b9614e91f35d1e304c3409178d957151822571f2ed6a9ec84232a725d978fa6e57537879af0d) (k 8 18 0x28a8dc9492a2a94cfc13e30ad4b124499204a95f94224b1f418bf479471dd574db6c197494de524de668ac5caea4a13b534bd77a3a3e94c842054e4993655a8a388ca3685462a89194fa102a71b640a7cab4292f1175b9966187f579b48b95e8550842b052224c43a6e0d56ebb0aa4cc8142a9c43ca3acb124d6d2a8c55520711862a228acc572a5651958551283253a8ca0c27549465baa8a6d0596c2a89f4718a8cac10db24eca128ba5264aa2a442e961524caa958959484655154111f4ce8aba8ca5662b952b2a88ca42a83ad0895b94e549565895e659761846a4cca7a2d6b45cca1c4611a6aaa28af32c6942d944cc9fa97172974f5056e5194e29c87dad415d9d53b0d))))
(br 135
(br 79 (k 8 18 0x10da8aec7f29c909831f1d49d24ab12432914f59c174bd96a1a3e265174a50d5f89d5387729d3628443936b532cbf2dd1e2d288aa2bb17e53c7c4ec2c53a7293ca453731215d92194a16127a8aeca2a4293ca437a226d92653c550bb9e7c13721465114559f5a90b2dd972173749e4a23c9b4590b8b8fc465115d853ad48d254a116a9d2c6524ed434662a32cb12fe175d08bb2c8f29d8b47d3a47e6e42d2fa291794cc41164da9d17608a942d96304912a47d2657e13a429225294254a9c988f68b1f57681) (br 91 (k 6 12 0x2671d4c4579969dc54495192d5338fa9e455118397edb0bba28e6b4b264a551ae9234755248d298a8a92ed1560c345a892c7d290eebba9aee8ec849b97e21ab14759645533459b717) (k 8 17 0x152b52e4b114a4993342d158b88b56c9b1ae1a42d3b26c8b81915435170c3214088aa1c6f0c28124d525246921b0311586a428b90b81a04750aeb2a1693608c15884a90aa2a047521a94ac59640d2125490aa56a45475494b5145244b928503031024e97250c3481902a921aa55da9c41d2636d6226d4e22b17295114849fa434543529658a75d90345c4d93adb5aabc57cdb2a491a7a4a4594f24536539421b681d3c299372522c22ca683a9c995c8bb29ca526495578409224eaed962429ca2a88c0c8b04dd264a90aa56a8f14e5284ca04a52d62e28b492c53359451692acc94162874de4a53ce53145c8bc54495452d54f215484090e3191246a9ca32bc912c44090e58aa4a58689b2c4c123e5d96248ad43e8935a922a5122990872051e529624952144aa5b6bf)))
(br 141 (k 6 12 0x4d52117661c346196b014463e4da5e30e2eaf0b15c8af26a9b16480a5290a569aa54a95a89726ca360b5c47515549268b8af10e21d76a91828a952b10b154902a586842a728a899a2aa4b580a22bf) (br 129 (br 139 (k 6 14 0x47e4248a742649f29d3ab51214d56a88a944f56a52a6a652a448e2a98a32b105aa762a90b04c319688a43371156094a810da5a88aa6b1f4bcaf90a22b9) (k 8 20 0xcb2228ca7d6f53c4c96a619062d2a09873d224295564093b194c45aa43151130129f0d538142812ad7658a9c99162c32e4ee28258aecb530cfe2d49932cc32e51e149105415d9625ca9c990bb2ad4ec34bc7c0db53c55314863f2f0bb90a228085da9c8aa329930cb58f84854e5a9871528aa9adf1f49d0d97abc47c4fc2d112224d90e91c044fc556a09f5a94f15435622028aad4b161858c6531485156088f2bc8fa7f1515e6194f0d44572d716290897a4ea724c90c7cb14d4958db979459ac545166a9592b93a6e4e53591c046dc456a2649095e8fa4e91a9c9323e8aa744862b0d14f112c5721358fc345ac558307)) (br 138 (br 136 (k 6 15 0x539538baca4fadcab2ec22e4241db61aea7124852429d1b62eb91335b9465395645d729914e253074d53b48d332bd1f49db626c992746d30d538b9174d53b42d2747d3ea3ad42062e4a48f2ad3ea1) (k 8 17 0x23e98ac293c756554cd55d17f5323e9fa7c2671f5b986438a9274ab5797f2b0a72c5338fb6c8f84faa6b72d53a40c5c4ed356ba460c3ac9b69aabc92b2cacceca19793516250b0ca2ad34f23290ccc1feb290c963e1b47f287694cc5c983350feb8c962f0d25e25ed795aa69086bcad53a393b32e7e9392b16b65284cb8bc2c3f97e47895a2e931294d5270d17e6092949b6c998b9429deca2acb11568691e256cab712a9a8dab52a542090e2c639aa1a8b16e12ab7485865fcaca8a4295a72c0d6c53a4edb302cb92eab152869b68f2b6959b6c3cfe3e435212d44d4d24c86650aa697a3a4692b43562224a761a545b97253aa55f07)) (br 156 (k 5 9 0x13d4e8ca9ac5c9aca44f5358bc9d2311794a3227aaf28b4918699a8a9ea6b1f90880cae4f07) (br 144 (k 8 15 0xa094aa9a6f334fc9995ebb26694cbc61853aa52a328ea5285baa4b992c7c2d4a520430d1227c819e8eea78f89529453ae44a8ca3ab04c30a98f8d2b56b8a923e49a94c12d57f0b25285c748fa6647d472fd2f85a4f1917e65a3f171861de921fc8f2fd2614e4a95652b4a7314a9728a9aaa46196e30e566dc9e3e29c5f52a86a74b9294a957c1c3c89b22c4dc7f3c8fa349569f5a902468ab4dd224489116e55a2c5757e5d95e9f2d54a13ea51478bd54578da4fad53b11) (k 8 19 0x36c95a2e4d5194a911495176dad4959b7511254c61691a3a2d5252e62e83aa48cb042961a6d90d1b4db107aa94a22e32e3293a62b74a886a4e83a328894ab72e6566dd753a29aaea8247c855057555523a8c3486abb354c42560285c7525548952badb2a56a2fca92762aed753d174bd2a8faa247eea252d745d2f47eca35c955d50a544ca5d5519ac34525655d51f86a6a9e90d4d6330760ccc9385063e9eb032b10793a57354a4db095c9d526dc760292a3224a83a568ea53278584ea8650d7e30e9e95c7ca4cdc2a55e4d4a58fa9291c1c8fa4692cbe1b450a0c34db4d63e9e8aea830d4f65697a62949454a64a176a9244c18e8b58b9174f5354a60e2ba9d2d6222fe1641c4055260c752345d0b4948b9554ec464f3f))))))))
(br 90
(br 138 (br 74 (k 8 14 0x252c4d1559584b0df535143499623592b14c9b41d61be8939a89342d012849aa5697a53034ecbb5d0b992ac22e5719ca422ad1b584b99a82993641a0f3905326e0283cd521be9f428cb731c7b27d0b498b5b029fd15290932be0e6bb1cab18e558c67d5883298e47dfc388f226897c1d8e47da4a33f8932ac8395e7320e57a3c2d1563d11e7d53d34a1a3e53d1f25e8fafe5ccac53c660621cab25295ac29ca330328434842478f6932fb1f83907466165f42d1155d0e34580a748087f404a71bcdb5788b2bcb634847c1c9b49a7623cb946e3e8d) (br 84 (k 8 19 0x40cea359628323c9321d2111f40d111ae022e4c73a8b75d91f40d625385094e91d85094448fada55a5f512db592ca3da3f394879a23eb6d4488a076125759222a8c9521de89ca777d52c7b162a5242929b73a40d1f59511585592946d4971a7d08f2fc9b2e4a78886d5090f9daca14f114eca13ed742e54e194ba308b931d422c4a73e84da4cb136d3435c9f8087d3a96227d2640cc723d4e8d103a986b2848f24ca76386ba4f014951f8d9572d) (br 109 (k 6 10 0x24ca3a2eaf27c24c9f2668a10e49a649f639114b6524951f8dafc24d7e6395eb91738f9171714f65f074651f8191f49e2231e12a7) (br 99 (k 7 16 0x2bc9350c1c24d3a4c895c5c1fe57474bc97d6d0f5085771ab9a860e8315330c8d1468e9fa5e87849a4e9fcaee622ece30d2f4fd0fad89d2bc852849383a3c10e47c0c8b0b157c1d3a1fc871d48b23cc3509014d5114f956d707f4c8fa468ea358994983ea4d622568da1caf2648f24d4224d3ebf11e0d2429ad1a4996211b5523c764faf624eb64b44fc44a124d1653d434648b9d91124d56a7) (k 8 15 0x2bc6b94f1f1ae4cd3d3f45d2f23f0f08e26cae4382653aaf30cbb5c86192707478a1252468de52a6c8723cc36b8a9986a123d6e6d09b2e4835788f2e60e8b88f30dae5396443e225ccc38f92641c4bd2353c7c8735cb781883a3f0312f81a1cb7a98b79f89314e439ae5bc0e6a25e5ce9e8fa9d0f1bc7f13651986d709d4a54eb78b8d723c30d1eb795a2c93a1e8b97e24e6b94e8f25b2914e9d2aee64fd0313b174af121268f12f49c3d9ed1495ca4405ae53a74abae847a8a949d50b1fcbb61895a6ad719d271aea794f24d365fc5e369f))))) (br 146 (k 7 18 0x6dafc9f57c879374f4bd1f2bcd721e80b1c2be4e1628f8fa46b6c46a3ed14861e99868c3cdb8d90f8c91b8b93d8889ed6e12a523e9497653858a528f8fe5db6c5f91e53b1cb294f2187890c3e321767b06bb1d454dd626d848a8aca9ec8499a4ed14ae174d26ea89265d8c736e1e36e3e8da328b917808a3c252d88c8c47cbf26d7694848e376d4f52d80854d4f5151b5f936b112d43a8e5baee1f3f) (k 8 18 0x12149c595271118d2433d535298fc0c5b545838a6c0d5d4cd3d8c9218b9074653d27d17596522a6a527e22a7027d4a60cf52353c24464d15b9365397e84aec057d7656618f6a5c9d33515092136d0c393a2294cf60e45d2747e7e2836d4f6470105fa073723d9787a5e8f95e23cbf42501638c734521425114bdae09b344db9550463c3ca4a572114723eb14a4db192665d94f1117653c269a23f03485434ad11063a8ab12ee8e99c2481a4e5b97e4598e95a6b019189b93653e3f0f49d234844de0690c5d1112b26cbf48d338889f4ce3f019f836d174e65263afca74844651f2ba9aca54e4dc0c6144558a670960cb50b)))
(br 82
(br 134 (br 132 (k 6 9 0x10745c9091946d633d56c978424698946c97589122c4af23527330a124d3b5f9962bd6e14ebf2de0f1503561d7e29e1e5ba6ebb) (br 144 (k 7 15 0x20e2fcaf97a1e5da6f5d1234bd454ecf222c9527d82155454648d4887d4e8d743d37ae8af47c3fad31525e9dc2f0e4ded6a727e2ed5e4fd376592625ca945587465378f93f9dccc29cd79789746c5bdce3e54d3f4be1e9bc942a57e6496ed1) (br 138 (k 8 14 0x4bd1946c2fcaf6baee43a0e5b9694f4b956ca74f0aecbdae87a0e8fa2c4b8cb6b9619f89735e3e8791f8396e197295c5692286097255b5d0f23e6ba76b7458a132d5d4d5193eccc0ff2f578852849f32d7e5b9512474528b8753c46b0e27aa6cbd53236d2585452c633338f9354a457cce0e25e5891a8b1829525e46a049f87a9c9793f8792f28b1f1fc53aa6a796ea2c3ca3ac959bcae250d4f4a53f35d1fa8c9424c9d6094e5496224d726496e0ea24cda5393eb2afc5fac4b7325421624994ebf2dd5e25e92a6a6d0d65b26a94ccd0f658b4cf52526b511fd3f4ce3f17) (k 8 17 0x2fc973452511fa79a292b5caf137496171712e25eba4297625c53a6e5baec3c8bb2c632102bf2acbb28a168a2ab1922264aaa8cd146b95e8b96f690b7d2976459b668d453a20e4bae4cb1969d91223562bf2bcbb162b4add5208b53a1429c6b42c932c5163192a6da5c35d173790e5faa41bca75faecb760ccc11b58c8d3745caa94253c96a22149d3044e93c5baa6661533334454c963e17642b1a9d10ac194c3c2ecc1a7883a5e8bae8a7ad745574a8a74a8abab4a1ec15395d2a4fa13a54ac4b7325a303)))) (br 154 (k 5 9 0x127425174e48394f4ce3e9390941d533d85cc1c9ec265e5757db29114253f15) (br 138 (k 8 18 0x8fa1687a1253a7c2acaf41d0995a54216b92bc9f2c4c16b96e5fa5e8f8af47e0e16e43c3d07125a6abb119faa497a7e2a6a2ad31f49e220af4e8faca936a72655d2fd1928a5c9572509f92c7e1e16e64c446092b6524caf83c849392615e49a76bf24e99c7e1e47e0edb0bb2dcfa43d1f20f4f45891d3c57cbc3fc1c3e9b71fd9d4e91a4eeba48e9f0f5389ea3ea743d072dd3284c0c908dab4a1e224a72dcb12aa1491ac13253a1969d3288f90a88afcaf2dd020bf4994e8d2c56d12658d7457562268ea6d06d4ba1e6b96e539b69d07536a665190254e433d5c8954856d57440a429d948b69733d53c5c92b2b4963717) (k 7 12 0x15e5f8b98fa5f2126f330a2d2552176a94e5b61b545688a6c7c5cc2e430f2422629199c6da42874de1f1b464616171709f90a568b90aa29a229ab696e8924cbb1d5531111b5f84cd2329da254a42bf2ee6e9396f09))))
(br 78
(br 138
(br 139 (k 8 20 0x3f8a61accb538ea43b1c93010c0f3b8c65392f6b0ee5094e4b907474451a234f64f849b2cbf8954be568313e49a56d741c4fa9d8e4daa4126d741d2b418a12bc9340d2a21cac90fa3abc9f65ac432d1f41ca7a9a3a4f8a5d4c87a3eb29a51d50865d5465a3e839af691972d196a158adc54a1a1429735cb70ee269426590e6b96f693689795e49b2c6597c83126d71270729d8e1ae97b3aa94f488a5f5d2550d99898a1683abc6f5fd3f4bcb6a7a88c7e421a493285115185bb2ca1b1ca713181d3d0d87ae4459b61166dc85332546d22281926c743d72518db26c46d1a97a168309b20d2f2990a8f932b91366da16a713628d33468d30112143d333b94f4051f81b2d5e43457a1e8fd4d6ec914e4999213f0f4ad0d6588394ec7125212630f81a3e196a8a530d43e5ac1) (br 153 (br 144 (k 4 7 0x14d8fa234323e931f483a3ea9) (br 109 (k 3 6 0x28e93a9d2b26d0f) (k 8 20 0x43c874bcd741c4fe9e5753fa194754c48d973f8089fd0d3d8887f2bc52ebb654453f83b1c142418bec72555ea7888cb5875567e4b5118f9ae85857a3f4d5753d5554b83cacb0a5e85a462ba63d6564aab691b55754fb4aaaa5ea69a32d3d2a72dd0847ed2a5d352f48d554b732143b4d350b48d554b7224b4b2ab6a9a86aaa7a96da712515554b42dede50926a192f54e5b69c0865aca5492769bc8b08ec931f6e29d864b1f2f29f0f12650b030794840a472f14e65a870f15f0728aa1ac296c7e321459da9b3f29aa9a5b1f31e030d))) (br 83 (k 8 16 0xa1a62b8850d0d19aec3d01127595428895f07081879ae43c40d3d878fa0e43d2f41cc647d290af2342d073b92f48d0763c343258e9527c97a5a9da8a43d014350763aa420caf10c5f2629dedc9db6f7957497a469de74a9a164fa474f107549729987897a474f35caf4ed8e324c72dcff0312f2e435306ba8f8b490e91953db93254d2fae95fb5b249f2068fb06862249b4350747d915f48397279235520f37d464fb2125e5ba0e20f1193890b24b72e63edb) (br 76 (k 7 14 0x328fa18b1c8b27ca78ca80a8623e568f8cb0a7ac33165c3d1f3b8d683aa4404cb22cbb47b248099690a24152cb41c896394664a0c20f5d4ac8b40c8a31d0336c64a3abe91b5d3691f06bbc877aed0c0d6ba3b1f642b9) (br 167 (k 8 18 0x16f0735c9b23c479364aaa441cb786a564bd0143d0763ae48389f4361e304fe518b5a7ed71dc5f43c2a4ca50b2d0723d8e7d0b96b8be4793623c9f43d2741cb73e86c6b92b31d722dd1e4d85bc3c7f28c4bd428cb1cfa291072de1aa9a5635d0732d8e3053e37083c34a95b8cb35d076391e4f8b72bcbb40447936a915263ae4de4521e27c8f6389f304fe13e6b936c116ec92ec51cbb57a76b93794c578a323d920dac95c92b5b86d28c8cb1cfa610b78693e32cd748d2f41d8e95a068b) (k 8 17 0x24ec735d0342c9f8fe47c1c49d964da0f0f0be9792f3fa1e0fea1be897a1ea126f224fd1b49d2f43e5a2e4bb3ca324bd114050b40d2727cb7119659370f0935c96f074590b43d070c196a0e4bd0f1fd42c8a323c9f4508d46e35d2723c9f2dc659370f1730718217c7f4bd0f50897a850f26f222ac9f3ca327d228b743d0725a31c7f43d422dcbb2acf28c9f4a618e51a1f6f60c479725724d0b0f28c9f4c241c9b25a8c9f4df5d))))))
(br 150 (k 7 14 0x36c6dccd2947c5155527e7e6daba95c051945c9b9a293a03112d290a3294a7a5da02137b2d3c4b976a593f48f4a5a72a52eeb331971718e5db44ca5046f1923252ea759422471b2b4453933609a258914a78bb689968a2464bac45954e54962c108729e1e2daed0a2464bac4c916ea92ec54a9ceb0d) (br 158 (k 6 11 0x484d1243074450113b40d3f6085bd434048b33a294590a3617650ccc7d53d1732852cbb99d151b11f4cd725397668c84eb0d) (br 162 (k 7 16 0x1331414cc9954ca73461f1f4a51b4652b11f93a430712795a430b13f20f2b93a3701176485038fa021b6b9276c13246badcbb11f4ecaf445524451fa1a0253276658a4378bb3a8a92ed4352cca37202b797645999071ae83ccc99aa30f11fa0a16aec85164bc1d6c22be9e50e3283ccc83a470323e54a87215388fa368793eb131cc90574f90e9792e9989753aeda30d) (br 166 (k 7 14 0x21a90a73331625db454f095cce1aa3a0288899c346590824d3b5d66694a430d40d829cd544fca994f1f87a4299a3224c8185a022a45b89752d75609374fd074bd2943d3b5d6bb33129406ba54c0ca194e57d3f4bd3b99864d05754ce3e85c861a95) (br 170 (k 7 15 0x54c97abf415870241ebb3312399a176913325e5291a5688d4494d2c2a323566833f252b2a16809524a52ba8c0ca1849e055d9997685c8485976948b4a5c26e033f4c52342e6641c99a1683aa61e0be595165ba7687ccc87ca52741d820af86a2f3390c7539) (k 8 16 0x2528ba568dd44506068d9413472232d65694644a50f46ea28cdd52165442887a628de1465586d242cd141e7290c74a89828c84ce52b4d44c1466ea90b2a10b6920f394863b6d11b2668fa0287da575ca85ba474190ab2505194c48da4e2e68f8a1bad06c2e290f4c50146f0b692523461683ce49598594a67218ea544e5293061e9092183a2212f4120623e42b1b331933f43d03a0a3ac1060c3e52959374ed2b8196b8d89fad33340e2232d44c28932a441d3f5c976549d5c51294aadd6b36e82a8c861b6512987a368c93343d1b217214a90b2ed010b12be1624f85809313050b43e66958e9951548d2224095243e1a41d0b24e99c052a28519234ab1dba9074443049741d3f9996227e64b052143e52097b59b688cccbb40d0f42c36cb5d)))))))
(br 93
(k 0 0 0x0)
(br 134
(br 66 (k 8 14 0xc324c2aa94d656b61ac4c095519483c662a48880c5552c708f962c332e2a48952a11334558e6b88a935552a7291e54e0ee168ca8fac52e2528124d36212a74f90b45552c10c743cd66090726d264546158ae45f956639166194e06b9192e9fcb49fd756248cb4a52810ba919266dae280ac62a12341d155fac61229d091bc8b16253b0c53b1d52186b4a44b1162a9425a224ca70c7a8a02546d3155c89325c9f2acb926d828d) (br 62 (k 7 17 0x10b24d012c4ba8b13265a90a12750baaba88aa4611e6a296a422c50184c94659064d97e18e6597e609bc4499653a025d18e5f98323205525457158491aa5810f49f815c0985621d5012c5722c284954918f640aa5431521e04d99a06a71195d666b142d8247c538f26096254a6aaed85795c42c702b8c941b7023095359163198a860c2c54c56422a492a2ab14061295) (br 58 (k 7 16 0x454a722a5386f14f115faa42fd52cb15284996d104b8da298ce6f5494650b0c184911e54e4d942c908b24ca75486d50936b920e46c97918916dac48fa36878b95a44bd3baaa0228555aca4aa91723d1195883d5c9845c9e62a10747e662d7695562a8da1ea932479a28b126a16e65da68aa94882dd8663aa4b9908a727cb730d010a132e668aac61295) (br 54 (k 7 15 0x53e669fa1e3cd445056280cb4a8a0309484b90935f95e28449afccb30d625a441996d0d4465d35254855219647986af15ea164973152161125ba4d1542d01549426497202ea848dc0b3254865234c28cc549108cccd0fbab04a08ca8cd148aa0226c256295) (br 50 (k 7 12 0x6120285aa521162c1212909012c49354983650a996a438510b5494264982550b146d2d5499247d0b60a42246b184dd429b334061290c9424a8940463a4d52304a91856250993151094883d96e891016396e9342c61a2e3090f84ac55210e4bac49f16244add8224cb1508ab3059295) (br 74 (br 96 (k 6 13 0x13f0a7baa4281c3c43d969d8fe2d912184b711b87aa5273320e8ba469a93f4be7643d3f8191765c548a854ccd0346d15c0b2e4b849a9c9f2dcb93ca7e43d2194c7c6ba0f0b) (k 8 20 0x14e0649355887ced461232dc8d0ca9d0b1fc93508a12acaf188935c82e89ac8b1209b55bc8a48fa5e91a34a1405531524697a6a11aa7404931865ba25524cd594ad2f4d59224d73691262d33347d0343c4492646a03155480f6aa174a2468c730e3315589848091253a3e858a9156539463fb2449a02b98a9e45b9465c95e1745396285a034110799a028ad5424e2ab291280da55229c63aa4b93cd145a5526494291093559365183ca247f24d6e6187f4889316f1f42d5205f45a4d73210938a8cb11d6396e93548d7808af4548a985012456309)) (k 8 17 0x1652249399aeaaea02a94b480c24c1093518cb5588dab641a24cb2068f95e9197e65a9c4794e65a4c5fc05522d224952a74042a54e43d168ba4d7211f2f906658e2c102a229b6106126112691a02848a712aa56218ea726c790c730855b49690c88136cc712ae24ce4245e02252610653d5c47a4a5213cabc1e54e49892b93059208122cd491363b488124c89c089eda6e247e02126528495422501425510a89322509404aaa950c54123536669fa1ea95746117279a8a5a47d3f42e4212e1569b3340612202af30c24ae4b8832a12c424e42a94262b25)))))))
(br 142 (k 7 12 0x11e94adca716ea90a15b94eab0fe49abc10b651b5421b7029db1c2851f87a16cb22e9193948d314050941d8e31d1761895a0ec74a56eb1286a793647a3e16f1f45c9ab5cc780842b1643942931d4b1839174fc9743d0785ae446a1e8589383a3ec1) (br 70 (k 7 15 0x8798a564ae1283b1c57a768f8dec304521c6da7e94927650aa30e058e4ed1f5948fd1d86b10654ad0749529638b128ca72058631cc32bd5248c811e92936a84498971b562b914ec927c61849b1d524392e4d9725193ec1) (br 62 (k 6 14 0x29cb7202498eab926443cc71fc4c54d30b026d306fab10a4a9083b1c638ff034069a9aa129c8b94285cd3535424da54a8424d72609e45b9568d98e5891f19) (br 54 (k 6 11 0x2a450a32751426497484cd43c94218509588b15c9934d125589528c9426488b0b930b0c87a1725a6df40a2535429fa32c74a51b589922d250ac5735d) (k 8 20 0x29d011fc9316e3190e49aa4c10f294aa660b248087b42d26b912668571665b5588aa8c4a154992332d0a028cac2b1325b51e9815a5b52a4c2135816085a50963a9c931556470231cab46c31b4a12b1252610cb28aaa50aa48cb0431d4e5b9823f90ac9ae8c95340c58e87a72a1424c1142a9162549877a4cc5590247a376918264d14818a924cc91521eb034d83a02c72ba5755242849b1cb74fd172a48550885649830f12946c6558932649ff5a2a4854a42c509a694d4e4712074211e40d34c242da43dd543d16249994990a90f485638b687a84c11565090ac9ce851464218a2611963d2141946323ed214465c8aaa32d55aeaa4990b124ca9638b62a61e2c47a42a8429c755096ec910f819968fb071a5d0c730562549925081cd62610ca269423c85aa93069b7d182548c128458912176aa50aa69b6d))))))))))))))
  · exact (br 99
(br 138
(br 115
(br 113 (k 5 9 0x1c56d20d132b25b926a927465b04c512f89a4ab5) (br 95 (k 6 11 0x1252d4a7b16a3af69f95d204a9b3a4265ccc4f6b69989eb675b5fd8b8d9255cd214a53f4ce9665c5c5596253e8eac9932f) (br 101 (k 6 10 0x309f449a347513f8baba9989ccb429234faa90a29f9121f5529522e45a74275264392e4f96655b04575625d9665753a37a2e99956c5) (br 137 (k 6 11 0x933146b27cb728c8ca4228e9e7d06b24d02b993b4beba5bd830de93b5a2c2a4c113e9e2ae5e479622c4ab2a4fec304fc6d514b56264c942cc821fcda6149d1b4b4d758ab5) (br 89 (k 6 12 0x5fcac9935b60d4708b2d4934a8b530eb641850ad4b192cac53eb6cbafeb99873d916c5897d3c5f23d8b65d73a5a571716a92835ade954969f27) (k 7 20 0x4bd534ec2dc9f2ac24d6264952559dd2a29a8ea52955098a1163da551e126b127caf2ac2c49f4788f2452650ad4c909358956649de4b2b049a55252be4988930e8e8f11e5f95dfccb92f4ed4724b2b47dcc98a7a978156548ea94d1d2a479422bc6c7311f7b619162beb108558abc9f2ad2f3264a4f62e24aaf99a0c28e49a557f494498f645a3e576729e4fa5e9f850b0d334189f2beaba668ba0cbf5b))))))
(br 106
(br 135 (k 8 16 0x4bd39539464896a8b15d0c50d2373248aac50d0629d165449d4855d435277314f5397e44845c35712a5422fcb628ea7224a13492f4a4b5a84ee4c52949d94aea6623490a1b1920e8ca9e3d11c512865355186aa6a1538a7265525d9214fd6a1425520ea799d3f5fcec909512a9514848644c9de1d513389727cbb9f9162d244aac831524993e629568d2853a8cb2ccc8a72fd25409135493b0bfdaadab0d0d3129e53eb298c96ba4c45ac4d259f8bf0e2d2a9c42922b12a61a4354f8bcb42e88fa3858a0c4c9cc46b2c4c9627b22c37a8eb553943081539065a8de7b16ca32ac8cb2d3a1b485274b124445a058a0cabf0863d916a70f62da3d26af) (br 150 (k 8 13 0x4fc57722b0b3b2b26a32e574f24e49d2b576b2577029cc94408b535e6b1914d54d232a6a5cd64e2355d29eaed64ab2c2a19bd2314f5754335978c32a454aac4c9869ca4aa113250ad67f135453d0a74ba325f95642431213610db6927719545322a28ca64871c50a5a561465512151a2fc6f2ac97234714895948d3512347ad694d1ca7b0242c5cb0cfcd292638a454225ca129c8350d1315142561468935092e26556b32a3a513b4256197a7e8b96c44c83509474bd1a4ba1d530d) (k 8 14 0x4fd2f0cb9fa9f1327ea7a5e4beca4995eabc1cc894769493588b141d17be895a2e838537d4c91a4350713d8080dd2d8786ae6555085098a4d6049da3cbb11bcb91e5dd2ed2bf20e84893276b6a676b4fc619351b49d5790a4996b2eeaeb2c04c393a8da7f13a5ad48988dc256b53ca73b927498c2dcca7ae70d27eaba971321a40e05421b4594d451d2fbb896c59af0d27ea7a4f0912f55943136584a61a90d1c5acfd279dc8c5351b14e5aa765ea7a8e2d64e29aa9ab2be9b445050933531e8b28129b7113d5093262cd521838932fb3b13aaf29b5311b2b4d6120db09214a3a76a7a0eb0a7a90a648d2669791ba3a861b19)))
(br 98
(br 95 (k 7 15 0x51cec51e5699a5f2d0fd1728e8b96c4894e5194746d1a55abc8ba4c2edab62d7b16caeaacdb969439d85b2ad5f0f1554755e14d92cfe5b01084ced260be2f1c45b4288d24c814649da2e4b43d4b16d2b2ad5f0705d2370a1544296431b891d2342691a9112455185024f51d9ac44e3) (br 90 (k 8 20 0x27f130d6adc1ce312983a5632a329ea12719a42c92a3686d254d20a86910eb122e9f1890727b17e392b5753d1673bdc88f13c9f43f5621f3b48d4745f3a22653c3d0727b17c789f48e6a7191943f029320e718e32970751d275708d38f1ebc90e41c46de47121eae5747d5b4719da144f5358c8ab0b11ecba2acde4996f5583973a5a0211e8b2ae1e71abcaaa66a285a51a956146dbeb1a2aa6b5cd47a6a7a9ac4416c712cd4d2c89f2cc34a74932c4da14d93a869da5e9fc4d01ae95324e8ba7c80ac2a8cbe6b2d) (br 85 (k 6 11 0x4ad1b48d2f25b1352c96c051125a65a9621d6629e51a5646cb6273f15e24d3f4bcaf26711a5c1c83ab6a7a4a263674fcb8b175d659434954f29d0788856d4e8995f5336cb08eeafd765b0f) (k 8 17 0x164451264f946589b49fa5e53c4c2155e1e93a4c93e5194f110fe7191e2c577a392d9793b4b46590a49a5b13095265662e53a5194f1138d1b2314b50c6faea4a4946fa393d0af41b5eb9abe37d1ca3c8d35848a3c4e9e2c48d144651bcbb08541c4e5e7195d1035336e0f1911d15e88a745daa88e93e97d74db45e5a13e97d75678c843ac49d27c3991e49abca302fa78ee8c8a3444938386aa74684fa342551aa708d65a5b1322257c1c7a29a9f4752f1465794e8d2389f2044fadc8722e2152353a34a222665c7432eba9f36d170af27d1965a8689a0e8d2d85b95e6f2653345cca1dc894951908714eba4462e246cbb3d0c8f2323ba9c5765b13419c70f))))
(br 90
(br 150 (k 8 19 0x5f9fc69229af7f0fe4ea0c9ea9c4194f99494310e22ce4a0d32b5852541a866b9b411ab335c8f20c5dafe4a53aa49594f3514f496b29c91754ed2a693f54cb08b32b45f3256c4ea0c7114fb4a7253d4348edab09b44996659c284e64b3f2675345c929672b54911535394641fed29cab249cae6b090a9a968f2a6b32fe560ab88cad359f9ae51d3f2c33554e4e17f4754e364fd35918a8993532c2a1cd65f0109f2537f5bd3550e4e29aa1b0ab0aa3355744654edb978a92cc59cbc7d1356de5e8f29c9794299a792754c5991e10543a11531fd272351e4d5429936e7f130932babb27288b6d7e11f4f8c919418bf4fe861523a93493152a13424ccfcdb8985928689d74a945d4f0f286a7a4a809434964e9fa2ee3) (br 136 (k 8 16 0x24d225490a7b1a4aa97653d4c3f976c30bf17ea72ee8641cbf29ece48e9e49d2948eaa53cbf929592fca91a4a124e561263fa54a91684a9665f9427f1ed344aa9a6456167495c9449a4aa19774da59071d61e919b449d23aaa4212a7f1d6565557113b4feaaa5a1e5fd764a12a254fe3acad6112a538eb43de933266a71ff5a13f93a5299c1d251272b126bfa68a91b71a8d2c252d1b155aea9b4711e509673f45e56538aea36a3cae9e24d512972b4cca1a7e99a57214a4a1a769fa2e575739593f90d560e6754548c93a7f5580a7499a7e2ed7e5154f46d474fe96be94b4ed1bb992baa89294f7111b85486473d) (br 66 (k 8 19 0x38c71abc718b6909933b12a7194e5fd5c43a84ae919576263254b465298393b2be1e51457a77356579a2770f48f5a19c49a2d1b2bf3a46d3f0e2a1604afc68a5c4d2343efa719b45e4b2d74a14ed5763c71c84589c69622cc141ce38c9955761e9184e52138e968782d8cd9595e690f48c5fa465b744a8b2b790a2349627121f7a4e48cc1d5f48d0f404e3ce88ca47576048cae67197eafa1e144b13890f65c6883d2d232ca9dc3ce3be9f48c9534bd3b4a60e2fc8f29e1e29c8f635c68d) (br 87 (k 7 15 0x24c9ea9a4ec644ad194a88a4eadaa6a7b55046a7a4ee26aa5f8a9e26325953ba589d24c4e94e49d54ab2fcb2a774b15719ae8a72d6538de6492749d54bf29ab3d2c24e6b19b998707083498935f91e20ca123d3a1ec45a3446a754f0f09ad2cda64aaa52d554bd3b01296aa92f4ed1b4d5338ca02e3) (br 73 (k 7 16 0x13a9ecacdb4d4a6a6a91c9c95a7b1709f8ba6aa3acb010fea79474794723d624fc4c52d552fe569e95749e769ca3290a664cd4f8b88ca7d659a853475276ae299435594c1c45d2751d43b988b2748db295d9dc3c4664ee3) (k 8 20 0x23d432ccbf2565347d3294735e331308d27cfe1f49d3589d3ac1ca693ae310744ce316271a590e919192fce323238e9687919d289f2dce2599b6da27cb72c48716e53962439745cd57a591b8ca1e2dce2599b6ba0149f4350e471144654aaba2288336ac45890e7f0de1f47358a9ce3a68a5b7b01246a5cfd1b2ab099e85d1d420c712e8ca3aa3cbb2dc1d50f41a1d3aa10dab8973ae86d274a74a9234f66a71893a6a99a1294c1c84cf52b109a6a7b1929a3e8b94867a6538e762cce328471d358d57471a1e38d427d12a8db293b0c357677071430938eae69))))))
(br 74
(br 100 (k 7 14 0x4fc508a7284c388a7e8d97429c7f9d87f5087b49c340d7871fc970f68b539665ca3444493598935b8889d5726d15d4fd1b2e83fa845b9de1a2cd112255d36a445c92222c932ae9eb58349568b5188b5b9110f6b9256532de662dc938b83d9173b121349231110255916a153a74276a72dcee1ec8d27526c10bed3d5d1733345d3a4c9863698285) (br 140 (k 7 14 0x2048d2ccb708dba8ab32e122455e4588b42a9c598da4693e9308d25cc2428aa2343225d228d8a125c7d093b29428d478468ab8729e61e6454e9ab6abb0925e2364f1b89846984b4a135d11b0d21a43a16aab11072bd0f06a59cbd5621eab4386f1f56e4988b116478cb4f1425592f094cd629d061c1ca6a4e97c2449c4d0f41844926af27ca328e499b689a46b14692ec1) (k 8 17 0x41d1315e46cfd2f1331f48b4e92f53926a12a6b49425799649ac49788924d5624c47a5e45a36835889dc251b44430ac51a444b14b84bd1b41ac4970f53a23d2f25d4f1268d5c83f95c498fe53a34a78ca9588d194fe1791eb127e95c744e9622ccfe24e531dd4f2f508658ee8d25d832313b2ba99cc59632e4a4789dac49d24c578e69db2c50a9e861268b11a2c556a726450c96262743d30489996a11964794e8d0a7c0a2254aae9e25c51089aacb72053a27d263aa844e926b91064bb04a645d3f27e86ab7611434fd398bab64cdcc99932774953153c92a628f13292c4cca23432d171dd5ea794e898cb9faa49d1133291ac1448a72d6990a75bd4594a4e98d3c4fe9a4eace6d5715a49786ccc45922499529f897ab294a853a28450a4c8d5cd760f0f)))
(br 78 (br 100 (k 8 17 0x8917c24d7260956839ac809874bd7240499ae60e7722e45a84979323062e45eb615eab2660e8322e4596e0de4caec9345ca128cb72be9e45c7b264b783a3c5585324cab284c121ab940666404c1458af2852d3062ed721e479aeab86f1848f08d36ae69e23d33132263fabea7a0e11337cbca9a5eb2b3b0f1fc44cced8b36b7a86690f61d943348c4838fc436b233a865bd4334936768b887d4c83e1449c315662680a7b7120f170ab83a035d08b2251a3a8d30d5083d91a478ea53d133b822c659534c3489d4d1710fa9a2e812d28ca6286a035d968469028310f86886cee0e1a83191f0fad9ecdb5794341d314f45cd3da1a0f215c622a7) (br 140 (k 7 13 0x4292265aac84abe24ccba7accb70cb4b5564fa9c8395d4bc8d3792f54d7d0a3579568d2b2bf91451d0786abb6584889aacbb45887a8c41ada4be26ab2ecfa1bc5d1a52328e91afa8d14b2be5e46ae2342a3ab2a5cbca3ab30f2bea681538a771a8425f5d5c4a3a5e83c34899b6122acfa20f0d5c46d25f5d4c886a723ea12a1246459328da78cb4ad072aa94b5e66b1) (br 135 (k 8 16 0x2c23b896c595e51c4b2bee69d9552252d0f45b0ee44a34ab98b2c15e44b2ec232d6c21b5b1a51a2350d538ca509560da8d65d3c2ad424ed72132bda668babb2762caf4ec5095260a8a55d3d9620c9723497906358891bd1aa114f50aad4f430b9224a1aa6c1ade49a2ed64ed2d5392751c97a7e938a7730fb8507d6593196d86ba10e21d16a1184a72645c9bcaba7c4c578af445722a499449112228d2ad4e4ed4b50d3949d2f15733126559028b1462ba88a05164453955a1aa750c1ce3) (br 145 (k 8 15 0x934444cd1758cb43b91217c8f4bd722e5825188f24c77425628d11a4bd723f9623d047ac4a92e51a5b1525c8999c68bcb48532c934452e65077224a746871ced115c88d2e4e329d826f22eb3a76a3888c5d4749ebe14f1751ede32d2d97a0c3b899cfd4f4bd964fd2f35ca79692688aac425339f977a382beb12367e93a5f092ee58a5f4f11aa74cf3229d33a592b49d0d42453ddc478feb18b88124cb721dc6a1) (br 150 (k 8 20 0x8f29c404b322d7f95a2e9394e71a5ea10d75492f15e8110269102750fe45ac4872dd42608cc4bce32bc5d95e5b9635f509823d21a889c616249a2c7d21b1729d4221a71a847a60d2c469c645e961c75b406be6521a2a6124c9c62c4e3458bb24c24ccb95a7697a270919671c5c588ca42a2d425b0ee4494e226b31aeaf29c23493598ee479ae53a27651299fa2f1d10243cbc8b94ee3508e3609bc6ba5e718a925e42c351338d1125e29ce3578be811d457a1c935090945c8b5f4db24c1748d1d47d2290aa15890922c8138d828314d4767eb594e2a49929c9ec264e868db10254c24b0a7b5d97a3635e6656d318b9c6970a7abe2854f2cccb35edf2ba38a6a2286cae7e35e362126d93295a3b3f898848fa99a855122d5f29e5eab) (k 5 9 0x12f4acb694e89d94a3a5f5725ecb24c41e664cabd11)))))) (br 100 (k 7 18 0x29d4d5749d8db2d0a724c750d52214e36927326089da9ee0adaaf309755776225a50d5453d754dd0ca4aa8da8cabb9112faaaba9ea46595575754d94e04999864c94f89094abc9327a69309294889325ca360de424c92c0a9a9edc491a562bd759e88b5d4a3a869ea56afaa8b6d1d3325eadd0d3d96da49d92621e83a9c93094915798321) (k 8 19 0x12d1266d1b63d9196587e579269121e919658c91948e1243f02610822d8cac090e38ae222d2d246328507f28d665894e5f8b3166838be719bca38d6399167197496a1f6b17e539c7231165597e2d966932a891a8e2e9547a126b10fe71abcb6b0ebf30cda1c653c8c259874714e3a9c6369bc144712cce330d4e5d166934887529d0708a51162558de5b1c48738d0aa1372488c24283a9c6448d229c7510955090e32a864b48ba848f45c4be8c9c68550a42990599fc6f2fd0f498b32fccb4b92d24cbf214cb558db1bc890e245a4d5e2246b1bc935193e71b0445d254be1e212b4d1d2124a6594e6f5f893226bbb2c16d6d53525269c690ceca8a4aa114e92a16462ef474cd4321e4390f4ae8e8bd44e30a7a3aaebeaeaafabab6c24a5a6653e4648db96265f6196aa44989329cb19192950860ca5215a61eb9))))))))
(br 132
(br 98
(br 93 (k 6 12 0x4bd1b3fc4f96a12d444bd8997d562d57f3f1225a9444c89d24cf225b135589927d7e8914653888c4ca7558a75f89d5ac8c24d3d29c9d5a91116c9328d7eb3) (br 147 (k 6 10 0xb34fcc126b2312d599829188baccaeb05079e93d99c642bca4a6eb341d3f9e92f4f547968b392ad50f) (br 156 (k 7 14 0x5052d4dd5522692a3a5fa1ea3a3643cda2acb53dcfc5965aaa896d255d9e8ab9aa8ac11375f91751e5a45d2f8caaab32aa9692fad935a8a662f52d5168e524bd4ee372323291a5648cbf244b59a92b4d6aa468ab2fd6d09335937aed6e3a5767b07) (br 174 (k 7 14 0x1075952f1671b55513494274b15995b5a51a6088d9f8c120ce72d20e80a9e56e6e97846922c141cbea7ac98f4618b8610f55f8d93f4b55f554b392afc4d62eb3a868da5e7f9a2aa8adcb5355153d6089d4748ea7a8d1962755e3d13a4697e558ac6591a579856617b354f53783c64adb06a8a8e15b9dadf1d44d2f5460f0f) (br 57 (k 7 20 0xb5493444c926479825f946538ea3c8ab1e4a34a9631d134969f46d2f4a2a7a8ea5a4b4bd2a923db93d4b4bdd293f1b4c141f03891464a97a21f3f41cc148f123f0da21e7fa8d121973f3fd136089eced11839ac87a2644e7e226b617b255b5454b6466092d30496c8f6e27a8927e6d3070347) (k 8 17 0x1415fad288aaa8ccf45266e97a3287c749baaa87a332509f5f91e6594e5b49ba5688cf4d517b1d4952d24659a0e13c4888c7491b132d222a4cf4bd2a895a26276b689226c12cc5ec1cd636d13226c1226b32565e9b723a3892a273713fa2a3a9ac8c5564a91afc349994d547579971924b0f308bf32ca719641f0236ed668a27890bd3d9b6659565516a5fa1e17d13c9a666b11360913598db91d1c2ce4632e321b4bd5f91d4961e6115889cdc2757a65a2246c8c92a46bf0d2579971924aa4c3c4b53dc49112f4aa56ca7304b341cd62cd23a393c7b6f))))))
(br 106
(br 128 (k 6 17 0x46d1d5241124eaac835ea92abcdc1125e92b0d53535a089fd350db489daa853a048925491288b3274de328f21754493abd24d4955c8c2823c8ca6d155322c4b48f25517522224b15eafcb5) (br 153 (k 8 16 0x2a3231b4939030725c1fb0254a4ea3a364bac45e97e579462fc8da0c9fd1c97589841ed2632d2e2f53b839ac5896a519d42fcd7254cb589fc21e614b48d49d524a8a95e97e4c94628d2758a249b8894654f65a562f53b2be0e9d093a4aae24d4143cbf2d67625e5a41c3712e8b1ac83cec41cf69db2f5b0892746eab5e8619ec8b578aa90d68a5c449bc5e8fabf65a9c2acb55e89aa4a7643c4ea5d9628cab0c2b12d57ebb) (br 93 (br 168 (k 5 11 0x25c8923d55504a72cc29cb32c4992752f2317a4994e59ad42f54eab1123c87d4c96abf) (k 8 18 0x912a4b50495e952155328914951d2d5f8932f5561f4bf5aac45e8ee4995b2ccf22d8a1af49332d2e24cbd5a9569d093a47436cd7f4dc4e9213ad6e5a1274b9565aa9cafa3a8f5e83cc3c91a5cbf65875a4e8427e978793f7f90f46e6e27e7fa4ebfa6f2d16b3b12e2751247a7ebd089ac73226d268f9710f4bc5397f479692d3b8498eebf44cb316a751524da4844c4d431565aa9d7a4bd4f4fcff48d5365e342f8ea3490f2fc8ca5d964984b9565aa9c6b44d7aa482ce86ad97ed9afe9bcb5491194b912bda3e0c5391235a260f30f122972fd963fd262d4bf9da924ec44a7ebd26f49a3de49b8d21130f27e972fd53658bf2d6762249d1ad1323d7a53c59bfd13498ffa488ca86a7a6f2d5248991e9314ebda3dbc4fc5a97eb3978894fe1e232892ce262ce3765)) (k 8 18 0x4196a5fc8c890ac91a5e2f49389aacada766b1fe2fc5ea5caaad4fe2724bc8d1b495274992545d275389196644aad1927f0f09fe4ce6aea72bf2469fad49393f43d6b55a3697a39255349392355b16bd8832d46b9d9258da5747cb92553448c8cc4d2f55a562be3747c690d5352712d5756b55b16bda568dd1f060cb7d2d56955460539919664492f47bc9254ed2f45c86ad32349c48d56c5af648d3f9591943cb59dd1ede5545f91e519664492f47b2851ad3235751b45d2f2ab250932bd5687a324e57e5a92d46c5faf4934bd1eb6b1))))
(br 90 (k 8 17 0x2df5b4ad3f8ba223063693cdc45e4e45cdb51e5e95a4225e3741097305455388d5888f2853b1914e588f69faec1b70f49d1725723534c14fd6229d214e853c3d1925ea7c4cb348c2756691a7f4728f655d93925d274644ba723453793a7425d3a9317b8b9fe93a9cbb9e8a71623aa5ca91829192e54a569312e9d246bb99854d375992f2728e23cb32fe7e95c8e032d11349ca927a999ec43d3739a4e54cfc1d4955e8bd4b53d50926973662352a3daa32358966156c28a1ada5c2f52d46aa288c8cb35384ba3c1f52ebf29c4457e539ec88c8c49acd7627f372cc9f966ada572d5552380c943da82167470bd4ba4f3d5388f07d4b52ebf0eaa717e22c97539ed232cd762da5797b4113f5ecdd554b45ec8e0335) (br 78 (k 8 16 0x4ad214651d16f4ee664cd3ba389dcccaa4857648d378084eca12a8934bccc91a6e55c063b55032d6d7649d3980e1421aa12ad1912b86a4265aacf41966658a022a4b2b2ad2889d95951757654a02658692f4f501c2cb4286824ecbb4cd2b486aa0d1aaa57334063a21a90d94a7a57332cb474058596886a4260cdd2d9e9d457497588a925e6625cab5d8b2a7688cce3a809199e860a5da521a80aa454956bb96d142aca125d6212ba0d942c64695d552146432caf4eeaa9cacb1d15e9da234599825eae57c754580a5425c8250a3a8788cccd514e489aed1d2325d8bba0cf4ca28e4491e5388f5dc34136671d0934b8972ee3296cf68a165a0a3aa6b4a5ad3f25d39a2ccc8ec052abd) (br 74 (k 7 15 0x3044badeae95260c345e9a325051d1b8790f46956935493229c97509071ec9724a30eb47512e7f0f260a243ca6a92e5c3ca9a1e64b815ad3f5eccc41d4f4ad1921eaea325592e50d1e1a1868d92f0d8eac44b82eaa47325d4226b3753458c8d0d1564b9857b01) (br 94 (br 128 (k 7 13 0x95cb4959565f89fcdd63a09415249faff4d96896cbcb8c749b8329456fb1d06464dd4d1132d1432311e5193ebf12cd425a9741d42548a6a84bf1432309fd8d072eb37508fb41246536932d9a9544529a3da7e4dd2e285561626525ea15f64648c1e8b236e059106d4be265b250cb62d5bb18b69b89724a37a9cb72c4a39188925f2341c4ba46839549b923929b54275) (k 8 18 0x1e56b0f653d2b8ea7a5b9467512e3d92da6a47252823dcd45047b3c8c6b5d1496a728e9419eaa214f4ae8f2d4e55147496a6f3d3a83acf70a194891d430ce69ca4e30c8b4b9b5a50651d52e51e47750da2888a2e8fb5d0da9189428475368c44ba4648e8e6448da8aa408abf469864a15428d06479d68ab114796acaa8a3a26e97112a19eb0a15697534c10a12a91e4dceb3d25a09a3e9e4a92854d2a8eb339a8790eaa8eb68a4653d5444650fd2aeaa2a5a8925a1887a30a5c7514f998b14be8f2392a9c23c9f2c4a3878918ab195387d0f41e8f2309d43e954652c52e1239a88a92a5b132464f86a2aa9d564dc44cca229754b64a1e4ea8909b86b3d2252d9aa4a0ee9e954ea9726a92c8d42bb)) (k 6 11 0x284c1099aa355baa5a3693710fa89b499e949bd752d9292d1dca13aac4142b13acf41d5529e94258877544af2864aa7)))))))
(br 135
(br 113
(k 0 0 0x0)
(br 98
(k 8 15 0xaea75394642ac8b29d5eb2a76a49533454d2f44ce0f5d8c9414cd476143455d4e8daa4ca6634514f9f982539960bf3f224a4b066e3055b10523344898987d2d48b1654cebb3130ac1132c2a26332d1534fd3a246b5a697a11353094aee6ea19973f96c4465b72b28af2533b8398550d714fc9fa5e27f3bada530748e8a282a494994cfc5d9321035d4e8815250a44cc52396868d6d290d1ad9b65ac8136e673148c4fcafadade14f5d346cb079c88be05454e43e94e8bd6ca4e3496e0ca4dbc8b94f6512d4092ab8ccd831d15b4ce5a2fea25a84b6b6446a2b2a674f15e5ec6c9696a9916a969467e51539222b51769cadf2d9186d068a9e659e4be36ce4514792f9272889f36cb66217a8c97e369a248d14ada4698a7f2d44c944f96e5e972609625597f5cd5b419314794759626e7)
(br 148
(br 90 (k 7 15 0x5749095e50d341267b36cbb46d7e242aeac35b5353f3049fb466e0ea9b8bb49d1f49a784bd6c6dd34c18c8919825318319246d189cb4838a4afd4f96d145095e20ca6cdd1325d23498a117e47a4d115d89748d4f25) (br 136 (k 0 0 0x0) (k 8 20 0x5952110290a144ea420f246b4a12f85aeb1a22519ba8a0b1abad458290a750b0d0266a5976b7d453a8563475868d19088ea76ba9cd5425ecabaa424853a17560a9f0daa85963a9dae883a6e7950672950aea75214e52b4d27665d1413a856561a1830db289d21aa6ac4c1aaa8b2d4942ba47d35423c91a1b446a824c51353d07aad751d4e8a794f32e329d15e5d9965fa4a792468a495139c8344311b66e2c61a9721b235344ecfe5a27457a5642d5)))
(br 153 (br 115 (k 4 10 0x1bd1749aa4bd2ec8b2acb113aa992683) (k 8 17 0x16253cb45554e588ca4295192aa45897244b0453d96509064b51149447662919834f53842d146d4e44baa57e04a98983651363214e8510653aa48cb051215d92aa45fd142164b2d25b0d30519588a122444a9c9cc65762a60ebd0a741d19224b14294f60883912a924446d26c12c45492258d761a9528a1a28ca9c7759c91a9b4f2328ba82a6cdc45ec248da28cb2c91c1e1a9ca628892d2ca88a5a68cdd4f2aab2955aeaea2c28ca5cab609175765a9c94353d19a2b2c464893471e58489346d64c54d88a46a78ea7468ace584d19b92d4e5315f99d4ed23a794d4fe862ab51514a9a469fcb496cc539928589235056153cb425d4e29b6165aa61a4c56d59493495472a68ba632d0a74c6cf458c9195753183b5425a5e9425789928576bf1325095f4f14d48d7e9312e919a2a7928bf29cc18ca0eb5)) (br 93 (br 168 (k 7 15 0x50cee328fa478d19b97ed52765e9412f6469b9132fe36515a528f555965a4b5374851b6ac3454a42488a732d3249850ce448c7b3c962448622c48936cb44b5132111b44aa57b2509348d4d13753d1e53af64a3253748492d352396ad4a68cb5e93b1113ae7) (br 178 (k 6 11 0x25d4d4fcaea72a6a8a44d434dc86a9ccb96d6c92a629f94f29f2513acb11ea79131309d44a9eb6bd1372fd13908912a64a245212a61ad515b96aee889252fd119f8a223cbf3dad4e7) (br 183 (k 6 12 0x89548895e9e42a4ea44922588892c57b2d119444f22b6b11d52396ad40fa50b2d13132a78696a485aa4ec3dcb63a9d39c8b) (br 188 (k 6 11 0x11d4444e52f48573466b6bd242549172504bcfc7922c9d658a72257a4650d9db54534bd92a3288ad4e7) (k 8 18 0xa925a48952b1162bd25ab697a888137adcb54d5fa272558ad4e728a488a9053d4eb6bd2b70d968ab2a48b29d6b909ce89025d974525aaeb4abaa1496d54a28bd428ebb52325565aba87b90eae1a29cbd1425ea3ccb8e91912f1d2325b2428e9bcab6a896c65115a9ce9d2429c95218496a9c8b5e8a92f61a2c290aba8cc354d1a31d0d190a3ad54e856d3f48e5aa6c9496c651111e53af45eb556a73e8444962485aa4b53b2f63a224bd2c61a242aeaeb0d534baaab1d0a0d554d90a3a2d88c9a321474de55b553a0ea58c9496c65115a9cf9714796ae65163a2a49d17e6594e2ad525893b2d6a92d29e3ea864499630844c654f5b5e83254d968b949943254456a73e34968aaa8b5b5e8cb29ebd8692d25a4993f65c7496abb0d14e8caba68c85aa15b96c65115a9cf83))))) (k 8 19 0x4ba372345d370adade4994ea95e9aa4889ba9a91a7ea2afc91a4f4f3456b2511a9388dc8d3f5e9ab39246a68acd6d4d48d6a535236a95b14646c8cc186cb45552d5ecc498a1ae70913061a4ec4b5234bc91a350b0d1f448c8986a22755390d1969a14f86a62a7a2951484228523ea8a1147d25d5232cc209c9e44317e624ba9a91b2c25d0aab53af64a48491912609630d4a8a95d569515392145353f92cb5314648ba4e9ca4a8c83ad6cab5365a5052d515394964629692a8a3ea9b214b44692ea998912a76a84ba469fc944fd2346ca2c657e47cb496a4660a9d6a304b57388ca9d412469f982a68558c635906973048953c35112d4a6841a5e42d539d3b47))))))
(br 144
(br 113 (k 6 15 0x4d492d756d55d3b2bd552354d51416b171a14f4f25ac664abd09f154b728c9bad4a93062e466372d16a89a751d11e4f88b16c7b2a4cb46e2e57a32e7) (br 93 (k 7 14 0x12642a5a4b632b529c6aa745fb2cbd2ca225195e93f968ab4642f52e59ad64a4a4ab6ac4c9fc742acc92f4a93291332cfa11247af4b33a8ab2a64a17a4c9225ca5c5eaad0a5f8559947d15691214bd2a5ab0d13d246a687abf5a8c92ae1a4dd1323ccb5ec44e7) (br 148 (k 7 13 0x6493a44864a75730d09d3444e8f2b91d61b550c128caf4e9232fd7264a15450a72923b926c9192b986a8a954d45952644e5a445133453ab51664f84d6aa9ead45aafc4f56a4ad052383a362561ad508959a7ee7) (br 153 (k 8 17 0x9d0d156cc127a68c8cbf9b9234ee8e4ae7e97c34a3a5f1926b1713a959a24ad253b97eff02beca9d69595a0989918af9789d5567a13a95a696a15e951f4d10bfa09fe91a4daa3566b0739c15e3e995251d57a2ad0a4aa3a26f655d551214a3d542f53b32cca88cf47fcb51d4e9ce8911d5fad24f69a918a9137af992b795e6be5c4dcd73fa5ed12d26a9374be46a6982bf1559b9ab3d86895356328b92d2b70d1aa5ab5cb4c45fe22ca09fe97a463fd2f48eaabac354d08b2a57a5955d4292657b5415f3d1275d535aab50ff30caf5ea4e6acd60ea7) (br 158 (k 8 20 0x91a76bd4b5251175a93248b542feb31675b2bc57a9d2b14b16e324f95e41b2daa5ea742468b9168324e8f2e4ad879234750d445aaaca36c8b2ad6a3fd279aa8aa70b553a4d7a2f4712bc184411257a38a348126491055a9c834fc34a3d7a52d192ad5e9d6a855982bd24657a763a0654eaf513070b55ea5a929251a51a48d3f2ba25d6aa2af53a1a29d8ec444e972609072e468a74ea0ff6d54791a9d4130d7a50499328539a2aea74c3a293741cbd6ac34e7) (k 6 13 0x2fc89305451374b5855d6c656e8b234ec4b4d59d89792a9298bfd2724aa4a631721a91c448696a2f54d9a9aac791f13))))))
(br 150 (br 141 (br 113 (k 6 14 0xbf48ca1166b1a6ea7ab692892c9d2f4de024dd278cad45aa4a8d13745d6a9d4748c97e4b91b0d0fa5493a6096ae7) (k 8 20 0x48c4ba6244a4636c851546524725368b329f2328ea79ff5d15b4b9675314b4e55b59cad6b010bf25f5b53d2380ca51945c2d60294a4b1320291937202b320299da5235ac442c5fe94a228d08580a8a88a2e44d171662ce5691c04574d159a47115aa74595458091a8b901596231d24612640a22b34c52380a3248d318b880c9cbb0bb52e625998291afc60a46598ef4f16698a9660cadfe25280acd3112f94b055b89b1429e999aeb2cc64a4a626d50bf1ae95a766612f6b91e8997e97224499aab322e2a54ba3a669ec8cc15891316689a7447a26bd5d885495230ae9338542a8a9d80c344a6269897ee7)) (k 7 15 0x45d5d65afea1a57194a5230a8ad57651d2b4dd3a2d52351d8a2869bad65311474e714d224b34c4c59296f53d2f7388d48c292d153c489a319a68d14656653d1930d823453591ad4a6a46d539e53132222269eacc35cb388cfd6a4fd35918b59285752b4ea8461a5e3a246b54c58b010b150d374a56a4e9ce5ec9d39e2e91a3a80aa2e3)) (br 153 (k 7 17 0x649ce4492e98a4711247171ce9296b193043152539cb58ca2ee31c617b01535294466a27ab52358a515294c5196ac1c2d4c948e0295a2292bfc0ab4ed74d58e98a50537a285aaf4af92923060d3d3f3bcdcc924657e6e8328a60afc4fe825f9932b86945306322829ec35394c51d4a5358b9ce4fd5f2d4738b59bafc5453f8696aaea7a8ed3d2b35e221254457f5f29f23505fe1ce97c6501435c71b) (br 156 (k 7 14 0x24b13125a0a264d46a96b3d91a6f0125694bfc16a91c04e39a871ad58b072ce95a2683c644a60e8bc74e724a5da6a9485d97aa898b254c529476268b89d123214b55eabb250b52c5aa4e891ad57b3d8091d4d545719cf1b) (br 159 (k 7 17 0x38d524753aa113d504c54d545809fe71a4a918629c725355018988098b352032588ad492b244a622e71fe4698a71992404954f5114c4c54a494b54e326ea0c753a2233748ce324a8897a869c6bf3268a5d44de025dc9486a835d2549d21b454d4516031d3555238d293fd820bf5e95e17ebd2be4aa4a52a0a8b014d492c4c52c979eaba9ac444de4aa2b8d6a38d114adcf1b) (br 162 (k 7 17 0x246b54d48320e6a9675767a5e92ba3c65251298ca471d28e94c4408f41a6ec529c5eb32bac96329192e8eb8c2ba42d05114d53d4956b01324576229eb9c9e97a2765ec64c95052392a629a895ad53d27652316228e9ce25c68d1cbf39c25d3a73cf47397ebb868ab494d5314bf2229e92e92ad4c9808bd13a5eb14aecd4e74354f405c71b) (k 8 19 0xe717a20ec5ae883a85174053148d196a8a126f0131517464e34463a226e35453d445ce9d20e91a2e8085354baeca4222abd74446bb752bcbd83a4701246e39aa32202b35348ca2e80b8e4a26f0715d9a9075457a91c052516683a2f199e9254453d73ad42f55d809c61c6b54de4a4a93a6a9ce285238eaa44d471af60e4a63a73a2e899fec113d3fd254d5296a98a739c627691aeb5121ab2cf4c512380a32d547471b9d3a24ab2c34ff12386b553139c7397ebb1755a61a7fa6a73a234738c42aa2b2aba285234a8ae9c6bd92c05524648ca92e32f425e02235664ed4991a262329ba529aa929dd74aee35c72544492b54466ba5d92ea58d525cbd80901918579496a97a2f647014d6a212e9184797e9748d7b0131535b48b36152388cf4e75a851ce34ee32e74c529475174f44aa6b0d3fd831b))))))))))
(br 132
(br 93
(br 135 (k 8 20 0x6858b4cc266859693750c91a9c9ba2af409f9ba9c9bada7e91c9456d654e8fa85c745eaaa509554ce5a8eab425c25d37ada7e7b48e5ab528e4fa164384fc8962d754757a96a77374793f42e8622450d7a92a6e4de1a6885ed4c5e98cafada5c90a7723051579164fa76a505f1cd4f48d7a62d4f5352396aac48da2b5538a50a586a049f16ad15f8b3a9c9f90e52d1e26d507fa4685c957a142bda68fa56e5a28490a66d58e86accd6512f5b8685b8bd4b9430d17a4dd431d0d14652ed54e9373fc4bd2546666adc3454a1ad552b2c329560aa42adeadc348b2a55a2c49d5287fa1b75594a55346594f450852954e89aad7a858539964daf45ec3453a16ad2acbf8eb04929a25e96a969134b55b2751e8e93b0ef252d51d5fb6c7f94a5b947225232957a4dd132272316a5112d9ba4a89a25a214abf44db6c5) (br 127 (k 8 18 0x2cd23344db26e4db5426e4eaf5555991b3da462cd5548e4a24c9b1a4a709d59af485092a6eb3a3cb5aa48c4990e53acc9f628b36dad453a4648c24abd24e46a095e96a32d513adb3056620488a922893f5252d6aacc5e90a6886aaf52d44566a7166c19ba5c5f66eb6aeab2aaaa68fa4295a4e923868bd434859288ca235b59c4bd4e4fd3c8f6da846d8adcbc56e5f4723290dcd23538d13066eab13346db62255b2949f14ab32c4d16a89ad349acf4d54b56a4053d2d50d2a55a26eb325adb3458abf24e4dca7ad98a12db4b1abdaf485275423557ecb) (br 91 (k 5 10 0x8f2755314a56a5c47a864ead45692e898fa29d335a8bd2959661891aacb52949f6298337) (k 8 17 0x275665f22d2532c5e98a1b6a713a569629b2cc4eb2d2f1914a56986a12aca8a5e85a362470d09f4c94ad52d4ad4b813c9f6a94a56a5ede21b01454a0ccc5694a314a53b8ce505232950f2f42ca1ab76fbb8a1c34d12a45296adb16a9f5391b183231962bca124aadcee32a0a8b2fb393f5ed3328a8d8ad15d0227dab6709f6a85d5295a971aaa7af92f22a99a5e85ddca088da8a999dd3d2bc6797d9c5a9aaa7a7892a1b234f49695a86ccd0b15e50a4aa488114ab3345aa166d55a896b54a9568d162cbe8ebf13332e1a59852a049f2cc86a66b1162d16a8a4a76968b6429430d1494b5aab32a55a1359ea5ad15a8a711b4769288a5ab329288a5a9f62cdc8c9424541ab232df3723d7a215824c95a8a94a4ea5c9192d6a98a6dad44e90a8a96a52a854f27))))
(br 96
(br 138 (k 7 14 0x2aabed5ccb1944990a8d4ec21b07619965396e93895c35356bc6435d3329d2e8c96e15e4bc5d2712f48cc4d1e1a54b5d1a62cb48d93ab510649b222472d536da10a268d64999653c343f94e812fead8d649c6d4a46d8a5aafc294c55f96a4f92e5396e4e8932be0eab) (br 133 (k 5 10 0x2948d0974bc9f6b95e61ad4ab13aa2a9e5166e879565fc74a29568797ec5) (br 98 (k 6 11 0x5b45f9575d166a395645a66ad055acc5fb6e8e4590fb2a672d2461b6bf8da1f4510f5593a43e3621ebf2ccdbad859afede256671d0a2a364eacd6a4695626ea5c6d1945d7e45d076d9973d) (k 8 17 0x5554516f2d15a652aa6da34ab29425e425b834acc9b2dd7ab50cb5e92a2fd5a2556a5284b91a5ab5cab12adb086aa4a52f5374661e938bd6bb2d3a2f4952b42f487235ae569465596e65a7513330b52fe2e6ba6e9d8ab94a9758e5e12d4ead64e2bc2f495554a565986971355e93a52a0cab26a8b94a8e952bf16e4a95e5fad666a70a4d959510b552b456d142bd2e46a54b2aaa46a32a55361a1191d56db2cb54d12e55d157a5a90d274ad1ae6195e87a34ab2fe3a23655a8abd0ab13e51956b55ea74ad4755d2942ea8a12ed0c654b0d9eac4a296a1fe8795eb1274a2a9c6ba4e8396e5794e52cf57a254a5042cb55d526caa6885aa8852f68a16f1948d0f4a8a6a32bf2bca32dd4ab114b3d09724dae519563fc955996e9d14a4aa9e1a504a51a45f96a55a2652a9e6b47))))
(br 90
(br 97 (k 7 14 0x599ab2d2349796e5fa2e7f25a2857a2bcbd3f86a97b07454b335c049292e8aa0227ceb0b08db5c46cbf2e8732f49caf41d7a4a925455272dd075485ecf555454b78bac449c57c1d3e4de2e0e223636a2abc57afd075992ac5) (br 106 (k 7 14 0x57d2d3b2ac4fd5e8b89383c54274ad5555e4997b011555351593a329ba2f0b0bd1366629a1f6661fe8abd588bd858691e53a80a2a2329ac545ec04a72c55e1f555234bd4284eccc8b8975493eb113e95a6a8bc565ad70634fcfe8b92d12d4690abd5383ea5ad14fd2b45d6280a2a4f89345566bf) (br 107 (k 8 19 0xd12bc1b49f255424295eb142d0111948d6248d3f99a168091b2a66db0a93a92b4a429703d9a4d11e53a85a02b316293a030726e51e9680cfe7a46485c852b13fa5a3325b293d4cc999166b1fca3a230b2429da68525624b54d0b44427e75588b23ccf68abd1a24ba4e5b92725c4ad279fa464fd494bd1d624fd1927e9d2924ea5d23998af24f3d12e8bcccb75389faf4b717b5380cb449e7a99a465b84fd1e7fa469b956bd2de033511a4f9621cc8b2bc50a75452ad6f15) (k 8 17 0x7f8ac6c49636b13fca708cc1d3e8aa468b92a26f1b29c45525466360e26d2553aa28872365eaf2224995f07135545254f491c6e4eff5991b43c2bd1ba5a728aacc879373fd67175f887aac9fa5a59bfc36ae25158d5b4714aa742649f5fa271b6db140a2c3d0745d3697254bf0ca4aabd6229696bfd4e10658cf53abd1364f89b25dfe83893a66ff5382157aa689b89abd24d1ab103eaf5633d08f58cb5350a31b67e45c8791a0ec50399ed3b9b9fea75f95641c96a9c25d235148f96ac436a4683b156e24e4588f41d46a713d16e4e51a3645b1566236bf2ae16d1))))
(br 81 (k 7 18 0x688a11bd864ac3442ca161966ad0b124d3568a945398642d7e5baf44b50b2ad86569665e9fe87b5456c3f89eff62847b1462907273fd078c9014549329c41ca55e9121174694ad55151b41cff59b157e588ab5b9422fca72dd271278cc1d8643cab6d9aeaf) (br 78 (k 7 15 0x35cff13342e8ab294abd055ccd0b5eb55151566591ab136c32cdb58b44ad1625295a8ea1629cff65acc47515658ab6badc35e5a4b50a2ae8a4a8832163252a1e2ad0f46425c6d484cb3d21ea52669ecb48cc55964b48c93f87956cb085c6596a0a02b36a88ab2c55a32d75b8ab156cb0a793a5e8b86d14e41af4958cacd8aaf) (br 75 (k 8 18 0x14f1927e93cb4589268a9325095a29c4d97ab10c6936aafc5e9225692a50acc29cb120253a34795e85396280af50a8a9224a9325085fa9c5ea4d4adb0b1404a75ea2a4892a4c9426ab0cb7087a9450a554e44b2c579b66896e0aabd0733fd0f5e9667517a7d0d723d7a3b9a26595e59b549517ead538c31d492a8a2a8d730ceabd2541b57a3b9265995ed5295621272829bcfc2115b4ddae6d98d1323e6a194551d6ca14d96cce4abd2545ea6ea52b6021867521e3ac94a5254ad22e57a1ed5858495aa3ecb4b72fe2aa9) (br 87 (br 135 (k 5 10 0x43521216cb2f4295075e996c52dc4fc891dc8f5e92a2f54a5b996db) (br 80 (k 4 8 0x85162c31625b9b69514e659628a96ea535cad) (br 95 (k 7 15 0x6b9b6b10891ed07548b14d935214b14792521526224b34bd3f45e162150753af422a9a4395315059c050b4c8bd4994e29d220da83a9b0d2f562d514e4cd1b45cadcbca78aa6a434ff46d3f928935e89329c81126b36a8869fea722596a514e2830142c3d94a488eea76a90b6bab422e894fc2d88b072957a11f2f42d0745c52b5424e968cc6c575418d94721d07b7bfd66c5) (k 8 17 0x53a16bd454d523642e96afb1449cff628a71ecb349d076196e3fd966ba0c628b3455866d8c52c5965b849d66c52c5fe839ae4710a4892a8a94a314a7454a56a8bd5894445d0762a2a858bd5896c619628a8a565845d674ad5b418beb332d8a6516e5e859bfc83d158a6f17a30cb396a2a56896c94956b94a2cd0b455016a8a9acc7fcad1708f24d114bc959369dafea1bfd672d62a345355b4191e4bd9614abd6d96e4648cb0cd5838b122446d0780a16bd2ddaeab)))) (k 7 18 0x1ae5694ec32c4d136cb30d12b64e16ed732e668d91b23026dae4fa0e6d96e61af4ad25602116bd2149553a168aa846b837916d7998fe2cccb7f96e162859668ab5e36ab1014294e404535394b64a3fe6a495655149b58ccca742d7a35e2a17a689fd4a35d5a24680af4a52b50b45636bf092a4e99b2c2fcd132d279293e8eb6cb7588d553852a3acb254ad356170f))))))))
(br 135
(br 113
(k 0 0 0x0)
(br 93
(br 109
(br 95 (k 7 15 0x13e919128530493244991452147530932534fa628629727d8eab41f4998687d2662a10e5ccee4bc54a695136c85392a64aa5172589525292e126b92c4c505ec8a3ea3d0e40962a91629f1391f50a9093754a9497928b1224ad294a94dc9799b749d89f25e528fa228c8529524c9268751c3fea232a7e8da5e4a0ff3f13edd26e7b48c4df16bb9fe979686ea9a9f1fc9348c996291f4662ab5) (br 143 (k 8 15 0x1029888f270dd2949d939ac3e94a92a82689dc8daf6898e651515b3ad624d159d977a994145462c94d12668e15a629ba8991e6e8f1ba6896a344892acd63b89d13a56b74c5ae6b7ad6d3ace4552dadecd1e8708b1f93e27cde3f84f90e50a32dd1428923a86ab4d13587f2ac8a9ba689ac760d68b21c8e28244a74bd244d12c4ad13a6895aab24a4f962a5284ee1b4c5494514542a69e29ea9314a192b751eb70b7928b12b5164cace2b50e28a8a94a8b0773350452c94ee1565308c3b51c5ec9cbeaf) (k 8 18 0x1b4a53ea829d2249131649c6f35ae69713a4894a8718a2e6a7a4add3053194a7c49531a889d1ac92adda7949250a92c64adda3896a7ea6a62889ba628dd1d49fa150d3164b515bc4ba4a62a9a989256ed1c6ea4a98ca66e8f2664a55126291d1c54cdd1f673662a52d05c3721c9da383eb74891456e24b5d5c5211ff3f2ee7fa5c5894f50a7614c6f5e95a6291c448a2495ba4bade6f5b45424e91ca5422af5b568b54e97a29496a32b514d596524a65b4f6e9294c494cb58a08950d4cb91565b92d51d422a6b749d52bd152a5172b53145aca64a26e8dd45252ba68a8292c844ba466ecb44294ac186894d3d5522d413452526e5bb163a1ba549724c94a62a335d25b252d62b13)))
(br 104
(br 134 (k 7 13 0x23e5f50c478ef3710b1329c0be874dd1e2253e2b74521475538b2932589943b997450a74ca148f996509d51d4b95514e47a3b4591a744f94e2444d1dd561332dae9624b55a29cab2b642225232ad52d52a291a320de409fe9748d0a28a5dc9b44e5a972a33f2248ec8d3a10a3e8f24ea3a972ea8ea247b48e42bd) (br 146 (k 6 12 0x12e9fa432d57428c9b11245a464ba9d0a22442984b11b65a1ec9f8921ccf2891b642bd4744293244922244852fcdac5053cb4bd3d93f3685396250af52e2f646b5) (k 8 15 0x195116151258d1429c97a2ab55512e5096229d11464b15ea142157a7d088af52e43844d4d5d5381ce426f4453e9d14e27e6e5056527489a93290be4393689c65114b894c7d3750d1144e7e283494851191ad49b912aaa4698896992852aa9d2d6224b632c511f4de4213f9bc854faa84dccb2feab2198851ea75b5ed3f44d2327eceaaaa1a2698a47212065a2b745121a2ae33112e98cb632d50de5b891a45212a45592e32a469da282a8ca9daa8a295290a74ea13a753e86f204b748d5d13b4523e4c6cb2d0750d465adc857a27f8f21c18496e54a3adade4fd3194a166f14e5f9749fa628148daa2fc4ea6696c8c575499697e9184fa7673311444ea258b1d)))
(br 134
(br 106 (k 7 15 0xd2c952939c3091627e91afc7128e9192e8f11e8929d3211f23cbe9b9b51329c8122d5a14ea091699a157b2d04ca3a97a1c4ccdd1e1328f2be3e55d376591f4948b3b889539cea92baa6a82bc8ea4ece75dea24ed47b2853a4ba12e753ad9514ec4ba7f415363e29d4194c842fd1323d0e11e6d17e6591eaf2a68e25ea1a5b2512262d4a7d22cee2c4278c64fa64658c73322d2e09740a64b92a54f15) (br 96 (k 8 16 0x11d9fa5aa1a771f32c5b852afc52a3ab73e89f4747b4dcdf4f17a11f25cee8ea74cb2bcbd15e5eab68a2ca7728e7fd4c8b253792a68ee8c7fa46a3d3c0ccab2f6a68edac9f4292f09d9690a6595da10cb4edd4af8a897a53492bd4aa715a0cb539fe4ba746d1564bab44e95a2aaf68a2746d1f49bab465af4a2aa3c50bfa2a9a8ca524a54996e544e97b751965fd54ca2ab69525192eb291694a53baac745eae28ed1463cdea39267fd950a23294d9494ddcc693a94aa3532ca4ea532f2c54a17f55584b0cb451aab4d5c429e9ead97e65ca62b331723c9625f85ea6e89a24bf328da1fe32d155a3e89d1b4bd1f4aa2c49311dc2af48ea745693b65428552b48ea76ab41) (k 8 19 0x5451928aacae2a48455e6d2226a2850a74295e6113346d23a8ab263d49968a7b4aa4464a5538516a644d1d2f92c845496229d420eeaf29c928f6b293e972854a12e999dc2752e50a6c92dcd195e8bfc54a522c2c33b48cee29536244a547632a72b6a1915cb88eadcaf25ec28cccc25ae62a2a92f4b13b8c3256e9154652d475cecb24a1e4fa4c94e14e8124c9f14e8e8a74750e14e874cca33d93ea913e42a244093e91125909221f552a50ea2a4611b4fa22ac5babf1220a79691692a9291484ea328da5c915122751b5424b4538da233333b9174514e4391e4b88b2429925b33a9899bb95d5e53397c5449822a82791845514e4792e909d4653bd953a0616153a909d55d494fa25c286af4fe2a9093a2bcf27725e6d528891f44ce8a4cd4dba94a9d07d1e64b215e915294bd73b24ad)))
(br 144
(br 96 (k 6 18 0x47ccb39ca993e13e228ba5ed144668a98adb9528ab6e15754b54d1d5ba56d6f595298e8aaa05291024f9529d8a94a73a9ca1a9242d458e9cf41) (br 100 (k 6 12 0x15d29a50ebadd4b454d1142dba3762b255044794eb516a224af12449d12328ee791366594e612d64a1731e5128cc968a2247d294a7575babd29aae9323e90a969152264a1a1224c242c957a81) (br 101 (k 7 13 0x9b919a29aabd2444665a3ea643eae46aa531d454195554664a30a5fd75aa5ea943c845a5daa5ea5a8e8b6504ca9d1152454e09f4ea9c7d6a88b5e9455550b52853b0a4da329d2ea57a94bd22eba25f454dcd5244a89aa9ba964add22ae7) (br 95 (k 6 13 0x24a5389242c44913548916a8aa4a53a94991ba4b55d4c94e3e9124887d5287d56a045292256a827709f5a9472964a5395ea9) (br 106 (br 115 (k 0 0 0x0) (br 83 (k 7 20 0x6f26e8fa4a4599d5757949555374af4b4dea08811f48b244527708b5492252944470aa86a9d1f44955e96a04ee45a5c45ad42bca93788e102772e4914b96b852ac488de57475144915e502375525aab4276968ff4ba75254097a274a5144ad2f4dd5791719) (k 6 10 0x2b40af929dd7256c7c4f95b1309da3a4e097b9b52c2c944bd063e15c9f25eb627e3bdccad4666e8f))) (k 6 12 0x2a4af15e8965d1e0afb9b2f1f44cee8c8a1a5c772dd372512d409252a51e1e52d9ba9c8c861546eacaaaa52a8b5d11b4da32b5))))))
(br 94 (br 115 (k 3 4 0x13154c60c6525) (br 140 (k 7 15 0x1168da149d192b528aaa96b81145564314e59216b652c5ba6289bd6d1fa6cb4272dd3154e47d176903fceaa71f65a8eb04314f226d5ecca3636898b14b1968c914ac54e845a5a8db756b5d0f2272dd2950ab493a2672d375825a92d494b5376bb7b2ba8d93a374d55adc428aacb74a5428daa6ad20be85294dd1b4c9ae81b6ba52912c53553a374d55a98367) (k 8 18 0x145a9da462d7465aba629834909fa3c816053746dbaa09aa2a2dd314a8d255d4fd8108946dba65956a910a6118a549b4548a9506a6ae9e68a25ca728a8da6e53ab2dd11e8994ed55ac94a4aa699aba0a548ca8e14f27710a6511d2958a9f9634f14e9b29e4d9843c9626d09bd1d1d6e8da9194aa91ba5094e4d8a76aad64b390d5594c5aea92608516a29faba852baa992cc4262c5ae899a3f69506a62b6c5a49511ec9756d394c4545ba19359ad8d098aa8acadd9c8adb24c5a085adba6a9fe64d469b5329a388a8a159262d2454e3e99ab6a3a6f3f92cb44fccb96a3a0df4527f2d6291b143a9a36aecb5bb11))) (k 8 18 0x1452a6579459688ea468751e36bf92b7473a8252b045b9ce474dd2746a9ceb5b889bac2c50615b92ecb26c52afce7ae8dd294e724a9696e73ad692609152dccb11e65b5443a6e5293e659ab254441f5968fb9d521f52d30488b749296e73a22a92c839d3635b14c12a53722252952bf16ea39cecb3188732c4dd1e659ced53042dd674dc8716c6539d8a32dba39ca53fdaa5f9829f3689bb14a523ad539c2234f2dd8a5291d6a9ce7d1ce6a9842ac6f2dd8a58942529ce6ac946a9ce5bab3410c21ce7d1853349596a091539d416084fc946139c44d258facaa3d05aaa93b8dd274ad0eed530432cd53ba6e2949d5b84eb14a5354fa18a3ed3cd54a4c21ba55b14d5928d5112c54ca7d0232cd50dd1e4b53056eb39aa4b90e73a7d173f))))))
(br 90
(br 115 (k 5 11 0x11721254ad14e9994658a165bb44b92f42e54e8f9268ab2468956c5) (br 109 (k 8 18 0xd46128e529da72932cea7a6f331269cc7c9d2e4214939489f2fc934ec5b97f1f5243746d176bb19a2849a92dd274ad466aa4a49ba268fa6693a4d494ee9ac50a888b4d0ad8397ea6a474562c448caf4a2ae6a7a6e26edd3058a999538f8cb88e2fc4c42a7289d3c60907371a25ba4e57c7c26f531856254d8a2ba616ad26bf94937276232d1ba6484fcdd3091aa9cb63e4b4bd4ec8425c8729a36ca57e64a2611b234fea9afcab2dc9f344c98f88fa6d3711aa98ce514ff46d294b88d5c57f54d3f9b91b4a62ebf44cb723e8996e4a4e211a4fafc9bb18b727d1f9bb45624fcbf2dc49d3e5b946dd48d8b2514610a49a23074949d92693c4d1f4f90715662c7d115b8934b52e47d725791f585075548c9478f88f95f53929cc24e0e4464b2909f23526b95f93924d2728c89926972bd9315) (k 8 16 0x22a96c85172668f93abd22e5eb2488a4a8f84ea868b8bb149292325e5ad1252629258aa16295119f911a490746d1f1265ba23150e6a742e4209a34a22285112b64ba9ebab6c94c55147d07b48d195894e48d8b2d6884653ba3936a72764dc7c445196e8a7c95196ac2c26f3f09f3e8e2dd126d59289b46d3b96ac57a2c50b14e2f51f5891f486168ab7552bf22a54aac23e2e909925e853a3e85c948ccb5214457eaf)))
(br 84
(br 104 (k 0 0 0x0) (br 96 (k 7 14 0x53a2edd42cb293f606aaa2a8613b45255658f8a72bcbf85c748fa260b999a5c9f6597e14ecb2bcab2fe4220c9b41ccb4cdb62e4136976594e5ba756f54e2f1511fa0a2a8b89d13b1524caf99855455855854e14e58a2a951946d1218a92a7d0654592653a74bd2956e14ab122e90c543e95a42a9d7f0d2929f8a79094f28caf50e2ee7) (br 106 (k 6 14 0x1154e9621dc9792823ca72c62b3153d554b5258b8b14cd1f29e1a1320ee8d20473a3a9c8aa741bd4e3fa4b0b1951f90b2cbd) (br 115 (k 0 0 0x0) (br 94 (k 5 10 0x51d1f23eb704491649a3e3e4e89b2256223ab15fb6d0b) (br 109 (k 5 9 0x454a522e4ca7449521455ba24add4495abf13a52adcb9) (k 8 20 0x8a8e932b145430a24a709922e8a9b5629b01dd1f4ca7407723c65b9a649f4e957218aa5a04c6faa3a228d2c49f4ec552d3fe2e92a9213322c6f469564fc541fe8d36ac458a1445d338aa7458ab2a72668f9eca39025392a9786828eb12267e90d148e86d255630d0b2c353290a7443549ac9ec6f1214e892a4347868de8d27c2c68e4493aff6e811ea78cb178a91f86a74275258b9ba8952b2c65926b907fb75622c61a265174353a2c54ab7)))))))
(br 81 (k 7 13 0x528df0d4851721a9093ebf21a1bd3a62a2e3157ea72acbd0bd4d89b3b90620445e2a4984b26d4f0d25a42e42bd5fabc2f53627c9715e4ba2a9b20c50652a3849c758a8ac1d82db090972a744d826ab9cd1) (br 78 (br 87 (k 8 19 0x32426d4b8bb1447d320aed0d4f3b89fa9e999dee228e1de17314cd5b53cda4ac542549f204b798c74594812555531662a8c452d13396c662e25aa0a3a8fa649fa828ea5ea1c5c45d2d5fd433b9368c8764092b331361438ab24a53b92aa786886a5a6a9029904bab68fb551d4092aa70c5a86772562a5f498b551d8590b8ca531790b2c4550d8f94f47d362b699a5a8ea1b1711286985410898a9334861a9953d1f6588f5eb6c27d8ae7) (k 8 18 0xff25c20d169f0db08b8aa970d484616e91f24cbd4b8db2f4868ee4da2cde0954ba970d13f434971d63e58c74c5a091f54d372970d4fcbd9985e9269b8badc23e4dd0d96adcff25db622d3e4351d456425eaac8ea1a8b97a2f533378a5c3556a7282a78818b9ba558a52f40fa528a6772f49522e1a2f5376dccc4a97a52c5c4f93342d7a5cd052e3f9fe0d23dc34752951522ac921a4fb741de1a4f98a4357aab53b2c1f48b456429fa2ee7)) (br 96 (br 115 (k 4 6 0x2328ea36bd23e8ac845ca3717) (br 109 (k 8 19 0x65a328dc35394c457c752d09f6ea5a5d58559445154652eaa8d554d5148bb7493cb44f9d55a52ca424c7d4cdba5297a22d330f44cd0a4aa8ac9ade618686e97a851965a294ea184bd2152744c7c555179489721585554a5292a6a537514b518690d295394c529a297a2148d10b0d12e3aaf65a45c55a2c7d8eac44cd19a29272668bb0b199684892a58adccb22ebf0fe24c675bd6545a829f8eb14589264b956579364ee266596732c4aa1b1f99a2f15) (k 8 17 0xef4f5044dcb98ea5a52a2b1712d12d94a6e5cc762e52d2425224a2aa76ea83212422acb127e3a7faf44f8fe7f95e58895092972951504b25cff2bd2a25cdd4297a52c644a90a5e94a536141dc8b4b93351d29295029b12a5890225d4a3ed854f0d1ba12a53b746d1f52d47429dbb7950642287158b8a99631508b8aa964ba5455095449626511525d2a329f42be966d8689b9561fc9386c7d7a4352145cbd528455363b906464ffa1a6f1762adc18a81234ad96856a04c58e852aa6812e62a14edd2b4a514e1ea2a21cab24cc2770ca429225895a2054a310a65395a3b11232c3d184ee450a553a2ea093c408815694a5912e455026328a529b61a214752b57918ca525a8a94b171b54190852a1a374a58a89b62862c76171710a5295a62a9d3ebf))) (br 109 (k 7 16 0x94a4e86b2423ebf23c9b569324aa4c4950d8fa943268a90a244891a235364281de4a99a2e44afc932554b1508b8621eb74558a9224294ab104cafdba5892a56ae4b725a4e59349e3e47d1221562bd091215629489110d5890a55a64b98a80c2dd1b4912ae2a42ac52a2c4992551d285122c54acb) (k 8 17 0x24c44c85172b426c7720c7fd0e2ec50498fedd8f87f8f32d62af48a8fe8fab68592e31494962dd474574dd4c65227daa27cb14757213e8eb144fb5489a1c544693e3686d6ad44234852c4a7205ab2d8b9395152da4812e6ea54491554e48b546ea94b9908a132422d178c83ca94c93b936a7045a2e910f4a72b2618aa8a1947fa365a2ad191950ab186b2c455aa6490b1ec2c5aa5cb2c29d967304d8b71524c89628c55295a818b83bc55170da8a91a5290ab11ba892ce8ba4c29596a71261b4855894e6326694a2a4986d2b5128186826d0b42a9c14d0b2545c14e4a6aa1a6112d928f28e9b43144d1846d2c64a14e8fc965a8ece43551d859398fc857abf0d52e62e4aa1a5ea42e7)))))))))
(br 138
(br 93
(br 115 (k 5 12 0x9b32ca91234ea52b313a6195694c844a4a5649870d05a9325f4cd5b1c58a5fa4a61996e3) (br 147 (k 6 14 0x222dd2d4a1464119478a1a7a5e4fd4d66549314452344c4ea7ac92d5199091f44db671a9c6e9425aa3254a4223f136da0271adc4e90a6294a326028c8a171a16af) (br 151 (k 8 17 0x375573bacea98c733267a12468b2649f2a417d3b44cb55391edb484e31b60dac936c9994e61b7430dba85232d511253a9629d4b4952e0dac950a945097247aae1a13a429ab0d4fcab85853c652d285c6af27e5496614e9ea94dd6d8911b4b307d494ee5493ecb0af55d1f538fa92b6ca791948d4b27d4ec113e49533548a74492229d82244892e46d64962dd14e92a461e46b4ec9f2cd214c8991dd2248d722651958b561a0cb8cae6aaa966ec349f0cb6e96aa92cc2d6aaa5cfe160c153a94c52d5c6bf) (k 8 16 0x52d5f24a378fa5a8e3a7c8c48cdd3561b3329e5a8c52d6aaa5abf0b092986b4a66dd187191ba4ecb61a889c614a5aa8edb4844652d99a9e48e4a15290c946f4cdbb0d38d7e266929870d06aa661abf21a8b186e32d52e1b625d578995725d5388a1add1b62761a71cb49d8c386c653e4b51944c6497e275ba2762289b6c6a93aa917e99a268cc840f64fa949d3563214a2e90b354853db487f4ccd52765a36cd591c354f1f13353ca92c4a130c86b05ba06d1d6a661c35923256a27ce3629192d54ab7))))
(br 87
(br 90 (br 113 (k 5 14 0x15729c5094e609726d98a4658696c9d3f1b6b72fc2fe5b1f12b4cd866297ee7) (br 109 (k 3 5 0x24c8ba4e8fa9c9d) (br 74 (k 6 12 0x11a49a3c9d2aa4650745d8a464fe45d62c3055c1d8a80adc95ab6a7966e72e4404b15b91ad70731348d839728d9cec1) (k 8 20 0x4bce725e73b149d09d598d51665d534dd27473a9a4ee64176ba1685d0d67a4ee146235c7620273d7449a2c9e35c6b9ceb3318c335ce72228597e6ba0e73acc8a202b32fcd747d0739cb22c4932228597e6ba0e73accdb2b18a5ca02145649ae5c9ab0141d0b39c2351e4d9ce48b14629ba73a75673f05cc042e6968cc1d67351864d9262530b41c5c9ba6097e9339d664bcc1374d739cbf5393b211aa4e8b739c8892580a0e969ceb3026ba4f48d37493276423745d4b66a46cc339cb70ba46d292e51a6e93a969ceb3228932784f497599874b2fc2e52959d54e73752d2c8bf24cc52742ce96aa9ba4ec04aa97ea593b0b39cc6314b124c17f0141d11a5847b1493649ba969ceb336c5c39d825c846a5e839ceb32dd8a2c49d24d194b5aa122c5285869f)))) (k 8 20 0xb326cbf244a31fce32e44095271ccc97a0f5d14671841a04e32a6666129e9fa3e83a2c83b0c1c4cb969931709338d7e4199638ccb2ad1624ccb8b88138d4ea51c653837c64792ac24e3296aa2488fe71a428d86a3a850e35f8e31c73329e3296b142dc44b0d162e55230d3e08a2c8c654ccd5d11aaea2c1dc8b4499659b0cb8c5c44952a8984459294b5358ba4c2e33330d172e8cab1166a786b7453cc329c93869c65b90d2360e9387f0b161a967325e25e7f4cca394a6aa2ae28c88d90c35ba9513e589221c72d4750a314ca1754d5294d4752ae7))
(br 84
(k 8 15 0x23ca312b4d6361cf4da296123ca98f658c6d0b6eafcab0234d7011d4a76b95659926b938c55a3646ce35fb6c7185bcec85446965348daa91b38cab968e32c5cec3095b5e2629cab47e0e619c6d510d99a9e8b90a5393a46849adc9b1168ba7ca31aea723e8ba66db126b308b45e1a8fa26cb6e9564845456186a16dd38c42a3e65a957e35cb753cc329ce32a206b51468ca5453a429c70d968a69f5552c246cab38cfa1f4ca1fd3342cb51d14e1494f4ccca53ca71fd3396a75cec1)
(br 81 (k 8 20 0xdb38c6b97e8d9566da1671895966559b70745ce32fcee4654b1190d38d0b1f88d0ef0744d0b268c32dce345cbf2dd5c17f3386a362fc7783a7e8bd94629a413e499b6dd8394e0b64993edd6b89f4184f96c6f49c691fd1a44d2741ca76490d918a75fcec0e336dae4fa34bf8680f67d6bc35ba62cb42ae420fa81294952751b8b837a74955993346513555c6e70c9376229694222250acc599ab3545d2123c4294a88a7c46a55ae22250acd4e558445354660e9f14296c5d860d74ecac49c8435d3a9f13b171ccab5b89294ed749c324c5889262535d9dc1db628483a1649a7d7e45dc62fcc930dceb5) (br 78 (k 8 17 0x1ce48a2c6d9c623eb72ace32cce79f88f92641b6ca72cce738e4e38ce799a36c525c46c6729d1f285ae71ae414296acc8f25dae4f92d47c9f5395671b5436d4e5596ec912d324b56b94e8396e7191738dce48d2f45ce32dc42a5f0739c71c7c39e42869b67186ecf5478b92f29d17a5dbc8b9c629cdb10b909b6b8ad51738eaf634b83263eb74bc48cc9869c6d715659c1c2556665b9c42d5d458db8b8e75aa5e7e2c4b90de8b92eb7232a5c1d0b10d45c956ba9cab16e55b8c16ae35396249956e722e859cecb1725596e71b6e6622d1f2d54f29c5b94e59c1d0b1665a8b55396ee316e8b93e45cb55994f4cc611f596e79384fb5c6b93eb32ace339e36c1) (br 75 (k 8 17 0xbf27cab2e49996e51e3e9792946d2f47d2d4d5718b8931571f838bf2cccb8585ba0ec35747d89b74999168b8d7538e327d2642ce36587193e53c64c98fa947190a2e4e34659632d2338e3e950ab9093e8d91b8b9c6e71264fc4467ed72acc32dce74f8931ae5597e5ba7e6a0d68da16bf22cb739ca78b841cd746d4549d926197f110fe5c94ea122e9339d660e73fa0e85962c32e4a735c3fa0253b252a0c949c1c8ba0e9396f116d8b729cbf2269291ae736dc6b5) (br 90 (br 141 (k 5 11 0x6a9c660c5d1913e6d92a8895658a0285b5c8ba1645d1f889b645dc6bf25630cab27d2a8b9c6e7) (br 147 (k 7 14 0x12b48447acc6086b60d0b0fe96a331f45d869f12a07e751850b2c47f4f8a159b5c4a8932032d1af112847f59a9c23d3ea9847a7e6a94a428b88f4aadc41e8a2330794992223296b972499662e47f53b6c53b8c599c6e7) (br 153 (k 4 10 0x1cc285ae499562ad6e539ce8b36ce3) (k 8 20 0x14255b5c6bb6c6bb0c8ba7683adce30c5959ae8ba4271b9c39d0723652478b36a95639c8d7185555f83a2ea5b0cab2cc2ccc33a956d714b45d2388a5a8fadce31c6e7458888d250accdb1cee31ae47d6e719ce8b1b8dd3554b27cdb2dc3a8ae55b5ce738c9491e558e746a7a7f21891956d72dc6eaaaa5c1cbf2471f39c9e2dc50acc5b91e9536c7391ae31868b91e598752adae23cab5b9ce71a2cb61ce83ca44b4f48d23cd52ace30c352cdb839c68f8c32adae7396e8b338559aa61a7c9538c47d6e6b9ce71a2ce73f)))) (k 7 18 0x5392a52b5cb716e599570722e71b9c5b896ac4a56b858972dd2ad3e5f9ce19655a2c5f9cf1730ce73f12a244ab29c65a942fcd752a148b96edb0932057e439864d9721023fafd568d14e5ba561a858ab235c61c6a72acb17386b9c6a730cb12ac5594ab741c38d2b55962e745ccc4f94e16e53b74c983a16718b373c9c4a9b6255665c94a29e99a2f0d38d7e465172acbf4f8c338dcf1b))))))))
(br 96
(br 147
(k 6 13 0x28aa0c2ce311f2f5075a9c67fa2f3528a98aba47cbd32e7a9591f186a727461c2e0e8ca2e2ec2d66b1f89b7491a1671a2f1d1c65db9c8e9ce42dc68991f4adff1b)
(br 150
(k 8 16 0xa32dd371379fc7caeaec8f97662c6c6291347d494d51794864aaaa4a6e55a573323e5055d5d9359991347e52ad2528d09756a8a32a468c8655591a9d053c4e5299a329584f14e5fa5e3eb590bfc314a38db9c4ea962fcd7051f0ab2aed3fa09862ed3fb5c7c56d2bb296d58eab334284f6cad2b2aa2d044f55bb2b2aaacccca2a2d6b431f45c29e9990a9d28eb16b88f962855f8b124e2e2fc9f22d94c9919d49179523e9b83288ab16b856a157f458d8619271f17e9baee6b0d1ce39e2e8e91f39c9d13925d6a4293a73c5cbd8da1ae3)
(br 153 (k 8 19 0x852954522c58b0ca34d5ae6d9565d91f10bb795258b5d17578c6919428ca2148a2c95365152408da3288a3750a52d1447d7649cd57f0d4a4e722ee32469abfc4e8a724c9daaa3e2f5232967a2e5299a8d72bd1f2dc46a32a5114a6a7a554746520e2366e16e95194bb648b5977414f6321765392654a94652357f652324a55d4650a4add4ae86bcbd3f4dd070595291abfb68d72dcbf8ed561a2ac2ad4e4ed4cb94ddce575774c4e74d62e14a4292abac354d2d45ab751d858e7475c61924685fd94ca2fd37428bb2feaa48cc9556ea16e97234af4ac348fad5ff21) (br 156 (k 6 12 0x1572bd1f4fc91c1d1738c47cbb5ecd51d08b53a268e9c68f9768cb9c15e9fca49d15e9fc7e0e5db743151d39e169a9ba899352edff1b) (br 159 (k 7 18 0x11d5250a4a88f9f48b45d4a192af35ca094abfa2c345153b8fa7b354c5133fc4d5ff2915ee32165a986a2a6ae71fe91883a6f4546d13554428aa2ee8a4aaab0d21a89a16bd0afd949586aea7d2171d1138f9ff3538e8226e3ac7d1b44cbb42ce3618aab75358b88bcf4e34d56a41cbb46dcf21) (br 141 (k 8 17 0x1212a427dae57af4c51ba5f95f1d04a94a3490b0b23225cc3649bb1f2caa294ab16b80eca93b9473258641c7c9b2cc4d68285962d7578a56148ea7a47c91a973d4654acab0a47e8b4f185428a92c4ada291f1f66a46d057f0d1656e98a2fcc58e8a8c2d1d0b148c9d52cf61a9ac5c35cbf98a3e8cb9c4d6325ea1a4ba3e8ea2e73b8c4d5ae8e9354651d73c4c2d47d45d8a5e91f0db44eba1dd7751cd795a2f2911794a3f3111794cd5baff) (br 93 (k 6 14 0x5154d8fb74618a0a32852954e28f41294a730d5e10a3e91f2bd4aa710a3c8da328fb415f8529871f5bc351d38c324dd8fa3b1311655a4614a42a9c89a775d13b4186bfce7) (br 87 (k 6 13 0x1263fc1ca74ed2f26a9e829ede4bd04c3869531f1731728a5584a9925fa9cc38696a8ec2c29e1a5a853c3652ff39ce3) (br 81 (k 5 11 0x10d3743f93e5f8931de0e8b90d515ff2939c14e931dcbd839372adce8bcf47397ee31265fa770b) (k 8 20 0x1cf071ff290dd324b56ba2e9795661c2ce31c6434a74f48fa2e97c2ce738f4a1fe89ca483cf50b38eba41d374bd1744cff4a414a89d7dae8ba5e5fc2ce3a58ff4353d42ce729ce311f83a4697a2e89a167f9c6739cc2fe1671d2f6e1fe86ca51f29c8ba3e97c2ce738c7f91f4be16719ce7310bd2aba739c68b25285a7a2d6ca1ae8bc2cff5e996719cf4bcf8839aea74bd2947d17296978c38fa2e5fa3b0b23f132525ea3eff38ce7c988b9fe89ca50b39c86a6b1f38f0e2267fca4e720f3d28e97a2e5fc2c2934186a6b1f38ef647d0d4657720e91c751744cff42ce738c83a5e8ba267fa52859c74bb78e325e32d0d2dce34d63e45ce74f97e7fe4c83a3a8ba269a9ce869c67fedc7fa0e73a7a30e1671d2ec697))))))))))
(br 115 (k 4 9 0xbf3245e8d63b9929b97f0d42ce3) (br 127 (k 7 15 0x8c94264abeb34c5232bc2b56691afd1322616a8f48cafb38c52d5235f99c30e325133f91c649bcaf18a6a89123d6abf5994a3393d52d139fd1c2d4894c47d4fc85275b652a4a05f8ca64a45324456ab320455a7d8a1664fafdaa870b95a93a5697a2f64a24ab32f4c9ad8db4782c5664fb54db294ad5f89297ad112556d2f4057a68b263e3252d89a5c19268acee6b38c947d1f27) (k 8 16 0x202b351c80a32326172759d5b21a85a6ce317a9684495a508ad96a32771564ba3c9b8691988a16719254654516a809c72d4f50d16a9d294869c65a9568cb54db0fe5a9c6c54fc7c28298d153d90a329b8d14de4a4de3a122db2a42c8da40912294c94895d505250ca6107fa89f5525754549454993419089ba5ea93265add1ba132853449124aa5908dd48d1f96b5448e5aa29379090a5c952ad86855c9fa63376dd1492a1b5d0db5698b2d4e462a7296a7cb30854cdba52a4aa913f59952b5808afd5c569ba4b58a4d52d27ca95a9a33725c9faa74721a6ec7e22315c6bf))))))))
  · exact (br 96
(br 133
(br 109 (k 7 18 0x52485314b518a5a9fa88cb5291fa9794659d14499a617e659136354cbc913331124fa9ed324d5232d2b5e89b518bf5a8972fcd35cd6725145638a4ccd1b5ce4b4352c5196a59a362ce4a28cb395c6463a366996693a571f) (br 159 (k 5 12 0x12751ab297cac514439264fb1656cb25651aac938222a35652f37a4655cad8eb325687cdd4b) (br 149 (k 7 14 0x2d49511618e8b99a4e16ac749afc12696a22c7ae8935490f282bf9397aa3123639472f0c749d7e51894b1e5eab15d51454cb45fab24aa5f6f49d8e99acc43862a4aa2a8c465293f6baa2a5449afc516d694cbd8e18e53d0cc5878a3254bf93b2c6390f3f52a2e8d624d7e43e5e2fe66d7) (k 8 16 0xcb2324ba8c5e5652257e8f9265195621e4f9af256585957e659ac8947da61aa891ab791366e4e81a4ea3089ad31a68da664ab5c54a4e4b925194953098abf59d24438535192a465662ccd62563e4bd2746d0f292a1a32a3292a7a868fd9c93d4d9624699a528fd2c8fa52950b3a4cbdaebd1675fae6256a61666593f6713647e923f52927cbc5162a30952939272a692bf049d9d7e5999652686a312d5ce5e51826cb44fa4c46c44cb5fd74598cb51d4e4a35b5d54d6729217a65c951b506bb9715d5f8d332e5e4d2aea9943a4a368fa4652676a0e0632c7))))
(br 105 (k 8 17 0x28d4b2fc92c3483a6f1741492a2e8db6c9293e31d52599076da2e49517a19172ce6e2544ad558d15c7f0d63fc3c4a8ca92b5e1b291fa25cab2a6ca554fd0d75495abf4bd05152db448a5a47174bd0d36e5221a9336c549b74b1745b98e59c152f2688ba1a59afc2b4a98b96e59c14db2b84162e5eab4b3308a9264912ac5eab4b3358bd36cb52ccea11b5b8b545a552f22f0513edb3fc7c0b21eb6c2cdb67f1b7711675345e72435176b8bd2148b2d4999b67f4f89993247db69f0c75493e51b5d1228ea3095599325b96aaa9332cd3f5323e83b1c465668fa0edb23e83c5ceb15) (br 101 (br 143 (k 7 15 0x4aaa6a4a1a5e8fea7282a4aa65eab4990e649afea927c8a9235997a559524f97f44672c71522cd8748d4b358c94ae0a27cb356abc4985ba98ab59c6c3d8d2272db2aa7ea5b2b436862994b07c334dd43a996727) (br 138 (k 7 12 0x23729253272972f0a34bcbf9d9274eea618f2f2fe4636cbf8dc94b9aab431274edb66384faf4b331ea6324a1a7d3935e7f1909149d7a5794b9fa2f370a314693aaf63634554f9454dd25b889faa82e97a9128c712643fa5422a759236daf0d) (k 8 16 0xa32ac3795659a4c429274aa9c638c749d1b27d6627d5e4bd4b27d575b27e8ba0e93a4a8d893958b313e87abcabadeac3f9565392549925516b7a110e5993e51842a7d5e4bc4c90a9f55e5c96a36465174951b20b23ae9254b7038d2a68da5e28caf2cc42a7c42aaecb8328a92de44f9264389149d1b27d6627d5e27c6755dbc574fd4a8aaaaa8a9290a2823d93e955152521e854984a925d4af2a73a92328c4394655a4cfe0c29514d4352ab2a8a411b62ae0ea1a6e869c486a6ea1de53a246d71f5554dd432ab251556b8fb2b4482ad1245214312ba9d95d3aa1ea2a5442c358b29))) (br 109 (br 98 (k 7 11 0xaaa3a7c9324a9721e4ba6c495ae8ca864d87726e5625295a4d1183a8c4992e23f3314c4ba4c93a6642a964bd0d3e31c8752d0f25d36bf2328f92711a5ac951947d3e47eaa47d2221d272fe56b320e8f8c70ce7f21c9d8be5621c971e8228421787b2baa851cacb223f3325c4bd0cb328d3eab) (br 138 (k 7 15 0x1735fd3324e232b9acc891f64a24b3f55d4b47d6c8da5a8cb5cbf1af5512535d124e4c9308d6232b32548923cea4ed0c31a9b326861fcc9598631cc935f842a5aa297b3352d176bc342ab27a18bfb18a9a99111fc478ee3e936bd5184fca4a3c942fe7248a531b49c1c4ed4b46d262f6c718e5fc9d1b2bd17a1855e5d73126bf998a3abcbd3249d2a49fa989cc6cab4cd272fd671f) (k 8 14 0x1c58f2cc3990a2fc894b95250c63556732525696a9a92c34879ae17e95ccca92bc534f8872bc7b2ad4635d1b12a4296b2b0614a90b0d0ce6b93f254986914657a24ea2372b2246b9670d11b49c1cff291665590a4ed111525592759ccd479595f2acb52a60e9d0af2ac8627cbd29ae627ea6398a92ac55952c752c5f91eaf46d261129c91e3babcb53a89f2bcab23cfe28649aac8f4e83ac6c93266b9952199567f17e3babc3f95e5fc9d671f))) (k 8 16 0x4a43ea1a99b1c94b149ca86324a94e57f15024d171f11693a9e5614e49cae924ad8a22ca34f952244c904cb14935f894a66c5518495414451a4eb160a3151f24b4348ca397cad8e1172b2a428d2f4165664b1d6eab0519272947cc595a2e17e82c9492d0cb3a8615e8892694a8d2762a672b1293153351956244c95fc1d1f63c6c254a34891f3a8a76489162a5228d874bcab04f186ba3994760c472ae4e255054bedec51054bd8b5b2b282a5f1f0756299329958954ac95a7e92c14434de4ba8e664ad1f23f0528d2f326364ac9cc6c30ccc9713f2908d146468e6479ec8712e934882535d1cd8e28e4f2b25c9612b274cc974fb1418e934899299a37155facc2569394a5a152a1cb62a47d2928c5189b978975fccc63a6651c8d663148297eb329288a8e36d7)))))
(br 105
(br 133
(br 109 (k 6 12 0x25a24e8525e4a9ea3ea51015094ab312d4f51f23e9392f2f5faa44792524c4bcbd7e59a2251af41fccf598935fad4c7) (br 104 (k 6 12 0x23e6592a9f19649a84ab2a43168f4f88749906b5080b2c775596ac724a8d99632c48a3c8324d4a3f52547c8124d014f96abf0792fc83aa87f4fa8e80acc4a93e65a5e35966ad) (br 99 (k 6 11 0x13f3d43d554051927aa3a3280acc599525aa028cb5c21e6b9ac4f88e8992aaa0d649c96921ac93615499ea02bf13e80a8e2fd2fa4901c296f604a9bd854d9ee24f6a71f) (br 94 (br 169 (k 5 8 0x51d452548da22295451049556cf4464959b93749d9621c97a7a8c4f88f9b9af4b) (k 8 16 0x4f4bf17ea7a8c23e4a8889b9af5d658951d47f5687f51a7c4791f55d5a889466aa2c5fd5a28cd523e8e2b5ae35602b325e51d4f5164a5163280880ace7a266a2a6ebf25493cf4a39ae4fa1f2f1af4ba4e8c53d459292f52e6e8085164a8ca6e80afc9552c8ca6e4f9672fa4e649eaa29da96a78d743e6e8098b8c827a1f2f14a35cd6808c249afc9ba8c95a4e3c4467a929259690f6368a26f791ac7d27b8b22256b5c8093e6bacebb851759bae6b6ac24beb6a5a9e1264b66ebf28c9552e926dd8b297498c9494a52d80a3f7b13751488cbe4a96a9617eabc94a32554ba49498c92d8088f52c958fdc497a76b6a6e52d575a67a4053d96892aa54b5be8a4ec87a8aa3cdc9bd6c9da8a9bd2497d3c88963519576354556cf442aca4a9ab0116656c66bb67)) (k 8 17 0x27c10a2d9963b9653489e6b35e4a1ad7b5163e9b91b32e02bf33c4567a46545518a35493b2852a49c9728c5f92aaaa8aad12ad524eb7a9421d0135cd667aa69228c8ca5419ebf92a6e8ca0349cc8a96646ba54bfa8c24f8d66d5a80aaa6bd271e254a312a6a94a54d270a5bc7319ea9456f629ea325428d5ac08cf4055349b89812a56f4552711fb78cf548ad4055593d26ce17ead17e912769506932cd667aa465a96bab3)))))
(br 103
(br 134 (k 3 5 0xa543d01354a9) (k 8 20 0x43ccd925b2905a0aeebf2acaf0a340a0a47cad4055224a3294a6aafc8da6e91a1c5cc8b93952a324705a489ba8c52afd05cc87921d9928d0517e9390e49d4682d271e48d3b2768aa6ea7a8c6aafd05c28a34151921d37bd89ba9e88a8ca09aabf416e2414aba5a56e6ea7a8e56e4e8fd4c51aa73bb38af444a4b5428d2225a02a9146adaeacc52c8b5094a4f5521dd5a4f5375a89e9e56612ead2cc9b05bced3291a9645926b5166a516e56a0ea9166358fa83c6d7e53d1f4660b172ce8ca021fb3d416b6122b346501a78509225aacd062a53d4163e4f4a383b1c24ea12a5662cd560853b966a12a49b57822d9448d048d11f8da4a47e0ea92cd7e46488c7c45d062a57e3ec1d6adb))
(br 128
(br 90 (k 6 10 0x4f52d12a9e97ec72cc839538d95a466e2d102fc7b4a52ec62de6e4393e237672a6b4d2d592373d3fc5c27cb331cd14b50e5c4f2142bd35d4675) (br 86 (k 6 13 0x955145f94947d2ab304faeabf42a7a6143493f754f52a4e50f46c254619ca6e99a1e8fd35196aaf4167455f89ca8b6b18d294a859d1459a567b170a6dd53d0ff454a89532cbad1) (k 8 18 0x9e9461551b4ed0d24c754a93eb711b47ccb5bb1cdb2ac16e959e88b8e25b9973d3f8b73b936b329242932518a2d260e41e2e868439eca312699638a32655611283afd5e1164c88a524c244a544a9f4518ae49a156e0d630afd3d28d9611b1516e5514635a5566a915232c9f57956245665b8112a925cf63493eb72fd2a2a49f2ad1ad125a9e84254d0a3288a2a685348a34f91a27a96d84ae87a96ce49491f4a69a868bf36e5a8519683996ca0615b94642d4cb294d1d6ea869a48d27d2a2349f286bda7655adc9ea72cb14b9ca4e9da668caba9ec6c57d471476556672ae9532367b078aaf4232a68fea324c9b408c211f63a92af27c9b28c30acc52d0e5196e49a92bf272bd1b52a0c24faf50a1b46113ebd26ca34484a8615193ebd468b58c64793e4d927518a386af52215ec728d5312a1e4d630acd32d5)))
(br 138
(br 58
(k 7 16 0x4e5370b69f26c272b76893e10eb78ba1aa10fe3e89f4351750936cb142c713313d408f250d1c309426dce49f5e912a309f434c750abc5194735d022f46d1e4d145d0d50acc5990a27cb32843c94241cb34dcfe4fa8d7a8d17a272bd308da2e8e2951172855d599556396e6da6414234af68e46e72aa9024593e272874bc9c93ea3cf5a221d8e2cc9b1029f6d84f9af3d36e2eb5)
(br 68 (k 6 14 0x6a90aa92849509bdfebabd1524a85e8aa82a7d9650932518d154d175b9576311e4a885345524c94251833af49f579561c58f471424cd545757a2a62e86942d7) (br 53 (k 6 9 0x2f4bf1422ad1a4c93317e5b31ca349ce5550695e8695091a4c865aa4992aab72fcaf49a0c31d26d7) (br 48 (k 4 9 0x9e965799caf44a8b2d126441aa4d7) (br 43 (k 6 11 0x54c975e98e6d89768ce419d0e19e6e38d1c2056a4c91b5515250b5c3e9022bcb74289f31c43b45174354213ebd31caf469327f) (br 38 (k 6 12 0x790f2bd344852049ea5e86946a11426395e42a349905e9a31b1b63f155059c8d131cbfa386daa447ad481285054faaa285ae93) (br 33 (k 6 11 0xc72fc5b996a18cb3fa7c12493a3a0c638cb23d526a8795e9a21e4691c4851a295234993fce427d6a4c91b5517a51926d7) (br 28 (k 5 12 0x9f28c8f0d13eaf48117a851a2952641a25e9ab1b25d059c8bd3568e2d6aa2d4954f9ae93) (k 8 18 0x1962f62e639b668ce44e4db2da8e25cbfb18d5438e283117b188f22cdb26d5b2d8a32fcb52be6e38a7c5e942d72666385996f1731cdb1424ab44a9a7a3d15383a3e4d9964b9c8bd285411a46f24cd523436d6a65946994195b36d4b23e82b2d3e2f4a32d5ae7f22e24da25f8b517e639969322e6d99e7232c659fd3e16a7f6b81c428b5348853890228d4254ca34a8db4c84454d3d28c4b9c8389ec69355062a4951c4a14f9ae13e1264b9f49f5e9e4691c481069204a35ea144388f204f251a1aa12a651a54993f86c24da26397e0b33fc6c49d1c3f97e554148b9b66899e722fc51d1c7f1524cd75054f8935750d6b89431cbfa3aaa36cbd3444b9c85f98e65ce4b228cdb31cbf12aaad75474153e6b8d131cb1ae2835546d8695e9a33920e8f9964b0ab31cb332e725912aa3aba82a7c50b5cfe2f)))))))))
(br 143
(br 63
(k 7 15 0x45996954bd051055592f416f620b7b8b92f86ccc13227b2d5bb789ea5a97aae1baf6cb56ce632d054292f5309cd2566b396a35d47606a627b535e93963c6c969474dc9ca8e9b9519793f7126e9eaaaa393f536889ea5abda4817d5a4f672419aeb727c5eabc3dad62e58cd786d2c2acaf27d6a4e442d1d7a5bd66db)
(br 58 (k 5 12 0x12a369330546c4a9326a94a86adcdb1aa52b1c5295e4faf48292a688955eab46dad4b3) (br 53 (k 7 14 0xa18b84bab5a286adca52ac8ba1aaf36c354cb285525796ec715143525529064c9ae5b95abf0a9d34aeb18ad4451b2148f4694b6a9539baf46385ea2eaf0f66a8e2c716f52d275292e6a952bf488bf2deaa126bf25c992844dd7a4cabcab31e8e10aa9265ae2a6a592a2a745294959e847d4ecebd222bfc5d5a89) (br 48 (k 6 14 0x5292a6a97a4b8cb2f55e55a4455d54b720cd70955e8af25e2ead0693548d2f52a2f4af294f2244d78288ba1aa5254bd12c9920cb735c22d3b8bab57e132bf2a4bd20db693) (br 43 (k 6 10 0x41d194a54b22e516a66ba933d09f68a2e86afc5796e54c142bd0a3391e38b6c414974f8b7aa8972a499284af31e8e6b8910babd054de58f8297e5ec5d5a89) (br 38 (k 6 15 0x489325788554afc4f9aabd2aab717a82932d710510abf2a62e3557aad1a20b55695e4c97a52c5c9cb1cd14357e28b170f4d71af535267a2fcaf2f5b62b60a93) (br 33 (k 6 12 0x6da7c6da0b533541e5224fa8e236726bd941b74db28b78d13eaa906a388d046726bd44aaa8e9c9af3d0d12f4dbb39ae8ba1b290bd488b72aaad956972053e29abda39ae12aa9af55a89) (br 28 (k 7 12 0x7d3448f1c4770d188a1a26496b48eebf0d7a98ee9515535cf62545b32d3ea0cf46ac1463956579525eb6c528ab2bd222dcabaa8aba38af31c8116e6395e54ab655a5d3e2a4996b84aaf45e9963dc5d5a89) (k 8 15 0x1b753444a595551d1935ea66d895414dba4947272a39c49d96d378bcf4638cb52e2e869b72915225d7a4c942528bf2366aaf52217e6aa46aa17ead91655a5c45cdb5f96e55c153e49c9925ca928423d7aaf2acc7a3842aa4a1265ae18d8123c911aa4294aa992abd0afa5a762fd162156f2a5965ec5d5a8913e2a68e445c1236726b8a3a726bd344696d37d08732a539c696f2a539bc95a434db9484dd969dc5cdb1af53197499e84155e38a44b735c939525598e578b72660a9f0951757a17b4b2156f2a62ead44894b489f19d4735c46ce4ad1291736e5228f4b4eca3a326bd4cdb296b1a768dd9c5f9b7499e8914151b55463d1cd71565797a45d2754cdb82a7c2953d54c5d2557a13f4b1aaa98bab5122f)))))))))
(br 148 (br 63 (k 5 11 0x5ea975d27cb3344db45c8da5e8bcf48bcdc4fb1a879af0d) (br 58 (k 5 9 0x6890ab72948d2b4bd2d4868a5689b64692a51cd75e95a89) (k 8 20 0x15b43cd722ead1a26da2e63d1c35e0eaeaf60c73daca4f91a952fc8768842d74d127d7a50d0715535d47a5ae68dcf62e17f072f5b635e1a9310f35e1a2fd3752d0d36e2f330bf31cab2dd4a598895e8d71a29bce55226f175a8d12cd5a432668788bd0c8f284bda3aaa6b91728d5a11b35e7ac73448394546e7b1717e5eb6d0d499345296aaaa0e4bda2599432cd076d89ed6ccb164b335d550d78da4e97a47074deba36c6b94514d47a1cf4b3287378b8d78695c2accb2dca35e96611a44c94955489323c5e9568b87b3943d4a27b172ccd15698491a666d8a3a731b1a34b9e939555472b57ba18db5764a17b172ce6e24d0f35e1a6b))) (k 6 12 0x8d594d51375b95ea927c8db4492a7ac71ae9bdec8395728d0592a1e88a5a27b078dd4ca19ae4f51b0e34b838b75ee6f1736c5f8d7a59b70d)))))))
(br 99
(br 133
(br 81 (k 8 17 0x12746d2f10f4064e54947aeadb492aa4f9274bd7f80a324bd3d92b2c44936326a9a1f255268a21e91c95499792a4bd932cccb25ebf2545fe1d5f9e86117f151cc9b2ce33670ea359815748ca8294a5d155394a4f5525585e94e55d748c957812029eaa5156593d25d2346566125ae92e54c3d930a6c95414b52faeb43635b4b1a364b953494cd3d5fd0c92ae255a321dd2f14a6494362afc62a86ab246b31434967649702494fdb29253f69249825a87255e9516a95517b672ce226114a629115e96614a6498aa1afcb3278aeba0ee29d749b1ac87b0eaf8d691af462912498be35aac0aac52846b2ba9c65a5a50b5e91acc2cd0259f12314b3aee944f686b59712ae224f64a7ee04e6284cb2f4a295697c9425e572fe4a5528a48e5ea51fa9eaca9528aa4a8659b55522cca0a7a9524a7eaae4f2b) (br 76 (k 8 16 0x930f29b25c32c315c4f20cb12ce66149d154a8aea2a9549849d751549c976da9c8b1264592e6b87351d1b45536b52464b98707326e5f9b5cc93c8c97a7e970a531445ae8da93836d76e64bcf4f22026bc8c97439874051f46495a668ca3693a2b7322b234aacc47d4e0f2a51b5260b649a95362946d65916115575224bb15663153e49c975aafc529fa25f2b5ed71454959973f2e86d2d52a2448b1b57eab12f3f656a192f2fe4a254bf292a0cada13088d2cc951ae931367f33e7a3553a47d2d24c5fb2e0250e2aa9) (br 106 (k 6 13 0x12e9d2d44993659aa459895a4f7366d871275f43ecebaa1c43d599585ecae2225e32952ba938ce25b5d49d155392e4d8a5599154052725d6abf1235390e4cd36326399532b405672f) (br 126 (k 7 13 0x4fc931ae9facd5312f36d53398bf598a92d53d2ccbf49a472b0ab2fcb3516564f65a91d5454cb32fd2f95d24948598c36f302730cb4449354d4a64d743294a4f52a5aaa657430a4aae774ec93529276893b36c932cc4f9ed524ed2d648db1565d19d4227c2ce5687a94d11b6a165c944f454cbe5612e7324cb3a48b3a9acf1f) (br 101 (k 8 17 0x1b61be7a8a92aa913d405529b3149d12630eb9a1e54a4db624e7a2a65ea521e2552f2a41bd2aa51ec4aaf4e61cc5b2569fe1c63a990f15d97a7e73456860331ae7a4a9cc911a24a98436ebe37a1e4aaa51549a46a710f318a617b5d454a943d26a9a7c15f1bce649a472b27b5517a3cc054a4d93e4ea1c256b249c93d753f24aa1cae7a2529f9ccb7aba9fa2b4348e5eab08ab45225393649d3e24d2a2ba7916c2b2026115d49a4629a4527528449366348d52bf1731bcab9e8812a4c528448942a59782ad23488f2a52850e0c51b52738a232b47d234652ab3) (k 8 19 0x1495997ea18b649a3f011d416a935fa863ad8cc943cd7064cf5666b97eaa896abf6736d5d54cafaa69faab3da1a924a52f2a6a4cf63e57427966998db3093d21cdb39a4e7b2ba59cbe5615649a1c4892e5aafc5cd2d59cbc4e94e5097adb158db17f3d47ca1a5f2b16a5f893dcc6f2fd662fdb64f4bf559ec6a35c3590e47d2ab32fc9ead4d78c95597e35d4e43d6a7b1f8ab2d48b142871e4db2fc47e8695aa639a6614a6896475324d7599ec9235ca72fca9a7f435243883dcf4dbc0a4f2b12e93c7ca61aeab2fca50752456a6899222d4a245567b2e85a89b3d9cc39e945fa3f6f17e3dd74a1c54cf11))))))
(br 101
(br 138 (k 8 18 0x18b24a9cd9cb3c7d4f2aa808a0ab3274beba35d39b39578b9235567f43414272331ec93cd9565fdecaaa9e8ca4a24e91a5f0135e8773202aaa72c1a7eb7a3e4bc9528e4682dacaaa828c9435153991d6c49d57418a2c0519496e628c9555539416475325e938c9a4aab2bcbf2f4a9a19875cc54a0ea6db14220d3a339234b5250f7551678d5fd2228d4354d8d414c3dfd3e2745f9463f2325f9ad059ccec48c5e9529328282a4675276724e6fe5951748c97a7e5fd0602142ab354a92f5af1b) (br 128 (k 7 15 0x4fd1747d2f2524a62e96a1e4f4a393a3e5d5652c28ca7b6f1128cab668a7b2797d0c97a3e8ba4f53149629aa5f82a9cc6a984a92c35d4e68a2a55d152aed0529868a32fe5a50e7b2b09320cb354ca30b236a9268d14a2d94754f6724e4bf4f529ae8a29945517e97aeab2a7aa55493d54e4f1b0aca5ac527293a950e14f7559d8351886a94528ab555f89c98b2d2ce9faa65491b9cd365f23) (br 98 (br 147 (k 6 10 0x50d231424e946aaa0c91a444352a585259e8a1aaca76d8b0d05114953d8293d29cab51caca194620c5328d569f2870f) (br 57 (k 7 14 0x14128a4ac9135e7aa1a7f2509fcf54995a869dc450f14395a7e9ec6492a32a193f9ecb45757b95aa2a2aae87a829f955a1ca4252a89644b0b3b7b0e839586f20d222aca329dae1c61e2332b0ccd72ad0fdb84ad0faea8b2954441a1f5b54c51b6f4b2f0aa25b262aca76b92b338ea489062ac7e4ae0b1f) (k 8 18 0x2ad2659cad5350ca9a0b2314556d3d9594157e368ba1e43e5e45d0f969535055b918a09c50d4f561496522b68dcbc5e94edb24b0515392a8a96e84495b64aa0b9715397ace82e34aaa5b8320b7925a9190592dbc46e5696a5e8c8d792cf42550649a4a91ca47a312711124ad841ea5ad512b43d4b250e24f4f2a889251a643221ea513495a5a87e05554a497a529e9b6828f4575d119496b648d4e48f5649549d08d5c6925cbb0646555526f220b25506a2495559e9434ed2b54c6ad565e95e8312595a76b325eaaace82c8ede27b2b4652548c92a476fc98e2a232b099959af1f4970261))) (br 148 (k 8 14 0x7912492af45e8d44515493a73550555ed146ba724fa1e9187949ca715542950454bcc224b44284892e9064f92f27e4a0ba2a93e3ea248ab2822acb2b14f3935d0f4aaa45985914d2328d121ed414bcea2469526e724bd0d878a34f8db4f52b554339ec3dc3c755045f9529f49a947eaba9c8d74ac71444afa473927c9ca227ea1b0f4a8959ae9ca1e951a859672a6a56aa51488a9b552a8aaa5ab29a24f6ba8dce4fd3a90f27d4a9d) (k 8 17 0xab2396650cad4f0ab29657434ec35e566da87174bd19143286566ba5e20cab50e731b095aae86529465b8832ad67272569da5e4fa5a27ca593aa433af62acd73993d9c855cf5522acaf106339ae4faa42bd0659c9c91a866da37394e85f8ce3ea94b32aca6966a91261b6ab2ccaf418af2a4ce294b348a722a48b6ba74c21b68314c9ed0d532ccd716322d7b2ce76a1aa68da4cd616e9d264a12449f294af2f4ea0bd41cac55a4c55accafa37532a6db061b790554a73233f8558eb6f2a5270d7308ab35ce650d5393952811064f89f5597e3549f54954a19ae59ec6a99ac54a4f1b44c7c1532f2732745e864654345ea613f63223559d8a335d4324f632744fcdec3956b395895956afd8c5b2cc5592b5fa7a58e5f432725492b93926db163afd4c1d6de9cc8e3ea7)))))
(br 109
(br 81
(k 7 17 0x1529ce1d639da7e93a9c53a7254ccd1b0c255abe15a6639a7293862af506548be2a48cc9d4e1cd392a5372b2be4b9272aaa0a329d9bc1f22a257251bd53731124da329757d4e55858d8a80af4a905393a9d0743222509264445b24c9d2854e24a9354b5c17b01224a9274ae14cd72a5264fd435ed8322a8ca4b7318a80d8c8a98a80d4c9c95293cad4e284934459f07)
(br 126 (k 6 16 0x1394bd2d44527093a2292a5ab7cf686b9888cf6c64997358d6514c939588314c7b24eb6a8a9c29ec6b98a6142a52544ead5251d489a18e65945a9527b2ca5aa8b4127d272911b8394ecf) (br 131 (br 61 (k 5 11 0x18c831264b94eb5324c526c53a7c24d1162992bf12547d263ba948f91f50d26a9) (br 56 (k 5 9 0x24c18b3b22ca1a18a11a48d49aac3f8954e98a67ad424d4a6496abf) (br 46 (k 5 9 0x58e823491a9318c83083b19cc978a129e8249839e3d633491a99) (br 41 (k 4 7 0x27297d0d2b1cc46e86b98e6a98a11a52699) (br 36 (k 5 11 0x47cc609b8a8c24333d0cb1dcc318cc495325f96a50a0c295327314b53) (k 7 20 0x46c95a4c94aeaa6a2292a328baae9fa5e8dd8caeade54a2b732766315da695d8891b465419cd0c958bf27ec67323e4593619eb529cab2a4692850623e8dd0d8358cc62aca93986323e95ac64e8ea6949526990d62549d418c64d88d15c69499633988326c41ac6631cc1d4d292a4d323512b46d2624d1b1dcc6398ac2bea726c8ba1847ca1a0a5f434cae6264e613aa68845749aa63f)))))) (k 8 18 0x9352afc20d26a917eaf27a93a2a8ca3e2668f9ed3b15e50a34b1a7e4a2fc9b24ad7ab91f13f25a68a71d4a9a4c9d1333d8af2851a4fc96860c680ab618e8e95a3e6b9374354c18d7e6ba3f3312d47e86b9a665305b284a7a9993a193b55ec6831ae8f9ce5e23e7716a50952831121ed26bf1425a952d78da646493a309163149d33d6a26d5e5f853d4c53a3495a3f2f0e69f4c8cf13e97aac4dabcbf0d29795d4fa64a616ac50d25a50f4b65e2851a992e89d26c9f2bcbf13347c5d1d65e228734693e9933895a744ab1446d339ea4a49d3995ad45396abf17e5aabcf711))))
(br 141
(br 85 (k 7 15 0x8fa032f1414ed119e90133eea17e695dca1a37064960a1ae59cf65f5d08f99e1895e914e50135cf649c67ce44ea4451d1cd7468c5416824f50147e5f491fa47ca4a4e8fd05474467a2bac524d7e47c93b1493828b32a53928e5f2b2caa3aee51d1a23546a08c535e0a4ae5f3f) (br 89 (k 8 19 0x1368cc051f3f447ee646494a3f732e694e6d0e4e5494ef0e3788e4052591d9cb98614e5272a4324d7b9906379ac62904235064f23ea6a229ca329521cf64acc935dfa1d462a2a8314301233393256e2055d2a462a546299e874ccf480a2a2bc7e93349286b6a390153e664e4978fcbc1226b9533d4653a14254cad47324916792b49c93a454725d8a4e5615c54735d5b53e2a244a993db3c55271ae64ae25ba5e3f051aa2449b354d611a350913dabaa52d4fd14a34a6495aba8aa02d54986ad1c93cad0162afc2873d4e9474ad8a51caf6ac6b4cca18093d405194ad9ea3) (br 73 (k 6 11 0xdeaf92e29c1d6753c4b8a93165677035c06724ba2abf115b39474049da0c54a2a9ddce7a18b2b56e0a59cc52d4612f4a55fa6d1f) (br 69 (k 4 10 0x88d0d2b41c838a14dabc28546bd35cb52fd1f) (br 65 (k 5 11 0x579d4893149d1fc1aabd2bca115e758091250c3dafcd72ba93cad8a1ad074ea8d1f) (k 8 20 0x9ea768397f332b69999e4ecbf2f487230bd2bca180849e566b95c1c54958d7ea1838a4ebf959af474cd8a2bc7709925d435fa0e5b90e1b4490735d3a67a8c28d7a2f8ee6b96a5f94c4be464f4bfa18bf35ca7a865f9ae571af4733d465b12518b3d59cd7266c1ace9ed0d360972ba6667a8e0e6347c2de663193d59cbfa182f46f30a72939532b0ee5e95f0718a809112bc9637afcd7519ac50cc5998afad8fe6791525ca929295ccccf51a3e7b))))))
(br 145 (k 8 15 0x255051052fdaa5ae5e314a71fe4a7b082a9e3e4e99efd2dc41672a190197a4a4b56e2731f7ecac354fd2dd2a2727b494fd2de0a5fcec3562a6794594a662754129c53b14cf25a97c065640529455333da8c2652a43a0a5f825673014a4a197f154cd468b2560fd5d41672a6845b553bab90521e4a35525116bf21e862731f33dfa2550521d6e22c2a5392f6526792d80cac95a0e3ba333b51a4c6aa4aa18c5978931fd333d887255053256e7e9013150522a80a5383202628af8aa9c9695e50b3c35ee6a7a0e82ccd469b12a5fa0a518a317e4cd47073f51a1eca3416ee0c55fc1cfd2dc87414d23f47ea1ca31467eafe8222b2564c8fd44a1382cab5693adc95a1aaec1cfd10799a8e5eab) (br 149 (br 81 (k 7 14 0x33c494836055e3ba928898419f294f501cd901c38cf4150699ce4c18de998259bc7b539cc5399ea904b378b62bd114aa332715d58d331cd2762afc2732949d47273334e8889845f8ee83c9c4f96341666736292f8088341d116785fa3526ab) (br 77 (k 6 10 0x25462c152f25e929016a9297ee1c4fd87aeade548e699dcc62a02bf13a8098a538c5598bf5ed055048d4988710e9797f93415061c4c92cce620454dcd4741666ab) (br 73 (k 6 13 0x1431436ac940f7554b5059c87bae9aa4cc4423e7b9e97e1ee52fd07b13cdec3861b994c828a918533418874170e274a9186e6b71fa8393241c99444bf414d20ce7141d1aab) (k 8 20 0x1ae48a241ee229291f5b92f16d5983b14266c6a720f0104323e2654f6364e7a3149e8d6a7398404a79e992735ef060beb74388ca8227dbd5d2a65e132c551d1f29d7f4327254a4e5e85e90ca733f262bc692f6860a13890e64dbc8099253d0c2194f931325be1ce612a82c452f4948f8fe67adc2853a53bf4bdb1a0c9ca2241c9911a4fa73115067a1c4c958d7e2731182ccc2449521c7e255052673d3d89521e864e65e0f69521d2f2989288f9ec4b979e43164a9cc148898a9521d322944ac0450932cf132c50ea3b8fe9d5b8ab0a913c799ea5e4aaa29d1392a53b29039ac73d1ac953d856bfa861f89229aa294a9dfa13262abca92348f8af446b2950a98f98a67c145758a80cbc378ea80a1daa12f4c895265aac51acfd5faccb78c250d01379065f9434cc7320253a828ca548714f052fd568b)))) (k 6 10 0x13f45d3d5243c92a0f24bb14935f92582a64a9af69f91f4a8d126d3b978c55fa0ad504ca0cab9e901325399789e137734aa0ab717335ed69d9164d96b4ed2e4057ea3)))))))
(br 87
(br 109
(br 94 (k 6 13 0x8a4399c754ad0f3249fa3e50e5ea5a1e8f23e6490e4b97e3b82bd0d7318c7f24c732fcb347c6c47c444d8ee478fe9589512a792d485538a724526a3) (br 95 (k 7 16 0x2cc9784aace369923ccb0631ec9b0cf2621c912d9162d4a64a6f65742314e960f6fd07b254911e54a54a64859989932f064954b32ee6a7048d0c86404528d24391b0f39a244893b49656878a52660293) (k 8 16 0x8f3f511092a34912a56626c911ac853448fa194313247ace3e2862984725d66504c699143218a631ae659bf416c9759a968f1225088ad751aa353851cac4794f431faa691e8a9330d11f1f4e8b323c53a8c5991f1b80b2442a3629dfab51253f511ad93318c9328d1146e565cc99aa67729e3e46c889fb9b146a9e1c45c878d9467edcc332667eafe8d91d66cf23692a7697a561452450553a3f4b1bcab0ab9387b224851bd4e43a18cf4542d9124a90133d4a3790e572568da874114f2f27d4614d9b61d7357cafb0eaaa56a593e472724893e3350c0cd9e8aa8ea629c93aae2de1c330ee5383e43dcc4a9bd66cb)))
(br 101 (br 89 (k 8 18 0x1375cc5cd4e8ba6f432ee8ba6f532ce97c8c91a2f3b0dea988741ae603fd9d0e8b254ac96d054be4629d77a188b9ddbc2e76735ecdae7175de569d853cad534ee7f9313f4dcb6519370fe47d2343a2f6f95a778713b37b0e2da6f7b10618c5bb99519b89520d871fa48916472f7379d84709d1f21c4790e41ad7734de8628cfd91c9c9ba3e21c954bc678fea39193748cad9dd5c4c8de678cfab86f11c8348d0e48e4e19f3d4062f1b) (br 81 (k 6 10 0x284244992742fd0764c5443c04da15ca728294c8c94a0293cad533bc340af2b529564ca2a9528686aa62ba35c367618b8327a4f7068295aa99fe569f) (br 145 (k 7 13 0x1012521ad058fa8647e322a55580a6f17101495533f105548872fd054591f4ab0e2a50525295a58959fcac49c379dca922c87a56b210ece24e159175960d674382a593153870147e5e294a75f84bc42aca7f5d27e6ba5c34aaa1a10e3d9566ab1a91273575162a122615fd5311256a0b4b20a44d5e3e52d5920a52b559e1ee52d1) (br 161 (k 8 16 0xa2d2c6f2fcab26e5588b2a49553ca4416965594b53a371f272c694f151695ed45a58de879570112b2450f4a90f2153ec502391f3d4e9174352b8f9174f52953882ce62a12729e969e9ae0212a42a7d8a4310f4e86343d4e43c8757e026284c47d15314a72ba8d96cb391745a58de5597e8786f26c712148f22c828d65f9ecab2188c2fd4e4365221b4b5bd1b8f89d634a78a8915ed455cc6f43cab808954f49f62893901aba1ed11aa9793f3f13e47d6e64c5c22cd62792a5fc34863312a49d4b5a54e448fd29caaa265245d0d10e8b94f2b0d68dce63e0a568916871e53d2a52f80868c057f555398a81b65687a558a7309d45501316de4a5010dc4721cc5ad89498ab713e8da1c6724e87c5cd610f2b434abc5e3e83) (k 8 14 0x3448fa531743487d6c4a97e87a5ea591f3150f82cac0de9522e566895b5dcd58bc6c9b94596a5e4fc952028a99f0d203179d87745d061a29fd2c951aba5c5ed645d3f22e9fd2eb60959e99e80a855519f0d052956734aa2ec5958d14fc9520f174ac1072b4ab16377326e27aa731486c7c64a72569ce9631456abf1f33e5607c2ddcd5f8d839a6f2b0b6afc6c2661d3713f64a729593e47ccf56d2c0fabf1b118529cc8b27c8a98a3154e8f8c94e4ad39d2c8b9531b1992b5cc335ed374fc8a98a20b1f544c5456b2454c533c764ad0db988693f154f4cf9fd2c316e71b318a5aae8dc7ca5a371521a4fb14688ee86b3d0753))))) (k 8 17 0x4bc43cc63b9170d2025ea67494accf20a629468f89317a4591e95c0415c935ea563db14879160aec5454935ea8d7f1b17f22d0e828aba6d461ab6b28c4166e41ae72724f7b0f61fdbe562aea34f6761174d916446570526e49e56a39999b22eaba4e82dcc872e6a348e3621cd1324a959555244bd0ad48952a514635666524d18d83dc6d2f959844051f8da56b79175be664ba4c8d868c6e02998d715095a2e64c6cf60dc7751841a344697a419e471106a56a88ba931b47b157eb311f28e56296aa4892b2571b8085ecac911a286c04d68a92608995a0264af495c358a48d0522ca34359eab0d122d0d55946b7)))
(br 90
(br 95 (k 7 15 0x14e2b9270b0a349e164451f8dcac9392e28c739598ab309323e165188f59af4599324592e11639c6d3325c2664a95c3d2613249c6d0f25d8a0c72724f3325d4edb095c6c8b24c9759846c8b25d9f3d50d1941d294551f6d91b48cb36294f17) (k 8 16 0x1371b2acb312b3c92e43a3685946d52568bb1468a564ad3f15266d1639c6c95a368727e9da57675991b4995629c6b8a754cac85a3646d42b38a146e564ae22b351b3c06798b1b22d114b6564fa8dae314bd34556b71274544cc6546aba3e28d3349c5512a36cf51f888a325caaa7b2783842a8c6d14f3327e999cc1c6e29749e4a28cab25e3626e1e272832363f91951acc298ce14d3d51a568ca9c2ce371f12b51850a4ca38d88d90254a8cab93c1d9e15742a2aa5a8d33038dc64a8ca5d0f46c859534fe668d8519b4812a67a4e5112231b95a0e8c8b329e3ecf6b8b329c6727a858f7434ad1f13f19d4e95893c96868c89f8fa5e8546c50c932753e8f89749d4e49d9f0712b49d1b9e84ba4ea7928b346d9e83bf5a21268f95612e41a4f2541d4e8512b50e16097d4ec6b8a0c93cac3c95297ce54e49a8d7adb))
(br 84
(br 101
(br 135 (k 7 14 0x276ce28d426bcac4993b0d1264aa7652b1692cdc2dca7356c6499464354991b3c51aa26da4ea7a5a1472f58d1b53d274b6926889fd9ca11b697b5e561cc95a7ea317eac92a6735d57a189fb66a4a8c68a7f4324e6f0b29a86aba4ad295357da2897d172a2146a49ca1d148a106a192745328b1906a194649a14b1a861aa7249996ca27ca6b1686afcbd25e67add4b01) (br 141 (k 8 15 0x49423cd7c38de1af871bc3e4be7f4512641a466715a498809cc9336d5c338bf809122fc7726cb3679269108f4ea3e4988fb24ad0e6d7678bf85bf4569ae35c93aba7e24cbf1aecf7e8cf224d524d228b06b0c2d71dcb72fe020eeb716e4ca3d3a15647906459026ab5cbf448d71176354c6d8f282acd236796c09c6736c77558ab23c6f26ce616e33a0eab11f46c18bd11e55b6d2b1b695dcd0616e832964598ea6504d542d262dc93204472ac6f59a467f1274ad0767907225438a86b1ae2baa6cf0ae7f809264f436cce3ba4f2550e16a3) (br 81 (br 147 (k 5 9 0x4550115a64afe9ba5680c2c4aa9c4c8fe42d56cf) (k 8 20 0x19e49d055329cd527c59ca733c2d2f13e6da167f24a4ee2a59cd729d07c689ba0e4f34aae8d56d54e8a14f2933d2342dfb3f1aa36cfe29d9785867cacdb4ed43247532a70b9ff0c86a4648e2a42d0d27c5794a5fb710767a165390b3f8a1b5c979aa85a9d079feac92a526d937a99294065640529918a74dc5785e7c6a88a4f8a71de16504d51149f2a70b9fe4c8092b4953715e17872524a6024353f36d538a93785dec4be4622b23a99b6a192550ca4cdd0185d5c8092f48e2a9e8d729c4fcde534b)) (k 8 16 0x94a5f4b10a4acad0b54c95a5ea9c9497a972314354ebe918414f6a0acb1f5450120b1514127e3ea8a028adfc2c32b94a0f9512d4ae3ea8a2b530fd16d572447f8fa5a14afd16d5727e7f94a2b3d14135646a98e649b3e968b1fa3692229c8f17e47a556f2ae8650ee629c662ae462249d418b313a6797a359128f1dcab9fab720267afc95a02255fa48a9ce625280d0d532cc4499f571b64aa443290659a3e9491267bf51658c828f24acac9e8f24ac2cdb68c859b68320295a166d90b41d4c6dacc86a0282c8cff27))))
(br 109 (k 8 17 0x7f3f48f0b6a3039c6c9747b44d711e35966a1a565854f50d2b4065a3f41764a80a2a2acb4d2055414955399e80a8c92a3d0707d92bf54222ad74ac67d3c9d405430cf51c1d0a4cc8d932b38fb248914396a5649c6322d1b4cd4342859c6e3e23e999669915c8da668523c8d92f07808939259da5a8f9cc4c8f695a7abca3f332367eacd9e23c7b3f442e4e67a1512107a19fa48c9c45ccc9753afc49d0f23e4a17e8f24e3658d7350d5324c5d20294a160e2567f04a96a2aa28aa42a9c41d1e53a4d46bd) (br 95 (br 83 (k 5 6 0x25c428f61651f56a2c9697a4954312b2b24a4ad2616a3) (br 68 (k 6 11 0x2364b8ad23d1b3f5170b04296f3318d2320d165052f2347b39aac2162ba8f65428ee6ba5a0b620cee4a90b0b28ab290a4a9af01a4896a5e46c8e1aa3) (br 103 (k 5 9 0x48c6bae699845a37339592b91aac99c2c5255d45d2b8d86523516b329242c6bcad0a48e1aa3) (br 43 (k 5 9 0x5263695a8c35859d434de926b4ad470b07b1cc9725aaba8e02b3) (k 7 20 0x6b23c8548d3351495a4a1a95a8c3b850636a545455254b6254d246d2b218a311aa55951526acc399164ad4608f59d24d14ae36ab1325195a495014dd4307ea3ec18cf2746d3348d43458f65593751d2448d43458bd49c851dd4767146b321e3d946a18a397cac8d88b87b44d70b))))) (k 7 14 0x15abd0bd2b4994d9071b24c5eaaca3354b327646c28a82c6d429da5b2b4354648d562673d1e4a38593d4153b4ac2b60b330d6a090e7e91e5691f4acfd35439a3ead82c6c9392342c929ab2b9684695b4506d4155a7f22ad750a8d66cf14e6a851cad5614645aadae4ac1f6569fa9ea313a4499e085809aa92d24a14ad46d78d856ccc80c6ca30a3959564591f8db5d66b7))))
(k 8 18 0x5c5b686a740fe9d2853e07f9ea749329db62761acb196d113aa4a4a46a1a68b3c65865c9d1b85a666b9aa2948d264d56781fd059391651a9c9f26ea494686b3c51a368690d67b6c65867c6d33b7a72d73541973d93a6649db697a3645b453ab3043d2a82cac53a52a313a13b2b94af2ada3e8b2459624e8fab63b93e53a52cb8b84f90b51b2d6646c93a373d42da2146b33459ead14655894a3e9d8d856acd1b45cd167833d294369691a2ca9a47271299588fb5cad59c6d0f65adc2561653a1a4ad3e59afc9e91e2cd1f6495a6a99e5b97e97)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, true), (102, false), (105, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, true), (102, false), (105, false), (129, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, true), (129, false), (102, false), (132, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2.main
