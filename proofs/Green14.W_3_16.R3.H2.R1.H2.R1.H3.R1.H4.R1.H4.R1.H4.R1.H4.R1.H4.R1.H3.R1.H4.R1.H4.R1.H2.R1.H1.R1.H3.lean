import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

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
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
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
  have hn : ¬ Goal 115 238 f := by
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
    ClosedState 115 238 (0x2000000c0000000000000000000000000000, 0x62008700000000000000000000000000000) ∧
    ClosedState 115 238 (0x80000c0000000000000000000000000000, 0x222008700000000000000000000000000000) ∧
    ClosedState 115 238 (0x800000c0000000000000000000000000000, 0x22a008700000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 143
(br 105
(br 151 (k 6 11 0x1214b4949925e870b0d9f35e2230dfa345ff3116e3f50952d47618a3c450d425ae24c834cdff5b26256e52b68afab6b6b0c7335d3b849fa1869db25613861b4d) (br 148 (k 7 12 0x5c45192a910a36490248d853116a9fc8430d725e95a5bcbb5ab84688b4d9c66c852ec28b3d2c95336b62a6c2b4581a68a9adda119ab3b25855c4db98c25191866896a929250d1c8a4b674d69a0f34b336b62a4e14944aa7ad198bfc4e9a26b98a548a59b452d5f66a5cbe95a7ea24669fb311fb4d538cd28d214186b15256a8c3468abd9465db36b711) (k 8 19 0x27b09465394c55f041e8f3d4fd5f55642a29099ca3298d944f55b13b595a1604d19ea95078494551e3298b242f64227b214b5317ea3287a1ae10a590a1a27aa556e12494d1325098390938663531711613457192a6f3b8492d4353970a634d0db98857cbd8394ab93464214b21708cd8c85c9c321325317ecd4a6a6a13d52d2abb284c59889ecc53568892a629ccf498a55c22e5654d42556a92a66e134642ff0752eca7a6a8a54e6227e9b94f4d4e531358448da4ba966314e4e8fc5496a991d5464244de9aaaa329aa244de9a7b28a9ca6aa6cfcb8abe1f937a6cc5b64e429976489469729a9fa329a9b4a9a96a68adaf8a94658a5dcc59a554a1a9695a5ca3a96aab0aa5272a2cfe4311)))
(br 109
(br 134 (k 5 8 0x27a5a592a541cb114249d2f57ca75b6134d0b6ce52750e9b11) (br 131 (k 6 11 0x28d4e45cd525322c0962b095d37e724d4b79294396be45166a2dccd315f216b5f4d4c564cc4315fe10e5ed4d4557d4750e6b2114d4fe6290a869c851553895ed5f2c3439d94354e8f09) (br 127 (k 8 19 0x285612042549aa9d6d1b69a4e5334bd2716261cd5bb11146568a92c6222c45191e54d7c3d91ec549d933116248a2292849573434d5272a454ac5116e8b530d614969a6552598ca4534c549e62535895ed6d4ad274be2292a52186b3d7c3fa5f4d9a94d4c5299d9299c9394a49998735252c5aa862b0d53a38c549e96256c3575114e5354cc5355db8b0325a1be4a3a962a694a5f354ed3951d4b7c8f61873552c8d52a6321) (br 132 (k 8 15 0x57d27a6a7f314cca6d0ca1c85391ba44ac2343394853d52a624c56227aa51b4dd4c592485554c5f22626eadd4349e9b3b29a316b7a5a7e54ef64ed4552d39af8b8a42dd1ba66be53f53561a19313764f29272b5acea5aa629b4394a422bf4d52e625fd435eca79f85b69a9cd0e66535434fe8b1105ea9cd72fcc3548f9bd94d52ebe0fe7320ca330d6e8ccbc938be3983fd7ccd97eb7464a96191949ea65a54d2c491284b4e05614868747) (k 8 15 0x28cadcad4d2f18d5f4a421c51e7cc35dea697ccc98848ab4cd5b6ab3b2ba3aa622ba879a8b6d567694cfd3724e9dd0c31d2161961a19834a6a74726257c7ca626eabe94d4e6a49d5f9c8c39b9394a45b672afa52aeb75272bb31a5861b756d62d275dc4d586c5a4ef9a18575558ca4f312973948443943b8cd4a9ca67e5c5290c92c6ba57e6731a289aa4e20d45afe449395f28b27c8a54618c3a1a673726a62c5e6d37718781a1933afa4edd2d6152bb334c72fe66112b1619bf6d26654c38917772e36b4de6a28b773278bafa9e9b11)))))
(br 97
(br 134 (k 6 10 0x1a2c92c49fab6e124270d4c1a2b0cee129cd344dd43a68d4ad28ccfe8a9084a96d58a874d4665651d71536731112d596b67096216309345613869b2f) (br 157 (k 7 11 0x27ea1cd5754a53119b55262a6a8a50d614c6424c4a1adf219a95d4856131d539ec3d2f3066e98314aa71ec9caa71259c5bd4cc7af8b751cc9a18c98cc249e9624f535908b28e73f19258b4290b7652486324d6625154b2433f3054d4c5c2fd) (br 151 (k 7 13 0x4e45169a6eca4c6a8b3118298c842656e516da62a6a70c4451b1aa3aa663a4299c64b3aa6b5929305614c511487124858a4e5214466ab6bfc12f5b54d4551d3d5365290870aa6628cbf4a2a6652c632df530fec7af8a5534374a51ce5d6eb69455754d295214c53d7ea3309) (br 136 (k 8 19 0x25489484a284cd466698b3951519486ca516fa514a2d4eee5156d575194e68e28aa328b4b4d521b898c576629094b9ca8a192c55b4fd26f19b294bca96d3f6e25554554e6a8728ea2a729b937515334e6da11246db58a375094cc5fa8a99b24c12a454962c57e854e445f99bbd4e4899a899a249318a99937c5ac42c66e62d2c3767ea9afc62b36874d051a3495224b5649022968720c952fca33355226d3529ca9274c5225a2143188e65aa5c56cc4b2a629aa9aaa92141b7420d1a6e95a8958ca454825e5264ad4d1304a92b4892752a1528713a9513a44a3e96306422b49b2a4c55fb842a470ccd470cd95d0c4ceda70a87370c57e8a326eb1584cda1cfe9a1c33f0a333a28a5ac6a6aa6a3a8afd4645894666d0e5221ca1a524ea8ca2b36725b4cd3f64299) (br 127 (k 7 13 0x1294d4a51524a4952fc6164dc459e536111663844da656b3ab651d3557ca2cad436eac4a5b04224cd112b12fe52d12beb5ae24f6ca5e864d7cc52a4bd0955bb04fda693d2a4c9346522a6a2ac4bf4f66b310ad519362dd6d50c98a9b356e89ca6ca950d924a59a4c58af92527c932608c1315724a5a321) (br 124 (k 7 15 0x4b498a4a96d34a5aa69897d57e9a3867f290bf2554d94aaa9699a336734719f31d625197e669534dd394fe43350af9c3354ac99cb531a9a869b9314d67e4fe522ab211c290afccda3c64aaa56aea662bab69c3474ce5a162398c7535554328ea1d7ce19a858cd69a2bf4d4cd4b4fe630f266a6a7229b5f2de622dd5f4fc5356ea3d0e5309) (k 8 17 0x1354f52d2ca7085eae4d13866a7dc843866b3928a9ecc4554fb17260c84a3334bf9ac6450c295726898244abe5e9c335908909c25fcd6322b6635313d2fe6a38470aa66094a629bab92664264979384a998a32fd0895894a9ea724f6ca4e53d64c242c2c09a33d50e122870992a5a9c87ecc5694e66b4d161345212c531af8b9c48c93466a4b4c95493f10a9c9527f13c549ccbb16e9770864a1c814f4d112e5aac4bf4858a385615c53550d47192908a59edc33f0ad2edc2909b43993d255c216eb926642971722dcbb70d342d4732ce9f97a9ab852e09e9728ac4146811e57214e7332b652d56290b7428f425ba6a2053558cc5fa12a7ea6367262a32fccd8c8589538929620561ada9aa2a622d68efd04f0eecec2a42319674858563aa75f27e0e47b5b961344b164953a3d0e1329)))))))
(br 125
(br 163 (k 7 14 0xbf1ac4db7c3254e17a64a9d364f8b1638d6631624a99a1bb2928b09464bfab6b3ad6bbb1e33a986698c8633746bb12a7b0cd5d91e3d841ea6bf1ed364b8d14f8c13354e731f284a52465454252976d363e509cf9754f4cdbb9fe314cd12e45adc22d6f9f62c6299b273fc9b07f588d64a94e9f1a2df2a64f8aea2c9f5ee4e7faff0693) (br 151 (k 6 15 0x24d531cc4e5219a9398c89cbe54d3058a6e89364a9c669826297368d834cd535fb7c31906971925f9a2a31261a26698a931ecb5aa68328dfe07c98aad98298d4c631df3eb3abe930deafa0cbeb7) (br 148 (k 7 15 0xbf37c4daec5b9366f8df3754e35921254f6324c55d98c56d8a315763148b1fe97539be6e84aa7a9096256d2eb7688d124eb49fe4d9edb34c4f94fc7cd4d7e930a72ecbf629ba689cc484b1628b14f58e60c9fcf592831355394b56d3f648c924d765f8b92f4c92ecb1639a2a3) (k 8 19 0x5b57b4657918b5590a12ae8e192a633f4ac4ccb4669927098a6f98f3326665cb5d7c49c9ce19893149d6d4fd338498a21c8949e725e5273865b4d0c9538c95d97a638b5af65ad8fb9cfc93d6c345275f1314667eafa8bb368c71df298b663173f532ceadd8c8cad2b19a29cccd7e5186297e21ce1cfbe4d14c56229b6160450ce4d128aa6945afcc4afb2b192f59a0cd374c73150e6897a70d4d710689fd19a9d7d374e45ff4ebbae26885f98e68a145cb7cbd384fda9cfcc4a7345908a9cc5219ecd470841a6651cc5924c5a21c331495359c92d19a708cda6cd4224cda6ce496d2df22669294b96d4d314e53d514384d1336a69ca7aa2cd642ff))))
(br 93
(br 134 (k 5 8 0x1439db24b128ee11c3530c92fcdf35e129cd346f853d2d92628a55f99b11) (br 136 (k 7 17 0x5b4fd3049d16a94b74df31c499465354554e662be9320da318aafd4ca307d60a7e5355f56d3f3d9bb33c8afc24e8cada992a4a12fcb16b9c22fdba12a31946a117eb13858e62dd42a79916b2b29c51bfd92709be2d56b37ca36398b4b132142a72c48ca52994254618b4d4fd43998a690f6b163334258e132a6abea5d7460ccd29a2b34a3a864dd394feaa4ccdf9a89938652b0a8b21) (k 8 17 0x1251c25e8b99ac8422d2529ca99a935a6cc46e99231cc9af98a2c64a4c94f2925a25e4a9a8709629ab5cc51c2c71464f666c9988a31c29ecce72264b529d352a6a3c945a470b0531a9a769ca7b3390849946b529d2594bfc94c642d5336394e4a89accd9a4953364899cc5354a58a0c8ac270d8d9f4c667534a44ccdf3866a94cfc2feaa32499a9cec99d0c486c6a9a87478cbe42fca33366a304cd9686493254d8464a849aae467e6aa3b06721faafcecaf9fb4d14735988a1abf3551e430715f49e9a9fa66a19314ce429c85eb745296ec716ecd19a4c67a1c4a12c531a5b26766b8afdf46399a932dc9f9ba19b5f98962c99489098c3375e3dada9327a5564343252296ea4cd4e8f09)))
(br 73 (k 8 15 0xb721c58853be4b6448dacd3842c54ec50f62447fcc4431ed6ed106d1eda2709926299c62962132cd1ed6e5a94a425a2df1fc344ea54ebe1b5533e65221adf708f92946d438cd4fafc3d9f26293a508bf21d255b4955a9093e5722d4a1449092d4b952b1c53a9a589322e43aa52af932445354a6321321f3fd6e2c4a91d51aa7668459535dc961ac4f1b8a9464fd43a9d92222a7435076892918c2e5fe94b3e6b21c8f639113fc5c99a63992750fdb18e67fca57ea3) (br 69 (k 8 15 0x18a68a9cdf324c734ecfafc41d4e63975ad907bd868a9cd737cc7b187d2a52d30a9695353e198c66a424a9623146bc1c9913262a0e6318e5f8cc90a965f90ea79304a548fa968a723cb75d42b1b499316a7832de548fabb86d0acc5266a77318a315be41dae14f075f9cc29d9a3c8c531c799092a314bd5897e830a9649625696a3249b5b848a9d82428374c17fa1283a9c9d4348966841e6aa7688752f41b0ea40adc7b1fc9d5f8c12043d29ca134489274cd14aad152b52fdae344892c58ea3) (br 65 (k 7 13 0xcd2b4b9162b72fce10975396ec907b53932c507f92b1c5b92a6393f0ecc75fb7c484cd5e8d1a7ebdb35625c84fd7b5392acd5b88892f2b59aa76087d0916ea9cc11827f27d7e2641f8fea989e67d3b71cc1ec5851e67ea703fcfc4f5393ebf64898aa5352349b14a588bdb747b53adc88939a6a6acba5ec12fdae4249d1f58ea3) (br 81 (br 99 (k 4 6 0x1393347d3445c982892126891eb1) (k 8 19 0x374c93041ed076898212cff649fc2559a9d08128521142cd5e81c49b7c93294909445522a47126f624a53196b356212254962cd5b8b75a88c952cd2532d5c8994644aadc9c9352f6428c96f1f622dd6096f5ec5bd9aa5d4d6715359ede4f0fdb7cfc4fe72a58ff26cb94b9632e53f2788f21c651ad9a3b1393344f5becebd93926a4f9fec41945b1d9075ec7b25c7f3186321c9e1ba839f37d114799faa468d33b393dbd929a9cb592535114a44a6a6b3d7d7b22296a0f3568a9c648c94086b26c7b468cd3757a2f45ea52c9304d13f84fc4f64a9d251f49f10a4697acd3a848972dd3453abf19a54929444b75894a568a522298a0e52ac5a214e5893ab75a81c89a3ac454d4ed354f444532891024caf6a72c5824ed292757ed7)) (k 8 16 0x13a8792ea714e5b90cdf25ac714e709a2628ce41cc56f98e3145f97a6499aa7090c1c6d5f99a5698adf16a5e95a62b1c38a4a53b5ca75316e5e9c22dccd1e58a6f89f4fd7e2249741dae17f6317f3b198d71e43f8a74fa7ebf254f6119ae9a2c537cd73189fd554527e95d2d5f13b988bf7ca0f63d984659ab72f4e107b53b14539628396a62b7cb1b5c53a7ebfc98b72f45e96ecd28e839fed737c4fc9fb9aff0641d294445b97ed114e5b97ecd2f4539be5fb145f8c544a0ed7a99cc5a9a2628d73449d3156e4f4cd3149517a6695a6294c5698b8763862add076f85e9fc7327c9fa0eb126eb6b157f43))))))))))
(br 148
(br 132
(br 83
(k 8 18 0xdd5154d2c24092258bf4566e258cd4af88925cb1336b6b489aa72cd7c856d1a64b4452cbf9aa8f115869a28ea2a968111a64b4521445bb5519152e5e6f8dd2f4cd2349bc4b4a2eaa2af44ed925a952a29a2aab74baaaacd2e6a9b2eb39f6444c9add36be2bea32fd4b36cab946cd17bb90a36695a5ee7c5697a819a897ab66b9974d192cd102ad6986eaa4468ea912c5fb312b628ecea9840b7489344b110268a4258a6ef60bf409a290b74b3a427b0b1326cf314fd6e1ae669b64dac4bd32464a066a3242a4b9b0a05214c4b17e88158464cc52169cf4358fa7d8d12444092258bec7d4c48f0da3e95a669547d91e63af856d7ce237c618a23ea62479f75f35d1a28e6dd7f1255d591966ddcd932f2acd4d339a8b99465d9b661d9c3992661b2cfb35d6e193611c489245312c5fa25d5b09f46cc4f935da725)
(br 88
(k 7 14 0xcd16ec93440bf5f49c6f5bc4d95b3f27e8635a0c26cbd244ad928e24196969555144c95c8ab3e52a8f1fa4684324a9897adb24cbb26e464c49b9f8aad6d4311a7e95b310d6abcfcbe2625eb7ca1aaa98b6df2bf246286acab4952fd8e6193d16a4d2349d6644e995a2245311fb2364932fb055cff7f27c9e99a56aae5e9233f28f6f2fe860e292a3cad122a39a88f2b64e12b3117e9fc8d6ed7)
(br 93
(k 7 16 0xd350ca19a73331cfd0cc9a7654e4d4d1535a188d274ddaa95b51d394d64a37c5c9924f1929f932391ba4b9f2650a92e4ad2357e5a9ae7b34ec235d7356cd7bed3dc89354946ea7e3d9a761c09c428c350ea4697afd1fa3a91a8511a5aab55213534cd23aaa4e248d3536d121468332c6997a9b24e9a952bf64cc4a2a6a374b99eac22e6ab210cb1064f9ae863b8c1d0cd34d854cfdae5f8cb2d4a92266311)
(br 73 (k 8 17 0x6dac75f5bc2b5873f49c9f86f3b8b737c7b1949134cbe352be96f3d564cdd7a6c4d8de2dcad6fa5f9716e4f9b637cb74de2c9fa5f731a64f9be638915bd9c92925af87b6bc656e8b9376de6fa3c11a9a8fea312aab6893a5a95a388f227a56a057226c1cd1a66972a3648ab274b92d4ad48afc59edebbabe939692d5831fa9134c97a6aa2aa69febc6e99b5b09e489a69ad9e622639960cd39e98b272b893ecdd9c98b5ec5acf3f9298f37c25b6639b164d8bf6f897225875f11e638de4f9be5fc5c2bea5b0c7326d8bc198326f5e48cfca599b27a1b2c1fab52a5964f9275693632d6e32cab2b4fd5c8ad996d12b4b93e57e3f4ad172d1618b92b4a928cab2be97a7ecb6e8cb2fdbe2dcb927c9b28c519525ab0c51afd92fb) (br 63 (k 7 13 0x17ef91a42dd23658db6ba644ce042d596568bf549f2811ba55573211964d97e63c444f91ad12f493a446d946132c334cc72f5363b8b92f506444d148490d552524268cf449d6a6897b316585a952cb2e4c710290a62549a2c37d8cb2a4d116fa19a6c32f5ae89) (br 58 (k 6 11 0xa9242bd29a2f64a4867ab909144521345356a6860b92a4bd2368648d96c22f4b93464a204a93467a9d) (br 53 (k 6 12 0x334bd0ad5b99a5ea641ecf95e96a9117a4dae426abf5199655972d109f17c6f34cdf4bd9624e39d0d1e27cdf4d89c91e6fa4ec7345f64c53d555ae89) (br 48 (k 5 7 0x4c9babd30caaae46eaaaad135a1943b0961244d1928cd484bfaa9213467a9d) (br 43 (k 6 12 0x15554a05114842a51a40986d127e91a442f535a1a4af90978deb52b4a9659a215a8f1bcdf6192f37d8e6686dcc4914857a89) (br 38 (k 6 13 0xadd0d47111a1d9535495554f44fb667dabe6fa5e32c8722c9f20c9b15ad7186fbb7868cd52356511ad897b2c8f35cfb998d73ee8e89) (k 8 16 0x28c5e8ab30c9f2f49944b2c4f66aaca4664bec4fb5c7cafc2e4caab97a489f2584d1444bd25e91ad9314f5252429ea974313655dcd67186fb2fab399ad70c728c4f9fade2f4b94f9be97d6d12374973e497d6c34c9757cab13cdf4bede89cb87337c4f90e50d063bace6b9f689171aca468889edf58f565234453a64d6f062f1865f9162fdb6558469565e9b5a157d3636c6692a9b1dcd73ed13472869292356eaa4944c51e3793eb7a7f4320c97d6cd71a263bed13331a26a58512288d968608144491a1d96c2264b9244d19285ab44a92e491aa8812e5213467a37c9f17a831dc51a3c1a4ab27783a188fb9ace23d674953dcba5e2adb34be6637d2fadb2c6598668bec6599a689314f55b3757a61b5d1243)))))))))))
(br 125
(br 88
(br 77 (k 6 12 0xb6518ff4b952c30ff518bd4796ed72fc9f11e20d465bb245b95ac51534fc8b7ca62629badf09d7f9462de56d1) (br 64 (k 6 14 0x6f93320cfd2f86b231fac5abf31296938e66f952890fd37c5c916b76292f4fd06970a196ec32f4d10e6d72b8a322ca92095630cc9346be418d135e66dd1556188d6398af9) (br 207 (k 7 16 0x4f55326b554946fa5a2691a22d255697a7ed6c99a939328e99ddc5e95a7e899234fd2fcfcbab1a5697a7ecc42ce93cf52dadac6aca622cf3d4c6a6998d7b065ecf45ed5525a38619774716e51d9cadae6b2c9e925267f2324eaf92d618bf638ad2f58af919237e6a344c9548a322cdf2ed6e2ed2b7ea4edd) (k 8 18 0x19d709fac0b8369181a1d94a1d345f4dd536b76113fb2aea2dd433469aaccaca1a7ea69fb311fa48d6e70c9450e9aacac32d152a1ac290a6293d54386d2c6a42939fa6398b3d1fa20d5b1727f35c3165a4e95a7e946461754d2449d3f53f4c4be35cc52b4bd2a462bf51225ac317ec7315f250cfd2dc612a4bb4fcdf49dba1bb5f3fd7f51c629af6f17e5dcfc5f98adf1f29fa62c71227e97663c9fa63316e25d8e224f937462846318e697558f9344dd2fcc9498428e65b10a7eaa4974849f91ec76187cb145bb44dd4589291654a242dc9e39952dd24a5ba5d464d0c331d1e30ca72ece223c89344dd2acc72edbe30c9f35cdf2f4bb4c8244a7629929330cbb5b8c934546b5))))
(br 104
(br 98 (k 4 7 0x1214bc4fafc9d12e4dad425cf64caac4fd7ea9) (br 68 (k 5 10 0x4892acb0cb37cc7b38be3aae45599246946b513f23d46c316aa9) (br 63 (k 4 7 0xa928cbf05d97a424a97e0665bb0d4693) (br 58 (k 4 8 0x4eafcc730cc912eb72e4a9) (br 53 (k 4 9 0x2649b2449f2e4bf2aca309f5a98e5c97e9d) (k 7 19 0x234992045497f33242116b727ccb2ad2a12a4c91648adc9d32cb92acba27c6fa6cab2757e16ec31cd469315b5bd465f85d2fca3498bc9f899919ba2d48b0da912a439a8d263917e174bf13f61a8d26431028e8df152b725ca317e51a2c2accb4ae4d264d16e4b9366197e559462fd3a5709532d6a5c9224592e5488d30ca92fd3a61))))))
(br 100 (k 7 18 0x374b926c6e8da3d922a327c22d2a35946b70912348b4f97208cb92443751afc2d46d28e7e04f8ff3f5494645a9a7b144ddb082a546c0cfc45b75024d51998852c734d69a6d4c522a709cb0d464c93e2456a5e8b52453153a24918da449ba32cb71359296ea3988c2146ddb089b2dcb5112a32a5c2bb27e448bf29cb748899aeeb48427b104911454db085fa7dc2c5) (br 112 (k 8 17 0x6f4bc1fd2f568ad51b0c9f2acb7246c187f57d6f2573f4bd8655ae45192a5687e47a5eb50c3658a1e6583244c35693610f8319432a56c35ca2428d725a95a2b596bb15a54b7c13e54a24a36595a4d84492ecb26d76bd16a28d5a5487b17a5495a97292adc8d3a0f64789f38af49516746543659766192aad44b5c07692ab47b0fe1cd395ab0c7cb2c28d86b94997abf1765c88b5b890add26488b75a97e1164b9ec8532d5626639d9cb0a733d2932114d42afd3e50d2b4f4a6d24834d85a539246b695a1c831864bcbc2ec8b2ac9f246b6a1afd5ac5) (k 8 17 0xbb37cc33141e49528d962249d48ca31ed7a11b312f5615d97e2244b91212e44a8c952fd977109920c93659fe28d2e3dd8449b265bcc58614e3dafdbe2d4bb1462053153912bd6e82fd027b2c2515dd6907940a5c8948c9162aa52117a7e923969ba1025eb2c40976c710e2f54697b76e219662a646e9d4bd09731eb69f8bd31dba81b087ea464b912cb29cc729697b152225d492926fc8d3f135474756197add90ae45392650cb725a8ea62a92c62590ead0915c4bb4865a10e932ed5a2469ab91125b94ebd658ad29cbd618714c5211464aae29892b55642c3112bd6e94b12e5c97aa32fd211d47f0795696a5caed8e25e4e55569503614858af9)))))
(br 124
(br 127 (k 7 15 0xcd186b128c929bedb0919862ecc5551ae965892a30ca318ab1256869b0a5b0dba709a62b4d36d933668b562a3c51986b18cdad8bb56c97b9a9c58a424bd212c58a2c4b52e4bb6d9c218158b0dba2c455a452166cac6d976518a36191630ca353939384db2ee4abf) (br 156 (k 0 0 0x0) (k 8 19 0x36ccd0c34a86f5186fa459a9b19a629b68f1260c351ab6ea264c3584bb668931fdb66293397b2c30cbd316ce6d99a97cac6685e9229d15a66a4dbe2f64abf0b92a6ceb9996ad975634a2a5a9aacb81408bad8565c88cb56ce211e71b88a2aaab8b34db19a96952d332d221965f986ad3754526aa2b34c52f662a712270a4249419a8ed2d2717e92e1dbebfa7f4329c585813852119a91a1a4b7d4ad262fe9f961bed0c50d2bbeb852737848462d868695aab7d408709322e2a6df4bad845d6c3b96bda52c6ade1d73498c728cd9b2cde60565475754c465d85034317e65c94659772bc783864b454ff4215b5a68a2c48124581b28dfaad0c3768aaacc470c964717)))
(br 127
(br 107
(k 7 16 0x1a7314ad435a8a7bc84bbf523224ad09d4a97eb728d8650d612933148cdd99aa4409221bb495155550e2299485250c3a4a569992513647a225195ac32fccda1856952c31335258666a8d2529e6a11e56b0cb56289d28c9b2ed6eb12fe2c6b64a851a5b4950d2b99845a56b52f4b192b845897e5b87b264b7558bf458b12fca71fcb72a48b61862aacb52dda6d1)
(br 95 (k 6 12 0x53b446189b2b4e128d265d95b539ec6d8a7494d1498d129d0651a863458699cc422d863394633577230b9539262de8b16c731174b49c6da4eb52a562dd) (br 83 (br 179 (k 6 10 0x2c50a4c4895499a4ac533993148576c3177731b6b186e61a7e398db58cab6f916931316497a618a94c5116e93f5359aa3) (br 81 (k 0 0 0x0) (br 185 (k 5 9 0x730cd3747d9593eab12b55a4c9593e66aec4b976db) (k 7 19 0x9b374b91bacd36c525554e6bec9977ada5e9dade8318a98ab65d95f6dccc98aaa4e43a99a92a5ca3a5e61e96732ee56c315511c8f3152f95d8c16f2b1f6aa3591e62eec4f9764d97b11d87af28e56696b18fd18b630953f976c34ceb7a3147526be57ec63147d26c4a99a2db0eb79719a6d9364984499a92a5cbb2f75b61a678b2d26ea6224cbb1776330eb77f)))) (br 149 (k 7 13 0x24c2d58a1ec8f68aac344c733556df1624c49718e9b0dc8b49adc99ab62c521afb0e3f4c59fa5e18b5b24efe18a5692ab14843358a4aaa4b93b8976154d4c51e1ba44ac52112e954db0c20c8f618c963b6c2c5864984c4bf5f262472e6afdfd3f4194759cd6bb) (br 71 (k 6 11 0x6299aab324b724a9ea966692ad307713d6758a969e92a66b0c61a8c5c864972c32adbaa68a932662db) (k 8 18 0x31cdb26c1e5552c75e30cd30c34a8f258a6cdb18e319b64de5e8626ee62f09ba18ecb9a4631d8631c9328cab6dd8f5ec669469f13e518ec6fb6e877f1166f9862acc336c30cdfac8799ea969ba191c5595b18cc74d8c31363f9b74323892a6cd1b98935ccc348c254cd2c58e519866dd0efe5304a99b3f31d864993e31cb727da630d2537db617649963311be688b118d86c555452cf24a86fcfd8f2ac9f58d0c4ca4a31e87734d97c698638c64d9b7971366d91c6f8de3ea4a9997e8624b43286d14cee66b16e18a68ac49533586335566d933518c7345251a64186ba1962df12a3749758a4251b0c499bc8b246addfd367718e4f454b7c9919325152d1698bb91931444d1112b16183c92a35b4c2c4fe3ba8cab2dc4b672a5b1c384a99e8f258b7e8767))))))
(br 126
(br 146
(k 6 10 0x81102b922561244488dd56cbfb09615d912c94c45d84db757e23d3148d865e827aae5eafca74adb623cbf63ac44fe469892e17f234c576146d8b02b92ac3caf428ab5122fc9b4ad62e1)
(br 153 (k 6 14 0x226df3f3749a9bab0d6c588cb35e7e2c561ad8b3aaeb1485bb4315264a8ab2a466e922d08baadf3f376c31913f6153b54d4953545375528c9c258cc42a67e42976536bf2b) (br 139 (k 7 16 0x4fd4d24270b2cd71a3615695357eaf8acad2b2aa723136972d2abaa73fbf8915c521176e1325962c5216e87f1ac9318665e4cbb5cd0c91a9a1777f27cbf1865d97f5fa1d9c24ca75be7e59cd7306d7abe9fd0dba0fe359265d93e9fd0ca74bd846b8b15f8d7b79a928e7e2acc728cd71babf18652cc75f9ae69569659473f0cb61aef5fa1a5f5b1635155356cddbfb3e54d4d28735afa5f2b) (br 97 (br 202 (k 6 14 0xa5b4b694bc59e7f6523d7f4d4ad8da6e961484e1324b9314b19f8dd4789d314b15f9654aeff4305cd867f190bf18a8eb0b3f4bd524fd694d56331) (br 188 (k 6 14 0x1265db844cc442be5fd5d3fa189e53ac4a18f628653ac4b96ed84889635b13f70a43490b19f91e27eb1386ff2b46448d628ca22256b12edc331) (k 8 16 0x2433f4bcbf08f4bdc2549329d27e918f64fc8f4bdc25c932610814c552909c2649d44c95258497cc4b926521629fc9093f4c47b548c523d925ca9c51cbf4fe86ad94e29d2f98a56b124635edebb2626b8bfa7f2b2fc9fd6cd7b28b7a6c8f2fcd75a8b78ded720c8f256932624bac4afaedc213fa197fa50a79f97e97aa6f62de9b4fc8f91e1c6ea46a486b94f6723c5c686a4d1ede2c57e4f65e385319f858a62b51625db8523c3f349fa4625d231ed5250d724c8b0a4648e62a913240c45211365f96ec9242b96284ba623daa52109754b24b95388f17d5f4fc9b14356dba98afca71bb2b589471b76f57d77bf28eb188cd9d3b48ca1ab7a56dd939f91e5fd3f5fa5e50d3156d235f6de5d9231bd2e53b9fa5e98a46a913f4da566b94ebba8e47abe97a5c594a74b9ba91a636f2deafaef0fb1))) (br 90 (br 202 (k 5 9 0x29aa92c4e1614abc74ad9ba9f8b932cdd4793ebf87b5fd0c9faaea9a864fd2fa6a624fed32b) (k 8 19 0x2feb3cfcdd09990a22649525892370d0c6ed84639ba2fe875b1c33d11a549c2244a758cc4bf8974c48faf8d39fcac27d766397eb18f6459566d94e23ca756cbf498bf5181ae619f8565f1bc8f4bd6f2eda61ba5ba6e47870a6c9d634ecdda498b4eed225cdd5265623445174bd204e11bad2b1ab8ac51d988b4931bca925d2634d9ef3444521384b1a18e19e8b13866250d6334e5612e5da8c5db4d23c3efc54976939694b726262bb2a5935bece242acacf43be9234f56e458bb4ec5fa4c27d76a334d23c3ec49f9ba2c4e1a1953b085f2feb63867a09146aa45d2c4e198a5613ebb2fc7b22cab36ca717e97a8c9fa5eb7976d348f0fa3)) (k 7 14 0x649bb11484b125657eb66b93135d46498b96985ca3291163566928cc45210dd31552448bb312c6f212b6d9565da0c7325e9fa8c8ca5698b4f7e2ec6ba8c93176d315b48a4258ac28ca7b7918754cc76214669cfc69ac6a5d5d472769fade978c91f4db23d3135d4669e1f461633f23d2f4d431563312b296a5e98aca9dc672aa7))))))
(br 110 (k 8 15 0x11245a8c4da32465694aa9c2554e42adcb289989f65a18afa5e6fd965614e95d94666cb89584cce5521a486196a99d0f1a5246196b43be9315ed2757d5b1469996b434ae9a2cf5722ca19af1713cdf4ac44a9eaab10c3a199217762e878313c656592728693ac5ae5394357e568c850cb7c1a5653b2cb10df5ba86c3326aa990b1aef554c6bec48b52c4ccb62b4a72bdd356e6c569556869385894e448fa4eda4614e4a199653c866ad1) (br 166 (k 7 14 0xaba7f732aad7091cc57b6595751d3f57d4e4ad9c63663612ea64d8354ebeab95f8b95352e4e9a92751cafa4f39aad6c08e3fa9c951a64dd6caab2c5593665a3ebe378d1176cb15bafa6ac3a8ea720dbe5eca757cd79fcac9fa4e30d696652a17c973028919abb659651275fadeafe6581add0c4c9c22fcc72b562688993459a14f6726cbf32d925ed3355d272fb6fcc95351d575bd3f1aeadc9eeb49) (br 102 (k 7 13 0x50d754aca4a868c8bad25434cefa9a99f5fcbf37e8b5b0c9ad9b449eeaa28b2a3465324b2df44cefa64d1686132348f228d5264ab3752b69998632dbf458c8549635915258993654e6573f2f2c0ac2d68df177715268a324bb2b4b1c6b3a2b6b1acf455c5591866f9a34b09b46d26ea1228d2c4629639126661b26cb31292b3ab619365346868c94956d1959efa292a5cc6eb23) (br 190 (br 145 (k 5 8 0x55cb4917b2d0d6728ab7a935b16559e9256a8aa1c64ba8bfb3f1737e8b55) (br 75 (k 7 19 0x2ca9a94950d35ada24688d4958b12ab2fadef49fa6aa2aabaf2aba1286958b5516b79328aaab4b852aed290e5dddca5aea9aa8ab0a33691964a9066b94e5d9620d155c286a4d58551561466d22d192629265d949588f45a9625d2b653976b890e9d1955a94e31e2ead) (k 7 13 0x1351bf453437560448974ad28ac0a74bcb16b39811974519735a1849eeb49606b624437cd73e91aa9384538bac92b6321591ab0adeb5256b036595cfc2eb199f935a1a8b690b2cfc9fa2eb3aae99da6569a89faff6526b5ba195b11ac9dd4236ea908f45d2ea909f4ad4d585a4aaa89))) (k 8 15 0x4ac8caaa2336555535235124baa4910972fd23aaa56d12c42fd3a1320e9c3650b44894e28c9d688874bcd128c7944a34274894688d489c24d14e6d1a2709f56a28d2f0bebf50d9213723156918a74b8a744a35638d2ca4fc549c258cd4c996e45e76d230ca767702384999c9435270a1adb79312c57f69aa8ada86b3c5c2a4a269aaa4c962c32d44d5529ccce8a33a45da549464b5273556145a95b50e2e99d177a1c258da57122e99943465775a5322976970963652878522e99d14988bfb4d571aad))))))))))
(br 153
(br 93
(br 127
(k 8 16 0x41ddd5f2da31c6fbb8cdafa8e4701741e5c335065f1864a91166a7a4c431531afa8e850c641ddc6f4d6564fc4d6be486ef2bb9a9cb09325ca925485f589829c992988c5325c2fb326d78476df3ec3b46cbb1e639111233058a66dbeb663c536af5bc5860b84a9315357d973304446a6c2d6ebe5568ebf0a4cc53527b2d0db25708c5146e160898a3afd34d35384b19089aa5691b852151e7251d3f18252a6a58a8e9fd255b584b9a569f9633188b5c2c66a928f92ab35909921af352a4c934e72314fd34e6307)
(br 95
(br 157 (k 4 7 0x58cc48cabea6a6a58c24e1) (br 107 (k 5 10 0xe1484c1143aba6e2af434d67f1114260c65172626ea42609428cbf50708d2b56309) (k 8 19 0x4c51927e988e191bed1726290a2f0727e1312987665d7d979bc4441d093ee6aa9a9a8e9571eda34dc73888e1334c537d2d2e6359f6739191165c2b5cd074190716260a0f6d60c3699526872e651df68393f56d172db3741c60a0f9955ca74383c45d07199f6445351571751c1c2c129509a3a3a98a46fb2468bc1ce7b32bec1a0e22e1788e930fc7ba189a9628ea1d5f5351742445c879b99711cf88c889f68389fc44fb41d094c69a444fb7096b61d678b91d4c4c194a1ccf649c44fb41d0f8b2ceb99234c5f6838fb109b3ae67dc8c67d275b41d0e21f16372ce91a6e41a0e485494c5394644dc66299271142458c1f3e262fb4649fb0ea3aa71141ce627f4326a918e160e8efb41f665f2ceb7abea38a4b85214c5fa385358ca2e4d4b184890c5e0f63)))
(br 111 (k 6 13 0x56d4332c832eec587cd6521243352c6be57cb1b3f35476ce4c4e148e6e284952c68efb083a1ab695c5c254b17c8609973550cd3316423166307196275424a92b45d0e51d534d561526426d96311) (br 79 (k 7 13 0xd31ee22a1254b94241dc8717d5b8c8e1485194c5fa26f214c612274c788b2cb182fa4cd360d974318b26476ad95636655abe4b111cfb665f156d1ae73b298ac89966a7b5b318cd39a9c254a76484b58c5f21d9626b2121d8a32ca363bec6498232e6ab6a863e45ec858a4d498b154366862adb9fd7866a1290cd56d50e7f07) (br 175 (k 8 17 0xada569bb76c79f6a9ae6cd92bd9a1c659374ae228b96736ccb8495351df79f13759d0e7dddc56d4e95a6ec32e73b0acacea7ad8db58ee6a1853c45172628cbf65614f6312ca64ac31e6f6367c6e98ab994ea19ccad94e9bb0d0621d536cc4b097771f23ad8d962c48ea1c9aa3aa3e7c63aa6a3a6b637d9679d9fc0cd95932f98c84aaf2a19bab6cad7325662d6e22848ac99a589b6908a195c45474266e3e495cd4fd474ceb5ebca6262ab711538b3a1d21335961967ecd49090e4ac744a962b1d1df61963bd9e765f) (br 159 (k 8 19 0x28f8b13b30ecea756d2b50c95ac2ad96157431579acc74a9cc74a30c28d323169b5929aababaaca62a2ac49b89acd1aedb4868655d5b54d612b35d4c456f1a3798eb0d163235ccb1e4a11ae65a8d21709439ac4429aabd0ce14d6231728e534a6acb11a18b14466a4c6330919fa9aee4857762a86b2870c8545494b7aaec7aa71991858e54529ae62992e12f66aa691942535a3bec2c66a17b352871751e4264a9219265cd54384a6307) (br 39 (k 6 14 0x1372cea1a3aa6a6ea3a46fd45c464e19bae665a8711196b9a86f90e6c5b66bb8966bbec50a6290a229bae6419111bb096ba8615ac5374d77d8c5374d734e0e485614459635db67f) (br 31 (k 5 9 0xc353d9d430abb38ee3383f94f47b1b66bbbec649ba659a707) (k 8 19 0x53a3a91d9ccb50d3751c35d43b3a6f091c298c5c6bae6484e145e6ea1c44464e1b3a2eb9a86f90cb29ce61cf16d9aee259476bbec55883cd5230af4731891bed353e5111ae62c1d160e1908d635d624ad1da74753520e32ec643987231966bceece0d388a1337116318ee6e98afb32f1e0a6659fa6bd9d5b167399aefba9870a6288b5d671c33724264a627cc1e2e5cd436d9fc1dd164994e11a69a9c8b24c4e50eee2cecb5ccfb918d732ca7156773061976321e469dd9c1cd63315f665e3c3ecd74eece88d4c838c59b9c31736cfe1f0fbb38d641a86889ae65853aaf1148e6e59d378b93548d8f26a91a77672ce88d4c6b9069b8f983c5ca1b6cfe2f)))))))))
(br 98
(br 125 (k 7 16 0x9a9ae65a5e4d4695f935a495da2a7ae1324fd47491abe9794337ccd9a9438ec842fccb2c8e14298e306c207b55b4497b85619a91d90ce44d67ead85397e70cfe5e242bf91891a6583191822429c9cc5b3d843a6a7f4bc90a92ff19d564bc17cff3989ea7498d9b172f459212c53e316439c290cbd5f4fc9f659213353922d8ef9) (br 101 (k 7 14 0x324a91525c9848109f4fd9a97b04e14849c8c12654e48ce14e8934f8cd56863ce4979cccd5583914d2323228b352f54c440f331ac8a966a8a97a4250d2b88c5d3d0a94994e559214f8bec78a76f9319fc1caa8c12e49ac652d29a889833166a7b0f048d5311325b690a7afd) (br 109 (k 7 13 0x3243693735d2b4492b50ca1a8aa69bf372aeb4d266226ebf4ac95a9e7e6554d10e6ba9abf34cc391c4448e2264a625cc5c4ad612fd438897290a62ff23229c6b68e6e29ee623e8614f3f9585496a98a9dfef9) (br 105 (k 7 17 0xfd2329ca6228ab689a8ea9aa937cb3ce62259c2a6227ecdcd741f224dcd741f06444fd51488a76ae9f3194e6ea8707b48e2283a7296858552a4c46620999fa4698a6b118c8ab4c49f15238a224ca9df25cb349ccf48c9be66c843e54f2f) (br 73 (k 6 13 0x1dc30cce4e4fe1fe562da0c4ad7359d568f2b7070b639916256c59cc5b56d86a70a7889fe21c7358cff55afcdf27c3e50ac7) (k 8 18 0x13ad72fc5a97a5f96256a3c7c9ae4f4a2cc53735f162ba66cfcff43e562225f9fe5b12c7bada9c4e95220f5b1ac669629ec3c21cb14f57587a3cc3aae27aba54bfc272a795a6e4de8613166b4a9ca9d434aeb75f13e4793abf2d89d30427d4e852333917e958525caa443a761311e5398cada56c33f847932a9274264c39b972853381eb047b2233141c29ecf7335d432bf2b4dc95a866ba0e5a5079bdd43fe0f8f1827e93783afce62fd2b63aac5892b5493d3352bad95b1ed4e5f89d29dae0fe4797f111f31737e6e50c4f521a1a569b97e7f0f92250a4c982731f22f8f6368fe4e99c4299a9cb1d568305491e4eafcd788a567ca1e222bf35c9bc1cb7a5e5f8e6a71115f9ae83858a7d2f2fd0f53d6c2fe227ca0e17e6b90c6b98eb7a31115f9ae17e2f93e7ca1ea78390f41eb6532227ca1e834ad568b))))))
(br 88
(br 109 (k 6 10 0x98c8457e6230ca18e2cd6ea47111436ea47170a6cc57e9097a64bf429323295315f84fc8d3f4c5ae4c687092862ae569ba12f9) (k 8 16 0x7f8e63fa9cc71ba7089aa8654b7ce1609174c447932a911eb50df83a75a22a473215ae182b2a2f352628d2a59a214cd1f6669bef93058eab19a344c95f89891ed115298b35563858e8b1354c59a5c96a648e160d4d1c38b3fc875f8c1374b52a4b90bf29dbe4c91ed126a46952cd558a737d3e63a4c1cd074eda23759a6083f49ec91fa73192a92d4b92f4851ba4c51154ada3ed175ae6acd20ed15393148ca527a5291aa911273574384e6444dd54b0454ad423543849bab098288a4250e62cd6b8aebeccd63a8c6f9434192bad87750c591d93137c335074356cbeb3911263099b88d3f4a4a2266aea9096faba129ed0c3e5094f557a1d9c37e2337478a1c4498993093fd7e4c495a6e8f538a1a8a9a8b7d355d54c4444a47094843fe8731385aec3))
(br 78
(br 112 (k 6 12 0xd71be445395689554b2c54b44475214653965942bd0fd3ed43659211fe418bf431ad2b4dccb69ae42f506958bd65b1c1f543659aec3) (k 8 19 0x27a9cd9452a7283d6484a32acae53547429cdd28c9f5c9b6619565a97a638a741cfb2acdb28be41b66b98ebd1d6121a6bd1d6322f5f28ea847e94230ccd7c81baa9529f36184a0424a8ee45f216f5e9327ce446158612911964582f4ab84b2cb930cf93749e172b4a0ecb35cdd398f9284dd428993e5199c85fa84912e4993e59b210c320e3daac631fed0ab287a135f45c32ca537556afa2e752f29cac2819a9328eb44425ba246cb374db5687fab5a6375a250c2acfe8b8ce43b2c95a329ba9c569a25194a8f6194305fa4a8a908ff9cb4cc33f56a30cab20d2b32d8e1a2a5285232929c9028cb757f11))
(br 68
(k 8 16 0xcec327cc72ac0bcde6390e4f8c32f669e2d971beafa1eb18e661d0cee1a3551f5311b666d0cbe2630f21c54a6aa1a631115309b3b2c3e4afc5cdf43c9ebfe863fc279a6cbb98d350ece8f027c44fd9fa2e18f1145ccdaf8872553d3361e30dff2b172509ba6892137cdd3456a13e51b849960993070e1534752648765956fb1927ea4a8ead22e4c98ca1210a6daa430df2d313f54d3b7cc64fd1f309988cd1f2bd2d4698d3374db30c8e7dae6422f4cd325423f4a926a54a3a7dce47e9933126a7dc65824e5214c50f3fc52c25a208d1f5524c9bac319669ab4d128428e329a9fa54b04af9821b4ad534ab699fab50e627b2622a7)
(br 63
(br 83
(br 158 (k 5 8 0x3055d34454adec89a3091fea6a3a699fb3148469a0f39) (br 58 (k 5 10 0x34c50a6288982a318669a547d986bf1ae689be69c8459d5b32cfb8c8fba4cbc619965f9aedb) (br 48 (k 6 12 0x13b57cfd2327e9cc12d8242b0c7b20c168de20463265726592f6495a61b4c8b1967fa566b8c669986db106fb) (k 8 17 0x32c9f186519ccb7e9448972688e75d222609a2df17268a143990a1e8da3ca72548cb1cc3d172d2a145c97edf132a929b39cf873214df574a9dc8849a33526460be511408f94e4c94456a4c4b94ad258e8c912268ae4afada7eb044092268982a92685c93c734e452b7ca90da408e60f6ba4d51d9c890b04b936cbf6f9523912de42e4bf30c619cc2b262908f6de1ba6dd7d1934e724c6ba144bd2055220cbd0a6cb36c5c99656b4dbe2e4bf30c26596619ae731214450922c2b2d6dfa50a1b78f450932609a73926260d745f899659b669b7c468c33c8faa91c82e4bf30c9e1587b6f2be9a9a7392635d182288be6eaa46597e39846298c67d9a66db7c5f972618ab30da539850dbc7a2135f4653534e724c6ba32cbf3ecd336dbe4c4c1548e4222e44a922732de3d6941ed7460ce45c982df0db7c9ba60aa49b65))))
(br 158 (k 5 8 0x3453926b0922e91a3a699fb3123b2120e7ea2e8e9fee1) (br 58 (k 5 9 0x950c1659a661a8c61c842a5972f0ab47996db0877dac6659635582f4e56351986bf) (br 48 (k 5 9 0x8336c2d4ad6198e8f0e15493e56b2c2b5a64fc1cfb0db5290656942bf) (br 178 (k 7 13 0xa12047fa0e2e47b39142409222e672196c7c993c3fe7230c9f6f0a15a922731f65fb7c4a95aa920e7d9821923d0ae721426ece46197e4fb78db30c5cb2ce62fc5fbedbe32cfb20d523915a2b4a1b16770a92ae2284d9c5f65860d0d2b478c13260e10e27b06cb325f60e55d4e4df13c915f8442e4c19c8b9294c927887a8c9f2ace6294b56f8cb36cc930d524d) (k 8 16 0x48ab48f12543d464f956730ac294ad22c2b2d6dfa5091398575d15a4a93e2e54634491306ba2e521d2a145293e56b7c484a32fdc26d8549464fd0d2b41e2e3186d55864afd0e0a94e5463c92a43b2c284dd3457260993072428317260992fb0e6c5ac66190ebf36c721c24c90ecb18264c1c5c98264bec58c5f30dc25590e8bafc2ac87658cb4787921e0e21df6384ab45c875f9342230cbf146732d23c92239d74839b65fb7c56ce4439b6a90ad64c9e398a52b6726f8db549344b79))))))
(br 58
(k 8 17 0x55946475225092d4f5c2909b6b9374d112134572cd0df22d4a548df23c8b1dd564f88791e4fb2d46c10b92a59619c8f69b242ac876591e95b1c4a9966399a182e1324b69a2cb2444f37cc7529b65c88d3f5565082e4a12791e4f9cc6e99aff51afc18237a3ccb5284c4de3b8cecb20d5218270b2d5b5197ec313948509444519166f9c46191c6697a649b66198c8d9a92b1466fa36be29a8ea5af9524b09ae50c24d144459e1e5f9be25b6121509af95fd98f94451dd28a33ecdbcbcc552295311694fe6aa3a770f25e2966afb13fa98c32f521a39679da5ef9054a8d82305921cd7f118c88ca635d694304e61cc4f51dbc4c5822fa0ea9215fa3447cb243e4c928632b2a1283a72b91a290b0da6a7)
(br 53
(br 83 (k 7 14 0xc94445297b35234fd16ad3050afcad324b54687db0443932cb324bf8c86493273215fa344a1334992b4c92e5a6099659925fc646fb4cfd12de45ea2e2e55637cc65bcbf4bd0f0f920c933ed82df8c8cd232df468cd2b4c92e5a634c65b4a73575fb651b618d3b8ca6a1726599266a1d4d264ad699849a9a73d) (k 8 15 0x1be8793ecb19655bec60993074ac62c5f3fdc246a32bf0792e47f93eba2fd9f3fe7231cbf6f8c9398d36685f8575d10e25aee7fce46092f43d96649b67316a5f98e69b7c69b34720be4f1ff3918e5fb7c733344e4cd658c98399f62c873fd7e958e423650bf304e6ae8c12fdbe1bcdf2fd0a2359a324c72fd9f3fc5f1925c9827315a5ab7ca191acdb2e342fb262aca3428a31fe43aacdb398b5304bf27cad6f99a10f390ac4f14a4f946559b67337c64b36ca1a62153951b844c48fcf8967f90f23eeeab28695a631717264a1f6a146851565193e7337ccd0ff9c89e304e66f99b65d086394669b84384d33f4dad28a6ab20e631fb1716a52a1ef24d17e4c9b62e4bf27cad2d596638a1294c72b5a6611a64c5fa4d51d45cfd709ff3d))
(br 48
(k 8 14 0x25664b4cc71fe294b52b51ec3033686a96198e4fa0c61a566f98e4fd6c8e8a9234d33f69a222a923490bf62e2aaa915b1934d3217254a545d4853d708b930cb543b2ca187321d967f8a51e47337ccd2d586bf0e16989ca42d35c9ba68992569824f97f0708765898b858b3fd83534875fbec649ae608c94985fa4ce62d4c3906cd374df3d9194585dd3bafaa424d3243a77190852d8e6fd6587ca23674c47ecdcd717a8b37db632265a14a90b9549314dd9a4296c2547d549cd86232909fb3f16a56986a529a8ecc4549726499625f114ed6af941da6a7)
(br 158
(k 6 13 0xa51a57d2047ed342a4634b4fd8bb249ca431d0ab45e42a4cd49aa9a8ea2e5bca97e8c72fdfee11a23fe62b684eec2bd4c5394093296a3a425219a907475a6425214c5faa7)
(br 38
(br 198 (k 7 13 0x21ea334c7922c3854a59d2543d461f66da2ebf4f8bf3055622f4a7312a5694a699163c8b917e9f2d4a539d744a982305562fd3e3e4b93055a851826196a4f8e13055adf1f264b3448916464d114a5ecd4e634eba1966e9a6f92e4d13050a26238ad4bf2e4d12f4c16f9191f268cd4c92f59aa7) (br 208 (k 7 15 0x19683d9c83a3c95f0490d5442519659ba83cc46597e6499afb08bcc459554651f4b9659064792121e0e28cc921ccd7d8a4a4a8cb848745d7f790a23e4511c5524090948a421e521245721bb193f58226a8ea22875347fa0f3b1025c982631fa60a32ab45ef2a7) (k 8 16 0x232ad86d99a7717e86c5869cc543b3b2c4c466b06868f0873361e9f9ff2b0ff0745f33686b3afc60a4298c1c60c4f659be6e8c113cdf5f99266bec609b633e7f94da51b5562a4fd8b92b41cc634d193f4a9438b6a3b672228ea4a8cafcaea8a2d4b93c953591fa8ec85c379152475222be8b95767177b3a3cd788851b12a91f283a12d3466629087923291485724c5111f3192228ea42fd6085a99a912045f96ac91fab9139408c933662a92626bb449c8ab4ee327eb06f2a72ceb0996ad98b83a32244c117eb3b8686485f6334dd98888aac6099236d7c30686a9a8b17222870bf15359aeb7a46a42b69fa8eb86f230521272a4a6f6715269a333118298a42fb35c648f268972548fd60de54fb5)))
(br 43 (k 8 15 0x21ecec5b2c3848d889fe215fabf4ac609925fc1c21d7e55bec2b4c92d51a21c632ac994ee323e4a1325a6215fa4c4c134552a70ff4bcbf9c88b2449e398bf3eede6f99a32c8f4ad5237497ce4286727320e2adf76f20e7db7c69b3441aa47250c4bd978b56d2b19669993073ec5189e7f92266afcc70887118c4d6228495f98aa43eede9caba6fc646498656b4c54982aea42fd2728ca126095f2327d284d7888df33642312a91c4d346662392f61f76f4e55d37e3259d5b4acfb426be2051d9a8c32b5a67e939465093046e9831119b21152389a68ccc4721153d9432ca736ce6294a7428bf36eba484bf36dbe234d3668a3146a714e8b244c71b664986609194d54e73286839f62d4d353b7c53a6a46b36cb8d) (br 28 (br 198 (k 7 12 0xc31e4d322c5192245a9c64986375825c8b5d29194d54e732b653d7465a0e7d97e2d54edf1598898284a4298b34649865f8c92e4c31fa369bac116ba5398dbae843afcc719c6f43c9f42895484db2fdbe2fd9a1be5aa34669be42b4c8893264c64324e642bf54f79) (br 208 (k 7 14 0x1554c4a1186bbd9d8b1554c519658bfad9dc8317e6499a3d9fefb21f2b26a84a6290c1c2a4b5156ad2e596418b9304c983855a8c9f7d8cfb16b19867fb844e51d70e0c4c5c35f5347ea328745d7f791524ca4260942484c140845dbd5d37ccd0f860aba50bf4a9464e636cc37f8a1305563eca15c91d1f2509924ca3464932a92228494a83b4c8894298bf47c94264c66f2a7) (br 83 (k 7 15 0x37e32848bd3756d9ca3b611be9c99b21064be53f374c130d77b3b1646542374c16bc4461d855a589548e22b5a64ee333123234df29c856986f932662508a93f5316088ba948d1a6f92651d908d32a5a2525312b29aa8e9cc6623792b2485f23f56d888d14866a4e63a30491232a11fb211f26e9828c9426bc442f55238a3269cc6cbb5) (k 8 16 0x5cc4e6aa98a32cb62c2f8fd3fd7f4308ed9d9626260a72cba19dc831ba5a972669925fbec66a7e638de879ff2b1fa84a6234cb990c1caea72ac9465757e978bf3ed9b5b18e16a549326f17c2fd7cdf0c74a8c166c3c58c962f8fa9f6585490a9521d214184c90ecb2adf62e4dd3444f946c13260e284c919643b66c58461b8beb19fe61b8455a3470c657f7912a2734346531659434c5195f8cd3243fdc243956bf7d8e1485313ee563f509485318386dace59c5f118e108e863e8ab17c7d98b2ca10be43a4283156fb1a264c1c3f55d2d51d7090e8bafef3b5)))) (k 8 14 0x56eaa9885fa1b161c29ad253150ececb111205313068650ece8f13f3f4ffae9529099a9ccac6599a64bec4c5173fdc28c9fabf0dd9c8e6ae8bf6fc1c458cd388c64251d444849bac4cc55228cc11baa91f73914298d7487a22df8c9114c53916a55942f9485192e466c2507698609baa9575faa717eb392f1fabfad83717c66a0cbf1ccffa18cd4e4a9958cb7d8bf8388122c9122e7118c9c8e66fc6439a7e1cc9e5beae6faa4334a1324c3888cd8797284a0ed30e6608ad2f552aebf54e43))))))))))))))
(br 158
(br 98
(br 156 (k 6 14 0x2b6a1af31d565535345e63a96d1d5d1073054d5a94d248b6d8891dbc9f37c4916ef613e5fb84a12a4b0b06d26391d54d3f90a5afb1495863aac85ab25a12e5814c69b0d) (k 8 18 0x1593258d0bee34c4d7581536b30d1234c982b09ff2d2f2649731d26a9dab296959869ff691025953556c2dcfd618c18ba0c61ad27126a3f6b2b4a9d624751714eadc3da216e60d6c7145ccb41dc25845d16a715d54d1865aaf268abb0f21e42c5c689865a94eff16a8b95334d4f0764cc4112a6a469fc75a25897248d354fdc22d4bf1e4a9608c187897b8470ac2ff43e5a0c2b4aea2c69ac4b8470ad29fd861a7ed245b4a7bcb72285555c93bb49692d6921615b49d5a8ca5a542689695258299099132a1b4944608a268e840b57260a063a2d2a75b4a18992254268c748ed27122654922e87ae57a25d3f4c50754c58a0f234ed17246a9a2efb041974bd52712b2bfdc2285616e555060aad614ed625e9c36922e539867fae66b21))
(br 78
(k 8 18 0x27e5ac74fb1fa4d51751d3b3f50db49073f7125fccb256f24c9721451d4d5a50f49fa46839957d1fab5a48b48993c8ca25d6afd014b2b8b974993f523b48511e722329430dacb841b6b1b481a4bb5a94a58da4c08e449709a217ae11c2d1449321624cd94bd16252cd45da971d07a3296a8b9fe83b8572344626469db851da483c91268973356ec845fa56839210b932d6a539bf078e9592656134521928709a31d495f61731d23b7154d2f86ce4388b7909432874754c90cec50b132f5e841e7697d9562265174bc58932b09a33bac8b11a258aac56d07408d25290729563170a51a4a1b496283cecb4972c4902549620e644c94a950af66b09)
(br 93
(br 132 (k 7 13 0x1892f5934717a4862f652fb531565eac28bd646f97ea4a7ec0a2e324e249d2558a634d1724c97f37d6f2fd423278243762594b797f4d389072fd625356f45e6290cec294519d4a9508a13885199466db4bd588bd17aa12e64335) (br 112 (k 8 18 0x4ad966bad6992fc91a775d2468eb7c4d9066bb0c4f9be2f4a52a5965089acfdae28f6f10e27cfc32ccb2755d7efb0a19f8fe4f97e32c294b11f4ba4cd6413d57528ca4b8f76186c5c4da6e509ae6585a9525099465db55714a50b4c3fb79230a135ecea9dbd17d78a135ccb0a132aae6987f6fcf85bdbccb2e4a1c78cb2e4a1278a132cbe152cb3ed3e2b6aca43175a547535234c57efd0df2dd2b2f4c728d3634d06113257d89096250a644c9625ed744c946fb2d4509625ec95ae4ad721ec7128d7eff) (k 8 17 0x1354b50d20e7f9f6534b57ea6b6124e9a97eb10a52166a5e89519485ac8f23f51241cbf4fc9fadd274d5171279fbec53a4e69bfd920f369225590a745c523eababc8a29279229c6234d5db4b254216e51b5cdf37445da53faba9688b92579576d216efb29cc3518b7254cb5ab245ed14fd54cc424707277432dca1cd527989474ec58cc5fac121ab0962b928632464c7542475f62a58186859c872f63ac9b08939a6ff41d0d9888ea9a7f29aa351583391175e8851f4a52f66a8e8b13c9352c8b116335142bd475122e2a51a48eaf672a487fa2e7daf4a19fab1475324747da76b74d44c93efd608868997ed94a1c7450e0e7fcd57321)))
(br 73
(k 8 16 0x1354948e9fa9ad842126a511fa9ab044d4b74094a52cb726d3534d93312c228a0e86ae4d11475355383a5e7d9ff390d12547d2e4a12d5922e855b4cfd26d4a45d352ad0245d33090d38e9635854754e6b2126a374bf36ccd31c97a2e295595954d4ae8693a6a96b26623ed353fc7dd25a226a45f16b9a9c8f11e98d0c64bec9894abf41e12143b8d1d23287170cd558b9b89435862f35908529468ba1ad12e44a8ca86b0cc704f97efb4ab05c2b1)
(br 68
(k 8 19 0x1094845357a5c9422055941d49609933510790ab2849376d29a9a9928393b86b4ca3a768494290a62fd182a4a1268aa40fe5191e6d9be70b0cfd14d9aa8693b34c79886f98e4d4e161957316097214f3526d276481bf5b254a72b831a150731265a243d0d41cc124ec9a48df0517d9b683cd56d28e9da2e3ed0736e6b4322e83a1ae109563972fd90892a634d20f3b1fb2f152bd1fba11527ed64689b65c98e5359a5e9fb35042cbd3b548db31c6669acd2f66a93df612b1)
(br 63
(br 88 (k 8 16 0x2f46525426cd13c9424ad6469264b924a7ea1b795c4b09fa96da431cd1419ba5387dafc709bec32f47da0e40b04d11fa5aa5a6ede43a927a6b5ad0b125e8bd9ae65520d1c4b365771f35594304ea4a90a3f49371b48aeb4a832de6fd6c4da0e6da547ea9eb236c61946839b74314e9b1f6b749d3564cc4519566198e2dd27495356498268d244d89b29cfb35d2e594bd17b355366212a5392e47b0c6da0c8b1be9b3eca321d4a146c92f4d737e0f09286968519f6d72925cb6ca4b74d1b7935428639a270acab91a29926a4dd538bc2549c089bb0c9b1fedb3edbf21) (k 7 13 0xfb494c3b027da4b615747ea0e3f51d7db04a3a1aa9a9a979f67f91d49583392769a9fe34d1d3fe728bb4430d920a330f12c93455210268b253623a7da0ec99a8b528507699fb310b9649325e89db24a52f5354089da2ebeb244cd3535388bdc88db34cd72fcb5508c905ad3535648754d4b54097aa9988c91a654adb4d0bb3568c24698b734e3a2dd7a2e66b21))
(br 58 (k 8 16 0xb72a5274d4305ae5190d45cfd6198ee10ab3ee9286b447090aa5ac6a39353f4e126cf2344cd4c8a541cdd5c87db8693211fa5e9c2c484da0cdd56cf210630cbf26eb6d729a9534552152c326ca341cdb64cc450cfb17ad74b87dab7893f54d988a1946cd3260e344c713d4b0907b5492e458fd4d4c220862288a9588bd1925ea6a810976494a9a9c5911a66497aa113526cfd4ba0e52ac61204d61bf48b32d073ed8243c1c8e24d99258a6b09688b12e4d1212b7107849733526afd34e421466f8b124a3a3ed8242a9aa92125503e88a14a5ac954a1271135124855351d54a6c6093b3fcbd20f355351d54897b253553612b73f6621925e9fea6a3ab71f684db43fed23fd46a2aa484b4e72a7) (br 53 (k 7 13 0xa308b32ce6418c91334d2f51d5ed46b718268a136d0e631906325473519231946fd192a690f41e3a3266ad30a51ae66d4c974d8c61ae5fa6e46a18b729cc74187145c9b3f4689ba64982b73845ba6a70b5cc7518a4cd52712e9b3f4e1558a1c25612e55952450e122cab331325b6b1) (br 48 (k 7 15 0x1cc9f31c4190e21295479524c88f52b0c4b93e638ae2fd868b083ce869b88a6a28b7265ae26756674a4a6371514d7cb8a4c8509a3931ad92325c5e374c9334bd35cbf2ba6c35e1242662db2c618ea6419862d4c11b68313673182c35b939344bd8b1a2a1f094c55210f5894309304d1212878db31173219a8a15842d4c164d2531485fa424a1204a911e689354ee129cb2484a7290a65a6a7) (br 43 (k 8 14 0x1872d47f9fb6b494fb4e481192528bd2953540c2428cdb2acd384a843266a4d8c969830f1258d539a9a696b25527ecc4264a986a2e0baa5326127fb4432cfd549072dcfb3f59268a72c117a9ac8429495196b214232d66f2b8ad24d4b489260d64a76049a9fabc8fdac935539e47e907519163f5364d5566daa42fd524d8635ba6a93b26624d4e13044d5f6d1a4870d2cdf1799a9fa709e47e9c2991c34990897a769a9373128c26cfd539f69726a9783626ca38b8a24de7643a944d59a6497e6fc1e12b1) (br 83 (k 8 18 0x28e0ec920e6d8c15e8c9a6861b24d18e9073fc61c3e6aa9071204d15490737d629b14d5897a4ed1d53592b4ab2d2a6ab71076490734552d33f46890212a328fac92ca511923890a81039a1e811f46aa6af43896299548c91be4fe5f655645ecb5978ab16b2fc4d3461d1d6e097aa57a81344b11c49bb6947162b0a634d595597e8a14c4811029da65a62f4a52e45e94a40a8426d2e2f94a6da0eb13466b0914d4fca5da496a4a86dc4869357de0592434d7588fd28d073ed824b535425a3491724256e699657e8a134cd10db589a30917eb99ac845196aa292f5654d51cb9c7461947b35b85bc7559d28fb21b2f18747bd8fb41d09b690d3ec68a4347172ff4d8b8c74ab53507425a739) (br 163 (k 6 12 0x1095255b4dcd72fc6f88f3999a4b8ee4a9029b061d35832f6126099226c9570bec26c951dd6e48d7e638bf61a2c4ca42a48cd384d7839ba60aac50e12a4992db) (k 8 19 0x2e5595a4bf8e26ecc486d24acafaa6a5f090992e6e250efa146cb2120e20c951b6dd98860a64b990907a489741e120bf30ed26daea4c8bf5cc84d1564c921a90d248ba769794b090ab36cd72fd0636dbb31218a312a6ecc4305325cc8483d244ba0f090df4d916374c1558ab1c2d7518b92fd862fdb643038a322c7337cbf14247aac42916db1f6c3097619463f55620db62f0ddbc2a4dfacad21f68b9a261a0ca68a364b32b4dd58b9883cb5d0da487e9473512e52cbe121ae3c97e1fe5c99a5b31d0643b0c8b1c2ab20e214836ba8c375b)))))))))))))
(br 163
(br 98
(br 105 (k 6 14 0xbd1d4ff43d728e9a29ac84c9242a6a924de8a9abe45e93b2f5f26fa1f190df5e56d5dc6fa6cd783ce411a48d25355153926b19668a12d4a72ae42654752ae5f11) (br 97 (k 7 19 0x384a95a561344b49619fa47210cd6897290ce49fa461c2b726cb529cab90a9a5353f48d62144e12ad7e6959b11242b0952648cd88c64bd1c2334bf908bf88be4688d116ee11c291c665e4be96344e15f99a17f2d58bec9a8a2cad4935cbf90a5aff2c2389624bcb1888b9444b190bf47c90d465965b490b2e870f) (br 145 (k 6 13 0x43d3f0d188a0ed71a2bf14b336ba445be4856acb2429fa965fb0eae9076f99abb1be07156936a4b854d2f57e465496349ca165e66962fb2429ca327e9f2db) (br 73 (k 8 17 0x369f255a9d376707b4d9fe26d4f5b25a9cc1c9f8a77fa5f2b1beaeb5e37c8b5388f4fe56cb1fe4665a2f268b0eb5cae422cecb41cae89e6894e7fcae7e1f2fb41c868db4fd2183e7c8c9cc8cdde723fe5e17f191f28cbec8f2332b93e0c7fa4e20e5f2e44c9566fa9d366d8a74ad964853f4bc41cfb9ca5a95a6c4af3ee39cc97e2c96bfc7d91e5fa5727c1f4c26d773e50f3fece8c896a6a8ca6ca7ad9194b52f297397d84dce52d4860fc30ab5f9558397f29cff4fd2f95996475071ff2b4fc908e7390e67fcbc95c9f07b31f2888a293890a72f92253f41d32264b14d475ca9352b72d4e52b49dc221ec141d575321a5f89b32cbfad890ce4f983d8c9091944521c692136d124e52d334b136d212a8fb3fc7dce6b343) (br 161 (k 7 15 0x5da642fd36b537cd10c141cb94dd325a93768aac5657f5f96266beccb1fe4459aba8df346422acdf3ed6237db6630bf18d36484bf37d7618d966d84c0f2589fcff4c8db6f8f9334b12fdf62ada2230d731cbf4d890b0e993ec90ad426b4556222cd59d21659b633111b692d4e4bdad8c13e6923892bacaea444f9588df344ab908b537db653) (k 8 14 0x18b26a879fe97d6cad9f3371f290c1c66962fb256ad896a72fb6096349df23ee7e1fb2143539838ada0e5f1f76335cff1f29b19a90aec58d2b60a0eab31844a6c3f8ce6396e4d91ecb182ada0eab36c463249f2c432d829f9f283a64565323aa6a58e543e4894d97665b8417c4b4ad2760a0eab19d4c90962304f94fd074c87c9129b182bb32dc241d565e8fb2227f9f6c121a971119bbe4526cec59f74d0bf52ccd36e7290a5b07b193f273071ae86a6e83d8f263e53f41c86a6e4852d83d8f0673))))))
(br 88
(br 136 (k 7 12 0x26e93a429ad0c649765fc8c26d33530a6a5ebf91aa68b0632fd364ca4c4b92b4de9a609436eaac2d263db4a79ba8a95a7e1be97a7f495146fa1e9fd34c64ad3f2869fc8d2f485454c89a9fb4d132dd30556c3) (br 132 (br 162 (k 5 8 0x20e6bc950d0d730e4a9aa1b5b554919768395737) (br 144 (k 4 6 0x4d565172538c39bd55252cb49) (br 134 (k 5 8 0x48d3f6857d2da63922bad94a1ab65666e639b64dda16b95731da34d) (k 8 19 0x17b49ee28d294a195293af4cd15f264cd2f762e295abadb449eea9fe5456e844eeeb7d097a7e83db762e28bd644cd5f6eb650dba1a6ea4cd49b965a4d745f493db6e2646ca2ac61a4d4354e6b550aed0e469fa7697d649ba0ea1ac631cd135cd0a861cc5d48d1a3eefa346aa6118e35c9216a46b48991756a9524e9fa7697b4365a4d343ecd761959a994d5dc64a6ef9a196d625432869bd64aba1f5d1715654da1a7f493f64725)))) (k 8 19 0xbc973254d42346f849afc32a3c8960cb5f663883a77256481272738543a6bed25688e14b5fe2aca1b0e1e3750743cc1594c99a8c331c47a0ec986d24c88a6bed353253b3fcb3aeb0fa4da415b4ad3726fa12b6a6d254b96bed4543d070c141e4aa2a9afd107a28a548e5a6350f55cc7a4c35c21ff2d4359359099a193653a6e9589b0cd4daee6d9af531be3856a68d0d6348e0e1a30748c5dcfe1a36c5d9365fa4c5fb0d637f826d864f98e498d63b9574341e1f2118626e8649b0e4ac619374396925a29633853b9aa4224c5aaec96a9ba32a76b2a7252a735838c117a56b0c61b74a6b24c70a696abf6f9866e99a63cb470cd5f60c5ac72d4ed35a1b0e1ef9)))
(br 78
(k 7 15 0x55b34d1122909a2cb36c41d967d9cc8c9f23e502374ff3e642264ab889090cdb6a6b1168892d9e1ec30e62593661a761f23a942794852f3362224b6756e1e2e5fa156735dc9b83b4c5c912549352f6325149dae25e9524cd844d6c251645817c86d97af92e51d508993fd1d26a8eae4a12869597ef99085f8eaa13e4a914e27d96998889bd2c619ae65c85c2bb)
(br 73
(br 83 (k 8 17 0x64e0c9ca228ea644470669a6ab1d7c608c64c9a74d24aab2ce28a90dc5951f6632ad4d978466a6fb9c93f4bcff57ca6b0d53958b1d7c50a125caae6b6511a41cfb4349aa8a9fa429cd96e218d651696322252e348894ba1af911684d1a68d1558c119a6d98cabbc93468a1288a72b28fd514f95350d4251d1f3254b53919b214c90756c47cacc1becc61f6b72a452a227cc65351073989661b4c6991a54a6a8cf24889f28ea6bb50d397a3aa6abe4867257e569ad94a26122232cfb318d3325253348898f2a36ee2344a130511a689b3f4ad3053230556891be3986ec589617c4bbb9fe324a93345b43c3737d365dd8b3fc4b26f8641d2b32c879be9b3ef66136c929511292839b735a991925f5b24307b18549cc909825b21a7da5d8625683ae4b730da675) (k 7 16 0x1f29b41c7714489444c12e4a12c2ac8c75091960a22951be7f92b4b063cad3634cdd8392565c84959f67fb348887ea1a888e42313c653fc5a846278ca7f98565708ad2847ca6a8ea4690e34426da7fd94a20ff7d9be90a949b18ea13a8e12e556bf18b1dece24ebfa1a56db))
(br 68 (k 8 15 0xff15753159888e2565c2125821f28ed64e11c4c12d6ce790992f46b0cc6f90a794d8ee172d358cdd838ab6b92565c848ca9618f5952e223e4b93764260a54608bd5ad2530e4263b344d5252852183a566bb6c8392f36e6e8c9f64beb632c9b2ac54a6abb36ea626c304d1286b2908bb32d9a979b663218649e52f13c95132cd398cd152951f286a1321204d12428cb044a9f290c440ed3f436cf0f61939564689865096a5cc8461cbc46992cd276db255a6a7) (br 63 (br 93 (k 8 19 0xd3385431c288de460a2270d944d0b9384c1bc89a2e4e13a8c348eca2e45c9837917a36a3a46a1b651d44d3cc845084c98c2350d2330c4c9424d93f9f22290dd4466b2384c9bc8a1a3270d671a268eb830a6485a661d9cf225142568ad4d972268d71329b908cc444f93055a539722684ada66ea9c52b5e424f2ca264c11326e9553750d5c97a6117a751825cd96425d246298ff69a8627e7fb4d5350e426b1828c8c14445c98321bc88cb05114849a2bf1146488a3b59486ca23af9424b2c65213aa546185c92ad358e0e34e861bb21958a96bb6c6d9361d4db234529423491646b84aba9839ced651447526c3a936232ae86294a92b49522c8d26e46bf) (k 7 12 0x36c565214bd963d963559b6631531352f36cc6430bf54d963d95635df673222425113465e9092a6d899344952b50a34511254bf0f668cbcdb5488ca22952229ccbd2160b0c515794ed6584a3263488d96b24acc32e4cb2d6424252b3f5076d83eb0e5ed3)) (br 58 (k 8 16 0x26ccb36c4e53f4ed2d4ad9a3592a97a426d98c41ea66b953658f632d161966bd8d562a49b297637d9cc6090a549214b84bcbcff1b8b7952630ecab2567d9cc9e0f94b972429c4511f2c1484b629296a7e92a1b6787b0c4250f41c8f5c996558839cd3b5b88f4dd5b1f586425aed30da7e98e1b44931c3fda6919ac95a585ea6d2b29d07212b79fed7908f94449ca23451fe49099326226d26a5c97b2131d9a4dd434ac7735db61b4493f52111629cab2b925434daa49b7531bf43116929be90c8d7ebb) (br 48 (br 83 (k 7 13 0xd73ed2f4d51920e3d9f260cdc97d6c1ed52429822f44c92a2897cf94ed2e3fd7625a9a97b6787b0c838fd465966b88b264955d9374e5f64848f334bf255867309b1ccc3bd839a642d0fc4bdf28898d658c9219ad4c4ca763e4a519b4d25e221234d55c9756cd78494d2f6658e6977e8a6d9d5b878b88a64a9cd7726e0ed3) (k 8 16 0x2427ca3299159849f28ca84668f26d9ba6589b2957ec910a4c8f6b92327eb042b57ee1073a19a63e51d4d4c96543bd7cc650cd330e9a484c19d89b254731e4a2a427e9868b1ed321e5212fdc3791b6284b93864249ce14d68a30d8e524bf36c955a8e11729a9c3211c34517efd186c7bcf247c8f94d632848bf888b9654c34964215abf485c234c7ca3a9a992ca877af98c3f50a4a8e63c9163da6490cec5fa42e1bced49f89e2f85faf90732cfb4f8bd1edbe30d0734d637f97f650889b54531d9a264d7374b9908d76d870c8c22d2370d4d7fa1)) (br 178 (k 8 15 0x232c9424f92e4a11966b9456697eacc4450a22849f25cc844852a4cb049097ee116a5351d3e4c94a879334bf2553627cab0fa971ed323fc95d4c839cc3d97b2330d162515264972908976088d70934a4a326448f62ca135d0d3ee6e43eb64dd0756ca6132973044c91a40aa44092a4c9cc4d6cf0f1fe37aec889f25c90254982396188cce5214ad3f1ae485095ecd6a6464294ba66a9a4bc44adc24adc3c66a42ac9b6f919f39aee4dc1c7c87d2860e12a73528e5a6a724e9fa5616b6d2f557918df3fda627c469b6df2fe86173231c34312ad32693f4ac5ecd41cc9b35d3241f2a55909a6b4d4e6b) (k 8 16 0x9957cab4d53b36c530fb4c935559b7530e687b0ca69f28394ad30f94d5723c87ec84c94645abe542334a137509324f988864a9a88a5499215821dca148445afdc2bb0cd2fe223e642265827086356c55d4c43d3231956c31b6d35395c2fc9564a425c895295822fc79708b91f264b0464c4450d235fa42e1bc8384aba9a46bf172cd36f4226a634ec7ca9a8392f334db31e342f57e66af231a5e6d90c530812a48d31a76558b9214cd304468e686aef1ac30c965535319565ed4c2d4a52a4faaa895a6ec3479aed312f33463c68a625c66a3c9b234a9618ab2f6a63352f69e854e4d09f319561f2c1444e191883a7cbf182dfa186f6984fb84bd2ac70c8c32d3e5f9bf4312ad3268bd1c3792ac631c236ef32309ad3d08318e7790c6559f25294d18cab26b4d4e6b))))))))))
(br 98
(br 183
(br 173 (k 8 16 0x15350d3f5e56920f354743063aa1a7e939fe7ea1a9ad24a6a3a5355d474c17fa2e2bf4d5554b50e1e7ecc4584ac99b7598adaaa8bab32bcab27ecc498c8d2750e9a304baad2aacc53f50d27a485897ec91625fda5999ac448eaaaa488b97e7fe3456996b555d0f988d31fec35ad5d9abe434d6397a5a444f998a6ea1a4629d5d37e6b191be565756c47d911d8afc29df72f3fa9610f59222b0cbcbf52d6a23a9ad6453ada5eafcafd2ed339) (br 156 (k 6 11 0x185555675b4b6d253150c8e92354e425766b0714d5b56a32586aead6f909b5fac266a5ea5ad24bd2390bed19) (br 140 (k 3 7 0x5266f6b574df50cfb) (k 7 19 0x565555344d52f879f7493f4aa8b0cdd67a692f4fd3549e922469ab0e871114d5a6930d0b95a46c4c19198737aaa1ab1ac2af8c3ab93748e96556a64de6a4fd8997a7632d3b5a460cdc2d6b23feda9dcfe932111d43d0d446d2574ff4750d446b22c521384c11e69229b11305524bc48ad287a0f8729ab55ad5d6486194daea2e7f2926596eab0cbc6a1e90e1df331))))
(br 188
(br 173 (k 8 18 0x3851923286aa6a6a8a9aa4698a5a3fd6b45c9ca5b8326a9ca5ad326a9cd4c98a7e889bec32fe7fa1f23b3a1c9faa69ca464c523acdd49aa2e1323cb4cc350ebe16a5096e53c45be3e421c6b4d9ae53cc4fd445fe29b314352387d2c9c86fa2e25a6c7b0ce86b18bb344df918889fe7ea6d0613a4dc8d631fa83458c737c60aed2641cfd44519475431a3274b5395588c9a33548d4947449ac6a9a4660a33394b5f62228bb84f961afc8ca622455743e228b9fe4d581103114c5f2cd21e839864fca695a66cc4b4cd49aaae227e923868ac99268a93357da5ab1) (k 8 19 0x1355a56155545535493f4aaaceb0a2e8ea46a48f945d23a29614766a9dc8490c3432ab1ada66d265659d4b334bf1f4c345e862932b2feaab0ab28e8a1d26460cd9fa4749909499ac44b99ae4fd4559c7768c9b23cd72766ba0c66a3b431f264936fe1f26ba0f22152b13350d5648d53521475113e44796ec9538e1304a956521335962230d4754da4cc457d239a90f9d97f32e87191357099217f4950c5fd359d5b4cd88a3248cc1535f739))
(br 193
(br 173 (k 8 18 0xb9e952757d434dd4514e699863890a68982ff19669c3c24661afcb4b7e6e9f94393a565352748e9217e58e345acd1afa1f4d3366218dbe95a66d256d97c444fd274ac54ab244cc5494be22fd15998ad2b08b4cfcdf8886fc469a9795f5acdf48c649c32fa4c3498a92a193f26293a46ff43e964c498cfd3750ece2227ea2f314fc9fc9d375f8869fb49292f92969fa933102d72b8da4c465f1d0a6a3aacbecfda4a632d0bf52d2f8e8df4fcd193642afd4b4bccd8882ed275fe8d2f5ac52ccdafa4e49d5f5f93e97bedf214b43a5e66c444fd5f27eb2978c7a5c761a1bf592a691afd4b3360f3906fa1ecd26e98d6498a4e9cafe222d67dafcdf918cf986c5a4e63d252d4c5394de5f19) (br 156 (k 6 15 0xb4c752102c98f495654b50e3a568bf52e9a66955b6c4461b0eb588e95ab6a9ab55760ef91438eaa6a6a5e91bed19) (br 140 (k 5 8 0x49c5fa1e6fcec98c8c52461d166e95a62a1c452f) (br 152 (k 6 12 0x4bcf943ccb9a61ff5358c9320c83b4f0ea71625494d33622868a9324b787b0c17693a371a3e95a276abac2a6e1e3ab5162648ad2e8f95269a60d74ac95226e7f515f317) (k 7 19 0x2d3374ad4388d355d27e959935907ccdd4b54d8757d672b2cfcfd43296a1c8c9fa46c2aeb2f1bec3c9e227dd2433b6b45e6eb3ac2a1d142576b61c95b0d1788bf438692c0ac22d34958491b26bbad3451874d88c34aba46a993748d9359e921f337a28266aa86d65912ab69053c750d3362237e46b69fa7fd267e9d89fa4749605616265f21)))))
(br 198
(br 173 (k 8 16 0x12f45d0f968ad304ff5266a2fd0d8eb844d53f4b50fa4a1ad1135a4da497a7e9b9faa291d3461b6119a9785ab84b130453b25fe8b8c94761a7ecc495a6e918d348cc313695a4d4345e961be7fafe9fabf4bba8a9a4698a1eb21862ddbf49978b71328ba9ac337c4b982ab58898d64559825dd24c95f959625354c54966c44a2a929794d27e97c5c5a90a6194eff2970f988afa1f4b1967dcbc61afe3a5acc3574708b1b4b12a4bee6af9167262cd2fe222fccd19b1115ac4bee6a1c25eafcdf918ae987494c43f5873f4de5f19) (br 83 (k 6 11 0x182a1aca9245d6955573212a69d9599aa8aa4a9a585218ebe44dd2f4c935515377c993112b22c4c1a48ad2f5552d4a17c85faed5d64cc4ab8df9da5f19) (br 93 (k 6 13 0x4c5191c298982435193cd647fa3241d372628cd9d0e4f143ac9ac88dd44ddf6458994edbe4dd865562f2127e6f9ff4b0b91de56b38ab9ba0e6bb6c86a62cd16d4dd4260992bf) (k 8 15 0x2d311584b4c842c4e1306933128a43cbf55982f932497c644d89b3ed2364ce6318ab55cfb418bf4bcffa99114668643cff37da637d2f3fc8318c8cd0c5ad4c8b9967dc8c6f96ad3d592b3fc659372314c631567da0ca4a3288d0c4c9be4c56ad3df9ac32662515357c91737e222fcdb8c91737e423ec50d86c39f68ba5c306624be335d097618c369e049b8b9a2a76a6a86df0fb91a8727df8c33ec8e9434ad86c3a2e7da5dc91f68be0448e929da8aa6aa6a1b7ca49be8b9f727e987dafcc8b6c98a22d6cbc9891a88a1a7eac4465bf7529321cb9fc1b666b2d2b50e22869494ad35909434accb5266250e321f695d2495a0c48907959a6cb2429aa32b926245e6aacaaa5d567a1dff7e257113e49ac8465cc519d58a4cad1948d272c3434bca4a0ec8cc72e93))))
(br 203
(br 173 (k 8 19 0xd33fd23069aa69198644597a31a6a99865e9ae88d86929b97b215611f288ac2b59c9399acbc186df55e2257efe7ca5e4450d4b519879fecd10622e9ba5a9a98ec65d483a1887a5eab49a463fca6c44fd435867dac430d7334d2397849a471145cfb41dbe48e1f4b17662cff5fc98a328ea7296a5e5512f45cabc325fb30eddb20e8ba5f732ce7faeb431ff6349849ce51922e5a9524eaec8b9a29b9191145cfd3fd0617a7f6dd8755c4f19c8b37d86bf) (k 7 14 0x9ab856928648c893066e5265648e5e9ac449ba8693a46a296b3ed5d9a96721f4b6463af90aac44c154a6edc9755155da4866dd58115aa687b5d6cc83a57872bb457c8c32d45169b5d6484598ebf36d75b4cc49d9454d5555c912989354c53b7cb12b492326e87da531a4c8426aa7c3b462fd7fb58f9ae9f648dbe87a5f1911d2b54d5b4cd8895f3edf22d4fb37d5d83a3339))
(br 208
(br 173 (br 88 (k 6 13 0x15348c25c89889c27c9fac31ac25c7f3f586831868690263a2c5387f37d3683a4c4de22689c27ea1a968fd98aac9a9fa5265afb) (br 102 (k 5 8 0x4e53146498935306324ca921af459cc4431e728ca2298a2ef9) (br 95 (k 7 16 0x1f29b2ec5e94eab107cf86e258ab938a7c59073f5174d9fe4d519474aecc52d4bf669325a55e8c559f6535354e5277320f632227e9fe832ce8b87f10da3215166f8df21526284b52a49f275762d5172ecd14dc8c2a62229d92708a97c9bec3) (br 151 (k 6 10 0x7ed25372634d4e488869decb59c9648ea5aa68aedee72852929ba9a434f99cd84ae9119ccd46999634e6ec7) (k 7 19 0x15f23b3f37cff1113fd35698ff4d49ce4c9cd4d264fcdf619394de464b51d2a4c9305493e5193f4ff4c6b214d5755598d15374d53f2327ca6359d696b26b5334c6fb0d2323ab5a466f9ff59cf89ab4da330d5321f2327298a5b59c8a1c7ea9aaf9be465313e44fcdf619994ad53499a691d9d0e5d2a69188345d3f37cffac9ac5dda330e227fa2ea9a46466b375))))) (br 93 (k 6 15 0x1314648c9c2c08e22a66260a228727298a225d13f37cffac9ac8ca23750714e5117090d3f5720f29b5dc594c983210df4fe564fe6e4860e6bb6c7c9c26095264afc46932cd) (br 83 (k 7 14 0x45d0f4bca9d9c69cfcc092eaed5c888abdd545536628e8c39ba73612ae4c51d2a660cbd39b085c8eac28ca629b921336769c9394ec2f77081285f288a426092257573352728c8c99889a9f2b9266423362248a6c649fa86949908a932662b1) (k 8 18 0x5648314c6322f5317e7dc8c6fb4caeab241895cfd574ed8622f2b41ea630cfb918c3575a63ec7da569b93f55f464ff6635cbf3ed37b1b0c4d4b126ec67317f4ad8b3eec65dd574ff468324e97af6afa7f9341c7d87fad4df3ece637d1741dcc5fa6e8393655d774d49b659177dc8c6192e6fabad3df92334c6bb2ac596d95b0ca9b7cfb45c3ecbd13d994acff1115492f57619373ed068388345ee64e52737e4637da7bfe99fc8c93137cc345d9647539435197d858b0c7d22d173ee564e60e3ecbfad683acf2b48d272ce7da5683cff7e3ed0712269a56cb1ff9127f7f28aa6db75693))))
(br 213
(br 173 (k 8 15 0x565693fcaca2e83cd51d25e4fa466f85ea3b692a5591a642b25fe3262e48cd33261e7ecc4baaaa192accc491cdd43a685355264cc53f193274de8a5a63a59ccd4be6b11054e2eb594e61d34bd1238bad661b3465b6eaad766221f81575698e8b0bec7fb0e6af912f4fd86b9a864de462a7672cf7552c61afd2f0bfa2b362217eb55acc32864fd86fb7c9232fc91b360e153b39728752ccd085584fe5acbe1b3915f2ba9f37d0f6697e4d5394de5f19) (br 83 (k 6 12 0x26cab26aa5936659567da327317359cfb41d0d9fa5632483ce696932723fd1798a32868f99593955e0f5327290a1a8c8a9324b198b0c325214649dc3e62444fd4b95f43df23e60ed3) (br 73 (k 6 10 0xa1922699fe95dfc4fefe8328657517958e148519489a6cb222ac93f9088ea9a91bed119cdb44d6429ca32b9) (br 53 (k 6 12 0xff4eccb1274fd2f3fee6732da5c9965326e6598cae9be7da0c5dd579ba865c94b6590655d3f6d939465432c5f7231394c56aae9318bd4c445bed3) (k 8 19 0x16a7d9865f5fc54e42669b69f0c1265199096a63b7c95a0eff10ea9a4641afc98a724ac5f59d7f35cbf17f43618c8afec33e9231969597ec31867dc393941d4313995a86c34c9194e6ba535394dd3b50dbe27ea6b0c8348d437d838a6f314862e7f242248c32fafe484cd36d3e13260c84db6f9fe21d2320d7e3fcaea2f5318c8312b9faa69db0c419862ca6a58c8c20d7eba9634325e6db4cfe2f24230cbe464c16f9434f89d26c835f9fe20e99272aead4659b6df0b99597ec3186a190691bec98a43173f90c50ca9cfcbe6f97e7f95d37c9ca7e9db0c9fc8c41d4c4c6b288aea58d0cfe57)))))
(br 218
(br 173 (k 8 18 0x86d7d3f37cff12d4e6a6d19114d4ff6993f37d864de4622e91b848ca84c1232a4a8b113fd31aca1c48d5998886adb1148e7248e33752b29a97a8b91d4d51145ebe584accc5117f84998691c44bd6fa1f4b0d13850d3f6927c949b0a223f5615955d8c94b9894996a6a9b867cc349cfefb4351121a52e22b531e732f17646507a9ac62d5173445a9c28baee462d4dfa18871bebb19248c5d2620f5358c68a2e9350d564d51d4b4cf90f3927296d4d6350d237d855c44d114ec916ae137d86bf0a188afa444b9b2ab246959595324d4714e5114c5f2cd2225d5452f55da4a627e94986935968f9324fd435f6b1) (k 8 15 0x3eca4a769c9379fb0c4c6c67314962ec69f93fd1a0d9313f575393993941dcc9fa2ee2a765e9feabc8cae9bed318258a23432725fa0ea1a622fd43618e150cbf41dbe41ed624286db5993fc5ccadf6485318b883a56b3d14bf973431f665906c8cfcb0a86c8d2ccc9fe4893f95d277e93272195a4ab3114d5399f937525197c94922255a768bc34bd3031d57539988566c295a6a9bc84c9243392b264a73318387527c9920e8ca629baac90a728cbed82a709ba62b50b55f93f6b2dadf30d438892b4c4f98b8abc749ac85197d94946491a7721153318687ca46ca96a8bc85313260e485fa4751158490993074c5febb))
(br 223
(br 173
(br 105 (k 6 11 0x9fb47114d4ff2329893951622688ff35d6427e9ba4f11439fe91dd49aa6ecfb663f586939fe6bcbc2be5f9fa5e41dbe7fd2c142a9266225c9358c9f251672cd) (br 97 (k 6 17 0x6345c445174d6b245eeaa596266cfcabe3c31a2f7f1573f67e4f13545ebec7afe4453748eea57d627f08b9fd11bdaae5a8d77ecbc0ec4f88a2e45c677d9fabf0cd2fcb188b7c534fd988bd9aa22ff) (br 145 (k 5 7 0x4587f4dafc4fb7cd70e145d7ea599abb0b537e5ecb) (br 161 (k 5 7 0x4fcdf3fc879bf4b222cd13e6f89e49d318bafc86a6a7da5ab1) (k 7 19 0xff14e65cbc5f99a588c63f92f3fd17559766587fb34b12fd2fb1a0c4bd6b69c87e7d0e1189641d3f4bf162d7113e58f2fd875fcfd41d0f4ad3632d2b22ebf9389fcc5fe4bc9a94e48a568712c8ba5687a6c4aefe87a5e9fbfc4c6969aa7377b989b17d9f0aacfa5ea59129fc9cff33e979febbdcf861fe872228ed7cafa64ab2965897ee127eb9c5f662fcdf1fea727295a4e87a6c97b2ec693)))))
(br 83 (k 8 16 0x139276a4a72f925d4d4c497a964d54b2acb12229b26afbb99074dd2b4bd4b4ff660fe7eaec9b2baab27efb25f63d195f4fd2fc99cc09bb9e1c1b4e44f3994c305aec593f654df45e6e26e5645d0f4bd574ff464acbfc99f6830a6a2f739f93f5365e2d3494e6964fca4a734be4b8627ea5a575fd9887cacbf52ec6932424d5391c591445217c962b487fbec97d9d2ea68a998b0c25cab5349988a327e94d878cd4650f7c8a5c75355360ed3) (br 73 (k 6 12 0x122cc9febf1fefb0d647cac4adf64797e71117959f68341c4fe562d517a197f83ae4465993fdf683e4452d4362d7f59d074892f30d5d45e564bd5d37da6cb) (br 53 (k 6 14 0x32cfb26c2e6429898288aec7f89fdcd3b62d875ecfe730ff931232e4cb55cfe5315752d76631579ba567da0c6f9612c48bcc5113fd0c37cfed3) (br 43 (k 6 13 0x13f5fc4f20edf20eff2fc658a6cdd3b4fd8617f6326ce61f62f92f63186ab92fa34fd0659d7f61db330f3b62c9bd8d7b4fe4637da62fcdb3045fe62b1446867f) (br 33 (k 6 11 0xbf3f5fc7da0edf20eff27c3daae7fafc6d8cb36ce636cdf3ed0632cbf37d1726c8bbee462f6cda77672af7f27eb3cac95aaf37618bf304b14468637c6bb0da67f) (k 8 18 0x6d124b531c619f65f1073ecbe63e3d7f1f683b7c34e42439b69f1f683bfc7fb32aba8626e46bf1f64dcb3cad2f1973b26f3f6189da569fb0ca658ce62c4db2fd064bd7b57d3fc9a0e3ec5a9326f9f6731be8ba0ee6242889653517e9b26e839367dac646465312c2db174bf3045fe627ea1ab1446864e46bb0c88b7d5d699fc20e7ebf8b5485be41dfe4f97e638e1273214444fd86c99a620edb2fe87611116da4243ddc445be459867da2f351064593e559f6b12567d9a65fb1cfe1b08720e7e17f1ebf887334db4f8c37f8836f88321d7e638fb16a7d9be731326f9f6831067d93665c8c5f9b65eb322793f59e567fb0c6096288d0c61aba6fb4cfe2f)))))))
(br 173
(br 88 (k 7 15 0x1f29b41c4d52dd992da99354b499345574313663137731be558d126cc76348c29cd155a0c3e53541ea6318ab1368398ec691a2c4c4fd435354b556930ad3345fd36224c61a969313252d7eb0cb4935a4982649495a5f27ea1afb) (br 102 (k 6 10 0x135689824ca1b394c519050cc552c497d2648da4975515314d632ac88d464a1142b5a33459cc44584c19c887b063218ea2c5d0f988c345e22f9) (br 95 (k 7 13 0x1be9b0839f29b29d4c5a91737d77230fd2dcdf4da0c5093e4e9361f29b29ac62ed068b18e6f9113f5073fd769320e29d1734506b19173452634517a1aac2ee862933533e43ce52d464ff33e7fd4d43498d10bb509264896e5ab8646fb04d55a814c4712ddf222e28956a6aa622275a2116a92349329d922d4ab709bec3) (br 151 (k 7 15 0xd729c257174187f25d4e6bd8c5354c156d16b9066f855a1cd75398ed3068a9ec6939aea990e8b48c3b843b4d4e9326e96a6a7f8a7445173fcfeab96a35dfac311143dbe1c30d43eba2237b574b555d8654e2ecb14b3f50da4a6ab0860ac3494d632465357c8a737c61b5e29c87cfa4e7f2c2a5ad672fb) (k 8 18 0x1955dd171f6b5a6a7ca2f5f2ee8b8d330ebe3f3166193c8bb16279172f9af3f37c98bfc7f8df43cff4fd26d185396a55c4581698e14c5114fcdf6197f3fd0f91883aee8bdfc4c58641ae630d6b6993f5f0fd88a3a8ba6a98cfc8ba62969f69aa4683b7c98bfeb21bec368c8cb02d354d2326e91a6a96a6359d69935fd774dd073fc55a847d986f922c5acfb49b46605a69191137d8767cf898cfc70c1d371863e53569ae75f3fc28a9fa6f114d4ff4b5a64fd394b496b4d261167f13d3f37d865fcff43e4767c8a1c3fda6a9a4617a49a2ea9a873f27cffac9ac7ea32136bbb4661aa657d774deb3112ce9ba1e6fc8c4c6b3173fd0f751598e98788a6a8b8c350c619a2d3af89598691c451741cfb6f821d366b94f313f5451c335445fe48ca1a46ff2b29aa2f3f3594348e1f4b)))))
(br 93 (k 7 18 0x1073ecfd444a590e6d959334dbaba8a3ed1790911243073ed6a63cfc8888bc855751439aee619267e4f1c2608e1305114389b1368719882279394c5112e8d626cc7ba9172a6c39091757483e7d8f6d8d348483b6ebe7f2466989bbec91926a9c5e424346d484c76690729db69f1c2116a1608f95499254c8353afc90a3248453b6c54afe2248df683b7c95aaab0a925c95260992708a730e622fe22ff) (br 83 (br 105 (k 5 10 0x4bc45193f50f1b49cd345490f64cc49fabe4861e8cbe4565f307) (k 8 16 0x15d45cdf32c6f9fefb1be9b2c61825ccd54b558995897f27d2b43cfb45854cd41752d960f6838e41f20f8b1b536730fb1c8df36942ab96312f57ee63e97eab1f68b34a36a6c4bf4a36b2ce64304b26ce613eac97e73559b65326e25cf91eee63e7461ed3635c8bc988bcad7335d37559f6831be1b4df4d897b2d1641cf96d88b13d561824caad3f05a9aa96cb0da9b3989ca630735c55a7e4ddccfb1186fa2e9b20e8b3ecdb2189ab2c8baac6fa6cc635c9b36cfb41d4c69d4d45e7e5249cdcd2baf8c94e6961f79f29b8b97886cfd4be193f1f665a632fd990f1f287a7fb31967de7c6fa6cffa98afaee8b9b64d9ff2b2fd07b1a4c4e471645f2a694d889621c4cb24e621630f27e47abe87d9d8b1637f22290b2c58b5c7fbed2e1f3191f3114e9114859ac3)) (k 6 12 0x12b49d2f514a5c85394c426c8f95b16bf97e48e86c3121464ad3850d6597e83b7c88a3a7ca4298c5c43e5683dac4e54d26b4950d0db6a32cc9fe2e656fb)))))))))))))
(br 127 (k 7 14 0x4fc60d14509a7350bf5884a962b717b5f29727648c129dbe6b8d769cc4ac9f65f962536464c523a4a9693a569f925136df3ee6ae12b25899aa5a8a9fa6a9397f111a62248eadb652745d1a66bac8d734d4531c6ba58c735d7e4459b39) (br 111 (k 7 15 0x11148d17296ac9633527217ee1284b99a8f948e328ba0e868e1264a7304dd28495889b4286438d78dac92a1429ca4d431368324f235f891afcbd30d621431af1b5931a3aa86bf25488ac7622cf311f683a4eb1cd449d7f5bd0759d7f3917eb3a6b37cf9fc4ac88d6567439194c48d183114a88d385115f90918307445634519695a5a10ed330e22246bf32df683a1ab5262968bf564952c6123e6327da1ac7) (br 95 (k 8 18 0x1fa9b0cb2727245ea64b53949eda3e5075b6e644445e6293a5a31e7239c18cb3293f17c9e4b45f60c8bc9cf69335c83d8c258ee3f89f17d2735cf6a992735d56424b54b488aa72717d631118b8ea70a6d27430b5d5d6f4dd07458a1a7e9ba6b1141c96be62e928b92c61221c9b53a0c60c8b92ec6cf9096b8c93848b8fa84a9536a32728884f8eea9c9cdf92db329a5a9f76335ca208b64d34d71f8b5182588ca4ea2cab8ca3ddfd8f27d530f66b9dc2764a5a84c9320d0e1aefb41cfd1169bc44ea2defb3f51116b274ddc231e7f1aed793d5717f98a129ac9e2f23) (br 79 (k 6 14 0x3249b34c7f2d4c713128511649826998e951a634cc74ad9c324c74a89b30527919ac60ace219c232da663a1c88a1a838da41eae63b345a99a609c263ac432d0eb18c12eec5ac6cb2588892d2aa3) (br 63 (br 88 (k 5 12 0x11109b989073f5358490da489b88b24c12f46093650b84426869aa22b7a7ed71f2c7) (k 8 18 0xfb9a99249b0d532df231263db4ca6a5a8e8b929d0e4251118288a1ef21f26112669a4687c683cb85113049a32cc1186b99a691a1d1221a84a233fb283d95a4c899439848ea223051143de430d7334d2343a244d67f651284d9ae95d9d3741c69cfd5f1986131c91a1c4d22565209691968722ed1ac29aa133f31c439875f27861144c14c5112227e98e89223652ed6421c41cfeb26b2465269a8ea221f2611824d44489596b24451763d232a648eb37fc19494dd5f5fd3fb3a5484a2270972384c14447c8f96094227efb3f5c2888e1ac8e128511ba8e6f232ca9424d722e4c9c46bb84a11bac109286957114496741d17286b69679acfc8ea7e88a6e8ba6b5fb2888cfc91dfca9a2e48ede5ff7ed788bdbf1e284e132ebe9fd9c7ca628ceb43866a2de3dd9e4688e7c9cadeafa7e4fd234b57fc1e44eaa3)) (k 8 15 0x4d54326b0914efb41c53962fd0f283c743361253c44989193854357cafcad278893149d25a9884d654b59e6a296acc44f941e3a50d5f4d470a969ac95278b909514575a64e6868ca4e29ebf112629ca4b530e1a2967334daab98f352228384ac45075aaae63c74bf3f1357da125160e29cb17e8fd31e3a29e225646bd2d671c2b10d3438e1618e16b9b41ae6dacace58ec44989aa1d2569935a98fb619116be7c889592c66a44535374db45287571073ec53b24cb3850e444fb41d355b4e16b8aab5d86a39f93c8ea2eac8bd58ace49c439866b93cda564b159f6230d433eccb1b3439ae6193d4634cc349d6b6f))))))))))))
  · exact (br 105
(br 149
(br 151 (k 6 12 0x242c69f3452e45354f5331c8ca430d0df3353a55a8a8698e42b3ca9a1a5c98f5b28233e627ccf4434c79d9261930d9fa7a3e57d1c69b15) (br 144 (k 6 12 0x276ac8c5a0a46df1bf570a79d91591a82cb09e99f8137e82ac8df9199a8ac1d252a28aa3ea1a7f11) (br 102 (k 5 9 0x464a0b028abe486cc4d12b610247df54d99a2a8f93356d232471f456a711) (br 158 (k 6 13 0xa6a4a93d0545132123a0b02995ca9a548b99a8939757b010c764a8b311356faeaaba4ad10992dd520b726573014c5be93a2af9) (br 172 (k 8 19 0x48d9f232649f2cf1f2a6a4b33063ab4d128ab52e602b289ab7caea14a9999534362a7914531cb91f246a9a958084ad74df2a66654d0d31e2bbb11553901b2ab629d2a274a945495998994c519444f93259e1713a6f84e97b5d0b93cb7e0254d0d31e2a2b49917adf678944a92612b5d694df99ab6a8953434c78a8993e4c9678cc2a66612b013f8854d54eadaa28a8df679044d5254eb4a53cc36f953514c72e47ca9a9580aa254d0d31e2a2d4c331cc96793c0b5264f35d1cc5399e9ab7c8580ab6a8839254df215a599a2a5d15d1cc8537cb9282469f2a6a560237eb6a884ad7461a9edf99a2a6b08533d15839154793254cc78885754d5cc04c333d152f5be87) (k 7 12 0x3248a90d42c1c8a94e41e668f264a995663c4433e6a88b7cad93a5393599bf4a488ca871f29c9d192cf2322153219e99bac068214d286eb014653133d157c8cf9d867883966b9466022e579325198fd048ca628abe72295))))))
(br 157
(br 151 (k 7 14 0x16143484d4d3f26667886a2cab21c68a4298dcd4e37cad2f87b1ff5bd7853916ada64fd2b4b7cb95b426feb314d3e4b35ed4e1930d2acc78aa663258acb1199987ca158d1fe6f8a98ad70adacd8a192b36796f43) (br 126 (k 5 13 0x42499aa22aede2631f4cd41476ba6faeaa321c91a6a9889596d64c5212a4a633d) (br 111 (br 143 (k 4 7 0x8aa3298dd53d28ab0c84cd) (k 7 19 0x22c9b27d5327aab89528eea28c53a5557c5898d6efe90acc6285a99a629cc1b0ac4b28c2a5665698a8b1566296c872e54e073538ce62acc8b298b32f84e916b33bd3c4860262d0c4053a17c671fcad8ce3da869f558c5a290131572cb)) (k 7 14 0x4ea431f306aca430133c8fa5a9894e4067abaab26691f27aaca4301a190151eaeb729a564c5a19435d5572a5155199aad2424854e2ac8c9a29ea6a9d53666246b0a9b3d5652180853a4f21172cd628dbaf6ab5350d1a2c78ab2c87))))
(br 145
(k 8 16 0x35cb324d65242ff4354709d599267fccd1547c21ab32dc21acf4cd665196f8b8384ec954737d07a7851e2d3d8fa2c6284ecf4a327c870ed6629e6b9aca321c435453590d2e6f6b384eaf2de0e262cd59c9f2cc6bacea38f862d727fc042cd3a49ccc2cdfe40a1abbc54a29471f3d8b72f4a30cf4ea1a4cdfeb347d175b0a7acf01358f61be6b8aa662dcaf314cf8388098a6b12c7b6bdac14d4c6b29521c42952a320e929fa2a69b3d486024f5213f4ad62921514734349d678a6d05014c442952a3262cd4f63e1c3254450d8aa6c4064e4d901202a9384d14853a1c268a429d4084fd264796733126549463ca430124280b15724cc9ea42c5a2a1acb)
(br 161
(br 143 (k 5 11 0x4845eb165055f51e4251aea345099e9214f7369b60cba99b5b) (br 103 (k 6 10 0x10715a62afe83dac772cc31d454356610666abd27358ee83d6c16a529cc5f0bf2759aac929599aa3a96a4e495019e93d406429b) (br 98 (k 5 8 0x53623311f3274b42e556ad88f49cd765cbc7ca6268cf432e8ea8a0321) (br 128 (k 6 14 0x2d4286baa6d645356956d31ac865966ada8ece504bdba8e1535414aa7b25222a08bd7ca7e9ac644c91a7c9414d54613254be67b2d27b271f29a9356fa4f21) (k 7 19 0xf924f2109e418ab156a3386a22ae7a41d7b2a45eb35271c25ed6c4c97a70b2c7c92652a0eab4e82fa4ecb35d072b65e9564fd969d1c8ab5ac4b32c7b2194d2ace117a70a749a20e7b2ac2fa4e4eb2cae2e52562c419ae59d6c5991e12c5f49cd749b2cc231c8f32d07196559c29d358559961973f49cbc57986a7d9c4ea2268b34849a33d3a88335c4e9aec5b2cfe44531384928b7cbca388a751333)))))
(br 173 (k 8 19 0x4b64b4724b154444f64b3f464558b629cd615aa72f86e41b6615d454d6a72ad5e7f95d5ad59655254248b6ce0e6bcbc51cd797c9cb39471f2225ea9a2b31150488a3a35e5f614085e8e1358b681a9822d4e6bcbd253f4a09f30714f6b37c629666b09528d2f59a3e7b25e8eb2d3a10f2f0fc6728c7c8d14265f0753c5aa9ca08a388a3a35d9f49d6197b2c35c8758d27979116facd5649c0df43a12579acab538f6839972f0b3968cb8cd042ad4f1d47d721972f47d8e2cc5597a4f8eedf53d6b7fccd57) (br 153 (br 101 (k 8 16 0xe141c9357c59d565ca8a2e6e64558e0a719c7f558d65ed653d33716370bdb1897aac97b84bd17b77b385eabf6365f8e17a4554757d11bbd9f66274b931cafddee6146454a766a7aab28e8eaf44549d519064f94e4ab87164b09359e5e3592f57e7a2acb929b45668ab83b664f483b36ee5f0bd24d1e65daf68d8b09cd193c92a5f672cd563353f2ce8a4eb5cb993dc5c9c5d5594f63a4f4cd9a8c5b57593368f4f) (k 8 15 0x97a7a4aa749ec04cf1730747c3f511478f659e5e83935475470b35190f1111e7b17a6296647c1c514ffaebf7168b16662cb347892b16b195e8f2985f21cf651a5e495110be439ed2fbd897e8cb322a59af76708f28e2292e2dae4552f2caa99f29aa5ebdd9d771976bb3e2cef635db325aee3e511c5dbc25a5e57d1e0e11d4d51f250a635966df28c66a6a7cc1e9eab1313351537cd645828b3f579ac3588c5591eb195e5383906116a731ee6316b9acec32bc97b14bd3341b11e7f8ac6198a6695e5e92c59d866295e5e96c456ce445074971659d0729aadaf6b)) (k 7 14 0x96d3c9ec7c839af2f22a53b0637d5741e8e0cf6fa0f414d5118fa4f8b0a398a7ed3cd64193f18a67cd52f839016bdac6785991f6727e2f67a9ac1e8e30a54c1cad0cd8391f473f4df4446fa6aa6a239b0df2b68288dee3e2ccd75ae4e9b166b58cd4f5358389ea9b2d4648aa7aa69075366b25a786ed5f075fcb335e5e1674f4be4eab)))))))
(br 101
(br 153
(br 99
(k 7 16 0x27a9792a4f946c1374b30e15294659ae4cd2d48ca22389026891a445c29d1666e8e15c99a5a8e14ea243449d2f5c293a33150bd2d4e24bd3d2acbd938ab2f4a38c8a5274225464193a4fae4bd70c0424d662752f5595a4f8b52e49d9e99ac5)
(br 92
(k 8 17 0x712f535424910a323c718cd0452932d13847c8f9488f9244a2464e246509408c94644649e3588c93cde47cbc40a543892283a8ea20e6339c527a098259c51d5427c674a9463cd0dc2931234f9864782c91e7513e4e944a1a4e8ca3a992acaab85267f0c948902b798250dc2344993853a891c225a919fd273f4a99e837acc54a3c27a4e3fa4c939c26b978bd1563a97b8b6cc48ece9f966478ef6352c496ce9fa2e599ccaaaf2265673b2ce1da2ec326a8ca774f518a0cd5595349aa5a95a128ca4e54a94b3af262c6da18b2e13cc048e8c32ac8f1567f37e5e1824ed04f99e84b53560d054d3e59ac5)
(br 162
(br 102 (k 5 7 0xab30cad26a8ca7aa7182489314655256b1448e22a0a4a8ca7a9d) (br 158 (k 4 6 0x262c910154aa262be4bd) (br 74 (k 6 15 0x73194ab5393e39276426ca570731ca4e6b31a4d544539844ec5754956689d42654e7f16a4f8995696628c93ad4b339956cf1c29d) (k 8 18 0x1674d47316a91d74959264ad3aa9156568aca64d1424e14e94e30c48aac39a3c931525395a8b15b8b87624cc31ee564789d5999cf21bc8f11e5b22c2ccce3791e6b048ab1d498a5668a9c4256670ab66ea74cf0b8ad0935495a17a70aa53a7912888d9c22eb6a1aab171079aa6292cac66274a92b4b311a489be33aac8f208b32acad32493ad429d6a568c5548991d4bd3853a79278ab2b4489be5a982a720284a74bb4b13557d433849e58cc33fa763849aa2c5ba5831532b52f4b32ac9d39949264f96f9493264eae8e13e50120f11292aa94d2328680c24a4a864154cbc2b76248ad23243faa2b52acbd276b3398b513a731e9795947522ea716b011117e9c29da587527523ae8b52b5be2348f182931d47f0931fca63871684c0552a3))))
(br 85
(br 190 (k 8 19 0x1a28d49cfd146a5b84c51fc598faa191129f354951555696c1925ba9194a91751893a96b5d0c9db46b1b1f5b41e5e204d1668152b335d433c8d75922ea32b63fa0f2f18268b3483a9f4bdf8e4344b522a8ed9d8f27d17518912a4adc64f93465e2149d2a4b53452a3459a28ccd19b190fe944b5beaea2a5490a19c2b0dcc30ee7337c709524f1c260976961a2609dc5737ca723c7f978b5214a94a847d9c8a9dc9f518a72759b8b1ae59c9fb5ac69da9e56c6294f8b20f3b2ced753c5635c33964549f4c533495d984acaca3aab6756ebe2b74b4bccd9394c2a6962a47f978a95199b0922a6689a92640c050934552938aa3e58b3d) (br 176 (k 8 19 0x1228d384551fcc509d2d4d1304a9ac9174d5465ad5f29a7cd0c8b8d7bdaeac6d6c9dc1e5e45d55a5ace391154952d4c92f28d598c8954d4a3549f23e535668992b266c6466be43fa522a968399063d9dc4f14e47accb7ab71797b06073214f28ad6547ba92d2a2a4cbece307111535951e962149d2a52a59cc54d4a72759a23c9f1dd478b0d152ece59d6f4bd4752c6bedc9f4ecc5c5d5b1594f67d4b5ad3b56ebe3349f53e4e5312545d3188a9aa08a9529f309101275524d4fe7e98b3d) (br 204 (k 7 13 0x56d432ea97a7a9aa97a30eea5977ad94e83e3c4f52f2d4a93047f3bdeca5a5e4aacc9ea6aa1a7c35ca74ed27adb46d7c5cc68d7ada97671435d6b252a221535963cacdac8ba96ee0fe47b472f141b3b1ea3254b22027c9468d2a4e13169628d4b2a61228c7ccbc7ccf66b8b) (br 211 (k 6 13 0x2cc4fd0cbda976753d0716b17a965384f0dd771eccf1fc3da3ecebd84b5dd3b53d274f8a0a769aace794f454a552f5996b25f4352e2f8b) (br 218 (k 7 14 0x28e97a961a2731fef6771433bedc93e3c27abda96731fcef6728665ca7c792f4d746a794bb393ca7a86b3a7c9792ab345c1cd3b3da62b2868a627ca34fd2a6961827729c8f1fe5e49ca53f4a99e8852a52a0fe47d9c4e8ea7727d462759a1832f3358b8b) (br 225 (k 7 14 0x1a320e53e3ca7ab36727d5b5ad3b0d749cdfadacf1708ba0c7b30c5393e29c83478f7b32969e99b2711e6b966a7d0c9e11e4f93c831581dcd753e861593c6e13a6299e7719e5722ea73987533cc54f495338bbe3c1368cc359c3b27cff8b) (br 232 (k 6 12 0x59cbb96707131d9a4f4353ccf86e61aeea7d2cbdb1e8ba0e4fdaca7cec98a2a969170f9468aa709ae962f6b39ecc2a1283a2b6552d17979353f4c52967a182c529c9d6683f91f671dca7a7d478b) (k 8 17 0x1fc4f4d1bd92f52c9e99b7b398fe5dd4f519dc286731fcefb70e6bba4f8f04f79697a96731467f3bd9ca1893ac7cb33d4b30cbbb3f5b29f1e12fb19af432ef5bd1a9e4bd5b52ece4f14d50511ad983a1ace9f2b2a58df9792ab30a0a22d74ed27ad9114c6cf1709923c9f808fe3059e30499538cd4f58a23c6b19c60946cf222679fc3fc047e9c2468fea719a9eb14921dc334e627a9cdf28c6b1468f18a671467f2023f99e2654e628b4222f45ea3a7092c70a3a5d296b5b1a84c444aa5e66a974719e62cd4ca0d6671fc8b87683ace3b93e3fb3c9e99ac5122609be3fa9d02222409229914b4bd224c8ff0909588aa43f98a54c044751a54b44bba6aa5b853b8b))))))))
(br 78 (br 176 (k 7 16 0x314b50c567d2462a4e8b8a514a56d64a3336322b3198a91192a3a990f28c99a4aaa48ea2a529664551d334955496ad11411e44ca77492a65e4ed1751a6a4647f07f8c91a99346b229254cbd355644ca8f4b0115954cf4ac959a4a4a0fe93ad4b32b4cda09175452588c245687924c9f6294ae1) (br 197 (k 6 12 0x141225512a42ccad316829a83fcbd5d28d7b010ad29cb5314a94ca2e3ac44549665ab44569525297a62b84549352f45e933598089960d171d6222ccb56894944515465c36f) (br 204 (k 6 12 0x26b111334117a6295ae12a4d114197c2497aeb192542f602549a33d16a6195a629c25491d45525689414953526a92c8c8aa4a9a88926547a5808a32032f2a632276a0cbca3849272a5093167b7d) (br 211 (k 6 14 0x4d5592249ac04a9286a7c44d119e52a0e8aa46e1202889c26884c90244c44a916a59952d125e51c04e1d2899344a946462b84724454112ae13464624b2f28ccd849093167b7d) (br 218 (k 6 13 0x12557622a0a65234f44c99b092a4a591597a7a236b30111a3f9525ab444ab840eb113869253d439a88ca1299384d1a08bd928a93467b6f) (k 8 19 0x2ef4119e8b8ea24e3fab4b32d4a4b14ac8e5321d5255651791c453d12748c241d49588aa48b94aa0a6a5e92f5664626b2f5644ca8f4a2f47f2a6122a67b0114a549665ab44518f24ab84465594f51549532448a521251a4a9eaf5590f248cd60254862b3d8357c7545e221fca92ccb56894944515465c36f2b26b9592a4a895319344e124aa1c24629527085c54aa249612251165391e496ce4fe86332b2709528c904464d1425323aa76709ae5e5652f1092f4a9acc64f240499464e11865ab450951849d5a61c44d166899344c59ef4450e82a78e14ee9252ccd9a949929012a4d19e8dfa46848bda4a4a9a9e450535808a72b622549a2464729187f2a6132f1c29521268b3454a1262cf6fbc3)))))) (k 8 16 0x2b49f2a4a3152993846b84f3456d9d86493cd15b62e14b98aaa3e9348ed95517093d4ca9c146c3539d45a95a4c5551acc335d4e7f0a360992324a542511264f95a89320c9f1bea356b3c7c93b53c5f59d431f55a3e587010a730cc19796a4bd524fa7a66b1436a129e8cfa4eb324f1727d7b52ee6246bd60c9926317b3892a64bd26a93af74da78a6932931ac752f45ea247f31686314991328b8931ad151fcc5df87ca0aa2989157c9a280931405aea1cf45a986598ea29cfe80c26c222e4c98ba51d43a932a6cf480c24a1acea78991d4b3498a5dcd6753d4e4662a62dbf32314599523f9126296b53a644ce9c529674ce0c5a9825493e62a2a53c5c3f9154bd4e62af71653cb325e889a2a0e94a09a33d167092e6b5c8c3f98a8b89945f4a3a9412a5013e5499e853986b5a658318b17c590184d86fa8f))))))
(br 145
(br 138 (k 5 11 0x14152d6d4b52f5cd671bf3d494aca82909227095268a929d1c2909a2384d15495b0d) (br 128 (br 92 (k 6 11 0x1414d43face4b87f479666ac5b52cd73d18a938d61acff2f0e126d2e26c7a2649342952a32b2a694d4952d709e4aca6a174a34d57b21) (br 64 (k 5 10 0x92a9e8b1dc5294654d9c34b0f1727c56509a08a3aeaaa9aa42265599e9529d) (k 8 19 0xc30b52a67aaca9651d3c219463fdfc294b361897670569dc6728e8fa58a3d2f2628d35ae83ca1299344e14b9524bd09445254853db7884a434b07a4be9593574ada7b272b29aa429edbca9e191111a62a64d1384a9da8549c29365d8328cc99467f16e50d3b3fdbf4e25c3d1852757426509a0a6a908999edbca9cca74518b735a8e3f8adb066b1fc90d1c48516c9a96215476f4ee2c4d8fe5195207f27dbc27b160cd2c9ea4261109bea6a9ea4327214a94e9245195222d635b846ad4e13144cab470adca94e95c5496e4f8bd1e491344e1314b70b7565322897ab52a53a65))) (k 8 15 0x1350e293936d12a427cb32423e5219edbd1e116a593da2a3e8ead911386fa324b53049b27cbd2b488aa57d4084ca9244953112b656b853a26c9f282b3384a933521868429825ed04f922e5ec8490b56c9a97470bd90992709f38308ea6b213e67b7913d4d642649f270dbd5b5cb14a1ab6a3a7a314ad26509225211665ab44e14e8d138470a222f53264a13454085ab444f56a4db24c52b428d5a6294a64b861acf)))
(br 149
(br 134 (k 5 10 0x649728ccbccd484315c2649a290b3c62a9751067d056956592505a2a8a433d192326b28ba9b15) (br 99 (k 5 11 0x90a5e66ab69eb1460d7559d262bab64d67a56e5e90c0460d064996715) (br 92 (k 5 9 0x283219eb144b58b5b2b2528619fc9356e5e1693e6fb432cd459ea4301) (br 162 (k 5 9 0x1214649aa329093acf18b5b12b512829a9bd97ab22c72f83a763e643011f24065e406b33d) (br 71 (k 4 5 0x10145480a424ecf458d4e45d3b57) (br 64 (k 5 10 0x17a4d5215455b4f556cf29c2765e66a7ac525e9ea4301) (k 8 19 0x264d138469622346768bc5470b1455cf290c0490cf44aa9697a424ed4d8a9154843459e49a54a7a88a0b34793858a0a724f7e29943d1a0f4b59c29b3e9dcbda54860230551224a9344a1acf014867aab09ea4c3194ec6b98a70ceab6184ec0437d2713d4b55b3e863b202708992a501484d13843e454ad31472385174d6ae9e842974809e521254cd29715314c4cf556490b74d488a6a9d15683b18a624270aad26314a72024ee2a9ea758613b0113aabd447c9baa6cf4c5a195ca8a02444e18aa7a544a5a5a9dc54d2a430120290cf556650556969fc44c9344f9465216962aa88a69e82ecbc1c8a6794860273)))))))
(br 161
(br 128
(br 144 (k 6 9 0x8d2753f2daa522e678dd4c56962559a3af46099e9fa63351755a9322acc76092d5f5174f57212244ad5ba31cab5e98af9) (br 81 (k 6 12 0x3e53f9a94d4d61215af92cccf536832f07335cc397c44187599ac642b4bd67982adad25169a9fc944bcdf496de304b5a298f3129a61a9e9f8772ccc74fe5e53535b3a7b2d) (br 60 (k 6 15 0xa6ad2a0c94a6a83312832711e51549595315071625aab514c71c9655354136a132f1174fe5f8314197a4e92dd4a5a12abd9ca6a6a7ccf4a095d8c94b5153f9795b3054d5a64a2d4c123e6359) (br 53 (k 6 13 0x12d49c3991e56ce15053193a765bd872f29a2de2fcee5f8312730e5e92dd461d9c4ed3f97d64275864c69e56e4f4b) (br 165 (k 6 11 0x4d5273e53128a848d26895b4e8f9535311275b4fc9e1cc6f25c8f30c2e2acc325c8f1298b49c67b0c6618cc319eb323c832f) (br 172 (k 4 7 0x2fa639672d78137ec69fa8b2f) (br 179 (k 4 7 0x3fa6a6056536a12167631cd6b30c9f2f) (k 8 19 0x1354ecf94c5274b44c6de4feb62cc9aaca98e8cadb1cf963d174ff5a534f945d3f1f267b029fcd67a17b45eb6a6a62ab2627ca3c9aa9ab90e693b1ca4a13452753f2e873274b7b0236a5c70a62a0c9cdf0598876f2747f33e6a16e928ba7e4f1286be4e9d90c499cc5b07331edea2a7e56d31939456f9746665488e056512e5064f7d0b31ccb5a7643b78fe5bd3f2229fd8cb1a7f8fad99e4f20cbc0e6158864f6ad8f357174fd7b97e0c45c39d257b4fc398862db863e56b57d8fb1a7e4f149b7897ad8ae67a8e6185ca4a2ebda7e2504f49c862d8e69faf6331614f5457c972a4a128c9065f75))))))))
(br 103 (br 134 (k 4 8 0x6198ae14c5212d4265565996ad118ac9) (br 78 (k 5 9 0x12f28c545122c9274f4f2d112788a642ad272ccb568c844bca34853319090b44c5558a36195ae1) (br 162 (k 5 8 0x37d272429a9759da5f6f2629da4e566336523293a7696d6c68ab33d) (br 85 (br 176 (k 5 8 0x264ad2951912e51a9693b044caa290a32912f2a898ae12ca9eaa2d1) (k 8 19 0x11124288a24992eaa5a43495a496be5191369ab065bef2a384a465215e5470971a294e1346a24bd35b29193a98a3e67b7d0a52452768979545c28c9f228ccbafeb7acec31dc5f49d825bcb7e342559551569214f58bd12429e93144512485322969dad5f2486b22a29acbca3565218cf0c709f2629115a84bb0d4b17d2760ed44b527a88b327c619ae4d84f39d9ede9ee9c62aca3e67a57d655352f4ecf94d519b7e643392e5189ea438f0ed175ecb31786345cb3bf873304832ccee3e4c52d5af8b)) (k 5 8 0x1fa3ea96c13244bdf24cab456a947c992b69a2b5))))) (k 7 16 0x5ea6b092d3410d1266d26ec84939869fa6a1cc5cc9d3b30c56e821c839304ca5e974266327c9526490459d653f9192e4f963526cb8d710f06b78b790d4b2836362cd7ad93e5e1925acc9ad8f94c68f2f3c94d445274b5355959a1933123af99e85ebe5110c15bd614370e4c56e4ed1c53c5e98e55d05177ca7e98cf642c5)))
(br 173
(k 8 16 0xc54045494a5bab24aa2c27495434c745e8c5bcc79ef6c9e8b73265e18c4ea2f465bc1f4f8839f98f632b266e4c404cf2786e4b98e19e8a98b0d2b28e92a9d31d1613aa298e3ca2d5921867a0359c9acc35d0d514ab679194e8528ea3faacc72762a60c5c9572f4c602a32829f8c79885cc94869ae63cbf0626284a1b2f25eb3a7f154f497c7527b19315e4d7125474e149a7449c34b9514c75bee610d2f9ae5bcbc44509344b9434c72ae5ebba7aa3c9c49f16b0a1aa28d163cc56627a4d9af2521b3110d6bcbd474b)
(br 177
(k 8 16 0x16533d4717931caeb32a298f0131623314fc5050d546629f9f2a6c5490aea7ea9b3d147434c798a7e5054f9ec746798a8e95533d1151d3d90cd41578b22b61514c798863cc6e6b685c9669fd860e4055127ecf2bb151c254a6aa8a0ea3336aa3155f86cbc27aa8b1488a4297c044e95686c55264c50da399f2710d59af6435452743e5314867aa8b14274ab5154e4f57b2cd45cbb0630aa4a62b3b7c044ea8a86839acd5625eb3b7b3c384c95361ab7c56fe2a267d8452ec34713d4e93f6f29a6290967c3497d14b794ba3ae4c7b990d21b2d4545cc7419ec93450986cc60f3b)
(br 181 (k 8 15 0x2423c99ac527455b3c62d0797a4301151242acc051533c8a93d1731ce773089277064049d2b863e4ede538bfb46c9ae7172ff3f27d9ea322aa392f16f4ec54c551c4db3d161169fd3d7fbdb0c9392549d314860249d9e49d078a8b0d9d7749e8e25e98a4d1516714d8b4714f49cd749a8e63937010b74e91ea2a9c4ea8acfb989f9ae735fd9732f732e7b311598a7f4f16f3bc182e50dc7dcdbb68c8edfd4f5ec5464a8ed9c869733f619314852f11a475c24d953151254e97f55b3d474b) (br 185 (k 8 15 0x5849d5168e4f6a2a711190a3a4d62e27a98a4e4e29a98b0cdf45d5d97b145164a4d64226a9d2e545494c79785eb1e6222ec2a5e98a4d4793c049ea8e2ba92cbd494fd3d4e8aaa0e92cbd31b798e86c549392fa288891a5297a8ea449916a93b44e14eb3c344e197a6a8ea422430151ccf14ec518a832b29aa3a70a74619214749d51a8e599949ea026798a56535474e14e9cec22c3214be8a0b3649c256b3d2125e56a9b151528c99a90b161a24266a5ec525e90a4f015c859b14a6c558f3b) (br 189 (k 8 16 0x57ca71ae93b3c92a5e938bf470cca7a4d9b1ae1f2bbd1cd729ccfc587383a9fb324e8ea4a24ca733e6a43493a3e4c4fe9e83892c1e5f830d14867aa3a7e4545b9fb3d51d3f9292514ea3aad9929e92a436f18a9fae66a2838b5352543433f0a9fd257f97b0c9792f5bd0d5399ea3855ac286a9c2354a9aa1a64b3d47d194b5646f8c553ec321c987f2434f13d97c1f062429ad856f2ad0d0ae0cf3d4650d11d9e3f8cf4f547d187e9cc7f53aaa20266d8555c9e2cbeade315015cac34f27a8095686972b7dfd873b) (br 193 (k 8 14 0x13d418c74f41c5dd47c5945276fea798e8b10683e4c8aa0230cc7b7b2ea7a8e839cc33cc586a9e4e98e4b519475214bce60c590a5e198f37f53d07218bfc8495c9acca793a37d935753f5dcbf8fe6bdbd9e2951945d2156531808ab31d0d23254a946f3262aa329e20eabd043e58a54c767a223219f90d4f4abc85559d90d4fcb092688c862e27e5996ea71dc8a9a25bdfc14eb34fccfc5e8cd722a516034f157079897f424bfa9aa2a2355146aa84ea776135cb959a7f07434af909c59ae83cc65e4f4649fa5dd154fdc24f56f8b27f0753e4b4b) (br 197 (br 81 (k 6 13 0x9dc049da9cd1a7715070b0cbd2b53a4be8a09e635593f2be86957a327e76cf1afd30a768c9ea76a2956cfa5ecc678d619867ece76b314953e4298b3e8a8a7a593b4fd9f93) (k 8 18 0x1cc39b3d470b7cbce61cd9ea3ecc1328e4591757c57515cbadebba9e8b4ff86c324a8a84ee028a98a794bc9d97495a388b25c979353ca424a9cc5b8dc8ad3c60b5d4e18cd63663b8ceab21256a759e4d42dc7b3986e6ba9c37c675593acf24e6be183d9ac4b95c4bd1592a7a98b3c2a5b74ec9eb3a2e13cb34ba9c4ba2e25c7b2b8b322d67a384e99254982b325c9e93c27d9c8ac5d4e0f2a2cd5314bd9fb314e679733f0a78b917b39160de4792ea71ad6611eb322d67a38a751e7e12eab13270a759fa361d2cac8b798aa3a9f615fd5727e2b9099a19759c546293b4716731e8ecbc0492a2e62aca4962aa727e24eab27566cfa5e4c33d7753d16d1a7e59b6633c2ce423fc05153372683)) (br 201 (k 6 18 0x22a98a029ad648aa02a32c2a491551e9e404c5456ff2133490a768ba4e090a4f79498c65998658487ab24f652ffbf243978096126b254c50d53898a4d9729e2a24a93c05156784968a86d9e8f4b) (k 8 16 0x5dd6f514c72be730735399f7f14f4f1073989e55e425fd079792f1cf46430b941e024359e45486a9c9f8df5750dabaeecfd1a8cbba7eafa9fc3098d3c9b35d3b6ae022636f8a8d6538d726d3b67890c04c54552f4ec6ba1a18b4f35d56cd94f318f6584bfc35455be76a72ce6b3464293ab0a8acf2ce9daee93d1d66454cf35c54afe6baee0f24adfe4e23b3d4569eb349d2c5bcbbd3e2edba7e5dc9799a45dfd4753f464d48ea6b8f2cc9ac5d5f24b7724a9fa6a9893d594cf8ed9c49535b7abe868aba9a7ecf5254fc80cc535b3e8c9e9254c6025bd778ad3c2aa98c065e9e9554c62a4f4cf4563b7f1254e956868a3c9488b0b2147531436ce23b3d59490c0515a7ece96c3)))))))))))))
(br 145
(br 97
(br 143 (k 7 16 0x45a874b5ac9b2cc50e828ea4a3366a9ea74ba9412f59b282a3dd51651ace66a7a59ccd66d3d4d888d04fd5954d5553da58cd5d54b454a6a9ea1c453d95d4c9584953635a2c9998ab354d2ba5850d6309ba9314ed9a9ed14809436896752dc2849f2b9212689c30d) (k 8 16 0x1be9d3fd0d2668693333f1647a2c4ba6c609fb3b29697851a6cc5b1e9fafe2cedf4b1673b9e849b56b78d77b2de49acc4d907171363fd4e0212e9b6787b54c12f7bdd86659b269ba3d0c316de3d92f55c8f3fc47d2c7b59ad65bd472cd376706290e6b4cd7f17121cbd9ea2a99d2c35a2aa3a673b59835c05154cc8ba2ba32cc35a665988ac95113f47e97b474cf168b2a60c5b7a9701459415b62b6b47d3c9999e604ff80a2a1ad452cebfd4cffa59433fd452d93d455360ff01455453da7686b5c7e85bac53526cfd3589b219121f290ac4fe29a8bac5265b47ca237f27aa9d24b91069ede58a444c13859e2a55d18a68ae435e2ca697aff29639abb5333e024853d4944f54f537563f99f534362b2b))
(br 77 (k 7 14 0xcd09d8f89d35d3f8a8bd80adc406b68aabc688812750d0ca489cc97455624450966915529451cd6f434a5649092750d56915243450c9a19cc9d5eb3c21d672552651d1f5890d8a9314051113245ac4a0a9298cf52121d8a5e9ba10d8f8d649adcb56b8b71624ec944ec45a228c2995e42946731467e95a9d24268c359eb3) (br 73 (k 7 19 0xdf33c2dcd62d8f654d0dadb5c33cd72d8c1358f645c1c8f0af478b15c96327a5b2025c91e05876258991f5332d95f4b15f7b25e5bd6c4ea2d8a6f9ba0963dd2d2b3fc16d8ab96083d8b6b76b8c94ac64c3490a759eb3) (br 69 (k 7 14 0xa12b5024ea1b0723c25a99244af2a58a47ccf17a64a6649462c1cdf67d4c839be4cd1f33e8a9ddbce623497aa423b2f4f5214c96ec52f493891225fa62b3d3a314264bd6299241d2568ccd2b17a688aa62a6a5b8b11e4955bef71f4784e9325abf5273252137c54a428fb1433e5e83b461a0755b91a54c549d17b014cdfeb3) (br 89 (br 61 (k 4 7 0x21b1513527aa9689725ea74689725e9af01) (br 149 (k 5 12 0x2dd2f2d9be772bc6725c8713d628c5ad93a2e4dd306028a9ac8093a5ca624c49da2a1b1f13acf) (br 157 (k 7 12 0x1333151f16eab9be7e8d1b7a745893a3e521629573054d3f602b910964a625ca424858a6b9a30d0588f24f92a5bada66ff28e9998a8f9154ccc5405fe314d73461a2c4fd305011bec55c8d73f53a6b19e344cf6f8c5839017e8ff2e5824b) (k 8 17 0x14917a6798a9d0c54ed4c5b9fa5498ab91ae6798b0d1013149d3b87735e66578b14b93eff18a6f9ba649826b91527aa0a631f25945276b6314b72a55b18a54d9d1fa3883a3e6bd4c9a98b4527443ae6660e6b791e5ca1ab12daada925cb14a3ade5cc0456314c135c6294f58cd78f92c5c90f5b0de518c543ccc56d8a649a3471d87312d6f24e7ea8e628b1445212d8769d67d2c10d4292a4f92e4eadc57ab3432ea43d5ca184f5650d46274df28e664d52743420e994eb14b72e493b7c9a96edd18a8fa2ac935c2dd72c10d72be8acfa5837ee3ab28d3360c608b9274eacad2c56d07629be6e982649ae992968693a7f98c871461af45a5b3f1621290c3462a3e80ae41dcb72bc9f629ae9d20299bfef66b)))) (k 7 15 0x15b4ec9dafecf13b1ccd631aa61ad9e6fc7c2747337e3e7719e15a60cd4631fce12dcd616e9d434ff2d85ba750d1c353ad9013d94550d579db5ca98a6318cf2d8d712caf5bc7319e8fc34709a29d358f627d0d2e6770729635e028aa3e8f))))))
(br 97
(br 149
(br 153
(k 8 17 0xb92b2baa963dc448a99abab04a5a7a3dbf488abea9a6b250a6d4ca699aff31ca99ffbb233a788915465827e8c15351592a3c574b1454a923254b36226095d335153fe4a2c5fb6b11e4ca4a2b4fd0ac3d58aeab3a7a11e9d2ac3730459956c70f655abe96296b3c44e65d5674f46fd3dbeb167fd2d0a57cafb4ec7d2d67db888a4a7e925a58f93250a954f74a52d674f4b15486946d31cbe47c45253059b43085232b931419a431dab51e1726e98ab52748ba6a7fab47b172479fcd64c4c14547d2244aa3cb95585693a3d956529529513a559ac871353760298cf45e952cd418cf1833d52c678569511a6b15633856358de54ac566df)
(br 143 (k 7 13 0x10114b5bbe5312d6989535354f13621dac296034ba0898dd54d5ae763353d9ab7ca0a96514c72e69a466eab5b04be9929a921b185bb0b415353b4d4e612ad99ae60d0697432628cbf42569633e829a8e15353550ea6232cf1934d3858f11) (br 138 (k 8 16 0x3e51737ca8a9f1149452e228b93d4665e9d92f37d25446fa2b270cbd173e4a5a5f11da8a5c45174bd3b232609be92a237dd389da969ecbca4c452553732ab2c65993645847afe97d2c7ca234d4ed4fc185593c3725e63d9b5fcfe4310235abc478ac4bcffdb15f4b09ea665eb59193851e929252cd6e735382f92d4f51ea78ca6b15c97a4c47a9caba4a9ea766fa9e9dd58f9276a4d94e15359f531922b5363449b325c24bd6e8cb1c46521979bf0d) (br 128 (br 84 (k 4 7 0x25e9e9fc930fe9b2cca7) (k 8 19 0x8f31cff2ae432af7b22c4b5fe10c8ba298e5ca423fc8f31cb9243454b92f4449718e55d2e430b7445574bd8c8b27e045c867a5492c84874be944989796e6b1fc6e8be9329f022e497d29cc2655a5c822d5a5a91e68c454d494b73f499133754a84b9665399f8b16e39116bdd5d6233c8b1fa4ca4a73438fd9ed745998a1565f6fc471bf58a7a68d2a90a3c6ad0ecba6cfe2e4c516a4eaf645a428f0f64788e29efc4851e29890a3c5f11f2e439fcae3fc8f2dc7310c5ba2ca1a76a789aa76afab1694e91e7f9fc1cc8e47efcd618e9b1acb367b7c978dd4993614547e5c3898b832b850553b3b3e97967c7aeea7eacab2ee4c69f83358ab26cb36784ca5cc12bd4f4b)) (br 158 (k 6 12 0xa72e44ed622cca5304a7a0897d058ac911719f4192a8697892a9d82d1159588b1549a2214c1648c131d12305262dcdf6299f3128633d416f858a826099edf2de6a98be44ee8637cb7596ae5064b21) (br 103 (br 188 (k 5 12 0xe1232ad26463b054d149bea9a63c450d26aa0a428c9c2aba9a9297d31e222acc7609a351) (k 8 19 0x1414bcc1344979c260c65214c419a279be45e2d4b558a1a96ab408e14658f1129a6fc34909a28c8e1316b1344c1558ad304dfa98c14658ea2a1b5125e8ca429297f35ca7558ca2ad022c76522d4ba297f2efaf63a1bbf0c155b325a549464f9a99315a5494658ea28c1264ad1665388b52d56cc91963c46ca37e1bb52a250519485254e8d1384c14658e26525a2a1bab1c2465574c919568c760a9a232c78887ca1a8525c5697a1ad6270982df576a3a12da53a4a2a335534a8d051948525be8c13289aa828ca4a90df50223365a28d1464c1638df86e5c30488a6b8b558d14658e496a6a29212222594aab23290a628123290d1468b1d53b2a1b8d23218adf90a9a9894b4fd4d31e22444c134492a236928af9466a383)) (k 8 15 0xb9374d729c9b306b34fc1acd726ca7a58fd398d73250a4c6ba548576f8e42b65e5fcce2bc9d1cc7ca155d478972a4a7b59836fa1a8724a8894374d734edab358d72ba6f8df4bd16a59af062ba8f434472ceaea7e6b12e9b35cfe3f5112dd2f2a54f8b0a2972559fca74b8a7548d5b7e7f2cc6b6fd5c908a28534911e715fcb920d2623d4f2a36d0e37f1fab9d594d4448526436ab4fd2dd4e5d52f52d67484a5ace5365e90d472e2428ce8c8ca434925eb3dfd6d29658a5e37eea3e64351c687325dab22c90a5b6d0e23350659dfc62d2e369f2a71fab9c188f65d6d0cd41dfcb2a97490ad216225b9faa72e6f2c5)))))))
(br 161
(br 77
(k 8 15 0x23aa337cfd4948b8a3334d624a4bb7f1727b3f3f9264c5352a325446deb2ac43446f97b214453113a668ff2558d1c428b1294bd4b89f9bc975189ec5cb3a1b3f3f825d465994ad1384bd63b3c4854ba4ada6ed0637cfd5cb146ea622973188a76564a3166a699eb12f69aa2f4b4f64a8c8b7264612aeb6b7e42504bdbe47ca6b2196c044858fb5963dd85996cd62a69fc854658868b1d3f6695333d4d63cb34fd9b9e93d2cc88cfe971f)
(br 157
(k 7 13 0x10113a6394a86d1cab28e1b1ec224ce5b98e378f66b0c7214fd398ce378f6cf1212ac6b1fcbead69adbd65589215bc6b1fe022dd8a5ac70bf480ab4c167a0c32667a8c8317d8e2ded799ea3a985b8f67e9833d1832159c7c45ca34eadea2aa612ecf15d56d7)
(br 85 (br 107 (k 5 11 0x572249d1527e93b3d0aec509e428c61b86293ce633885418732f8894bb3c339254295a5191f33) (br 71 (k 5 10 0xc67e91a68ac4bdaca869a27f33420d62e11be70a242e489428fe668fd4b95ec5) (br 65 (br 181 (k 3 6 0x3445ebfb3cc518f33) (br 221 (k 3 7 0x5ee7ab18e65f53d6f) (k 7 19 0x33c570dcaf25e2784e7f0af678fe2b166a7ccc19e368f67ca74c1334a9234a533867638c5578fe1ccc11125c92a63b7c62aa462b34be33c7f5befe45e9f7b09d314ce13a6390a6099757cce2f6785299cc72b95e3f8afa789e99c7f15d6f60eff8b))) (k 5 8 0x1e4e631b3c4e962628996797c3459e449ec5494a3d90a6709d3168e97)))) (br 165 (k 8 17 0x16c7b3262f99e28ccf3d96e1391d9f8a0a8cc66b1264b85b9be4bc7c9316c578e66b19f8b26a7cd1435dbd3a1ed1f24c975c8fd2dc8d18caf1cc468ac971418f96d8e4852f86acc628892c4c59984f09e6f95eb33fd2659c6292f172b93118e2e56d8bacf332424c65f01117388c67e96f3d262c5358b314d04f6f63b6e6b8f9491214bcd70159492a628ecf45156d2e55f8bace63ccc9892ec50c735c7c36494d104e59963335953d2de60d575bd2f35c04c50d71f158304c72bd2635c0466856274d12789d4055f331214458e5051dd3aff1f3da3c6296e25c93b3af628a9323e2e23e9d3fe7e59856966cf24d1f27a8fd148f3fcf6d7) (k 7 15 0x578d69e92a574cd47ccc274af2e4c723e668312a9088e2f95224d332a506574d70115e4b97a2650d59b3c67b5ca9a1a28d8e3796e3d867ccd0147c15a4e8bd8e0bc9ea9a7e19ec719e4f54c8e314cda785b1cd338f9ad061bf0116f596a6730e7471f298b151f35e13a3ea318f331014ccc513dec80a3e4b9ed1e13acf47daf6b)))))
(br 165 (k 7 12 0x19f2f29c8ea6a90a625255543531d190db9b5c35e5e9adfc7e9bf4f1315b9093e53251a025ad824c5fa242c728eb368c9094a5bd4dbf1f14635917b984d4d655a3e9e0f6b9a3c9d97c5353b18ea2709fa6b8f8fd5ac9ac954d12533d93c5aaaa4cbcb3a9e8f88c4bd168bacf736b91122cab0fd92a3e7b24a6b99c4794f55b7c9a85b55dc9b0b49b9888abab0dce4aaacbd6733) (br 169 (k 7 13 0x11e97e2c35d2f358762faac458ab37e9e8311623cab37e9eb329c37cc5acc6b55d9c978d6238a716c230f93054e4788e669aecf6b0fdae8c239a2a548464fdba9ac35d9ccdb59bf1f16f97a4253993266a95bd5d243736b8df29e9e16e60aa270a6b4d0e69a94a3f9214053626d66df27a9abf63f3b) (br 157 (k 8 15 0x1ba98bf54d304ab25e3f4ce5698211d6e264a525dbe1facf3d8fd304bdb7cb70dfb7aee99a8e474592f304b71ed4e0c5bab7d4d3f45cd5e9e18255a9c22a0ddbca733c7b97a3a9adcefeb32429b13aa28e1464a9159464a567a7e6ea6470ab486a8ab797a9a26a98a5b01465fa19e54a66449628145582d72ea5199a9e8812e4c7608c71166b12163a6c5317229e8c425311f67a90acdbe5d4173455755554612b0a0298a6ab14f5fb1f) (k 8 15 0x2a492a74730e68f2e41e53d15e6b2553a37ca921d722358e7facc5bd1e23cff6b84c97a8f1635191597b5f164bc97acc4f6bab7a3ece2de8aa3c47a8e9e5047b8fa2c5c8e16382b6ce7e2025489f89f8b21ec2334a91b68a5ca9ca8aaa5398a8fb384fcd71f5ec832d94d18e8345821d4647edd2f5cd1f2faaea8ac99536710e15cfc45acf7b6bdac0ce47a2d174188a9f38b1d96b3592f5986b0d627876a71fa5497b9787e1b58b6f8df47847b7ca9d5acece18a8f35ca329e9eab))))))
(br 149
(br 77
(k 8 17 0x404cf454314c735d263f99e16c7f538df19cc64191533c861becf19e831fca7e18cd31ca733e961bea739d4c3dad61f91e26ab3c46ae33cc76f8935b8952c5fb630d15894b59d514853d628938090d20e6facf7b2cf632cf931be4998f4b67d0c325622e58a2e4c780a2a192b131c63c54445576897b0127ac5ad8b9172c52f458b24d726a88b463e0fa5a95ec53745ab1cd749858a748888d6f95ac707b6fa4a4c8eeab4359eb3)
(br 73
(k 8 18 0x1727f93b014c519287211217f93b11057d7531478fd5ca1ac9152a995e2d9924bdfe3f572c11924eb744aa4297962404a523480a2a6283658c469a2229ad2d3d4bd213a8fd24a7e99d7f1fb2f23d0ec716260b5c4453a8698ecf090a33534362a45531998f94543fe5ead11597a654d172a6942b71354be0298a43072625ca32fd1325487353ea6448892a499da8f9454892cd0716a53bff4e2c4cd487323e4992a44194e43ac4cdbec458a4cd3d2fa7f8a722c7d266ca20e3b16221162552e8551634d203436369e53d41163270f4975a8832e512c56094a2c5150839ac8f29e963c94358a42c57093d0fda4ab653b14b32ddae19c85535253053d54c49d825694c266c6259ae57cbc8a90b0725e9aa0f454359e11119d2f62942c127a58bf459add8eab)
(br 69
(k 8 16 0x62a9ccf08c5e99e5f19ed711518a4f978c74345d13e7a0d257b14d131d621bf831fca7908c72dd2a830c54194e29c8615e93a0d9e530c506c629fccf418c12b4852dd4e29d1e6b95b1ae42a9c609be93b3ca7530bd317066b94e29ea6731629e9ae1dc5359cd729ed63d8c5344954788a9e4b11a26baee3fa1c9583ccc46a325f44d444c9628469525bac463a1b1513a6397b0122264b16b6324549fb3d11a4ea1b1508d2ac872bda25ec0443ae62a97ac55388394e4beb75320ead94e57527a9cec8c901274995b8c16fe0cd6344dd2f495464d72229d324326a68f119a09929ad148c992c74363e31c689ec639a28f17a7e84e9570129d8b079985593a86b7c5aa832518b074459eb3)
(br 65
(br 85 (br 153 (k 6 13 0xce3f952c12bcb92f4c718e42b3c6898eb10c73169a37cb1a1a4a7ea0f3d0b163972951f28ca62a08a1a9f8b54cc7889fecd) (br 57 (k 4 8 0xfe9910aa7344df2f48ab34c7) (k 8 19 0x29c7f63c6287f2bf1a3350a3456263e0da319eb327a8099f4319e2b9a2479113f425cbc8f538c5334d11328b9a2cf3f89791ea715d45cd197a227eaaea187e7f218c5484951b93d2dcb927acf2f4cd255be3451733d5e404c52c4cf63d8c5892a33d156694d9ea43db25e434c6d959a90927135b2a5a86a43631be9390d9e25e90b7c6298e8549ca980888d354f4c5498ae4c66ac61f4d12869937d9e33ca8a7a6b6ed2f58f2e436b624ecfc995b33d662bd0d20267b7c6fb1f0610d4f7b))) (k 7 16 0x25f5916e93d049ea67352b68ac444892e54b3e11a5b932a722a6b56e5e2dcfd9e91190b14a0a229a8a0a22994d48d62b7c9aa22dd12e5793a6faf4478f95cb048886f345623451ac70579ec5b54d3a63a1acf))
(br 61 (k 7 13 0xbea735c770d138582345725e846a9d156699e3448d63ccc6b98e7318e6ba0258cd72bc5310d3367d0c4f5a26b97a1927921c950d154cf54e4d5118f8c74362a11a8f94a4ca822acff88b444eb744cd4a2de22c72f60209097b7d8c8d13191a9d0ba2d4d146622ab192c74359eb3) (br 57 (k 8 16 0x101524b9358b72645558d33538b73f483cccc6d0cee44b144c9215bb84df14e62af46296a5e96ed72a6af89dc1ca5455322c4b96f96ed105bc04d662a2a99b1c588a5d253d2e58a8a8bd3245cb1442aac5b9328a93a8085bc04b9629af06172889624895233f014f5654cb14479629ea2a4c8911ad6ec918a5b952d11327eb5d4e18e558c52768633c44316228f232649726e9aefd17a628f99e92adf16d2e58a6f9926bc1e66294bd3e53553490935689af073f44658e4ec463eb3) (br 89 (br 85 (k 6 15 0x8f2dc4792e4394e5c88719c33ccf4e2a912c522a222992258ac12f44b92254927464392a5823056a5b9725eb7c21c77c1ab617cc137c6721e66c735c294852d4c735886a14c72d4eecf) (br 53 (k 6 15 0x4f51f09ac533ca699ed390ea0a5e198b74bf0625c879db1c0ce876396e53d4c4c9927e94a2556eb9159589923f682a6c34bd8b6265be29d6ea993d12f01a1a66ff1a25c899235356298e9d) (k 8 16 0x27a970b77f86e6ba9c2de8288a6b1f0b9274ee25dff5b33c1dc974e91e3155b4cdfe8698c7f98e8f8c719d1fad99e454df5753113a9753cec2c43187f334783f8f99ead8b715e8f53d4c5892e5790e1bc97adc8d294bd14b2111e5e8be318de3fd0d3bac49511e23d5e87538a0ae55326b451bec74363e2c49514b4d11e6f8cf5f2f492a227ea0e879989d31d0d6792c2dcb619e9993c4331c1557217a9129499275fe2949d6396cee16d3310cc12f458a5ec915a25b7cc74792157853306c988d2f59325a9d5b47d2e10d335ecc725d0e1b0bd31e022345ca6499a3eaba3c999a24ca1c8fa5d624048fae5491525791a3fd1f4bd6c43a7b3362864c34b9085259fe57a3c325fe26572869dc8682e8ca2688e7510c631f55e875386fb1d9e2b))) (br 153 (k 8 18 0x6299c573348386ba649d254ce7720e871012d4856288535dfa172c554a3ca720e6b99e2b8be4394e370d1478cd33cd1a185f21e0e7f11e1f87723cd1a188f929fa4f0ad27aa7608c12c5722a59a29c9d5e99edf15a62b1c668fe183a7acf432cf6b1425cb7c62c1cd62d4b9464fd234bd33480972c5478a9c1d436b8464e12350e7e9633fccd3f8d6df11e21cff931feb1dad075390c10cd63f8ee1fa9eb152522292b3488952d14788f19c771f87f10e0e2028f0d6a741dbe13070b1e02286889fa83d2ccd4f58a3f4c506296c57195073c8be408ea871ac77538639dd9e530ee6b8cd2d4c524ad1478a623c7f338c114ecd2f4cf6f89a932a0dde0e63) (k 7 11 0x569bea707d53a3c635352c54e2f4cd2f99e7f07f6299a6b99e1fcd714c6e4448f4b9dc2e58a589014f4633590e0864f1ae8f37c21b263146b2da1d4e19aa73f8319ac7f6783190c1aca72996eb7532fe838ee2c4c5296838be3bc0420e43808ee3fe4f060d1a8acab13143051e3bc072e15e49c866b58cd71dd9e0af014f418e77b1b3ca743)))))))))
(br 85 (k 7 15 0x6c65f11222a922441d1653ac453d2523a4f923434c9114bd43478c5454a983b4462ae425ebaa7a5899c44a2d8ac12f49ea5e4bd1a2a9622c5522b727464a9609725eb7c49e5e3d9196f88cb7c7b3172fb38771a288d8c8cc9e8624b8b5dd3b83b3c3387e438b13052511151e4eb18e7433b893d0f2e222338f660d0cbe316bb90e8d316ce19d430933191a8c8cedfa7b1c528ad5e96a549a2d7) (br 157 (k 6 12 0x7faeac10e65c93a2747e299fe1ae7fa8f263dbf48ea320d8c7359192969e8f959adb7c5e98a5c9fe57d8e47519b98ff6bcbc4d547a2909454f9344a9315354e97307) (br 173 (k 7 17 0x2b31150424e7e91a56632849a27b2ba5b22d9e6b8794f58a5ea743f527649be5498268897b04fd37cc962ae46f94623497a3acbaef273d862d3456a1cd64bccf28d16c70b14f4956f87e57e869794d21c9937cd631cc9344f62a4fd2f516ff) (k 8 19 0xa764952b91ccdf2f4d133c14f2fb0a7a4a8ba4bd87689725ea7497a7ab3b2ec5849d34cfa1a3ec70d131e5e43bfc47a0ea78639fe8720e992f4cfc58a341d2f20e872f483a6483a4ecf25e8385e92d1f7b0a4d9da365d7397a0e33d461be586f5ecb3b2eb9cbc4794ca3c19453fcc7274cf47d073d87b3fd263fc8f41c4eaa48cc543dc9f562debbe2c4e91e6396f31c87bddcc7ea22bdd3d1f13a47c1f368b095184752c45d4bd926f8c16884b22cc96295951d3516593d0c92c1d672231f2234fa2853d7725a3ede314d1135689ba29ccf6497a3f50762d1453c9635dbce626a2d9628498cfd234565414d68a2bd2797b4467b14bd4e93526b4f0f993a9f1f59c2e6aae3d9793b16a7d0ca4b158e19263a4cbd21c7e9a2549ec92a3e4b5c92534edbadf2f49ccf9930aa8f37e4f1fa985e9fa54a749a9cdaf4b)))))))))
  · exact (br 109
(br 153
(br 136 (k 8 16 0x375152ba8fcc521213511ba8f23e7327ea0ac2aca2a56d614fc6da8a429d1baa6a2a37515b0aac35cbf32e862bc8f37e565463250cb9d3663292b623d5732d3f59e621966b8e73f8c88f8fdbc98a42596b25a4b9b3e98d7c2ad5bafe5c54decc53f69a325692db19a08629fb4d56529a58b2a24acaef4d4fea22bc55aee873723ea194347c5fa3e539975b3d864997192b665d7d8949cafd0e6235d614c4adc7d439f829cdc5f9af5b32e474514b1135f4bcbfa185f97743464c59b8df57e5630e3e2d4a342596c7) (k 8 17 0x4ad374c493d04c94846b862cdd5b4ac63c7cafa7e57d0d575691f56c23d5e559865190ad72e4c511ec715e47d1ebf978b7d9d2b27ea325e4797e8b08f438be39b1d962b2a5262a2a42b12a22c58a4fe33410f6588a952a7f35262bea9b296fc040c7a1a328fb74334c7a1a3f4d23f154788f35c9fa9d46334546cead9228094d98aa4aacd451d0c53c64a1c9d9709286d08dd326c224652b2682a885dd045dd84892c2a154632157415454d2b3614dd452825054ac48c52f489acc6491a7ec6b0aa6a6a18599ac8dd5353fa2ca454cf6022ec55a52bf5cc8f2aab3b2c6e9129fb5c9f93f94a8b43849434dc50b7494a873f48e42fd))
(br 145
(br 138 (k 4 7 0x16d3166f1124ecb37d25) (k 8 19 0xd753caf2fd6f2128cae44c68b3709bd154b1915c68b274fe2256c91466824466264a425cb14223414d4b962a74869729b89762ac4658cb37cbf5bc4b98597218a32bc58b7cbfad8c9286929fa6f97eb12b8c92b4b915e9fa4e6fac4d62e4bd222a90bf28cbd7ea224fe4a6fac4ea3f45fd0d3f494df3f909264bdb5e219be37d7e5a9ae5e99ab11be92ae4a94e8a5ab6972fd274fc93a7e7f2569b8b15fb7d8a53d3759d2b22292b5cbf5dca412b7ea4a6fac4205faa92e652515292e64298cf43f481ababa908bb2fcafa58bf32e7e4ff160fec1d5d4b478c332c65a8c65cfcaf2eede2bd3f485721773f4866f01107a293b0c58bf7bada76a1d15be37d0723ca326ede28711504a1a76a0c2501a585f9465dc44bdadb25146df9fa5b1f))
(br 161
(br 143 (k 6 10 0x20e6ed155128ac74846ba9e618c353d463752163d2c9eaa294a424869624307a2b7c35d465d8c72f6a5a6c670f6a32ee2228aa331c94b7e121aea337cbf2ee0f3f) (br 128 (k 8 18 0x2f4b131c8631a5cc31bea323c6babc57b262f1462acb1196c56f8cb26d8e35d5e93296bf9be9f8cb4fcb9498bd5195fbf1be4fcaf20edfc1b7e6b3166b8b12e4c526ec76f86297261b7c418a52c67ec72f8559262b8a6518eedf0fcd7bf8c74fe5e61d3faf95f5b14f64d87278ce30c2ba4221ae4c56f86f9964da4c570836fd6d8e23cd757e5c5fd2f14a54972df147572bd8628caf4fd7a17290b7d3f2ad8a1bec3af79756d8e7f1074ac836fabe13d9331d7b55e9e53d3712c9493ad79f95ebb) (br 148 (br 93 (k 4 11 0x1bf2730efe37d5fd7a6ea7a0c9b9dc7eb5cbf) (br 73 (k 6 14 0x18e2bd5f44d6c49d1236d346595a9715e3f98edd4c417eaf1fc57a5cdf1be5fb2ca376cb932899196a92e4f62fa66a3b5b1c46b99263a0c5698e4e946cb2e52218ea5afe9b32cd728f073f) (br 203 (k 4 10 0x5a56384a96908af93a2449d123dd3463b7531) (k 8 19 0x1ecdd152970ad4b9ba51ac49f946af8fd6f95e8909735e7eaf97e3f5be63b146f97e579ba988d79f84dcfcbf4bcc737caf55da357d6712f2be2230dfa6fd8c4fcaf2fe22929bf7b0c349d065595e3b9af931063b9f66ba8eb67f0418bf2bd877b0ac4d90eb62d9ac51857dec6f8a74b262a32b97b20d9317863d3d2726cbf2bc8611e4b95f7b15f93358c749d7b28cdf3f832e7f7b64d4b17e4318e939be8328d3a06597d4f5fd2f3f4c58b83)))) (k 8 19 0x4454d4dd61515252e4c95050d24e86c2531262425114c50d589112bd1221244952ab17ec7434b9a890d262b1224a795e5f9ae35e0f51cb9112e5094c521c691143420cbf63a6e6bd470624a4c6b6ab31cb9bcaec17e95aee22a097212eb190a7493a1298919212ab434c72e5765053b49d514753b651525c9928ca62324b95d91d4d45359993a6a9bc44b12e45d97ec950531ad89aaa4992c4c92e5314871a2253148507cb9074fd214c706465114c5212e6f21524cc4541464b9b2b1431d7d224992e6422caa0c9c62cbbc0a833517231e82c4ac2a2c86125153f49e633d))))
(br 97
(br 149
(k 6 15 0x29aaba5e92997013ec94901348e2514c73c82ed2e52ac55da0902a8899888af31cbb64a324a545204b132511464a554bf464a5298c552d)
(br 125
(k 6 13 0x973751514665b248918a64a640a29ecfc7b7e828d51adcfe5e44a2aa924a4a54663ae454ac7310b9928c77e9972105192eb1ca67e63a3f19)
(br 157
(k 5 9 0x37c6ed14808df9b98f150a8a331f2fdbe65c250d101ada9e659aefd)
(br 177
(k 6 13 0xdf0af53dcc9ba6c15aa735cbf9789a95797a9c4717c7720d3726e22176a726cbf7e8a585f31e7e31e6e9b1625cafdbf5b)
(br 185
(k 6 12 0x137094a8e7e4b9be5798f150c751c2428e528698efd2ae6395e7ea2c6b8df2bd2f53cbf35eb632db72fc9b35d2612db735c9b2a4c58f8891ec25b6e972bd4f4b)
(br 189 (k 7 14 0x13731697a6ea72fcd70df10d87cb93fb786bd3d37c189753b2c4fedec192653a6c8aa1a27e51b2d92448c94c94f4555226f2926a9bb14bb26f158897212e3f9733f28caf31c8929cbb8c9454fc5194e65cf4d74346bcbd19848495bec7adf4b2bc834bd4f0fe57afcd717e57cde035b) (br 193 (k 6 13 0x1fa5c98e6f8df2e4c7c999637ccb2e5465dcfd87131a89932edfa37d4f477135705f95e9fca51d496b605efd5d55744525a79513166e494c557e3e4dd76495af4b) (br 197 (k 7 13 0x972bcc71be539ae9baec6395e2fc9babb0e8b13624adf4fd965f8bb2bece6ba6e8f8a523edd15262abf155dc479366fa5d3fd98df1ccaf31c3b9beb395e4793697d188f11e57a9cd72ec54abe63c7f274b) (br 201 (br 173 (k 6 19 0xb14041fcbb28e7e57b0eab9bf2915794e6432cd794df4808df55e536129647c851ae7e4fefa6246ba2a0480a129d212b943455d1997a5a98945274b99fe9c9f89fc452f3f54e6b9976f146c7) (k 2 2 0x2cecb)) (br 173 (br 209 (k 5 10 0x23ea32bcbb31c25efd47e9696a6e8ab7c53a9e419365f98f5723f87) (k 7 19 0x23ea319c69cbe97936972ec7f2bcc73862be6e51976196fd4b509a591fdb892a3e96d2d2f2968ab2cbfd5b7c4958f2bd4f4bd4e4192563c3f4336cc470ecc725efe25ecedf52d3622c57d2d7f570bf6faae9791f35d4628a98a3a9aacb9b0d7428a3b318faf08fdfe52a298fab2e5a726a7edbd5fe199b4bda763e965dcfc8faae5de1c7ea5e6584f47d46579164fd76638d9c7d37386519773f6fb0fd3)) (k 6 10 0xa9d1c7cbf35c68edebbcdc6ed3c8ff0c18fa38f97e6b96d9ba9e5308f2fcdfb38dd5dd3fa7a6ecb)))))))))))
(br 81 (br 125 (k 5 10 0x1123d92e8aca42f52532e2a96a8a94cc45897a559ae5a98e47d295c9972124a97a3f19) (k 8 18 0x4bd2d4c51529f5761c2ecc78096264a2237caf4bd1f849299686ba3ec4c1ca525e422bc478de9b8ad2c4dca747d0753cd72be7e4fd4f2beae15e4794f9b26e47a0fb72ecd709bdb9526bc7e97831be6b8af35c9bd199620f1f4bc7f306bbb7cafaddec2953fa78963995e6b99623e831dc4c766a732c52d3f53a0e9793f31e3f4f094cfd7665b5c53a02afade4ca7a0e6b89b53c8f2bc954bcd75389f8f69b27e529534f35e3e41c8898f1f37c7f13f37cfe9b5dc5392e9798e8fd3caf35eb77318553497d18cbc98a7136a794e6bc7ee653cd70dd1f2e56f1af9361d57136df1aeafaddac9b92f4b537839ae27ecfabe6fc1cd74d88aa02a735ee61dcaf1fa8a976a70fe6fa6c96c1c5db5eb76317b37c9b32cfd4d612909374353598a3247c7729c5095a9b956bd35c4857ab90ae53b2e033b)) (br 177 (br 57 (k 5 10 0x202fd4450720ebb2625ca324ea522ecb92f6024bcdf8acac80ade5d8df8acecfb) (k 8 18 0x2bc97959f6b795c6392e83d6c5f91e7d9ae839fc45862a3c7b264ab162ad2d447b252e444fd57a9c8895b4aeae839bebb08ab7d2753d765385d8f6fd12e5dc445d92e4d9012a4b95fb7c96c1eb62029fbf5079d9f68307db1cbf2beb613b4191ebf2bcae41d2b23cd717e7d91e6ba0e833f89b0fe4189e2dcfc259365a9934b0c9a597e3fa2caf5384c578fbb788b41cd726cafad88f1072d4c94bd2d3f1faaf538ab93c83b7cbf2bd76231f63f8af25eb64a49d22c629625a992972bd4e29c7b2fd0737d7629ebb29c41c7b5d9074bd2e2acbb25dbf5b12f4fdfa83cecfb418cc55d2f07e978f6837e85ddfd2f14e5d95f5724e8acad4b8888b19241a5cbb838bf06f5d98e4b9368397e836f90c6bacea78bb26cdf8385fbf57f4445f9af2f0f65a8fe5798e42519284b55fb7d07ad87b23c7e98f2f41e5693)) (br 73 (k 8 18 0x14f59c41d678aa528fe2c90a0253d6794a2acb11625b0717663c7ca70df9f91fa5f1c5dd3d0e1925cafd5e4fc57d2dae53c8b31cdf275152fc65b5e4f5b057e4cb931cbb9f92537e4e18b4b916929aecb23c6591edf0c56fc7c4bc1e97830d76594f47f2613d93a4a8fb7c6fb2c17d152fe4e578cb405af93addec9394f1ccaf35d9749e961966fd6ef649c4b976a0a4e4865b4b4c707a3063aee7e37d272bcd7c9b464fd274b5452ce8fe4e976b0d715e6fdec43ade579af939f9214250110e4db1c659368f9cc8399653a2c6cc2f8f77b6594e972bc4b95fb719647a0e8f99c5f95ed7a5dcc2bc97a5898ca51560e4e15a7eabc4daf67f0b9aa531485969720fb39fbec25f4f57cc72bebb326afa5ae664e4f2b) (k 7 16 0xbfad683996b7cfd2f47c5bdbe1be45afe3e63cec8fcac26e3e57d2cbdb166fa4e5ed2737d2e32d8e55d0726edf5d97f32cdf47d1624e98b1f2627e63bf55732c9fc1e7624e6faec8b64c65a0e8fceed6478bda5cbdb1cd9b26df22c4b98f3bb98df5cc98c9d57959f683))))))))
(br 125
(br 148
(br 126 (k 7 15 0x3fa3e5894f3f0a79fd8d4b2ec25f3f58d2752cbb5c89797f715849154861a5c8948d62c5062d3c8f14b5c9533f4b91617eb9938bf13eb9464a95db2c938a1afca732ca315e5f996519f8a8962b1aec579973f49d124fd2791b2403cda5275dd7a8917b3f2d5c254a9ad70ad5893249d926b996dd1514852b349515e8893150264a821bd35204c94fd62c7) (k 8 13 0x18649a4647946b13e4a58b12fd4b9f8bf52e4e2436312ea6ab69bd2c688c73d95b4897b3f51d0c4dd31a8a6a62a4e52c5ec2b4baa65dcfcc712641c9ec252cc72b61334f35d773f0bba5a425fc9e86cb1ba2e68a1635b3e46eaa4e12b6c551696376422b44cabcbf15e56a5c6b9a222592a3286619434baa6cb9f83990656abcbf126a1aac56e86648b645b2e4f2f1766393d56d43515690a32eebec9935add849aa46a1d344295a65d4e7e15a5ea9b3fa889b2c2a9a82e1544b4d0cadcd470ab264d169617ac92628d3e58929a65d462b25))
(br 138
(k 7 16 0x5445fc1d27189295525651da8a4e264713155156682c10bb2be0e9299693854d69566bec4c950732d27316822a6b1a9695a4e8f24ea9a05995f4a0cdca6b1ea2c9282193518399698b44b0ab254d414fd314de0e234b15664a65c8449ab22ac62b1d372423166ea0a4f616097d18e9b0ba5eb25895b45f97a64a35279289bd44a931596f9)
(br 143
(k 7 12 0x7b24c1ef26336fec327c4952f668fd4bd8668a8c8b093839453d9453344ea5ed151916bf0374cd49a5cc9539463f493294a361d2c7ea3241d6b3f54d5c8c530ec229a7ead6b9a99319b9073f4e13993abb0f95ad7d32535929655c49fcd519325fac7)
(br 158
(k 8 17 0x51d5cabc8450e434b31c6092a6ea4270bf430c9731ede28eb73f2e6a1a47271576493293a5a192b2a0f4598892a634531cab7c8fd32cc1156f909ba2a6e55a66421425ad1461983371970d70aec41d5e9092e324a37e937435579f8ab9398e1f270933454dd0d2acc75d9fc9098e4869654d0d31e7e939fa1fb6b6654332cbd4ad37196c7182ab435768910750d2f3f55e4b9461a3612ad0d939534367e26290d1470c34ab5da4c47506ada6e2acb52a5969794348e0e485fac5262969fa41cfd908c35d8c93155b28a3f91e558b65db0cbd88f2ad865de8c86a8aa35cc25f2d4855f53ab90d56ca2a6e8692fd9b0c4bd07399965dd4c7caa7739f8add8569504839ba9f93f4cad321a5a9c4c82f59662b848ea8642384b12a6a220eb1204e1266821063760f211bb257c8cb4bda29d)
(br 98
(br 173 (k 6 11 0x1732d12f48d7a4be824ed418ea6b1926a8e92f2fe32c926a91a5e9392f49e328e8b132ca9cbe5ae120e4b582d125e8ea6ef9) (k 8 19 0x18c8b20cc348c4fcfe32d3f4b893e4d5e1564fa5c7f2bef62d916152cb15e61ae6969313f4de429aa1a8c890a569bd0c96d4d6320cc3a8aec58d764b9064bccb618af22d26a714531d37909f24be32242a2a1a9bd0c49dcc4de876330ea3ab0fd5352f41cfe18c8321b2330d7620d731f2a6b0d4e2a33f2e695aa291c9d27a108318c93a96936086095b277c85dd2d6318e0e49e47970b962642485f24d52f8c8c12a5193248ebe54d346a38d09f23a9326496ac582475f24b60e43647831414ee4286a9a8ea6a50d531414d6428ea4e96b2cad1c2c13f6a3790fd4bc91c1e42869214be3224d7358c86d4c7eb0ea36f))
(br 93 (br 178 (k 4 8 0x474c1464f924f3114598a3a95a6e93a6b51) (br 183 (k 6 10 0x1374c470a332d28298d5c83a4b3f232fd52d272828ea9a5364a51521988afa59319f8648dea358cc39ba4f51) (br 188 (k 6 11 0x25aa0a3af914260c647ea4693a328eaa64ea1ae128a96cc498a3a9295a324a922497659fa3260e584b92ad8351) (br 193 (k 6 10 0x28683ded6355c92a869bbf54b2972713731eb2b5860d5d4b378b954d61435454c5264dd3164a4f51) (br 198 (k 6 11 0x15925a9ac6493a46f924e96b22accc428af9234b1386b249d4b4ad6354cde4853f4c52749a6a4d51d3f53749d9351) (br 203 (k 6 11 0x9be86f6b193b452f6b1cb54b2972714341d5e5f9073f94d50d07b198e4d52dc38bf57cafa58a5d0e4f51) (k 8 19 0x31ccd59d4b1358c9f249e628919249e627cac47ca74a1ac626f4358d5324a7e9826198e659c2391079fabe5797e27ac8b93e58f12b475f37d2e89ba4b3f4ad4b27ea1a96a315a7ed8cde5051950d45495214c498cfd26385312a66a4dd7d4d54552ca6a0efd64835a974393d44a58f94c5124c4f95893a366cd8d755a8cb1b666310db58c9319574321aa2b2693256ada869fa9e57b0ea3ab137bd92541e7eb1967ab90d31ccd969197ea4e196609fb532aec9b664c52db5a8c6094d13d4f519fac31827ea0f6349ea3a1))))))) (k 6 12 0x26e63cc54d50535262a6c3460a4a5c8f95059a5f94b6b95b13e4b97e55c1da263cb43e53f978974c53f92855b34e135cbf838e1334bd60c849298256a1b270c1909c24d592fd)))))))
(br 101
(br 153
(br 99
(k 8 17 0x27f3711c80a2abf1018c91a62823b2e47a4c1327e9791e9a9c23313e9b94f164b17e16a9323d2b28d3712abb2588c19a9f1bc8f4bf169ba57b309328dbe3169f1bd8f4bd5b65c5e4645db848d5f8c52351e4545c96a4e956c59ba5687156528a69587b50c4b2ad2b27a95a0c4595643bb92bd997c5f97a5d887255724648d5596a2acbf454cd2f4aeaecb92d716732629585298298afcadcbd21312a0cf602176bf14a6eab75f1baa6cbe124a62b270be5bf2f3b)
(br 93
(k 8 16 0x504c1404e11325494e06b529325494f8b1be98d9c6fcaea662da359d07b78af97ea929c0d6a52a4a7c58cf57cdfb3d4ec2730a929c378663de7ce606e9fafc6f438cf67d3f57dae4faee424709ad5d32cdc5f99e2a4a728c9637cbf4395f6ba4e264a317ea71d93e19b8912a5199a551274f92a53906519acca2643797ea929ce7292026288737ccf27d3214adf57d3f33cad709529d2764c90e0e6570e693a4c7b14a4e92a871d4c95f927afade59d370a9c5a873f14654afcde15a5192a87295be5dd5d6cc6b2cf9f0c541d124aced270338ccd651a1d3eb9)
(br 111
(br 78 (k 6 12 0x15a3e94ae1464a91565493b5dd4362e7e5653d2644cd05ba448e11733552c04386029a9525c9a3071a3151671f4fd5594a548d12a57e3f5275a98b11) (br 98 (k 4 6 0x13e61ae4b510766a7a97aa4499064fa6ead) (br 138 (k 3 6 0x17a4f95a94c9ce1) (k 7 19 0x5aa054d1bd23152fd4445494a5193e2872954cab5696a7e919888ad1947eaaca983a4c5291a4c9524f9462ac51aa49f498ab23cb90d8a912893178328e655a4cb91c92f2fca324c86294c114a4c55a93268a32aa3ea62a1b161f53183a4cae2e4a927cad30851986ad27c5caac8d264dd344469f2b5358ab29a90ae4a6ca513010ad23519385f27ea22cf))))
(br 69
(k 8 18 0xad224932d420c9356952c50cec3adee38c56184eaf4c3295ae274a54ae4e8f17c93aa6446dedf90119aa7a2860edea74566e206523349ddbc66947450c522515b78ce1bcdc54ca75e212bd2b4a94e854982d728d1e9f0b7aaec1539924992a4c88ab0546182fd3848d5293a29586242a72649f62888992fd5756f13aaeb148d5a9212564ecf0a94e99e1ed4e0e69b90ebbaaea723c8094e47aa449a2a53a6ead186a312254a776e404cf14e67d15294dc54a748f4f8ad33c549229d41afc478ee5f99eb989d28e7a8cab6839675152920f4b14a62a6a2b4a53799e47a336f05fcb9975ef5e5eee683e7c4d57a6096a5295b276b9295453514dc5af6b7c056d18b7cb0ab699f193173d18bb5abab2af654edec2ada404f9546ab0734ebd93a13ab5e5d8b5eea633ede94d6f6f2f)
(br 147
(k 7 15 0x17d5455f9ea3c23e7acfabe9f12acf2de9d96fb985f1dd3ecba8721024e86b9951aaa578f4795bafd2c4548ae3dcf6bd1ecf8b9a3ede4aebe4184ea3d0e115535ae43cbd6f558689822f9aeab2d4bd16a52a3d9e153554f5194c44e99f435f9cccd)
(br 51 (k 7 14 0x47ae495244c113a48af4438e2b506f52d5f17d2647aa42359eab11e3799e23d072e6cf1bd3b2327e9c24fb792119e379cd9f4f47a41d374f4239c37527a2a8f6ba26e399ae8f346ada8647b3d5fa584793e9fa4d9f15cd730d3b4047554847aa4cf3862aa3) (br 45 (k 7 12 0x25eaf94e4199e47b5c55d2f478de4b11e3793e9fa2a8719e25b0cd7ace5ad6797a6e30ebe26f4b1ae23d9d9e2fc6f31683cbccfcf8b393abf1bc8f2251533f0e13a8aafc5f1bccf1b8d730da31078b50e7e73) (br 39 (k 8 16 0x2fc835bc772249f33c5de7eafa5e479064553e872aabc8fa988fd478fd5bc9f14f5f1bd3f33eee4b173aa8e12a6f20de9f33ece33d012ae633b07cd0d1e4399e3bb0c8aa7e538b54390630d1e4f99ed7033f264be9666d449aa0244d7c3753a4499f43388ab29c8933c50f26b799b091ba5ec042759a64c445f90e5194e0f0a5488a54c99a5e9721d172711563214a4a5015a97a911094056a5ea249fa9a83ae45396ac97e814e8ccdd4a5eafc4c93ab9708499dc8ca0ea714e809123d9064ad266f2ce5f12653cfc29cbf5f13a53afc49a024494e6ba3d5273) (br 33 (k 6 14 0x14e67cec6786f24d4e478ae4b06e5aa7ed70d74dd1e498eec31ae9583bb3c52a32b68d25c9bc3f1528c9ae8f20cabb786f20cbf1b894dcd372e433d37538eec32fc8350e7e73) (br 27 (k 6 12 0x1dc8717c5c9bc21d3a8a8aea968aa9526bf0934557e2e6a1e3d5359d872fadeab33c6b8d62b86b14c9ba0e7320d7e224b9274934f9154a5734dc4750c933786f50c9335c9f67a8cc5) (br 21 (k 7 16 0x33c9d1af4b334a91262ad9eaf85f41ccf2acb52fc95e3d5f0f9cc4bc9f438cf6b92f33e7633d862a6a714e5ca1c831ae93052bf5535375e537268f26ea5d7c4ea0e9d8fc0fe0f2f155c5b5e4d5554c6ce29e0ecf3998b6f0c12f54e618930ccc34ec775f89d30c6b4c4d7438bf418b9a6267cec9d9cd375dd4335cc35198b3f06f439679d98757) (br 57 (k 8 19 0x7b0a62bedcdbb3c3f32eb397c6f4bc37b5d2b0be43d7c33c9d0bf0fd0c4ed7c4ecd4e22ac75224cf335151ae9d468cd8c88aafcc3514bd2e49d709538714a5a97a5c8a72d4b943946418d730c8cada9aa9a7eebc8ca63934793768c61dcebe2028f41c7e16ad768d670de1fc1e5e27aaabf53526f190a329d82e167dbc9ea62aa85f8de67a949d2d4a920ca7a998bb79ae13aa9afc8328e0e9b8179063eafccf0fc4a6e65fbd85f13a67afca3079295bcb94debe0fccf1bcbf28e873f) (k 6 15 0x405025c93ae157d5150d352de9fbf4538bf324ab2e676439866ba149d9af4b182839124eb341dca72267661aa423d3f549c315)))))))))))))
(br 149
(k 7 17 0x9ea5e96b3ca714e3392624a972466714f5750e9edf9014573e0f24aa5d9e2534516d43978fd50ebf4b29ecfa5e4b6be730ae14a8a9574f67d5f4bc6f49953adb1c3f51128a5cc8c7350e9666af64f54b2877b67abebb04ad4d235d95a26d5609d26d675da1d2f254cda295b33cbba595348ccf3151596830c6348e965da1d3d255fadf29e67aa6b9a864a99a1be67d0e7b27)
(br 145
(br 93 (k 8 17 0x3153d1194c992549c24fc8326454b149253d9f11666c9cd70f8e132493a3299152c5286ad95bb7a0c5a2ae9fa877f35cb7d9d4f1d855d6727d3ca79366be7c6f5fccf14f2799f6f49cdf2bca44453227d3f2fe0214b4d69e4f33cdf709529d06fade4fd6da365eaaa78bcd3d97358df27c99a18abbe4fd37d8a8389f55cbfb3ae48c89fb268245467d6d29465c24fe2249d2d426630d0cf4f68a84a424653550e7e4a515c989de7dbf37) (br 111 (k 6 13 0x2742fad88650c9d49cae49d574fc4b93e41947434dcd62fcea19a51ab4bf2d527290a9869fa88b145a95a51b3c7095a9398b15) (k 8 19 0x75334336ae970b99099a28b21534cd0c5276dec19678089567d5d2f9322a9e94f516425148a897555439499ed5c844a4cf6ad2e6bab97e4319a9e8864d8c5435431263348667eac53d43b29216795980e4d2f3f0be4d9294551e2b4bd6796741c61862ad4bd2a652a29721f82f20545378b90fc9d30f374f30626ede8f0c594ade8696fc5cfc11e9d9ac935a94a56b3d2f4b19e10d451ad5b33d2e28a678948cf4f37a1a9714533d2e8fa5827545434d667a5e7e5b08f2b91535ab667827d9e4ea028aafc98a76a2c848ab353d9382944315cde4a4c54051e5f888ad4a567e6c44652a28de47846ad4a56799c83ab6b7ede968b12954d9e378c326d3b53d7e19c9747894a1acf10d67a7456d72a9c04b6c56ae56c54d9f4bc3901454ada9e2eb4f47d2ede14b4eade52cd767927294f46baa667adf014567ea3)))
(br 161
(br 128 (k 8 16 0x157136c72b7270bb9f92e63aae10c7316e4e4f24e49d2649cc755cae678cc9f8c71be4cead5b17acf2ee7a6b24a989255f49393c678cc2ad095e94a6b9edd49f8ac977574fe529d93f51663831beabd9c33c7353cc7948b9a287eca67a37d4f2ee121af299f8c133c3cd153f9297764d5b4fe4e26a93d3c6f2ec399274b976cf252c59869a89393b7cc5a9e5dcfcd74b0a567abe264c53049f294b96f99352c52b3dabab8a799e4da5e7e53d8b26d8e9389393649a5c4c983894c5772129aad84bb3d312ff5b939212f7451874b49dbe12e67c9cd79f8adc9d4f63cbc12e6793bc9a6345173216f94f26d8e4a5314d55529e4d98721426ae27a92a429928a37b7e6fa9e84a5f756de9610636aeb4f12cba9cc9b35e7ea3) (br 103 (k 6 10 0x2333f545270a325493afd5a485828c94b2ed5749d92fd0c51b69652d465d8609ccc598a672ecbf4864f110971ce7e4fd4bab8b52b5be4a5764f4bb4a642f9) (br 98 (k 6 14 0x1214b8dea7a5f4b14bc1ab7572b6498a7b162d5869329ec59ad5b4bcfc545754bd214f4fd31d2641b2e3345a98f2f5fc9fadc9c53c9e4fcde485274faeca6a627e982df) (br 93 (k 8 17 0x1f286dd4a79b51d17e37d4690a0c25e428ea62484c94c5594d6127ea1b3d13f4da9e939ae4853135c98c25273f50d9eeac90a4e49d5d9ee5c1935184a1a88e3492a6e989214750d4c67b83097626428ca3a989fa84a2379262938f94c67b651129f86f13ca320d2e2a5ba0f65ecfd5749e6211a4c93e3d8977d29684a42d9a4df3291ae2ae4b4fd274ed7e0b5499ae4ccfd3b27abe55dbf57c4c53651cfd274f893126a320dbf5b) (k 8 15 0xe6639be37caf8349c4d612889fa93d6c067a7d2c7364ca31477b4b8b52a4ad15a6895309434fd6f84dad49f28cb93358e18e5f95b3f5344fa5d3193a4c28d5b30e7eab98e1ccc36fa4e1569712e619565f9cc5a93edf31c4ba8d266b24e30cc72fc9f2e4a3499d414ac0c9d4156535849c2908df27cc7049ae519205092a5fa24e1a196229709f4bc8f4b8e6639ec5c9528492788a24425565a95a4c9fa54b76529d)))))
(br 169
(k 8 19 0x93d056523249e0240472bd2349ba4e90b8428d7a7092c939be178df0d753d473f49d9e4ea7a31d8a06f4067ea353a04b79fab0898dfd6718cb3a8d074beae454bb9f8cf26ebb2cf6f56dbe4547eb158f5913eb79675e5554c5be41eae06767a8cbb9f8bb2249d63a4e27ecf118bb1773f24327418df19e44a2b3f21a9baecadc9ca637d3f6194ea51575d951262b6aa3153167e93b244a5252ed276791e435555bd2797abe4fc29e5e6f99ebba7f552bf7915590a9a88a8aa094d5165e96db4c1b3e978d69f94e5d99e8ac950d2fa529933dc58aa98a6bcbccf535511978a99ea8c9c9fca53b5053d2ea4cb1725252b7c36e60a3cf8c527aae24d76cf23caa9776f57c17d26b78535db7ece15c5ed51314d75d98f3f09e9fb3c8f33e63cbc5db7e6e484dbb0f2f0d75451592a7a97dbd5f4fc4f64a9fa769bb7e0f4b)
(br 173
(br 165 (k 8 16 0x1272ec93b7cb3976bf33c458c51f50d9397c1197e19ec55e4ce5e45f4f35c6359b25379a7a1a6b93f26c49b5c31d766bd3f46a30cf1aeeea794f33dae17e9fa1c9b17cbcaaa8698e2f0df4fccf118f6bb35d2625c9b126bb35c6653cd72182f93693298a790e86a8cc78306285f4f5bd2f33d2e5f94f4bd6f435164f4c5435be6dcc5638870ce9b53d4649daf7313f53d2dbc8264dd2d4fd2faaace8684f0d649b3dae4fccf12f868bc4fcbfb74b862cfd6f18b4f33ca33385149d339af4f63d375bd0d05f33f6e4baae09cbcc3afd1640449a229aa4a96a6e670cdaa8d6868bdbec3) (k 7 16 0xbb0cf968a98aa8aa313e9bc1d5c55f068ab7c8698e10d2f28a63a8f073f5bc21abb19e752249d27e5f99ea710d70953152630151e4c325354fd4610151cff265d6de6349c63a7e12f60d9e8acfcc751dcc33cc5455576f9363192e9fb2ec3))
(br 181
(k 7 15 0x4dd9e5bd873797ebb4fc8a976c717e6f94f4dd976394f35edec39a3ab98318f4f9fa8c9b85c95663d3d3751e4c2de9baec97c1b26c38a39f94c29f83b78a39fb4664dbe639cd271be63a4e19f2728f2e53dcc3147d23e9e8689b12e92a7e4fd255dd3f066bace40493a4a9aa5e9325e9aa6ecf29c4994e53b98baa3aafd3c5e48f35e9f9343567102c9cdcba9328edcd474b)
(br 185
(br 165 (br 81 (k 5 9 0x156e39cc8726c5fa7eaa96f47af286edc9f926379294759e1b51d47975aaa1a6704f6791ed7) (br 97 (k 4 9 0x5499db716f4bccf4345edba5ca7a1b3f202df) (br 49 (k 4 7 0x93db8ce8b4fc1f60262a1adf09d2e526c7) (br 41 (k 4 9 0x6b05f49d2e6f94f11d0733b6e6ba4ca7) (br 33 (k 5 12 0xde3d926db9551ac8f435b74b9cc672f64dcfc4bf56cb99f2755c1ba4edf) (k 7 19 0x971fa9d9566b0b526cf649d56cf19e435274a50729e838bd6f24a86a9e83cbc6f33d2e2a417a748f5bcab435be0cb8bc5701157154a455b146d63916494a7ca462a3b3518f3f27f07339274ff6e6ba4c4b91e25ce69fa9c24d3b0fd674b91e67ade097ecd274999e9717893a4c9e2b4ab5bd0d6f85ca4d8e45897538a788e47a0e9313a5e95acf3388b4fdae33)))))) (k 6 12 0x2ac1b4349db792735c540bd7fb7897dbe7e93c045bc8b49d06c518e619479715184a2a60cbf4367e0c9b0d05555464ecf10145546a7))
(br 165 (br 97 (k 8 16 0x670272b8d6d586b15cce4f0fc52a3d6f4bcbf08d5a93652b3c33cceaa98f61d9f2c2aadbd4f57d2f29ec9e8dae868478d767dbc3719e6e2deabb3c6796f4751eafb5ecea318333e6ee3b473f15567abe978335364595cc199e7b1dc4f22a6799d1e0e68f17c52b3c58575aa8fd33d2f6284f2ac57478bcba98a9f87e2947928d9e315554999e9e8683d8e6a72fa52a22cf17ece9712f8092992a1a9e8cf3166e31e52b3ecedf) (k 8 15 0x25233d1592e2d671014551d9289731cbb35dfa516ea18aaf99c62aee234f27ea8aca8ac1d0d3264548f27ec9b5d79a794faaa7a868b499e8aecc43aac55e6d3b35c5db366ba1b93b38abaeea7de56735d0d156b39726ba1ba3838bb33d299ba8c5ca1a19e585755dd548f4366ed19152eb555e48fa78cf1d48d18281242a56b826d5f6f8e66391633cbf5de2c2ed8a869b70dc9bc5e8c43a0f97094d54a292f9498e4eb1494a5b7919f7b12f4a58b5f4b835a5ce61f55524296a7ec55dd3c5db5d2783)) (br 147 (k 0 0 0x0) (br 97 (k 6 18 0x17bcdb6ec5afe5195c5320d2e27b3c5f2fc678be671468b2a259d7f8098a8ab7c5bd4f67b164362b3f) (k 8 19 0x24b6f61c1bc872fd4f41d7653ef6435175728a5dcfc5d8de40b1cab9be2e4b3c34c75d96735886cfd5753b2e242b0b8597235513f5191ae86961bc987e3967a29522349913d644057a26ce13f5192ee846794e809bc4fd9e4e94e31e7a81060d457644937678c74de2a8097bcba94b7a7e8ab270659ca765c86a6ecb8df61d57b39af83e18bf25aa290d2ae2b5717787167aba9e6ba6f6f1768a8ab67a8a9badedf2dec7d9a8cb7aae9f98e21a989af51594a899a752249d19ea71c246953151ae98c054793))))))))))))
(br 97
(br 149
(br 126 (k 7 16 0xc12a4445be998df2ed2a2e4c92e86ea9adf35d9c4b98e7920264aa243622708df55c515beb1acf233753394ac4a8af264933a086fd5e533d0adb1ea2a29524b9456f86b56ca7abcbc9a823e5292a4d23295358089ea6a5496329409824bd9219329a888f4bc80b7e824bd23305c21364a98adf29c48dbe8f11f4f4be234b) (k 8 15 0x2ecaf37c544e16fda427a9ddeca9a779f6f8a8cdd3b5352fb195e7f0ab23efa19edf2eea652cdf4c653572aebdada4d8c94689b70b1c5d9194c5296f98229b4b2a4a595a54cbc344e1a598eabc947cb043e91a2c48d265192e89654858b3c973e4dd4c5022c54352d2f9ab7e0237d4d3252f86d1447860a3cced3863972c1ab854ab2f9374c553446a953511e52a6a4f507572be629c3156f92928298b742ceab27a836f95e8f898b7d1e1f2a6b7d320ef3d4c53560c068611555a3c33b4f3714322a8f57ebd9f1565f46747a5263a6ecf12a3b9066eb7c9a94b638bba3ea71f88ccc2e447ec6d5b3e1aeaedf7c8499926fbe69a22af992a1b2d))
(br 145
(br 77 (k 7 12 0x2de6787e2fd6c5bc8f47e227e901456aea312eb7aae1471f35d1e2f8a355c5f2d8ce47d165fd2c58d3bbfaf64dd1f5194ba18a32daae1fd6f33851c7d2f3f252aba865c9114954355d9e1433fa4acf9b892a237f12d3fa8d574dede27aa5d0c1fe2292a87379f91119ea350e3ebb) (k 8 18 0x16280a422437b4fe7abb62c84aaf5b4ec22c836f94628abb28d3fbf98231535a6a4a4853fa1cdc15a5caec8b3f8ae15a5cb7d0e2ec172b1ada769e8c5a5b7c4592e7b15a68a8c9f8a3a5d0cee0d6a325ca616352dbe931cca5a5c56dbea5a2cbe1be6e98b751bf3d41c7c5cd775fd376fa661ec6fdfd572e6a32ae6b50ef627b45425151464ea8a5cd5c6f9b751aae1d94d55d17331156f89d2e5fb63ad8af1cc2349335a8c15c809ed463995b578ee4b0df2ae6fa049dadaa611a1a37f168ba592550e76bf2ae2c623311306668b9b8a54cc978fa9ea185792f4f1fa5192e7098b1f18728d8f5ddbeab8df278df338e64b95f43060b7c978fa867b06ba78c58fa2e968f24ad7b3ec78a1aed8b4ee7e2ed3bb18a291f43a5a66d7))
(br 157
(br 100 (k 5 9 0x454a72fd4642cbd250a5539baa193f4d98afd14e449bac1) (br 154 (k 5 8 0x4f54b4855117e37e42a58b92a5fa99c04cd2862fdbf09) (br 82 (k 6 10 0x46a32549332f3043763e869012a4c16b860c7d8efd0b0be5014d95215b1f0fe4e956bf23a9ba88bfbd9fadf05b603599091f2fe1343) (br 172 (k 8 16 0x8aa6460be48a8c5455323490d3f563ad1827e90d455321828aa6682455c2305f36524a4c9827e9bebd060b5d4f4dc9b50cdf4c8d2435c37d1095892145532549a28d24a58d332ec999775b5cd4e2ee9e26e862ec84a5adf52e6e4948ccbd436b85cb7c854945ca8d7e5d176305256ba6e35e864d97e26c58972549c2bf6f85dd6d4f21ad712f41d0c63a97371faa18be9fa6c4b5314db7c2c4b9385be34546bf2e8548694337cae35d4f4dc9b50cdf4c8a222a992ac8a26edf30460915f234860a64ab5e8d14684560290a64b9304d11fa86a2ae1202869c284a9a68a346f982f92e89c52cad9af3f304c797aae101518fed726dfa52cc7928c7a189bacea1a6c62a2a99afdbe81) (k 7 15 0x9f98f2f55c4763e6bbf48cc940ec7b28c8b146459c2179acb291270a3a9b8f8b3a429b9b9155fb7c608bd5048d26644b86023062a868fd54489234d18495138462d043f682999c30118254c550d1417ec2502304c51c3014550d11a68c24a08a8b7d5752cbd48533808a98aa1a3f61281139151fb0922a86b848d2125c9a2609c3411fa86c74737d)))))
(br 165
(br 161 (br 107 (k 5 10 0x2c4565353db3c9e23f0e4bd8f24c5753c55b3ccea32c29bcfca7a7eafa3ebb) (br 95 (k 5 9 0x2ac7724cc50f67c94a998f94e8f9444d167a8c28c9e28f0e1de7e731923a9525898aaf) (k 8 18 0x1be33b1e979a2a30629dd766f8a324d8e434b907c734bc7c2952e998ee294b6d398e12a97398d63da6e5f2bcab14f518e6579356f8979be711ba8d1bea7bf4e1314cf338df14aaf17933404c72bd29314648f951c7f6e14a51b7db70cf51d5c5198a4f14a224cf33546670ce279cc5298262abc9725825b7db7147571824f1265894a1accf335466713357ccec39cc319c2c725c3618267a8c671cc972bc0d2cf3e58e24d356f8a533d46579ac561825e8f95694ac723e67a5c9ea0262abcf64cc6b224c50fd4baae25cce998f96fb3d568f15a2b49333e7eaf888c7ccf57d2e0ad5f19eafa3e974791f25d5f1dcb625cce57d3f137baa3a4cb3d4612f1f12e3bb3c675d8a5205350ab31cbe4dcce3b8e49b92e6391ecd97783102849269a99492a3a8fa434119e5dd5dbe9b))) (k 7 14 0x37c39976459aca312f8fa9c2e4811ce3e771012de6fbf4b9d455f3163e8f0b0a22aba5f5b23e47e2c88a3f731cf6e098519bf5bcdafc57d1e1294d6ab7311667b278b0c180d6c52c7e5ed70a323c67888a9384f96f98337))
(br 169
(k 8 19 0x23d672fd3719d5727e5f8bf4591f22e5e1071f146bf6f8cf5b0ce4648acbcfd19eb6ab9ac1be519175b5f91e538b7a2daf7b06b9b851afeb64bcad23ca36b94eab13747c6b51890c7dbeabaec1fc2a4853f96c679f89499edfbd8bda027f33eae61d7b638b14046b33d1f5193f094e0efe90d5d873077b6ecd7abe67a7e9b15767a7ea79ac6f87f19caf33d8b5967f371119fb5d1f5d823e259fcd7152bf51b2626cce2789b97e8f9fc672d86b9fccf13d1f5dcfc5fabc419464db1c4f52f4197e4db7c514c94465387ad890a8abeb7c1ad36c719e5dd5d5743)
(br 173
(br 167 (k 0 0 0x0) (br 153 (k 8 16 0x294c90e127bae19d646f95e6b2be678c157ac4405be849fb3d05b6f85f5798f2f0fe679be0f6c8a54b121d3d41841b7d8f5bccf23858a7a8321c8b2f8445be9ea0cd7370892ceb934546459262b92f43851995614bc812e4ee4bcb90b687087424fe7b31c97a2cbe17263cbd912c5071f04a926528559feaf113d87e446862ac3b1c4559727b10c4ea525596e5e1c285184a97e8528d655ac5192a42c5264a952e12e5be4550128a5ca4c9d33d46444fd13b2f45afc1fe227e91fdb976d38fd69e7e0d65dc454d3f546222af13c2e177113f4c11f8af63d3f33d6fab894972559fc4f09e219acb09565b28e5ea718227e5fa3f113f467b05461fc5f47f4e4dc9d69c7e47cafa3ebb2ae864fd6f146ab4a65ed7) (k 8 14 0xaf31cc9b6e4a58f4def69aa1adf0df9497e8fa629ad8c2b53641a3e4751f27b250e158571beca5f223ecd2c451afc5a537b2aaa98d652f88cfc639be0cdbeca494c35114be7eb1d449f9be2f88eb39115fd5c5f92947d2f4f67e3392e4fc4f57d1f5d95e27aa526f5963d356f93d1ed1f4bca3638bfabc249f93f58a6a4d67a37d3f58e5e18f6317c9ab7c58b56b19473f4d97b58cbb28cee2bcdf28d7e4949294b754be3e2edaefd)))
(br 177 (k 7 16 0x8cb5ca6a5f1f4dcb39ae4466f7b13159d7e4bca36ba6eab26e419aebb0af25d1e5197e3b9ae0bf57cdf65e52a8a027f2a27ea42cf24d1f27e2d9213358e4be2d362b288a6a56511cbca4acace97b5690c04c52629aa42484c17eb3cac96297b36908cd37d1e3b97e6bccd564fc3f59ec7abe6fa7e9b242bac7ca884f90aeab3b5cbe99213d7b6ee422aeafa7e4f6ecf95ed51aca0d7743) (br 185 (k 7 14 0x1473f61c4253f3f87b498df1ef2e67dec545be67aae31e42ab11e23e6eb39294dc8f2e57e59d375392f22297afc88b17370fd47a5f1f458cf20267b7c6f9121788f8b66c669be8f26262a8650f173759c214af1cc98b7d62549114bda25cafc4593751b5c4dcfe27a9d5733) (br 161 (br 77 (k 7 15 0x242cf08f33ef67ea42c7094a6e9ad155116d6bd8325e032126e9ac26f6545450763b99f215d88e9337b5195147f6e1514a6f6b3abf21d5b7c5ecfeaf99e30a98ead83156cf6f8ce1accf6386f98eaf97e7f1acb640509518df5dd5c22292decfe3386f99b7b24ccf6385733d2e18a9e97e7f1be6b24cb6274b126ecf51a3e26e67a8d253071137c31cfe6fead1f5d81af567f60cbb33cbf47f173f) (br 93 (k 7 16 0x13357d3f33c9ba4a1ba93294c9316ea3278329e4f1fa6f9ac849e49bdf41de66f92528ed45252ae7ea1292eeeb24ccb93152918b519085cb7cdd314fd4967a830fe51a9e3573f4ccee2953d485071f2ce8fabe4a5374467e3073f4dcbf9fef6d7) (br 85 (k 7 19 0xbdcbccf4f521112588d6d5b265159e8f2fc62cbf6f95266890aee0cb012c51e20f2edf06651b3ccbb4a37ccfd791e33daf8ccbc772fc88cdcd7bd97bc38cd2fcd766ebe27a36a3cbf35ecf3302bdbf3fb2651aa2b14793a628c99468f678b917f8b9993341d5c4e8e66892ac7) (k 5 11 0x25e90abca925c334fe254733358e57aae4ba3c6798abf1dcd7)))) (k 6 12 0x9ee2cbb57d3f0ab03b558b6bfc58a73591662dae5dd9c418df5da226ee9a2a2acc44b7d34d62a2acc44bdd351610252ab21db7d4d2df11558b3a7f112db4dc5cdc4bedeb39bb62d771f))))))))))
(br 145
(br 77 (br 93 (k 8 19 0x2fccf484ae92f3f21a5c93f28b27a1ab55727c51afe33a86988dd147832b7574552b9488aca451a8698cdd2b398cf334c54e8cf2fd6347d9f5bd3f17e95d5d4b2866b97f2786c44889115367e22345a5aae4dd6f2e6024a5378aa5b2512e20e3e4f95e35e908eecbb0ea5d0ca355d7f153a1d9d1f07f51a87376791f33c6d5f8b3a57572bb4319cad6e8992b58afd2422bd1f33c27cc57ca426517e571ba21298ac4dd679ce8a314849fac95c94b47ca1c25114c61a5152158d9f2424846757dbe6f07) (k 7 15 0x4a5151118a93abf404e12865fb442060238a32509322873f55ca2aa69491f4b2eadb906974556222292a86b14659a56d3750c8341cbd6485ac834ee7e851cccd455632ae9fd2d7e12923e964ba2ab13355a296a2a1a4e8e637c1d155cc9097b9fa2a41ec73757b3c2b48f6796a2bd7e19f4322a7cc948fad7119f85894a5495b112d4bf41ec6d7)) (br 73 (k 8 15 0x14f41d1f0a6d710133d5ebb9af4333e2fe9e52d5e52dae6b0d635e86b9dec5f9ae1335fabd4f35cd75b0c16b94b37d1e3260e5b0df2b686ae6a1abca19cd7e37e0e3b9ae7b01fcdab992d4f21aaf5f8ee83a2c266a5ac71f6f86f8f651afeb6b3867a78bf53f4629e938af314aa49d5aaea62bfa18df1ec2fe4e57d0ca1adf4f47d0658d4b9586e99e9d5bc7318262a0290ae462c360e131a1b46732b456a4b290ad83a7483c35aebb) (br 69 (k 7 11 0x3862a4ea02bf13b52d4f5f9063591e57b3c2753b2bd7e67b7c7e9ba569be21a231ccee55cdf0df4ed6d7e194730a95f8ee1d8e69d4360e2c45495e5693a6fafc6f8cf3741d0620f4558d571fa83d2c3faaf154b656bb) (br 93 (br 107 (k 6 14 0x831ad2b888f6519454c6865152d4564a730e131519888ca92a873715a534dd2b4cd88a4b2924a9d070cfd2788c347ca62909433994f2b9214ea1b07) (k 8 18 0x9d896b18e6df13e672b67b1926fa8d431be6784b90f57a78df1bd4f33cee33c7653ccf23cac50e7a28ecea58cf306ea1ce6659d8a286445098ca6acd222c937ca78e6cf35c7c04793a76cf4fcafd78ee10ec515ea1b249db3e6e33d43cb8cf27743bf8cf0df93a7657d0eb619c80a52cdb9ec9a764a53babd0e9e19eb11156f99f3d958b90a1679c26edd4c525298cf63e831214c6c643a9e4cd212126ed14ca50c6e95345398a1a6acd2a480a42c54e8c52c4dd324cd192835c8c937cc5335114c61b070df418d6a194321c83242708a3315f265a28add8caf53c870d6d18f67350c84952659b858ab4c92a464a8c9f948649424aa944a9066eac42b54a35a1c9f5c8a118aa92e4c92c61a1423f10a6f99a629426b1bf5d19ea32b53abf)) (k 7 19 0x11541abc7735c8a84eafd152b4b1669c2689924dd672fd1509d4060e5fd6d5e0df8397eafd9b3e3985fcfd5756e9e495076b9ac678cfa18bf21c6725cd7ad8a60e6a9c1d9f2864060eaf37c770a54ea0267afd1f2029a9c2d7358cf13a94a1ad72dd2c5e90d5bd37678a1a7545435375f9434ddaf3b1a25e9826688ab05ae7b)))))
(br 149
(br 77 (k 7 13 0x10712adf0afabeaed399e8f911bf831b3cc56fd4c33a0e93192acace22b07265113f4df58a9641d9b632fe6f8df41e8a4f4952c5fb4324e63853a586b24e839fca73987921c952c4734192624f111626390618c8367ab6df3f6c637cc7223273f686ab) (br 73 (k 7 15 0xcf107264c154d63a2a2a7eabc50d5f2bea741caf33e96971fc3f4dd162c135ccd57866d0d6baf99f330d135cc12e562305434959a22260b3ca7abe8fa5a7b271827eb1c50c7b3fa9e20d276789e9626750c7b578c18f8889fa514fd33c6fa79dc3f99f272bca650d0d13394a1b11304fd6b89710eaf18a6493c7f5fd5f33e0ebb) (br 69 (k 7 11 0x314574794e6b98c4558e255be4f49593a0c730cd2d4bd3051e6b98e0ba4496b112630767ccc6b8ee18e64a546b20e609ba56ac53d4195715758b06446b29ea0cd729ea614d571ed071114e98f1f33e66bb) (br 65 (k 7 13 0x2f6b18af999113f8e663ac499ac6398c16393318267c05514a4874b5156fd6493915265073f66649c5c97adf31d29bd8c729ce73d2c66fa8a7e8e65158f2f1156f99e9da9e13a5094a60b3cc73252a15357dbeab8c931e67594384292ac93043055e52b3ce115a8886f7eb1d6214adf41c6faae839fb332767e95593d0c174a56fd4e7abb) (br 61 (k 6 13 0x29c3f9076f84399a8f222299be7e9ac5f19a635798f3332e678a631e674314e7319a14c6b1dca7998a731cd7398b91ac7735e86bb) (k 8 18 0x6f52d4e6f9fa55aec33d1e3b9273f8559dcd75dd0c35c7729ca623ccf0d133d1e17d4e839fcbb31c3151eaf1fa334cf4789b8779f23cfedf0d9876cfb7caf3f880b44bd172cd16d4055e93b14cf479ae5398e4355ccc334c599927678589726098a2792566a5e8f3f92e25cee6b8975383fd8c305073f4abb19be439dc4713bb1a9cd70cf839bf830939fcab3b88e6bd0c55d4f535d98ca58c633d4f47d76296cf65cfd14c839faa587718e4e2ac971dc86bba192714d53b9821cc61ae8523c88a64fd55abcc71156696a5c97a5d9974dc8f63b7c63c7e666b05e9ac5754dbeb1a963b8b114ccd2e4bd3055f9982c4e16090763d92668d67f21d7647c7f53cab4bdae35c454aa7e9ac7f0fd50d076b9113f54341cdf35aed5e0de578fe58e0ebb538276a1b7c7f53d2f559ad8e4792e73))))))
(br 161
(k 8 19 0x37d4f47c60d3d47e027cd148097e9aa3b5723b514c46399a64ab29ac24626f65ec7e63aaeb18a7a0d1f4ba63210ad52ad62fd932718283a3e6157d1be6b34e8fd748f99f894c6d652f365654b17e8fa6ebda975d13e418ae559ad892226fa0ec3cc7163168347ca5c1c6be389b97e2e60f592beababa41e6256dd52159ec61ad3161c83a3e41d7e90acf631b8c759c0eecf1fe0e2b63e624132b43f4c57e2ca70afd0610670afd1f1ecd637bb8609926fb5e33f1e9fc1c8394c568a71f1be8f946399ac964c490a0c324ad839ac6f99a6299270afd5e242df08ec1b3c2538352d2188a126fafe4e4fc52ce75f47cae95b371fa1fca324d5b291467e95a9d1115056d6795eafaadaf33)
(br 165
(k 8 15 0x6737d5717e20e64d44639aefd4d4e11be55e0fb3358aa95a86cdc9bb5f06a98c935ce137ca60c7679be5fcdcd741d1f4da8ca69fa6f9a3839075755337c1619ed3bf50737d37631be24c5328eb60a6b59be51afe6e1bf8b0ed5b14c6f9c27e9ae3e4dd5b5bd5f09eb7c7d4e15262afc5fb34c90bc3f1924f1892987e568d76f18a5ca425e9f260b7c4e8e71f26a7eaa2cf8388f97e67bf49bb048f8934e8cf55c1daf33)
(br 169 (k 8 16 0x3045bd155eeb249d93250c98f97f11f6798ea34d856ababfa946f565aefd1827ed5c4dd364df4626ebf18f162feceada3edf19a5f89b9ae5fdad8226e33eb7abed39ce3ead94e222ce359ae1ce3e537e8734a4c70b7a22609ccc78f8c7addad671f8a9202c107f1be6e4f97e2763eadc4447dae304cf5f88935bf546314c71fa88c7d5b0cf7e873608734a4ab48622d73393f147972ee578e625cdc7ed9c21c889cd63418a71f6faaf33) (br 153 (br 131 (k 7 17 0x6b9bb093e53109657a766b8f92db112a86b92631e2c9d94c9d8aa83cf89f2fcdf358f9446ba222809bf353f4c51bf6d59d5a98aac1bec5e5ed6c796d68c8094ece5b4a7506de4d46eaa68a73324424c14b501485fa54955a8a622a4c962cdc389f24c86b0fd1a485fa126d737cf944552484f924d8a9d26a6295a7c9fa3361280a42b9) (br 107 (k 6 9 0x2ac2754a6e99efd067a8d6b262739b827a2a6728e522426733d5f2fd5711146b59353284466e8368c33e2ce6c1) (br 143 (k 6 11 0x424535fa6fcdc6e99e669cc314c97ea9a33946569beb9121888bd315fa9d0e6438f6b186b20dbe5195ac7) (br 179 (k 5 15 0x16b18b14dbb6255b6fb2651ad6aba120e6dd33dfabf0fd5f9ac5ac55d5d82a7) (k 8 19 0x21c43a8c519cc3f6bacf946a69be889113166221ccf2bd5a830ee3078b58d5f5ace637c732595e531064c9467e9be6b12a3059a9e86299a609ec6499a539b9113f4c10fc6f51a9c1bf31315065acd615f5f2d763298b5aaec9bf43daae1baee93c4466d8f29894ddd6b4fd8f64d26df19e9da8eb613d2a8372bd3bac946ab18f6f89ecd8df9fad6c3aae0796b61d571b9469d95cc7d78abaacb931d2914235aaa62cdf4658c41dacb1a8c61caf5dd27b5b269d8c651d6f2e073cbdad7b58cab89d55e227e93f6fd3bc988d38493127931d4a114d3b6fd6f16bf))))) (br 177 (k 7 14 0x304fd41c83d5cdf17e2d94e4f8572acee4b90723e6399efd37eb6a30a735d464302c19e63a8dfab5aae33d1f18e0e6f8869b20e3f4df41e6e41d01315722db073f61a17e9b9ae635594c6f8a3539a35f93747c8ee7c3f575318386e99a64c1c8f92a90bf5367311f35e9a28d75146b7aff5b26eb147d217eaae324d71319bb3d3f47e0e83) (k 8 18 0x135495571aefd37c3e6f6c3aaf0726e839ae8f96fba8fd55e42830cd8fa6e33cdf839ae2306bb3ccdb7aae6f94c5bd074fcdfac9154feeb5b19a334df5c8df35d56868df2fc9b638cf92d56dee6fa327eaba0e6f8fd61d3f55d0737cd6638fd37c131af4614f57ad86ba6efd3045ca6f0741841ae46fa633720f0d31c462fd0753ca735d5b1fa60a0e83198fd55cc126f0737c8610662ae50d1bf37298b7a7f5909cdf26e6b9be6f26e8698ec9318c13f435c1ca720e9b1370fdfa83a0ce783))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, false), (141, true), (138, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, false), (141, false), (135, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, false), (141, false), (135, false), (139, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3.main
