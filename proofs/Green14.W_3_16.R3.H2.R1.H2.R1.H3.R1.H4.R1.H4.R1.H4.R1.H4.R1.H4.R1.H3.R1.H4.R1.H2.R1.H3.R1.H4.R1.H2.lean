import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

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
    (hsym : ∀ z : ℕ, 112 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 112 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 112 238 f := by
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
  have hn : ¬ Goal 112 238 f := by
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
    ClosedState 112 238 (0x8080000000000000000000000000, 0x8c0282000000000000000000000000000) := by
  exact (br 116
(k 0 0 0x0)
(br 114
(br 101
(br 142
(br 100 (k 7 13 0x2727d89cf54114989a549089d46e2644d419bb148da2a11e94a364eaa53531627312ce2448747835d0529bc98a89a92455419b87d3165612989a0a81aa47f0fb3531662dd08d20c9d5789cb045495e959c49bc4422d53313e88b1dc1f67a3ba570b2ce2f9c48d49d4a3150f0d0a5a668f12ec54c48b4886b315314355e27f134bc57ccd2b40c4ec350f19) (k 8 17 0x2569ba4a615c45497a2a2b531430ec24daa4c3191a486a9e9ba7a9282ccc5308d2372166b6246297a518cd046e96a828618d24daa6327115f52dba9ba824b96a828c326e33311518c9193891998a249b849ad44eaf4c50b35583289a389a44f94a6ea98ca628aa4452d3723ca95a8122619378b07d534b505562ad375153327f0342e32528a9152b516b194b62609d4dd6a4b95719295322171986c4521046c4d114566e12ab5a0844697254c54108da0c3556434af26cbd2eca921aab8c8a0a725496194a330d2668ccc60ac1))
(br 137
(br 136 (k 7 12 0xb350d94c3152167651ed0b50cb4549825752d2f542378afc0d1b1dd1713b3f4dd2f1909d264891a2449f44792e8709d8ca44f6514b5a773725b292771b4344ca75862ba4ed2c5dd3b193493f5551985ad45185798a54db44f246ca9d89d314a12a4bb23293e6c5dddc39e24f65b49d5350d348a32757323c96a529da5e16c9) (br 133 (k 6 12 0x48539345153044fd274cd779c8731dc7b25cbb23e42436525cd2d8ab2464a8a32642dd2de13aaf1cd925157d3257a27e95a5d874ce6a53d3357e5319) (k 8 19 0x26695c652d4e50d48490a5aa504ba44c38ca42bd145586324c61ac91522a4a195301a58c12d4a99b8a511ad112ea996857d1a1f11abe8cca5944af91c46aee6511a5b2d7372ee95a66afa6e6f182549595f4be790c3a886692a5e3215a3e9665796a52b452114aa90ae54f32468ca3da57016e895c351511a2fb6b57ecabbc6593290dd3265224e62b24c1908c14b64a8a82a65262b7475546034d0dd4b6429293a4055108d6893254b754b4dc46936a89532d326533b256296b2c650130e8a61ec24653a554c935ee1cb5191ba649935f63292d7c5a9ba22eafe4c5f8ca4b4b4de5335)))
(br 97
(k 8 17 0x4dc4dd6aa08b541a5a2249ba8296aa5571148444696a0a6ec116a5eada0d644566a1ad4358a2c5e8659ab48ba22c54c894a22690612c98a4155b59156911564ea6e8de044b8de55ddc35db488a0a94cc44ce228bc9d5213f85a066b2b2a2d5449e528da6e4a5054d68b434c5831954c2b5298c9412c2aca4f294c48da161458999c45522634122297cdc94a224e64eb690344662a2c1498c65830d2529aa2225292a6a0fb9759d5717152112529f46d5ac4696252a6c6d0d4d6be29446a4a86a22b5a088da0686ca53518b1196815aaea7b4b49e2f2940c94a831b4463221a8ad0c2a697170a52ac75608b554c6e0b01)
(br 147
(k 8 17 0x11b4a44565299c6411eab418c623292d2c50a0cab499171729699859a74bd17b1b8ca03112570b12b5989119268a74888ea3487b40a849541842c9e23a528316d561192451141a74b32a4953196314c3dacd434ecd650c8345abc4656656982559924054548488ccd3b42d5e7312b86a029aa169293388a2a222b52175f4dcdd325227d2428a9110e645c6c82a52a5a8296d0d3b80a6e2869da6299c5c82c6d0b6e899a0c8f2368589322c9ed1156afa5a9bcf4ad1174450b68db5158696510701454a0c2c8b2ce56a512b4184a51186a4b675eca0a32a5c5d2b999450fe5595b3346d3b498911fd7b09e9baf7334aec612652c5c46a9aa0dacb9d1c9bca53ba1a6c49501b9911b1aa654ca591ec5b2e938d92585a7654d2599a5687)
(br 152 (k 8 18 0x22f194851522e8ab25290c54ea031109992f8cc5d211571564a7645e6a43501456520634086337d0d4b4ce0a4dd3b4ce22af115648ad2d54d276528884cd198b8ab8aa429db248c9530522e8a8a927633294455e691822b522730c9869298298a9aa4a88a2a325227d15a29681aa72f4cd3b57a1c86a0295a428d8831be2e52d373765e40480ca48ba2b05484e246ebe88901445299a9174b495a369689328e2f0d22e9ba53051a280a9e449231154a94159b2c66529aa220a94994755ccd3752e0a44499a968ac16ee50d194cc2ad3b99c45351568cca505a0888a523060b3324cf69b) (br 157 (k 6 12 0x11a94929a18fe629369ac5462d2f80a4a9bc6c26add5054b809014b656505352f64b1715e4a5213064b0b1565a94a64a6f11) (br 87 (br 172 (k 6 14 0x8aa0a88a7495aad6f2172954d371334f63294a5a97a6e92a4250d5328668cbe1a4ce0a46501436222ae4852ba1a67191928cc35254461745) (br 177 (k 4 5 0x80c550b25668a0b0d13392a0311) (br 182 (k 5 11 0x99a1695aad6f4dd5322e96a6a82a4245e3212164c34c14153d26b198590d4dd0188a4b45) (br 187 (k 6 13 0x2ce31d2c4650594a5a86a4b4354d4722294a7a92ccc4ce3296a5292a230b1432fae72f0bdc2d338ca226ea034f) (k 8 19 0x4444ae2a99a06253194853d49616406229121688a94a1a66187a1c662e97899a2f194052f4b52982864a32a6a66a9a87174be1a4bd374ae429294b4bd0d4dd3388855e562cac94d529a1a6719444242a550aa288c352585d144ae2a99a0682a2225319858a1c044ce2f194848ba5f0d4951109ad0d338ca2286a4b0ba2ea4415114e92b55ade4ce52a9921495192a729207050c9505298c9214661a92c2d11a2e7c6eaa69b90395a022168bc64d14bcdd2673711751d298ca432b2532525701a2e5480a2a81a4a889214951151ca9ccd2f4de8a23345496178b25e958a9a532b85a6e063a599b59686a9c5c86aa72f2064661b2b094a6b435ce3282890b25193061a92a230b4de8b81))))) (k 6 12 0x8154cab50cacc1345051a22658250cd1485930d1216ea9696a824852d8295f94a6b014dc86a6f11))))))))
(br 110
(br 137 (k 8 18 0x52c7b11a54a32bb1325292158a6c8ca03031325499a6485494abb5ac469629b14a54acd5e264d12a43da1a8ad95261a5530af4d9762ee364f166519767b132589945899315969212c499152932cd7b292a64e849d0c51aa45da6657932549629b94cecb085ad264d977194868a4653a1326495258abc80a422c4c98acb4499464ad36a2cec5896652af653352521fe724ac5f2ec6b23c91344a120cb324e425489dca64a2a4bb20c9fabea327eafa4e33232a2ac8b32956246c9dca4919895115329648bb2564da6494aa63212d2bd365e97659ac6431d14623d624c936419a21072964847929315365dac4a13249109b5898a5a943324a15dcec50af6420995ea8c9b276330b) (br 89 (k 7 15 0x3348696296a4e90a954b50d3321a8aa4b0316290866a4f01345218d97681c148ca0290a4b3504c952af2f65619a3cc3525484992c51b99ca44c55e6694a49c8c952af3360a3362b23054aacaf1ce068690d94a368aa42157032f521415631d) (br 155 (k 5 9 0xa1465568da025da3ca1a668291d4d52d4ee369b07323a8aa3647c8d7677) (k 8 19 0x2663992694c6c4890e52c2cbb1168da7623d7685d0c42ca32ee875b15e93a766b1dc8b9268e9634ec930a124e2e82d0d5b8da66559464844968686b451985a6c5fd9723280c0c9398d563d9762bc9151885a06a50ab8ba6a9794691a0640e9eaf0a15585794a43b260680b346482bd5662b25231d0a527280a32ab8ba17274184650181a4658d2712caf41aac5794aa314abb238344a14194691a06af21ccd2988e94abb46d032f8ab106b9aec8dcd53b28c949a28cc2d1d4d84c51d41aed2340cef2b))))
(br 104
(br 137 (br 145 (k 7 12 0x7d26287142af04ea537f438e65786345cbe4a4d54fcd6a3125959112155fad88891a7d25a57d0d311028593a46a85768308d94aa69b93a2356b39acc4e9aa2f8b317d762cc5317cb62448d5b465354d61ac77b5a7693) (k 8 19 0x14949aca2a6065dca53b45d0b166859265db3311111455028daa6445532961a5850d8589b294ad40ca924daa10286a52a3152932ec52a6ab35a8869361c8f72946894a8c86a3694a6c934bcb452d1b2a52788a76147114566a4457352e2e20c51abc9f31240d7d7352e16c90756557d6b5830f7596242cd3693a96a7d968a16b8927d771ce36256aca936761d7f5ed3d53d6f22226d3e26eca2451a1762393659a634b3dd7c1bcd651936235676b07d20d26518a58e683599366099377948b2a4c4cd5f3d93eaf15b2d04ed2d3f29f656252da28d7d2d4f949778dc466a4e52b5f44e84c95aaf4b66a28497314c12d62227c8d64d144b53da59514c666a1a57298b8a311a9b14944546235372985c648089b54d6b2d72d94ae612e4dca676162b2942608f241a329b0733d97bc1a76bb0a12d636c1ace2337)) (k 8 16 0x202b349c6ca340d2b48c52d5b81923959264ad763ba6e4452341448d2b8ca85664d8a5ccd2b26cbb23292894c65054d843515215356496a8ca0c25319355069b95c2e9eaf062d16a5d0c8ca472b8192614282923334aca5a5650a956614a398f2b38d8b345d2b5d89ba83194a4126a11bc9788a2e94c6cbb20d2b4dcc492846a6d29868a111a50a6c910a559a86938d917515762cc8ccde4620c8b2ce5626d2325a5aa672b85c9c42cbb959269394a149a1ab6a14ad374048ba5d373b))
(br 98 (k 8 16 0x8b0810af41a750d23e068dcac8b8649828333617430af888c9264c18ea57134dc2750d95a6e48d011924493250a021927317d634507d1ccd641cdc98a229d19288a3a8bc3626246a9a1a13e91358732447d8593545c7d95c4c58a5645c751ea304395e4f90d35c4d6a404b14690143490a3280c4d2e22286a6489c0506c3222809134c50d2a444d1b50907110a12648389987019688899a61a3b0b145524af9aa228e8a94ec4c88c6e321758984f96260c4ca3508af28d0661c466e9b2322650644d21404af5a84cc64b19186948cb726501434232694883aa451244d0124532b52c622b3) (br 128 (br 89 (k 8 19 0x4b5378da0695a9409156a4a38a34798c83cc64834c9195494a2a4911c52524e48a645d256a55a9572915689942b113755d348da6ea1a5693a4a8aa324665341015a998998654c66533525e24ebfd04a298666cb4af9524b64f3714254c6448ad63611248ad4b11378da1aa189c44a59364a4238be47975cb973c5a869bc9c9ba5e949374a6f64dd5949d29488488ce45a84aba2b344de2296a8649b0e365da7f05) (br 77 (k 6 10 0xab91346d2b8c92e55ca5170b18991b44e2e26a96a33132ac2ee265596f1b88a844fa5a939268b92d30c93126a18da7f05) (br 74 (k 5 7 0x20ca0a968ccac95a268cc5c89a6f1111b6194705) (k 7 19 0x1768aced4b46c972852b1175d917a58a5a332f233174a48b28e5652c8b4ae06830932ec20e96a7a8652e068d9465da57194dccc96b46cca86cb652a689bad52d9d9031039a9274ae53194ee2e126529525796246d0d2957651c45534ed1750c4c5189328e26285768f)))) (k 8 18 0x4149693682a6e95aa4485294de0ac110b4ad03948619529b23d3782c645a894c148290394aac52ad4bb90a8d54a4203ccdd73998529864dccd565aaa414aab54c0e224ac2bcb782933190511a59a5a89b2dc8dc9d4a5d95e544a52be0711508911c48d24c832d424475546972306548906b096a90cd423d6b1d1354757a4c92a448954341951d8c94b9292a91091a5a256a96a46274a5265071126e3fa4651892c450d0911f4a32249994a3647c656a0f695ca4127298ca469146aa42ee46b10b1336a596b1b17759632aa9629d25b0d3222c8590fed6c1cdd2388aa64dc9d1198d93a9bc466aa189acd3b))))))
(br 113
(br 129
(br 132
(k 8 18 0x16290b243288d42d5f3a8a957d0a47d3f4ad3b92a6b2d15547d922b51f96c745b9825c925565931534c34e561732b52e162568d1fcd34fe3a4ed412a2aad1e4248455642734e51d8b828f5590921a2cad3f42e9e155a3c84a78d90b4e52d45d1ba492146c9fc2d51087485725595ed3988a913d325394b55285d948d09e9128554aa285d54859d63e2968fd5c9ed3d3f11e5198e31cafaca7b5f34e4add10b1564b94eb756912508bfc7c9fc951a2a285952a3a924f6831f4fd390a98fa2ea3a8b214744fe831b27f256e88d154871d51d2bd6207317d5a489ba4ec5c9fc942a50b2dc9d98a4aa3a5b1f64c146ea2a15e54cfd2982a5a484ab08748572d315e4f93a2e5525695651966dd9593f242ab37443a42d31a24e56e59c164ad5)
(br 92
(br 142
(k 7 14 0xb75593ec90f64591a41895a875f5cc12cc645d2d9212c8b1ed3b4fe3250cb34c4bca62634fda69d4a424a9f2dca7648af444c913a4aadda612345575691b52d8caf43f8735b91a235065593154442c5498c8441a7592ad10a19485a2a6a215359086d2165add12e63acea3864a355f4d47f34e5e25d671dc55922c91833508d4bd1d2a50cd31128d4a642b5)
(br 152
(k 6 14 0x8550445d1b51d19a2a425148754b74429532d12134ca96ec9535142648a2a1c48ac5ba92a744b92d4e9223754132d52ad28a92a5a1432d4d4dd9093a28f4557490cd65eb5)
(br 162
(k 7 13 0x234d3284c925a26b2d1f4da4f54f2ce25cac751569f548d3445212872d42844525a590ad350522d51429d0a3cae428b8a7a8f219e94725a4eb26322c4b1a56aad644293ac992a6add192464c934d7a6a92f4f52b4ec5463aceaba8e25a80d64acdf453b253551e5e4952f2e96d28e8bcb48dd7444b764225a55b245d2af3551d2ab5)
(br 157
(k 7 15 0x4b496d2c92a528dcbc5ad2996c855d24335182429525aa4a90aba242d3505199e89f4ae5ad52748b8a75a925649215ad3d3553555ab42bc7f21da664af41b45b31d339693a4bc8ca1d524bd6a27a4d2ba9adae42dd0c92acd397a6a2044b956c94d5114a88d0e2c9464d343a4315)
(br 148 (k 0 0 0x0) (br 177 (k 6 12 0x28e63cbd672cf4b08d20e5a4b5ba0ff2f52d9269a1c88a2ac39414f4d3abace444d3a3a5496ac4be91147d259eaba4e8c95e9ba9689ab758e09d8aa5b2f1744ea5a9aa556b59) (br 182 (k 7 12 0x22264a54aea424862a28e53abc7396ad4aeaa28aa5a5ab549692590af45ab745a4b531e5a4ad434d53d90a0247d2b56e4a17a6ea7b21274c1546162b32d485258d8d5376222ae9525a69a1d3d4862b4f) (br 187 (k 6 14 0x1416eafa5ed0d0190a228ca7f5520247d11a7cd4374bd53e42ae8af46d6a4e8b5465829fc944d6b22d4d397ace999334394f4ce4315) (br 192 (k 7 13 0xab29c9d254494d54a93a5e9ba589cc2f49d8a8912a49f6a891275ba870bd376aa29d679593e808dda3abcc6aba4559daa97a455416a92b325556ee2caaaca2872196a02045daccba3aab1f4ac95c2e6a8882eb0e5390e58c2d2f57cc7928871974baceaba549ac862b4f) (br 197 (k 6 13 0x12b2f4c95650190a9288a335516a4e9821792c5bb592f4ad908acd0eba9fc94546b33d1021a72164a2225e7d4f55d2f4c9276b315) (br 202 (k 7 14 0x22c772dcc729c80aaa7311f59e56b89a2808ddaaa1c495154896790a6629d6aaf1555d5254d5ba9e96a8a97a52c699536498c95b1a9ea024d1aa56d54d14389727e97a3e85a236716ac73585aa5c88d5c9ed9d2a122dd2f5634f) (k 8 18 0x9f14392b250151c4557a4e848a5caaa848b27daa2a4912744d345556ea1c45522bd85eaba6ed1e4259d4732e6647d2159d2f29d475aabca194731e6a1436acb4ad5955d2f4aa9a655533a1abadd17b2ae3ea5a033528699cf64292941405354f45a98221ca790c96162872d3555d404aca4285c96363749527485952bd88829cad27592969a6871a73d1a6a0c84205114853d4b897205111fcb32bc87b3887aba562b4f28680a8e2a4ab29cbe2ac7729c4f9cc6e2591f4f5332dca759c5e9ba9ed1d5e4953d13b1509f9686369b544eb750e50d3520252d2da1af69e94b9ac852542c5665a6aa9292c6c9a95285c4443a7a61d6755d2a90c569f9f))))))))))))
(br 87
(br 96 (k 5 9 0x1f4a39ac932ac2b4bd2668d4d65a234a742d6a55d3c4696a4ad1b5b8e24943ea3eb58c9571d) (k 8 16 0x8d0de4686b235062247d20a714f4ad238711f4ad13d1c6996a3710b12da646a1c5709344889388fa46d0b4a95ab710b41a9c2751b4f60aa292b4c45a97b1d41416b4795a3628f2b97c8511495a6515211625696a46d1f509334726280a4b7729e6a0934d69eaca772124b452751a4052d4d5311319da6628a4a90b479592b2ae5f21415250914b83e32c8e55c7d522637711d97256a70fa2c8b5989674711d9d8752d505a3d9ca3a8a8ed7d1f8cb748295646c476ce4b90e53ced3128a968975aa0b4712d625758ea2b1f8c8a323a4b56c3994249c6c4c56a82aad6e4b54f4ecab85b449792f8da66958b79f92e4ad5b52ece05f8da67194f4b58062584b8db072ba391f12142e56929538f91f4ceeed3a5c43e1c2a48d8f92195a2a8892b43d9c486569ea3e8dd1e9e27e972428cd9c9488cd9e42a7a362fd1e76d5))
(br 142
(br 67 (k 7 15 0x3da256e9d26464a0a96a329f0c94957aa30cb238b6419a6a70d35e81ec8b6491e954eac432e0a405555253116e9ac85511c5394549d64ab40f2ad27592418324932de2a3c922ad2c49d4b915828a72dd058cb44588d14e831b248d1c55ac10792c53e4792e499a24c8794b48b518d32154e4b4852729156846a76ad28d8edd) (br 57 (k 6 13 0x14358ace4aa5e9ecec88e2c6b28692a631b14e51b2c8b07f34ca3a63199d897c58d656451e0aaca43431a3014c63628d962cd1691) (br 52 (k 6 11 0x454ad374b50ad4465aa8a2ad127ac10d33746f2dd7a5688cb756a4953146453b746d648bd14e5eb74b52b5156898291) (br 47 (k 7 13 0xd30f68da56b719c770ab46ccb97a669d9469ec5c8c96ea58ee63c7c2d4c1d286f264da29943b1a769ed1c5398f4f16e538649bb4358c3755645997534cc499933b8b91952c7731e3e31e9e514b52326d4f68e91) (br 42 (k 8 16 0x2dc5745cc711b61c7934d6a429824ea2b7709da28972cc9f2dc4b5aaf6638c12fe8f95c711bd8c31d62466cea5a5e9ecec338ae304ad4b9053758f4f11b5b9434cd835bd678b98e1ac7b54cab22c2d56ea391b8b98e4bb18c70e25fd1f2bd8c6e0571b696459566592c49519bf85ecdaf6658ee36a3e370b79face97a2ebd8afdfd9759d568f99645e2eee1fcd32cf4b2a3199d88d34c829a73d11a6d03195665d0c934b9a688e2e9e91) (br 37 (k 6 10 0x232bd2b432da2b52744f93a45b24c110a5ab74458ad2acc1324e23f91731d474ee3215a5ad2d2b1ed1b5b8b720da691) (br 157 (k 7 12 0x69ac43f8e2a32cea3d2c49a232f4f42f5a6a18fe546322f4c1324e22ba4451a7e29cab28d92464d3a38d388a6a231191c4d3a38ab14ca36487f88a6a2d0d3a38ee1c54e34d478b98e3707f34d6a42a2a1c5821a6bd2acd1324c145449a8eb52b52241) (k 8 18 0x2cd2255a344b98ea3d7c55d0d3512e63ace8b9fc1ee36b734c544ab46a869a8fe6996e4112b2ad6e698fe091a190592a631b0975a98e6097a568fe599466b5ec3fb2c57efe1792f53aad1fbb817f4b98cd62668bdfd9729d5665a3f77c58dc2d5832c52e25eee2b8714d4d35391b32c534f68e1ed8e16a6095a58a229aa5c8da9c95d1c8d8f6c7118698fe46b245d445352973d0649063ea5f2ec384ba447f1625395eee2eace63a238b12e53168b52c444535d3b6ea7286698d333e1c488fe1fcae34c7f33ddc2d4fe1fccf6725665a3747236358f6c7208a7048a5c93a1a6a698fe33ddc8d9974728653b1c6f4f))))))))
(k 7 15 0x20a68ad4a8aba8508369a82155a2e24b548490e7435106854e52582af417b512a5392760a5aa82ad1191975559475214a8a73055e9565895aa0cf427a58c5d194951ba294b1628cd75815a8754f43c9a78b2b237a02aaa5664b6e571a6834ce42415251058ba9690a568dd0c515554f56554db4aaaca82a568da4ad34467248451e0aaac7d1946ea2dd)))))
(br 133
(br 132
(br 106 (k 6 11 0x52d5928d211e490946ab1862acb7a5ab22b4a72acb72a6423c946dd12152d7260b4c2be622b65a9ca4a2a58705) (k 8 19 0x15f61d735567665a3ec927a9895728d21428ab0aa42b4439a76c9aa97952d3126327089a998f1f92a6b2d135bad043267a96a922a33d95893cc498d3d490eb1f16b3467b2bba898d8c5fe7ac927c0cb576452d505699ecac2d33d28e564527a438f2519d6ca4b4b0a232b15b310a655c7c8ba7624268cf6528da5a22f3d53d3f95a9248662850919ea568f95621d3d5647928ca5c850a3508556992484a395914a7a3630e562e4ab8f9d6aa27b214a51b53d490aca847d55490cb6aea7a2f2ba294516e64d2c8f88f68a22b0cf4aba3e93c846396ea392b74495920ad9e9a2a4a4b2d60972a09a715065c7d25568ca2b5624f52515b2d36935244ea4c52d45d1b47cfa2c51a4851b0859ea6296c7c8fa372524a9d648c32ab414a45d63e284cb90a533113f8fa37490b7554c98fa533d27a8dc95bb05))
(br 92 (br 138 (k 7 15 0x192ad3543e8d39eac2aaa9e4b68634e56566324f54f50d194ac6625664ad4d52b4832f54c34481444a16492550e824f555524aa9a32550e5a4ac753252569967192972de32950da4295546a7a34d7a6a8c956c842849796841abe37cad558c896cad19555a687) (br 110 (k 7 16 0xc921c4c67e9127e9d25e93a36a928aaba4e2147522c9f2867a2849f97856a150e30843a7c98ab5522229a96e874e893a8a6d185632d25e93a36b523eaba2292a5a9a91108baaaea5ac7c88cf5254d69e55d254d4a14444f4874bd358fa4aa1a974fbb9352d42856b59b68bd286a12572da28b70c34b95658952439171f316a5906a12eb2d98869a5b8128a9acfd299d8a2a4b2b3264f21) (k 8 19 0x7d556b2216622a455196854851a4187f305572d093a628596aa24eb2446d2735897cb51920857a4e50d1f49e5f2d2e85699295a869dcb457c9d014652a324ad119aca632d908bca02a4a329513196c86ca12baca7698cb6aa4c42b49f4aa9698a4359095acb0290a636b2565452a90cd69a4bc4ae5a97a368ba4e951434c52b96c868a2772d5152715796a4f4b24f2f0c95555a4ee5a5551b2192ad424475406429395a2572746c98ad2959454c53d446ab216988d23e98a0c418da284972e86244cacad96856a5b21073538fe55cbd6a262a2a7a750b51b6aab8a62831823696b018cb542232d5085927a92a447522da616e9d2b49f29d92bd))) (br 97 (k 8 17 0x254a92b49a8de88aac52d013c92d90ad42a52eb388e338ee47d3f27ebda4b5759c92a2b5f45c56a02aae3cba16a54a5d672035709ed619d172591f37c144865680c64245424c93a1223c8db21123450da3ccb49d5881571f55ccb4ed221bd0a3fc84a8a744d9313f8b14e88142cb55a1424c93e792329da8a9a9012b65a8ba4e8da544b9564a93e5693b4b60228b7b6ae572112e2450147ac56add2425aa4a4949cc3410ec72a54255ab45a95b01968ad24ab5436822ae8bcae32c112a2556a4853122b7145e0a485ba8c853c7758d075703e23b1ed63752d46622bd) (br 87 (k 8 18 0x10d25b0512d3c90a49e4238a8a4b51529e7928a8aa4285509a24e496a332b4e84852a50b4c92a3e98c152212c6f464ab4cb544a8e229c4b9586d23522a9036a432d5092e455313449f82ab4469064b9223b93229ea2a0ca3508829468110a915388fadc51a5e828c6a716e318e64f94f4f4ec9692a06f95aaea9cb496da4d0d7d4697925406972768ad453c96c9c4ec95055aac48aa1a14e50ad46ad153b968b547d252b6964ed0d8cb045b84fd0656adca763e62236872dc20d6e4fad4a7a78b51124ab4e4e0835b94f31034a82835b91a69d3ed69d8d353e22bd) (br 77 (k 8 16 0x484aface9fa2f2d0a331d6796a2e9f9174fe42dd092a42c95692d465831535412ac92dcb118ec19689292a50b262a13a3e91a4ab24b498ec1869114856125b3d525251930d6e9ab271ba8a9aa296c950490b764e82d3c29d926395637a6a9388d3761a12ac92ad3960a2a6aa0b45057d924893e4caa5ba375562656e2acb715f64aa53a0799690e82b1c53b1a8518e9d13a42952a34e454933212455a25a3a93add2b521588ad4448515658a74914e5a2275ab31) (k 8 15 0x6a9115ecb48310196d2c214a160a2a2568f2dd7a58b4c26b2d2a5514855a10690adcb18083c9a237906b795b74aa96a374b5a282f68b174651f5460a4ad1f2f5aa0836e9931f11256af452d4f4190ea10a6d55ba92a32cb908b52b424ab71bda6569215ab548ba43059c829d6acfaa2a28b5a5a4229e5edd3563625454b245b932831e48d2848f97ab52b454a564ad6aa88c95668a142c94ae422d4b180a22dd1565396e5697a5a8bd6eb55159392123493adab2a7edd1baad0b5545bb55535454f493af42ad6a5ea22d54567691))))))
(br 139
(br 92
(br 88 (k 5 8 0x11f2152d25aad284aaa8a22e4251522dd091374a15998e6193ebd) (br 144 (br 74 (k 5 8 0x454a197a5aa2b4512db58c146d2d26a7f3b49c96a771d) (k 8 19 0x5368a9296add16b1d45492a3a6eaaa96ab4648de419a6bd2864467661a4e84b543744d1b5aa13654b750a55d1f46a5a27e4a8ea2a5e89b9ba9696eab3255a2acc727d6a4f15a2249f6e9925a83e26e9b27c8e2d525474dd4249dcb48b558bd2d5a622ccb5ad06171456ea2a5a8cb4b55a24b47324ad5e9558e91d109c5a668eaac9dcdcada22b5a668334c9e2511155b0666ea647d112f6f626eb62ad5b3d99635543405254c63622264936763325a4cd434ed1b6ea3a5ed5b62cc35dd1b425274edaa47ccb568a12657a5d26e4de5e9f8a298693904571b4994768650ed625a5593496dad3f9d9066b)) (br 151 (k 8 17 0x91234a10e6c89129b32cc715664d1b9b9069f22c4dcfe3b8e6b708ecb66e6989fd8cd3559066b15a6ea622b4a2a4a4b4d38a8e6b222c4e27c7526cd32ad922f49d37622374d5122891cd6e0909f19cb19ac8b5596332d334ad0622b6364d1b9b8892d5a61712246942354814d98e26ca950d3e4589b1cd6e4dcd313fb19a6ab2c683358944f98e27536524833584e3762227cab648735b8cc649276aa3a3255a6e84f9966394259d656b3256a41156698ab26d92454d5b584e494d5408a12ae225ba54374b5306e649d06474c920cb74ada62764dcb66e5d) (k 7 14 0x1514fcc149d2d4949d2b51d374555456e95b090c349e564252d9d9ac4dd2b47d1d49e2a5e9aa4cd1d5249dc651f969524552d514a8a2b1d0c668a7f279ea542157a4695a6ea4a4b44651f96a828092d47e4ab507fa19256491d4ce5a4b6821fcb569c54aaa6e9291f96ab44890abd4a84956a34e2a524834765a54a54d759))))
(br 97 (k 8 16 0x55a3aad24e90a5a8aa4a58ad44ac3495a3a2324716d375084ea57194192d455212323fa54b15a91b195431fc49aa51982af40ca92a447f2155a5992a4c93a2052d2751158890ace829633707caca7e3325c25e729996b731424e96a58902aba189b5cc3f96c8b1364e96a8310225a22ab9384e927451e42ad62b54b44056a5ec8632dd24e849014c44ce6e4b907634260a5147d5b5274a9279e927276a2a1293c8441a568e49ca92633d4862222298a1293c8502d5) (br 132 (k 7 17 0x41482a3a8691ac932cc708d8293ab319282a3a86898c15151151549d4db26da3240fe575d593055051d436a22148dc15215b92d5064ead096a3ead4f60a4693a86aa44b55a2b4a1136d182ac426d2734ca92dc9d9ac5b9767a0a99edd545554aacdd1f9089b2cc3093a32e6e8fa7aa926ea4a3e9eadcd382b749b9a690962c10b1ade0a90982d5) (br 77 (k 8 18 0x12ac12a4d119296ab44965e4aa42dd16651956549225b92d56b54b126e324c1928a94cd3923263a672d25496cf4559524a88236a67216e85b4856555ac931cb315a9092ac18a88087f4facc4aaacad6acec96a6e56d7b119ba8d32753fc5a66a4cedba8682833b64aaa96ab62a82d645996e4192d09f13aab649391930127d6227d6663cedba3562a3751986a0b451665485d4a95365a90a73052455a588d14ea4a156c920cad2161a4fd3346c3f965524cb828ab2b4ea92ce45954932e0a9ea5f451632d0852ac92ab5964ce5a9dc85ba244992b4a96acc4254891f48d2750d64996639324f9465982a93ac94dd2d56856b2562255212c44aa4a8a87116e6e96ab58232c5898e59d148516255a77214b5bb1d) (br 142 (br 57 (k 6 13 0x58d2716e608ddb28699bb4343531167375e95967d2f49e9296c6c374c7304ad499194dd2d34e8e274c12c4ad28d933b13e59a2c28e864152da8893318b128e32cb) (k 8 15 0xbd32cab027a4c854b5564b656122b7545438d94334d2b1a6ab1bd8c4b4dd2434346aa2374e22ea97cfc97cb63214655a54b369cec3e84769afa2f485485ba276bd08f9da4e3296c9c4f5054857a5696a277374652d415a215a916e93d485824b20a69a32286cb2ac4b11f55ccd53bb8b989693236bda56bd09355af695c7d2db189f967194b469983471ba931123892f2c4fac99d8dd4b64e551264547747d2d959164b493559652c498cb6362c53d0dd2acd31dd272f9d88a91660a3451d0d960b75a9575516f3734c5ec1432e67190d349e72a2a42dd4897c56ae2988e2809ba454a695b2d688d34f58212b05274c72344aa6244a32bd09564ad4ad20a9bb445595a254795aa42dd3052269)) (k 8 16 0xd51aa8290535666b50b14f56550c756e8a36a8bd956d311624d57432de0a92ce497ab31b1192857a569051a639d55ba46e4a9e8d32ddab210ada7abd3460a2acd34ddab5116a3292a42aca232bd374ad928b1256bd494ad9e8dd6a93d4ae2b2705ea84cb55e42978a1c649d9e8adddc5e917432c6998b6ad916738292192888aa4ab2ddaa11e55962598abc3b75411bb1993d1416b259395a24b3950d214644fd56698e62028f3d8731e4d123d6663c9dba27c972acc16a85ab262b3b))))))
(br 147
(br 141 (br 151 (k 5 11 0xdd2b464c74d54544e56351d1d6e96a26c8722d3f648c969c34434ad80cc4649aaa3a0319) (br 88 (k 5 10 0x95af52d3243a92264b740b298abca16e8a13755b014d4274916ec4509) (br 165 (k 6 11 0x2d4d5306adabf2b09da3f476ea457117a5ab2496a4a2bc795a85ad1c81325ba495ab014d49aa3a544c698f2d6ec445a4796ea3a9a9ab09) (k 8 19 0x13b58cb0ab7876bc66d19c795bc1dcc4d916284b53269e5391e23cdf5f2025ea1a8ab4c50a9e25aafe7dbb37a6e2cd2b6989b2d4af30c910d325947319864b677bb11d4b48bc3ae611f2b5cebe9b9a78325a8c9a79f3c8b52a4c115ebd32448972399861ec4334cb35b926578911fd36951990d22abd16a3f922d50a12d4c9af847ad4911fcde9b9452d49169a54822031922a47d2ac912ad32786aa448d1257b202b51fc43632699e4ba26eb5256a3a031909123d2ad335d642f91eb988faf9a60ae8ead22f53bafb2496a8247a8492a1a6ac64d3aca1d29)))) (k 8 16 0x95d355749451a429ecdc5a95727b436493bb8d042d52aa1a7a51967564a34f65666d372d1515763a2f65a4b496a3a956e971ba82dd4755e574d2b2a693bba975576871d057d369655aeab9a872d5a8a1a66c92cebdaaf2b8a92d5ed4313b51d57a6a2b2b6ac6539075485ba242dd428ab242dd4a84ea42dd9aa4a2546edd5255e94b4dd25465aa243375052b8ac445ca5a142329325c9537530ea595661cab18ceb651464ee7a90c95ba25a9ea828edd42254fa5a7725569375062a29695b7537495151472d6ac242a5154da122ac9ca132b6e861b756a4ce322b2a8a86abaa6a3cae5b0d))
(br 149
(br 141 (k 8 17 0x15f47c6e95a5aac458a7fa71628fe6c58dad830c661a7e8fb074b296a1adec1a7f210fe47d0e2f84be2ab9162aca42a5a5f1d4269e57c58d3cb352d2fb195f4bd1f24297dac0307765ebe9fa3e9798d830871bcd64b3063196d5e504cde5c84b06122af426b35f1a72f12f1fe383ba1cacaeaa595f2ccd352f1eb5d3d1f4ff4eb708758d9708ca1cb7a7af8af12d2f5ada64ba9c96a4a4b4d53746e9ab114369e29659b7525354484952c49752d5f194368a196b5374909824ec450d8e9112a53543496a4a868974a68b19618a2d2c6e9aaa2aca92c84b184d1caa8ac959cda96c1a5eaf4568a4852f5154ba78d3445158e8a7d2c92a8a6ac84b1848b52c4bc9674b2328ec858737) (k 7 14 0xaab54485394c56edd061a5e9db767264cd51d262b68b935531a68af147acb0c55d9561d365a9a94750c51d8657cfd338ea77192ae5b951151aca7ab918268c74c396855ae49ecb53b6489790e9dae4c38cc54c1a8e978974f547619338ec348a81a5ba4ea7a8ea1a850a396a1ad54556e555af5046ad2c5baaef62ca6aaaadd504c9a884f4ab428cadd27414c696e956d54355309))
(br 151
(k 8 14 0x4cd4b15665a964665a2accb62e2a4550d52e731d1534cc5aa6f633171d8a94b17a6accd158cae4286a8cdd418a8c94754b486333b0094b757d2c9b82a769ca3b31197afa96b98c12f4b534cdd9b937a497327d6351e1a4dcd314e138ae33a3eb30b534e6ea3a7c8ba791535468c24daa68a7e6e3390e53abe761929c8eadd2b4d51015aa42af145354ad2d6028ca46623745554d51daa9889d51e6a6ec64ad26e18f374fd9226b375a9a6556331512d5aa9a568b56ac057257d4b16f732aa82db463d3c245396e9a64e8b5324d38a8dd5560a16eb8afa57ab288d7e033705ab0603494c49a992828b56e8c169c363b1b)
(br 153
(k 8 16 0xafa9f7721b470aab563253e2b5911950d47ac8d3a7a1c495754d4dd8c95ab113b4c6332126ebcaaa86a9243419cde9e1bb43554326722bd6a68c945e9a264c363a53c5de8ab1a3a0ccb5acb76b5cdd870511d31f6ed38ab32d4b5fece1dcb30c34d60a8ca1acdaac59cc69f88ed9d578b3369b9312e5577b0b9aca9e98c6c19e7ecbbb8af30d35131a8af69ac148ec36a64dc82a228c85552b154457359155a8a328da2331b58dd464a5a6a5491d8cd9ca5b1e771f)
(br 155
(br 141 (k 8 15 0x5454312d6aa6a64a3a6ec44579229da624dc64a2c248ea5a889aa9a959405312463237612404d54d519427224b4dd4d51d14309c19e42b549476b213a5ea6a96b551d324dd88859abd3b0b54f99280923598ca54489926e848a6261ad44ef06dd80896b762284ac430d7d6a97a6e922648d52b4dd4b46aa4b3b15b5916a56c760211d9ab74d588925515351931d1254d55ad584c85150b724c662d4d6a588ca8496b449d2a4b52c4555229cb74bda285ed14a2b46b218351ce6bbd0c8d2eeb716eaf1929b8e85ba84469364997b1b49131da2ad2928fa74a92c4508b165a3ec92e6a48af8f94959b56121428caf4af2a45793e4998ead1528cad4b12caa6a3ab5926dd4d58705) (k 7 15 0x15520c60ab53957857dc5873068f0913688a33312225ba331d1115491d8caa2c325aa886edac5ad9382a4b472ef1d14b5bd65518489b2a5514d62226a5bb371d30e2b63242969868e86a8d5bda6c355225689b64aa46aadc3260a535ab518493d4154d197092e4c34862b5325a8ea7220b1d4862a5cd0c4d519544bfada9aaa3639e89b2bd464551190a9624aa9546133b))
(br 143 (br 140 (k 6 11 0x4fd735ad3115e8292d4168e48a8251c829ab55989934b27e8daaa64a8f4305aae315095a6acadd4893d24335a38b926d933b0b56268ec18a8982aadde8616b4b2accb969511269add6771d) (br 132 (k 8 19 0x454d541482b1cab12556a2a86a0a6a92d141355054dd4c4b8ceab172609574b20b1b46db45c8455545514c852ad6d6e93a8685c94659b74ab6a8912b4d0a8e36a7a96b24b115a57966d582813697b5d8c5b32cab46c14cab485bb3bd98828dd64a44648ae439aaa32c6a9a76c7d289b22ccb46c34b1260d2c33aaf2e15a48992c2a15651942dac6a59566496305043abc912e5ba55b550dbdaa45cef6415554d82467f051e4a35592d3743c946aba98d5146908c92e522a08b354eaeab2ae476f655d2d42dc4c1a59392e73f58cb8d1d4b1a4c18dadc4c5855955529651a42d56ea2a121aeacadd5550d4f515a085596ead0812cd5ad527a3755a65aa4b127aa3a5298b460a4549ea2a90a8e15c8398c159351) (k 7 19 0x23b434ed514e4b713d485724ed698eb2454d3d5ca36a198650e3b2d1432875546d724d58613a6aa5cc7544bb987439dd04076a4b469f916975ce362c6aadae96a9a6a2b4a8a427115aa94d586344238dcb730cb14d9920af21cc354a6a5b937215d5631525bcb6622a6a1d44b516ea1cb44fcb5a1a5b158ec142f68247592272908c7352ddbb1123631cb561a3b0d))) (br 163 (k 8 16 0x57d6d2731d1a6588b296291484c782993090c3969212bd2d30d6a296968b92bda65bad63a5853b12157d3caaadaa7a931d30dba484bfd2c5aae4c36a86e96a68d3c96a4b1d82c04618b58e93b6e9aa544b54b52182d0c2d4dd2965892dac92968d8b829051e88b2592d8097f4fabc2be4a82a52911ba82a6e8a255210bd96a4a9fd658617d4b0b5166f24792d2f542356ab7f1216e9ab8b2b3439dc6461ab23ca3a849454760b0d) (br 159 (k 8 19 0x931ecc31868ca13836dd5f105a1a76c59194c58b50e9652da32d905b9886a62af4749323c9b3048aae5a650cd9a974f5ccaaac2928b9564c38c89330e8686dfc3b925436fec5a9e245a6afae7b71425a95a689625c9929f4b8435a631abccb30c6e9aa65986609729b24c9f29eb9861d0d19436fe50d1926c5e4fa5c6e2629cabd3b1cc57c750930c9f2728ea2c21b7f53d5e30cd350869dfd4f9da5cae14f63d4b578dd4154bb299652e769720aa596c9d9bca5a0b7333ddcc5ae6a193ecb96bbfa9e3473b32ca1b16b99dca5d3eee0a94bb0d092b9214148e0c38c983a1a5ccf8724258a0ac71264b9314e45cc04db8dd25c74b9a96673b88ea130552cb5c848e25d875cd4b5ae9eb704b2bc938ea12486762429ac74b921b092eec3cef062b24b317832bda75ac90cec9ea7) (br 183 (k 6 9 0x59e5c9884b30eee4c54e5bd6c47522cfa62b4d0ca1ae73b086ce5252aaa0a97311a743bb8bb94e9f2ce774f) (br 187 (k 6 11 0x259864a5728495952e635b0a13b846474b930d7a4c6e665d0c494c74c6973b20a4a48893e63ce48acee0218f01287054564a242a598edd494d54251198861a3aa1d65314161b4f) (k 8 18 0x12d2970143422cb3a79b72cd4f5b8b74b88725a5ad3cb118684c158e414639674fcb8466b2c7a1823aa792d6330d9b337abcbb1c58d8eb327e975f1724254363a9658db7cbe0c2c69e90a973b262458ee65cdb93f5b50d3b0f258a0a908afe5d5150e974f63863d0da76dd5b1052c52152d8e25b1d245674f5be3ca0a5298af6405154a68669880a534334e961a696a1c95484b129cb331d4b9d88ab06bcd0c988f35b2b6276c94b4d343d3c8e898af34f6ed5b50c4718e4fa3c4458e65e5d0f4b23a53d1d6194b9da54475394c448b75252b4b980a2284ac44a52d8ea1305afe1ca18c6dba9e50cb31cb43a961728709c574f880ced29bd96636eadd657d444b33bd7d6bc38a1e6d7352d3b5ac80a5a86a32a58f284911425624260b5f6384bd7c48676d3ab6c196d4f7f))))))))))))))
(br 112
(br 144
(br 98
(br 155
(br 73 (k 6 14 0x10f474578765a86b4152e3b8b52154e9f0475224c96a3c9dca732a3686acc4b8651ccfead91d55539a2b440b4778694e39a54868e22249b434f681) (k 8 18 0x447061beeea9ccc37c4c136770ec96cad6e23491254b92045c91d5e2bd2d15e3b23a774b88144d4e214af29c971dc954fa0c2564fe0d069d84f876aca0c33a989fa6ca789a465b0a789a9e2f842c344f994b9205366313e4445b2153b898ee214773193ba1a466b0774752e2b93e2054e66d5f4ec5c539acd4c94d0c44557af9054a51da9ccd36730af9589e4f91d504a7d7d77998bbcccc63988fa5b05426a62c49b29cb7899ec86932569725889553844a7b1320caf2a34f4ed3ecb0b641a562a93220c81254469364a9fcc211a419fd5547422499209624a984e62232b4e4da4e4993c92520aad28a8d4745553584a3a8da233d48895a3a891ec8120c8d29c952459a4156ab3))
(br 134
(k 8 18 0x172b7b0e9759ca72124288c98244933412349f499096596627f4148d0b59c418cb2f2b689d3f1a10a872dc9721757cdab444932609138493344d4f25e89ddc9b4253f712364cd435b8de918539435b9733342ca4c8eae286a4ade5e5a6231d136266af4b51140ece246af40d114b457a2296d3d6e29ca1a66af1eca9a869b2ceaf2b08d2955e29465ab4b7368468daaf29499848a72541125d12516a5264f255cb92dcfec92a6ad95ba192f55c89aa25baaf43a084dcbd2ba6a3a4ae530f)
(br 141
(k 7 15 0x4750f07722ccb4f88b2053622d5e2052622c81cba1c47d259c8ad26d2fbb849a474f8e9534bd438788eddd1f43f8e24b3927d1d43f6e5dd1d4bd0fd385ca4b392b448e9f1dc3a5d2b0c9d7d6b56d7ba78af445034b72e40c8bc78b2a5b4fc38a9a474fb782569f1d326ee48cb340e5e24a9ece456b252b8fa1eb7)
(br 92 (k 7 13 0xc149453c9b4ae8b6d0c12d68b5520689d748c95387a22234599764b4d1368cabb35206598b51125287a469629721ca74f88b4649b08127d375387853d9c5769c872dc59d5e572d0aaa523c91a97575160f2891052b26d2a4f9671d) (br 148 (k 7 15 0x5691365054a5654649364b90356a7287cd4a2974174a5a2d5468af240d09b6a3481a1e53e6b5d21e2828921f913468aaaa934d1139c9672a71f53eaa59d3f95cf44bd1faa868c7c599034f11355568a49a3534bd3b87cb495b122de869ca9e4ee1e29c5393659ade5f1d) (br 64 (k 8 17 0x96c0d595353508b4fe771948d1115529506318a628683d993f39b46c9a470b25e9fa86918a4d5d2d4fd4f85864a93058f8894ecad13bb3d3e064d50b48e262b61e42e575323e48e16605554feb6224e25293f50d230ceaca9e9fa5b0b1931f15a44c0c96c4c4d9130f4aea7b524648d931ce1627e97c152344d0b43d2ba9e9c9d9436cc7368d9385a468885699aaaa9a5265b0b44d0325a81a1f352272315a44c16a7990c1c2d234468a4cd234bd3f82e2c96a4a53e0a54c9325696c0d4d53d3f27f1948c4592d418e631a470b4468b6f) (br 183 (k 6 9 0x345793251910649a46819ac4596e598cc6095a5a9665d334466862924495b2f8196691853a5f8727e878bf7725f672862b64a9ed5ea673) (br 43 (k 6 10 0x27c5b94e8b32c7b2cc4d6869196625c7715aa721f7755ea648cb32aebba269ed4f4e48cb321eaba3f53cc8acd4f1673) (br 197 (k 6 11 0x19b19d2323e935642cca222c7b2ccce47d23499032cd233998955c8725d5d0f99f2b57712a9712eacd5c5a40cb348c774512655f36ac8325192099419485538ee56aba4f3368a49) (br 57 (k 8 19 0x112932a29ed0d2d13555612c493264b3a44af23267aa499432ada3d84e23887db4911ed2e2ceae22c9f2cd4e4925e8fa1e5044e239674b89111c7b25f0e47d0f4fc9fa5eee2b48789cb3ab8b454e768f9069784fc2d19a190f55d2f47e0629d6655d3f4be474511f49a86968993259d225794f4ca23f6d4948fcf49247d0f4fd8727e648ef7723e9ed5c5a4ecb340d2359d0f47d2fa2f0c42d0347551a19669185392a4f966e69571388e2552e9b13eab966ad23e42e8689a4b9727e8faaed1a9ed44be4647c892b48faaed112696cf6a7a710b5e55147535a1a3e55d1f8191f5993f918529668926c318874f966ad28a8eb46a799) (k 6 14 0x19a359dc4f18c488e2429824b9364493229c915b94a8b1068892681a7c208b7358a52351622499234f6d112b4747e2a95ab3)))))))))))
(br 102
(br 86 (br 89 (k 7 15 0x47d2d4ed3347440936af11e48a5e4acd258a3a7723a20b16271b296a764706d2d51e5593b4a922572a64e65e5889a906499deef8712f4d4b1474ee0968f254912bd5c409576711db399c4992a5491b48936b7) (k 8 19 0xa08d28ea46931264d906af36414b0d5784b9cd361928523c835591f21a32abda64cc538512250e2256e46539364c960c6cd4c674113244d353b2372330a92a7a16a76a990d3a91ba690d919a4649131d49a5424ce69b873194694752f8d8ae24d1e4cc8f44c168ae52ad689a0c63136731ac37a5a5bb4c55d2da08d28e9b293869dc5b9565459161525434649336522861134893488490e23a6cd319cab8588321c732bcae811064790d21a31a0c8f5384cc348146d6e14e3385e358da474ee7320a91c348f11f1dd1dbb96f1b2052612d3b2dd5729d570312e5393248912479022447f23c87216814d90d0b48f0878d8bc8834148e1a10e6d1945d478cc44e1a47a369bc74495054753bbc8826920526a9)) (k 8 15 0x458da5147346cee2dc914088138c949ea5652859424ea429322047509364a1ea5214994d89938c342ad4e86c643b92e5ba3257956117452ad3714a4cc354e830972350b4090e52962494c12c487549161928b09b214b745d14589dc6496e4d8c70d2a53753a2443491225522a54e116a75588b40d625aa3c22c32c6c815b95225d3f5591d4ac4ba0d5e23c5289b2153249b04ab14532a6e2b956b712b9faa269ad433abd4e9523221a7123286a36a0c954d21b1195884906258b233a56489c48ca57252a6959574daa93d0e2a6cc444a130d8e89ea62aaa55251568dc6672b3))
(br 130
(br 86 (br 155 (k 7 15 0x157505255e46d244506feb8a3a44923478929121d902af53d7726ef21131f4b581d4aa48691e40896dfda95c5552c88696531134d4a6351594925c55544d6447d2d3a9a144962bc9574b57753eb647ea3092b23a897d5d1fa88d1151a9cc6ca1b4a744b24a795e9fa3739) (br 134 (k 6 10 0x55cbb919abccd032af2346c99a82a6a5aa2d9c1d5928c9132f155b2931566aec0a5b3f0751852a5fd062deb74f) (br 141 (k 5 9 0x495664d9768e90f7712a1d9961531f92a5ca7a868f887ada4ab7) (k 8 19 0x1d5511a2a94c4491a4c916ebc8eab2c648c9034bc4d63ea1a5f6725f872bf7726292d5ea62869fb0eabd4d23be96729d5f5dc496a757b79cc4c5193a892a88a714d8fb3ac0a5a81ddcc8912bca4b670aecbd5ea6225855e5192aa98a3275232c2a62492da84aeeacc974e1d55132244af24e662aad4f325b8d4cc57956d672b3255554f0a73aacea8d171642d6510b57eeec3aceabd4ca995c81a7efa59c9112757083a9aeea72dede8104dd4cb38fa9eaf85d90e4dd4c932ce7ea1a0691903b7a3c9299f09133d3ece4daee2b8d126c95206ae12242a049f9369527d4e40d6eab)))) (k 8 15 0xb12cc122ab2dca964a725d16e3c9621034e556916493746c8f4e5525151b60c741368ea9d8255857a6d6e598c954c348e9220ee9b4f89b5d90d29d2525552688bb2471d245628d152588b713e8eac4c94a8d9598588e295689b436a3a3261a344d92c4c1469d413e8d4aafab68ab23c448cb495b69a36a5a19446a6c710ba46a2426cb35dcb64a0895dcb47198853967852254f12d99a6e1a55454b25a2a50651359726d795551222471928bc8d2549b24694a9b868af2dcb14a89f2c411e5f32d5258aeca689ac96888691b5526caaa12549631d53a142eca8acac91511d4baa68e31d688a2c654eb5))
(br 134
(br 86 (br 148 (k 7 15 0xb31c4a92246c87a968d1204369c579b281b58d68902bcd970a15355ba99465b026c92f81891afb8596955ea857a0741145b96455925eaca9f554b78a1152f5376a504a9ab33f5352fb2891ebd3f25e9ba7f9913ea7baa145565ac090f819961776a16e4121ecaa5) (br 133 (k 6 10 0x29c34e7f875fc34e7f775bc659b367087578a76592b6cd7c3aaa2b3d3c29c97bb8a74d90a25c8232c8326d0f57) (br 142 (k 6 15 0x133bc899d556750d3143d2b516a29ed5c51512bca7b8116e59931a8955215a5999099ec0c516a24267acb09bda48926526195555b8251848926e6f26d9365) (br 145 (k 6 10 0x214955d45392e9b8af21eaea7a349ba7e29e8daba579b13f4dd4e9596f4ceaf5329e9b885426af410832cceac996f2f) (br 166 (k 5 7 0x1574ccbb98242d944cad284d453d20699885b29b32f) (k 8 19 0x10353c42a24ade34819d5794ccd912da2ab6aaa664de9e9fd942dca53257dda86494bb53086497254b72b4a337727e92a6c9597254a16ca22695a7ea7d94216ca8194f969d44b9871a5948d5f4a52fa5298457a0675bc887a4c631ccb340cbba9f43b78bbb3ec5a276555666424b2dad7d1725957d54a12b7a88b2aab3757d432ab579ed04598af4b5576992589a8655cb750cd397d6465865d652db2853aae95a63454fede55e66325b2515554968353)))))) (br 82 (k 8 15 0x33eae92e40b0426e52b2a7a449e44d8ee68a14204974c8af42a4a54e465953d88a167514ebf9726595e4dca759a7c3a8c1535114fdc44453655c3c8baa722296cdd722e49529caba229b5b8a72555e4dc672dca759cac2e4cb344aa11255c48890da3cc4484d3525306ba48d0b989378db249b937aba928884088b3c9dc472aeb3a1c94a22b74d891902aea633719d575988755d3d65aec40c7334e5e8da629ba92a1965a9a9a32cd1ad949197374ae530f) (k 8 17 0xc92e4d11922657268966609548889f10f3c92ea712b88ae4cb608608aaa72e4ab6488327d0f1564f8fec96c84baea4c8bab93081e48dba9111dccb1ec74a7a56673250f54a542cd12144c9184a94d941958c942c5c952accbd1a444bb2508b27c9760956192a92ad4e0be6743c1b29b64aa49f2ac4dadc4fabd2a1526f16454a559623aa920c8d27d666899465936599722565919c8343c9f324cb0ce4facd2a43c8d929b45397226c53acd0f0af1a6ea4ca4a2aac89e622b94a846ae4992ec918ceb36c85ca5592689d412625d36c120cab4a88ea6d6e5d9b214f2b26c19d12cb8834d88319c879589b4ae1e955c82f94ea9264952e59623c9b24c9727da285)))
(br 82 (k 8 18 0x10917244a7a98a7c58ad29ea124c8b94f9b4819dc89a0684acc2c97284932d11722c93244a62164992250943a0497abeac943c19266984da5741a989b6cd77a6a6a4ac4a9163b93e8309b5de9695a5e6323e730ab2e48fc18c92a44394eb9328a92048f25d0c4095697ccc5cb4e16598196769a8b33991eb110247a6a87848b315259ae48114ba9b0e8f1772e49759e7687dbe26364a94e4c90b3bb96e5955b5dd7d4f66f418d93d1b41757259a2643cb6232512d6894e13e87a5668cb572256b92ce4ab5) (br 74 (k 8 15 0xa99625d2f22293e9791b4642bdf55db2881a37531148da7d2f6c8aac4ea2ad02bdb55a28aad53632589b4a9a6e8dae33d1379ea565249f445031dcaf0f29ca0ce0a4da229d2b59979595515c84995e2691f65604cb12f3994f8d91b558b75c88753d1f0311e5cace34e6f13155b2955a8c3c32c6f59d0fbe8a764a470b56c749b91913e26a569ccf48d539192357227f3b4d52f155ab933bbadeb3a5f0b4dd1f1533993643c3c47d0f39a962dd722ccb9478b3ceedf132ee1752e2bd6e2869ed066f1b56c948b) (br 142 (k 8 19 0x25a21c8d27c8fd38b743d3755c488ebc11d91320cb32aa16d129c108d11da1695ae4bba9e97a1e112734a51b23cee2d45591f554c4b90e8932e4cb2ac4e2e462244514e694a36479dc76554b94c53d22824ce694a3677278d332c39a36479dcb222647a5648db4abcf4da184551794f68a3a9b4a2a6a9117649ad5a214e5066e3468a650b2d3d0357e269b9971b11a4d99669ae48994e9ba3d521352d6fa3aa773719c9a9576713584d5c4889122552b75989c954548ea3b1312a87685912c9064a1247a9b554c4aa44a4d3ead) (br 70 (k 7 12 0x91ae53d246d1252a2aaa2a5032ccde176b2345192bd3312e84a7a6994f2928a9e9a341499a921e4a489a8d5519408a72135791ab4389720d684a051f2cca9173130414093f0b0c95496741119564b3408a964cbd5b25) (br 146 (k 7 15 0x9e994b31c412e6d5752d8cae42d461194752166a4ed35498856488310c631cd434cd190ee2449b438d689c2c9793f3528689cec9d90e934088f34d354bc5da6669c2c499a70f0cb2eea64ec97b7c4c5dcb728737a0c6d522c5355542dd56a2c651b2ce5bc4d66ad) (k 8 17 0x6f2dc931a43faa48110227d728da6e4df0a9ea32752521b294e46da4a4d95c96553445265a242d039895759d3f42e3345232205a185ab2a695791865226535526e479568db0a9484fb65292a5550b2a8a5281d4875e09654a555c89552a42ba05722e51b13f458c9a335232a682a4b319d4c8c95c89a0643a7c87cbd5a1378da1e89ab4b328a59c64da365694a46911ea91522089f104d223cb28126a2ca64204a927d5a29881d569e95ae485a47311334913b42ede4d68a8dc6420c9743d2b36962444f2d1968466aab8cd67ab504b9272d6894e3889f46d0f40c42722d48512c46916309564a968821f291d66ad2db454ad4b210423c9b2ed0f94b4443c4d2c5a30914d4d65259252b2aa23aaa70a29c975c91229a9aca4b92243aaa49a9023a96309aa887c2d2398cb55a85))))))))))
(br 134
(br 135
(br 151 (k 8 16 0x8b20c772ec3554e338ee65d2e5d8ad2e4bbd99cc19d565397658456976d9424cd3990328f3325e2c65c7b27e063ba6e699671dd37398ab06ebb2fddc609720b67759c56a9d961825ca9cf63f862972a7418b9314b7dac5ca0c7b4b8cd29296a1260a0c6b34d6e13e7715c832a635906b75dc4c29c855c99a62853a2c6b11cd320d6e56862d9d2e214773643b8d641ab5768715234d331a69996c99a27c719a849539d0fc34ed299aea84eac2dedebca02948a9426cb8142842a1c3725c31aa695adee654d594945bcb74de9280d0cbbace92ccca18e699dccee54ca9947b391c54c69b3a1ca70b69714e8b13354f1a4cee692ab2770a751d37a9916b79688b16e4b94d3310e5ba0c324cd2a4ee4fc4cd3508c5af2b7a8f5334eae192ad2ac99a2640896b90954950225992c12edb29b) (br 148 (k 7 13 0x294d50c958d031726498b33b39032de568712d36565aaab2a89a9a49655269a5b47b29c96aca6c87b5b4d1bfcdd4d1934125a549b2296c349a9abead8b71254d9755355b34d41568d3506c268ddca6b7668e3e6713) (k 8 18 0x14526a4cd4192aae26680d056b5955b55e5a59440d0f4157e569bd9c2d284a9245b2af23d8ad6a933286abcb525266a1c6c8dcdc40d4ecb9565ba6f2ba0b3496a6e50d519aa4a5454950e362932d4c463d6e4baf64fc6eb62c3772c2a19a75eefe59ca7c7d0666282a1a4a98ccebf130969b2b9324bb65cb755e56899878d892a7d2d4ae6f5923624a64ccc596ce5baaf2b46d0e495374ac585494951bb2a6735669251b2a0cad2a167adaa32d16159ecaa8a3692cd5434de27531334953189a1254495a13014cd139ad34496ce25a4546456b559a119b3a628725499a628ca5a81b36834726649537169608c1a8a33754a853b041dd36b72aca3aaeb2860ccd3181ab4a4a0640d5ac56685f4b7a8ccc5f6a2a1cc4a1cd432e67415249aa83534de271d)))
(br 132
(br 137
(k 7 16 0x43cbd2948ca7197371763150e2b4c14b94e32d0124d2d5266e27aa4cbc97cb497a5b3514f97a82a8a7a9aa6f292a3232493d545495354148d350ee238ce4394e5b1284bd96ad304b32ec59adc6f6909726c93334cb568ad6495259d37609665b8a925ea9ddcb759f3e4bd2948ef66d0cb2a4c14babe5c4a9c04bb5557f57d6e2f6aecbece18acb25e91d252d9b9fc4bca7598ad65992608ad26456acd76d9)
(br 102 (k 8 18 0x2072f4aca0a5e39cdd23137525194b5254d5034fd1b1425693639cbcee1432f4953548d665251b495235ed024926a9191b97a6e1928ecbd4740c97a6aa3cac57a9f23ab851e368ecbd234ac4752b97a8e91d5f3e15babd052b1195054752503286af2f28f1bc69475053515e5095a59cbc97afeaba9e2ce8f2b0af1cd6640cded25b14f4fd4795aae9b8a3a6f1b9aa923252b8c897a864a26ead2ce3a18a92943472828ea4b6f919b42de6aa08a1215494b65e1672f24e8e4be062b48b31423a921baae5bace461dd232ae62a4692a84935252d9b9fc4b66e8d8c9978ada392f35646d9) (br 158 (k 7 13 0x870e24ca9b3525e8ea6a750c997a6e0feb49b26b236870d6699766aad25a95a069fd549585bcad01474c925b59978ad4768f45064cbecaaa92fa2a3414281d1d29474c9978cb8d8a9c752d51e6e206a72cc57a5b3795b149ba7e404ad32547142818ab57a6f2b9792f96869cbc57cad379482ed2b4a50631ae6398af819a72f27eabcd4baa5) (br 151 (br 67 (k 5 10 0x2bc630c67b0c6cb2ec539cd0310156d5e4bb062d976830bbadc8cd3) (br 53 (k 4 6 0x538ad57c0c57a068329e538e657c8c569aad3) (br 60 (k 7 14 0x34c7314a9a91947535629aa47547326ae53d47cf865a94a3a3ac53571a294d555ef6490b32dcc932c9b528896291a315aa6d15d5353515e65e352d55d4a345aa5b08b6285097d664d9967f09f1d4854e9aad9) (br 32 (k 6 13 0x152599767759c2711cada53370b323d1cb399c91a06a4adcd30a126432a0489568fa428a12b4d1469aa2b58a5d) (k 8 18 0xa3acd2340cc98eab3a4a459cdc72aeb4a365f0dc29cbe1be7c418e6819669196eaf12951d7959d49819472dd67770ee5b8c64188d59a6c5691aa2b4c4db66c59493669e57857a6cc52b4a7398cb5252d147a9d5cb5a57452de4bbae429b47f25bb32a7a325aab92936a8b93418a4e2db30dcb7ab6af53c629ce461a36d4ad4953e065154d2072956da65d1064dcb72f9a61baee20c9f22d5e18cb334d3631485144b4a9265a5aaba8a26c4b2bc754a4b63fa0c4fe5aab9966c98c65dcc2f93757a9f2315e559970313650b4cba1716e4d4ad354c52356626c3712d77318c9399474ad675260651e46699b362d4f2bc569cc398f665c0ca3ab72329aada52d32e89420c8b2153548cb7578c532ce628e5b9935360c8334d36237032ccd3bb94f2bc29cee730e6a795f0329265a0696aaea28fe830bb57a9e39c8c4db4cba33))))) (k 7 15 0xa3a7eabcaca3a824fd3751d574d6568ca360c55568e42aa34123462b56462aea2a7ea3a532b46c4685dd1d5ba0c8d0e13259b148d2568da46872089ab1462b548d94757e46872793710e6ac8c6a8f7352e9234dcd759)))))
(br 150
(br 171 (k 8 18 0x2c6a7ccd114fcb5c2c5966a91846a826aac723a3a7e1e53f4ae169bd64446caac949a9a82a3cf427f7788ac25869ea2a9214a3191a2e9dc4f1362789c374dc4d9a2b71a24da1d765dd4f13dac9755a5cc5badaa2acd5380891aa6ada9c59e5e8f2f26aa9a8291a16a198354e6e4bd2342eaa48e8e1665ba16a390e4b8ee834943ba46a74dd5a5c5355ad5966d5351d2310a4dc2e5616641a9ea9cbd434ac62c2e02cd18255a8e2bcd916f770eea390e5ba6c8f26697a8e9b90ecb152b4b45762a56114e65da49fa8f59568815b4a5515c55aca9cdd474be0305) (br 155 (k 7 16 0x4a492b8ab2c1aa65c66b133353d20226ab346d8356c9ad4cb654c6f2f083172bb25cc16a8fa4bc9f4e8b3404591d59a4d49acbd5a95b6462929446269e9472b50128e296036997a0a6d2229aa5260e8e5b6a653e5e9592954d473353d2ce59ab6a9b069acbed27f1016693e3654907bb1ab6b5d660aa38cd9a8c9adec1accd350e5f450addc4bb4ae22a98989b2a4c168e58e5333) (br 151 (br 163 (k 7 14 0x8716719119d9dcc81b3e99b4461d9759ed2d0b4e92a7e4fd33b9a6c4f5674d6d2a0d145c6b6b9937592066c966a18b72f94516e2ad2f33206b5cfece50ccdb0655ccd5b53ddcdb91b50f0e5af3e6ca8a5cd9f9996748d5b5dd73286a9e1c724a51918b494055b32852ad749c18b367d1b516834f) (k 8 17 0x8ce856b564a2c4450eb62b76729e666ccd444cc1366c28caa64d6b256d1950577514a0a7b5916655906add3f1a54d4553fa6282564b94a4db8d4cd4523294b678a5c4a0da4b9364a0ca519db98d54d591074fd48a0aee4feb2a7e35454ccd9cdab49ea7ea4a9e1a73d2ceadcd5493f8acdbd492b33da288d3349195659ab5b259d2315bb3ade67550bea78224ea5ad425664a459deee5653526b69514d926ad9ccca29b23f9356ce6687b382754268936770ec569aa4f18c2d86e3fa8a99d4c8b5baecb095a18ba118b6b24a2254d6b29eb0ab7770ba9aa2297222b4d9cda2b69710e54e9eb731b673f9115048291a669125ce64529532cd525cda4b596e9ad268a2b535445b301)) (br 163 (k 7 16 0xcc94f7794a4a32e22516824979658d454977a5067f331065da7f2b28218d2169eb995b23246d0cacfe445531636ac8c5cd65bfd06d2237414468a21db3592469494e46d43a0a573d0b3d0b6e566ea62a921a351505311365697f4494f6953cd913a52ae6a7d26669f853da59956549818d554ca791c14204b32a492315755246e2826ac8c8cc6cb62cd2b3f89915aa94654999891acdb2cd) (k 8 14 0x2a6cdc4c81b0787176aac8c4a70f434cc5fc628ef010eebb554d9898a0dfd012ed118d882ab4bb99ddc41854e347f4ce265c84a523c6aa699c4d76aa8a9c4d4322e02b74ac5af3248eda3d95358cd30ee2cc8fc38d260c4caaa0294c0eee4045c90556a026d15aaae1c56a02aa96c89a46d920a66b0e91d152e256cd4f5051019e9234ad0166a264915aaaa029596cd9539134acb199a9e9777799cfc1435265282e356936626a296354d054466650559446560a7bfac65dccc94a8234eb30b28294e6ca29a681a566cdae7f67)))))
(br 129
(br 108 (k 7 12 0x404558cd0fa8291a4aa56a953b2489a5e4bd6744d9635553126559ab234bd9aad0954154e56b04919294ae5e14f2bacace89ae497a5299833994338964f2536d60ca7cac479424993e37a392b4cd2315b2f51eae4ac8327d4eb3) (br 96 (k 7 14 0x11b12e4fd4e5b889b147d3349e8de66a945694a66c14d524da44989309c472aece2b94f59d2f4b92355452a7a88a472f4ad4e5b84f9cc8c95ab0ae77753e8f33024c76621838ea0b770b72563b8b53d1199a7e2b65e91a57570ab24ece238ae11e8eab96e6d) (br 102 (k 8 15 0xab22480a56b3abc4fc23c8343d1c8ea475759d26579670ed4716c52932835b8b72369323da629f4761d770dd572dd56ad2662249d135a789639ac667a39194fd2b48c3751eae25e5f0dd7744d6eb3147599325095a17c7b0dd7744d6e4cc3711c572dd5ec52ee34d2bcf93f5dd67192559a72f51c3395e428de8a28f4558c5795259cfc6496e5995357248852261295224a74ba9e4bba275118a3d95659a573f2be664bc55551abccd2b44c39d1cb6a7) (br 78 (k 8 19 0x5841250ab08de3c9fc3f8935725210c011bd612147f3c8b0ead3f24ccc0bac91a48910642a829aae5795265e23234992a49260a5e5499e92a4bc87414c34512f3fa0a4bd0521e8a26627cbc51d655265f454149289e6482a260a5649124ca9294cbc52529979753d415132492f2550530e348ca82a4a5220b45b091b12f46e8aaaaa6a1a92a0c7529bb93d44cde9ae0459cafddd479987f04ef628698c7523ab8949e581368b912fbb8dea4ac29ae042ab334aa0a43e644aa0a43a6261a2dd421e5e445315252a585499e9312b54182aa4998fe282254f31d4453f4a6ce2c3895e5499e856c8d1146e0a4ce2751) (k 8 17 0x53c51e5691d5c7f11182a7a89ccc3555a4a894ab46895ad5584da1aa56ac26dde8d51f432cb39aab47a116a3adc8f24cab27cad32cb396e53a66af42da4b48ab1052d86e3fa6689adcaf428b3a5e899fc97a265bde9332ae649593d2550544c3720a8996e7e48d1dab91359caf9990535495a8e344a94a6a88d9fc5bde8a0a52ad294d5445613695713e95ccc568fa4ae36a38114799923ab92f4d48521c564da554c92b666644fe954148e95a4fb56d37508ea56371fcba21c7753d3d226224c8934bcb90fe40b2cb3569491bc2d5dd61468959932f5048d27d4a15a4694962cbc4391a62d644ac835c9422e4cb5492f59d5a9516e56a3b0542837a546b14a5ca148715a64c14c24bd591429541415e9597aceac8ad5867a4f4d62b60a43aa4db45)))))
(br 141
(br 108 (k 7 14 0xad959516bf112236b0c982d34b592b6acd44d5672f48c2ee22a68b6a7e6a978c11aabb1639aab4ee2acc12ecc926aad2bddc97a4627c6095a77bbe1c5d95a670bb9aa0a9185f97a9e8713e2b56695a5e1cc8f12c5997c2fe2c47d8d4f4acce24695167054f4399964f9572f1365591ecd238bb2e50f47) (br 102 (k 8 15 0x1772dc9723a56a573751c649115855218982192b75dc80a9337c0935cc9195253d186ea314b32b45be0443984c1c69b42bd11979115466e23b11a3ec43992b5988c90aad2248f284c52cf024073206d4990aad15ea1292b3c69241926d5b92fbb95963551a398124e7c2851258d524ca322a5791a549809492663a2bcb74dd92958aca3311a3d144c9125484ddee6e4dd6615e50aa49956a32a49372dd9295911214a15268f33) (br 96 (k 6 11 0xad32c278d65798a6595b2f14a6a98a791775ad239ba7ea389f2b65e9523a4b8cb24d11a394532d113266e26d6f0515a5255d5466e4b8bb3256f13) (k 8 17 0x179465490752165e4ab22c192b51d239ea0b6930e5bebe4ae8e32e6e7f0be464ee2db4f69d5f4ad6e4b9499ba8f330569aa64b13415e5499b8a598a5625f4160d6d4ac922629eddd3751e6625f415b5834ad333f89ea3a9aa5e4756321ccf7725e970d164a3a80a56b7135446269e92b48d11ac92b97cdc9a9614f6928885f65d1ed2a90fa3a90a4dcb751d9d56cb64a89eddd2357d3f24695cdc4ad1e662473714f82ab3473f8416ee918b7afa7f331335da573720b4709f4ad239ba8e7f4ed4480992284cba3a5612e43abc9ba4aa132d5a5dc9721d474689521d055290526e3396e331055266e5b93d4728f9f26e4468f8327ea7a8ec1a568726e9fa8f3d30a2a6ca58549998cba3cbd3a142aca5499a8e28e5bd4e032f15a2b50150996aca9234c150b45))))
(br 162
(k 8 19 0x17334c56aaec3afeb1810f81b0a8242e22a4a9d57648874f5765cd57316cdac711a3c8d354dc509266999a34e5e4f52f85cc428f232ccd350d53979239bc945fd552ed47506469ac64579b24bca7c8eae5057358ece9ba8f2b2e68c91142d413655551c1dc8549a86549815552b1d4ad251a29595f51e324f232a4a225db390b54d23216a9a46c123295aa6d99e8b3a8e275753069e3667a215a31111148d3a32d252a88751cda2a46922549429b260d8541978a3a9f2f4f4d126f230d1606a264c74556be445499f93fa39476cc660a4745bb244fca5bb96e466ce9babc6055f9d214c0a848ca56d923a97d941369528592264a98ec4429cb74dd92aad259b33)
(br 168
(k 8 15 0x5db0ea3c8c91cdd134d42d9b295cc44adb244c922dc94354ad5a535316b329125d9925ceae2ad85daa4fe6c8a3c8d1117f2b573aba9ea3c7492a8227f2b8883f9e4abb7ab4d55818ed9d2a0a754853a24a932d831d5251109baaead2a655a6cc59577354a932504ab064aa7b660a55d3f4dd3103ca56ae41854a6b57658aad5d6960a9f1d48e7a4fd4f3429aa236711c571726297654a1c9fb36970d9af952a72dc2ee22a68bb94a83378995351d0b28f231d4a0a17131071126aa3aa685a832b091a244975e91a62a926455746bfda6ae2fe419e454e0513bb8932a43cd5ece5fd13a79555cd11a3c759b33)
(br 171
(k 8 18 0xd32c6a9af32556d3d0a7599a6a9cbc405a6b9ac6a6a86a3cac34d9395a86a9c2c9799aa3c8c9886acc5614463a91a5625c52abcd327eaaace53d7797a7a48d1d82ac29d13a8292b9e924464b9218dea0952b0a625525e6053f2952a23a9d82a7a6d1414454d4f52b4ea6279ae96711d51d532f11d2b55305429194c49e9e43c9043bacea9857c746d58d06a38b729ccb6495a95a545548ecf63251e8298c1582585371815863a97ad33d554c0ae218b61b4cd464c942cb7757d92959aa1e5ad5c55f8eaa6a397353e0a91cc4988aaac2b9dfc42cde3a97d04134add54793b8c951e7e958a12ac8a554795d53f278772c8c50eead2acc62649fab4c5284da4752b51d671912548ca16494148cb3aaa8f496683566a85a5e88a8f19534b1a9f2317658e92c095a336c32527b2b19a9ecc5b333)
(br 174
(br 153 (br 108 (k 5 11 0x13f4a488cbc88a9aa9a46948c95565ea725c53e5297d9c8ca5694d1d37) (k 8 19 0x812e52904adde5e89a7a82ac3691134f58a14295baaca2e4c932d49aa94a82e04223814fd554a889898b71fd0e82e643565e4ae7a444d5294b74de2627b11505494a949555255051d82aa431555b4a0a41462254a4a525d555054948d2b488a92d5548f44167e3395e0baa525e89ac2c52328ea83054e924948bbe044921843c68b9379134f6c25057958489ca5315495451e5e9590e89850e053f44d2a5d4ea1754a5d60a227492b52b4951d1ab41227614a5526d0a16a8a15cc4a53659d3737abc5352a52a0b11086cb15e62aeaaa8eb614e9e422292a3aa925479b38bb51d554765e25ebb314b74de26525254754182a1444488996790ce5e51d554fc8eaaaa4a836715e65cbc5b8bf3d4a8569dc5725ca72dd3789865c651182b04b394149450c670259c85286e6506ca4f52547495cfd47888c0b255551e92cd)) (k 6 12 0x354c541489a0a85176791ccc12464982639b343254797a2692a4651e569b9b462892d9d7751d37252853681bda583b12b66093d44d05306d25b2469ba5248d13539254dd29b68f659d3751e56d9))
(br 108 (br 177 (k 5 12 0x88cdd6753c9297694d1c3d937929351a55356cc1416264c6169494715aa79193759e573f) (br 180 (k 6 14 0xbb2229ea53670f2579768725cb3afeaaa56a7252a7a63474dc44e62aaa92a6a3291a5212ac9354852b445a7d015393115a80a9d293280b6a989a52c9404f64a6da51e573f) (br 159 (k 8 19 0x48d294d56d4e91a3691166b244654e94ab2ad2da2aaed0126eb3cac1b65ed6b2224ece89a0a565135692946935075aca26829b47a48d5944d054289aaaa91cbd0544d3a44d23246af2ccad66e642746d234cd5fd92255255fd5a1676aa0a46e64855b57680923a389babd4f95f245dc89cdd672474719732465294dd235653144d4e4c52546529b6855b25013da57bd0f6324ad2150153ada959355b54f4c491d65052b298c4f33b12924c63291a521136492e49602bfddc91a5337222a6a536751f3244c3b8af7761c6733223a1ca1a276751c9e09d4d92655916c95fcb327c91d1d015392526659c6529b6859d7f9996749899aa57f89b2499d55013ddd40a932c8764972569771314c635cd4714ea3acca3d4e5e54e1629d47919432bd6753e578d) (k 7 13 0x2eea3aaaa7cbca4a6f134145dd92b8afeaa92ea79295557fb39299b87955529a3dd4b38bb44d29554649e6ea232ad4ac8659c4a68f753389f156c94acad4e9672533757e94af929444a1ab6a9d7ece4ae9e4b888a9a94b249eaa689a92a6dc4bbbba6f81)))) (br 102 (k 7 14 0x24a91a578d15a8092595e0453d5951e2295a468ca924652b3691951d3748d2b1bda4b394721575b98b392ebaa8e95dcd426e4c6d85a564498aaa9ee25715e5692c297d06ca48d1d4948ea4695a7e97d0426a77254b35794319c08c0a56b4d3cbba6ea7a573f1c39aac6529829faea92d1e2209b5495e5596e53a6ec926e59d5460aea9fd1e9333) (br 180 (k 8 19 0x226a5414d52544586a94b2f1ad13414921246ec10ca3e95a4a93f222d32bc2b4c5556269ea0a4ab046995e4158249c689f97797911b392fa3e34c24bd47deccc828ea3e9826292a4fcaf16717cb74ab06663d09527d0512a82911525aaa99986aa6a828ea3eaa456984c52ddd44fd2a4ad11474ea82911265615293f6a9372ce56902a3a0b33609b450911264444cb99b047f4a85cccc99b045c9826d5298a7925244d052486e32d13414b6608cb2b456c4c65c14aaa5656a544a9673c95589a0ac199a1495a524f49ea6a9bace91c4d052488292582124c11d46e525315053728297ac31d28253c8c51cbb27e92b0a6a8ec4488cac5553589a5f2915589a7a4460a2dc5f4ab06669d) (k 7 15 0x12f5d48b12bb3a6ea39b48cac22231323b2f4150a49494a4aa4d9c57293372dcda255134153a5353d1e4a4a62556329514f59e22b9c4c98aaa8cc16ea59c65a22a4c4d05095c0996a4a232f51f7a14e88cbc9759cb712b5bacf4f26294cdc97ac294d1f622224c6ea9529288c4d05cc889cfcbbb6f2f53ca7a5ca4a236717664abe95adc4ad1f1b33)))))))))))))
(br 142
(br 129
(br 83
(br 135 (k 6 13 0x2b489095225193d8e6659164d5069d0ad43b16b192f9d8922b8c539d144a99a58aac2a4cacead32915227516b9) (br 143 (k 7 13 0x18c772cc6290a8293a2752d5a9293b8b559d2458e46d98b7d0b1ebe927710ad4787317d565ca52b888f2ad29c29642d5334e85f5587722ea64bcb122d72a2cd444d1e10ead949724cd3aa904d0c626a74bbd545a95c73a29454797322465ab53da987317d5695) (br 151 (k 7 14 0x255092a29ea66abcd5231064590f4715a62a929a935398af4eca4a6a7316901314ad1d88b249052d4af450635568a254ad4893d50d55999495aa745a888e2ce61b8c92dd35bb85ac4676ab1334e9676fd2b4ed6a2a55ab913a17c7321e8f29) (k 8 19 0x67d4352db354d73246a1b3e7358c5aa8a5159fc1a973b172cf8e648d2bb1b16283434ada36bc9e9623257ddba578b31658e6c559a7839dd5cb1a56a9a9654e86d98a1ac655d1dbf6cd83cf8b1b674748ce6c595e89e5ca1aaa898ad23495414c5afa42ad51e16757254a94e972576538f28e2e55351e761b358d3b5368eb5276914a68689e1cba9334ad9bcfa4648f0658a96828cf9cc5159a3ca524aa973ba3dfc9d962c1a0aa5858adcd350e8e464abd85ad6052999a277713d4273ee38a4dfd2b50e76bb945b19330cd99a7a7362d2b302478f244ced23aba276f1811e5559d93b54e6695848a8a5aced4312a54cce8f67))))
(br 92
(k 8 18 0x2252e4793e3a9332d25a3a8fb515145b8ab2cc8b9788b43a26a906a2ae359c95243e5a2567d636a220c793aaaa0db2d16196cd5852a35526a5c6a236dd489aa4ca1947509e3a864a1e3f2f23e2197535185438a92ccbb4ba2a7425c5d44daac106d4b9321628b4ea142a6a2ae8f29c9825e53152589174aaa8a3cc44a92ea175128888b2247b32483428d1c6d442c4a623c7944e322c5a3393053a9507952cb15de8e648852c6468d10610a4ad1c54cd523024a1e8727d3a42982834b8831ac7359d5e4796e0b6b720c8f2bda64b53930556ad0994b9622548b20d6e57889a75664fb149788334c8d2649531a5dcf69f48ca390a8f438851cc5bab9672264943c9f26453d1f55c954be6a4ed0f889ec46d2a94aad2e25e55d5ca5a5caeb5)
(br 101 (k 7 15 0x9d05d44d3a2b50f5514b3584b93ead43d144e52d424a956cd4328e6194834e9d427c918daaa9495644cb121d3a7d129274732aca956a1446c732ad5a8d236558bea8b191a4892a46095245b253a9527a96a6208925556a93444fab4b32c487a39452ad8f46cde28aa78be43d1d8755e4627ca91dc8722caf64c144f922425666089761d6757962c5) (br 98 (k 7 14 0x25cd46f4449d27c4a93e8315325c2c505334ee4f9eeeec389125c95b3abc4b8ee2455e5692a0f2950be8998d3a2d932b709d5b93e164c12549f3889727d5e404832744eadcaf2549fc7a4c25c995b90512e954e93e2362dd872ba455e8b20a0ce93b387f0fe6f27c4993e672361713e3389c4f92637a3889c6d293541dc93998fe488931fcf29d5b8ae8eea396e9d0dc2b84e1ba8e73356aeb3) (br 104 (k 8 14 0x58a75090831c57f44cb14e9d497a7a5490e5787156d544e8418e2ad4391a35d1456849a755e5896e950a9568af2b4a2aa52b0511615d5620a3ca52ab4e5094b422d2a3baa496952ad12ab15b89988f6715c99a8a1bd1d5708b5495ab759b543d83dc45234b84ea0c972555e25d1b2a4955b898d1d7759c88a5c418fe4badd5608f4c68e4715d6616f3925d5d106898c926339e0dd44b8c9164a9bae34578f526b5) (br 89 (k 8 18 0x4ed3346d1f4bc44ebe23a9e152d52d6222bf3b28b4b4cd1f49b1f6705fb7aeecba26236a5d8c4b4cc99c4c2a95aaeceebe0f33b44c9da272fb394b8fadc418de48d1b4cc4b3984ea526a9567f0f2948be730e2c7aea8f27e764ed2352531b180d9fc0f12c5b17c524fe25aac9f20e9e274912aa47a52ad0963a8ba154d24493b12d771ccde49b34ce11e558de4f8cf3b5dc47a37630b8cfaf67f5a480d153311eb5138224feab1cc4a91e469bc9f19a56912489264f99c6e1aa5f12c4e8cd4f5563c8b1516533b32e41a3f635bd1c4e8ca39a8a48d1e4241e52ab51195252a9891280b34a4a024aac4ae2c4d51dc6ea38951e4572c4116cd4a9622b552d50beb1823bba756f57) (br 85 (k 6 15 0x39a7747164b196a9da9e3391e9509c2d52a3711f870777755c8092a970474a906b709613aee339929f) (br 105 (k 6 10 0x39a768f20c9307752d264155f771534ec93a78b15168e97a5c415264192f570951fd2925ca6578b6499134a506b7) (br 57 (k 5 10 0x25c33a3c9f06d0c4592551f438ce0ec899548909d453b86744d1e93) (k 7 19 0x12a898967f18c4aad45b47c27a954e9aa2269d3569e2763e872523711a51cde4499c43a0a89a5c318b651cce4ba3e0b12e10f6710e9dd1d57226971d8de1728e214891c56e4b8bc12e37c4c43a54714e86f25daa44d1f4f6528d9dc438ce89a3c2693e31aaa19c972aaaf0ee439129f4e8672dc4a8ee9727daa10e2eaba6d1165219c9727d1e831aa4788e338950cb29354a78ee4bade53e8f1b23d266b))))))))))
(br 104
(br 132 (k 7 18 0x58a5e65162752229ccd44f4b1aa93746e6aad0c9176368ea4b9924fa4491abc892a4b7438654b4d745049d155a8d28a2d89348d224bd5a5b89c9e5662b562c50a93c8a93150e48cb39789aa8e39a47570b78d23f7b43d62d5192a38a2c7d479b947525679e98d5165b05) (br 150 (k 8 18 0x878aaa911352552890f24489ab9264555112ce87b0aa9dd4ca15658c3ca3aa27f233339a8b32acb16aa7421d3b452224ae3294826aa4b0a2294a928910e4592eb11235884944a64559621aa75aac2a8a6d15255972588b1aa9f4a29268d1194ae66ab841879194a45893a94b54da275294668a21c87c4d2f54ab447d0b05f4e9265491b67438932334b15cf213a3c91ba92225baa69add4bba3e8796f8f899470ee9d2a455a5c8d9789723d62b51264688744d3a4e489464f2c52826aaa29888d5148916aa2aa69305) (br 156 (k 8 19 0x32caf2e52923c9aa445c9923ca821523c922c927cad2c4b92bf0a12e933253751d8129b11ba94744449a223c8a91e49f2e4ad64a56ca2ceabb0b7d5851b30bbd48e6a948955352352d3d4be8a9d11f16e59963b93c84edf4a2a08b9254599629d8cb5446cf225e43abcad4eb148f92652d1f576222ae519a89321c952456e1651f2c69a4d5535248f9265b95d889b44a8fa56ac29e9448892635e592f44e4627cb323eabded5352662b5) (br 141 (k 6 10 0x2bd4712a82b2c87d25110a3d752b8895e94a92b51494a92f35a0b4515e25e9741596a48a7adec0a4d495ba8f51) (k 7 19 0xa7a8f19505314ed5513388c3d2a17599c64b93a8b0aa7334dd479a88ca55554d42c5970fa5a74266a95e62249922a4b54c54149da928fa22575354f452cb1aecc498b24a917254d84576de575355c9ab19277292e28ce0666b52fa5ba523560a59d238584d53a949aa771526916c4d53a48b2e1f513229e8af2cf754f63282888a32a4a5488a9294a1ca1cbe1f45)))))
(br 149
(k 7 16 0x60c9f51c989aaafb36c1a8e4f6deb09569b95d2ed73111675393f0b0c12c4ab265aa4693a274992c4af628d52b44e91acd276539574bcee8fac56627492b545d96697ab552314d52b53f091011e696669622c4d5274cd4588cb54b52b4da59d373b94720288b34548ad3f8da99ac566297474dd114fcb422f22a5a7a97869cbd839b94b57cd34bd0e524a4a54a4a868b2cc27bb359b0699c4466cb68f1b)
(br 154
(br 74 (br 141 (k 5 8 0x15350d332a299aeea5cbc1dd6e99d7ca2abb3727a88a9347) (br 128 (k 0 0 0x0) (br 135 (k 6 14 0x16319524b5324a913656d4ca995c4e96a651365688b8caac4e9525aaa6b90ca8cb5466aea5aabb371816b5978ca6e5ca9345) (k 6 19 0x4ed2344e72b493351ebb1952456b24a9139273114e9525aae551113545734b2268f0bc91f3957499c46faa8aac8988fce54b8cb555312330251cc7338cd1537)))) (br 84 (k 6 16 0x12f8d825e3fd853a8dccc4cd39b0ad3655453d8993d8490f98ab40cb87cc53a2269ed84875f492a7b1b23cb0cdd31569f41fe269783f91e42c4d2f21d5a185516a8975aae45c96644d2f56a1301) (br 69 (k 5 8 0x4b459b1462a64c92e48510e559622c5669d13acd) (k 8 19 0x5ac4c914f5092365c96a24daa7912211ecb2dd3ab12124255acd25ebbabe15a9d354b9b3832d3a30ae52e9b896cdcb516aa725d6213a8494c5aa2257a0c732ecd326c275965d9366992c2e4b529e662e4b597a36879ed0e15eb5424d6172b52145ca74f29f0674194e2b522335264dcb74d82d5728098b612c25328f1919657926ad4f45f5458ca7a4de342155a598ad2c485245965516a42a13254f93c9691b25a4995e9f5a90a8499a5916a4e8b1336125c88da4cf21720fab91353b112143c8d6930b14e90a10e9d2155acb4f98c2ec7314c835c91e2e5669e939515091191550196a8a1567284a4a9f5690a49496a8a42ae51f405aa445254ecaf2b53d23c97a7a89accb15a99a6d12f2a73346d0e46d374cd01588ad2ecb5356264cd374267a3c91926e91c246a91f390f2a9ccd4546d6677))))
(br 89 (k 8 19 0x9348cb755c138c52756e44ccd4990544e47990cba39144266eaba461966729c6591e8e2b56ea923680a54a3a6e27697d1cb74de725dea24b6ae4e6964dd054b68a13ab12ae36ad2cd4161248d6f4bc9e99a48a9a4bed25ad1c62a8a5acde37492ee2dd23a9b4ecbadeaf8336369d96f49a39094cd4eabe3c9caaea29374bd2384896d1e360bba38ee53a6eabce4bba6eabc2482cb48dd169385246978b70cd9b96f499c975abaa24bd13a59494268a26e4a68f498d9472de677b26eab899a133755efa44d3346d6e919574dc9bcb482a6f0925e9bc6e9371226a98a3d4cb596aaea8953a59494468a4dd4513749a769796f5384a676712653aaec791b44d6e55e46a3913246a5a7697c2491a6eab96b2d246a3c6e935d) (k 6 13 0x9ea0a9291a5a9f41bd1144c934da2429d12808fa5aa3c274ab4d864a269ca2233a74ab2d61e8da54a592389a5e21cfa4690f1652a5856ab91454c50a92a72225312e53a43d2acb))))))
(br 130
(br 129
(br 145 (k 7 18 0x24c5690648afe9cb0e2b5554e65e9fa5c5b49166d2f599063f91e20d2e12eb154cd5b185b54c6320c6b2a697a788f2a4be16660b543989f534bcce24d0f47055ab57f554373269e2f89732c372aec6a388b17c732b89343d5c20ca9962979cc5fd993f4cd5b5fd1f5bc5fc58b7b0f2f4fd5ea7316319064386e22d1f578834e58b25b636a962b7) (br 141 (k 7 15 0xad32c34d415ad519c93966d6b9f8a7cf42955a32e7397978559964aab5638fa5c32d566987358d4f5993e314bda86a9d3c5265a9ad8cce2ac8b0e24a9974f1964592c979cd2e1929334ccb43d1c64a264fc62d1e6a2834f44e5e96ddc2733d47d4961d4b97aeeb7ac6ada8621c558b6318ce4990e5fa39394bebeb7) (br 137 (k 7 17 0xbbd3d674fd5f2ee53f06ba93f4bf4e3645a9b29d0f88f9b42b20c9cd249232cb31d8ae0fe6ca74caafd8497a678b2be4bd5fb09ccb392626296a754f6f1024bd4e3989729f0e4b531bbacf5311f4cd2fb392fc384e1b88e2b90e4bd5f5b93ed5049d4c972ce7ebfadea7abe8f) (k 8 16 0x1574fd4728a4c67f3928eb0a8b352eea7a6255d3f53caf55959c58d9334c16a82dc9a68aab5f4fc9fd1e8b331415996e6098a2754536436aea62d1c9ed8cea28f3d504b1cd5554cd062a6aaa8f3d464a3d04bbb7ea0aa6a2cd4a2aff334884f4d3695e4590b5a2ad266983192a55a16a4ecc4a39479fd148cccc558ab514ae228b0d45453dcd5931f18b5454bb093153d3da98688d26ca939b193b11426895aa9a28b32b5ab2f145524b1ab2b2aaaa3cf4a3a7b418fa6a18b4728a9eab4c997c245a8b55168e5a4591066594ea2c24a956cb44f66227d472acd5999452ad619aa5a4c44f992aad844e542215124c54f4f52a68d14458a727f160cf8b3996162e9e57aaca4a8a96a7ac6aaa9cb565f11))))
(br 104
(br 132 (k 6 13 0x11f42d1144d1946c8f91fa2a23370cb5263e88a268ccf4235764f8a4aaf234651f4468e6495a9ecbc5263646d378991b516324bcb191cd45289eab5372d347369373f923a2aaf2d) (k 8 15 0xd523c5362247d2f42d13446d22acd58c91f4bd2342c6aadf19abad48891e23ed34b13389a164f54d4d6462ad3552e335d24697a664cd2f9ea824fd2f98a96859532a6275129a5264648e6e29aa4a7b1f99a6a9791f536624f4a9888c1aee5ba8f338cd146a91a56889324695b4ad2350a27a3e91a56a46a2234f25a55d15ac4b026a8aa36abb3d4d51127a47d5a46d155214d2b66a9ea331f1459ba8e5bd245d97b5bdcc3db07115ac6ca89122be022631f42d1348d11cc89f1f4c513e5591e4bad4a510a6aaa425cda42a7eb38d554ab6d232c2155227aa95aaeca3a0c53e3651d6d88a169f062a887a12e529b5313090a54ab6b2058a7ad55d552308fa126891a50a5aaec5498a5a8ab85a270120c9ba3685a7e932d))
(br 154
(br 79 (k 6 12 0x495314dd094b49ca124b53fa991e4b6c29bc4c36456d1666b0a5f1908f1ccd31ec63176b19deee2ee9c9de5e4b85d91e399a68725c2f10ea9a5e47a38a4d455b4f52f2c6c1a8649d1e6f1b) (br 84 (k 6 14 0x29f234dd094c52d25a9cc4d1f28e8fabf1b13a9b91e2754a211458fa5a54e264f4c94e5498d9ec19a56d4d024e9562b5099b8ad8dcbca291e55a6e84a7227aad525398d8cd92d049292a98a02b1) (br 69 (k 4 5 0x4651f48ca396f1b2a6a28d92163695) (br 64 (k 6 10 0x4dd4f31836b326e538a72b9234dd3147d1328f1b4ad4c8091b4e52a7b15a5594e529374d8a7509392da56c6d454dd2b2f) (k 8 19 0x1ec6ca4aa5a27534dc6495b1b23345232a795b3928a5584dac6a7d0455ddc3993655cbe8e51d2f138455dc6e588ae25ad95e54928b099b92d42539464b15389ca8b193350926e792c56eb30ad489362b4cb479262d48db643e95b394a964444d9488914191e2dd3649899ad67b23d3909399a73532726cc6d37193454a98c4e6a64e4d98da6e4668a54cb11534e956a39a66723ebb9623715caca9284a5a2d48ea2cdc4e54550a5a8887e2d926b7599b49b85dac7771fd378d8509623c9f4832aa8d86e674b53a2c4e6498a2cfd5b5255f53ca2cdd1e273531948f5153746d2a77)))))
(br 89
(br 169
(k 7 16 0x2b29cb649109ed65315466ea3ccc9bcfc8094f34e8e5396715c6ccdd47b1b2609e2bcdc57a9cb1937479fa96a28aca7b3729e671f2d72f12259c574dd4712241a8ea78fa7297c24989314b5395392d4e52fb392f139405b32d9bc4c39b16b1a9e4e53f15f339b889a1257ac33928acbd553351d4f2328a2e90296a66136b1a9f2d364cb23ebbac6cb9395069e6999e8f1b)
(br 174 (k 6 9 0x1094952d25eafc4ca7c8c809695eca7ade8f1b0b6ded458da669694f14e473731640626cb91b4ccb5cbeee4b52f25a97abf13b39635dc730dca7a39094b52548e6f3f) (br 179 (k 7 12 0x13358d51515094b52552cb1956bea96a2a671f15f8c936b796fa7ac31323e4ce273709e99b1197a129ca5a14e3bcce4a5cd634ccab5ac172c7470e657a9e3e14ed52336122252cbd5f8983b957775ae6f3f) (br 184 (k 7 13 0x7f394254548aaa4b50680adca5a2699a46afa9c8cac284a5a68d632de368f92f55647471b2a8a8a46d239c91b44e5a5161337088d94c646c4ea945d1bd5919880c44391746f564f662cb09ab132bd97226bda9699ddd4e2db1b4c52526698a1258e3e5053d8da4b7723f6b1765691acd8d958c8e6e58c3999cbba9e8f3f) (br 189 (k 7 13 0x26f332675152d451479194f89a3339058c9e48a83378093e2de8f1b0335ae3e4465e99a36202bfc6d1f283131453bc8e6e18c332473722cae47d2f46c91cdf0e22c635acce44d2f4249caff23246b5aff1f5397762d6326e8f3f) (br 194 (k 6 11 0x349018ca5f3f272a8a5a58c91ac6679fd1c2478b27280c4c6cddcaf9f92347d4796a12a71394b5b2156b5abe91b6448c9e89a96b59fcdc80922b7) (br 199 (k 5 13 0xdd89e89b16b1a66b5cfd5b53c4e50148d339fa3ea722252636316b1cfe468fd1c20e66b7) (br 204 (k 6 10 0x2dd875fd635bd7711999a129ca5b4757c9c96a36545b0cdc446d64e64625b0117344e02b19deee404ce55496c048cce54e58cc5896b199cc5a9e8f3f) (k 8 16 0x5549ca9c3986ebb937474dc1ccaf538d94e66e950959baee2b8ce3b9b45b5419b88e33867a390153aa45565e91abe8f93352caacbd5fbba9e25aaac8c4da32a7ccc2faeeb1936170fe2d9b25aa662711b99a468f8dc99a9e8e25e899fd5520c2c6729127241ccd4528b015b8244bbb5a8f1b4bd1f48c91d1489a3ea3a3691a7b331519e8a647ceea7ad66f4909193d4bb5abe1638da5a8fa46d9246912468fad533a49490de1ed6b408915b54a5152d4ce92772be57d4a37afa4fe2257bb97d5aca53382449f9fa13552be929139fce444e7e96c054e24497ce448c056fad0525a6b6d956b9fab697abe152911ec9ed266e0bba449f9fa135511947e7f015398b58cc5ac74904b62e7ea726737a39474056fa3)))))))))
(br 159 (br 74 (k 6 10 0x46c92ccd2f4c4509271942c499431315e55c4464982579224f4ab3547d0d9648da9d4d96a126c92d5422bc6b26c912d55aa9) (br 69 (k 5 9 0x1094451b23d0b20224d2351c872bc97508b12bd4ea9) (br 64 (k 6 13 0x9b1367d2244953744d365794e2d4653548d499a6ad2663548d49a462ee2629a840dc6729d8f25d47499765589b1363b94ead398c526c4f1947b21ca629da69f) (k 8 16 0xad284c511280a3224d424d98b5d1262d4b1538af4d98b49236648b52bcbb34e2245048ad24721c973e91344848cdd5725c87808d50b59b8dd4721c975084490a3389d4391e931266b10e84a164ce4a89a6c89b4d5a24cd309f449625a95a50b54498f68f0f6569a69d53aa450a924cd8d4250b9687d888936c82390e4ba6c19daa9ba36ad1aa47a9d5259092a1689a32b5304b15387d548c92ed121524ea1c9704b54956a74784d9761bc754cd2642aa55a26c7b6298c24c8521d5a4044392242ab47d5484ea7a56aa4c9448c125ccd06aa1d374993e8cab51e13f3755d4725c575089326d8a6d216648a18894a26ec394f5f63d260594c5aaa2a364eab41a51b10a56a75367d0ad8daa6b7a8a1dc04608d324d5a8f1268909347923a28af2ee362ec9b1ed3a6aa846a87b4ea9d5277)))) (k 7 15 0x9d44d312366ac950109d24a91a377316b3d26d762dcab11a9350ed62dcc92ec9b89a8414d7649a26668b155c87334972acaf4da244f9165091b6499a5887b27d6a8f16a57956458c92bd369513e48d2546ceea3967246bda669cd1cce267471dd37238af4bb2c4da7a9689b9ca12a7))))))
(br 132
(br 102 (k 8 18 0x16e9b23c6a9b2a73149192d97a3e8d91f4dd4728e89cbe4a4bd479e833d1c48d07550febdaaf3914a62c06922469da3288a6f2d040a333b44523ab96eb3a6e4ee8f25282a389d88cf65614e1bd5d7b26ea38b2808ea56b64b29674dd5792a7a6d9f8a9a7492a048f2ac9ea22a395592cdc274b18cb5424c47a3a7e9b8ad6cc6e6ab326a6a8204d569ac6598c691cac50a03494fd35ab90122495ab4a13f85091b251d4a535456cd4da3553587aa488a469da32222a5203653167a4aeaa48d531195252ba39b31b9a92f25755041c652f48d135455aa4cd5aa23cab354a390e5b9fe5b03) (br 106 (k 8 16 0x101464609254b523588b147cac4f94e5596f3510e3587d5881e5534598c8348e56c50972753f2ad62499b295ab443d452453a25abb56897136912b56e21cad24d135295642c94a1e8da3f5323e8d9cd231365bc4d62d104eaecab0dab76894e2364a25abb56aa4127135684f956ad589822b4b162c0c4c8834e9524682a65656a035759c3711c365494b4fe1d4da4e9533708f274992248e45d1c5693ab71166c952a7588b1152d113ac5129a6a6aaec04f21b5693644e952b4881af72f3f9b22d32f47cd91399f3648f67101b49b337106b729e26b3) (br 146 (k 7 13 0x9aac45890ea912689887b2cd92273b2be6a48d2f13e97cd552ad0af20cd35683290e47ab4ab549032b15a54a3421c9b23e564f88dcaca958a2c9a96e0adb8a6a57116488892455a6d2aa968a14d55b755241fc9156a35624bd6729cb789acc46d379a891ca51b9588da52b144d66c5) (br 98 (k 8 14 0x1112ccb19199ca8f0330a8da6e53cac88a1655e8e46ec6c6a56d110b9ca8f4912343d474aea62dc974fd0f127478d8ad46ca9d1d3f53d0f9492946d234aca395aabace6f3516d8da522372f4e93951cc94ac95a8e5b25694da5579ed942ce5e2077b5a6528598d89a3221eb4ca497a7ea38a3ab6d287c6c65a76abcdc12287c6d994df3a56a729d9ad7481a7e8ca566892321ea3ca491d4c88aae91cde6b550da51cb32d8feaba1e21d6f1e4a98fe87c4d3a2065995551da29ada50f94887b45494fd2b222b355e6f2d20647d375244db444b4a7234ad819ae5e524689ac419e84d95a5bb4441a7d0e48c5265e5267b034d4bb45) (k 6 13 0x87aae21f75b3a7e2c48f5293daa93b4bd23a2b445d5629790f44d192bd3e15e9f40cd52b1133290247aa425f85429014f54a9aaaa32cfe52c8fa532f4f68b0307f2ec9d5884ed9d372de26b3)))))
(br 128
(br 102
(k 8 16 0x31434c8354e3e8896334e1e445378da5446d114aa042ae3e1a7119b9418da5e85a8689885b4d439584967f2da9847e22a9a5f455552da4aa45167e5065a2633d5749fa62aed142ad459fabb2d88851e773f4bc3667ebcab31192855e4aa28a3d163f3f57455a8b2b1459da928fcb44467ea5a5696cbe324453d4644467f2f2932d8992b293414bc9ba5f7705f58cce17d6323d1c48a8ab78dacc9e8b798a5a2a2ab864a546d2a68b41354a09aa62d545acb63e4b51f4ad318792f46c813548f89945575554f6320afa2a5b194f52f4c5139d849a94b5244579666a956a11aaa6a548f262b0a7a9da5a8c92f4652d5591ea712f4668a96b162303)
(br 106 (k 8 18 0x87adcbb0b72eca0ac489a36469e6ba1427d2b48d2643e8ba46a7aae9e71a1f55d4f4912b6ea2069a9fd0f14d2b53d5b962911e83148da69e55d4f52524ce43e8ba469a29e90327cd1489541f69a2e91a2dcbb5d56948984468bdaae87d348d29a46e355d3ca4a6d05d5b9774521e9289dcfd4543e328d86d88a924651f5454543d1b68888a7e561436d0b789a5ead2275d11ba5ab297d1495a268d95b3d27b558190347d1b23e8d9e44de72b7ac6b4abaa5a068dc4d66b515d142a0d348da283ea06a8cd44d5146d2356a8512b5694e15a45cd49b94f2b0ad44e6aaaabb035c84bd0389ad4254b98ca2c8ca6e89a3e7928e9bc6d662268dacd76d9) (br 98 (k 8 15 0x1e673352142736d5448cd74ad9aad46885c966529b48d2b65e15a46cbc820a641cad353450e2e8852352a2567240cd14ac56cbc872556b4528a3f88da3f0323335344b3978d127c8ca37032cd624ac1649942b450e2e5294dc850db0326f3f10ad12ce261ac8da1d133086b20c2854e9b96f1321cb12223b9033f4ac4396e579624295a46b444de2643a4cb35a858c7d1b44c94a968ca264be370326e8da972b1328cb44f32d) (br 146 (k 6 11 0x46d1116243d3f4451b4acac8b15a4ed112c52f9faa446d114aa5e58acc47c4652a54c3d6a4fc254a987ab53d6c82a61ead4f6a22a6959ccd443d1b4465647d1b9f84f96a54c3d1f4e66aa5) (br 150 (br 82 (k 5 9 0x5dae499214613643465e284b329e2640d2b2e4b32a4f214268a0c9343962b5) (br 70 (k 5 8 0x57aa4d92d69da165252f4ee8e28e6ccbc579e51340926b5) (br 66 (k 6 13 0x9707b3b8a6958d65497641a848f152b913e40c793ba5624d52a7061204b181a7e4bcb168858b453f2049f4acd2c48815c824cdb034ad122ce3ba6ebac4d52ad) (k 8 19 0x21f412a50b1a281a564bd3d548b321ea93a8ab6529694a76858d14fe5e4667b452266995e2e4b134caf8196643d533526a1d45d2dd359786d899849aa5644d66d913789829d675c91ebea529bc4c89a7658c3c899266991e53c466a14b89cd50b46ea625c9aa5ead09736a84a75484f552a1a494b4f4b1958af10e970f66b24c830439ed2f4b95eb3a8e69956b922658a3c2baea1a92f8883bdd42315cba44cb14bc5aa70a72de2627d0e9e84c9028397ab60626abaa8e8895a40a7c0b6359f4f640962970f64f53e936887954d474d52946d1f15688a5251ca78fa372f25e1386e2392f4fe6e53c4d66b5)))) (k 6 10 0x54495ce4aba9627e1e9c89f4648f44cb336db494a221069d8daafc3e56252b09626d176335d226959139489fd4d135644e52a574be3e44c5153e55aba9515d2f8cab495a333d))))))
(br 146
(br 169 (k 0 0 0x0) (br 140 (k 8 17 0x1b53925b45364a5a2658a5e94a22b52726ca8ad50b518a36c512d23696d1d392ee924fd1b4e52a273134089fa369cb3513cc866cfd7755cb716f47c78968a79fd1cbbc2851e7ecd46ca0ce4a4cb6e215ad927ecd2932d0cd4f67f450a3cfe7699ce6ce2c45ccbc66c448996329aeacc46d9a57a5e23cab3551b4a857a36954089ca5a43b5451e7e96a36cd4594721ca74fcac15a9ea7c5851b5353f5d1673913f51e36955a875162b34ac812369522c56a9a9eb55b21aa9985b9dd394ad478dacc364a16aa559b35) (k 7 16 0x16a6a99aa90d9545479aa7ca89b266acc4a90e3559b2b1291cd372ac8f13ea6ae4b35a85cad52a12b2e92b4392a36d745aaa250cf5aa227513058a15291276bccacd90ab5492a9bb259b3f09528e3a9766498a4bd474fcf54d0a9489b225592cd9fd14668a3a975d5b54d3366a1369521d2f336570f1b221ccd958b54ac7d214a55d4af3355244c95b35672d)))
(br 148
(br 140 (k 8 15 0x5fd4743d6aaa8874f68aa4887a8eb5aeb445161e296aca7ab52c68f0315aa39773f0b136857d4f8986d4f4f243a7caea5a9e9ec52e5a3ca7b651a2b15a85991310640976874f962b50390b53e589e44f8f658a44fa0b34acf62b84bc4d3d17256902874f962b54ecd44f8f6566bab29625567a51d5543c87a8e599b4799689fcb52b608245a24cd3e873053da2b148da1e10e58cd66629e26a48b70a15265a3e91ab931444e6acc8b2ad8189aa664d65b472eca4d554559897b64c1516565544696250cb41436d0e47b96aea9d0e29e9424ed15a2d5) (k 7 12 0x52c9ca07132073d2069c889d756d9a89d5b68a16b3f12b5a966a151450983030592dd43391af4ad6ad19eb545490a508879ec652bb995a8aa8caccad53a664b55294743e0631a5dd867e155a7c4d4b9acb44b468cf4d64f52d4ce5e0e665ccca49228327b2b24d23438d14f50352626c5))
(br 150
(br 136 (k 8 17 0x2cd3d5553112e4489f23cab25cf24d52b6c83d2da98ccc32ada6d54ae495a7a8ca06c11332e55259a844f9660da9f2a43ab0a44e629ec0c9ecac13e4d8ccd54230a329b44191e4cacca94acc688729eca4bc0d720da61284439563695256d39499349ca3234cf5a2b50ee11f03408da5086d549664f4a3d2e56465559a8610e44d6853d689f42e5425393e5495625655ae5766084cd8554a85552e430b456a85206256b3508b3224a12a4ab68859a5626c643e9033115d4f828aaa5da7e6a20ca3c0cda9585d5553144d66b917298a7aa125e9eafe89ad29c90b2263ca7d72d15aa7440d2b5ca7a50843ae4a9688366da2e88744d5526912b94c443a7a89b44a16aa9491a7e8190316a42cd4d135a561ae7a53d370b58ca7aaacfcb33462644c89cfd2b28a6ab450ec50b29aab3959199a86ad1d2b43e062653528552cd) (k 8 19 0x819164f99b0f55c56ecebba66abcfc66cac4f91612e569b4a7a76bb9e4751f4134b932d5a9d236c5236b55892b56cbbaaf3359c95d151b4fe962cc5baced52eabf9766ca737d27361161bbcfc9dc3e2656c58aeeb316695a2d9b351339fa1eaba5606aa36792649ab51745c962509b48d9d47d3144f9a2ad3366b5910f81966b3aae2b3675de7e958bba8b1f27e6b4d0accfcd161555314b5588d1516969e92b6689f4ac515774edab4b139a5d944cd3b5dc99d3daa8d98a5aac4cd9ad1c275aa5a98a5bd331a659d645d5ac69967479f84cb54aad851b10f568a1275aa629562ab3356ec28da7c2cdaa66a2e6a5c416cf2b14f4612d47d234b58d52e66aa3a74236b34ff262dab4c568cbc15a55972d515e55ad4c568862cfd494ad3f0b))
(br 152 (k 8 12 0x13d5149cad2a2caca6a8ad110f2068725cb78d9695355db085d67e8db65aa1ab4ba2cd4a2b1a44d4bbeaba9e93f226a5d750f0fb3512f4ed145a8d92d4c12ee7e4e6569acf5aaa6c4450a7259a8e4e54b4cd1b95989818b2d854b4dcd546c81c3e6a27e9aaa44aa7a1353d5091f03272b3a28b34ad6542e9a4bd3d57545236879173528a9aa8e5153546d172b08da5451d2a4cebb454f4ad9b2bca7aa3cd68229cb33d88dcd4b558c0e32cd) (br 154 (br 140 (br 102 (k 7 16 0x1568d96e3311e211568d95c55a367b4bc56942d52c24783c963396aa9628f6115a9fb5666a284794249d1e36b30ae3d91e15e36978ad20d391e4a16a92f1cc41b553351456a731b599dc8f8af99a1e8dcac4e939255562cd2b6aa964ae8a8da2ca2a362c2baacc479562dd478d8cea188aada095b4cd3d3d89d2ad1b58823e931fc834f4eea390ead22c50aacb128eb30b156addab03) (k 8 15 0x2722e93989a7a44d398db329d13997ab258d845052f0fb5d4eae427288aea951753b451776b6963d8a1b0b4bb28bbccd65898b3615439790f17649a1c559269723e97a5681adc97963478d8bbab6bc9b2b2c4d2f5644e98ab130a89ab2b3b090f2b699a8e50c672ed0eaca7c99aee7b0adb3a96297771a7675768635ab365a2ad43693b5b513a696920646cc2b29627d1625d1b42de2643ab48dcf56a284991e414f6d43888a0650db73e4d833976ad89543a794b9d853cce273923621c9b67ca5ced139cda53a2cc812acbb1664aac4b51665092aad12b5993e8789b25d565395a2b56a9d13643eee59d4b9da9f4d2668d9773d6c86d1a29d0b73153aa68da955668ad5)) (k 8 15 0x1ecb91133da7b1f46ca7cac46d77a595c29d3a5c91352c68cf6364f6569f2e61133e9b3615e555aeb1a9ecbc0f351184fa269491559ca9254b44a49a2954e810f635b2c89e6dab9369512a459524d99eb54556ba5089fa6a7a1e5912d44d55549284d11f53d275aaa50b95a9aa9c92f12640a9e5993668c4c64972954e84ece6da1478da569fa68a4ad67ac50b53e8b33249a29365c2af217959692b32beda1931b4ad33143039e89ea84e215c9e9ec9ecbcd54a845a64594e58acd)) (br 102 (k 8 16 0x24495a85662d44ad6a57992a15485a95ea181cf4b2aee15647a36c919c75245471479facc4e55db29aa85cac95ac7039ea543250f2acaf5089c90749598a4cbd1b4f607452369ca568193fa2b144bd2347d13a688f95a4e52fa3d367e29b3fab91311197a3e91cfd579e93f4f6964f666293472de360ce53d1d552728dd268a46d3355545ae8b33645b1dc9ca9687a374d574a3a4685a934513952e9aae9592dd47a2a368b9593347d230469ab2321f114a9234454736911a4d155d24651e56505478fd345755a08753e3688c8d3ba3941aacf60719) (br 106 (k 8 18 0x95df59d09d2a69268db487a7289a475d0b5304959f9491665ba8495548aeccd3f0b33652b39958a95444cd3a274956c89554accb5306062aa59ce4c8b058a1765b89aa90fe62a74aca929cad5a33d15259a064e5a21a32f206a49a2954e89d0a6da25443a76ba2a45d9233f173032e85aa756d36d1411b395a481ab56a2ae52d132c56b3943c8192342d6b69a69492da25f3b21c9b0e646e2e9a5369e4fd03346262074d1a313b2ce44fd499ce049f9119c93f5252b42e9a4e533b2da53a0ad5367eaba964fcad99a36b3594a6a2291c0cab94e9dcadb25344a93f2b17303608176d92d692b30ad6c96a60c0c4fd1b5a939ba8aa28689ce5694eb467a25652d2b52459cfcd14e8b3344c536982955642ed3aa0a168713b81a7ea49b260cf68b19) (k 6 15 0x52d031931b4e4c15f446c50672c4aea2ea1691a74baa44c14a90b9e923282d143d1446c3994e9d9c85993ebba74b5a89376092f0bab309d53e5e3589f9ea9b0327a21c954eb468b11))))))))))))))
(k 0 0 0x0)))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, false), (103, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2.main
