import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4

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
    ClosedState 112 238 (0x20000008000000000000000000000000000, 0x88c0282080000000000000000000000000) ∧
    ClosedState 112 238 (0x80200008000000000000000000000000000, 0x288c0282080000000000000000000000000) ∧
    ClosedState 112 238 (0x80000108000000000000000000000000000, 0x28ac0282080000000000000000000000000) ∧
    ClosedState 112 238 (0x80000008008000000000000000000000000, 0x28ac0382080000000000000000000000000) ∧
    ClosedState 112 238 (0x80000008000000000000200000000000000, 0x28ac0382088000000000000000000000000) ∧
    ClosedState 112 238 (0x80000408000000000000000000000000000, 0x28ac0382088000000000200000000000000) ∧
    ClosedState 112 238 (0x80000048000000000000000000000000000, 0x28ac0782088000000000200000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 116
(k 0 0 0x0)
(br 118
(br 114
(k 8 18 0x1aaa2aaaa584da94af2c49db0d72bf48c2a72d4ed1748d0d5cad49120c58a8498a3a9389330d17475272a57e314a11a4811e46a8bd50a24448f2912a49991898b14d51aaa92665b1109b30cb388a6a26d032cd7e2ccb942e468ab046a98261a1a2934591a36354c396c842a5868ba229098249848946a92652108d2b5665fa76c117e9dae52b9184ed235fae49920d3d235214465b2910b4d55330d235365a17699d7cabced1b48c27d7681a4661cb66245d0b868af254b10a14357e9311e8da1abb30e422bcbd25ca91c44f531306765da9c8f2e652c91725a8b528d7a5d8bb648b95f811ab348e52a91957d32491966b961a3719)
(br 129
(br 91 (br 130 (k 6 14 0x8b62e62a48c2c927cad0c12f4cd2a5221ed2f41822e9649d7c9b1ed834bd3e112a1314bf26d92425332a51556ca42d3494a5316497a5f99b45050e522c9124ca449f4c5824c52964a230d) (br 95 (k 7 15 0xc5ac6aae0c8ee5e5e16397e2d4e5af5662e8657d6b4feb6a5a2c19ac9474ad498733553f2746495b5b6acaba5f832ae33a9d1655cabd6dab15c773b17b234b5435b24c97257d331172f64864ac75f3390614ed3cee3a9b2ae51a7e4fd4b4b54e2ba672b) (br 90 (k 6 12 0x1218fa6607d5baf93357d064b953a5a6d6b1364994f3b1330bdaaa2a7e9794f2b167ada62cba3e53890c7d5f419152624894288a428325d271b) (k 8 19 0x242d52e494a6a8aa425cb6426eaa4fac695b04bd0a5a3645d7d3e2675f4ee568e8d53044da852b41cb42852b3065a9714bb5890a5696d6ebed98c125c3314f062be4bd6dab52e764ec33539534ec99d7d730be999bc4849524557ada3e99a5d364ad3b57c5363e53a764cebe9b3184315ca7086d5b2e25d319994e9b3996b5dd3b2774b1bc972ee9d92e37a6cf627c95a8495056a5b538db1654d3645ad6b19775ae8622e7e32f2971e971f25e1229ba98e6a72be8fa7e97ccd0615d332b6999538fd2d875cc24243adb5626d4b8f8ae999bc55eb6d58ae99a3e47116608cd862871b4fc99a6c0db210db2d33450b649144a7f5f0cc8d8ad225163da5d26c9)))) (br 97 (br 171 (k 8 16 0x4fade8123f531926997f291921f4893751f60a22d51835bd33af97eb92be199a64fa3ca592b4753b57dba27e0a1ac8b1ec936487727c7f23da65f95c1dd221dc8f1ac9b22d3e12d5a22c9f26d928ea7657d3b4be560709f408449249f1965260c931fd5b47daa27d7215b771daa64794b414c95ccd32fcae172e627da65ad3ba59260d69f2cc932b89c34d363f955285314f91e5f88f2a4b32fcc92b8dc4f93328ebe27c6b2cc7f2fd5b47cae47) (k 8 16 0x15f21298cfd4b3074f444959276b16b4fd4f60cd649cbc26f369fa5f1f1a63046996a91aa8b116a48a6cbf24d922bf4b1ac96d3d2f4f864a434913bb7ab649d7d5a16c2b28c9b1eca793f53d5b24d924fd5a24c7f48edc4ed263f95b8fe6c52c9b2d8fe458d697a7d0e12652d0ead1365f90ec9296a7a5e9f1381ad0e9111f43ab4c929652ebe97a7c6e0d3439269127e9498a10ea16097e589724eb24b305c96d6b53cee53d6b1bcd645a7caf77056d6bdb96ebeb98c9698dea582d936931ff3653c3791a6e92f69afe911625497234d5ec90899492f8483fb4e42ad131649bb1d338670cdd850e57b251d0bc530dbb368722d928ea254f5cc8f67)) (br 79 (k 7 15 0x46c69ede9b52c96a0a3b9294b47b28e962b973a7ddc9712eb9936a5b175718324ec6416a612ecd9a76b5cc4dd4f2edb8498d353dac359376350eee25d7334c8b26c458df8b4aeaf2f2961deb621a3ea6ca31780f90e59e0cd64985b53d1b1ad5b22c932ccae15b4ce968da562db14b92968d906c132e49b244af2e5c9828b29695ab6c1886d34b8bda6ca324c9595c3711ca9a56c1a6649a5eaf5f) (k 8 18 0x772fc8b46d2b19b538ad5f866d4ebbb255512cae3389700bdaf2dddc576492ea71de36192a71dd362d4c9084ab4a75f95725dab29d928b12d25d4e3bc6c9b97a4c0bd669525792ec94754e4d94637834ed629cd38dd5420d6b1cc8b2e49b53b252b979ec358fe15a5a97a832e48b16a8e952469621176964b4cd953835af4431fd2e3252662c58a4d9729c7f26c5554e3fcad335f9468709b95b363d816d939b2fd260c9499a62524ea4c7f438425216495a9493a9334c9b4b8aebf2364d8e63591646c8917a972fd261929752d1d3da9c25d263daceee324ad1a64ba3a1f90eaf02b54fafb152e93126b31a6359163251d3d8ad23c649b25ea5d26a7b381fd6f474c96994b53a567b1093244855a8e99257c3bbfa5d7e245052b9361555fa0a2f6bc8f53a4eaf3b))))
(br 130
(br 148
(k 8 18 0xc9444514cd648a55491f55d824c54f88b0c8fa22872ae88957a9a7cc0aae53e232f0c15d702c7a23230d7a5a86ab94b19a9b2eea654eee49c9355d1f3d89b35ed64394b153248c6b3d5c9e84f95b7f324d75c6978128a93c44adb36a998766ed6a59371f6194323e2bb2ebbb1eafd2ca5aed6e31acdb244f57a88aec34ed655eb6cd976d79786695a34d2257c4761d557f15797aeea98a961b24516ce5396ebb9dc249789d8dea490ec32bea4a7c439932f2765d91c4fa5ece0bb327025e84db0d419dd7cc1a76a1d3c569365db2f2f5b8a5aab5f56d6b1933b19260cbeae55d2f93ccc3047b2ed7a504509ba56b0702334bf17656986c1aba9217aa1132cd376331529e5d9ae648609377f2ecd73267a508c68bbab946a1b08cdb26932d)
(br 134
(k 6 12 0xb755e669ea3e92aa5695e455d3fb48c32f4a1c0cc4a695527a93a62bb16ad79f893a7b59524a9152c1a2c44b0a6650ae21234513f57aae5e957b4b0662c9)
(br 162
(k 8 17 0x20492596d21b4bd4889697aaba7c8f97aaba45828919a34d82b08c1274914089d0e90b2fd3d1896a4b4b22c2654f5551f4da2ecd35e93f63e6ac9085c8d3b4bd3327f312eab0da53d54c285313ea7b2d64d255d0912fc09b2dc4af2b697ec1374ad44979556b254d04a9953594b5aa75747d499896547e7a23e2feaea4cc62e554c99da9e5a53d2ca8fae6a4973c9a7e25f6ed7126358bf28e16dd8a91af16b597a5cd7763161645ba328ddb69122f6625b45ed855b8d97860995791347d3253d2a549969494b53b9ac244480fabd26cbf84cc6dab4ab2aa889a48b19e9524f56a2c6b4cc45d97eaaa858311)
(br 169
(k 8 14 0x26cbf224669133f45497a4e42d4b1625693149dbabb6b84493250a7c2ccf685b5d55668859069d9ccb3142bb628d75553b2b4bb26c47cde239068f61c24669864eaa4969692648b93e96c257645d6623d8627d1742cc3ac8bb58ea22ec9b0af4d90659a7d0b30e82c10c3a0a621ae7b26261aec6bcee7ea584d9873123e61cf5171773b282a5a7f272c72f84860aed6335e5b111824fd9a30cabc9ea2a59692d45da975726cc39692f176122bbcb986245574dcc45098b2d2f73d8486d2e236a9b572d692c9)
(br 176
(br 71 (k 6 10 0x2ae6bacb3b10f772224598323182abc2c55d692d59288cb49faae8f8ad2ee768b8898c965645494f4952265a50d194fc249fa5a8fa4715) (br 57 (k 7 16 0x324cd5653b1950466ad25acc511262acb0427f0b2dcb1ad32f55e622632f88a9229aa4cbc56e5f3f5063255d5550d498b85dcc676304cd8fa7b090b5275096485acc48160a232d27ea0a629182a2815e99b2f4b51f8498315) (br 138 (k 5 11 0x5567eaca9a53e6a4fd3598c65495049faae102bd102cd97a3e96c2456a82c1) (k 7 19 0x4ec65895a5490b18c902cd1314ead2a49312759ac9444919135d15a24d2340ad45a4892d662acb04abaca2fac293ebd27eaf55c55e5fa722442d5f30e7eaba5f659892f27622a48596a2a6cbd4b5244bef618912a7cfd418c9515a55d44557555435254b8b8b2b22bb32453592546aa1885eb24bbb2913319d941534ad445498fa7b0919a6b976205822755152413b314ada4b564a232d))))
(br 160 (k 0 0 0x0) (br 78 (br 197 (k 6 12 0x96913314951517fa88a8cfd46524cdb4aba8aa4f191499794d9892f93a5b0912798b044fea2a5a4e96c4455d4b546620bf98b24a996a2a27733456328888bcc53b4b6136f) (br 204 (k 6 11 0x2a266ade8aa4f19564a4a5ab79226ec2450922535624ca4b3109da266264b04262bb58e7e84a5b11) (k 8 19 0x2659d2157a6e95a4ed3158c6525233494b4536624c64a26248d45278cb245265e0bd51a654d9893f52e4e3265b0912d284bd98b046096a2f61296c443045254d96a96a8a7ec99890b19aaeccc91c563250d3f4ec9dc7d2d8492d88dbc276beccd4b4fd278c893b3493cb5152c6624bd7f49ca6cc52d2768fa5b6f8485a6fb31609271073f4b623c32eab49ba5696a49d6254a5a4c45a52798b032d64955565494b49fa768fa5b6f8485f981376fb3160893a5f094b623b50cd8c856892488bd4cc66a2bcab2968a6cc52d49592608c9466924bc42982a6cc5274b61217b094b6221824cd93312aea8a2b192feb5af648aaf09446dfa7))) (k 6 12 0x30d2342c2253d55d1998a768b93d8fc242ed82509522253d64889285734f612285514c6932d23e8ca471527aa4a3333))))))))
(br 133
(br 138
(k 8 17 0x504dd1322c33f5454150e5a162bf2ecd73555ea484b97ea35eae42757a6696a17e5ea929d588b12b4b5334ca4c8e6374ad2d4bb962bfb786baaec32651e2b4bb2ae5bb0c4f8ea48b3455d1657976d70c32fd46398f6bd5c8b716e58972ad1d42dd428335dab190a15f90da08b4a85ba1ba66d8450a566bb56322ed332119a14a4ba8d722ee2b6ceaba8d7a0eab9434d5264bd5b8c3a1c9b20c9328c2e55a8e8f6419464dddc979722b9aa86add7e24dae28a409735f0de3de0c8c96150dc4afac45aa94b72f42de5a8697e995db642e65e9a8b92ecc3142bd968a6b16ccae4ac8b997a5a4fd4198d856f8c9595145e9865b8bb5c93b2f172284b95e9333127ea1cb5ba514ad30e17ab95bcacbb5fc24a9a8a869724acbb5f9415a84cd5cd92f5ba26d2b30c5b94e5faee5a29e46c1)
(br 132
(br 92 (br 93 (k 5 10 0x4b5354bc96aaaa59ba8c9931759c1ed9246a9a4f94a60a9cd7) (k 8 19 0x3245392e438eec984c4f90c284dd32696af89f378af1dd453652e29cc92b57e2dc6f2fc463245f95f7b1ae471936519a2c6c91e3749727cc92fd165315e5f93e2fcaf1bc9f4d96c649ba5f8af27cbf4598c4ad352753e5b8de27d2e07c8f4d9ac4f96e2384ad5d69193453652e27cde12eb729c9f4d9cc5395e4f8c927d2e2f6c927c5b93f7fa58913249f4d88b3257e7b096a7cad2949d6e92b50a32275925fb0c4fa324ac9f244ad6e84b9bb2b245422dd172b57ea3)) (br 169 (k 6 12 0x2769aa56524c55865aa10c596d542bcb7969824da5c96d2c6b95a5d96e60936515434f62e9d89b95a3edd14262a7a98a6a5963ea7931375362c2bfcc5174d4a2cad76c9) (br 162 (k 7 12 0x12db195a584ad6ba56aaa96a11826ba5c244a9285462b4bd294a16198a6093b276a5c5c770a997a9695b5d7630436a756edd073645ba988a10cadd314adca8c122e8fa5edd468dd316d2314ad17a6527e8f9eb244ad0e324ad5552b8b890d7d4f2c695cbd4e5b8bb2dcc32b856a56aac5c6725c5091256a9d02bf) (k 8 19 0x1ba56a554d131375926c97a2a8c94a8d766d9427eca56a946ea9256dd4324470c47327e5a336628fd545e9064c4c14fd924b9ba8c8d71ba2f8f69fa56bb2ceab9aec314ac1b0895a7eab96c55e5ab78b68ca6295d7c29e7e8fa0c97d385053db0b249fa3eddcc8c50b9dbe769fa56bb2be3790633ace6bb0c9728f16375751936555496aaa6ea94c5bea3c044d852b2d1d70a192b4cc56d465491765496edd154968c961d6998a3295b2898d2cb095a8cba73f50d4f4ec27731b0cad1faa94a2fd2d535439a896e1498a9365276a1a5a95d54a517e96cd76a2322c288cfeaa9dcc549534a693faaaae4acbb9da932d4d74e6145365a98a935509dd865aa6a22a4d946ea9535cc8bf16e6bb0cbb28f16324ad37456e62aeab296a9288d9455654751614454d98a3f55296fa9d))))
(br 144
(br 134 (k 7 16 0xbfae28e9715d9866bd0456532b882c906a7a9c9f35cc326ebeb98bfd7c995c69628a9fa4a75a0b242dd922675f5cd418e976bf2be324ea318d743a9add1874b99752d8f28c60e1d4f53845a9cc3bb9af23) (br 106 (k 6 15 0x1835f64942a595f536468ca9c64952569bad708e9b4b52954e930c92b4dd46516b70b745d92568b795afc20c6495b4b5b94b5397e9b1aeb895a8e92216b311b4dd48d9260b0cab92d5ba3a56922a3) (br 162 (k 7 13 0xbb26cab8c55392e3755b8ba346ca8c9296a50adab0b32a49b3111064bae6304bb2d44fc96c912da18c5d5d8d9fe0ebe1dd115355747d2b4fe8291a3c35d7661a4612e53a35114096e570bb335236c982304b52dca71ec83262bb26d92732226ba3a3056d44561224a14c495c95b24ad23a489f2624f5835f5cc4951b412b62928d4f582304c54c5774b14f53c8d9265) (k 8 15 0x2bc9b2eeabb0c30d9256962d73646c9aebb125508a53766245e86bf11256b04bbaceab9aecd13faf9064b89b2b5ba4d52bb984ba24775cc4ba6d2b96a329185393e489764db242bd928ca5ac325a4b9bac11af23b093f3752d4652315a529ba589b25d8dd48d8361cc8af2d4a72becd90635ec2bb1aeb386fabb0ca3c585a55ec94b458b0c3764abaa5a52b04496d2b993b50d314fdba3265a8cdbd23bea3c6c94a569826685793e45d7653b246bad44d976c13151e73))))
(br 153
(k 8 15 0x1572ed3525a9ea6a13661b055586a7e5150d4d49fa771da0b241863995ed72dcbf25e5a868b79515a6c22f6872d43525649672dc4b62e5baecc36092558cc46ea822b2a8d84a0e44b9614a8d54a0d265a2aaa4cb66a50d412fa45efea1cb66216e6b976c92b298b74bf9286e96f434fd4b0d76ea965fd4498a7eaad261ad913e6b847d856f26a5aae4d56e8a324d2e25cb0972b3adc4bd5e7e674852656f2baaab2a59d595056fb2d842d6aaa5ab2d519b892c257cc35c9aab7dae6319)
(br 162 (k 8 13 0x505515253d14930d926caa2c3c8c436a2a48d9436831d4d45eac65db1b311555a92f5f85f94645a9d8791c4426ec661976959612c33f56d2324a29d125097ac12d45a523929ba6281d5165d9b4b55cd043055b2e4b548e9351649636352b2ec5da56c4d242ecbf4ae9aa1ae4a9a46a5969b0967176bda1b26621ab7130454d2f48e4b51246b29355c693612b6b0ae254a6b592c2508d74ae4b412a6afa8257d65b0a87316c83e85962aa55923a8912e5f96a4eae426d06c69865db045d8d72ee6292b66232d) (br 165 (k 7 14 0x2b2a0abe4f623314ed35197889b2c3a829ac8cb79236aac3190fe5eaae1b2ab87c51aaf6f2ae3bb08c9447322748330cae36511304ca2229dbe8d911740a6c651764fa8ea61464dade6191952555aba2e9f2ae53ace8baec55d413651661b5cc95c8a722eabd5467186c935dab2d) (br 168 (k 8 16 0x27641a8691860b6492c65114edbc66a622fcb72edb2649823656955c76364c12487f55cae36511304ca364c9444c13995750d2347d842fdb254a221fcb51945b2627323d3655cc92d44c4fab3b657623ad92a547531b2609571fc5b902d94583f9b28b3d84ca932b4749f5183656aa527cc95d8a548cc161ae45ca925845f9bb2b1baa4c74aaa3a53b0f238886ec7553a085caa7119ea6a50e62091d86aa42aea9d1868f2cf6f05d1cd4f2ecc348eaa9ea9a334d9baae4b58c861c8d35504c14c61b3f) (br 171 (k 7 12 0xdd3248eac297d04a4cf45c96a334d96a95db0c64649b28ec342e591193611592844e9f592c1a48cc8a1beadf710b9b8a059109756e769fd86322e553062a8e56619773f4bca9afaaaac26acf4a989baf8d74bcee2213fa9b24a9364c1194649b260a3c3c8dd649b260ae6832d) (br 174 (k 6 13 0xa4c44aacf4d91baaaa8286cc5350bf88a8291c742c25db653b50d4d98a92548d5262c8a75615545567f532c34d4f622a0cb4a4a7a0bbb7a74a691f611ce7f19) (br 150 (br 108 (k 6 10 0x354c930423d5e6aa4c2e57d3551641adc8ea82354b94588b3d8b745d06bf12f5b95e9b28625d6721d172dd06525435063a45e56a31613747b3053f4791740972bb) (k 8 19 0x2244eac2991852fd2ba688fe1d639ea7ea192b59c519865a9773f4ec5a8ff3d8889ea62a3634cdb8943b488e93e5d9866aa8d8d5a428546b4b34c6c46c2b9222b48a16b445165355a9991157125535c6d64a9a569dace979619fa7aa9256a1d2429ab0d7d3f47c474bb368f3115c8b923d534129a5bcb557d1d5559f9da7aa4ab6524b9a76cfabf4d9585dda5b10ba39e346a8bb5cad67f191411fec611f41d8d36b898630c7f959314447f5db0498971284c116131525538f731b489d9ecc34ac92ac82e4c659cb76dcd79dda682285318c931173413056ac9)) (k 7 16 0x465413245a4d5374b92f4bf23a95b0cbb888a0c7562648d52ec4bae632b510e5c856a1cb9bb8f621c8b418bf1f4911ba64a828ca2c835b83570e64a2cb75788ca1abd354bb95ebf1726aa1ab751976d914d86a7a98a6ac12822df55475355346ca76d51cc51ae632cd)))))))))))
(br 132
(br 97
(br 140 (k 5 8 0x12f4ed4d13f5265e595559da749da828f4d460e4e9586b2ec7f9796755cb79da6ab9) (br 95 (k 5 10 0x13b5b5bc8617877498aec92529a864a2e5e49e962de76ad0fe15eae9396f2b) (br 105 (k 7 11 0x47c446ae6b9673390e55d9721cd72b91f4ad2f444cb61095cbdaeab8ee438ae47d141fc06eae572ce671def6256a14f4ad3144ad42dd4f92b4bd3b238ad17a56952d74ad132914b98a4294851d352993a3e3265f0d) (k 8 17 0x14a4eae4a933454a54c508b4ed5a2dd275d931253616b927959612ec5c97a5db5c9db372b9693149d354acb9a572daa8ad35d2b55696a1172277731bd4b21a9e89b5cd34f65844eae4c54f43125e93a437b24232a7a93a6a97c34ad18a568624be1a5f9f84eae49daecc490aa6ac450a7a62abe6226a32a853d0869385e2ba3ead23f0d60b24b09574b57347e9a536ca48527b5a563168b4b53d485274af064c49b52d3d21b214aebe49c9d4aeb22af2d25b4150d154fd3d306aa9752bc8352e9b27296adc7d2ba98c1abf5722a62e045847752c9b4f53ec88d744cb456c7e520ca52ae48f29a9d27b29888ad0ce5baec4f4add795b2eee6172bbafb6ed716eabcae5e294872ca4495f52cce2248f670c12253a5cadcaf8b6a5d5e76dd))))
(br 91 (k 8 17 0x56b5cc132ec1a3ea795add1772754fa5a772d172398a78dc64bf236b58f66b8c5ac61f5ec64c6c6b4eebe15a50b252d464dd122bd364cd4b97b58c2b59231457484d96ea331b4192f58d6b4ec7b20d7e934ac445356c8da488c9376a615ac9374bfa28959ce520e60fa3ec93363615f2bd3ac9374bf2b61a2564f9926b47ca72fd722fc215931f1da6c35d4249895cb4934b86b8eab95150d2747314b6bc7c936e8b929c7324e3220d8f5dc935fa8c4c636b0931a2a528685ea85314842b4a16c97a62ca42b4a12f5b31b4342f5b251a4248636869e49d10a1dd364593e4eb04b9a7690946a96e82754552d5528cc54d13b9f895a69ec4ee8a436422f5b2dd07750a7a539364ea1ac16486c89d9f54da2987949cc5192a9d9681bd4b9dc6e32bb) (br 139 (br 95 (k 6 15 0xa352c58a2c234fe4e95e2d8ee294d937932588b337526172a2ced2f1755851a4c962cdd2cf6bb25ea1a96831624d94625ea59ed772b04dcbc8d2c5262b8dd30576c9) (br 105 (k 7 15 0x12f4b56d5d5555944ad3b47ede4af164ad2f65cbb47f4e2bcbb1ec4aede5da7c3e2aa5090eb1324b7b2ec19769f16858992631ec9f2ec762b487294bd2aab132456a04922b52b1665793e1ed76652bd14a6a92a1864aab3b1772ba29cc55d2b2af6f65d832dabb4f8a1aecd726b2b3493d4ad4550d35469694b65e52d2f55cf7290b31aed63db364f527a5af62b4af3253627ab0d2d434bd770d) (k 8 14 0x8d14a5852b50aec449ae27c8950acc932562d9769b18a6c99a5e9bc791666b98a5ea0c3048b4f89b95a5c5e9556098a35e7a5689128a9da342857a8115a4b1424e9ec15a4f6c98a4aa944ad21af8b62f696cda7d7629aa1a7a9daec2ed06c392eb32e6c5498aaa8a9f21c994db745c8b36b89d2e5355e8b966c643591615a8b0cc6e96c4320c45a5d3e9d9ab65d1f1ac9317260a7d366b8b109d26cde259264b53edd1424fb0576c9))) (br 157 (k 7 16 0x2ccbb4ac5f95e3254e09b64b4cb929cce15ed348a56459664654f25e5cc39aff4ea76dc770d3c5aeaa49734b54b2fd4eb3ddd767b0f6538464bf53b6e698ce7b5d95c55ca71a645b252b3d98c224ad4b8ae13f6dee6af8732052ec95382bd92a75e83365b57c9753b259a4d966192a766d71554571dc1dd92aad5d7e14a629bd5f1dc575da4c538c955429d5b64aab67698a72fd2613abf34eee87) (br 169 (k 7 14 0x2ae53a6caf8de3caeca3166970892a4ad2c4b32f4cd26d4246d2e930f63bab66b96659d764d8b316d1b26c6bacebb49b74ab94e17b5383396c9720d5e4f9ed6b24e61d7357c56a5d4e25d3f1b26d263744c64eb39ba935db2449a564f9ae4a55f5d862a8d1b1739389328c7b6baec9b2cdba30e93aecd758e5b2f) (br 151 (k 8 18 0x34cbf13f6b13f5b1069b1bb1b21a8d815b4b90f5f49966bf464b9304d3458d34dab40f6cd96c3328a975389f4d886ad6bda2c589ec9b5f8bd2c4ad0862ba7ca769b244c4c50d866d9896635b729f9b1fcbf3d92634d3e58d9b16c57db262a4cbda36c5acead9ec2dabe9f3386f0f6835ccd32b864a4c5f95c4b2e6ad9ec9f3b8d3464c90b64197e7b53aec519666982da4c6eacc35b4eb62f6b5af4b128c3751937906b31666498a4f94658ad6d33d8c52a4a3334b92cd163742ccf6438b4d6d3e53b4c8b8d8b31265eb7449c652d34c69a5a8ca7e7b5db5c538569ae62b7466c64bf51941283291364fc6c53d15a627d772b) (k 6 12 0x26b2b50d1b3362d915959118da9c86a52a795795e5c95b36b5d6c8da9f830add0cb6b1af6ab8c92c4cd5ad168da4cada9ec19263254eaba6c3b896a324b5aeb649a8c34cc9376ee304a5376cebb)))))))
(br 144 (k 8 15 0xb53751d1ba5a992bb2fc5facc34e9635a36459574d94614d3652964a3a5fa6c5fa8d6e0764fa6ca343d7c9fa8656cddb992e35c8d91b26d6ec90b764ad6be5fa4ca4a22ab85c54254d04ad2d4bf07d26e9a94b2464c756f6b06d23e57ad5921934d525766b8c94885a54152e9aafb2464b5d8d5482d69ac9635710a4d357364ae35f60975193491ba5c6beaf47e524a58d5c4d78893f4463ac303064f7f1a69729d3e52d7f186489824cae26ca2d5a2bc14e8b5f92757a4c2d6ee56c9393b0d922eeb7b56b5a868b1ee3a24ebbd6d3f52daf23) (br 138 (k 6 14 0x2fc1e4bbbc8b32ed7227c3d9164da44bb554af17f57948abca6a2554ad58cbba4b044d912c29712d5632ed825f9a73112f2dc6bca5ba2a729526aa2632f5aa46d9) (br 141 (k 7 12 0x166d757cd51762cd6ac152c2832f5452788b74306826ecc46ea22afa9697b646096a0a749d147915e5a63e5ead457b04bba084da7b310af8f6c3a97319ad4cbb4bdb2c90bb4753d3065e3066250592d3) (br 153 (k 7 15 0x1422af5f45ea2ba8a0d5d81b4aa434d52911369798655d7657c8717aa4cbca4b0da65f96721c4d976b72fe5d8bb2d56ec3a0b0424b2f5c56b6096a4fcbba285bb04b516b60d566a15760a8a4ba9a9b0d75b2ee2e1771730d65a58b516e5d986c116b5b96bb39af45a082bd365d986c194b245159216eb3aaf5f29a93b0cbb608aba92b2da460ab75f8bcc41aab2aa34b8b91d45d4baf82ed926bd265ed9) (k 8 14 0xc92fcd315f25d925fb062fc98a82c934e5e3055144531618a0cbf568b141324d94f49eac73197a6a5263f5b17aa693217e7759c6735d26325414d51d4c56e61aeca68afcc66a262b7a9a3f4b0d7475b25ca82609922eec3c445c96660b6453682d59b2c94595f594d950511a5c8c5a5515493f16b2f0bb2f5a65fd16222aa5dd152f0911b5576997e34e4729608b55146e97eb90d32fee2b194b5db0662153451e57128aabb0460976b51976a4bf4f583315645d53560ca5921babb0dd5dc5c4a5928ba4c5c97e49c8db327))))))))))
(br 114
(br 112
(br 133 (k 7 18 0x173230306a75758d61465519e8c15367299a471d18ab68b923e332d49ca49399e8a1b063268a47291aa5e976252479aa932929d9735948d824e58a66c94a511d24b3b1ae48d8b2d2f5721725a96252aec5692d2f67aa711e4090a9fa98bb2f4c93065321) (br 145 (k 7 18 0x276925c98a9ba77570a65f9463bce44e6a64ed73512a33d2ae9ea5a5e9922925e95a735ec8b0bd39acc1269739906d711e52aeea6408419666317a875c9574ee6f21172a493d5265a9dca4a11225a9461bd765e99a2ec58a8cbd21cb35c94d4ed2d4e53f25a9ca7ebb6a8a4a3eb7a875194c949c9772351d4e91d5ca5319) (br 157 (br 73 (k 6 11 0x13312d1f6a93194afcb512d5f9525893acd0c14c4fa18264cc549448d52752b1d23a5a99a2a5495653919a60cc5aa4cd3994c946893e5265240a4b21) (k 8 19 0x6aaa639a52bf17ecd31462a7a9893140a6a18a9ea9cbf64c7494a6f2109ca0535565aa94c94928c53447b1725494e6a9a28b0f648a8d02476d6344bd3166a2e52119d4a64a7c3ea4a80942629a20f69894a9f4586094a9f4d95f4fd775f8cc5294e3256d2454618a5fcd45399a4597e51a04a5324f63f14ab39314846bc950122cc5344f61a26294e7b4b839d4d293557e2de6aa6e5c9a262a7cbf4d92c2fcbd315464592e5dca33053e570c5bb9534de424d42054e5fb263a4d55992833a6edfb36a725cd72529ba8c7e1531381ecda9cd713c771ff1e35c5f98a5ea8cae0f64da9cd71dd3f307374f98c628a15c97a6499a344c518a7b6b97e6f)) (k 7 14 0x48498a6b49604a12528cd948cc0ca4a02b2a074d5cc9513d315319098313c6529c9109f4b94a24cbd59982b4c86524849e9a22fcb380ca4f625c9f4392b5355c5393a598588fabf29cd798a9a4f52d14e5d966549933144898aaea735cb310f394a93d205354c4598b93159240a6b5327b334dc112c52ccb9a9dad3f1d))))
(br 106
(br 100 (k 7 15 0x12a54aec1c55e9340c2a50b3b8af2eca9359124aa8c548935888d5da7c242a4a55154351a388244654997731274b128c9da468bb466a14a31c8d1730e4ebf11550d272a5315794a42d2758a06498486769315c6f45d7e4fa84234a9499764f8a585894a768ea4cbb5fa9c9d92d9194e10237a8c8f1165d942a70698aab6af1464196a0ef2152b0e1642ce213e5fb0e4eb9) (br 95 (k 8 16 0x23d622c53a23caf17cea9b1724ea2c68a2280a8c3451a0ff5f4d4912850151a4e09d77554948894a6ab171558b8a11a6ef690a5c5e229aa4f2d4dc11d554c4c6c78a79f89e1cc1dd5caf8bd7d367b1379a83f9427bafa8650d7628e06570a12bd1115f5f4b488a534b4d89b1ed161775f4b54622294a6ca322e066f096ea45f22ccd9486091a4dd7c306beaaaef431494c53f45501af929aaa5b359d89ca6ac126b314fc142a516a57b053f4693f27f319a813b3f40c9e3fd7caf2ec4b4dcee220b147d373b4d63a9308d1541d89e7f3d89fcd4bdd7d439d8b1344a145890a2b274d48d14ac12e57623490a4aa107b22d4248c4445a565dae5472309ccd4911227105f52a2a79808afa5293a230144a861467f1c48ba3a9b49d72c3) (k 8 17 0xd145430d3525292ced0b6b93b4d892ca494ced0b5c95a25224ea7012a76b2024d972c317268c9414a9b4d4a994cec9ea529aa4b1742c42d7258c745d89f136af40c98aeda261c46960a6ae6164c963214d51d24258ca48e9273124a4c4d727f0b253274d5a31196ad42b62e8585a952568b54f8b55391557b445ab5ccd2f4b99684da1649ad696a1098ca54d187110a95cc756a14a81982a68b961976344b6b5cf6b59d84d9733b50cdc44a7a24460a7a83928fa46854aec51976b50d71f5215d9828d6888328d1e1fc68a352a3446b28caf22d4208d5da2ad12c4c356827d067f18c23ca4a8caf41c2c4f90616b318eaa5271214c4a9519ae4fa857323)))
(br 100
(br 136
(br 104 (k 7 12 0x9746d31116358895d88d116634986bbbad69f11a4eada2dacea757d27e8d9a89d46c734de9a0c59a9cd2996cec4995b4ed462a4af658895dc5c127a2a62bb28d3a09d5d9474528b534deda26ec549e9a4a65b2327ea4a6a4e93986a530b) (br 95 (k 7 13 0x29a9fa6327545352ee176a9544c5a98cb56cbb22d1a2ecc558c5c4d48d49cec9a91a262b09cd374a51b9d9ecad93146529435464a92e112a325d3a13b311ec975491b4a49d5884aaa5274d55152b0c328e69dab68b9160e64ea2d3b499374a5860aa9326e1fa52479ed7723) (k 8 17 0xa330cbb05aa3c57a74735d93723c3d9cc9151a0626693a62aa84bad44fa8ee626e5f59f2e9d46ca89625761a24818c291f9f2b73115e399ad462748b27c9928cb113e5a962aaa6e86a37856184f96254b0c91a6ea3cb88b2f487186b523cb109f4dc6f9dad6458d6a3b9994262bb4e8e62ed1e2eefa23b454b5865ac61c8e6e8dc6410e89176a58c635a7651cfc97618c32ed3f85d3c25caf12e499169d1164baa44ba629faeea308d86a9586af893c348927ec52dad7cc498c662e13b49584a94d427512b9a9ec526b319d844d249fc349fb151985b2c2469bc6546b9a064f8988d27b45c9f465735da9e1ec32a4d1905396a330b2331765a8414a4ba7ecb8590e254a14c4b9a9ec59d89121d3ea7)))
(br 142
(br 92 (k 7 15 0xa593f3b18998a72a5c5cc31872309baec8340d6b4f8b125b214c58621cbb30e468bb14314dd4de76314dd8ba464729214ccb61c271a6621873132ca762d7c27d17519066598608b4ee463793e8ba8c8330c8bb2d8a4c45199653b16be632c28689cb1452d845db750d9094b4f4b4a2a6ea5aa5e1c6ea2a535165267589162a8ce4b4d86930b28abaa923749cc8ea25476237742374c3b08c348e6319) (br 110 (k 7 12 0x24cbb0fa62a2c8308f59d7641a062727123448aa52753262b0898a3f53516a29c824a66499465faa55194cec4669645a765f89f254b12944653924aa5762060624298abcbd2eca565c5c4f64228d2147902989314e6a64c5399bc8c5d96252a1a2c4a32ee5228e330b) (k 8 19 0xa942c23e925252d85a24408bf9491724c4b94645976bf2755232893275064484a62e7148d1e1514dec33b30d2321d1723e6b311764c62e6189bcfc2a51ec14c59719292908a998a322c4a5246a8a2ea9235195fa5430d52186a9af90e252a911b5f8b9494a53985c344492a4ec32ea75f2a45867735989352350e86a324352d46616a727cb4a7ea6b6262742918c346d6251423d3751ac67223d39a898723c8105d264bd91a72a6d14bfa733746d0d908a693a8da6f3b1764e66f2321a57f0e4351b4ab0c9dc0d1798848a733f48d514c632c5)))
(br 134 (k 7 15 0xdd2fc54a4e5da7c608c1a191a9397e419125cb0c5865a9992d0c1af9594cae2cb1714cae4dd9095f265a255c2af2b4cd3f37aeeb0da55552e7225b694548ab44cb294519265d996dd15f37596c194c2c9893e206bf1ac83224b961d3418357a1a7ab1a4e99a3e9690b50d6d129a193f3061662d5cc323e93d146597e4f90661ccc9fa9aa39c855d96add7cb6a72aba572d09ee252954da66317) (br 138 (k 8 15 0xd114e68a7c46572c3146464bb6891e4a94254c81275376291949c629625da7c3a853458b69598d72252479ed7e1bb534a4d149845b36adafd87230c527cc35ca6e1263753e61d0c305ba53a36533b1024ea326e84e903536891930e6e0aa9899add3465335159204acce58a4b53d20465689216e8cb29cdd478d15e5692ee3796339485491655e9ba9ee848ca72a4a43952d29393d908bd9cdf5595c84c90b4926a58ce53a2aa1ea928cae45c9029694ad11432749f2657266b76530b) (br 148 (k 7 13 0x1763e94a235275798222562dd0b128d276eafca71825fd2423665d0d1f3191a93a16d11169d9068d99627a96da52329451976dd85a4eb92ee15f5d946dd344a74f94b0b9519265e87d2e57665b74c1858bb28d57176bf2aed11465dae6461973148cc12e58719) (br 141 (k 0 0 0x0) (br 133 (k 8 16 0xaa9833348c998baaa6b09873f49d2b4ceab2124690d2460ab69fa462333f3045eb14b9312baac22c582dd90d14516461ba539a2629cc62a3c6e865a5cc3a1b0a277756159dbeb42b2ae6433d0bd9089fc65724659668ce43063228b196293d0a35e99719545ba465a33519d0bd4b94aacacb612c2ced557214b30eb69fae6321465dae4a90bb529622ed73216e890942990b2ae642851c58a3149fa4291ae692132b2ae46ec648168a732d) (k 8 16 0x186470a1d4cc36598c408bb5151e4b4dd5cb142c5ba23d8a68a342f5162d89598c45a1c45a7c7b628730d68f4dc814681bb454dcf68b93723d3ec518b431123b8ca5f9a240973206a627c819ba35761ba50a928d18cd1498b961c8c1865cb164609319449a2c8c8146ceca28dd4f426ea35f986c51434c68a9bb4647351966e89f30ec24e85da7c6925a4eb0d721965dae49f27298a745cb0e7a17239e24468c14f89730587591ba60dae8a28c285765fa3c651ba812744293a6ea564f576b912b2eecb371025f93a27542515a29317e5cb0e4629695dbcada62284d14fd156117e6e98a3751e375025153f26449215394e95f525634fe6f2318a91b0e6b19))))))))
(br 97
(br 145
(br 92 (k 7 11 0x1151228aca49da5b2107f8e94a94a4248cc45252d52d1f949574f51547d4a2965dcc5218ea0c9d94d90a62529318ead424a7f49ca94751647696bf0855f55d2753d94929a4842a975710b498e94b29645a5c6f15545afd7b19) (br 95 (k 6 11 0x12281a28ae9b8b14ed3b1108b1fd3b929272352588ca415a98ac50215ab14f653212529bc648895a1165ea77119b9114ea4a19b310f6cda729dc96522f6a59172927632a9) (br 98 (k 6 13 0x1226508b244832d4ca99a289d9966e515372bc44204ad58c8488902445531902d5129916b5968a9ca6f1988a6225d529d) (br 86 (k 5 9 0x94a6e4eacc54d372051a5a894a334b56c5759b044e92908b94acc9d8caa44a566b1) (k 7 19 0x4653d09f9493a8915f47da33169f1623b948ae4c502771825882f6329eddd1f296d18c12c4b6467175f2334307b8cd5c3049925cb52a4cd8ca7b6b34e58a2c3b94858952972b88d2a6de4a53da98328ae7b1194455258a2e6e0b52a633112c53ab30c1329024ea3295)))))
(br 133 (k 6 12 0x32d21026642a52429fa5e5ab94e44b49d62c44c10b15a936568b588a734b27e8a9822d5452744ea5d156b92a4d95a12290d158a18250e2b2925a9f9831d27e8aaf57319) (br 139 (k 8 19 0x50e1a92ca4b156c5cc844c6529ea6b011126295a5c911485011633924aa916288ca50d116b95f85fac50130457434b64a45fac4bd2e4ca26b011015fca525444f24a45ed5b22d7f1141854d458092a86afcad3151a28abf54c9d4a50d13ac517ab94bd544a53d4d6024a9624a5726290d3162221a62c451d4e499a769ea4e94a6b0126a8ea4aa993a94ac480ae57f4b10d494a2b162298a422052528ac52b529588a543529083a892e62c85732d145274a2cfca293a9fa5d316588e89794aa5015f84ca03454c58a1824bc75652624bca44baf57319) (br 148 (k 8 15 0xa927ad7152b92c42e4fe4d91a27a4ceb2b5d7d52bf1ae658b34d8a95f91b370972d4a95caa32d1ae4d97e60d722e49b32d8234260b07370bfb5d5d4f151ac98252d33c2d7d7d13e93598abd66631924a98844d2e1a2cd698094b09fa592ec1acd366b880a1a6a595566ab77294aad3493a663134baba773116a5e9637d2aaa8a6b695f9513064d9ae49d7f0d12e6ba6b0124eb4aaf314ee6e2fd271669aa4f019682b248ddda7549372eebf5e8914059a4dd4fc1accbba9ec1a6e9707d3348d60d664d996c1091a598266cc63311) (br 154 (k 6 9 0x2fcb331459a7e98c6521232c12aa4e4b0a36a90fa92da57e3149dcc66e264a928b019693746cad982b4dac8ddde3311) (br 157 (k 7 11 0x6849318a07faf936bf5ca5b8f1722e57e46c845ca4246ce42366ec117b8d84cb153a2aa8ddec25d3a8ddb4a2e25515f85f92e98b1462aa44d98a274c546db4aad466e11a2d48d2fd8b1b2daa2995512a22a49962a065b11) (k 8 15 0x2e496d6493af8b54dd2d5485c8b520d535f1532dc7cc459896b149b544b55c89b2e57e46c8426d6d2a66e46a72c11259fa620a94bc6c4c9530d2a293a065a4cd5710d1138b5bd1bbb94d58499a9a0254d665ead696116a588b4051bc1936970c526d2f6b15127e9a49ed60fc6fc197ab59b854decbbe5c9bdb452c9c54d0d46d6b548aac349d54d6b48b062a262ad66f15e6e510b118a911e55149e9a3f152436ee17145aa6a611665cdd2dc193715c9d5898c9b88daa4aa91a9162a4abd5fc44296cdaeb37274a89834512260a6361ac89fb36b92cccd17240b06fa305262e56114b5ca7f310b520d72c1c78b0aa240da451522b0903851027b26eb4a9e97172c1b589bd649bac3712b76546c69c5727d664dd4f4bab649ca2cdd836b28ab0a3630561b5e3c4c6c28ddde2319)))))))
(br 133 (k 8 17 0x811cc9d15d51b14c10d15d94ed70a32e49b52d8a6b982972224d89194a92a2abb6ba966685657196a6a8ad4d4b275a25ca84949216898262ad41025c91ebb1466b936c51729ab464224d8250ccd3041dc3b54d2b5d92ed794b74295495ca7254a2215260b2c6b952a72b4a2b1425d16b98c865c64a72b4c5469112c4c52a5494e45193e5d93f455966bc64c12e54235c4b94252ae4bba59392a4b111e51c84af2ec2a6bb27d1a11ebb2754254c9d2952ed719a6bae6464648c92329576d75a858a2465b04659a42c4b5498bb5692e45996519323e94a2971d54ca427b215464652891c95150a596a863ec85466bae45d8934f8cb22ca327d325848eca55230ed093f91a8cd75cc65babd) (br 136 (br 82 (k 6 14 0x9896a50cb53748c2862e8e85f26a4aced512852624e06bf2465093eb312659a36d709fcec4ec5d235faec4e51750a46cd202c12724c912bd) (br 79 (k 6 9 0x25a3b93762a8cb322c11ec53453649976b5246599ae5a89699a9b62976a11262bcd73355359889116972858abd) (k 8 18 0x44a7e60a845aa5a5f93f56cc11bd422854b2fd8b3b0c15098a874642a57e44866d3b49afd425d9531423baedae4dc5fa3aa9d746b25ca598d67230c18c8af274892a57ea98515539f982cb0f665a8cbb508912a4a12fd8b170c54dd4e6698209b2a4c5405394d65ad12f546458b55d8a931e50a7e9b22d7e2a2183352069b546765e93f4c4c12cc9dafafc5e85b244af8a67f5457e972766b99a4c97aa111f23ca15f9a2b54985d926d7344c51ae972854b43839922bf284242735f96a11a4eafd2726542bb2f4c13349d83ba349fc9ca95db5c5b4a96897aa3073336ba2a6624b94b31acc9fa769b91647966c59182bc9152d3b49afc5149d4a57e9b17eb519b96a8c2bc8926d7ebb2f492b04cd14d5b4a9a349d5f9a266c04204bf4db162eb1))) (k 8 17 0x1ba931ba49aa49f4f5251ae539665f98b21094cec9f6ea6ec10a332e76a5a6e5fae4162a96e8dd928bf284dd5c8890bf50d64694e529264b990894996dd48494ab46ea858317172608cb52c284a35849d2a51d6595a196a12754b5f9733f1123d99a5dd6c4897290b745d9425693ec18bc644a5195f8a92c44fae52d49529518a12a519142c55d8a8a6454481518b38cae4b129227add57cb32fd73211195d88f54d3759b063b23)))))))
(br 112
(br 133
(br 134 (br 147 (k 8 17 0x2469497e5dd595244facf5b306972d53c5d98a2436b5854a334c5ad963624b1dac629af5b31e5dd3e465ad895855760cf43354a19369a4866cf6b656cabab74991982183495553da7cbc525214a551b492f60ccc4b6b6ac92d366969988b5945e97660a7ea25ccbfa4cc44f531526425453a2e25d93f49266bd55d834d2beac86754561b297b5ddab68d5f48d9b62f7656c9530523d88c15d57d5dd23d38d930575c99515252d304d94871252559575551833d1b2b3ab72d9795d555514b57730523bf965525635569b3f) (br 150 (k 8 16 0x5649eaeedbd6d5536e6bd05434ccbba936f286ace1c2f4cb246bb3b923304d73192f4455929251c8d1632c6b8fea514e4d996568cb5db04a4a87692c25fe86a4c8ea7572ae4bd6354d551834b5470a55c8124d7d445595555154d43b48569a357adaef67282ac972db8bf5a4b9485592b4bbacfb356c6599eaabfac60da3178d556ae26db2518a7872eeb3993abcbc53b057661c31567a4aaf2f56cd9ab75331f418092f5646725cc129d3f3f) (k 8 18 0x6c983635fca0b241b37755d2b552ed872c2324a75faba6086497a88b34c19e8c157682a6cbc57551334569924d976d9bb9822b49f4b8cd544c116d4f310bb9f89e3189334c832ec9b3b93f4bd2e294a4abea0cfc6592e23b06ce19a5489f608c1d3d7c534c19fddc60a7f671526099b2f53864d25555054d0ee3055d5453e5397f5f6b9692945a6cec1202a0aaa505775f692a8cfd4dabccca491d5c69642936aa83bccd5b22cbad4d4b6b94354cba982a88dea6a93234f533ab94b50d57c3891b5c32e86a8aa6a6a9699d5efe24c52d3388a92b2a9c9b34c19252d4c5dd0e7a92a6757bb8d72a6999af57b7818269d5d5159696a9d05494a460aef33b384cd2e69ddca0d9c3b9364b9a75714669e1e9e0bf34cb9336eeb3aae565650d95f97265c4557c3ab75511153955abb2421ecebbaaf7f2ee7f21))) (br 144 (br 148 (k 5 8 0x35c6bab755594aaa726bb14b514f608b3d3e9ab4c752d) (br 92 (k 7 14 0x17d1834d0a51b26f45992409524fab420c6f48c812a4d15693f2d149aba7e4f89724f3192a9abd0bb35cd127e5a34d2da6ad41ae5ed5d1f96b154f1236bb0e3054e22d7b54eae2aed725ede306ce25c91a1e9f1d) (k 7 19 0x58cf577504a18a79d9378708b1ed1d2f54f9f1775364abc939a48b52b49b32cbb324a5535399e9a3571aecfb2e9f0bb32c9babdbc5a6af6715abf976aac7c9c89f96aaaa68aa97a96a9d9b3f2aa55567525579699a4ed5f59d391824ba72a6d5e4a811254b51d3b88e3390e17f7734ccb4b8c90c9bda975f0c19ed5c96a9aaacfccb5397b494a6d2c2d67a25d5a5364b572769ca5b6f6ba4e8f))) (k 8 17 0x18a5196a20256996b9586ce93cb4306c2b791ea9c1496a7a5c93a6a85f993533560a1835759caba9f398e8b53343060a5a99b5325a4794a88d845d9824a8cd5694284b54b99faa4131a9ac26acf4b99fa9a6299a1b25caab5713f3f96831549ab9b251cb4cd2c2ae91fa995d94cf61213b6ac245bd1f84a4e8f4a4b909ea7631e649cd6365d5c9edecd984d4e4a27b092924fcb45549f2b4c52d65a2b5aa9ecfe32172c7ace18b495b6a75727c98a23338eaf42ed3984a525a9398ca62294bd14aad0bbab89f4e67f1113f5a94a2d4a5569130129a15ad52e67e98c665a146659369d54d9a35c80d4d6124ea4ca4ab9ae808b58cb567a17f2d4c413757968bb27e7e0b596a7abb2fe4698d4d33098aa5765698a5a84fe5a9ea1244aed314d927245015f92d425aed5829334c5391395255150d4135ccbaba9eafc8e3ad1)))
(br 145
(br 144 (k 8 17 0x9a95b532e53729e9f972175aba6b5353e3a175a8d5d7949d3f86a6e21b512d45a94f1db7aec5054357d278694d29aa4a4eaf8bb2367e96c36a2c58a6d5d5f56ea62a3434ed394fede4d4c95566ec5131a9a6e1535fedf552ab5104197777aa955a8ab7435242ed1a34aa737175656eea9cc61a55c9da9f6f4fe5ad91752cd11524d732f0ecf96e17a96a9c57314d92ee7e5dc539773f0d1d7d4f870bbd7d4ec3a3c97b7a9e9385e95362a3b751a3b1175bba6a37e749fe4c8ee24b107b32cb76095dc3dac60aaa3458a8ece66e2946b9378e95a22d3f64b14b4a9a32d4915d88ddebe32e4e9b81ad5d88d7d3749d814b4b2a71925d9ae3345ed4c6ba4e7b235adaab661b3d09ba4ea0dd6aa2ccd122cc16296a2a2aacdcaaaa32753d4d1823a94a62cf5495061a155a98d258af4b59a8bbdfd552ee5b29) (br 159 (k 8 19 0x465110d55e973252c21ab615666a2c66b976bf53e930d0d15360a53d79555619a95323e4a5c96117662c94cd8882b88953b5c46d54a0b32505b36650e37aee1b5102b4c992a3296ddd870c992a3296a723da9db229d76434d91bd8a9bdbc6097e36549599a23649d2ec7117a82a248b254c51261be725daccd188a6a2b4a9344bd969610a7116bf28c936c99a60b246350e49982bb1524e8bd53976d7067135b9b0b42322d9335922ead92a702364a31ef122ead9576f214cc135ed21114d5b2bdaf2b4ddc1ed056cdf43de26a2acd54177771be22b4ac2a6d8e1a2228f3564a2c56f2726bb56333d1aa2f4cd3567a2fed9ab5392ee5a24ccb0debb0ee4bb0e54eae5cace4a9a85faa4d10934895ab310e53aee0b1f) (br 156 (k 6 13 0xbda9cbb56cb72a294a13375fc84dbd57059aec95a898a2cdb25867a17e9eb54b95863e4f42ce7a62c75095866e4664f49062adf512e31f8ea521472d84a32d120a56cd99793b5063f35) (br 147 (k 7 14 0x14d555aab0d6d5126a68ca498a921dcd72cc979aa469354b51659aeeb656d4d628afcbd895344b54e4e8d54d5b3612b6b1abeaea9b311b296d667a1b21df368d292aaddc53d4942aaa52e2450e5aa48b36c942d5949a32ccab9b28d2c66b9a4aa9066b9ec555b25de243be6ea30d27a4792a54a6e2c2accf45dd44c513d4d54f968772cea2d98689baecc54f5a3051299e9aa68a0b19) (k 8 14 0x1875dd3c97d44a72c44169ed930ec996344555a7cf42ed9f58d5586ca45567aa69535769e53dbc5550549511131505763655a6baab0da882efb72cd8f1f57635d8b0d21a68c16b7570b98e85c86aac3572dd671da491d9a858693574d4b55e91d68a5292c7c66a4a53d5f4dd6f5d85261b571ab4f57c9a93586a4b515bd8a4dc5253b92a6ebd2a6a7a5e6aa6f3525a54cd553d2f9aa6f0d6c86a97a549a3354ecc38d5c0858e5a6cc36d2a8abb4f2776f26aaa8498dea7b661b379494d4152516e6098a48ac65dd2496af496b463f09)))))
(br 151
(br 91
(br 94 (k 7 16 0x9996b1b5551d50457623352230315128cb5a48d1314b988cb5312a2968a69831d526672911d99c95271294f65a2ce668d9225a8a76099b19266aba068d859ab73328e5a23a98a9d9b0d0a12cd3a6294e8f97709) (br 129 (k 8 18 0x80901326d2491b4829a6b52724f5014a6d2e1859a471a20ef632ec52c44590701ab86e4a4da1ec6351840707571b4a3dfb565719a2d27b28c8b11b9eacd4d6285caa6a6b16a226e96cf48ed4509588cbc758d556522cd4d5a4d533420c97b3ae6b5917ab80901989fc2b58a62d532aea9cde7a3265212d8693acd2e4b4a125ab2602a70b596a6a6a98b2e4d58e8a8a731d948d54b53d849373551b82c7c4e51d44459c05aa3054d1664bc46c22a464a74c529e1a1a260c7511434579486294f0d2e459cf729252633545ca5286a8c0617365cd186ac2949ecaba0f865dd7b1679da8c4b98c31aaecda0f1733) (br 134 (k 8 16 0x4cc5d98a80da49998acd0d35d2aa13a7799976629314ce03571573b877ae99a4d066dd55da4d9431652ccd524cd9a0bba4ccd2960a1435ca9ae8c13355da4a6aa7c442ecc940552a11015499a60c6c4f6aa4e9336b8a75655a2948517e6093a56d54d7948c128436aae51a66d72b58a09b1ed9a5c9a26b98b69153b4a5c5c93a5095a6299b5b14a4b87718c9b25eaf7719a5c9a262ace02307331fd5766c46ed3530feaba66a528c3bb05772d050d24aba9250b1abda37414d41fd9352966bbcb6025d86b9925d9dca1202699e86bcb65309) (k 8 15 0x535094951d109b4b3e476ae36cb48ec6c8ea4a0ee89405315394228d7e5c882ce5255546693a4658a6aa53010949fc6d96a371d598b911f9caaa80a3ab3458b923a4951d34942b34a8a7284b91aa60a3ab34fd2484a3e2b68fc6d6154d373d87b4593d40525424955295327c8b4b89754880cb462a7a53a03112728dc7c99a025f9dc82a856698cd493a6644976193052665dc6466c244e54db3a9301476364b51d426a64248ea2480acca54c5aa4b56955d5d25a98d449ec24a6ad298ce66e0a52d4ad80a732d4f499a731d9486ac7572d1))))
(br 55
(br 93 (k 8 18 0x9f2cc5999c3732e5717c52a7e9893f59cbe8735c6c8894c421acc9faa29ca67c7267973b8ae5ed3f17d310bd3467e9889e334394d4c53f27c4f8ce4e9b8336be6c2666ce5c6ce9ccbb4f7b67daf246b6af87749c3719ece4cd5f6ba6e25a99c3434d7b869362bcfc86aceae27cb31fc3719d274dcd7cd836922999dc3725a6cc9c8735f664b0c96897a8687722c9f15d4b51dc7b44adaf5113251220aa908b96a130d2f54a133b395f4ccd99389d436ae7707f3664e99b26b793354539366ae572733719d6783) (br 89 (br 147 (k 5 9 0x13318a94a66ad15152557ad9353670699c049aa0a9fce4ada6755) (br 155 (k 6 12 0x28da366d3b6cd59b791bdf95c55e5aa889f84a738316f5ae5a20eaea891d444d140e7240539848cb8d9fc4153580aaa9ca3b1f) (br 171 (k 7 14 0x66a3a5ea748fb5460c9d3357b56e02999b28ec344ce1a81825a2c4cd394ea12831ff0632e3fc0496c7469a12833da76571aa2667786972272026c939ada6605e25c04831ab3927296c74ae471725ae1a97) (k 8 19 0x8edad3946d7b4cc6297a86dbc31cfc56d333ba3ecd90d46d2920a9aa74d525e0225aa8dbd3f56d1faa96f65d1f4cd1b8e845946cd345064fddc0bcee4251b8f91bad8779993e2723e20c5b28c8b0cc7b4ec97bb95c9fb2ead94999f1cadb0611d669b33340c9dab7090ae99aaa4fcfeefa723e4f99c4709db0925949728d846ed2bdc7c3690cbdb86c9a367f25256a364c9aa5cb6533338c9a36bd9b29999c9f1396f1fcd94cc8e0d94e8d94ce36cd4a4d5146d132cef67)))) (k 8 15 0x1dc1ad728b4cc3455a5493f5c97a25c9a97ad71fd16cb07f2525cac52ed320c8e89bac5966a8b1275726489113a6d4ccb15e881a12cb22c848178d68b1ce5a99b5cb399c458f727065da65a9ccdd8a9f0ee2f89711c774dc938ee6306c81dac5c9ec5e1aa7715b0bc6b3bd9c869025ca5cad8fe99c9c84a7252a6337cd8c52c42392e298d62bcdc3dc9c659dd3e5ac7b41a8c1dc97b7a663f89719da618a648d7371dd3e9b10e56d331fe4e5ec5721c7713f8692eae1528b4cdaebf)))
(br 79
(br 93 (k 8 15 0x59c26d4a9fa62872c25e8bd6a97286a9c306a2b793163d11326529984da94659366d14e3f8cec12cd3719e6c116d59faba57e6a4cd092b73f50e1a27ea725bb327e84b1e8da5b9b0dc50a5ad9b36670cb5291287b38cb20286d24cb9a163f16a1cb4ade6e4e5ed9b9b92c44982599a264860942938939b47f4ce5a84c3465accbd52886a369ba942f6c26aa1a9bace6b83272aeaa25a42262250a44b59fa5a4b46710f1bb39394b66f53) (br 88 (k 6 11 0xb340c5c9514cd01a68d554ca79f86297a7b22cd34b96725d3729d6698cd45a9293561280d642767a998c580a529297140612a5) (br 128 (k 7 14 0x424b3284a70972958aad2a49a89a946974fcb313aa568ad44465a34a7606d32a9e8c9372d5449aa3ab562ae482896aa6ad9aa1a8e98a5484bcb4792a53949d72cb04ecb5395ca125492d474c510652b456ad708dacd312956a5c92262a12d512746d034ed6a1ec89a8a12c9) (k 8 18 0xa52ccbd26a52da49128cb50b3356d2324a9489194756aa726e3554e939fc4ea242cdaa2a5721119eb04a98690d2d2c99aa9c8d58c8b386a0b3563c86b2486a72a51053242e3266a3063a9c90b114e84094a9715c6721c65a9d273f8812229d44ccc49582a8a122d5335450321b2742539538d52d4d6355254750d344ea24f554e51d3f85aa048eb24a5444aea0693c346494a2d1a2854253b291350a9a5c8749d37b89114d5ae6d968bd29d0a216a214f514891109b5b53588a45294651d099aa293c6cd59aa767254ca756d6f544a9ade9baa3710ca9a92eada7f390915ed7a53946d70f65394ac9848cb4453310252a230d0cb52ab24bcfc538da9bc0d824d43465a4d67b1149464c1481c756ac5))))
(br 49
(k 8 18 0xc52c51f2742b94e3fa3e35d01bba94928849241d17dbf4954a8914669869a3e65d9c491ae8b5296717d5144da46591f4cd276897a2d60686d3414ad712d4e358bf34e673f1034e54e358fe8fcc4435254665aabaa24f4d95467e93a6617a62accd121c8b26c971664bb4ccb4888f98ab329c9b4189e9a2c5334cccd462a7e9ac254d4c52946432e069f9529ac16722a68daccb109ac0c8b4351908d4e59b1462b6486ae499aae55db740d092cf3351b440e65f0c596aea6c9d44cd4acd22e1a4fea64354d5ca52bf18a49c7759b2e023450d40d1b068e865aae8c5aba728da6681080906a74090f8f11bbbad26091b57663112668d96698cd63a0d92d54ebd28c42527538c5425470d0c5425465fb45ae7b)
(br 43
(k 8 17 0x35d3117c4e96256a6225a48a130d52aec3b88920d7a17c4b4592aa70d15d9a6bf1a69719653c0ca3094a6ec52843fae46897ab1519ae23a80992849359ca4e6ba2d9618262973030d9649ae8e84acf58a5cc341b262cfd5140d274cc51e6d9241a3a54daebd5390d46c4056f096cd8ce3aa9c53a02b9a675535e1a5c89735e373f0b614e5897b3f39a7217a9735e37535f93349d574dc86aaaaba4e9ba44670c5aaa0c6c92a5c97e2fd8a1622c8723c91b849b2a54459b012ae9ba4ea68b114b094651166a6a82ce447d1b888ce53a6e9ac75667b)
(br 37 (br 61 (k 7 19 0xa713c25c6d2457e770386434cd3a4096b3f64962609721633f5f933658bf69aa4275292e41b33f49d928ec354e4b9ae69a2c659162d57e25c8b6bb448f99645c0c10265d5d8749cee5f8ce9b93755e3e16b3919a5a97262c04834754eb3) (k 7 16 0x1766997ea54c49717e6b9928d93a6a97269cfc086bb10a50b4cc92fd52196bb316121535d94e3fa94b4c6c9ed5d3325d3f0d75d98a4bd6e5a05f5d8d62e51665cfc9756c569aaaeaae93cc5b30d13f4c48910d765292e699064fd3354d364750565b4503)) (br 31 (k 8 16 0x5e90264a24398d641a06699964a9b422d4a21866e1a6aa373f0ecbe2ecbf36a063325cb4aa24ba62abaf62f6369c8869a2bb56e7e81d4c3fa3e3594f6b13f88a0a3361a21a94a953526e8da53112052226686d55060a75991681cb54d4f468c146597e5992284c343f8869994ecd8086890981cb4a9ac3351669aa6653b34819669bc167218a80a668fc444354e43e3c206069ca376b16698cd63a2e42061a94a6e5ca9c254812e54e9b26e5097243b2cd32fd920b13152e6997f5b27ea9a9dae7b) (br 25 (k 8 17 0x9b159325766593615abb34c2e65f46d769bd982faeea6152bb35d4f3f27e1ab3f2f5b246ebaa8aae2eca7938d19ca07310a99172d245091065caa4bd5d8bd1dc8b2554e81a946097a4387f2d45ea1a0419fab73354880b645b19c7f45d848197a549022f6c22f573732062a67e3146c8b63aa3abd45cf41253a8e864a3b0d609960b624b259a3356a3250920d1d5ea6e7713f5ec654e699331428b47c284b543b142670d4e67e16b3f55d39a9a9c7f5f8a9a9c9996a774d99b1a52747c47ece28448cdcfe9399c4ea520bd836ca3e7720222d039ca3a41a9d667b) (br 61 (br 107 (k 6 13 0x5fc6cb91aca74dc31495539465c96f5fc342c5831ad2e13596a2d270430ac218be8b1ccca9acfc5b2d54e5faf42f4b92c5831ad2e439164f5292c57ed1) (br 100 (k 7 19 0x2e45a9dc5f10581903b78e6c58819169d1cea69ba522c25197a6098b3f0c1b0ccd274258504d9f8ce84a6641cf460a261a5ca9c254b9204086a9c34a32067e60aa54e9b0ce45b4c5ea4e1522f66d4e43972cb019d9b53cfc5ad4f270cd9f98293cce1a94a365c8102d953ab73f46ea6bf) (k 8 16 0x949b30d0c596aaea8a7f1126b1910d4a51b4b87755437bb89dab88b2fc7f66c379390946e6e2fccb274a343a448ca1a23e4cacc8b21c9b25cd34899c4a51f5453349eaa8311b4de222e5619aaaa314d94265aa6a620d162c46523363254ca9ac28dc0d3f102a92b68da66b0cd60b391355f92a8184dd4659cb5a23453562a7a32c9bb460a364a934412e53942a53165aba9223149fa35b229c7f84afc2fe5a235b2b9869111664b9466595225a84c351b5f96aa5017a667719d666296a812c59b0120668a1a0c5d0b672d574519663154e4597f511033458b3946d3340820d02a721f1e4f4a7404b4a1b3347e2246d391a70322d5326eb34c66b1d))) (k 7 13 0x32ceea5068aeccb3ba249740c225764f23e6dc8b4c51f35d965393f29d3629d064251b0b5344bd9f84f2f63627a92cfd514e6ae43109364c94c61a735dd4c13a8109c4d92a5d444c9448cdaed5b4ccd319289218d9083a997e621fc98a7e4fcb9a9aeca99469b36854a2264a255bc186c28d4a28cd354cbfad820d4f0321b2746e6259d5340d2f6b))))))))))
(br 157
(br 79
(br 155 (k 6 12 0x68a7ab7cb5514c416a4cb44d796852cb58a6ac0496c14a9a6b1d12d4d4d52f652a8c2496aba0a75b4d1a8cb58a0cb35eda5c9a32d574c994862ca63a5c4c9182bac767b21) (k 8 17 0x56d212e281a43332b60578ea0a9ec0ca88af355752111c295315a98290e9e66b70c927a5cc94bbdc51d90859cd52169e66a711d6094a8ca6aad93d52d354964227b034d666d709315d6f80862cb521496b6a886654151ae493274d517a82a4a77998ce16a48c055b544cdb4624cc64d9a634daf335386334c315252c5724eb5c5cf1d2e2664b602a725f4f3f2b626b69574c14866684892a0a90ccc5c9aa3bd6c2e53596c067f672069f89d4a6664e460ccc534a596a13a70c94e45ac76532154d6e23a9aabaa4ca4b91836154c2c2b7ccd692d53a4cd1d14bbfa3b2152652a9859b14c132d73774b8b7927012d2466963fadf2960c4a56131f75bb9759fccecf4f))
(br 91
(k 8 17 0x2f4d12b8b31df4f33424475a230f35598ad5ecb42137f4f51d3253994c84c1ab75311d9998a8482ccc15363a98a7440666183338eb543063ab981899a5a84b54b9689014254b2a29ec0d83a98c554d3d90d5c4747f6de5280b0634ebaddd6999aa648492d6d010d14849db4868b56b733abd9c4a56660ab6574bf8ee6bc0c6deb6334a9599af3559c4f6069ae9e6623a9aca4b990a135f25a35cc994881ace9aaa72d4a6024a63a0d5bf97b2932612315794a494c748e9ae64cf64337149a5ad252cd12d3359cb261533526ab32f4d15c468d9cb097ac59a277998b94f5374a6431f)
(br 55
(k 6 13 0x1094851f20249cfc2ccad2f4c934d3a40866acc9326cd333d9c27e94acca349a5c24d1e23a49acc49a8d3a5cd5ca5a668190324eaed7101474d76897a17f66d26b390a12314d9344bd3245eb5e0737)
(br 49
(br 73 (k 8 19 0x59cdc40a6e9735c599462f9292752e1aa47cfd4e1014789c97ab90955d2d4866e207576be9c4a51f599462deb9cfd4e5fdb76ada361d83203591214fd5aaa9224fd0380f5c90e9eae47456a7a8ec85039b9534fda76b95c80a3a22284a7f5160d0124296cf6a614e9fa0233a9753478b328d3a404d94f5aa5c51d324d74cd0315a6b9933fb783bb549db3a521462fd2999a0677252a993a9716667a79014245fcd1569ae64a7b21296b7a7a80c766e4846aa43338fddc1964857e5712eae8face5bc64aaa6acf5334056724299c7c5de7ea9acf9b4a54e20501314d52433d4a5af8f) (k 8 17 0x6aaa68fa9c9755d3735c459462f92e0bf90a32aaa033f5389ea02a760c90cceae202a71ad1f9b84054ec1d5dafa714e35a3e0775be7e8fa6eb32a49bb45038093326640d2153afab5d5d674dd1f8e859936659dc4f19c8f25d2223c54cb9908808e68f2e67eb3a3ea711f4a54e518dc8199d376484f54f21344a316f6c946a8a033f34d0359d371ad836bddc47e2214e4b91681cfd4f12da9a7e81d5d37808a747d4f1a29fa4281d5e7213759b4c8b23c974888092188d5d1f4dd358e86ca425197f3f6b95c36ebfa6657abace2ef3f59c4ce424ce7e4e5214ce3fb7539354053d4a5af8f))
(br 43 (k 8 14 0x1574dc8192e53903ab8919b8cf5512e53862c4481aba3e9bc7457d66518564b903539534fc8ea6303ab8d125ca7314b99bc043448ea0b03486ae9fa3e48481d5d1f53ce4116a7908a323cd32fe7e32e6ed713a94a3a23d4e40521495ae8f94b28d034866e4755540456aaa8ea02a719c9fa9684a065fe435724a90a6681b5d37af8d719c35e4299a9d032cd370788e892acd09a9aba25a42122b381d5c40d6651cdc81b5cfe0d157555406aea7cb5494d42a725476beaba6f214e453c0e8693) (br 37 (k 8 16 0x59c64a7280a3a59a9c4849b538ef574dcd70a92f4b322d4e3b8ce4b97e659ae39a4c3d8a714eaba6e93598a759d57459674dcd76889baccd3818fc2ce66ad82633d4d51da9a52495b71dd672631d3dc841024eb24ad6ca02b3cfc9095bb3ccd4e27a5cc85334fc59c0eae152d940505045cf54e49c84cb34d3340dae4266f5f1214cc1ee42c9a9659a675f0b8a3b5f90dbc99a024cd01af87f3f17a9f8b990d5d4e23eafa9ece15f4fd7a54a9ccb34daf8f) (br 31 (k 7 14 0x17f012c45ca5c80897b78d68fcdc28c328bd664a8cd90a9c9ca5a99899ace7e4e6428199c4b9965f94ed708b4ccaf85eb316aa326cee3faae5f9293554e16737103a1ddcd9e9d2e204d5252608b5285aab3166cb339371a329355ae93) (br 199 (k 7 13 0x65ddd5f69c13a664cc8b2cc1ee0690d5c80a673f00f2b6431f5383dc84b34fd1fc3881a4247d5c80a673f12699a431fbbedc57d4e14e49cfc99d3d67bbe6d7f13d68a06162ada3cb99088ea7b21af88cade96a0ad94067ed7) (br 175 (br 25 (k 6 12 0x1b32513d4a53749afe1dca5cd5ae1aed92e64a24d318ec84b8afeaaa030913f538fe6997e4dccc1dc67599af03) (br 19 (k 6 13 0x12140480aaf330ad4067e84862a3b532e5292b642a75fc13d909ec5b5388e5f8ee81a66d70b3b399c18b1d90a1337) (k 8 19 0x90cf5294046b1fd5b24a13dbbd856f4ea533313db7ab680aaf8726a017b24ad6cc967e4fc3d89e59cd6660c5262dbcf592b8a3b534a4b9908404f73f42736a72b69983b8d627ccd0952c5cc859b538ff67133ab89fb2533484b34051d5391c998b31114166a8ca4b3f424948b94a4f72153853c853f40f0e0474f7a359ccece6724a52d1d494a9cf6424fe6681b5c24cd355d935be4281cdc4fd034cdae9b813e42c156d310c535c67336427b2cc40567335383c4667e99839d4d671733f9089fa8cbf26cd74dda224c94ace39ccd661554059a8e9296a982649dcd719e061b))) (k 8 17 0xce23acccb28c80a5c4752f574dc4cd2947e722e52947d3764899d5d1f8e8b380a9c29eaed72de26eceaba6e4bafe26eb34fcce079ae9326e20640c9997262cfd1f4dd9255d1f8ea02a7010d169faf49553a06adb5c404d79fafc561dc4f17d3725a4760620642a70ce27afcb34d899c051f013d673347cee4b9ae9d1aeb594ab1698b327e9735c599973726e47aae40d333b8aba6e952a529204d55397e9b242b784f4d7a9c8503aba9eb3d0d2777))))))))))
(br 91
(br 175
(br 132 (k 6 13 0xcd355114149e97621b35554ad35525146524a5194f535336034d129a69b426b1140e524a50d2767a80a9494a0ac1) (br 144 (k 7 17 0x10d1694a969329025aaaa556fb1d21b414d4a0a23370c9565255261a668ab982a4c351b2e486af68219252c6d379a94d2ccc18eb142ae2fe230d4de66a7099c75718d972b123a9baec3063a9a8c12922ce2224a9a52a82a72225ea82c586cf4554a52ed7a42852c355a5d4c10bd6b95a28c7964c358a5a8c1182bd166ad182b58e8c5605650a73daf4ad16aa515562ace6b29) (k 8 17 0x26b5121b3126ab896298d6c8ea23292d25aa6294c042b4c52d5558ea7a92a3235ca6ab62fd6698d44446d2a8a36a918a5f89f474d73262229cb35e8931a312e3aaaaceaec11411fc772ea4fab90a2cd7a18f3bb47578288ea02c49e4a9264c988b361a4752923aa926e34e1a8db344c4a5aead5a25cd6563ccd5a42c3115a8b997a8da7da3a899b4d2a2549112f59ab32d266a966b3301ae939e8fedfd2d495455b2c74394a3656d43252a50475fe96b39a9012a3294166e2d48698acd19c536ba5494d2959a9d29a4a505ad8c52d2cd2a5675126e3149d2c5365c8ae6b89b3b89b254c52d52612c2b10c6299c651dd661195992a6ba4cb92528ca7a9bb1506c199c0c295499a898d44a5334b2aa25e982a4ca559169a8d355786a4a8c8abaca429430d2cc4c4a5b9cd60b27)))
(br 169
(k 8 18 0xc16dd5b534fe446d24051d5acb49aa528ece496941b4a370911b498fec19495d53917335adaca2d49697ac59e9292e56256d9f17aa530577212428ea9a445390ad4e6d25acb4b4a5b0d4746094a5991d4e6d321949211ab095894d335314b4b1a892d4851d24296ddd4d9e9634d5514251d2d25acb60216aa5cb5215dcdc26cb39490362aca29b0380890ca50140d26203035449ad8f064857661c94c6d63252bb5e5835969eadd9c486525aa6217721969554b59a6a8a6d064a4b4d58089e9762d33153592aac866a4d53d3342a363484c95c67a324bb9ac6c929ab09889695443054d3fb622a56ab4cb63b1f10d272d59e93a589374b58a4f5254c6ca27a92a63118f862a225aa9b2d47e025453d1013157242cb40de7a5dce49ec863b57)
(br 193
(br 181 (k 6 13 0x96ca555574bd40d1909bca67a8d99b2123653d0394c349e92986d6493aae40d638fa86c5a369bd34485019bace46eb6a194d56e9e4863f350b3a931b4dda259a6a4d51b86a0705) (br 171 (k 5 11 0x172425594961abd95969e42819934110da0d3435c7713cb340e6684899aab0d90a5b11) (br 167 (k 5 8 0xcd9aa5333129416675d5450917f948b15c85d993115fe6f21) (br 143 (k 5 8 0x14925a5554990cdd732236320a9ba7aa0a43332835b) (k 7 19 0x4053541484aa24350593888a06918da5a4a4da46d035a9495049aca4aaadab4acaa4cf643370534b366569a4c45014b480c0d414a44b4d14f62294a822dac1a6c35219bccd7310d94a424a5095552d4866e82a6b431219aa86a6a0b5b0b51b65a9088cca50193880cde364de665351b41535a1ab767)))))
(br 199 (k 8 17 0x17b103a6a429ea93331692d593968adcb6962e48e9ec930bb2765a4899a6095e6615cbb0ec2c4a52fcad2b8772915a8ea1ab9909334848897a5a4b3b2ac280c754b4b54341447643412babda43298dd3c92a42435219484b6964868699ac729a694b4cd639a91f2860b2727a808a4a06d51064d965534e1d04f70d17ea7ae41ee1a1b9993352d03486b65d886a5b1d70c6ae66bdab6b2e6499a02adacb8b5f48121aa4a069d21281d844eb5abed355949d5c1662cf4f1d41606a48b99091f0fe53a3f639389cca50550579105486971f406ce17321416b62029329e8633a60a323fa9329126c511252c045ea6a90c7cb4a735b292526ce4b460c76424761b1ba790121a27476d3b173d56eaf6b) (br 205 (k 8 17 0x10156c80a1296a433724296849b15799b8bdc6d37cbac6a194e5ed7621296cde02292a8c34d54b44bcd48dc151d24296a328295a2e4d34b63ab326a4463b7b14982a0296aba53d5d5361a9090d4c501486824b5218ecde6621aceafea69663560ad3ccd21506b7771779b94e5d90940d354e602add9c4cd66d196bbd92d46d39b397a0b959b6ebd8ef3346d399a899a5aa0ddd094760656d1126b3790c7c90880a3e99a9490d6d319a91b2373525ab5c360b27) (br 181 (k 8 17 0xbbc6c2d490ddf56cf92146e96524bdbda4c2cf564323680d9c94ace80a367f135434bfc865a183293157b971214e44b6968da4e520a34d53e93272b39ea0226b294f4b34072fa7202bfa429c9214a6375b1a253d5150d31868c529c5994a98c05099a81a57b29908949126294ebd59459d3594cb69a344a74d521a090d4d60b2720a4e527424476929ac84a114ebd4b67a1214e67a5ea5b1dd089cd952dcb84e6931d425211dc85284bdbc93921ab3a3a5aa432d28490af43264349949654253923684d2486ad32d80cdc908d54de7a4652780aa2ad869e0629cb190cf5015463b571379a92d49c96cd503828d5948c5324b54b41ac7796b44bd4d45cace2cf4e5a43eabc0e3a5052984856e6a96c6c812e45ea6a96ca6431f) (br 49 (br 143 (k 5 9 0x94cb53d474405419993396a4f490b93551b99a6ea7cd447666b1931426af032369ba5321) (br 171 (k 6 13 0x40d4b49d0544481e9cae91d68e1aa4a42486ca81880c34b93569aac83bac6b340e8240e0b33099a071d8693a3468ca9281ccd01595aa5069aac899a0698a5b0d27468d03524d799a7a80b562293) (k 8 17 0x2d65a253112e6434b50c223292c53d2e6437b25a80a52bdc6c25a2c4b990a7c8da22bface96446f7970c14f8f62f5215c490f3dcb6de36a1a9620b1b71d7fb989493a62a0311526f612d417571d635b75fcbfd2d661215c5494d756b9921d9a7cd5a92b3d3ccc4b51b475796288494390d54d7090a4c6b2ce96d1b177f58d1d94829e228dc852d9e90916b2d8084865b112a2ae8c9b2c34545655761a5a9aa96a034d14986a434125aaea922b57f81c14b2b3a88a5b1d99cdca5a364a482eadb750d7326ba7998c508ed2d7b58f572935701242a7192b1a0254622aca822b60a8eac3339bd9c9ea6680a9a17a9329d812034914f2d94a0b27))) (br 73 (k 8 19 0x52c15d3e8ea6a2249ebd91121a9aaf71d59894a7d7113e66cd4b3d3ccc96c244f6ba475655354b50d595052d86c6ca1af65352d99856cc12ce977f25ac0d0e522cb1d2ecc95c6372118a6aaaa96853efe80aab0d1823b9672d4f65225b0d46cbfc8501b292d404a1a370d4f6b24245461aa4c469a2ff0d4c481c6d0948682425214b51b50e6a2bb332434b2ca5ec6c99cb63b37179546964a55d595594d51d9988eacb3350d59535298d941475791aebfa3b2925a8dc0488ab2a09418ecce6eadd9c46d1dbd91d4d666b992d49521ad896c6e9f1f2424f4989830d4b6529290d4869a2e6d19ecaaa1290a02b34c66b2726696a7a0b368e1a4e9ab332966ac0d2d8e90dac899a0684a4f0d4b4d5a690329659a0284a6681c34194eabcdf496a136121a81a768357) (k 8 15 0x96ca5051335297a0bd52b14b1908be59d3c359a659cdc90c7c20cd39b9170310d48505ad935506cea589ad9c949de6614f35506e628ca5c848093a5898a18a58acc0e25b0181ccc3bace6b135435213b9212d53358e064856619d3ea79b8338530bda746ee62c48ddccee2787752cc9dcc82a531bb391d5c56733121b89920531dd3e27cce035ba784e890c74a4c056359ccc888ee82a4fa322c2e751574d5525595354141667032424593381893edd0382d6eae4b46263a80b16ad94199a1293d249687799a373526a96a5229a6accd6758d298ea130326e94c863e7b)))))))))
(br 169
(br 67
(k 8 19 0xbd2ae9caec9aa1a9b2fcabb5cab91b48a4229d6a314a0afc5da6c88b2c909923ca22d736848b1448aae88a826d28cfc8d88fa364796b219aa5a6a847c84952a64a2a6024f5654061a1cc9d0c59693a9ac34b3c6d2526b1f3562229686c851b53d0347e522b72d4951f82a946ca0690903a8925404929aa5ec446b94f051b3419f88dd7569544a8a3b21af92d545218fcc4434b1294bd34576484a7345034886baecb13455289129689025e97b21b3f5dc869035747d7e1a44e952b1203674a5ae97262ad8cb9f8226f654a87210c559501528f6449af3f538315019fa9d832ec81d6eee4b8a5a871b6dece1964195c7f2ec46e52b2d9e9e9f)
(br 61
(br 73 (k 8 18 0x324bd3041fd97a5acd1f2be5dd5f9b8182b3d2d673708d3e6709ac6ebe9fb0e4fa6e30606219dc1234b9b95c1fd972b8ef57137628fa508ee419525a97a60a5c4dcce2b857ab92e404b14a4ee294bd2c4e6cb1628e96653d771a28697b3f22d2e1388b46ceebf18a4756a2cd65545694c6423646493e9ca8321102b59f89c93f11b7ace106b8c863e40cc79cc324832ba028eb1f97ab8c927d011515354b52537505354a5924193eb89318ec844a592aaa0309afa9c88a0a0feaeb39090895393210d4a58c8445c0ebe123370dd6f59d5f19c6094eb3a2f6627ccb304fe2beb12957ed7) (k 7 13 0x2636f60d9710562962111cb9cc8badcfc6725c1cc9e9128b1374b9095118ab52ea9c93d88a83219fa9c90a1233a367f2376712eb38ce40cc1484435094865280a37673fd3c33eb4a4397a5b86db8e62529ecb509b1a0623b6920a4aa3ab50e681c854e0ff0370c8ed8f0737))
(br 49
(br 73 (br 79 (k 6 12 0x4f49ea02243a994921a8d2ca89cc25e0659edc84a42beaa37b1656282d54f114167a46e033f5bc242a7a5b6f6711b4bafa4a66e45acf4f) (k 8 18 0x8ea0b574dc819dc12f574fce64fef6d71215054e2ffae4f50124b1120705476ae55cbf32ca78fa9e123bf18a5eb7e68acccb9b8dfa9cbf5bdae5732ebfa6eb3a9e8f8bf35c8da4a8fa349ca026b9a43154e6b97e25c915e91b5993a578892512301364a7a6e98cf6822423aacf3753d2594e9c8eadea7aae9f880a528ecdd675bd57a58ad4051d8d859eab294f5515c50147481a5b1f0c58ea5a80a1281d5c8f9b2bca1a808c9406224066b3f5387712140eaeb3a3e4d67ea74d9314a51d1172d46d9623a96a035753d3f22c2f101aba9f7f5f92140d2d4c44967a98a7e629b280d05674dc9ea02b3cd455e4280a071d4a5af770c9595012031dabafe27ea7c382eb1d9ea0357bb89ed5d77366de9484776f778fa9e66ece23a80d5c96a7f7759c4346cee23a9f9094feef3d365015bd674a5af8f)) (k 6 14 0x4058309cd8d03cbafa45a5c22cff67166df8ee52cb6bda0639996294890759498abcaa2c125a90acd4e58d03c185e23b6352d7b244a5c84af37053c45059ea0212e658e64dc46df3f))
(br 43 (br 73 (k 8 17 0x46d5126a66a4b0970c8edbd2d202a0cfc669825fc7d0311b6df2e47516bda064e555166ad167019f8b32f4a7b053e32f7b6585ddb759ab55526a81c051d23acb8fa5c66a4a96a3a9f892acd6f29ec192281c1529474cb4be1c314c118a6ca534f47d66104794f99c9a888a3b3d50d3122294a3b871064ff6c4d70fb714d2ce6a94a3b7b52e421b248c949c93988a83212432d9f890b6f7b8fa9c5053547466f0d694c642475219c92196939db882cb51d4e4bbad298c870e0bb88c854d505054b459c7e7e18a5ea9cd181cdc476f61fe96c389aa228e925a5c85b708b90e1d03af84451d90cf54340d31b786ccb525244324bf9aa83219fb5c969518689cc864a242bb24a98b25014e6221659ec85034e5258e93f52c954253940e0b57) (k 7 12 0x12140c2c642d719c2ef7b19db750e42b1a9c5465a5ed31908831ce073727a98890cf5434c54f6f044b14a7405ae13b3d2c6ee20b974b9975bca73056624248a9d375dcfc5d85320cb3139b4a42cb4b93f4866f4f)) (br 37 (k 8 18 0x25d3f5bca0d5c65a064dcdcabadeb3a3e9ba9c506aeb388ea5ca79bb5c32cee33846accb14b890d5d1f5f880acc8b204bd53881d5dae181bda9cbb20690a6296cdd6f59c53acf1f53c82d5c8da069f83c16677ab97e53a069b13e9c4464aa6a829aa6e324695c4d3b6eb7a969fb5cb299688b039726a94a3b870e65da97672835726337909354dc60ca6124d63681d7cafab68f966b7853531aaa3b214fd6724248c7d4e4748691681c16ae2828ec8480a0b5740c90a833f6be3c224b165e422249acf5795bd652c498d45019f8306523c9632126a90d2d091973f6b9014b89ac8490d2db746ece1763bac68d9672940494a02c192d486b659cfe97a79312d32d25b092629ec842d69a98c0c5dcfe6e9f) (br 31 (k 8 19 0xbb5bc4852d5dace771773f1829089b32cb322c779facea718a658feb3a5c9fb5c2736340d7b62962808a8b04c51516098a832cccb53cdcbb85da031b2fe3e237695d55d26351426be4a51d59ede23a94a3f215755146ef68189aaec9f9f9674ff0e07fbd9dc27252a8a0262a7c4fa96cb9b88e9164151d4e5215d9dcbfab81e87713ab63fb36b320caba9ebf029b148232e02305623ca7d2e30435421d051d57e6e2371f57d6fb391d4bacc9b0c532e6eb3a7c1fcc1b3b0ebb3385eb349f314cb2429babf2915aaaa024693e8ec3482a6a40e3a4fa04aba3a22e5a9cb554e12e4fddd8769ca76fc90a1225c830864b9dd03cb81e476862ecff5707310cbb55d8752e4281d7c285762c52e0e6c54053e5389ad0cbe33cfdae93) (br 25 (k 8 19 0x772fc0bef607936a70bb9b99cd704b51d5da073712d4766ecb3397b2f4bb26ccb4797e26a8eb34d13044322c9bb2c9b2fd033b859e529ed55714051d24281a5b1f2026cd9788a833f53892decbda9d1d23b43ab845a063bb2ea1a833f59d576bddc9faaeb3a6ebf9764fc8327a80a3e41a9d6f4748fa4a2ea5dc863a96d5d6714e5997737bb95769dafbf24aa6a829aa6e2ed37176295af355044c5435d54d9e98b1d21a534c19ea3b29908bb304659b612202772ecbf8da075f11b40d26ad93518298967210c5529215058219c5b1dd673f53888b04a54c4484731dd273f6b94b46ece16660da46d2449496262c842f0a581ac7830339ae9326c598a65396e96db8e6486f6b1a067f0a70dcb619c8f65aee6e324bba9a9fcdc498ee59d9e9e9f) (br 79 (br 167 (k 6 11 0x405295f4a119640465ca62d906c5498c101708c2729906c5ad9035f4a13fa5c58d1b236979491b80d9cb1a065ed3f40d264fd76be94337) (k 8 19 0x5053508ecf5354c529222c0ae7770e645a979753829a2d4b6b94352ecf210908fe5311dae33c0c263514a5013bc6c94a3a968a0a6b515a5319084d92681ad49112698c877e0d4d2c735ed0349aa250ca4a8ac4499964183e2cc9b24cce278b320c9b40c8ec525b010774983abeaa22fcb890dec2a329505054852665c0c8ed8f060774986c545826296c23182529cc16c471e5822f4c94494a830b6cb083a5b6ebd8e6b1acd4e42498c8490996b1cb5773713735ca762848622a71229d2c5059e8416d25acb51b80898a0282a9c9735ede14c3716c2f2cc4713d31516294e659a9c7703740c8b49b5eb665c60a6c8b0ce4d5513ba037725a60cdd773f)) (k 8 16 0x1674dc2d8eea735c485319bade29e3e416af7b0b332e6e4b97e6b94e0f1662cceeab97e17c7353a6c5d9ae92a0248525425013490147daa2032d4dd1b4c455d3f399354b51e8dc849eaa2adc34aba969fa3686acf25a08bb3257f4044252159eaa6bafe80cdc47c9784b0e96a374f49652274bb314b50975e91b8699a92883404bb55e5a6ba34212689dd575d97e539aed58891f53d8755c5d4c5abace9bc8490b1ab7aa34b23ea7c0c9ec6e3b770a755cd792a9aa09259aa6e2ed291929ad049ba528d1819aa52b11755367a62a531d909054dd3514b298491d4042cca59aa87672fe3681d7c8f8bb4764284ade203419f88e9172152c4876f3f121dba3acdc7d4e5bd3966ca7b39254851d24227245b0f3d4063aa7ab892cf50127a80c750507f56ca790a075f0730dc5f9aa8253cfdaf8f)))))))))
(br 142 (k 7 18 0x4d5312e290a7aa0832d824e9530d4854e484d1d39210f77743889305ae9a921222c15a6cf331815264343129999352d333b390f4f1a2ae8c14c6433726680a52b3931438a6ccd019bc6c4f5410cb6089d44ccd35183436b90f03) (br 130 (k 6 12 0x4d53d27e9aa06a4925c0ad4a49014f4a55a8a554d743456a5895249527449334952732c79344b559a6351099cdd1b889964f51935e06c124e9aa6e49ea309) (k 8 18 0xd52f4345494fd199ec2450cb594c8463cc954561998b5cdc878d95d4f4c19884849d4257a5cd6c5c9b484aba90a949997a648cbc7b024de06a4b044e98290acc60aa33194921acc34a8a7a4cd1b526532524a849094cdaa809511035ce66c1424216526294f2186d3427b3f4c4b35a85c95a62ca421ece3bc6cc0cde42206a493fc0ad4a91274cd6b51808c9294b90b93d8c565ca74dd675186840ca71fe52ad9764349d5767a80a9436cfc6a97a7b84cd46ba669b93729c9894a36b2494a428da6ed135c9994e5daf66a46d212e64da9f514244866e52e533d628304a1a6a7a2cd65a8ccc167baacb515353d99a7f374d53118262c6c9ba7e9e842cdc8735d8a2149b5ad4b53c861a26aaca7b332cf4b26f0326b1b425aa27e86dd49ea535d26751266a49769aa7b2142429d92b1afeb3d2e4b11)))))))))
(k 0 0 0x0)))))
  · exact (br 116
(k 0 0 0x0)
(br 114
(br 113 (k 7 15 0x17f3d0cb39919494774393626694c652550f16495294b7024a515496ee4b4ad496da4bec6b911aa1a4a4dced1f27a469334b54515f9faa2a2cf56351d1f8ca4b1d0b115b9da957e8e892d052d465724649f6e9362a44798c9b1ec8713697aad9731) (br 143 (k 8 16 0x196bf949a232cbf123648f6af3349b27e3dadc48d72c38c94a4a4ad99661d054b464dd808d12c4c93754182d14808d633519415363d89b56c7b61d8c549a26ea3213a4657294a6c8b2527b5b85cafc7b3150161882a2cad9ad7b4a5924a456d3f4ce328aa52c965cc4316358b661916bfa583057294a628cafd36518b9b5af63d8465029ab0ca541452e325cb25960bd8c99258cfd15534c1196bdcc58a4653132dbb1d) (br 101 (k 8 15 0x1478eb16bfc64aba37250cd5cd6f52d4765d7f8c898b454b054045c9822f2aaa24c556c7b18a8ea5cc18ca7a26ab9a7ea3ab7199889aad4bf5044b91260c64aca825aa336d2828cb34a0ada9a98aa8cc602c32323e98a5c88ca52b9a284c91260c644fcc18cc45292e59a27e3d92f193063a28a8ec648ca83293067a3356da194a464a56eaf40c58ecfc99a6b5b3045bd33b9b1630d2dadcc6328a9152949894b1d6e919232b6ae686c9) (k 8 19 0x6a84bac662d105cd2d6b0113162982668e64e9a24797282c64dd14523e229c98220ab716e93324b10b95b9ab254f5a209d46d928aa6a62cc4bd495ba13135abe5291b2ab314d6b656f4626b5bcb8a926cc557f162b75754d335a6fe4f5534c6e6c30a54d51128a8daa899abe41d6c98dce82b714152d3f56e8a4951b4a59a9db5602044b0e66afe2d63139c5abe9a82c33f517177726cc36ae66334b930e46ab136afa677b13fbb8ab57e3ab1823e7eaf91d0ee66ab18cb75cdacb5a628b1862626e982d5ccd56458dd55ed65eec6af8c12dcc3a5d9c19280d158630ec25c86b16c832b91f5b8cafc0bf5b9ab256884149f64cc5256e89cae5313345c95a4c5a25fadc8f17e49ac666af6321aab54c4cd315193760343))))
(br 113
(br 107
(br 106 (br 95 (k 5 9 0xde8c8c68b5ad7b06f21d162d8c68fc2c6b06b2b90e1fcc73b) (br 130 (br 100 (k 3 5 0x9d28c27536b5a16b7) (k 5 19 0x1424ecdd3d49543bdb1649583adad6258b685adcad23c8b17b4ed3e1ec4b5b58b5ad0b5baf553)) (k 6 10 0x4851f1454ee7a92cb428c8b4853d1364f9477b4ed433713b3067a908b751c642dd254651f5d5462b4b928cb79089ba329b28ecec9))) (br 130 (k 8 16 0x25a8ea14a327536b5a16b713aa5137476aa8f8912867a089b6906612849ce5450d4d3d988909229f2cca126eaea763227b392152d4864abd1379096d6665a1b6724862a4c53a5454342c8d2dd7aad1362d8d6adad631cbf2dc9b8585fa6e9311e598e41e58123e76c5ab66f11f6b5eac426e6e9d8d3062b4aa2850e644924929546497a61968c92f4f229a9fcdd8147d69495220ad5b94a5ecdd1d0d71f8a8a116b5ba8c58946ad2ccc70b14d8d685b2612d10b1639924f94a16252c94893457a47d2550d662435b2256b42d6ed9) (k 8 15 0x276c12ccb912a51b245cafc4fda6afa8256c8b9b8c1469592fd216493b4fe3213baaa7eafafc9dcdcbdad6859319db4c4de8aaa93f92c667abd182989534df3e096932cc5fa3e9d9ac34d265f9665b27a5892a2ced32848d5d6767b13147ed6cda428b2629ba4b5b2764ee6292a328fc2d7b2d046af445952bf304b92928fb265a316a4b24bab16a4d045fab6b1a7f5f192afcdc4ed7f2d25a8d92ab427536b5a764f471344b94953114360a8aa5136bdae69da75a62746b16d3b5f949968c10d1a2acaba98292a76331d17a4fada5b8a52749f4da162ce51ae4c13465a203750955ad0b5b97b5904aa6d3b9ba036717b216485b1ac25b065452631a2c50e76a52869ec2cb75f84fced5f1664fa425f8d64d917374fda715)))
(br 132
(br 152 (k 6 10 0xd9344d31564fae4b39e965216a550c294b948906d35f83ad5642dd0b12dccaaa62c546c9568b725ac92ccd332d0a4e93215654b24d11264f94ac70ad5494a64afcb328ea9b4dbb05) (br 158 (k 6 10 0x6bebeb6b44c1222a089b1cd3b9b991504d18f8ad24d4790b744f9374b58226eab34da26cc54af84e52391166d1485ba172a5375a71d23a559665f9a62cc85adc5baaccb6891d5891d51db305) (k 8 18 0x1151a2aece5455b54d354dd17e6e8dd82905376731d4fc28edd41683210244b92057e63996509835556a3a68ca49da9a12b671e42e53b64a72bf05df1a51ae6aa96c84486aaa6ab459956d16a8b7196699266096e59d9c5d1ac2ad92790ad306aab0afe2a29a56adc4b52156b24b1364aaac2a694d32e8a96b460a0ad639b26a9a26595659c15592e4a0a9a88a5a56a72bf0c932cbf36945d0c85bb3728e59ca6a8a41afcb15642b4b12ad3b689965f8bf4edab0517edd9b85bcdcd3374d12c4c19c9394fe3a32e5aadaaf491555f9925366e5557517e51a42d5274a59685fcdd2d8a8b6cb63a27f49475214b42ddaa639974182890a3ab5a7e9cd0c659665c992499ab6d5ec9fa34504739fc2dbb1f)))
(br 142
(br 77
(k 8 19 0x294589565282363ca569ad4ad14ab31a696a32589566e93eb92dc2e4b316c97295bac70ab294154d3308b12aaa31888cadc8d2c4f3755a8b52953a274a5a88ad236a52d4d38a8dd16b5f2de724151f57d1996b4452966286af9a72f2aa9312f34e028fa925c974952025cc84b15a93a07d5892ab58c95a96b048a93a2e8d68289d232b53056251a4213a5891a34adc3f00c4b60c5bb06633071b2cf3b0de4fb2ca28b797ace8294690e947227579454a9a362dccb20cc69d896699264f8e77e4044cf7657c9e35d658359c92a3e514dda1a632f1194b56a202b54b6d2999694b68a48ac447f06bca2b05133a1ace98c871625a69a7485263211a25ca9280c545693a8cb050ec9)
(br 67
(br 157 (k 6 12 0x23423556519a25f9c4829fd6906897f434f60ab4d452d2c6a8aeab4a5a60c6427c962d956a38f6d3) (br 141 (k 4 8 0x375310c14064a90a6294d0d47) (k 8 19 0x414dd34c66f0e34c2fd0d512fc4e52dacb3f9723ddba9834cb9304bf432feee1bb43b3ade4c5454e5294b6c613dc5d0d9b5eebe50d3d4c52d4e63e1545f972c59fc8d34c4e9462a7053752d3f91a892c6609a65191a4e91d3927e5e2be20d6ec94b460c6666ab0b1274a1abead5f91f4b869abf65102ac992472be69ce55651a8e4fa2c0c7434589ca2ebe339829686cc155f5552da8855897431564c92ebbd4d47698a28da60a5abd41632cb)))
(br 92
(k 6 11 0xa1a9292a7b5f17e17f4357d6a2d4ff55242dd4b418c7b4b966324812955622cb12f57ed31224a96a27cb54eaa267589969831917e968a3558f6b7)
(br 82
(k 7 13 0xdd139515155760a27ee65155d306ab434b49fa8e99a4a3164b2d6459cd63a18bf9ed7c1224eafccb344b13660a47d494c5632d33b64a5b510c93064a68925aa85fd0e92304b116658b44dd9e8b12fd3d98b4ca190680a62344bf364c117e4a8c14192f635585f2d57b09631c6cb6364c14b4d312c699ccf6b7)
(br 57 (k 6 11 0x2b456946b11a64ba4c699ba9913ac918e47916cb8ee9f202929258dadc518a33790228cf6318a3499191ec930de3d926d318d6228d921dc8f4f898c6d6e91) (br 52 (k 7 15 0x15f04fa460a13b4546cc145539afd0cd3464b72865ba5a69a320c63fd0d7b166d3464b7c5882a33432333328669cfd475478e0bd5860ab9d0d7b4655134c8cadf665f09faeb0561d73a1af629305a888dd0d49406be405a617a4e9a3518c8b9d0d5117ad3464bf771925e93e1c4c12fc5c60a3c97e4a8da91558abbd8f63049f459434be3763068d0c98a935182905699436e8132915e9a3518ca5b3b) (br 47 (br 91 (k 6 10 0xd12fcc9304d1b1a8fa7a9146c4cd577b0bf0dec6b468fa455607f4889eab25e2c25f16bda365b16a4e9826cb8e7b) (k 7 19 0x9532c3f91a5aa3296a8cb9a7446a863fab45e93a5a9966c9a2a8a32609a611ad1224b51224eafcd9304d3498c134d5146742364c1be8bf364c117a4e96a245ba6c9824bac82f4e260d0c2f57e60c644a96665982d337902ab06ea45565a95a234ab51b246c9ba2d632466a299)) (br 157 (k 8 19 0x9fad260aea96c643460a555ba8cd0c414bf9eaaaa4a029885f99305556875109714c3392eb3bf82e25cb3238b33b8b12ccbd5fb4c38a5a4b4c18c8710ec95406a21dc4725cbf69814515754b4c18c868c14dd466862f4c90d182aab43a897f2fda60f169305754b632414c937519a1831e0a5fcf571a882989759dfc1711c599dcbf69864364de5f982698a31ef1e2ac9f28d9227d672ccd3a388c8c93e62c28d7a4f9bc5e89c39b58ba2f4a31ec812c71e27cd3a38d331c358ee9f28d922d13182a5aaa85e9a3514b4c18c919a183eaaa5f9677f50da6370bf388feb4a5a4b4c18c8bda889f2feb311c7717abf69904306321a30537519a1898a7abda88d12cc772fda64b0d1388a1d54fe4c53d17f556980de2eac2d19ec16a21925e9a345545758ca5a55) (br 37 (br 177 (k 6 13 0x2cc9f14347d3f8289ebaace59e5e3045b91a3fae2915faac639660cf3f4bc32522bf5593e6b1ec6393f1b) (k 7 19 0x232464d3368d30f92f4584fa2c736b17155e6c51b2d1b1250dd46cf553af84e9bc4f0d660932572347f1dc1a25a982ab48a3d1b0afaac995e93a649828b0bf82a4c45acc558eecb19265a7e862ad1b54da61566593f3f47c55997338c8419e44113cbf46d6f8b)) (k 7 14 0x1fd1912e59b4c5f8c18c8fe69aacbd9a65b0e269a32cb09f24e8697c6c2f4571b93e1a66f2dc8c9a637558118d32dc6d48aadbb66c762529ca628faaef617f47c6f6b1579b28f7b3d849d0d478d8569bc7b27d162f45708c9f0b7119254c51f4bd531848d48aacbd9567b286a3c6c4fa2cab63))))))))))
(br 152
(br 92 (k 6 12 0xdd554a928e27ca551cc96ed14aad44b52829d9331472fa679f05d2c6a699a7f8b2a269cecac96b63b58caaaabd88cb42965e4e9522fd6a51b5a58a5a1472dac8b52f64325) (br 77 (k 7 12 0x2453914ac927452ac4195955059232546588276daa0b264a9eab452a729696250469c1545175b69a6a0cb592b516290a5e12280ac45894a3aab458ad59627ca5598b12d5a229499638808ea4e94a56e54b108763d4c4890a3a9424e94a7744592dd) (br 67 (k 7 14 0x85265398290592af49d2b44eaba9684ec1541514649532d4f4a15e8c92149156962a513a2b49d4953948b444b4f24e8835484f9924e8c955963452a4698c63f8c754ce43688f2b9072148b7449475215ba52a8a9eaa2d9) (br 62 (k 7 15 0x16a64af4d92744e64ab29212c68a5ed6d2a6aa8ca22dd2b42ca58912a8ce4854957a5696a21525649a305155415395e9052c55a4e9b33d2ba2fca3aa9b2a885f962dda289d96ea89a6bf2c4a3968ad2c4b53449d3760a13ea3a76bd2b4b13667aa5) (br 57 (k 6 14 0x1950d4a3828eabd214d136492ad4ad1395e95a589b33d09f69992318fe85a32dd0a2c14a15e96a5895a0f251af4ad2c4b5969056885faf4b19e9b21fc63c2c41b4dbaa5) (br 52 (k 6 11 0x4e4274ad92b6551167485bb4517e4e5255e95a5a951649a3051394ecd15460b3d0a2cbcbf28e4a133454e44e54758cd15ed44ad828699a3052fc9da8e5a374bf5052d4ee7aa5) (k 8 16 0x2ca3ab74852742657e9093e55a5eb52b497c946395a5a99268c149e8d382a5e12f85d54b750cd35fa944e57aa693a272bd2754a569625a9a21664f9dc1f18553444b2a8a828bf5292caaa0a8895d514b14154a551664f9564588dba1968d92c82c2e4b77096a9a22223734dd419285d56a9cb7559aa925a682457e3baa6dd2c68a15669afe5a1ec5a951488efab1925896a106ab5e9a224c9722c7b2ada663d4e0b6329aa8939546aaa0a3217a64d460a9e8ae953554f50509f46d39859a72d13d3460a96d454b3b13a28d21568aa96abf4bc64c85ba2d5ad484a3a28ca96651af4ad2d46eb245ab460a28ebd274ad2a3059e82cccb92cbc5496aa8afca32ea51d1442cb7544d35f9472d099af5125696a4b4ad689bb0515551d3b6ea02569a26ccf54a5f)))))))
(br 92
(br 172 (k 6 11 0x28ac0a42ae94a28260a953b251066493e465554f51f2ab255ecb4294bdaa8bd275228093e405491c490c95931528e808a36486092e64cb5564fad4303254453a32485969254b552244859096add) (br 177 (k 6 12 0x94a326ea4a9688dc54dd465254b676bf2228ca5a92a54af8ee5fa76b991b294d12ad3b4a66e28b154a6861ab4580cbca2aa296ac51f) (br 182 (k 7 15 0x11b64d7b56c294bd1f6aa359672552494ace90d0d194f45aa2ab3a7a94a43011464396294a029ed1c8ca02928a34bd67aa9435576e454ddd0843afc9b25cb32ac55a7c4f8af1625e33b235527d0151caea4ced1f) (k 8 17 0x149a1a5e9bb4c9d2a72d46c18cb7649374f8a1dad7b46d0baa8b5236d5808d54f68ead9cca1a3234d514b55b46eaa50ee2236d52949d8093d4068e8712d10680992851464aa7a912a5aa4e93f4b49d5a93d274c98a9216ea6c90acaae89f51e7a5293a5696a5455b42c64d0d494f62a445556e869a95113264a1a6859678c9b53396cec9e9ba90a3234d19968dd50434d3f4b67aa48b58ca875512d444a5aa9d49e96290a7c16f2f92a86c92babe8d52967a4ec068a8fe2c244a946921ae94a5a93a4dd195e92192863c657952525969256e95d274bd46440c9490b7469aa259e3292cb6778115b525378aa2290a325764a6e88cb1eb5b544bdab7d294b526e52a928cd749d26e8caf49fa3725162909678cb768b77))))
(br 82 (br 143 (k 0 0 0x0) (br 172 (k 7 15 0x1926eafaaa95ba0a5b2512d92d24548a16e9626ccf492b1a9e9bb01376a19258d943ad95737064a72aae85a356e4a6856d695435466e5554717a589b29f9ea02097639663255621c952c4b369c953d4071650d6da4864c944564b5556d49baa673b) (br 177 (k 6 13 0x14128a6ecbc22a96afe8a82895175052c5a24e52d445ba4b55b3728244482aa269a233b9ba5b494a442e5e5f8aa9b45997959686d1ab77552677252aa928274976aafd15a292f445bb01) (k 8 19 0x9bb4d0b50c2875f5ed4759e360c6cbb597b46ccb3d91685ab67315b9297155686376022173d49485a3743d9a1c4190120c75689254048ad0ca1648b32d5aa9b09b9b8aa8fb25406162e24fcf549406a222a6ea5b370fa59c95a6415411713757e51962a0a0b2517e80ace5fe0b374bd3da1cec9492d2673b9e92f4f5334a52da48b14f52f18e5993d5592e27ef62c53d69cee4a13f4693a6ea7b4580e2c4e52faaaf26ea92545499d8a4c5529a19555fd3917baa93e9ccee4a11b45274dd80e044dcd5aa9433553956939445ba4ce929484693b4528a88b76024fd1b16556e862035585cee4b77272948b52f52d375059b983273751b32f92892a6e96dc54726f399e9414fd1517f254f5298084f95a9c8a0d0c7d64c94928da51c9f2bcdd4915aa3cf45897e64c06776d)))) (k 7 14 0x9d4cd2159b74a945455962ad28e2b2ab68ad427c87a3a22d51568a9a61ad435555b22a6eaab0124319c59464542b6aa35c94829bb19ba84e8bab5284a32c4ada491999b24928ab8a8ab569aac1090a869bb24c63d90e4993ec7)))))))
(k 0 0 0x0))))
  · exact (k 0 0 0x0)
  · exact (br 113
(br 94
(br 142 (k 7 11 0x4b4608b1584c146aa75f23e2e4bf9e93386d445f95524cc94696a57dba4bcbf2c446a4ca330e6f430f62da3620d76b7192a9a669d9ba9ea8696c9c60aa25d9962a33f4c4c14de7632d3b9994d4c5893065b19) (br 107 (k 8 18 0x93cc441cf498972ada6e09a9ba92a12e4839ea33650b196aeab2a149688b6497ea5151176a942d199688ccf64299a735512d4e6aa2629bcb519b290b4d2628c84d17c835fd494dd3125a99ae5199ed142b4a52a57e13a8b4ec5b1ac736492d514bd8e7274689327d072512f21d92a0ab28ca464b56b4fd235fc3443a5eb58d6998ad296a22948b5ac61cecbba18bf4bc6b4864e2fca4a86171522a262711f44891eada8951515154692f1632d36496d749cd454524b21456164863305) (br 97 (k 7 12 0x3742d65a9291949cad6ec846511996a42aaaea465215d64a7917f555394dd425cd5f535334dd196e9272b449cba3ca2d3313a7b1ac8ca22bb41cf45096ab12621f4a50f28a922ada8962374aa5088328493295522ed218ca1705) (br 92 (k 7 12 0x98cfd2710b1d48594745aac840eb59aab0a534a9a2898d153a52890b248d2c50b2d12f2c53d96a7e2fcb18d8c990c94968a14ce42dd0d6659554391bcf9553270250cb7c58a1aa28b32d1bbba165450b9da4f15) (br 82 (k 7 15 0x25e88cc4a32fcc291126aa24ce628725ea2a2a8de7ca29312a60a979315fe2c4794221c3717c735f94697e045daa2a195228a5b5ccbf85ddc45aa24445fa0b31969779f8bf5dd058ddb4a290e5191b5fd8c9991e98931a8955a18892fd525bd645fa3e9ba7ad287d1763fab4892a6a25091546e8616ca30911d4c9498753d946bf85cec45a7a17d0e9789c922932627b5f856afd4727) (k 8 18 0x27a790e6c999c8b0b72a47f9296b3920aa6a1b5128e5d89d9cd142ed3b829554e67a58dbb334a417e3592f16bb8a354ec6465735767692cfc43ac69d8964375688c6c49515216b2236831d4c91066eaee8a23cbf988868eb45112852d4388c9448b32524b152b4569423ab7522214488ca3a993450915496e5696325454b5208389528f2becd8b6569077f14256afc478d66e8dd2d5155091b4188556a44964645fc8ca0a333d1931521ab2a472d1425b96a56b74aa28e5f91651a45633242451651ab428cf635916832f8c92ed391946e8dd48e1aa19d441912852d51534858a3cbf2a23c91660a44e61d49c9934519256c94b5454fb27))))))
(br 90
(k 8 17 0xc9132dd09bced6317e864693b2eccb4b63223e7d2ed6e4ec5b32cbb39c74324b12852296c9c23a6e8f898a3a93b74c93c91e23b0d2850115285a4edd5f8968b749e3ad1305622cca13260aa50ba49d1d4c75e475319b9318f8dd325252a72d2369993196c746eabe4186491e5f270a4c94ddaca6f3b3c88ea4f5f15f5b96d3725cd60752364a99a628aa4e8eb24dd27c999084963a4fa02a523ab98914651f4de7606b6d24662c92660a9b23aa6a8a242448d731525835d51996a2a868929f50d242ad4060a25d624b4a10ad49d4592a5a8ec84b1435824c561204a140442d273a91294a03216eb0cd7a6e8f945234c926496c75274c6424dd1f125475864693f21ac89f176618de4fc849e25c50a4a9f49cc3358731ac9720d7eb9)
(br 110
(br 95
(k 6 13 0xad49d1d1d4b90895da3a277279c87f32c8d42c3790eaec9d2219691a2a5a11243aed015493aa5172488ad1d4914b909495275484bced0b46c16d0ebb52b241fc246130b4b484a3a8d52a3293)
(br 130 (k 7 14 0x2a4bb2cd3905248f2f4ed234f45b95265a7737a2a9451536b6a4226691d15394856e85a32c31499f95f4f4b79c939bab5690cc46c95a9ca431d1b265a762ae65a775370595184b798937aa95f5b50ba49374e51d9e8a9294c31530b2de3f09) (br 144 (k 6 12 0x13eb93645ca848484da7b312e5094faa46c90a4c51daaa4aad24cb30834cd7293a128eadc26c9f5c95524e85515375088ea153723f554955ac3) (br 151 (k 5 9 0x9b3248eadcb1b269f20c988b79392d445728eebc4ed1d96a733721c8ea629da731f) (br 67 (k 8 16 0xa913ab1b64aba62938a5152b949d3baca3b2d13a4f65b450a55d936bd9969d9434b52332e7b3923aa4a3e277871fd5b5167b0904454b594765a555254f672286298d23fcf45584eb4939ab22d639692d49efe4252de39435ff5e42527cb9091972d8fe7cb19162e4a4a951d9684b47f56e7aa50fe55196122952524aaacf673911524f612a288527aad675894465a11d528eb599ce0c9da724c6b2489396192d4ee3aaba8a215251d4a529a50cf64e23aa5514754344ed0bc3a8a3fab73d84dd51b) (br 53 (k 5 9 0x15a599d4a91b28e9528524f250934d89b9997665943b5896d7d7349e1625c9f4de773d) (br 60 (br 186 (k 6 11 0x24e4c51f52a3b2d24496b64a914a92ce486c244b5394da4e4893161ada49e768e832e1c7f56e133d) (k 8 19 0x26c4b51d4f54a84aab6d2226521357272912129ca668ea4e1b296a128ea4ea515493a16469d4549b285ac93cac959618c3234c9264a993a3a55522848cc52a4a9fa364c52728693d66725489b58d271f53b262939312858120511aca52c34765a4b53f25b3d6c9651328ea946584eec9ca4ebbada9da3a8489b931b5b0a8ea9454a5b5525a8eb0aaa954ae9b28ea1525aceb44b6b214b8766555494858e72d58d571f49198a768e87f4664e23a9ea94b8d54349546584a379f14a4b4ea2b4a9b28a94293992892aab392a45b54a93cb42bf871fd5b5285356eab099ee444b51d2768ea4f3d5291d2a52d2a89118501444ca25b594750a2b70927359476ab83)) (k 5 11 0x61a4f2d15a4ca224b6aabaaca4fd273a8a51c52d444cb092128ea4f391096c53950a0345))))))))
(br 130 (k 8 15 0x9f2dc930a535d0b4546c8d8fa499e435d5a5896e8e84c56e6ba14ad4754b2d0d7569264f9768596f15097569624893d5b83687a48ab4b72cd4b09054a848f6184d4d9ae8e84cea2a2c650d2af01186989ae84a853a1529d3a8712dca92fcfa2028fa6ea4d656d11f4dd373b35eab92d486db3116d96a728aa42d70b6cb5574ee624ee6e5b5234dc838fc24a4a5ab6abe5bc755a46d6b4ec8b5b4bb10147898a72c3509a2215094555a24ca35fc2c42861404a1619769b0faaaa4a86a02a952b244b5399ea6e4944de363591685a74a5618a59d87f2352125aa2a428aa1b0b6b85897e4ea1a8d176b78e85bcf54934612d9) (br 134 (k 7 18 0x5292f2d0f32316f191ae8e94955c934452d0d44517e6b987154953a4bd3d11515554da2a4bf30cea3e82d92e9b1f4bb30c28e165dafd4a282496632d22aaa94aa147484a3b1f56b242968a4652393a128e91d504a0a3ea14665e24f3d474f24748d850c9e1665a94ad5fb042dca32b47d6492e244d74751a4293d1e646264871ec8e9968d24d7ed9) (br 86 (br 142 (k 6 10 0x1fc9b2dc8f93d4953749e7642521aa8b5a36d9afb242de6e5b51b4569298a4f2d26e929554de86324993fa4ebf) (br 138 (k 7 14 0x40cb49948cbf0aa4e97228501529212a250a42552746d6b9254064e4dc38b22a8cf612c924e4f4bf848a0a42c9295aed9042b252d9ea6e9190628d2e4252d20c51a5eea3252720e5ed114a27a8fcb52325c9da4e84b250e42465a957e17ea597a42c1042aa221d8280cf59290972c3) (k 8 19 0x424d730c5d5216157d2eaa5b69212fd7212e51a95b22c5a3310a5849ae618a59886a17f313293142d2426e626b8a584986546773713b49d490854d9214fdae5ce1c49d49ac8b1ba8b990946978b919dcc529ae5c9bc55d414be5a6cd7d923246d9b846e5aa4a3e6cb25061469b146908ff312e52e2c5574e53f91828d92d71aec1234912e460972a55fc9464a6e9ca7e5064e215250b12dd21429528d2fc8310a92885125231b49752b44235512dd2752a4ad908b4249b35d3b2766bd452752b0450972c326291a72173575fd2f4e484e157552875aa93149d23429272eb3b92b265b3d))) (k 8 18 0x3445b3040b68d93c8728d1e30d126881fc87abb32854457225a415d59b5255f4db244f59341193372b21aec9366ea4e67a3cc8c438f25196247a5c2752688a3e1f65a35c910b68f9c50160972bf11f92a9247d7280864d0d6d2dc832366e07d6491a41b642e491a490646a156532ebe212c9aa96d5545b66f494c65a4b4608cb5ca957e51460a15258cc74425764f5865b8c92dd414b49f09f64a5ab291291a1c21d9296a6e4f1924390650cbc2249f64932a3142bf5c88fa7a5064a80afcc3101445925092d32450cde5e1427f25d7e324bf51ae54a4b4c906ba72a12ce7aaaa025d065cf49d50a037526e4c90664cbc49c8e9f48fa6ea14054a2957259afd21608469933d4bca36c8c925ca112e27a8742d1b64a95750bb2dd9241cbda315)))))))
(k 0 0 0x0))
  · exact (br 118
(br 113
(k 8 14 0xbb2ccd3204569ba993547b0d35aa4c4acbb2d65a99a9255c874f49ea1a6e91280afca3a2a945aa4a4e545978b72ecb390a7a5190e5f91b52cc44da564589b2957656849906a51f57e51c9c4cd2d4565e9392a12e4acb45da74b52b4acac69397656c557e5192d9eae45a946969768c95a27cb913ebb2dd922b4b96e966455215f84894a5fad4c921da71d17e9089f2dd92242bf26cb72cc9132cbb5683d9026496ebf21d216089e95abf196489923aa1c9527cb35c94709)
(br 114
(k 6 12 0x12b4ed2948450a42558c15da1695b24b48a34ccc998a4a90a532d1339894690923054449997685c642f499464c91292f65a8aa32b95599b23)
(br 132
(br 141 (k 7 12 0xb39792a9099aa113d5e82554aad5d96627a5d13c876092166b4c4f57a60a422546b8d659cf465983219b9212e6beab1825c99b5504ada5215152b4b89b4bccd4f5559894527b35554cd60b249c85c966911c5814c46cc44c19e8b1aa641aec5db4cb39786caec91276a6a8ac934ca2b0642dd) (br 133 (k 7 13 0x2e46b97a5cd253d4c46596e5d94a2849b5cc892b53d6099b0517256a0248d545d95a26b2f4f572146b966c64a9a5e4beb6b489ca7a66d4cb0ac695d0e6228b2f414cd60b2441521559535b94a32497b65762e7214152f21d824152f5e972dd) (br 149 (k 7 14 0x57e5e4a97f631ec5652f6c8fec6a8b532bf430bb2e52a60864d650e3243c9af5350e7a56c23576ada3b632beaad0d7eab17e2445b1fd769b09894a3daec9b5f9aea33342ca97d6cb2dbd8310ee62ad37a9946a1b2c1229f2ecab5e8bb569966492f21d822849b5f99ad3) (br 105 (br 169 (k 6 19 0x409229356942cb16c831ec9b27c5e866ab2bc328ee9e95abb20a9ea5eb317659b74988ab4bb244f4ba2b48982b042855e4f94a5e93b32d66cd) (k 7 13 0x2cc2b90e2fd26cb1261bc9f62d0dcdaec208ca4495a5edab9eaacc58bfb177b2ab4351ca3d5ec210eabb78a4c14dd2f77d5bd574b555a28bdc752f0bf1fc775db57775be6f3b08aa4d9625ebbcdd6f49e777305faec6b49b36558498c7375bc2feeeb2a3a9790f452ae7763)) (k 7 14 0x5848d4f66e96a32d925e9088f1dc9b4f4ad0cc5b82b045d4af474476e9822db241fcb7978b323e42484df9b09e5c92a198d6ab1313648e996c618f06498f6284d959afc4f6aeb791dc996635d5517abf2ac34aca634d749e5f050bb989828eb268619249e76935bd97b99654bc4153734aca4dd5f97d0eb64ec5da725698266c14989824bb24aacb6a6cb)))))
(br 130 (k 8 18 0xad35d232fc5fb34dd1124ce624b85784f2456a5ecc55b19a973761617390c2d562849b24490a16dd5d84daf6b1a77310c68925da612d49d3eab4ee46c915e48936859559d99a4e49927296cf4318f247a241dd0d4cad244e14bf9882be72abcc4872629112326e729dd14a514b15b08cd1ba5091331ac84e61aac8e250cc6a217b3134d2d21c9124669c9ccd64859a4623d1238cc452ab44cd5e4da4edd1a685c9642c124234d224dd9a6b8c9244cd35e7234d334364f1915e30616488b36b90b6695a2864dae659cec60992989ae66c2c4ecd75599aa2b4e4232c1329b29676c10cb2cd825fcc45d90ec908d565395cd192de7665a16cd999af5b55718264cec6499651ccc60a62d393c041369390e52b0501698af4ed275ccbd35d5b658d724cbf1825fa3ed328e4711) (br 128 (k 8 18 0x475974320c9b2acbb4ec535313059695977330b96593358d43578ab25e771b2665dc9c9d93d4ed2b8d860a6d2b32e6693dccac9826682ccc14c666cb1973b2ec9cc2c4d93d9894a609671b49d6a2229aad48d9dd7349d4211b9e92a51aea93ad55755272b9a420a524cc9aab2ca35ce66306a9b2ebe18256ebf3359a56bf0cd9da56af8d52fc5fb34af2b33b16ad79c8cd1ac872fe8a2fc5fb047b4c64e584495566acec305566693b49dab73286c3aeab9b2eafc6e42d32565c8cd19b3b35acb94b7344636176b7ced5b1599d8cd35ecb1b9091d2856324d2b2574947e67372c6699ae958cd8f6334bf9d97665acc9d9775b998d3354c921c91334d790a4f19) (k 8 17 0x24ca55f9395551997a7abb176a31828aa4e304c94653199ab64dd55266c9a9b2c4c54d25e72a292760a32d3067d7e51e7aab34e4e99c8c9ba466e8cb2f4af285924c57322498cdcdd48db216398cbd8360c6c4f52f9896930498983439c9313066616d24663432bf5b3049760c254d598a9333908a1a4a86da55b306e61721474535d1d5d52fa4b6492a929ece45c96e5d89b5a99a60895b4ab0a4b592f592364cd51812ab5516a64bae417ab5516a6c912e9dcce7b312b68fa7a4ccc132663219684bd33ac92ad92669ea5f3103ca94d75d9226a8bb2acad64983216e864933456b24b67a97cc435cd55a91a5589ea5e99cc59339aa8dd2b251a9b6119a6ba84814c44b9ba98ccca6a6299d44579aa9899b21163b49464869a9893199ce6330b25e4dd454c67a6e8d75cd2758da6518515319ec6e4711))))))
(br 114
(br 113 (k 8 16 0x4053d27a80996b2d0c2649f8c9433892b1ac9f3f8d9cad1f5b8a147ec6b91ba499629b25a56946828b7648b124c5ca957e5d9362949365cc40635f93e5d946a52e68614a5c8a52e686bf27cfe47d434684b4de6a9babb3047b2c49f4dcec27b5157d195f92b4f446ced9265936325831d025a763d8c6bf3f8ee419164790e48d2d4751921d26294bbabe4ed4a5cd15215d85b9aa52a76c12c49337537272c28fa029ca220c6bf3248f9764715533a191f65d6712f430f64bd7cfe2ed6e25a9dafcc993a32c3) (br 101 (k 8 18 0x10da0b05294845c95e8ea8b190a1abe9a969b69414ed53aca944cd1b50d4b2708da1abc4da86cd8089ca2268d148dd6460a2268c9d1d8684d8e3334d4a9a8297d0e622753354c2767640521a2d0e3e19a8e95f3328e33050afa3644a94ad0e2b914b115f838a4e9ac048092b214453142c295111349360c360a968bfd1d5f2624e95a5f946264975cd0c609724bdcc569465cd6c569830b8cb0c50cc62aa6a15e48d0dba46861a53331294c6672708dcc5293191a93a8b431728e9a293a530b869432e5274c498c752913598a3a93c565617298ac3731438b1826e89198d0c8edac61889304dd4c6675b28246a5e3763b2b186488975ca3a6ec2e32c91214b54a94a3a1122f8f6609bb330ab23ca399d6c6198266a4e6ed0e3224e8e9bb1945656284a31438ca3685ae511928b91868ec663ebd) (br 143 (k 6 10 0x464958d52f4b79da628e972bb0931bd112de769b2668c889445394a5190b74d676c5a33015fa1a22c11635adc7f50d7f3b2ed72c3) (br 97 (k 5 13 0x17224e5baa29ab173b24e9d926afc6e024364aa1a462f4ad2e54340632bf) (k 8 19 0x60d6b2c70b1ec85aaca34cd3b2ec4b485a4ec90ab2ed2364983195c8418d6bb2528c850b24af41aac85a325da6dba2326aa6c4ce5b1b136bb688d13751980cac508c649a0a1194db354585946918c9354529726ad9576023aed2b42dba9b9d97b430a11ba8086e932c6a3cec86cb5115b85bc05434360a4b5115ad3b1edaa27b73514b9a8b5b51c5e95e54539406e72b24c41b46bfab69e9519596349c8d24d2b80d4c272b9325115fe1aada7a2631180a6a2629ca5264c345ec650195ccc80a629290195ced563b85ca53314952b2625c95e95c664624a2e6332326d464050d4649592696a364c55b4ae76c915e4da0286a3ad544576bf)))))
(br 113
(br 142
(br 157
(br 140 (k 6 13 0xa38a6ad52551d554167f690aaad5319fac3752ea41583675754be7f51192a39af9fd145ad614bea2a2a8f3316a535b14a93ac4a5eba94d1e5bb2d) (br 147 (k 5 10 0x494b9cf49eebd2b62d671f45f8fa51d66d78bf2cc5721e8695b4c4ae929fa9a4f53fb9b752d) (br 105 (k 7 12 0xfa98a4c7f25c294b65eacc486624867a4fd634e545929dc989264957abf2aa5455598951515219e95d5153992ebc928776899f173215eee6485396e8c951cbd96a5fc54bda8f09aad0c4be5aae91ba2a2a848b92f57e9e8b52f4dd90cdc5f8b7cf5752fe2a5be5b2b) (k 8 14 0xd9455214b4518bd93e51b256a3252d3757259831b249f5d90537484cdd2d68837b247b24c9fc48bb60a6c90a7230cbca128aa8e9eb244860258a4a9eb6490a72dd28ad1828aeb0709082c6cbdbcad623761c1acb450d162585a2aba849635ad5da4c544c6bab0c866e2f260860afd05a4c54414bfc1af28aa7b45105376f6a2c26ab431739ea929597763d7b4f4baa5eb1b079b1758aa7f8727b731825696a97aa84251a4251b3fd557e30d6f16d51687871bc619b297286aaa7a98afc9895d5956da1ebc4fd332d5a25f9866cc7c61c9538895468b12d4b34ddce0a5ccb5cae5b51))))
(br 141 (br 101 (k 6 14 0x6cc2fd0e4c91e4b048ac455529a190aa546aa2932ee4dd164794354526630a1a7e97a8eb1264a5499764192ed30be9b8ce184b91628d31e99294de2d4d34dcc12949bab5269b0e2c3) (br 150 (k 6 8 0x15148434e6ed12a36d374a3a66a29895b4b7abe4db4e6f5517ec18b536545ac96d34ddb26cc39bd243c90e90a6731) (k 8 19 0x1371a3671a75915a295ba5c90e64afc69c145b9822c5272d57e32527618305363ead4b72fda614a5bb4cc36e893ac4929a705688dd34f1e2fd0530c9f2dcb1344ddc0a4c609ba16e49afcc34dc58b4cd1414a2a7284b76923449d1495f9a6c1c09dc699ba13ec930c61cdc58b4d05376928528a49a124289ba4c69215822c48548573650f617ea5234991829d1ed6e2fd0e458b74991e3257615c5b9ed66093b3a6e47b253e254830f6b313e4196e5f87b599f45fa94b921ca1a8e5ae578b0b39bddda634d5f1a258b764e1fd5149d86bd15a27cb129573648c95a8d130cb320cbf2366e26ea1aa29cd2497c342d4b39b976d1286a6a92a3ad3258296517e4dd2582a5f491274d16243a5e5f92690d15bad9))) (br 149 (k 8 15 0xbd47ca1b2c6ea6ed90c934e7a9993d9b85a5a73d2aa69d64bfa48a4b24bf34e87152becd92e6c8cb36592292c92fca493d526d2d30d39eb025aa92b2d7e2b5119232d49aaa6e1ba9baf4cb36667451ba32da628669b2d92524cb9bc246e8d3286a2acf193757a27aacd7d833756350e92494dd50db3270b728cc9b1ab299a6e5e569596be645b5134954dccb376ce2b2b38c8d26a22e74a166b1cba3435d465f9fc4f9af191625197e2c4bf61ca3b3adca4aaa9b99fa3db42d5623597ed3b58989824aaa367645591465e8a35b8954fdaf1257d3335d635ac32cd349da298d1c8c96e93d16eb2d) (br 153 (k 7 16 0x41a8ebd3645e9aeb71ae519663f1374f9066b9664b95c16e59c7cbd689826c986939ec27d6ea191e5992e2b89749cf78b056a0d6e364834f9373d92c5b28e404de5dd3f6bd0627aa1af4a1b652dafaec1bb190a5b5cde5a304d78fa6c4b44b91e438f75f4688f12c8730e8623c8725ca38c8c923481264a512eaf9ed36cb) (br 181 (k 8 16 0xb2a02a4a633f51c3465ad5aaa1dc8559a624b545425153073a4c70223359416ca4553922d7a6ccdc525014c67ea3e2c2ed6ebdaa24d8c14b5518cc7c4e4bf514a2a73599b8b49b32d515395d68f972ca5d57b60901596ba06b5a97f3715fc1a7ac934cd5a7ab29b305252b2a7add9c8c934d792d57b4e555a88dd4a53d196a4acabccfe8a27a9fa72c91b268c149eb4c32e0ab3a5f378a95158c64a8c7f20a6e93fa4acb4536469dee1230425cde9fb5649b16414ddd9848ac4ad2e4bb25f3e4cb2d811ba5ca6e28d965daf49bb664343) (br 185 (k 7 12 0x6359f5a41b66cc33649fabe9ba4f7b3366b0d134f363d93ebd860a5ed32dd269b13e6988547ef6e1b3e13e93909b216a9360d21064b4cd749d265ca3f7b2f690e6d363053734d8118269ce55d54497a729b9a661c544867a28e73091b7c5986bd8c35464251cfd9743) (k 8 18 0x968ee428f68fd8d8312d5163269a4e6c8851dd1f13f51da6934d86324d6567d1f3652116549a3e90a6c8fa426c92c499a64d9aca4a3e5ba1e2c3b93f51f2eb3a3e23e3649fc192c0c13b9ae5b11c6f2fe92324bf6ca3e632be2db0e862ce5fd1d2f28f1f29212cee4857a6c9398f8d947cc661d0c49cd930cbd5968783cd967e5aec294b526cd328e7259e4227b0534d3759e2a4dd5f4679629b215755126e69b17394249cd7f56253455752145726093c5e0cc32aaafb9651dde7ecb26e4dd7ac79b28f8c325cd947c6e858b74b5318e2828c325ca39b882a6e9369a32cb1260c66f62c9ba4d964663e9b11f60565364c66188f98cde69aee877b)))))))
(br 132
(br 106 (k 8 17 0x26cad304309826cacc13abb444b76e93e2dc9f4b91b2ed3b649a64ad494351f4a8bb34c4eadcb335d9c61a82649a62ccc34a9e450c7d25b314354a2958223ea5245724352a2248f1762c9166ca54c125d6647c6910298cb498b655a47c7d25448ab49687e6c8bb314eafc5b9721ec1ed2a8d2dd7e1732b323311b30d64a8c2b51591a7ea0a72518d12cc992b6622ecd113ab730cb38fc142b499989a33763f21) (br 130 (k 7 14 0xb7063a196e46d2185b0c5f976cb34c529314f52d2873748d1b5b92a6589f5db444f50a1c51a5285dcf4a32355ab128aa8a9a9fa429c8659a65f9765b92c4e9dc5693aa39897332d2d4ee6e25a9dcc5379eb245448d2362dade6e28f3b8f8a1d255191a4296a7ad9) (br 134 (k 7 13 0x32cbb30cb71a65baea12a65cad5b9e84991ba4a94a12cca4adccb5fb04284adb6a5bcb4cb64ab428b2b4c592564bf9192796b6432d5a5d8c12ccbb2dccb5b65a69a46d10a521d762365da1d6e2556612240a957edd) (br 138 (k 7 18 0x2842848152afc529664ca5449d7e4b93665986ad12d34e7a11b50d119592d2757656a94568f6b75f946b925a9b9599197ed90a1ab6aa50d7217ec2946c8ae42fd914a95b559b8444715293e50946951b4519d485234b710a52ae495a729d12d4dd82d0a82a8ab67ac926e4996e51496a4e5d96f3d2aab9abf4327a5bcdd9269a46d1) (k 8 19 0x1ac9f30cbb56d232aabaa3425d96324b94f9ae262c961c2c9b0d12e52a324d1aadb49c9754e67a4ae9298c9c528b94850ab725aaa9395154d256adabe9dd554928b4347c95a3f59159428aa4c52d52eb452aaab6aca96e44a1a3f830a55b8a530cb723c9f5ddd50e0b7ba865b296926e4f2ae87528969ad372fa9b9768b2b2ae1b8daad86998659993573f922245753449bd86d24c561a2d543a9555d5112627913c5ba1d4aa2e34aaaaea1ae650ed6a2ce67a42d2728634e7a8faec4892e6c936689965dab45daceb34a84092b4dd3d69838a46864f64ea527449d2d52aaaad27aa2a3452a4c55ccb50d4a93b245687f20cad16c7b52add7e24ec323493172c698693936659765fa629bb2426eaaa2ade42dd)))))
(br 107
(br 130 (k 7 16 0x2ccc31394b52150adc45492c8c5b1aef623ecda8f235d8455223ca74991223fa3245a86d62438b1777b1776b16e86515151432d2d321ad84eadc9522cc323c9f85af49ca4250a5a2b3154e52d4857aad09323ed6a1976ada16b10ad4d91615ab722c5195a9b1feb622c9ba19154b54785a46c921648d0b9690a2548d2f50b8a90b48e42d905ecde8a26d4d5acb5dcd5134d2342e5a4dd2d47e2ad1) (br 106 (k 7 16 0x909829b1368b4acaf93d4bc8e26cbd2b4951b4c12d85d25487378a34ccf22850b41a432d10b9ea5e2e54690c6445a162742ea842d89635a56a321d215b9864b5212855a2749560b24958955d92b324d6122bbcf5333ca43232425ad2b12290a2d42116915685e9b43716e911fd3a1acbb1ed46bf) (br 134 (k 6 13 0x13a968fab9a22b72fc2453e6197e5d96e2449f59932bd17e2f592ad25e4a9a66493626c7921c995b9195995a5fb042650e9e946d10b730ca3648b730cbb91966116c94b5735acb748d7ed9) (br 138 (k 7 14 0xc30ba438d65197e3cadc4f9465b9363a84093eb742b245c97e59976609b28d1726098610f95133a4ae75932a550de4d85b6d10a45a42b964ab442e868f91f2865a9b84ae86a8d64a1aa2bbcf54520d27486462dc9327485a7da6159958d685a7cb764893a8ab1cac6b096499868b11f509ed7ebd) (k 8 16 0x106a13449c93996d9496a7e90aea8510b9c84e8c2609fc5b1a2d94ce5a4f53790832ce52db2a5442d319098299a72ac836da4609fcbaccd2196d549ca7e99890d95751835526e9596d342fc8744495b3955ac949baa429798b16cbb16b51d6796a4f2b4ccb69734326e6497549e5b5b0a196a330b9ed14aa8ea4284dd2aaa9754bd0b2d6489b92726d3764cb69a0fe9396f2d5f8608b9429b32d46ab42757e1fd0b20d86275765c96e14736656ada172d4853f4f86ccb539485662724997ac9505554fc5fc848fcdc28e565fcb5232d23f94648a355b25)))))
(br 97
(br 147 (k 8 18 0xec6b058b24dd85a3c64a4cb70dd4b6175b22a9e8a1264ad1dd0e325192d56242e42324b5b991c5cd5b1dc2e1b87e278ae4396e1dc4f15cc9178295628f15c4f1ac7f19287238376b225a8e8f102a3a1c3badc675f0ad43926284ad2cd6e374fe5b22a274b72b499438abae68f21c868fe77272a0a5b674a90d4949cb75412b695cb5199e8dd505194ce42830a1c85196ea5a8a83f8ee95868c6aed435c5472f7399ec8ca1ac65453f4b45e9ba142471dd7290a2eb611c873d8d658d7d48d47262376035b2b7af247a321a515bab4a5b671bb438d81ba3c258d67f1ec8b2dc87115af967b4a3258d6796d5c529dc5094a3f9589ea4a8ad2445525465222f4c93f96b7510e3f9b676bf) (br 140 (k 7 14 0xca8392ded33f26698d745a9726aa1b512b2c109d6a9725a97a6eab2588dd9ea0a32a5ca7ac913d2de4698a4b5517e9ba776351e7f450431fd334e8c13c89dcf4bd428d58f962254b1154491845e962796ea1a13e5d99295176b12fd6b2d25a324b96e8dd828a6d5d654b450cec50933316a9471328327d8d2ed7b21) (br 133 (k 7 11 0xb14bcb415b2d59d2a2b3555064258ad49692d1dcb94aace10a98cb67a2b642173254f4ad58b249d89ea9b2b2829ed5c25e573b96895a76afcb68a2c68325d5f9f896ac495277218db749c92192a7a96a6210e4fdcc5b1ba5a9629ea5e7657daf61c5b25c98a43439fa3f05) (br 91 (br 172 (k 5 8 0x9d1b2b5112a52b4b112320d7613ebb1eeb62af2d5149bcce56dd15a6eae4c1) (br 177 (k 6 12 0x214ad09612f2b1daf646d2dada7e374f635afc172888ef1b0ac809ec6b2edba56ac425b955a6365d8d705) (k 8 19 0x24cd9236959dc5da573d23696c44a8a42b91922cfc120a9fa4b692e5118d8b3a8f1bcd888c6ef631f1b4cc48a035b3d8d62244ca0d762469bcf496afc5aac6574520a4ae5a9ca7e2fcb18da420935f89e5890e90c6c8ddec9c9ec6b14241aec4b57e439632ba2e5416290cdd3350d478d8d620d779f13f4b57e2b5629ea0a2363da56bf1ac4e9ba42a1c6ea5ab12369fa5b05a2e2c4b57e58a42828c90dd5f96290a0b1b23646d7e9092c258ce7b1ac41aec5f9632ba2e044b53f5f8ad495629ea0a908244b75b2ec6b0915f96282a431b236359774312558cae8b6d))) (br 63 (k 8 16 0x2ed3b306bb8a52b4b62fc965dc6c5fa6e4bd8c5c8ba9ea0a2fd3d258d69d12ec115a2fd2315a5b8d89648d372fcd63d8569665b1eeb622abf5d55943464cf487958b5325775110643812d61a1c6c6b5fe5c2d4bb2ccb98d86212c6b4e9820b71b66c4b17e6b1ed5b21a5ecacbba8e2425cbf584dd184b98d982304b635976276b1ab3152c698b550d416a37b2360b9a2c6d596ea3eb191b4e9212b64ea377719361192432771fa8db42ccb646c96404f63593d1ac87415760b52f7472b4cd5b0c15e8ee5931eaba936116a8525addac8bb2ca43c6c6bbb8acc6d2db68959772d46e6206cc56561de36bf416c75f) (k 8 17 0x11e4f976c926e8da95471925f96a569624557206a25a7b394fd336e983592be5a97ea0a6e82cc42d8774b8bb32c64e6ebe4ec4b16d7b22ccb9b97f4513d2232d6a97a5853932d1b82a1a27a90b744f4b95a5376ed1448e8ad5272b4aaea2a7e25e43251215e95a589aa649b3052e691c36860cb63e8add4950dcb85ec14a2ac69fa3630b7492cdcb917a2c4ad82a1b51c490d1428297e3524248e8aaca773d0a56e9aa82a1a6124260ae46aa0a86d46f6514a2a4a869933936492c845e8d982a1b51b68d955c32637454fc4dd7a6499f0cd376ece4c117a58e0a86d46be71))))))
(br 92
(br 138 (k 8 19 0x48d41236b5a669195795a179f0a0e3d9648d4157eae46e23b3292b2a6c136d327d4342cda17a4fe84ae34c90c8d32155b5a37512cf4342e9299cec91923cf8c9635014af664d89fd25339de5469abea0a4646c90b4c9b42e778b0b510f3b97865a772f358bd4b4af9a72f4a92362d2b56cb0d0c8fced7e1925fa752d518c94053b90e049b93d146bdaa95f34d0bc69115955732cbf34e02237432aa64a0351136d31a70b9dddc6a93da4aca48eae888c9658a312e519664c93e6f2424326e69a5a9b47e776d13b9789dcbcd6438c9284b52752d518bd595491dcd09933b5fd8c4b9a6439661423b9fca8924b55f94628ca52b448a74a1648809669d2b56e1224eafc8b25aa8a8cb332c4ea42d35e9014955550ca14fd64285112f4b75f96a4052b6984d946590deb997e69d0c85a85921f4b32929dcad3d96a4727) (br 110 (k 6 14 0x1254ed2707f5ec62c08da99a744953a24da4132389dc692853b451454cd3a610b715cd6515812e8992750e850d52f44d28485a2a44928dac2a8aaa955248aa25c9b3090b2113e90ab25f9a2b5) (br 106 (k 8 18 0x4cd430b3cad0b9692f8d92f48e679f1234aeae2b7194965a59e23b310199a869b02fa3fb72469990a369692399cec2ed1b90a7e9990b96830455968c248cf4b523296a8291c845292ebf4be8b8b145594bd8ca4a277255265a8fe0448e422aaa0a465eabb21a2a668dddc96a7a1bcb547d236d1414bcb3a5f2da2a7e99d8c9191148a4a2fcd348e4234c9ec64bf48d8228d255a9672cca196c9c918a34bcbfa28aa514c2368d317b1948e422fd214f490a165a5145689f211ac96a8c50afd6b31) (k 8 16 0x2fd3d1f53147c5890e51a144b98496a361b732c68c2344a3c0ad2326ba9d17e5551f438cb47c774ab041b436c7d2132c2169da4ea322c9b6491a5d90b26d3b65a149d93685a4ec196ab44eab297a7e28e4fb1aaaa57454ce7a324cb28d0a276888c355a88ad1614468b551a725908ad11f41962a327c3a8ce4193e2952564a7456c8418198a22908e2c9519668596af44957e4b54626c9706f9693aa36481f5a251a5e90cb4a14f932b5))))
(br 147
(br 77 (k 7 15 0xb148466bda66a1aec64932588a55d96660cec2865b4cd5f46c6f19d766342c608de336bb2825924483202488b9e6d92419dc6656d3f2e6a0a7b67859431bcc6284536b68dcb75e1ba3320c852b72d0c7112fadc7b25a2da4ca19259d859d2f4856ac9294b14989d97cf6d3) (br 82 (br 105 (k 6 19 0x71494952c4dd3046d5f8a64ca1c5710eb9ac6c197685a0c7d22c5f0f62d4de2f8aeb306ea0d0e5889e2f92b244831ed7eb717e93) (k 7 19 0x2845eafc5a9664797edd48c4390610e2d8ee418e24b0fc1b18d7e1bd1e498b520d230962dab6bf5b8b50c6bf59895976c92fd46371428897ab9ac61ec8f2ccbf256636e8bf28cb31ec63968bb20c8f28d924990d2f6adcf647a304b1dc3f1ecb32466ea5a875f9254b526192bf17edd24b2d48d760deb9b24bf0af2d51cec4f5235b8f63f89e5890e4591e498b159823ebeb9a5ac92d54685)) (br 62 (k 4 8 0x106458f63bafc3790a58adc5897e5bacca3) (k 8 19 0x1b4374cc5f9a26eab4458238c6374cc2e88d479b576c915ac117e0dcbf4e9162b52abd0369b29d6e840afd5ab11aa8a8ea4e91a56879105215e962a1264112d51e4dd344c10ee41b24b14e93248542d3022d92ad284b15fa4c192409a2d54b5152f4dd509620766f34d230f23ba853a498a1418c920d5a10aa12c436a7493192add784ac964ac76bdab635a745b1ec6a9028a91a5e95a94a84935fadc50899a86bb17649dec2f4b725cac37ae696ced921a2bd21ac92dcb18ca8c3456e265b2648ea06f22d157a2f4c9428bd28cb34a95a182bd344c92656a2f4b524cb72cc5ea8cad9285eafcc12d4d124c5090a5a96e51b249927aa1c8e2a12a5d95a5a8f6bf34c16477215426895ab728daa2f4ad588ad246bd284b50652557e5e96ab11624297a50b24589a25e9065a942d326412d235e9a24697e4096231acdba91))))
(br 152
(br 77 (k 7 13 0xb1294ad2ec82a4225ab724cee215412467a888b751b240c288b74a558858a4264932771ec615ab4c1856a5693a9caa229a9ccb4ad49511589251ed462732d515514367a544a49974519d5a8fe59962368fa5295b2d82b442dc63484ee16e332be4b90637dad0b4ec7b518919e92f2ce22d5) (br 67 (k 7 15 0x17a6ea5a51902792146996e859463fa7456c7f96d44d9256859b256c8b32d2b42e5b450febd885a29b31b16ea1ccc24a82af4b12b4699765f9928fb54d10b12fc67698fedd9c8b742db2414d54351ba88cb2472b42cb3a5e58a231ba28dd2b4d590882a02b750c631fd1932e6691) (br 72 (k 8 19 0x49470486e56eab520a162828665fe1c9edc4694bda643525414ad324d9389434ad6e34c69c16164ad3b42c828c288d8c9e8c4ff3909c8fb055555d28e855e95a5aa9a6c9396a882ce4d986d445b9969593da1a16203432ae2ff175b10551a5f639fd14324cb3883dc14d55b8bd2c4b5374cb8c877274ff330bb2cdba35486a22699bd25634a18bd69b757e555253c9255554d2fc85ac8dd324bd445631b105534851d57a9296a5683bac48117e4b95a9327cc96e8b728dab21) (k 7 13 0xc92dccb34cbb2fcbd3546a9ba6496268a744b60a32cad27a5e15ac95192558a14146bd2c6724e50da8a36998b79682dce51b4cd2d6e9e4344c9828d12e86ea4a82b4cc93c8b7106d35f90b34cc9588d29ab0b1fd46b50b79e9629794628e161769dcb52f28cfed9))))
(br 82
(br 172
(k 7 15 0x16ade93b2523f5d4146993615e172d5441b2579293796c6c4d880b04d92bc553f272aeaaea8a229fa2a4e5ba42c9b34e5b750aed0d6d42e2a9fd253313a96aa25f882a44613248892296a857a0c248b256a1224ea8c2460a4f21c956888d2c3435450b6c8a4d550150443c952d1a65baf4b56083665a9eaba9cc95622ca3ba7b3927e4eccc6ccb5bb45)
(br 177 (k 7 17 0x5d4bfa1ada345a685c54aea928fa7305354dd55c4152f2662a6ad442fd67a1936bd8d5a8a171b1a73f1a6a88d326d519bcb533137cf92b8daba6c8bd2ecb34a85dd9cb3cbc774384db245d5a2b525d4621b51177432766ea34cdb063dadc5da5646b4d7e19268a226cc94308ee46b75624ec86cbd331b25448d26e77374b60b45) (br 182 (k 7 16 0x5be9292acaad8c3b24b546eab1522b5120a91d5caaaba5e9ba92ce48aa3e34e4b3f31aa3ae20da8f2ce4a346aa55d5b2aeadeadb75bd0b34d519586d9bcb44ec9b42d3a458b56986e962911545a962689aa611625ada46a9b48d1629d17a6aa4ad944636494bd3750d415374f49d9f8b1374b524ad99688297ec92d42fe46d53662b45) (br 187 (k 7 15 0x1372d2bd98737672abd0cd342c2aa80aaf3d5762b510d559515a1a6e92c6d3f4cc8dab6918972fc42a764fa368646d5dcb85d97e8dbd8dd4f49189f556868d2a84fd0ce2182bb20a9790ebdc6cfe1718acf4a1a7abd436a22c4b328c9f24d364ec91a871b4dda62c4d52f4c134e1745) (br 192 (k 7 14 0x1294cd2d041d9d765e9669524a6a8bd64a829ba5a5756b2f13f5a92e96a8c5b88dab75f5ed5150cddaa951d184a8fa92b04bd374892851169afc4b52f574d9928775a48d6eac4689398091b4b4d9adc8d1929b2c3519bc140bdd553927d47b9c944ccdd49698bd5752da885e983254051f858bd22b5d2ce80b76873b) (br 197 (k 7 15 0x13d05997e4aa48416aecfcb67ad309792a7a8f93e25b3d69c2cc7a5e9c892ce6ae8dd0c4153348c5fe5d6e0d94451597a5aada5292c6c92c8ebe2473d1ba9eac491a67054bcb0ab6589babfa1851e473d253432cf2b16288a7b25698b525cb724c659aa9b097589065e96e9f16282b4e1745) (br 202 (k 7 15 0x2fd674f50525680a724d2bebda5699f4c99e1480d4432d1122d2e4dd2d828bd63d2d446364deba56d43273014ad256cecc4a4dd4f5254be86306bda871b9baae2eccb9994365d379192d4dd675bc91d0d7b122d39592b85e7c6e925375628287b518c12cd2a9b17ea18fe5451a5cd37698c18595b50d3d47c9ed46ea25692a3f0b26e92b4d433688ad0d8d57446e86add15394fd512e6ada7f0ba4a673b) (br 207 (k 8 16 0x22a6aaba6ea4a9ed0c8d55d0b111aeb4c1a375264b9adf494dd018ad44a8a726a9ba8890b92c6c6ce569ba16a8cb4a8ccc54676bda524bed62fd05919234dca4b4e568589d2f4b2c34659b2c7a764f9848693a351695f8ba82a5e4b16b59e92c79b29da344052ba19dc9ba1b118d8414b11c6d2617829e947432229da6c595118dadd0b9c92341495a769d143829aa86d444ed1a88c6c5ba5e43962c1998b3a8e92c6d6b2be99ad6cdc8d3b42ca496b5bd6746ea285cae5b45) (k 8 19 0x2372f12f929bab117659a54a4b1e96c143da8c82a5e4a97e5198f25f1b4e5336588dadc8d26656e37435450b63db228c51ce53fab95b5544a9625fcac97cdca395f8dc965a56d014dd2588ecc4cd2db3946588d54cd2dba90b9e90b82947364afa5eb3c6c85ce53350f0a2ce97c6d2b1830b19282ccfa634468b4ccb1b2bb2c42757a589aaa1afc9a71d3d4049ea0a68c36a287143ba892d0d0baeab62bb43a485554757599c3acf4334d0b9cade4e4d3ab84ca925a4d3deeeab7aaf15a88b3d0c345014c8daa4c568a2ba57565456cec7a8f4320b371695968685c963642cd34967e2569cc2c2e68f1f55585c953726ebcd465a27a8fd46673b)))))))))
(k 7 15 0x245bab124c9f28d152b42ce9b9373bb453e51932b51af379a616ad34f932bb048a029cb75625686f264d35db2c4955d1747d0bb0527492a6f2d5a94650850a8c9327d5a0dda4a666f1a69f5db24494b35a8ad8a932c1059b4c3325ca312eb53da16192d328eb52b53ed5)))))))))
(k 0 0 0x0))))
  · exact (br 113
(br 132 (k 7 18 0x48942458eeb130443ac60bed990e9dac72b4c51daa8ad90eb1cad4749efab9ad22936323aa3cee6ebf0bb4754d5f92b47d494f5214e5832d10e9b8fa86a4209f19d965997e7d524a122446aaa50a5562d314a4990e0feaba8aa5222b92a4ad4857e47b745c95a4f52d4aa425a5211a860ac2552281fc915a74aae8db55484ca4b5312ab3d484ea2570a23b8542842a44969c4ad2850dba9694dd3b4b68ac9) (br 92 (k 6 15 0x1512a49d3046096a2ed339d85ed66c62d53d98a3a94cb494a4656d5559ca34bd3d4dd4d4453196d143d8b55591616abf305764d947271294b65e21eb24a9631b11d4a57e9391f4cd2f4765a9ba4715) (br 142 (k 6 16 0x9092252a5ab51364294a59ac48704ece5454852d5593e5256e5692d47c911a56ac91926e9625288cced2256aec5568a9ca429ba3255a5a518b15d94a8a8b14849528c692956a56b2c6e9625a94abf) (br 147 (k 7 17 0x2a4a52d42546521525515925a8c9284b5698a12d5aa34d2d608d525a69b04fa254b54054aab16a94896b24d35594a5696221ab3a7ad34b5829b1924d9821bc5719da626e329694a56aeca3115276daac92da2a621432d48d4a2ac4d1e4632b491a94aa1e4634a486a94be24c56a1cd2324591d4ad2648306ecb65656a94fabf) (k 8 19 0x3052d1564043eb24a1588a15ab4c4852f2556a2aad3284b5465375883dded5656b2c1bda62c582b312d379a6bb05f9972b2ecb596a66a493b17a5ba466ea1c96cf44b656a39065da02bf28cb1a2a9427a97ce551514a3bb8cb90a66555374667628ec60a34875296a1ab524296a7ac91214bca35a8338da3bad52558b2c1de4251a7ad54d8b5354b732458b2cbd2f8d32ec5a942cb354a32dcb3146bd34824abd32cb7326726aa4485274979469ed146496e65c852d3e8b1264a1274a337455672a8af4b73550e5f8b5514bf2b29ecb54b31)))))
(br 114
(k 7 14 0x5c9273118250d3324e62c90af2f59296ca4b7a532144498aef1914649a76ab0b9a19464da3a26e564989350e76bb11196a86a58b92eccd64c6c1933d496428cc2c6293b1722e5822e57f314ac57c942f59246c65564999b23)
(br 132
(br 105
(br 141
(k 8 18 0x1552ab75605872e664aab5114d9aa5288d2caa935a5929c3a4e565294d6ea2cd31a8843962c54d4a52725513bb7a966d1bb75d8a44aa8aaa529add5229cabbc3183a1a9a262b12552f488a6aa69ddbc436ac5e95656a4c6b2d8771babd444ff8d09f2ac4f8f64190e5595ede1368e9b47b22515374a522a529249149b062247b454dd3593724cab26cff7b0b3b7b06498fe4ed1127a80a62cb588ad5d8bb6e91566c98e357f5e842a5d316488720244ac4b2a7b2f60da4a5a5e9594b50d2bb294b4dd96aa94b554a894b555633d5848731aa5a732f9d89e962b4a2b552849ecc623450c1b093b52d8a6eaca4ecb49833780961595455354352e7a57d375166321)
(br 134
(k 7 17 0x9ba4d55356ab6ed9b2ec5852f4e5223699b28697ddd5f29b6fb492fa294647c3c92b6fabd2c5f9374e527596978b0a2dd5575852fa5e0c97aaa9b89bddd9b5952fa5decc5996cdb0649d375dd394be977308749f56c18b4a6ec3ddd275d9372ee46ce4a4d55712df9b26b65272b2b072fa5dacb5956245765352f47cbb93e97cdd274e697631312ec98cf4ba314c93c87b26cab15abb4a8893154753)
(br 148 (k 8 17 0x8fb562ba4e336decb25ebb1399eae258511406aa147406ceabd4d2f8f89ada5219bd2c8fa639b137659764f59b5c53747e979309b6691f586978b13765b365d8a9aaa80cf4aacde9640e0c66b165de963343d93e55d2d5e2a3532ad3643dec5a622c0aae55cbbaa73d4de96a8dac659762ec52b2d2627acb24c7f51cbb4f85d99645aaf5f4dd552aebf07fb5d2cae1265743889146ad2cd574319a5f852a5cab28cbf2f8dd27cab4d8b7956bd32d0e455af2b) (br 85 (br 149 (k 5 10 0x56912c99965090ec117a60c545297621d82dd182555195894731) (br 161 (k 6 14 0x2c3630de238bb1fc332b89f3b0dd2727c5e996555818f9265f2a2198be585452ecde459464fb5c5998265a946491d359464fabc87) (br 169 (k 6 14 0xbd2b44c5394f49ed54caba931a28a142a2ab114a8aa627912d4c53b2863ea39265da54515579ea8e4f49b226623067296a4f05196a3) (k 7 19 0x3776f4dd932dec99777f49d4735e59942b0a62aad5c4d5abb4a8ac3911cfb365a72e23fa3c7b26ab93764eeeafd2cb7a42d5a4eabb765bf3e4dc82cb5274e696afe2c1766f1fc879ddec90a6a6fd7f0f252dbe7629aaaa973b4e52d8f8b4d2e8e938a565e6eababf730d75de6e5166a2fabd2bd119ca4e13158aeeb2a3b6f6acc5d1cbb9ddac515622360aac89ca449ada49b93eb2a5a9ca6b4528e9763)))) (br 64 (k 8 17 0x101555515254755c8eaab3725e9c844da46d2449cded219bd2c5951d9d89cd2d5f9bad6b1e2c2eeb2c14879d9554566e225395954bb1df496a62135254a5b4af74b9bac76f11d2c67688ada47539165b1a734ba49374b539aa8a51434b15aa5d54dd8f8b1284a93260298d14a394ba2ade454dd3066f2b12660d3b5d92b52983aa89327c87169555054854b5da3ea395c359463bb092b47d83242c1a9761c583bcec456f69c99644a4c65a7e6f430a1254dd404ca4eccbb9931454c1374ee1424aa0246ac4a9324c1375363044fac4828cbc14515a663791af85254a15b561404dd4482ee932f4553949d55293370939da6f1f4055a28b2f25460d2ccd28e5753) (br 50 (k 8 14 0x14955452aab4b296aaa636b17bb593da696b3251d97945312bbdad1128b394be97372225a57b1b491a5858d2d0521e8b6f25e9d93b9b897acb3bb5ae76125e445399b9554de76555014c519beb16b789bceec2abd8c3f922bd8b14bd4ba2cac95a7657d4b60ed6475394552baa92f5ad4b0d65d9969312c65a7e6e176b5a76ebb76cf93ec1a9737c58bb3256b5544993f37b0d0c58c24d362da565de7cfe26c7f2ec9fbd86588c66a949795d4bb4836ac45d255221744eeaab4abeb126296c14449425295a5ea8e8b53) (k 7 14 0x176aa94a7b2debdeccd1b26bd8cc32d7357949258be515af6b18c554c5ae76b444a2aab4d5886592c59996bbbb9618e9734765f3b0c6446d625e25accbf2ec939dd8c659760d86632c3f8ceb32bcb1aaa8ea8ebf151bbae6779d97b5ced6a5d0c9799f5ecfe1dcda29555456d22c45d48d4c48a8a6e97b5162b2b)))))))
(br 141 (br 100 (k 6 12 0x2e69d93625d734ed9632d3b5dd4c2165318d2b5596e2ad3e4ad964acc15dd0c5e9832459642db215edd25d4db9a0c26e62568314e50d6e92e93) (k 8 19 0xd65e92a66acc0cd66c18969d9264db2cb7ab649a86b1886a7a9ca02b32868358c95d4e96195210a5609966ca434bb994b3c886b04bb35d1a484c121efa4f5431728897a6598337b48c112ba1d2d53af9374ec5b2bc93aaaac59a760d65852a66acd2b2e66ca0c80a4e6ea116e13dbb95e9dd4c56a569ea434358c90a4d76222498d73d083a1ac649a1c5ba545e977752864994b21558b72eca52e4934d8aaa733d26c24481264a15e96e62a54c8c8566dd)) (br 133 (br 81 (k 6 13 0x1424196e5d97a469522e58a66cb46296e66c145e94a4093a2ecad5c92bd385f2bd56bf1725896e2e57e5d9836599b19) (k 8 16 0x26c8f35c4d8febb20aaba964c5b28faac2f4d95a5015586eb2482b04cd314c61825ca0231aacf60a7314752b5d89f26d7b2ec47e0a6498d97531964f5394d52b57d5632d1e405354c51f1ba4aa632b4bec61611dc89314cb26e0b3107f5591f3d4aea64ad552574554c97a569aa7706831635d5399d9b727d63ababe202b1d14815865e4ed354e53d47d2fb98b0cc5454f51d0cd98ce49ecb6a693155658930aebf2dc364ba9c93eb2a76bb0a582aaa64b2e8a4155552cc93753a20cb1d7d735544faaedd4793d27280d7d4b5549ada44f60aaf91fb4aaaa5d84b4846e7d85476c3b55586314b559ac5314b218a6bb32d7220a2febeaa8af27cc7451269d23c6b0ea4093a47a0c47992aab2caa95f376629ca56ab17e9799ab9c58dd5545a5395158798c16a743)) (br 149 (k 7 15 0xfe26ec397f63c98866317e52d5f22a52d5686ab1ec6494216f55e766bcf4952c55652d372844ed4b5e9aeab3d8bba1d4c649825f8b28bad3e4c4349d764ba0c319ae5f8488b6635ec7f5d8bb4199a9b12726d7e4c5196b98a66a8c4b956a597650854d829b49d154c50647cbb51a86cb) (k 8 18 0xb4a237135c4facb550ae4b88b20c37aadae2ac9764c96e0cbe202a120c60d3e972955eb309c95f2ed5843c1dccc1a3e5da8c24dae586aa2b53910651926bb2ab1d5f849cdd4b2971f5589798a98a73613068fd1490877a2cde0a1768fb04499773164d0c3790e2c5561ec5f156d72bd6628ee6649610ad50ac33713db093da2a6f05176bf182c9a1d6c4c52f47d378288fc1556649453656f60c5a6aa6ba031f2ee9753057a5af64789b1fc7b0b76e8b76494c435d88f2749b1a3bd8ba325964d89b5796f3726e4d96c47726259371ba81275764dafc974984766ea991e93b989b1fc4dd4c5ec5d3766e93b19734dcbf2aa304a52b4bdb766e2dc63cd89318d7ebba1911027a3ca7530bd4c4a5298c7430bf52a4ca5b26ad88ee4d26a1b2d5617a97414ab2029cd2c41563379014f6961b39132e6e4dc9d5faed673b)))))
(br 128
(br 141 (k 8 15 0x9db04b335cad8d6cb2ec41ac6a1ab6335434f49eced661965d906295263349b59a444ca726514abbab660e0d6daaad43590666a6659448c453b2847b598c544526284c15d841a57632cd4324d57370892b2b686ba2a42b51eed25d865c74af136449394856250952d7266cd598356d24caf29ccec8756448562d71215892a5098a54966cda68b55152b352c2a575948444d9caacf4d516ab2a769bb3495b16624f49e8cb90cc49e9375926698d14122249e4b15d96b271625496649d3ecd60b4c4868a25f454e8d35a99a2749e9b4b933466b4e9a1373b27693abccd6089b20c99906cb2ac9315e4de3a66b4d2e1969db4c69cf45a55eaa89eda5559d8af4ed6350f1e6598a56c9) (br 147 (k 8 15 0xadd4c930ab4990d07b27d76a3d4d5b176bb8d6ada8e96cb082cf460ea4a3b577365d0d3113e4797605352afc5fb2ca13d8a996a5f99298b2d0613258b04a527c2c4bf3d8964fb2d360875fb2d73498cb518cb3563333156192c15d946ada3298cac22250992929968a4e94754c6b52d97558bf6a8b53261a3565226cbf0b14f4871bd362449b4fccc949aa2ff274708b245434fa665728eab15a559424daed825ad675255705ac149528d594d8cb66877aa83da6d7f532a65d95645d8cb4a7a5db77434ae62d3) (br 144 (k 8 16 0x5591e94b5c205292ae9629b434bd925fd15314745f9962fd193273723cab59865acf06b986f2ad455cd37a19ab3b2529b8d54148f262ba9ae9ea3b374a5665188ca0a8f4a597332d2334d5a69824f6621265ee3ea3976d5b26ab2d6b2a4abdaa337356a3a3e9caf6d555c59a9aabd16765ad812ec5fa8aaf5b494d642d73b6a9029b8a1a9b4594b342ae9a59b5e962628eb552923a9ecde66d3098a3a66d0c931ab335cd92518d73353ba588f4c4cd28641b0651d1441a964c545584ada1946ab828448f66ab5ccd28e330b) (br 162 (br 153 (k 8 19 0x272aca525c952bf21697284182cbb4976c909f2eaac8d55667a86a52891ecb0a5ed2129b4b0acd609692933950d1f98a9a10dc0a3e9dda7222868fda4a4a3f316154dbeb4c439aa2ed6a3549f4182cd7ec156d1a4ad0b28d2e5082bd2f54d82cb4acbb648c2b345acd5b4a86a6abca6b5da74b29a66982182a54c4cd162af658cb2dcbf518cd2fd6629aaf4c47d294915d85fb34a1abd4d4c5a70530229aaf4984fabd762bcbf5989b2ec5355f4b6991d2c2ada6c4b2168eabc64b5c8ea178f65d7c0d3d69ab6b2d6acd2cbb4ae9337) (k 6 14 0x54c35ccb335815255798a4a19a3dda4973054d29ad7a5b4c60a63430b3a9666c7d35698bf1a6c15da9b3b15747ec64c6a6a1c2d2b)) (br 165 (k 7 11 0x5255b2e55d5453d25282a6b590b343535b6ab6a694ad72a2828d59ea6b3b0bf304d5b4aeea694d5a459956a9ced635c85fda4b4b2d2b2d30b11f6993d65accc1152e09974d6690b2e4d50a92d5a699acc82d35af39) (br 153 (k 8 16 0x23b5317665abd63131659368717e4c460afd963363557f31536162fd66262b5305062ccc156d1a0935ab2ca30bfb4a62a6c2d2e2b23557f314352950d54989826f5995d5513059630576c916aba92a6a85b1966f1975f20c6aa5266afc66a73a10b64197f93598cb28c354bf9d996b34b93b2eeb7190cb2cd2eb997e4d94a19659b045f982629935116a488cb2bd8262ce6624c553ac96f0cb98d4d0b66c1426f06488f6ad8b3ab3315da57372b29d858952d7196cd0d53f9373b598a993d9dda559474f61966b4a99dda52e4f5592ceaca7b5566d912aa95df4869aa566af5f1855f53a86c1537989054f482a7b315644eaa66acec4fb5e9a142a4a3f315642449b6aced82d3) (k 6 16 0xbf46488aaea49ae66816b6f445624991a9d0bf98d4c4da6257aac6697eb3b5676d32626b95316a48aaed39db2c35ccd6998227ad32ed3798d0c32cc535ccd82898ac65cd4d3b5fa330b2da9da632b)))))))
(br 130
(br 136 (k 7 13 0x49c4e527a9b06b9ac62424ea7247aed673b24e9691a49c92cb515a9915b7921456c22bd274552d4e85896a60cc51f5553b4f68a123312a45db0727869215150d23327a5b4c50a1a4e6762c69da8b394852d6b8d713d489af395166251434ca332d125fb0b3117e6594686c664f23) (br 140 (k 7 16 0xa692235ec2beadf3b4bc8f166bba47372466497665a161a691966beaac6b9236f0c948b2b619dce55956c1673b9c939b489cc8ea234eae4eec6ad93985cc4599464c53a9bb342fa9d4353798ab215e66dbe77331472ee76ada964cc98b4c65c8efa34c65c8e1b27) (br 144 (k 8 16 0x32f312944786491f3b578d3438a116fa397749264c15285991f3b4dd8559097d25794e4892449930e8f0c648c9b47b26c2d726651a46cd49c6990b12334c4b649773b578a9528325a6859673b4d86596a5dac4a19a64c646c96b86ed0d3193aac5495932539b095747dba35264b5c96dfc2be466e99339a48cb28cb32eca1b4cc99470b26e6345262a599a50cc96b943ad9362ecab1929309b5d9aeb39d8c12766ad956bb2c2591ab391859aa331263595d66737) (br 96 (k 7 14 0x10d224cb48d0b02be1a44a7a62b2e6691c9c50d55514ab578d34dcec23e4a9baaacd276859762a266a5a9909b869bb6926f59998a9b4d5b17669ccc65c8e4e26696af289a28912646995759217798a8449338698a6eabc5eaae206763ba446593332d2d858819da6c32d3b42d124d97ecd9ccc455d3b5785f942bb48c9daaccb21cd327642e669b989319693352d3b09198c8cd356551938d348d9ac9) (br 152 (br 80 (k 3 4 0xa2ccd152669699ac9) (k 8 19 0x335370cd2bc6d1e491448814d9569e84dd4d3a15e43a757e156894f6de2f42447f4a8e26ea74659b4ccad6c248e6f390d732cbd244b50cb42d124db36734519a5185fd0ca365966374bf9984f8ce5dd4c5dccda71509c93244d944d97f8155ea61bb392268b27062abc3755e9d1e47d21c34d6a4ea6c4cd23c0aae9da4672274b55249bccea254d6f23d3748d9a42d5734d232925eb02919a68f99733a28a9b4d3348e4e32c9d97a54d3b55b4cbb17a99c2e5ac9)) (k 5 9 0x4ec6bcb4cd1224ed27919234ba9a49cbb6e99b39272a6a4f51))))))
(br 136 (k 6 11 0x5aa8e2b946b9a332705d926bf28e4ea28a2c9e96d356c26e52d167a9793754d2f25ed36b939938accdd3d9894d52dbb1b0add15374c67aa58a2a8c4668ea2d2c55946499a6bf4c64f23) (br 133 (br 140 (k 7 16 0xbf2bcab2ec58d6117e66a8f2b9893e8e976a31937313a4795755a4c98a0c95a3a5a458aa34d15197896a76a8b572331b194db9ce44199a51d2c35ee66ab06519939899b2111d5f9ae6590647546ac98b17f3b564f65d8cd4845fc3f6ad45612ca90ce55d28e4bcec5aecf551aa86abb3d566624ed6324559475312e5bb33) (br 144 (k 7 16 0x14b4bd73475310b4a249898d73305925a824556c9314c12dcbf6e8d7a586ea2cbf1ae52d2d0627add15ebf1af4b5d8c965d0c559062da48aaf43afae64b8b73145b96b736e85794a9daaca1a77455f8651ed5796a4c376621bb3152460a5a6ea3ec24f54d375438d89ccc5496accc2ed1d96a96a3) (br 108 (k 7 15 0x2c56156d4798abc95a3ab93349ca5e66a3b455446690f33089586626088ecc49730672306e630666c912bb0827d472eeb2b935d1da48d73364a2256107b44ac228e57590bba9ab6a3a665c90e4e63abf14645926cd98cb45ca3a262b9a4aa62e65aae8b94eeae4b68a2ecb725cbf1ac7b20e664be36dd0d7a4ab68fa364954d9ca664e53335e1b4b) (k 8 17 0x1af2d43496ae53b47419a9dafd3522b1d5c90da5851ae65a24c83292584b0a261a19a8992a5b692769699ac164ce41425e857cceaab4c550d5f8ab1635f92e2fccb5598c16a559d4bb27ea68f8bfeaca3e443f9596127eb6a32becd8a314a3daed7e27d2f339689ed4d434cdba1695fa7aaaa5f393355124b450bf2ecdd9d9964f61b330bd498c6418d72bc5daf666b1899d653d336572d6493317e4e64a99b248aa66dd2564399a14a57afd3d336a6564bf4f5062fcc92f47b27a8309d3257ebb99cb582133659af1516aaa9154ae8a2ee66bf1259ca8aaa8cb99b248a91d99b756331)))) (k 8 15 0x4bd3d2fc3592aa2a534b11997a7a119939af2fcd84d92652b7494a3b554657e1368eafd3d9b8a8a332751696bb0b38ca8c464c96b89bcc4c1a186096a64d2d19938d92fca14a53123aada4e98c6498b2449d929ba62c1999294de2acb24e24e8925d9250897a869ece54517a5da6f33988294692448794aa29cc9c978a521d395fcc5824cd3128632d3129b6852e92d913d9497e69b045fa926cb2454666a5a9a5467aa3c664e266a3aa33d988b949ca9a66c927a51cc68a2562b2313748db21ba91b66e20974889b6ea9b39648d9409421aeacb66c249d8206b95f4b174a15996391b649cb04d3a8864b4d371b25ca5464ac269d652317a2e4d7326463056569cf6631b))))))))
  · exact (br 113
(br 142 (k 6 12 0x13f2dcdd26c5b8b5244b1274b937537312a6414bf2ac9b375279dcf45b91a6ea629388d96cad2528a27eafa8ecb998bbac64dcced64593132c65d1e5719) (br 97 (k 8 14 0x2e45aab49692d9dada2acc94b64e4b4adaccf42dc9ba2a36506c62a4ab2fe769384d962b5162bfa1c942234591a42948cb51666968bd56d2350e4e10d7726d61b69332cea1977274a6c7191295049d2b56a57d7e4ccb74860a444cb8cc044f882a3255d5d0a22c9b46d2619282aa4631c541246b9a825dd0ca0a8e9b9d85599282a82a91c482a6d196585bc8d4126c0cb4151d3b198889f2a293e34932b4a8abe93a1454ac49da669b13e4992e5ab124dc665b31098a7f6316d2326d435d9166583fac6659725da6664d449b50e771f) (br 147 (k 7 17 0x1922457a6093d4053118d4aab048af4b7559ac5b97a609ec2fec9354c155a1c7724625aab44592831535ea2c6495a6a962464a548d825aa3c9337ad19013767624a8caf49ea8498a9a92c44a0a473b489432be2c9ba913e850a2c7718cb720d72bf262a191628ebbaa68f1ac9695a90acb314382868a5acb53b5caec27b19535825a9725697696916589ba9b) (k 8 17 0x16ea8c04a896f3d0962dcbeb1d0c5196e09f8ca865496e4b4cb47eda4bc58b72aa50c648aa7ab0a028caab512a4649aa65db51f438ab32c6ea148ca8654a851fbb92b0d655af4852851fb1ae423624e86a5495966aa3e9b23e4b55220a96ab53d406a211b4bd26cb202a32ec9fa193d5551f4054325aa95c856926cb27c4cd2d65a4aab25a6eae44c9aa4faecb1305373b11f5c8ad2d4bb2dc8fae4962eeee404dd2e4bb9d8a1afcb92dcbe0d3771422857234d8c5d97ea1cec5f96e5f6a8632ac8b15fa18dd5b451cf4afcb552a5658bf2b4b52dc5591648592b916ea1abe82b542a55f52956a1926cb3e82ac9f2dd72c932d0e2fc64aa4ad2c4b505f5f90eb72e45f93edd1423b8de88a3e42b54af956438b524e32cb4884b5412ad4248adcb92ec9d896318f611e43ccd3b55926cb2c53731))))
(br 101
(br 94 (k 7 14 0x2e4cd47460a422a53542d4328cb9948c3314a388c94554c55ce968f89d089bf85e37aacbf19a939722e4868f99855a1ccd19b45266b99229fc9c47e96b9b0c61c2d2651860b0ccd49e871909347d194ce3aa194add26621a8656d15295469d9434951554e4f2b) (br 100 (br 140 (k 7 15 0x112afa29452f9564893343d6c136b6c349d1d2ee4b8be25ca2d0d3352d864393352e3a30d435064f3f0c69994324e4e488ab2a559618c32bd2b15261c7e3ac1031abca94ccab939262bcbb8e90edd23a97896b9a8293831abc932c294b0c914ac12cc35d6aeaea6ab9d068613a8e9724895e618c4af92e6731) (k 8 16 0x13522a11f4162ca521c51666a98c6af31446d529acc63add1216e93182987432344cc879c91b50d335c8a2a872f4b5336194b314a6ccd3f21660ce63a4ce4e2a6a1a672715293a1699c765215b54d1b2454a5cd829fc9e222bcb9c9cc5061b566325261922a9b48c3af82755f5782856cc15794a5cd5d5d30d33a0d0c5a5222a461d0e828ac6e630d129a1a96274819d8a1c3529619214b50d4a5722c2c523535545298e899aa545315354a6631f29a316825c90e50cc521e62938b93050d374c50a9da5335ccaba898a9acc63a4765228662a6b31474989573b49e2b2b)) (br 97 (br 140 (k 7 17 0x3a97eebb5e2fd573f0aacc53f5fd1c55582416635f159446d26091d5b67f4b2224767ebfabe435839713f5b6971f2c2475119f982434b99892f732fa62ac2868c1564ad4d4994f51f4b43072e57e7eaacce8a5150db68994fcc14164e989735b13125eb2be9825657d27502a3860d64cd49d324a51a4c682828c19ad0c16d064a50547512334a94752e435830b) (k 8 15 0x49496a2a50eb22cf4b42e3a5554192ca4a09294351d5a8a2ce60ac1484a597ea0a5a52d41608cd314a90b5a597ea0a6691152c186c44a0a5a9290d55652496229098282cc42fe76222bf998b93069682a5b1f08ec586721f2e25ece296c2b26a514b4ee229ad6c9495188a6ac14c5731312a6536912794a6a98d7d6a2fe43a6c26cb95292e98ad682262a6aaf5557cc5a3f4b14d4c667732fab0a8a5cd6c24ca399d4c1650d4d8e25491593a631b2da54b12a8a4e66c2fa0a6b3b5f8a509d44ad4cd0ca235562661ac10899996a51931869311252725d3a8daa60b01)) (k 8 17 0x1291baada5692a72c124a4cc842e4cd21caf998c626d2651c649385564ec125e225185554199a369da6c498c64d93354b34af28e0213b4d95ea2946a9c067a182a89121e5533328d35988478de12c9b14c6f66a3a2623aa3ac12250e304dd4c55f3328b0b18c17f334da4e43a164ba4ca38c8a8a6a4bd57a193550e7628b432a55e2ac4cad345b6933505214ed53ac8bba5ea0ccd5350c2d686bf98c939386356d9b014745e52d4e68aac9594444ccf739939398ec342a682a28a949ea68e86895353085414be86276773114b50e8a908a32a49d9da628ec7d4b05))))
(br 143
(br 97 (k 8 14 0x86b143b946bf1194b58a2d57213d8b5fa6c41602aaa5a629724b17e4aa1a5c98b4d9ac4195b5f9ec2dabf2e589314c14668a8ed2c23252c04b9296a6b14ada96bfa2987454c5a6cc3b2f4b16e62aeec74314154d45112d516e52ae5215f8bf2e58a5685a94b014745fc44c1a58c54f51d4845fa42b9648d526d3d2760b3b2965d851945458f6b1d6cb1d2c5cced7e162bf3055a1924c9634513254df5254b51513f2ee23532e58b23) (k 7 19 0x296c92de564ac7b5faa663094d4d926aa0c4750e14e76a3102930a52dcd52e6774308ca52509a26ea2ac91bb05264bd14520c9d5dadd5e4acbb2b5aa444a12b4dd22d1552852aed310a35794a56b56760bb6497b19454315255191698ced732316f20aa0973439da6ccd))
(br 149 (br 133 (k 5 9 0x14164ae456ca4142c15c97a64c648cb148c877514bd94b745d946d1) (k 7 19 0x1724c9a264a631918280818d234e91eaf4b4a315e93a853b649321930d4054a5882850691abd1d2956e5eaec5ec6c6491e6097eb2a5a5097a568b71aa8ccb45c92ac9284ad86a7622b230cc9695e9d9626317a5305ba5eaf6488ab265a50a0dba2a65194257add3b2c602ab1015b841add42968ee2fd2d14b20e8651add7618250a03332b4284c11ed0199afc8318256a02d52c5569b)) (br 95 (br 93 (k 5 8 0x44450dba80a4b3b10565e623564a56d9741632bf94b23) (k 8 19 0x11d0dd4053b99911419253750149adc98ab66ea8692ac498a7a86a4aa1b549392d4450620292c9d2658c9624d364355b4f449a23019993149676ab28a2c6362aeb9abc9b24c62a62b0c444ceaa35a622bd33b39615158a2669898b7304f5e3174628a5cd5505ad93952d21c5cec59d3356d318886d4cd4b49cc59dc6e02a1992444b9c04c92e455dfc4cd31889724c65b1b19343868ab52c9b1735b0b9558a92e536adcc4ad855a6d525c9933f27e2f56525eb62d9164dd0e32c30b72947b5ada22be3215f315052d4552915b3364e282bd5c95f190af4ed735ea226ac95561162f5562237d32464d16b65c84a6b2a2d2c8ba1c658723)) (br 142 (k 0 0 0x0) (br 71 (k 4 7 0x2be464d919344a551a661625eae4d52961743) (br 77 (k 7 19 0x216b7355334ec33449c6c08e21b74938dced3352c9dad466c656e20268a1b1b8290b6ad0c8cabca309d96ab7414a535519a1aec99a76ab094a5b195ca76444b94f53150c88c658a414ab464c52e602c3) (k 5 11 0x11b4cc1a2b99bac95c94a6ac2c21a57c6531455214958a232ad8081de3280d5d72c3)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, false), (103, false), (135, false), (137, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, false), (103, false), (135, false), (137, false), (139, true), (129, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, false), (103, false), (135, false), (137, false), (139, true), (129, false), (116, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, false), (103, false), (135, false), (137, false), (139, true), (129, false), (116, false), (99, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 0 := hmem (100, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, false), (103, false), (135, false), (137, false), (139, true), (129, false), (116, false), (99, false), (57, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 58 = 0 := hmem (58, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, false), (103, false), (135, false), (137, false), (139, true), (129, false), (116, false), (99, false), (57, false), (118, true)] hsym ((((((closedAll).2).2).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 58 = 1 := hmem (58, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
    )
  · exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, false), (103, false), (135, false), (137, false), (139, true), (129, false), (116, false), (99, false), (57, false), (118, false), (114, true)] hsym ((((((closedAll).2).2).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 100 = 1 := hmem (100, 1) (by decide)
        simp [hcell]
      · have hcell : c 58 = 1 := hmem (58, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.main
