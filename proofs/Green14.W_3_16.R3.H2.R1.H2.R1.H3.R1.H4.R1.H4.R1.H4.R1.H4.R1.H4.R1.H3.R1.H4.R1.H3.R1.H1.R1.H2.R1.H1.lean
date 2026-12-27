import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1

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
    ClosedState 113 238 (0x510000000000000000000000000000, 0x20040000000000000000000000000000) ∧
    ClosedState 113 238 (0x410000000000000000000000000000, 0x8220140000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 102
(br 135
(br 99 (k 6 13 0x5793a518a3314bf2d4d75b1523ba078b5ec94a2a35d2c478d6225234a49d49cec56d3b52d525f90a10a29a245f1dc8323d5e15f5b519ec56c8f20d5e5aa6f1b1264c9465aa2a5f98abb) (br 95 (k 7 12 0x4b496a469da729096548d578aa3b4509796a72998a4cb53350e2e4b62a2965d9cc8192d4c284b72a63a3053f90a9a0f64b982bb4ee5a4b64b370429129f2bcb728d8264820af2af1dc9f4683cc9465554ccb5b155083c9427b1149f2354b29) (k 8 16 0x529273b09335a775b0ee4997a1586e41e0641cc12d89d3384eaf52e9b1064f8d64ed2c41c448ee8396ce62950718252a0e764854f496164ed0b498c9089a993a1948917e52a1142771268323cf62c2a2cb53b4852928a94d3c60d545ad24a292f25266a4a769ca128ec1d364fd3b276a2ca52d21649a674f27e99c9636af09b9493a47a36a290746d065a8a59cc9d5ba8c3da2a102655652eb08973b8494b54b8da529438adcc10248d0ea64ea378525a8da3a9494a8ad84a692959d379f94a205298ad3d42535152528aa84fa25a94a4a89c546497a4f8f25bb04a505bd4e26974d879264a52d58a1779ba2692b0a9713a4ca425bcfc3da4e4852e36da5a2bb)))
(br 145 (k 7 16 0x12b46d0e835253b22a9325c8aad4c5274a31467fa0e92af4afab6a793d4d54f11b3118e4c6ee4ee8f2d81a3a46d4b2073f4e48dcb51d80a2e83a2640d438aacc40d1d45d15599824b93645d414957a455424cb2cbf) (br 95 (k 6 13 0x12513f32992a0c2cc7474256ff26b3790899cdcc78e812e51d2cf6afccd214ac998feb1cde2f09137476123fe2e98a8a92899a571d496032d25697a2e2be0e2c2c08aeb9abca1594cb85a5315) (br 100 (k 7 14 0x41d1744cc32ec92a7298a6a94858682a5c051742d5e63c6c8da1683933031572d44baccb730e268f8af30ca298e5996b1b8091b556068bcb426cc131cc32ec4dacc4ea54b5818af2ee368b84daccb730e26514c12d4bb5a4c32761721) (br 90 (k 6 11 0x5548da3e93d044f64e8ba2644d2b4dd3d8dc2430cbb93a268dcd463a267f91e40c7fa0e6e5cd2a9593721026e430326f014251744d66194832849b4bcb431eaa8f8594d65b15) (br 80 (k 6 14 0x59465555352371d4a48dc941a8bd3442ce26619a25ea2e57d54ca1765995e814d4a98a91345d159293f25ccb224c342cb42368194b0142cff14a8dc25765498646d6737) (k 8 20 0xc72dc49d2f2dcb342d1d45e12cb1666595e136af186a92aea3a2eb3b9844abca918eb3af8cb31c992a4afa5a6e2152515257c7d0945d1511e4d89b5d88959c4c3e857c6c8b448eeff4b83facc40d667fb1ccb2bc8ea5290a4a8fa368b9fe8a89b112b389a5cb611265a0489a123aaf47d21428abd21d12389a29d2444b95e3b8fa48481448af4d93e4e9174750145596688af2449f6298e6184f98665a0549485828d3291d485274951f46d174545e9525bc4cff0a34fd1b31c3f24ccb243035998228cc130d528d3784793644abc5d99684a2e7fa2a89a5cf222a809feaf28c46d8e9b90eb320284a2a89a5d072d)))))))
(br 99
(br 135 (br 61 (k 8 20 0x126a714e55a5c0dc35a6637cfc3a9e5528908a9b4891f5524b94e8f14e47a349105b0e6932ad52950b69ba42990971bd4e4792a246a710a892557a9d22c5497e484712761ba754e1f49540d4955b442f4955593211ea6a75765f85fa245f1dc8f57875594954954ec905b4dd498e923868951b4912163248d4d2464a40e2ab10a3468579474f15f434dd124b885595554547553b0494a3a9c89554982445332bd038aae417e5797333bda3655854decabb7933ad857aef5b20cada7eab46cae46cd687) (br 69 (k 6 13 0x775cc94d84d10b144933476c22c6e668d0c609a2a4d5414f3b4fe3a49d3f88a2a99a462ae5307162609730d2768da668ac642c646a6a2b25) (br 141 (k 5 9 0x1414ed5b4fcc10d62beb699923499774f185a0ab291a770d2472512f19) (k 8 20 0x8d205272dc8324e9315e4b52117b2351896a534f50d2349811a074f58d7717e5c9465b94e7326e99a869335d6c1525b95e7324643a8c49a926bade6c40eb78b14349dec1e4c12bd06318af2d95318b6516f412c4a396d463245bc4488d2494c0cd74b053b04549415dd3f56d1142a6e8ca2497968b54662a4fd4d163159288930515152649825ad04a1d351190857b04912549d12ac93465222296a344b51b891149297a3265b412c64615e969063eaa54907d54afca725aa4b443cb163aab14e51c57264271bcb74188620e9ba9a60a0c9615883318832d8832dc9d29cd627214e3b1546f65d658ea668ca530723a2fc76588562c4b723152588d68949cec17ea32ac519f94e40ca5e2d7729b274b8a72e62abb)))) (br 138 (k 7 20 0x4ad072d631a7e8897608351d4d52e56a2c44af29a95c1d031072ce233f4e4579266bccd2faaad415260962659265ad554b9590997afc6588d2ad354ad4f8183da3a46aa4bba8aa791aa6ad6232329e5f9522a6c2ad8a896ea9206aa2aa47a9aa995895aa53248e4a234b525d3a98891a7e8d90aab234b52fd3125d832d15e4989358a0e91a1b19) (br 132 (k 7 15 0x65255350469524ad06362a63a90aac55d543151aa693a6097a2a52f2d0418de95b5e556e630e6f0725cc1939374f52b908a0ad2b326e9ea5cc157e36b5058a2497204991b4a98ea424ac9788afc2ac974a8da5f83c9133512e4493a955e81ccc39d8d645957072ec5dacc4997a974ad6b19) (br 129 (k 8 20 0x1294452118a4893a548a9275663148510aaf27499344a98d854c6d2e1d5454d6432d08312b771152f50552628a96097a5c8ca2a4c5304a32f4de0ea4292aa9264a3314c12e4f20b79ed419da0d4e10a329824ac34c54c5620855494f2d4450d2552146c8c57ca7adeb1abf2351d372de5a14196c8e5611aa0c8e52a1a0e1a29d244a948e2248d3d50d354a61a1a24ea5545215352ca9ab0642ab166539568da5613a5c94f2394a4e4b545808c12ccd124696cc498ae75b4dd49156619832b9082be4f298383aa8b213061ac924609a5dacc2353d59c8c8323ca79692395a4e8392346d2b8894311b5d4af59a46a698253cf460cae42b5) (k 8 15 0x2a697ad5233245ca469bca4406471d4945543dd146947646469454dd4d1b49729b235ac4441d6a9cc64949552d63292bfc48cc99285e9829dc8c2768a60b261a5a859ce459ad50d8c88ecdc558f34132449966b52725ac8e022a337235232d51988c6c2349712eb5889314f498cdd2b0b3558b36498a27a9bacd6b018d92546cb5346320b5274c12a5663b906564fa234ab2ccbb2d58a4cdaf1b525ff2d04b566b51f4d19e92d95a4a2acbf2ecb73249d25e4ba4e95a46b58ca9226693524af1499192e214af5faa42ad3748d0abaa8ac18692d08d25552559672314b918cabf1239e97e95ad62321)))))
(br 129
(br 101 (k 7 13 0x136a5274bd2c4b32422ce46a0a5c598f32d1479083bcdd4bab922ab13555556458ea59b241153690aaaa8499275453165a112298ca4dc7d274350b53d92af24e509114a5334552196a82137212850b53d92bb) (br 97 (br 90 (k 6 12 0x9b32d14455073756154ee659d07af94537a3c96a4e90a168fcdc4852d6e98259a2a83aac8aa22b9) (k 7 20 0x2a41831f4ae421dc5721ca7968a7a5aac4849aaaac15597737095c551f96a829ba8407d3c8aaa322c7f21489234b12562a888c547e5a908a147cb1484ad48915435215788fa6299c552d49d2160b745591a26d5a5b94e4352149d5e5d92ac9)) (br 104 (k 5 11 0x24296aa4b114f9f92e8da4ea6a6243ca12aca988a1625d4d4c50f2ae42bb) (br 100 (k 7 19 0x4d47555490a6280a72284891365a224a72e49b22cad244448eea793656a168a24280a16ca29e56d14aa2429ca6280a5345594ca485274a50746d0d9a92d4058a4b6aaaf036cd47555582b316625d0f4fd075b88da0e85accb780ad42d54e629424da524a64e4b5354a6368592943e1a2cc98a6a5aa6e42bb) (k 8 14 0x2364452746d772d4d53122298acd0d1094565a4553519c8aa5e464b5216e9094547f93b215a846acc8aa42dd12186a525cc3c5cad55e27add25cb521e6e96aaf539155d5554d4908deb509741d123b9074d972af5584e9730f4dd2b1554d55322935554bd2ba82ab0ab1cc911e53641ad56e25290a4f0f14e59cb48d94e5caac4c55550e2a8693545642dd5db044d50b07f9bc6d6a9498228e55cb4b511b96a0edd25a88a170f5791f4a45196a88c3d6e236a6a4eb50912d62299a5e85b7426edd534c1969659ca6694c3d76c5)))))
(br 132
(br 96 (k 8 18 0x2ecb32dca99fe4ea6e0ca4293b13515374f52e4dd4541cb48da8685a0e89a2a32e56aaa6e0ee5e90b133fd3796aac8d95614e52abc852f6962bc852f7222bf0e2bcbdbe8ab276e6122af214bdb489b29ebe2ac9d9693b2beaa9bad499a164f535485378b89daceada869bc865e9685790a65ccd354b62a0e73327ca395afc5267e2b70d2dc9d9da8627e5dab6b0a86aaaac3aa0444a765a2049d9ca6e4de6621aa1d249d4e5214de2e4b6268da4f0f) (k 8 15 0x42c650f2ac46d422c8f258ad496aa43d9224c93a8a9524fd5b2324bee6b08753ba5c93a954216b2f4ed275391b59aec4b95e5d85ed14bb409562850f21eaf86afc2b50e488f65b85a91e4a9233f3f8b5458b59392d514bf12aab434b5518a2ccd0714ba9c9d5e2ac559ec434ab509625ac5576c31fe20d1b878ff2957e4b5564fca52cd764592243cbf5192f49c87a4e97c1cbaa8a969b48da5e8bacd6ac50af55a6e8c855abd7a1571511914c9b4f52e9f966bd5a91a22d3349ca31ed86d717921d0b429275289710a52a844bd4a4cafd762852a2857a15ebf5884b55ea120c974dd3a5598acb))
(br 135
(br 96
(br 138 (k 5 11 0x8d2955f2949c2d7033327293a668559523272938b5a6aa691c7cc288ba9b6140a532d) (k 8 19 0x2774f29e8544d1f0c9bab1aa2951636aaa6d248f88da487428a85554a5a48c59929aaa957554288876e993494ed1fa2a042bd1f19349a29b45d95e8f89d428db9389b1771b28c9d3689d46cab2c329567822fc622ca6e30a2698aa2da54d5544dd764bd850214e54d5f48e8a850352fcdd42dd55515e5b94e51b14751f44da34b5a484e9029b1f4a715e895e94110b4514142ac3655547554cb440955cc8dd0cb552d565292c596ce424f4528294a7e9da731b578972b5565396e064ab68a52ca4295455f93656aae922ad45a18aba5a9dafcab27693aecb79b9234ed2d1954d294b52de272123e8ba52163a09419ba76a6c85332a71b45ecaca85593e6e94e57977494a6ea4841ee433b4dd3328299a6e9dc6c5597f23a285f994589449093e949e48d5292345d374a6ab0d))
(br 90 (k 6 15 0xad4549993b5053944521a285353f6db165da772d1ba9fc849ca4296c666ebf2e49ba36a29116da0e48d7ea08bf9c88da6edd2fe32bd1394ba0e9f93f96a46c908dcb5456ea4683a8248e72c5) (br 84 (k 6 12 0x2c28f2846eab44fa764d9254e5214b55e2c255abdb6bf1b6b90a7a8ab25b97e5145fa14559689b96e5fc967223691d45595a61a1124da7296abc57c45b6bd07759ca73db4495) (br 81 (k 6 16 0x4e440a372d2dc1392969e39a667725c5c846375151dc9cb75d91a41b6c5695e96afc57857ca672968af48b141dcb79fa4e215554952ed1) (br 78 (k 7 18 0x23e91a4e96a72948ca4850d514ea1947d224a12b4bd15eab4292ac904b8828f0dd535732966e89aaa7709747e156153c24eae9d95e88ae442abaa112e6eab57646b6c538bbb16b4cdd2726d134b87b59d3723d4725e7ed1) (br 75 (k 7 12 0x10d2949990a7296afcb72e491094c7d332932d4e51941d0a11285234bd92b242528ea1a85a2892af4b99c821542db2fc508f238b441dd0a50b24689ba495929117e64a3a999686e97e48ab4a590a2abb) (br 72 (k 6 14 0x41c45906c50c59f94a8aaec23d8a4a93225a45a7caf10b5395ec91ed7649495435425296256b7429479314a15db6c1dcf6d1) (br 138 (k 4 10 0x2949326d5e4f9326e9294cd235c942bf) (k 7 20 0x1071b58a5f992af2f44aa4725464448c5469325089f26c3e8ea6e925194daa1265772d1762ee5a8b17a4391a5692a4c942286a4cb52541d1911e26ce5925891b42cab20d8a4e5b6514a70a2a3a949032d5453e5792629d3624d296494256b744dd42569562ad333f295760dd22507579b6c54b455b24d145a142346d10aad649325b9764a8bb5289922cb76d9a321)))))))))
(br 138 (br 96 (br 133 (k 4 7 0x1336055eb9afc98b74cb) (k 6 20 0xa590a65ccd2f46d1f2ac65c8c988574a9a9a4694a9a9ad85a90a9b0aeaa6abb89645811529ad45594c65a374b54b52342a3f1314b428dd2acbf52d5f07)) (k 6 14 0x95a3f131274791f2bd565554b4451f5cb0cb736c930af83a1644572bf1564b51989a2211e42936a1244b109491f134cd432d10b509bb192d453aad8624ca14450b5f9192330b445274b596bb)) (br 74 (k 0 0 0x0) (br 170 (k 0 0 0x0) (br 96 (k 8 20 0x1370c92d55eb1a6e99c7d2b15ea7a565dc6c2151f5456d4ee6a26a9ea5e9de14a9a294a2349d0ca449223695a5493b4513a2b53da29557517e2fcabb288d9dc4ba2aea91a145fa46a5908af0bf3253db2b2a52d2352c86670d0755a455d2ca52364ead42961a27a51d150228d56bf1454ad0a9da3edd9094546d4b376630b05d986caa14b52953547e4294c4c214652d5358984ba7ab3226628eebb12e43abd378d9494c5352d53744d1b8bcb489a2e90c9d07) (k 7 15 0x4c65b134645ac450d4e44d850aae57d7d4b33957c389bbb83eaf44d91e852bc932e4a14b9014650d9b8a13764ec916aa29664badab085cad67a8ca622a5212d45091e59a632d46626242dd50452aaca8a82a14661a14298cdd2d2ae02db10b4e5ba21539558b33756ac52765093156e5a9b93149632514c588a16d1))))))))))
  · exact (br 108
(br 127
(br 137
(k 8 15 0x12a9aa1a98afc5db24b52628fa5207d28cb78c97ebb2669b9785fa1abb2458255c6bccd3fa1899a96b1afca725283244cf83c5455946332a4952a15d85da56b91f48960812ea114f194f51e4c982bb0a12e57645a16a30993057699a6e5e296aba8c98cfd33a1cb4284c95b946146b755898a848f2b4418fa0b27158cc9114a950a7a2d55ab708350a629e95a53d514fcc9b3898cb4c9ab99d7647d8356c6b16c2aca52b6324c65abb0e64c9154b447c6576cf13d4c65a5d58b16c838ca8daf1b15a868c935c8695abb28d6e4a896cf57919e6bc6464cc63721)
(br 133 (k 8 17 0x4bcb2cc44b94b46ea62ed1b4192625caa91f07b1831eea35e9697d564739066a5ea5d54b59ccfc988cb8f9434e4cd958accc63625ea319a9797ecb14a3a96b1b8ccb491ab213483a6eb8a844b5439d1945f8bf50a56c2c2939b685f96a5e98f0717a5aa6f2f14658d97234b451a6e65ae6aa2ac6bad4b3a5f372732d15515f4783996554bb9ca5ea1afe625d44fe7296a624fe6ea3b2c9fa7296c6c204bd575472f25e4bd375f98f078cc5497a6696a2a8d895a7ecb28c5057552546b9cbc9fa771b8cc245f9726498e608c75365e6b860a47332ad3f4bc9babe6b9573112f57d7f598a8a6cbd3748d5d25f558ca3f0d23e958a6a5b1b2fc4991541a46cb17e5aab4a38c86497ead25e9cc6692a885da7ecb1931b2966496599a47394be622334d55c91cbe1b21) (br 101 (br 145 (k 7 13 0x4f60f270d7a59355555e1469519485638b195f5593c6497a7a18f1950e6a98a8b1b06ba6b3949e333f066b1e3f2d1925686b4c4d78ca2f2125e14daaa0c5597e57ab4913264f0d0a1294af264c11428ca0eaa4347d50489464a1488c718eab6b93f2ac5f957191f42ad2a9aae67315) (br 141 (k 7 15 0x41ec298c54b092b0911a4f96222b4358e82456e62b6d2ab2435f14f50d2b5094b28d59486629ecb413f535cca3a58a315a93af8bb2bcad238a31ccb624cca1769312aa31ccad378732c439d8c4092aa319a935094127cb10a1baabe57a8c93558af31c52942b714a518e250aec53e2ab123e83ab5071915a1d6329e92ac9) (br 161 (k 6 11 0x979729ecb5394d4595554f64e3248b31e3f094c4286c2b69399895daac5452e4e9d8af9ba6a98a5e4de3e2fd378ac3452d7e64a4f17) (br 149 (k 6 12 0x4b53fa6836c9d3fb58cd9ca5f1912f84ca414b3135e33211469cad693c5c252bf4dcc984a7298c1ca9a4f1f) (k 8 20 0x1272729a91986a428fa5b6313949e32508bb22cc75f956932e69cac66389ca9b635ce4e8324296a9a8388aa5a90a4eaf24e49d06bb31ee69f93747cc708731ed72741c57a4e978cf2fcb71bc9f5d88fd1cc9ace67e1cb74598e8398c41d169398e13107578871be7e51c8359d7741cd7458af22c9f35d766388c8c9925f95643056a5a838c9925f9565310749d1f31b369d95673b1841d2718ca219f2741f0a4fede8bc642e5432d2d6cdaae4562e9798e49e0ebf1471accf93aad474b127a5890a3e9398c1b66cab11e45ceec645d2749d6c32612a2a729f89ec65179684f8fe3994649d174b5062e4b620cca15a4a8e641abc9b28c9f46c648491f4bd1796a7e2bccf93857a0cad0c656aec9b3f8b72b4e651a849ba7693a0e8b8a31575da8f2786afc4264e9fa7296b269753))))) (br 93 (k 8 16 0x12125a988ad4c49990a1b4d304436c62b69fc650d4c6a72f056d4d638ca5246643392528ba422726b94331182b98a8c124eaacbd373261b331212c7392b52f8ca132b12b508e23e96a5c855933a0c552198a7a142a33352f29651a43310fb3d9694d0f2669637309f2848d1983e578b1335061434b2e4ad23c8e30e8331ebf530b749cc758a9a2dcc7908a166a4c63881484bd2086fc58c741abea317228cb92b54aad92f49d3935cb98ad8e324c441c6498a85931b) (k 8 16 0x4bd0730422c9b52d7f3913950d7e26cb15ea0c1ed7e9aa728ca4245936ad2452b23246441d0e2a12a3a9075558e1ac71394ad7e5a98256b3c58a865696a67b5ca5ae6af9731532d57c6f998cf31e461ae6791b1948c6f0cf4cc996b95e5bad448c7f6b8b52a48d678cf4cd2f4895e56a85462dca31925eb5c5b946cf39839c64c92853348c6f11a378b72c4cd2bcad50a8cf62dca128c1cca35b97ad715246546c74193348c8c95a2e4cd2dccf5aa4650a8d163348333c4d906b731d271b0b1ce4b78ca124a494ab4a11398aae4a1a8249cc435d7256da463d7c254899ea7290a62c914227d721c67b2d0cf3986b93e4157caf518649452d41927198d86bc6c569822e6378918231e377715a60d0456a3660ac646ab)))))
(br 131
(br 145
(br 147 (k 7 18 0x5f9ec6b0b657d2c2fc835beee9785320ca3438ad92aaf31ca313835a1d2f19843abcc71f8872584bcfe5198f975bc51d6cc62b89928d9ecb0c7518cb1ed5f1b0af3d8b68d898a32b107958cf4b910a4b8f251ac6bf65a4c10d5a2b4a132cb95189c95abd33cb953894a629ca3b5121b633057edb25249a7b13) (br 141 (k 7 14 0x4654109bc953d504195412f64b314191a15e5e98e831d63363252a18cb869824691950ab49e97246a631d2c29884a9537d5064a1972cea7255348d8cce410e3cd2c5ecf450b364a1263f90eb333cdf32d2a32d0ac91979c95a2e4a12b63ab5) (k 8 16 0x2aa4696a955e4ad2e4a6aba2fa9d15f5308b2752a57b1eab19173452aa328ea4296aa2cc428cc72bc7a554521f4ad288c7a08c7205378c8aab02af216c711719328c715b454dcde515374ecaa95f535052e2bcdf32d932506e494c64949b1d172555614f4b96392524aad2e5bf2913731e829c8b08b1b7a74b0a9eb1d4c2f4af4a8ca52b1eaa295559e82b6aa50abcdf31c42d53408b1d254754539a28c94e58e9bacca2a6e2453963b2c58502525392f68a2453963a8e4a2d29cd553d18e9b8e7259889b17e58a96af1cc8b192c737c5f90ea98a2a9f0b54e969e864d85694665e31d62b3058d8d0649519489555fc58b0648dc5694655a49592a3b2ca38832b57a3d92546522a38684b95e6798e2e8d63cd9c5695e4c53b51566bf15e1ed5359b3426cc74c54faa94122e8e9ca8e5333)))
(br 100
(br 101 (k 7 17 0x4a53946c2b4b727c869d57e4e93349e5e9e933438f355614d2b1a4e9945693a4251932d940fa56dd4a4d46661e53d8da4e9cc94509334fd1b5b9822fc8756a143f92e4f9362370d0e641a5c9d2155a2367f0a8e2d4f21e669dac6a5a129fa5d6695) (k 8 18 0xad3044cd9a18c933590e4cc9eb719cdf0855b90d54b1ca5abc4990e26d7e8d84951d549825ac6d9e2e249c6d3f5bc4c3c99a139668f29b57a7e4dd3f4357e12647abc92a3aa963c2c13f3d8d2b2d56764ee324ee8e988c71cd7318f194f5412a663ce65e31d378494714bb0a6325868869d46512e956545d4cd4dad64be76beae69bc96522d53b8b85d4bd9ec942bca992b34871544643dd0531435296793b19f7757cde438a94993e4e5294c50d8ba5431a9521e4a669d48ca628ead63601cd2a9799cc799aaea595e2bd399fc6426e63d68baa5e5f99b3355d4b2bd51aaad647c94564d6ad69523e4a86c6d1d85894ccc24452e4a8eaa4b56790e2a5265bc6e26b3))
(br 140 (br 141 (k 7 13 0x31ab2cc5250b75e98f412673b0b165c2c98a6e584854968258d316369a9f2c69da82929d42145e97525a08719ea442e6ca4a97aa68832d67a92ab49d898a569aa08b72168f1353f5a9655053b46ce529) (br 133 (k 7 14 0x6f8f25d4b14bd965a93766898c35375f8ad5c98f3316223cc72747d5e95a5c9552151d59525328cb2b4b9378bd335063356a2044a90ac72e57f391364fc5520d66579392d41e53f98a9b0d4dd7e658a3cdd9a13f615d471535395c8672458f15) (k 8 17 0x16b08b52d6b31eaa4895a18e732f29f29272b1c5c45d1c9fa129385fcbc56a73170bf336d625b069fa5f479989f28f2f28e97ccc93b193949c97a2f33ad8b727ccf45cb1a72aa95594a8e978af8bccea6cb05fd5420c91aa92956acd6351e666f8972fcb51724eac6cb9c9339f8cf938588df59ccd3f1973949d26126244ad51d673316a6591f394dcec28e97a74a3ca456ae6664fc814cc99cbc33ae5298a933848df93c4c2467e2b69bcfdbe262a0a7e92a6f15a59371729bd2d3b0a39fd4e7254c48a3a790ad5f9625a996668ad4e5736326f3f9383acfd1d37c86c9e12db))) (br 90 (k 7 16 0xa0ce4a10b9194b74f68250a6266c6c282b94f5556dc9c57662a6a568e85b5b59f91e810ce47aa5614c6724c54b19452e63853893723cb953427c5d98d052a4dc6523c4092b17e6e47a56aa17f312e445a3695a276150c5413e6793a95515614f4a5a6eb905f9835593966ad6d94b2544ad54ad859272b627112aa2fc6dd1d2b47489d554246d5b09) (br 95 (br 137 (k 5 13 0x5b9271521224b618aa3a8109da5e6795b5551d2b5cd6999a4f2912b8aa2256a3ab9) (br 133 (k 7 15 0x4352b0b9988754c6aa51e4a51e6e5148150d414dd0613fb0a04c72e5734de568e8a34fc544fc31c5758d2aaed566256a9295a2e525318e859a6265257555053792ce421aaf21c5790f4758ca39648327c5cce62a958aaaa29ca04aaaa298c3495b1d734de4b33) (k 8 17 0x27f3b1274fe77735ad8324e31e1286a2b632c75b24e9f84993f2731e5753093a0ee630715b18df49d3fa9d2ca384fd1c92a1293ced2faa892a128ad56e613e56d56d2495174ad394c509456962ab15a0ccc4e49ca4a8b426964a42e5631552d096f85ca6f6314d5350e7e25240a0c1e4c1a99cc27f55a9e4c6321ab7a825053b9b9155cd8c25e6e1feaa93282a5d0e4edb28e978de498cf95a2eaf893a7ccfa5a8c4a676a1a96848971ec871fe7e09f4d916a5c5414b4ee5e349d5390f658a0c58a52ad27eaa4ec9fb9c9517136b58d694a2f37098a6d4b8ad0666b3))) (k 7 17 0x36c63117a5a0c6da6c9311736e96b312765cec24d964d96e272cb8bcccaba9663898c567e2e46598263c950d45e670b0492b636459465b91e46e6e9388ea5e92a4e7315e5bca449579426c6c2a56b8a3a4ad1d9895b1b0f25c5474ad2a37d275888ec6c9749db697cdc92a624c62a256a3a8b2552531426834b6585854da0961a3a57154351d04fd062a95d2d722128e99e8dacca92164dabd9aa1))))))
(br 132
(br 86 (br 140 (k 6 13 0x2aa42b2a4ae6a16b8bc34abba90d556c2cb117a993a3e97e26735194852553b86a6f2f16644b7c32e5e8f89ba5f752d595556174d0649076f2de6f97639a4c679a90a32d2a2cd6a1434d528fb1b) (k 8 16 0x44eaa590c4455b5854d5491424ad0b2c341a2aea27b1321ca3528a1293419a82f917412352a4744ac7c9ac4ed24ad1d46d0b47ebe19667c9cbb2ae88c4d0baaaac49d174bd969d976476161825992eb113532a83212168710a4ba555612ebb33d1a13c4bd968da163b91a9399e870b35d8a565ac5433712f25cb35d89e9a455d2c4854b8d9669790f375559e2cca72accf60ad42ee76a385da8eb1d2d5f8b8a5c35294de5e4de56435460cf306aa50a872b5593350555599351be97c34b096e88aae2655488a5e95cdc9baae16bf2969d8f62544b96667c5c4ba7e3f9bf2f26a42aab2765894ccd1745917499334ed365584acf4a28328ea879a92b0d8d8c133e5612e67a4c4baac4ba5e43636b3898a0db5455e51d55616c9)) (br 134 (k 8 20 0x16327cd751cbb28a4a9135592e0da4ecd5451d46f97a53a569613250a9e4d93b355d465a5475cd9451547524295c88599071b50c4aa97330959ea4313c384ecd5451d459a265ea56e6be86092acb2ad13afb2465a768996e469764ccbb44d935522649d3f4ec8bccc5fd764eec6a39932f44e9623b2f28d3b2ad13af927455294d51daaafc54cb724f3b45ca5cbc5097f436591749e6627d3b4742f49d9a8ea4ab248d23aa18dcdc16ea5a4f2f6d897cd549176aba1561556662042ed1d50a14a4abab0aaa75244950ab4ab2445d35a594690a5e9d658db6f8a599ead94da9a7f3549d374cc4a9922ecd73266b2f4ec6766b655843252b3d4863719) (br 140 (k 8 17 0x24299c4c2ec95334b52c4bda99532c33f55d274782ece7535b93a2dd8e9bcbc6d96f4d0ab22b372da9aad3b14288aa145dce88aaab4147517c490b2af17ba8bb0e22936d4f495bab135331cbf978a55951523e97d04baaca52d249fa96a0d56c207e39d2d272772f1af0b24e9fa1697b6e9acb0ab25f3b6588acb5215053b4be1623cab6d91522aaacfe562c28f27626df157bb9624f8ada84c92d495ba85aae34bce8855f44dd4f8add68203a95b42a84b12d495ba8b3cecd6da5d59d1c589b295b1424add5b1b4842b3b355d4a55f5659089aa4e8f8cb97a776314a388fa4d542bb26a2a8b12250a5e93a1656ad712fa98c2ca99ec9a68a6d8c91166bb0a6acc9f2f4b54ab24d79e89b8bd97c5499ab697d945a6769b8c997d36c31b) (br 158 (k 6 13 0x4c9224697a669944551424556a50cb26ebd5592b1657e13f8da264fd964baac0d4718d83565932b31bebd29d92444a325d6a95026592a0acca728cb14a95346d11554ca25d4a7d) (br 74 (k 5 8 0x16a5fd055117f2926aba8cbb08cb42e9a44d1f4c9414d5be4dcbf2d62355) (br 170 (k 6 11 0xbb35caf2ccab2fc49d1544c96a9aa5c2d7659842e2b2b5f89764b7c26d618f94f5364e9597ecb22a8ea3eb7) (k 8 20 0x85a272d30a44d4735d1d1a93551d1d32aac4d234334bd3290aa2afc192816b46d526c228a595452d65b9903596a6e8125b5d09aa8b2d505764f92d4ddaec6a3b49dab5238adab4acad158d5f4c94b4b292b37e5aca91b37e8b991374c96551ec3493285062a40a9b996b42962b5d11e42d564ea6f49ce8a2e64455742d41646aa5ced242c945a4997224ad3726f0b2569bc6c4399a6dc7c2eb2d4ed378ba3e55d4d93842f159d8ed270aa11b557585a293719d5d54d50ad385134b52fe93792d6afa16a394be2aca4569ad6b0aacaa294a82ae8a0cd4226855091b752836510b452ca9aa8a6511a609d459a86a6ad6936d1426089b93aa1428a152aca7d)))))))
(br 133
(br 159
(br 150 (k 7 14 0x294257614bccac2a847d09a58511328fa2ec7551d1dc2ae42fcea5d9115a63a44e5612b6fd854d32cb0cbd695654355132326c2585824ad1da18bf17f614ac351044d172591948ea247d888bf5852b1f6733122a5a8bb2fcc79785cd54a5172b52fe2213a751945099b152d5be13a66d54652eaa54559719) (br 155 (k 6 11 0x555654c51d153bac6460d5350d6555d961b6b3a973188983150cd36f6632746c19392d4c9a191d91c6c304918aa568ea3333) (br 100 (k 6 11 0x5151f5651b4c45f99a8dc7539145568a5d25c1c2b523e92a5d54548e1a98c842ec9d31cab6f92151d962ccb597a3719) (br 140 (k 7 17 0x2b4cd2745c9224e99a7518e55a365ca1a90a9a2ef39246ea952da652944a8aa669b65865ea5857a8e638bf559b7232ec4b8ad4aa8c256ea6dace9317f136f94a16151cbcaead2bab7c436eaae93aad99d541568555465255be88a37850b92148f9c939aba9a2e4c723e5e434b912ec72adbe8dc548d88ddbc3b24cad5c8955e99a2e57eb5) (k 8 20 0xb3254a1474ad0a4b7d434c63a4c50d4bd2b8889759c872aac751c5561a4098e672c2b8a63330899deee63cad1d8a93118f2b4767214598a1aa4a34b5909152729589759d4788ae450a2a47511aac34ab2aac7cd91112faaae2a3c54ad4752b23b334e4a2a1a5696b21c38586ab311568ece4287558a95a8eccc2ae628695b21beafc4e57f6917625ea6c5497ce4ad27256c857e509212b56b4b292b4945a8a9a21a554b544e92df8ea3612a515615357295b7e224754958672554284b960511aaa9b614e62a11b0d90c8c55549225be8da7223cab53e2a5856b4bd1b3051d989492564341)))))
(br 150
(br 140 (k 7 13 0x1334bd574ec5e9224e8b331cbb2fcf62e8cf110bb58e5e89a3cb18bb294af668af2e51b6d9563357e2952590b2c296974c55b328ea235398a8a12f64a2e49d2ad1b5ab7c28497aaaca0f248af4b98a84097a3aae47d528832ac419f4792949113489334a192850acc972956aa3) (br 146 (k 8 19 0x63d25314b93164a6c649dd2b03758d13a4859b4e992f45daa58e9bafc5f8af334bd27d9227d2e4ac99244c9174555588331d4a8908948ca96485e95e54b1c44a057e559041f4a9648132a32a58e9b9f57e5593426d2e209923ba562ac66b244fa5d12590c933459889a04cd485464fa6ebf4c87d1b5824885193ebf1e57a2f5567102ec8f244c760a94cd14a44af466abc4c9224497a66acd2e19659b5c91226c111e3baecbd55831d374ca22b30995d966ab1327d224bd3357e651462c3152574d137310c5c1115492fea6a2a811316de14a35d889aec8728d565489b28c895985909a2e8ca1971259a05592a59a28a4aec24f945a4a05372ad7e2cc409568dc8d3133592a1) (br 152 (k 8 19 0x2228da9ab55945c9331516a451326697a26c8f4acb92fd6a3a8b95268a3529422a9b1af2b2fc5c99aa88d56a52e7426469b08b5274b92f44557622a6a73550bf5a932aa90422a9b4ad6a1b5724d0da5a89ca36ceae4c92d51a529645845d6fa728d9821e488a3490a64e26512bb08a5af622a68b9264cd2f62a19a89996ca35c832354a8917a328ea2fc6d2e4bd25e2a25d4a7d08a5283a8ca66aca3694a8ad845d265be2bb612654b28e862d69a19464914591b636a1) (k 8 16 0x614bd0b32fd8265a5e751544d1945ea9452a9a28cdf2ec8f22695a6f1512b32a8b6519aa5b0a847d16a2aac28a8b56d44dd2b8aa8a52acb611a9130bb36862a29025ea9515524ca2954518252a8b49268fa26ebb35c9f01aaeaa56fa9a6099749c2ae46392e5781254952a2a8d48cab2fc976f8b525d394bd1e2d4c72fc9751852a2a8d1d49d65961524a4d5cb0a9289a97432c2a2a6f2f19a4ed35424dc9597e32ae4fb55))))
(br 138
(br 80 (k 7 14 0xca39b2d2f26486b7c6fa5e5191e2334735ca325d962d4d748ccb14640afcce4cd7f55d435352f4949918d8c869596669a37cd7334cb28ca52acb19288691e9b957314c9e44794a54946559ae589665a99a246df4cca35ca2c6f91e5051965a3a586464ca9a33440956bf92866aaecb23e6eaf25e4766e586468c94114b58a5f375d96a2cc9baec914759a2469bd859d1af4d475731b) (br 140 (k 7 13 0x2c489254c72fc4195642c6c9c8c7928c797a3c2cdb65da5e5347108357a365d8cca797c4aa42c2c95624dcc758d1b66985434955cb2c5598e4b97e4c541534d6ce5722e48327cbb2ad7a6691b5ab7c1165791e8e2d48d2ad4babace4351b55cce2d4b93350e2ad8e19c989e52ea3) (k 8 18 0x2873146d2112a5cce44763632c993054b579762bc979e4c14bcdc60892a428ea6e892726598e950bd2a64a8ed5498a72b955d040f2994090a369626697a54892a562caad372aa95b1d2a14192b1c60cdcfa16641d1c9f4ad1215f3710e3ba6eab2728ea562beaa5db1e624cc9ccc52b4bc97a5711185aab2d373057251d455c561296b8ccc4f83dc95434be97315a42654d0dfc3d865e584bd6057992d553786afc4095550732c28b7af6a593352e9f550cd2fe4a95d8d134a9391e44aae288d54e22c7553e8b1d0579534a3d857f4ad122a634d5511222d7282b4c752b26e95ce57235c2f4c7304bf1828d99a5ea1d861b230d7a597e2637d59ccd22cbf4a899254cab684092aa32569ba3c1b559c28b2409c42ca7240b0572b5)))
(br 144 (br 140 (k 6 10 0x2ec659665a9765faac4cd965996a66a5e9d0ad5d96a4959a64c6c428ea4ac344eaca4acc91e52a928bab2ca312f2546d4ac7) (k 8 17 0x56aec2630d1328692b91204ab514ca434b2a8b31469450ca388fa44c941f64ab1254f249498c34812729daac58d4792ab6a488d3366345be82ce1a6529a230e4b8a727b24a4bd66ade652bb9afc52d85a292a4ce1a09756a96b30fa568c725b064a2bcbb2ac4aace6206112d6660c950d1324292a3b91b31d290d11b52d660d44b60c9455a3731cd96d254515661f4bfab5832512a3a96592a8b31c88515662ad832525e99c345597f2556731c3931262a4a977f0969ce548d1defa515756147d25499c34334955fd66608963bc96e6c90ca5fa56226c112ec92fd5a4aad45a9455d4a54ad124e551328fa4e54d46d2a569512ea85195452a29586c8c55a3630a2aaca5a8caab14ac7a48fa4a8659625d97e59982ab3264b41)) (br 141 (k 8 15 0x4c4639761af515853991923564f21ae63aaeaba09594e47712e6e17659a626bd04439ae3bc8d37508cd035599233d8be25a54aca24790b312d2b31117a5b05932523a50d3123b3755850c951d4c6462b34525525475930d0ad2ed1d9ba72294952b4b91e49ca36465e4952b56b1104a99b3b1aeb4cdc5acbe9a9989529435cbba6ad50d594b2da66253491d05374ce4a2cab34c55348c5e96b4d29ea9c967319) (br 162 (k 6 16 0x3265855352646a6c9541057af4812a45255a38acc9b97e64a82c192972a6ce45ea929cb0b312aa9b86bb0eb1a8f6153d254dca6cc54991961535699794b4de2e8ec3417ab95766311) (br 165 (k 7 12 0x15aa9946609939bc94b0aa6a4c8c6053b92ae2b4ab34d0c73253792cc5412d24c5be92c6455565b798e556a69b88b146b30bfbea6ea0992c12c6a4ac251ea723929550c94a97aa4c96625f4aba8f8f232c723298a873754e2339) (k 8 20 0x14d22c19a5d992b348d963d91e51abcc714db992653646df0db4ba5e91d8c17eaf22ca315ec75993732541608aaad654d49b18adc0dd5bb2a69be7cdb91c94b296aaa937334db5664b310974ddb64de5e556b21724296b19bac445d946588db928b1afca3b287d2b45debb6d496ea66c7432eaa448cb4bcad5994a2bb2f37c51d67aaa5f4f918aeb7d6b2ab39988918a1557029ca044c4aace52b2ed7e3c9234c592c708131e4719246262a6d6519cc94d464f2609613051948eeb3792853c85a4c8d1317591aaa48d929bc9492cc448eaab49be98c661a4e54127331273698eccc5a632aca3a92982a0a9a55461dab22d6397c651d564ac9826dc967357063c8cbf54c60a9e91cde4aa08524cd5659248eaaa0c954d9c84cd8e478a9cce6e55c96620ca3c9432559459e46b4d553786a2351))))))))
(br 145
(br 138 (k 7 13 0x25ea6d54a6a8aa59451665497a75aad842f45e88d60b7355b0a449a9225e88d2a4bd33ec2d70a15551931345536c3471454d6c371161aa9ae265236908d254a12a5062c9553a8c1489af2928a3a9af21) (br 144 (k 7 13 0x525510c94685f996304f653a344494ec9568c116331a7ea8ab4ca324eb450ad2a4b15f8ab2a4b146d8e1948c8f61e8caad2349d265962358215a8ea8ed2a35b90c131b03911e68a8519214e8d1eeea588ad35cc9aea521ed2f2c69a98aa295) (br 141 (k 7 13 0x183194b3304bd5ac32d625997a49582bfa228ca442f4c6b58a1ac5531ed56232cb5091aad0af2a4bd419726791a11b852a556d70a133cb9a88b998c742b6a9dd5459eace5169697969495459884a8cb3d5854d4c632c9) (br 147 (k 7 17 0x16b13b1150c6f93288e352f32650aa2444df4bd4d305b653556658c14452f14298b6ccb4515b88a9217ed22673250cab476a21ec6954d2fc682f8929daa3111c4c14bd4da28aac4455a276b27a6da8b434bcca3325f5f545ca95436d1388ad652e8632d4b36e8a46531979d498ae294aa22b69a36ca8a62cba29828529a9e9292a3112654daaa548e82f3674f597514c4c1b586dd4cb1a6833d265f35) (k 8 15 0xbd0a1306d7ae4a3438ad284a3378f6cb196931263d942b30b92f5462b57e2d68b5f5535467a50c8d1ed53a5aac598a92cca345a971314b928f618e6b99f255193549448a8d822647b304508d751e92a318235d4951da43d90b1997847487639928b9ec936f89e8ba4aab49d28caf10a9888515e65a294b9a955a686192ac451525329622c49e554c93d9672ce5195d58e0ec78916ba8a4a98c755317ea48fb2f658bf2346f8bd92a5e752a2b1842a7a762aa9725f670870294ab4a8a631d25e5ea45b733)))))
(br 140 (k 8 19 0x512fe5f1525f21162bb8f64faa697c9d171114be4f3b04b97f2f45d6e12f2f518bf45d1f6f8085295994bad93d67a631722a6fc9c5091a5c9624289dcfd155f8cf2cd5b8bcbd9626a3a90acb37c8a99e32cad458aa4556933cf2456c622a9ae2cd758d3b9fcbd275dccc4ba3e448af598b7584ad67a6211117ecb4b8aa2e51298d8c536aac290a792be4e5341f475235724a9225ecbd1f8a83aab642db2ca64a764bc6b993530af5d9ae64cfd3b091324352c4551749d256ea225815b57717531ce83b1456f4293f56d5b4b9aa221e42ed6332cc7baa1458eea4526a5515b952eb8525e98d9450ae249ec71513e56a5452cdf49d2ac9a6a424d589445696152115a589937516356ae22ccc72f4ab64a567b1b) (br 100 (k 8 17 0xb350e5f2145c0f6ab9234329648d4caca5e94a42a5ced972713b1ed6952e5e57a2e25535122599825f92e6fcbc4b9be90c7c5694257c9d960a5d864a8e92594a432f26aa292b174c51645d214984a52159cbd314d8a112594a432f26b175dccc5396e49897a77555942ccbb97cd44acf51d2eaa4a97250954965e46a3b294c66652cab93851e4a60a874b4a4df476431316f9aa8aa6925acaf227ebbced2f4d54d4f6964d54d4f6e24d54d4f4b8d166e0612855a37cbbba98137d6f2eec33513d4be6ac894225f35b0aeab2d34b0ae345476d22c22649a5097b352545d27b452d38d988691ec8d4bc9ed346468a9ec76431b) (br 95 (k 8 14 0x9fa5d1c639be3994650ec72f14b93d4ca9a8654d6b474c3982306875526f6309f4bd47a98734bec6a1d2e4e166a1d2c17743a5c9d5f90b6c8eabe304631bcbd8c63794d49a8f551829faac8eaaadb0b5aecabbba8e37a5e6dd2e4f3b29a94aa6a3a7628e9dd46aa5351d32e6e1825962aa6d54454c12ea56d36aa9fca4556528eda449527576aab4d25212aab1a3b5f97ccc304b732d6b2e2b4a2aa3d2e664cca331aa3b2e4e32ebf17088a0e8e49d335694745d762ed7b52c4459e5ed4b2ae7e60c9c49cb7679829fccc6da8e51e4e99ae22dcdf3065315aa89accd4b0a1aac9d15b486099e9fa63330a3a3ac637e3b212aaa5ae2a3c56bf13) (k 8 17 0xdb93a765354b5c5692c6b8a8b594763697aec4dae467a2a4553633d5acb1174bd96499365d833997274bdb6126318de32db72745e76971152e69ea8727a58b1a86112c12e697276d8ad284a75d827b6354d43658ad4f57644543b9c9d3f9d9212769fa6b5914590ab298aa635e6a8894446942a950c67966aca622ecad35e9a27e22285a59a8c8b12bcae3454c5254d63b3715950e6a8886b93f352e34d9ba3b698d846d5a50972bb236d7898db2c65693e2b3351533b5351d9bc6d13af830aa1d2d3d1dd960912355a5cb04cf6dc9c9bc5493c4eaaab)))))))))
(br 132
(br 137
(br 90
(br 141 (k 7 14 0x16da0a222853b9ab157912f47d3b4acad25682a8a236118a4aad33d18a1698f9273d56af212b3db0b2433cb336ccd498a6b3ca0b5ccd508a35eaae2ec67976ad9dc6452d1f23f3d29765a092747e2a33e32a8a7625f3d88893aec6733c93a5e99b5cad3069a4ee42dd) (br 85 (k 6 13 0xcf28c7f2ec93222264c12de5a9d8b78f93d5b56f62e4295936dd2865b9274846d88a0ec51164b96e2dd46b0a54505575ba0f19) (br 78 (k 7 15 0xa6a22a122250e6aad2543692add1ba5095a204adc28dd284da284ada497a4ad844bcb741d1150860a046d6e9496155a9092bb50b750d115d888aecdb93839ccc8aa8c6ba5ca497abbb0e9c5555a329ba3697a4a8a31ba88aeea7992964ba4e2b543445760cb2f2dca10dadd2b4bd256c38b11ea1afeb5ac2ab84a95ac333cbd888bd83893b0cdb29ccf60dbc889558388fa4f494855a53585485bb7d) (br 71 (k 6 17 0x67986a30c354d464ba1645cfc455634fe5ea1a2295911282829ba38cbd4945c97a928bced3d2b4132a4cfd6397c652bb0aec49987270bb93a768fa5a376c37d0c39fa4e12f1150d776f) (k 8 19 0x4b475509ba9e92b2f07196a929ea5e8f92b110c399a570725e9e9ba4aa649586e986bb2a65ead15ac10ab8b72b4d546bd89aa8d0b26cc3a58932dcc328e7e0b69f92f2f2571150d7636c96a6a53942a4a3256a064e52c2065e56a22a1aec374c535e5a95a8c67926305b661c9c222564dab685a8d7b18651cfc5696ea6a862dcc52b519bdaec56a0e60c9c3e5245937519192ad3044ad0b51a4e464ad3157673168974ac4da56a322256a8695aec50a928c95a62c9c76216a35ec51cfc4d50b519874b1b661c9c9796ea1a22bb24d4c9e98256a3e9692b5053f4f53b47d2da9df41329ecb51f88982839272eea76f22a66a963052e5d849cfd4b30c6d987272eea665)))))
(br 102 (k 8 19 0x256df4fd272ed4341c4f5552865a8285da7e93aaf2f2de321b5924144c96f19324c1168a35cc9fa4e9755d4b1d82ccc39796f194f44ae5ac524895992df4fd4b49c2d3194f4c59796ebb2b96b55c855354341cc132d4c2951533b2d47d42aa84b51f2f41cdf8ca7a47d2a12e5da3d07304ca99d844b4c9a992b25660c141352b50cb4c9556c29e92a811494d5211f465226324ad070f4c90a397aed424aa74b0aaa4ac50a6a6292b552ed7e5565a2846525593290a6af5574ee3246592166952af199e98b1b) (br 111 (k 8 16 0x35cbd25286b0c4b94ab4a7e83b144f84bced5f538975b8a92b456b05862761655c91485364fd2127a90d34c15db241ae95aaa32b0c51aecc9146bd525422f4c99e81cd2e6494353142652aa649432962cb45d9668d91b20d6e2dcbb648bb2dcb16d89da9aa0a5f6161c649685d946c536c6295ac1324c3a98a4cb51949efa4b5194bec215256b0cdb2ecc93053a1925295abb2a4db2ccc140c14b199296955958c54ad5514a6497a54cf48914a9aaaaad9484bd16ad2ee1abf) (br 96 (k 8 16 0x122ab994629446290a8aa344f54952aea8aa6a47d8b4114a1773b15a41c7d1162a6b6910d52b2aba9499aa2a62d7c16e3e888ef5508ad5cee314d22ae9ac356d3150a26a8ba4eaba5f0d5869231494d5622bf14a25cea215354551228c975f4bf2aeab2ab2962cb44845b5d92256890d05695852db88b7cb521b1a5625a8fa4f5325b6124eab13ba6ac30dba91147c445575865a0c59920652a09d6aa23442a7c5b92e892449925aa3628bd10d4cd2949d7b4156555282850a1d4e829492997cb4aac7e2add13e48a8e958b0d053d4d55a2a655afab0cf515505ba4b5552bb3d4d57d2229aaad8b050ea558ca21555415ba2668dcec8547cbd5691f4d61ac9) (br 81 (k 7 17 0x10519ebf0ab4359eb72c44f92256af42852d08aab5b95a58b5c4a95a2ae1ac30a96b99e619492f55a4a553436864cd170d7a1a929ecb5194aec203ad8542489325295a5ea044f97a85986a9a3c2f5494d542828fa569ba9d0bd6e8dd4f4c59697f291292f5ba5fc365e24f7525255b3c55afc54b5c50a0ac3252c5888bd35c5b849af48daf8934459e1be5edd0a16bc6636bb) (br 78 (k 6 14 0x12e55a0ab725a90b24b10fec32f453666909224ed294cd2150d7f568adb085b9229993238d84dd20a9a9baad4a50d979192b50d36cc9122dd23333486361ba52da4911f471525212b622bb) (br 75 (k 7 17 0x755949541566859364f95653b24db2c4d716ecf21abf26627eb0a4e8f2b5331330d4a65e4849fa428f2ad6e4648a9193771a911355947924542499671fe77690d78c8c564ccc498d23bacb218d8b4cb447cbca5ca46ea9a9ec6c56c8622bb) (k 8 16 0x1114bd070ab619b66b9212452f64a2c618c383a5e88c9c2eaaaab4b7948ad374b786ccc2ad6e58850b6d7a35c75215931b0bd938bd948a54d642998bd4ee86b092124413fa6b74c986ccc29a64c36668ca57615b8ad0b656d4cb70ca8a961b496949c6e16c832a28ca7a56d852224e83282829ba5b3fa3c3151e56ca415aa1a097e23dbb0d979534bc62cb496a3c3f8c596b1b290f6ab25a4095694a445098b6917e31557218882dd4256a7a628a16ba4f41161a098ab3d7c5685095256c9c6759cd73f849936b735e662c659d053d4453b488d790b745ba4e49d9e2f5af191212456e93b2636bb))))))))
(br 96
(br 110
(br 141 (k 7 16 0x50ca9558b7a59164d9667fa166b1363fcd76709ca53173fd6655a16870bb328bb30ad2ced1742d0a2a8ea6292b5ac84324ad5996e4ec5995a54af5115dcbc908b32dec63a8a1a3eb31dc8f3167218b4f50c54cf5762ee56db03e903151d4b55e9158895ea3) (br 133 (k 6 14 0x9ea6f2d28a314c75169252511b685fa665198f43b3ab6a79459ec8458537998bb22e86abc5c5865a9bc549fa662ed3317ec7a19153e8bb62cac4b8ab639b71f) (br 109 (k 7 15 0xeebb1fc9752d574fc868a1a0c711f69e2a74f3b87524547448a1aad295fa7b272529da5aa1a7aa4a42314a1a24bf4f64f3313951cbb599069390db1ab64353d999272be871713349d8d4f9064f477aa9574bd43a39334f6731f0ab4364e94a2f072662acbf30c679389f5d862a87112f5472b) (k 8 16 0x97a0a5fc5d0d16352d3f979572128b29105316421ad23270a72dd769fa96638c2a0a6528e892b494cf64e31d3f55d4b2525bd7d4a67aa4aaaa5a1b279d822677279b893c85054bd3d14590a0a97cec97d4c4ed5e458ff4b8f88728d154be0ec31075796e5a93a4852956857c146b25a57afd6620ab34d896b0d4621aa1a929ecbc26cc927d7e90a0b175dccc49d0a3ba7e2d8fe20d6350d536387b54d6e1bcb7091a1b3aa71c4770d64f91abf2b45fd54979f453922c55d8415152d622ab2f5461f4a34d9114a5211565195a53d0c5395a59129a5a7a82d5493a6629cb763c7d872b))))
(br 134 (br 100 (k 6 11 0x52d274f4bf505210ad1665e45d1f3297e0b39190d14a097e908bf4868a555d452d0e4a57e9ed540cfb3916cb2bd0e9d89ec6d2f3597f35) (k 7 20 0xcb4ec97aec486e31b11b15a5da8f3b22db950cca4ecff4a51a08b6a6431f455354a53f2dcb1a533b41cffa089da4f1bbe84fa4e5db6cff41ca0c6ed215a4fc6d073febe13b6594f27aa8554ad9db2cbb2e22833b4d6c71b9baac505374295e1378ba52a6a82afa5f3358d9609f978bb8b9fecba18a69915f48d13e96aaa82bb9d9561a4af59893a0c93a5ea0aec5da4e83a7db6bf)) (br 98 (br 141 (k 6 14 0x11f55caf4596e9dd04959449088a36a34c2abb7d141569776911238b82ceb52c8939bcac35f2825153523d3e56b1a95a72bead252d0b28ebeb526623e88aaec646a729593942d6b37) (k 8 17 0x13f0fe67aa7270992347b398b5a1906c70bf2ace61326f1ecb72ad06414aba9845caf4693e4cafd0524e9baae86bb0a54a4af5fa5a82ccc7f91e29236c455657a8c5148f8ba527f882c7c56e6e83c5d2999acc5a92e25c52afe8a1433b87e42c9d1f41d5628cab25d0547852afc5d93eab94b6c978a3679372cc5728c8f8b8cf27d41a9a766d890acca324ebcaaa88a7a5e642a514a4cac495a249b9fead8284e64e83146ad24ea1a6e9f3fd071274a6fac9a772b55b2c6392d2fcab31d45a4af2416da31cffb3891ada9e9e85198e5397e5a95617ea32eca72d4d32d18e6fcec55a1463956cb958bf4e5374ac4af0b2d88831e0a2896a3792eb320ccb36cab8f8abcb4b51468292e5aa3c57af65da6647cde2f0b)) (br 68 (k 7 13 0x3d234659fe99a5e9aa568891f4bd2bb0c142b51a07d2fd2db2c841074555af45fa8a488ab3354595e14ca28e95a82ab252bf9a8974d4ea27c9111f2b1529ad1c5d095e14da2ca6a65127aeb824ad0254a349aab60b3d12d14b32d95454d55626e459469f4ed0b2b4ab36d2e28a650e642d566da1493cd57f49) (br 86 (br 170 (k 7 16 0x2bd3b47d291173fd43439624f5394cd353fd1149e0a27d7ecb0cf2be665aa2294a6c65a8c54d3b50e4e88a3eab09bafd058b93b679fe55a5288aec49e869b9052c6769a8b149e668390528d0788a52c30b16199e5f936518a32fcc92bf05658bf2ad772b) (k 8 19 0x1338fa5688a376d5f42797fb5159445354f53b829925af044f60a2fd6a52e745a94a4442ccf60ba927225688a6a9e93b053249ea6a88ad4bf1354f60bb5e0b5241082acd431f676415968f9c42d63632caf90a224148dd0c5aa2282acc5d66a529f67b9116a20a752747d214822362467b431f41f67ab359f2241535574e385256414cb5155d90a229aa528d8295576923452a6abf12ba58b29a97eb51965aa6a5fb241ea6a5aa8b059ede41456496a87156ba97432ee2c290b40a569ec163e193454f4ab294b528e361575fd142ce8ac92d421695aaf71a2c155d1574ee8a5a99982ce62e17e8529653610ab5f4ca2aed22ccbaaad1a4d6822429bccc58e8a55aa64fd3355d2f9ba830b2169bcad6a0a5d157546ad25aa829bd0c5a9649a9f45aa6a88acd7f49)) (k 6 13 0x1043112ebd11bc8c854905940d5453832992a09b5a55d5564b97f352aa4d66e4697e5518e17a65aaa83164bb5583bafc8f468bb5552ea52aa9b90b32d925551a75))))))
(br 153
(br 131
(k 8 17 0x3896ecd33c9da6ac926e4e937668b733d8f192332f15e6793a9798f0d1925793a6385bd55373159b2919a6397b1526e6393b275534dc5ce769ab1e3231ca95165e2bc9d4bca98687317e56d0e4aabc51d7e549ba8b2449d1929b90acd2765995e6e97ac7948a117e8cd550d3762ac32f62750da584668e97a2c97987a9d6c9b61a8ca0a52375358acac638acb24c533e8233459b1ccf8ca6e6e8c7334cf4651751c6c284bf30e6e8c91b0a99631730d1549eaa9ccdc9bb1e4396e61ad69dc6445d0e3ca7ac922e61afd5e2b2554a166c64c94e941519192fd8ecb)
(br 101
(br 99 (k 6 9 0x2953f18a2ecb38c8a697694ade6e970b79b9158ca0c4e52f8c92a4ad8b0514a85ad64aebe49a76bf) (br 102 (k 6 10 0x15759d2712a4495562a925552b47543371428098a9ecb454d7d4e89db09754566e28637191552953f4554d9b95540652bf09aa75378c98b05) (k 8 17 0x3cac4ad13756a8a5898b0514a408a54f9364c8932655abf166c90e62d8fe434812f4f21cc8342a845548c9775f1274a6834b23b3750915465062168ba8450a64c59688ac5c8bc2d7e53569455458294d4fcb364abc5d88ba2abba286497ebb86a528da2c2ed42284de22a67c65062865a166af64a448092a2331d5550135d420ea449437520b450f44a97e82a1491568852b59213f6956d3f6282fe5eb7a4f0d4dc8ca6e9ea431b1274866e4652748502869218d96497a425fca5769715a5da422ed423c89aa36b0d649aa2b4b4844b8f22856290aee32176a12f65a4bc79484a58f290abcad255921429cd2456aec5daae97c660a9d03cb3d0b27c6f8ca5a4b873284995f94525e0a11550c652d20d052fd5ea3)))
(br 141 (k 8 15 0x33c86a86959aebb2bccd0a0c553f56d9a6b8bb6789b2ccd720d8f190a5958ad9ea0222aad966cd35c9d96ec7166cf2b6324acad4046395a67c66beb510d4656e6b99e334af15a5bd056959862a32974fd4d26ccf2cd765a48ccfe16c90b72d5525e98a6ba161164b92659ad5b64e8bd35cc5518ad35c51b14c957849a3e57acc5357a57a8c9ea870b6390d56d1936c5b9033d484509c486a321dc97465b64ee42850ba90ab45492616eb3c354231c4b936b75ea8d76dd0dd35c456828ea16c718e56b3d362ae5097b0b17b1733d662b45b95abd284cf0cd85abe67dcd7737) (br 91 (k 8 16 0x9d4342bca9a5a76669cc8a9126eb1c54ce645a8a50cdd94a1a63cbc8aa861494f4e662d4c1ec9733e2e8a98b4509d25c9b6e8c38c8c564c34c7b0264a76404c596ca462b1e5e48517455397faec6e8c79f8dd454c9a7e52a2b435dcacaaa924551f535216ea5a828dd286fa808376bf1fa989d2034da292d25cbf948dd25cbb464bf86b6c7fa52528e64e82da3e2b4bf509ccff274649b65fa5d523fccd275461064bc7c8fcbd8eb3) (br 86 (k 8 17 0x8917ccf4fc7f2d44bd172d8f69d84a9ecfeb30b5618b3374bf27d9224c9f225ae62a2c5a9ae5e99e9120a6196a9b1926b98a5ea5c24eb5619ae64a7424ea2ad5865ea8c8b8a5a7254c5e867fa9a2d6af916abd0ca6a8644c9d8651936af4ac8e93a8c94690a7e9788ca7e90a5eb35a94a6ea9b0b054cbf66e2e93d24854ed9e2fca32f5ba464dd1ae4ba4e86a8a7fd245159e4358a61cecbd978bf28c80a1a9eabe8ca528ecbec23149fb0c2bdbaada7ed71296e9629baf68626e9e9fe86c9c9bca69abb) (br 151 (br 66 (k 6 11 0x813fd4233e1a6b98abb26c669fe4ec2c17e62c9d6702d869027fa5c62c5cd75d90d464bf61a16a3) (br 61 (k 6 18 0xb318a50aec86b6c1bb4f435195853d27ac52cc50afc93a2fc527a5fa9682edc1dc9745d43a918e8be6d76466029c88ccb63aa3) (br 56 (k 6 9 0x11f63acc9b274cd0c5348b650a1abb19a4ea1adb20a0d2c54f4dd96866cb4b6434ee2eccf314bf33542a3) (k 8 20 0x3fcc758d0b27428f755d90b418bb20ec61d5ae2b77580a3a292ab9dc692f78a287622c2bb35c96a33014773a352328692d286c38929235e1a9e886aecd71aa034d1013157aa4ce47fa1a4e88b26d8e0d319404c516d0d1fe86a857622ac7274ff85919375992fc652750d6da6420d8e6d99a2c232a1a7fa85763fca993a7fad4c7097508ee2cd7abb5192431d666d919404c54ec5b435762d4629126ea166dcb49696c6d9dc6292a5f9666daf5465309733d155d90d6d9452750d31c508ee4f65a3157abb0c5a9a8a9493a86b6ca2b1ea4aaf0b519745993b42d8e4d8c516d0d21aa15d9b642cdb0bf465423b8ff968dd4657abb1614f50125502a293a7fad4968ee5eb1d4667)))) (k 7 13 0x1372049d454cf8b9157facd2b23262a3a8aa9b0b36c9485e95edd20cbf63941868bf21caf2cd1749cd77f8939fedd56ccf233159c8cf4555b37451d3f959fe8bd0ec22ccff42c3fe16ad90d6dd0eae2872742e9aa3)))))))
(br 141
(br 110
(br 99 (k 7 13 0x54d3b3fd6655a164ed294af22c1a544989cd0c932a55623d7659cd720d362bc54a724ba543d96e6b59cf42bd4d446ba4b8931dc62c45765345d54c8441a160ca9ea331f445672f16555d2629abb5c4a2ac224cac54ac28cce43da450b5e9392174313252cf62224d5ea3) (br 93 (k 8 20 0x154a92d4651d4c51434299e3d96e1c4b79e87b23c6f2dece6b2166796e23c712dd119e9e48894bc7aca9d93b09f65445064654b57ea60fa6330e938fe73152831364e906e62224f59cbc5298da791e86a329e8294922e96f4f25f0d4653db48379ec8ca3c8548897a7e9caca5bd3d0d14a5bcf450ae65bcac9ecee8a18a8519d434653d1529e9564592e4eadd6adb058d53a7ac2b3ab72f50c93cad39466ca152b749c97b9840a5e9f94595b322aebaad95286a84ee9e836d2e3bcbc4bd044b18d5331ea69667b0de3b92eab1424b936b742d7a4a52b499294fd1d4e54d50d3d88a8c324c59d86ddcc930d647d0cad2cd5e29ab52349d29494b162321) (k 8 17 0x6b22d5320cb312659890acd5acf00751e56932b326cab242b74a8aa2dd0ac911e6b88324d6ebd0571acab24d6e142285aeb724db65982649525d6edb23c932acb36292136c475329095a47acd9eb50e63d9164d9662d59e2dd929d0a1548a16796610d4f4674e552cf5b8282b550a22cf6b91d4e52162a8c2cc6da7ba913b4895361466722cca35695350c39ad6a9adc8345c9b28cb36b8a323aab16b54ca155a2ed76289e914655947531490acd92af)))
(br 140
(br 81 (k 6 14 0xcb142b333cb714d4fd2b1b62759e66cd54224ca11548d274cf296ca2ccad5e92735d96bb09ab3c95b6ccd5092635eae5ead46596a5b99a6babc5797a3352a404bb4ad4ac7) (br 89 (k 7 12 0xc9162328c94aa2a4e94ac702da5515296f620c6740447d2ac92958e295154d6ae10646d8cc990b34125613f8b136d2235c7529642454cb2958ebb1b697a765594246b7c6d8d731cdb21d01284954c9071931f284e2254872f4bb33ccd4795ab5) (br 73 (k 8 17 0x9ea7eceacb4d25735121a6a729aa7b3b2729dc2c4a89b6399a14a8f434a16599e2bcbb4adb77329e9f96157e7615d9ca6a9ddd59119256977214f56736ee7c318e668a16599e2edb62b49ec04ba9b69ece4479125095a65e6cbb4af27b327c2958e41d922c52131cdf12eb76696a6d95b45577631966f99e6396a2c48d559b619aa132cad5de0c5e49ec7d67639b62c4db5d8bb324ad5788323465454a525cb528495d5c41ded9b53) (br 65 (k 8 19 0x23eb2a765dd3437cc74bda4891be669965a7028fc544859aa541c32d5e5b9926d96a32d9a47d8e0f74d294669b7155ddcc1b6b5274df2bca52245aa5c7ba68d732cc7b48cb36c65d8e2a5cc9b83f4c4ed1fa6897b48cd4494a1f5858aa0e29b8553ca6a0f011766698e7db9f0c5b96a6f9155d98e838db65c3eacf0b14fa6a2abb47c7fa176fb9e8c5cd3bb78b4a5ca516a63c55762ecd636ccb8fe4c5e95a5b94d294659b7155d8d73256a2dc492ec85976b5669414ed8f831396597a648d75a86ba4e9dda57617657ad59a32cbb2ad8f53) (k 8 16 0xcb2dcc91ae6d94ab5196cd15665b1c658b51fe2aad95a284ad4baec6496e5e99a6b99e638c735d6a35e16334cf31cf62bcd733c5892ac7558911e4b15a4b531ccd18e335d8bb334b56d855b1d0b3342b48f5a92263abebb36c875316e5a8b5668a55d8bd2dc52b6cb533c57d3685996cd0cf3c9b666aeee636cbd2dc67ad45b96acd1b66babcc696a90aef662bcb519eab1be57b6c679b6bbd18b736ccb33ccd16ab49aeaf2c64fdaebbc98bd2dc67ad4cd0f2669b693ac6bbc18b516e65b345a8feb4aeea673)))))
(br 100
(k 8 18 0x214af37cb516a6fa549a85d24c875a9be2d5520b5244cd599371f2ac2d4912b566bd2168b93e5b9566f85aaccada0ad29332d2a334b52b4bb38cf42646a568bd2cccd2a52a17a65dd5353a8cd2b4ca7d23aa68bf99f41b292fa2a840da2aaa49d27adf29a38b35a56552a2f4a1ba85dda57b55d0a27b75214ea1c57512626cad578b75ecf44990a57c756a1438525e6525ead4f68b010e2568aa4753d4845d98e1b5bf453289ecdd595854b282a5abf45654ea2dca6abcc725e9eaecad9a8ab2f4ad1324daeacaaa45589759b1d2b0d24224d6647d6e6ba160831cd969741c7b24c50aac5a9222b50e35acd5e26f3f13d1fcb520ca6319269709935a42b35d8af2b4b72edbec5)
(br 155
(br 90 (k 6 11 0x9cb1cb74acbd35c2729350d564194b3353959976c518aa118a638cf35e7a51418cf63b0118a5d8932cc876792aad) (k 8 19 0x21c62cf459ac5213344058e4d515315762b50115e6ba02c51e8c7156a1b7c90aec8f690bb19667a4db355833d26d9aacc6d18a9334bbb1823d8a9acf5ab1776918e54aaccf598bba1d042ece618aab49880976c52ad66a19442ad6631cc6e185495e66acf462cc63da726156c733ccd49855b1ccdb1a865b1962ccd72ad8a5d99e09555a4c5593a52acd436399a650bb6593a678a5274bd5850163952669bc658a9334bb398bd2dccd224c518e5897a5d99662aad2631686791565b8af2ed962549923a9d28a8aaa56115701638485692cd76970b14b966c737d8a4052166a0c276af2cc499665da5cdf6293a5491118b3b42d2f638b36790166a34579632ccb11e57615e2e72f5dd850d49d96106af256a5a5ebb62859926bb6794d55d9aa1))
(br 90 (br 175 (k 5 13 0x2828acad1d2769ca6a95a7ea18b12774b83b1450d8a8f26c25d8a9513f2950733e8301176ad) (br 180 (k 5 10 0x5596e8394b59b1462aecbd13da5a024d542cf0ca23ac52f52a9eb6cc7) (k 8 16 0x404832556d4f4ad314adada4069e8fa0e20375485275bd5158e7a970cf808429c4b16295aab1394ad9a58d3d47d432af074ad8a41c95a776150883b14bb146cf568cf2dac5615750b3679766bd153d80d2c5858a3349f99e59a0ec5a589da3e88b14e227695a3b615e56d5084ad4f61507b2d05750cf35e833d4760216683b14bb33d5b9b29e2f4cd5994f47c56ace822ecbd334c7ad859c053d2b45095a47d674b679451b65e98f4183a2b910852cc9347d1162895a3b6150858cb3b2d051f55c8faaf454f51d808b7444bb56e1c9d859a0eadd060219e6bd067a33cbb568b0a7a6d0c4a0e158b7d11f50d074acd48b2c2a7a25459246c341628bb14144551456568ed848fa9f6d1355451162de54233c83d15514f49f94a6796633cb32f4c783d0602146c518a4aacd071462eb3d5b73))) (br 85 (br 175 (k 5 10 0x32c6592edf2dca32a4bb176cf272146975da0ec517641a1a2c602c7) (br 180 (k 6 11 0x86a84b11ae41b52c6a028eb1442dae6daf462942b085bb149fab64ba2ad733e96bb1872830749d9642dae0ada0b5d6e5db7c868bb62ac2c7) (k 8 17 0xbb4848098a79135519354ed07a2aaea1041abd8a5999e8d196679761f5852546529abaa94c296232d16022148d1f46525535b685dced214d61a2f4bb2a4cf2565da95359e8cb484b72eccf28d5a1067162575585390976ba024193e9cabc9faed8b411be5b9466299e548cf455762ecc70bb629625695224cad2a70a971966398b0716e63952b318acf45683911966798a285115d832dbe549765f16f5eaae65adc6b97651952a1a0e1c6b8ad5d9212bca36599e55d8a18e6595eaba8c9fab69313d5298abaa8a8ad4cb0adaa7a9aada2b63152b3a0df42bca35e851a42d75d8af28d966793920cbb628bb2f6c28b1a28ca28d4a2f52b012428aa6b0d30abaa6b3d1965b9765199ead1ae41a7235d3920d5e56d3f5db168373))) (k 7 14 0x334bb286a6aba9da7e2cd6397a0e35e3e3346baee5761146ba94a28d8a58ab42cd6397a7e8e8a93363e9a935a18cf95db45b8bd4ad5b50d7651893946cb254c52ed5e5492721c59d5ca366c045e9665b92f4ec672dd76518db579530d)))))))
(br 133
(br 136 (k 8 16 0x4f53b4e5154aca515628d8e4ad154e6aabf0bf5793a5493f2a52e316ae156c5224bf63976555398a8bb95a5f370c337cdb8fa2a276434b0db11e9bcbc55c8576a5aae2ad5752d614591f455214bd2e4e92f4acab275535193d13f604bb14a6bd767a5be932b4dd155349597d9ec84c68c8a92995ac742cca518702536de4bc7d8edd0ab234b514590cf45a977374ad55629212fd4b31c9125ca34acdf1065f92f3d4485dd85371b72b3154215647aec8b0bb9ba5ca9ac2a326e9d2764852f59e862ec9714a4cd767a50d2f9bb1dbb2d) (br 101 (k 8 19 0x5eac65298a5fa5c1b757a1921c1a7a4853d599862af374e521d588ad0d5330cb6455ab13baba72a1c5dbf3995350c399156196757c991f45d21121a1a9e8b859a7e6f57c38a6a0d532ccc3bd843b0c631cc39d4cb30e621a42979fabc4e88745d5ea326eb4a5a97a3290966a692e4647d8a86497f371dc8ca3a97a42979f897a5cd7b1aec1865257a5da865a4bd394851582897648af9064ba748f2c641dbe32143455bc575f89fa1c21e3e9dddc96a2a909538fa5cad942a1a2aa7a56d755b7c12162a02a52ec6293a8cacca34b84aa02b112280a948ea42c55582ed3a4094a2cc649594a950378f255a9656c58289ba5693256a350d7ec7) (br 111 (k 8 17 0x17e55a8c5323e9354ca28c2a992bb79054e89ec7d2f45d1d486d218b2d46466c17422fd1925f05c9863aad052fc90a3b69c29191568cc7d1d4beee8923218a5fced4f8e94152c63ced398fa429787320c9328d53d08abced2fc991f52d2153d41121abced2fc292f242a7a2e9328d53ada5c6d9762acbf19a63c6455c75215192d47d21498c3abe5fd149d23cab31c5098a6d61856d14c75bc8fa5a97acf6112d4bec29c94496ad282a9689a191fa9cfc968bd26cc72ae3e18ebf2ae5631c8f2ae42a518630ccd31e3e27545978c72f44e98e4c99abaaab1996919254ad4f54590d344b5424fd4153c9ccac63cbe3315) (br 86 (k 7 15 0x1576067ea5adea0c84abced172de44aae9fcad370c9578c92a4dd5ac7c61917464a2c85764e8c5518dd4dd6b2f08ca3e8eabd5728cbb598af28cbb2f8f62beb63152f16a54c7d1d9fce490a7297890aedae5e857b0e3f4d) (k 8 14 0x12d555412cc2fe5b3f2c2aac545de7e4393fc386ecfc6ea7f5564d875058ea38c7abcad170bf3758e4b4af5268b211436395e51901314a34b963282a309551c653718a8ccb48cc746dc7e7e0b5639764e9631945cba98a96c748c98a8ea8d660b563a965f9b666947192332da692b18e6687d51c662b3908abfd764e88aaed579b8bb50c256328aa3eb363859aec6189eb74975dd8c1ccc32cd8e54d5c25d662ed873f4784ea3e50accaba7e8f50c5da0cf63345d97ea1bfc9d4dc3753f17d764ba3d0a4ac36d765a97e6199a811b6599625a98a61a3c2ecb32f6c29d04bd8d7e31576ff119a4a5a5eb1d472f)))))
(br 109
(br 149 (k 7 14 0x7324d8330ccb3345e9866796217a8146495275452acc55a89fa3c9d4a59aa305a97a7355996049b14bd5aaac8132d462d4ab2c4bd32d3a66c9c4fc156dd4553fa1c9d46454275ba9fa2b435b84a546dd57d412fd192648f978cf2d4245214e8851024ead5055097add4f42adba9491ec588aec14594a4f41509072f4b1454b72ed5648450d15295f8ab45632df) (br 131 (k 6 12 0x142bd2c4b329693afcc305fcfca38ea6a8ba2a25c8b28cab8c8bd31427d8a5eaac9d93ad42f6529a95b5f956a589daf4bf30c99156b18cb7c1475349e324ea52cd) (br 143 (k 7 12 0x30d6e479326796266a2c297114bcb745ad414c632a69ca76733349fa96c35b8bd888c3abe449368ca85052ad96af22266882956af65c9c6290151c93a0c26e0241a8f2d509478288f43632272bd2dd56df) (br 139 (k 7 13 0x32c6faaeb32fc8309d6fa1b731614a50db9890a52df1bf2f253112dccb59896a7b615150d4a5474b202b094f4068a47a1b6308f5ed7694a1a46505252bf6f919414bf6593b5153d5554988d6c54888aed5723aaf49dba5aa0b43) (k 8 16 0x18a298eeab274894f42ecaf30c896eca50d2929e97e28e333915694919868c331455d250da9b7cada86a98c328d435799acb28617b530bda79125fd0dba2ecdf1cd8a52e93112ae28f194469612d80d6cbf296dd4f6524fc9eca557479494053a4e5474068a059d2d7719296dd2fe1a465014f44c94b6fc348ca1a8f27545b190124f494f461da751cd758d3f147275db74a4a7ab52034b27ea5a4e10239a8c50af69fa3c47a1a51add7628d6b19a992715b508faa4a8e80a7b2d029d8488d3d3d19576dd17654afc1babb4fd4b22d024eaa693ad6872f0dd2954e13add2d5195b88f2dece435534b94916a8ec667e5de96ab9294851d465be3746ea96a0d246fc653d4364f3b)))))
(br 149
(br 101 (k 8 17 0x26e96a326497ec314ca2d8d5328c21d565fa940a35fab459aa8fa648952fcb128d4262c1c35c61a0e87c1abe9da5f3f45449aa6232a32452152897a84c92fe7e28d1926c51a5ebfac288a849126428d429d242a527a80b259e04fd8519228622ca6aa1294bd1f62abb14a26eb141ca52c2bd2ed4241880ca450cdcff5f8a54560acd05054a83a2a931194aa427350c256828ca8d564189e9f4464a3529635522b435f8932ac73126519372aea6c98a3bba948cc560ac7) (br 93 (br 111 (k 5 7 0x12f14631586506a6419ec45d5b5f97a63a944d63315) (k 8 17 0xb1b3c5f61cb1cfd1509fd8501314dd5089fd847fe76923757a4645eb750131672a327a4fe328b9194059e8a8cf2951597a644bcf62fd494ec61aa69fac6b9a772f679551432f6e867922a1374bd52ab467aee6ea2a2327b28d6318719d0a3e9069f98edd142a5142a4a76cf1bb1597adcafab297a52252c531d4a57d4754c7b24c9f14990a3a8badd3907d54cc75bcbc1465fa1493606929d9054ed815097aad6e8c0a84bd4b450a5a9cd548f2662b430631259e5e97e5549fad5861e435a0485234911646391a48987430d6a1a74418ee4daf4d70814a4ab519294de5e5249182a85ba1224eb746462ab6a9252af4fa1226b97add9e8dd33c2d5556e8ddad9056153f3d8b56798c5a97e415bb812aa7d2955a4849dad697cfc9b8852f4b5285569498edd26e2dd8e0f52d1555694a958b11)) (br 81 (k 7 14 0x2d52d4641431124cbd5a99a9d047b088ad856a6fa3c5aabe57ec66fa9753152a59bf451bac74a437e228e915a29794847115a80b7e52bf025a02b76791d6b9865897a0eec32dccf24cbd5a88a99f39126a3d0c3bc1c6291248844b15af11638a127487294ad2c4bd2dc8ab5cc71fdbeab) (br 77 (k 5 9 0x16e3760e4e5113066197f0755b1c17e6d57d86398bf25288b0e0e8a94adf) (k 8 19 0x35ac6c7054eae298f71111248adc1ae76a4a22c197f076383fafc5eb1cc954dbe7303dc444aadc2fce70722243639074fd156fd0c286bf54cc96f98c54c4f2ad6a668b523d2f334fe2f454c445a94e448bd55c1c4552a809126eadd8e1bc771cd372fcb72adab52cb5a5e524c5ad9ec284c59f9b42fd19b28eaa298a25aa1464bfc2a246497f0725a8cc55bec302347b275ba8ac45072f58e2d4cd0f647895224dd5bb1c7f61a9617ec3454a56fa0c5f9626499e2dcc933d6a418cf4e83dc4439add0716e83a0d8e28639906bf2dcd7325be204ab107408ad5bd4547956b520e54a7441d6b273342dcf63f8da2ad1944a2a83b7c2556a58956c761a2c324a14596a2d48b618c33f9274e8475534cc4415d1d22c714a8d6c18c92657e58c1c82907a0aa68eadc324bd2d4b12260e22622c36399a93)))))
(br 101
(br 161 (br 99 (k 4 6 0x6ae832716e9dc7d3725e5e94abf) (br 93 (k 6 9 0x4ec9f1152dd271873dcdd424fcb36487749d7f2f14b6a4ca569455a49eacd15828a10f6ad435155f99317) (k 8 20 0x4ec9dc7d174bcb595b55ea656cc31ae761af8557d5552c90cb50532464d8452a5a64cf450992ad8f843c7d374fd354b456d6bb4af62daaf27455fe1668ac1456a72bf3262eaf08f455394d5215bd2782a5a5f99224f054b48fa4e8bb2421afd5e8b112a795a49c733fd5696859942af64a4429727484ff55a5a2b55549e0a0655861a8095aaf648b145a7486aa697a2e7fa8c5cd4f93a2e9b84ad55492857e52561285554e60acd))) (br 169 (k 8 19 0x1274fd5723edf0dfaba4e97a7e731beab8acabd2f93a7f7b24e83a5f6314282906cd17a528a52cd2e49d5612e834e60ac729a8899e49d634fc632de5e26f1949dfe5ed458baecaca7e5a4b0aea4ca22b7a4493a0e7f516aa41495568afc7cb745dae27f1f0fe8fc9c62cb6e21668ac7d3f41efe45cff9c8cf27cb30798c92ea099282da43252d1762e2db191f4ad3150d4065e4464e58a4427d11938b1a733761d27979fd455d91722e4b8c64faed462aedf92e9d95d8f2228f8c661cbc9fc9c9692e64c5c93c1dbe176599fd5728caa946b191728d7680a84cdae2808daab893a7cfe51a5c97a5a8ba4e8fc159b4b) (br 173 (k 7 14 0xe693a2ebb25cdfb1ec1aee55a82af37c1ce2e6b90e45cc69fa0e9399e55a8c82a324a48690f2f4b9924be6e9fa3e67956b326e399465789155ca33352f33e4ec31761be63c9d3f5bc5d9fe5599f6339848c9d1f45c48a3a3ab1ccd09193a2ebb4989bb1d1728449a5cc92ad6625288a4e97a3edf0431cc8b2fe4e8fabd873b) (br 177 (k 7 13 0x9749ca325f211375de5e2952f93a0edf0b75de5e4652d485119b92f93aec25e4e2c4b72f4a513a5e94a974b452a3e7faac52c14225626694abf638c94651114a9785725eeeb398f1f26e9f94b2704bc748ecf52688a4f076f85f9be63966a6a7e5b92e434b367cbc4bc9d773b) (br 181 (k 7 14 0x10749d1f6fa7f9331cbb1174bcbb12d2e31c9755acc13f5db2667c9d1749dcc5b926a696645ccd3fede63ae60975da0ec991667dce4e831835edbe93a5e8f8bf66b0c47d174550757a5e6692f5d89722c4f956df064a7dad2df775947b8babc33c9f25e2ebb598599fccd65c3196e59aeccfb988733cff4fc67c9cab5184fd0e242876fd5f2dd5f1f334a34bd874b) (k 8 18 0x9b97f2f33cb75348b99a7fdbd0731c528b1117ab9cca2a228ba53938393725cab8f8bf93858c75396391d4e59a4e51749d769310531cde6491720e932dd2e31d0647cff55acc4dd7d2ac9fa0eaf33e4e49d3f8fa5e41d9ac32228b84356e9b8cf6ba032f22290c5d768390766883c5c43a6e6ba232f2adbe27690a5c7f091276978b95683a5edf12e9b8c95149f25c5b484918baec2ae80a844090ec1a76973262e1931783abd6622ebb08757956b30b759b34e625c2ec6fc187e19c5c8b98c8725ecf3fd3f25e67c1c67c9c6faad4610e2dd5757e0d8f33d5f19764dabbb99f2710193b34a34bd874b1174fd074bf06cb9172b866c5cc3b799e12ec18c65bcbd3749d7625d371777b4fcdf1769fb1c9ca5e67c9c3fb0624edf4999f0710749d5e4dd275d89faec752458eff16f6f90757c5e7773))))))
(br 97
(br 165 (k 7 16 0x15766d6e4394ec3abd3f63d6b444438ae5baaedf1ae4054f2f21a80aae37c399beb729e3f3b1be888e6c782dd66a6b7e761bf0151d3997cdc5a93f535beab92937c5355b0da1a5e525438889697f292ad4727) (br 169 (k 8 17 0xbda2abb57d5b0c72dcfcdf18a869ba44851aaee63753f2255b271496fa225fd5f24eb396e2dd8e8397cec88a728c8b133d5a31cdf23ab1a02ab9bf3b97cdc9b8b4b74c95055f4deb619cadb1d3f5bd7b37ed65646b28cb14f556334254dd6c5398ea6a97a22376523748f93b1d3f09559cb1192cd93aae9fabc8eb7e770724eb79bead86fa84ad5593f59d3758c88c9cc72dc9398f431052d95658e6edf4be771f) (br 173 (k 7 13 0x14d96aab295bd0d4146e929a0a0a4febe5fcbc638c72d45496aad1569498edf4464f3b0aadd56b5346d6f8abab6862ecdf88a7258d3b37d5731e5f370b3d5d11948c75ad474dd5f8e96b60d6993a5e2d4cd26e88a529f97709dbf93abc93a7e4dd5f478ab2c4e2c726e9aa8a334a2afe5288b7e770724e49e86668ad57a5e27f6115664e1455992ad2ce4dd29939373bcedbe37d8f1f) (br 177 (k 7 12 0x5bd371ab358361794e0c9b098e86abe9bb75772f15f4ddba17a8f4458e4454d2edbe9f89b95244ab5110c744a7edf93cecb58a3b7ca931d5649c5bb1c64a6edf9dc7c23a97b1d0d4440b5359168f4dd8f271625e95a5f99250a4e88b7e7707) (br 181 (k 7 12 0x2ed4715594a1a446df2727e6f98eab85f956ad37d1193cec9d91137cbd9774393cdc64dab5bd396f8aac453937e4e9f84dcf655dbc2dcfd271054dcd655b7c6fa2a939059fa2e871f1164def64d52f49cd62f66bc19274fc671ac6ea2d262f645dbe8e0bf4de4e9f9ac2f65c4dcbf93a32931196fa7f4733e7707) (k 8 20 0x18329cbbdbc86adec79568b1124f4ad6e96f4362b476ac146ad1953d6e8ad6ae7e8aaec5492920abb6e8869f8af4499eab8cf9c8dd4a537555498888931d294fdbf3b18e51d160ad4f5734def6dd49cdf17c96a0a6eabf3f2f69f8bda7f61195ba86c557608f5396e0f8662d929afae69bb74cf2333f192bfa3a9ca22c755c94a1b2729a9fb565db7e772f30664a6e8ea5e475294bca3a5f7b4584fd11358ae53a8f2928e53c7527558ab4dd3f13964a8251e6e9ab7c3251d4e5354dcb54aa92475bac74344e58e4dd354e5be59d4760d599fc649bc445a93a2e69360ccf9b8d3a7aaf274a9336521928ca54890e2dd638c72a61b2711d4e58e93cbe77072ae639be9f9111376e99e416229cc9c4e6dec74bc44966df08cb7c7f378b73f9d93b316d58b39db7c4edbe5aa3c22449d133b2cdbead558df33d371f))))))
(br 127 (k 5 10 0x1210c72dce649d06b19631634ba0cc547886a65672f2b419f1949d325b95b39) (br 147 (k 6 12 0x13d50d1e11f193154950ea686a532f1569ca5e50d396297a67962ad292aa8c52f4c7a1c445289bdcc6354cf6df) (k 8 19 0xb719e5f98b1121abdd0c528cd9633748432872b305dd5b2bcdc4759b06408e67b5f97a64b7c9b8ee5b86ed0c7b2334d33c67d4c47a6ecb99e53accce5cc4dd9e53d4ca99ec88aee53accfe3144dd4d25d1e889bc9b98c3067f9b886a0d2e33b3c4dc9d18d2eb7b18cbadc8b96eadd8c6311717b37cdc6333ec6b30479bcb7338ee8b97b9babf43db87f6dc6e99f6336f43d59731078319f631baa6ac7430cd3266ebb9372651129d17b199eb318f3e20a9bd0d731bb532334d15fa9ae6cf14e67acc2a2ace15ad233215766eccaa64661b63c98a1936dd2cccf2dc5e92e6796f6323262a4286a6426c9d6eac711639193152143467ab45fea69cae6b1adca7c46961435fa941324dcdc6759d2931d7e8c97a50acdbe4355b464c72328699eb32325bd8cd3d4e7f2f))))))))))))
(br 111
(br 128
(br 141 (k 8 18 0x112911b4792a4579335895259b340b2bc94b949734557479275396591132c52a3e65d058e2145d9734b6baac8590aa098a2ecb36b99ab50af314b727650acd9a5c9ae574c55d98e2ec932cd6a2953123a9d8b3b5b5c505268ea228fb1d57371665b89b24cb3166ab6388d2841edaf2f5d8b3a1c59aa72f4f59621c2d57665cbcb362855ae4b7315b625c8d514b566cb421d51a5ab22b46d97a7a3c92a0934aaad2f12683a6cbb5482a4ad97d159510a3add498a553a0655cc832b52657a3e96aac23caf4ba0e9b25abb5a85b9425496a9b66b24214754965a48a7220c934cc4ce4ab3324c72dcb16693f18eb341d6b19) (br 147 (k 8 15 0x4aad6c72e450a62bf19282a321565f99282a168a54c934bd2b0ff3b968b9274c52b67208982a32b12bc5794663afd9a28aa8a72ab46522cb2b62228ba9676a188cd6e669585597294ac656ea73b28d434ae7e4acab98aec4a905145316769596b11266a1c36b66751121b5b3689dd6d2bc295b0bf2d62256a3292cec86a4b43bb911436625ad8f1accb60c5f9512748ca2d632beb6df893d5b0699cecad8af9d95645d0c4ce6e64cae0ec3) (br 150 (k 8 18 0xc52d5669fcec9fccd430811b549332b0cd66630e766dc648ea7b2b494a50d72dcc332e76186a92649d2e436b15b618abf2634b4f4db95c4444676a1a67052a6978ab52ccba18ada62c352c61b2e6619a5c98a61a34830eea1464ab6d8db336571f08731cb63797ea5956524c54e5192e53b51454ec65792bc5a8a8ea773f1579fddc88a3b6914354d3b9fd6cda51455aa6a5aaf3f23e54d4b47e7f772669fda449d6cf630c6391ea9274cd2649fad2c90ca3aae512112a2ad23ca84c918ab9274cd23a888bf4f52b36ad66217f3f2c29eab72f17f3b25ea58939da67191925098a97a6698c942af554c5499fa771d2c649906414cda9c7d2e4f4cd292549731f332d4912c4879b4953110bf54c954b0b) (br 156 (k 7 15 0x186125a5b2d434dcdb8fa564ae1688aac2a4cd8b9174ae161d445d2b5ca546531622bf1868b86d52d1f4fe1683898c2d0745d1f4de2295ad4658db1665f95acb262bb8b823cc783b432509d8bcc55b5353f85a5e88c144ed1f45d960ab2e60e97ced86244cd6d87d1495752ea68b923e0f632b65769a83dcc9db0e1636d5b2d2b32770799965494b54fe5719) (k 8 16 0x47d434a4aa94a82ccc959294152b147525558ca6e82a76675d1194be168fa5659863c1d314bc2cca55dc5d2b1671f99856d665dccc99a5e8fc2eeab514947c54a9231638ca40a6e948c732cdb205374a4f24a53742d5e10a4ac64c92945255d8ca9b054e8465b71f4bc8b28d2b0c74ae325fb2c32d8e4eaa70b9fb3497a0aa0a6a98a6e86a4a959370b94de629ac5d0d4ad4127e98992a0c7667511294aeba1671f5a88ca9a95a529d66aa241ca9a870b4ae7f4b20a6da1a36e3ea1a6e4a55b50e0e2831f445314be16505439592f4a497952214a943a7a66b244a676a48c94a549429295259abf4dc324cb606ea38889564912a4bf3255a36ccb8fc146053b8ba3a8fad66745)))))
(br 130
(br 153
(br 99 (k 7 15 0xb51eca91f4b12fcc528c8c89b869069392549d8abb47c85a772310b548835a9465894b20c54c7d3741d36c324648cbb49a5a2d49720e3eb30792cccd264c125e724d93a52946565393a9062949d31576cb) (br 134 (k 7 13 0x17e5258a649272455b21050b2cb730ea29d09d1965b97f174bd1fa48a52751264923451365995a2bd655256950521618c351d6e2fd7615f215156964aa420b8298931314f224f214c51219659904c5164abacb3128f2147d322245954992c1) (br 78 (k 6 11 0x1f4651c49522a98a844c9239cab448d5a448c948e622ecc385a5e19317968ad8fa274915a6496e5a8b75f59a5255d619155766f19) (br 162 (k 6 13 0x3125b6ea8f86597664c5d2f1931f2a55a9cd2456d54304a50db894492d47d9247e929ccc456a633d) (br 64 (k 5 8 0x2cb175348bdad5f51d2313164842cc6d24b55245d2f48d15247259c83895a854d52347e9353) (br 50 (k 5 7 0x23f1722a91c1c91d1d27272a49396692790939285198aa5b37) (br 155 (k 8 20 0x272589263793eafa8e8bb2d4b08547d5ba9a96afb0c91a2ea3b6cbb2463d8d647db64d91757d4765976730db8ba3e918cb9388bb4ecb57cb751d23196a5abec32468ba8edb2ecaf7d0f6a593951db625ca5555965d9552953f2ece61111765a9652d5f6191f6d97622ea3a47b9123dc90c93a466da14aac7c9b3987c57d4745d963da964f5665d9176d86b26ccb2329cb6cbb398b448d5f51d1747d96ada9647db65d9231b68526c41c7ce63b11765a9657d8645d476d976247b968c5d9b68547ce649) (k 4 8 0xaa95a9ea3f172165556d56e2a91c1c91d1d27))))))))
(br 138
(k 7 13 0x1e49d1374bd965d92720f3756d1747db609d5899a60b2c6b92a32abcac9123ecb616177574b51f89cc4888ab32d55335325e4914485fc4c13b616c6630baca849ca7e9782beaaa6a3f3f4bd372b73519739918b52adb625ea0a6a2fe47615be2719)
(br 144
(br 133 (k 7 16 0x44d251f1825292f250b5c287b44cc465c64538d72474721c973094946461ca8a52a53125519b48c14694615b492545a993194953128f32ab2924a8c19286598a3249531464ad149448ca8c92b6928d577d12330e62314c92a69230e4a2c4a3334b58cb1ca698264a4632d49978a525d4d56cad2a49328cadd0cc3306822eca4acac951e7e0851b54a64d256598c342a61a64a7298a9345) (k 8 14 0x5151635847ab5ab55a96b5c7d5f4bc50e8ead8f64f9266194331d4597856d0e3e4dd458bb2c9b98ea29375be8650d1f5582ecd79bc5d452ad1f599451922ad454ddaf1f09563a8b2f61cec8693950d3b9ba8a1665a96e62986ad13756a0c9da87478f8ad926a1a77375162edb23235c4bdaea39929cb2c64a722cdae56b0cdb9b89ccc4950c36496b1919660ab5564b45d6761aeb165c646b99349051b5d3965b158e52531a28a4ab432e5f4735c55b261b23))
(br 150 (br 98 (k 7 15 0x272449926d154cd2d42c859c6ac29aa3e5a43929d571665b166b5408b30ce93a8e6b9cc92304abb34449026d1fc5d986b52bd4c0f3694e499526a66513e1dc6514b3d19289218a1304b516923dc9975cc64e171a37a3e9a86b993230da2ac2d1fb0a3c47eae5acdc51a7620d66294a365976c7) (br 146 (k 7 17 0x24e8f4dc306c2a8942ac8a1a4850a2281225522a673571822526e324d74e6ae491ae324bb51cd74e6ae5b089aba7255d52609b45c6b2224a164a73b10592a672224a964e345099a23d52a315266992324e24e4cac7) (k 8 18 0x17e49085b5c929d3346597e5d96a66a64aba46c6a8ac926ecea6ae0ae35923e918ab91a490c2c92941240acd2a51226d4f06d6499a52952891a9132cca548c3264689ce866b245f9765a99a64a849a153b51539d152892c8a13289f32433592894e4e3490a72dd92529524dd57156a35098e7d332a4855d42c9665495a70a5c5ad205493623ca873a524a1268b531caca92524c951542351134da9e4d2c8bb31c991a479305395a4ca195410c389a2e85a7d4710a5b8f252b5c3f8da3cb251214e44b2463a9444eae51a84fb3106d28e648ba3aae22cb04a9295120595c582894e5493286d18e47aa44dd5244b24fb3d))) (br 147 (k 8 15 0x137514aca630d21aa2c7c2ecbf1fd868b94e4dd4554cf64586f16d5366d372fc92aed264f4bb4951955cec6090a4e99aa29512f6226d2ab98ec151492a32cda593924a86a3f5719541a1b2c6497e6081ed27734449e98a8ccec22d26af61939464852853118b115187f28cc75149ca33992728c9946b8af9c9ed972324a9c92547ce632860b2d56544a8ad440aa2cd2325dd7465ce66e4c5392b53a274bf262c18688927aa94e68adb1414453119b25a9850b14bf2a4c93061b13) (br 162 (k 6 16 0x326c235e9258549b5c8cbb28e564a1335498fb6ca4840b2486d6569505498fc2ca497685cec54647372c286cd53141d2f14991a77112ae14e32923234d52f56a2339) (br 156 (k 8 19 0x276a7a8e55b6ccb4dc4ed974b2c62d4ab2a49da48ee186ad4c45f9ae953155e2ee58d849d31c49aacb7b0c16b77b093a55986db9d93720ea38db8d045a4d626092e4a93a5f956c75a4a365c8c2b6c39d8499ae5797eb329257b0cab13a4a99256b2e46335b648d4b55e6f190b5274c12a6469da331110725d4f52caacfec6b9855cfd4b6182ae76a7a9707277af093526767b685430a99da9ea5b42a1b064a58cc3495499884a98a29e62c0abc5a9534913aa48afccb5e5195f278f6cb91c2c5cc8b30c7715acb919199d92385cbc3da76ab86295ac12d6c22eca32cc60a62cb4bd23a9832aaecc8fb312165dc653a246db32e6f17) (k 7 15 0x6498e6dc7d3b44523064c66dac2919524e22c29bc65415698a4452f48d1920e97ab6d2b51412250d4f5318fa5e8893d91a4a21b613147149702c113d5264628ea4c8e1a9ba168393d31e5ea085a6aab0a926ba8f234dd0788850b1a208b251aae63aa54992d448998e526469ba6a44cdb4de335d09bc6551504893149dc952242e8e4bd2342d92cd))))))))
(br 131
(br 138
(k 8 15 0x85a3632abca529cb32c424986bd2e456d2b5ea224ad421945eae32518e951830d10d3ca86aa24b554e51d2e6e620ed20cb2ce66859b74714a60a0d3947682bf0a35ce5641a3ab493f50d0b46c5cce51da0aac273555052a26542143415cad4c1ad632e8e32d738b8bf336560c3509acbf2ae86336362f4b92fca9ab6970994a972b56dcdc94a6a9c84fb2e8e2825c98f3328eafa9f314e54d2633f8595b4fd3749db61b6cb334c78d8aaae2c3216cd2fe2719)
(br 141 (k 7 15 0x13d2e491a6ec51224eb2ccd2ce9ea2666b249d8599265795b392246daa64617a2495ec121448d8279224a9558cd2a54213ea12bcc54e4bd2b4a92b29ea26c133593251522b51d558c158d1d9b8a2a7aba9b763152ad4764624ac164c3443a7a66a26a08db334c991ca46381e596b12e4bd324db9c8ab20cc936d6a1964dabcc72f4b536cb1a764facd9b19) (br 153 (k 8 14 0x1372fd3b28c648cb5266f171862fd06499392b566272cb56d47230c345d92a0c4ca299a60863c2c63a52cb252a7a8f3b9195148d6f5f57324689afb2931d924e5815454531e962a729173595874748e6f2514b5153d2a461b064652e6e15b490bd41945a395aa91e4264b92b59659b057e21691986c12a5930d2d4569665c97a6498e2549b2e4bf4dcbd324c75a859ec6c7276a5ace9d9c84e4714a90aa496f9aa74c716a92cdd9b19) (br 147 (k 8 15 0x18356c3a7375ccbf4989cc6511ad86b2af073b162254b16388e992a9305395f858e6e4a7566b0bc4327a2fe5286a235b618b12fc5faad27230246aa9c95b5b53c45d8e462b723a98ada5a8c2adaba98d6ad90e0fe30d2263eacb1a6ea985e2be5c638912b70a3e97f5b17e9ea4e461cc5fa4c8ca235b9db2c26a98a3aaba9ad6446764585fd4d3b56d9651cac1415ea0cc132ccb8a1adb0e46126c327e6e2f5392c4a92e41fea691a86c155888a4aa921488b057e5554918aa4973114d5315a89b956b533632db24a8c97228cbf4649f3265313) (br 162 (k 6 13 0x14127ac50c120e465597e18adcc8cbf66953254d53113d91a92aa86dad49d98a3b11179496462e579b4888c8eaaa0ca48ea8685a564ad31aa85ca831d4c5355aa6f3f) (br 165 (k 6 16 0x4ac9eaaaa48c91961e53f5e95eab31e4a324b5274b98b9179b8ab48e562a6ab31e6a4453b16388c2c62a4b232a72b98ce419688a932327d3f173174ec41a46b9c2c5c99adb4de731943543) (br 168 (k 6 12 0xc75a4cd088d54ab95a7a9aa62b512b50d1332e3a92b2492a6a94a1b414dc4c465cf549918c5a0865926a4c8c64a82aaaaea7a2f0b4ae4a496522aa953162339) (br 171 (k 6 14 0x499b685d7c9da86cbab6958a099b1d5850d859bc6da17470b1aa7254457350d694757e4acacc2d92585254a6829b96742e3339) (k 8 17 0x1552bd654f5498e94988a6e2271d4f4c998ad52b2d2c12268593b44d0b8c96a64a6ecd13b26cab50d92659b62c6af32d3b5264650e6e31682102b795663a82bf18e5599695b242c38d276c7bab762adb6197535267acfc8c32d73919b73792ab62a654d96c0c8cc0d6caaaa6accac91d0ca1a4c2accb60646af141928db67e473b94859986b9ad2bf05931c5496b3d5b45acc52a2d57262c8c32cab36e46ada573788858eaa9ea92a0a6e2eb554f6b6a3c8c59d635ed9f6197e669962e5b73b04a97f3b56cd1cfd1753eea6d8c7668c79ec2e3339056913494a4d8cc63a869314a62244e320c55e9262e5969dc8cb6ac232d6598a931d09ead4a94a973110b531a9eab7554d646274c785c66735d)))))))))
(br 133
(br 159
(br 150 (k 8 15 0x1455d4a52561824b96b4963a8aa9b142ad45a4a22a10bf3148961575514a5a4ae45da561bc5cafd4b2aefe47477224c94ae86564db52e73310ee2b2a5cc54944d7e60d1395d546492b508caa4855aed2b1564bce4c95c8accacbb3258a3152b44d8414285194b9c287513a4c99255184cdaa9612acc72749935ac297ab93362a1b4975ac64123d3d8ca5b06a1ddcc3638c7479561d4c92ed2ba29592af39a984d154cd1695caa6c33d) (br 165 (k 6 10 0x4f672a4c8d1b4bc9c99a5a972b7a37190c1576233123e988c960aa30d1492b6fab78bb3254786a3721) (br 140 (k 7 11 0xcd4449cad29099b75242652ea66aba4ea1412c7546d9a2acc933643850b127672b48c22d339488a129c5397ec766d548d98e24ca336d2e988579466da54b92fca136ad44b98e272bd242af287024cc66cad214e6af15) (br 145 (k 6 14 0x11f2eeb5aff490b52149d3163a60a8e4f52228f51306571113d526eec098147d498ece45a552222bf4f68a47547a88ad325830d28e43702436222d4c5434a7d16932117250a1a5862315) (k 8 20 0x111156972945c943152b486889a571143515468b954cc75a9472b52b5093109cc456598c55334ad130b5454c588a62a4c750daa856a728ea42dba9d6710eb1b1f5e5855b4ad134344c62a54a56899114c63a86d574a60511474ab31d0d4873644ca9a8695a27314342d4cd9ea629cc7461a2721c389cc752b44d330f244a728ea671543455a1b21beafc529134857f6925e8aa729590d516424c52b4855615697304a54c5155a91b53d4947d3b4c52b50d04609392a2a2ad2aacf4bf44ccd8e88d98e53d7c972ac5392e89ebc31d8699a27a52639b0ab61a27871124aa1a56df461a6689d0642c9)))))
(br 153
(br 145 (k 7 13 0x57cc78deafa5ecb1ccdb172a310660496d54792fc909cc7f61810d8665a1c736d86b0d6cb186831cd5e32c531064709c3751d1c5bd471475f6598658c4b1cca6e2cc349b1c1ac831cc96d1d7f53c771fd8653d2e578b148526d7) (k 8 19 0x12d2851923a9c8c746cb98ca1a90a5c5f9428c8b0cf54953c35d6a66c650d485394b90c90a1a8c842d88924292d466c29c94496942226325f27a8ca728ea1a909b46492d4844a90b194b9ec2bcc730cbb2e592161227323d97a95cb50d5092d5a5514e52114992a2f450bd51962c7434b95f90da089c89d66d5632165bfa372d4752124296a3697272429456b311494f65aa5a1a1252165a66a1a90afc1e4cd2165a86a866225b31486822632d5aa944dad2d0898a7290c5c95a5b472563ab1d7e4b52e4c68213a4ba2e63a6cbf2b5925ab04ac8f25c881143579425eae50d21a5cda45da8a86d04c75f8a9ab2a3cc51350ccc97ab92a6a1d5525968952844aae450db56a35c5fd9d571615bd3a5ca1a63d1c578af5ca3663d04a3aaf398cc544bd4755c6b98e97aae9796898cb5155a939173471155da7295b1d7f4d))
(br 138
(k 8 20 0x851e52f46c30ccdacc9497a8663a8a2ed722e4c7516568ea4292897d56721e4b94e6fa284516569ca3ab9436e617286aeca2a0d1d48539b48ac8c192a430d31c5da3ab917339a0afc28e8992a728e828e83254c6428d8a731e56ab26250ada2b289cc54d515435046397b2f25f39aaad450d13b493225e99aa8aad0ca1b5ca1a231d44c5ea232b5c83c94260b125cd04a397343868bca264a5542f4afafa8f259cc8c0da60aa385664bd5cab29c93995844d02c297ab9aa91b153b49615ca73431599ca872b2c29cc5cb399a6da72acd1e625646917b3992cb42e4c797a3610d4869eb7d06461555cd7a65acaabcbd2148e9a21a2f57263cbcab98e9799b254868e242acd1e56161b1d1c59ec64996161d3e6219a6dab34744c63ac32f46d319692151d7512d22d7263cbc49c6caaa9aa3c8e7319)
(br 141
(k 8 17 0xd725cc721a5850d60ab69893927b1db492526321a5b2464a22a113188a3ab506155ba9d9c6bcecb1a734b47cb19072f9e961508a9224c94e64a2e29cab29e99a6dd4c36ccd4f4caae8db4f57b639888719c43d9c55b1c586cea5a42d7a1cb44d95620c7324db30db98a1a9eb0ea7a3ed3d4d834b9534ed6350c86d355b4c4ada634f4bdae2875f4bd8f411122d5659883bd6d3b3986696b4d6156916b31283834189721d6731c9decd9349c640871bd2e21d5e12eaf2bb2c7b22c658cb4ba4c2b59677bb897c38b12d4b92f44ab255629448a4cc922cab4bd8e1515f525285563dd3daf23)
(br 144
(br 134 (k 6 11 0x28e8e86556afc6095a2b4c15357e4bd0450d754beb6b494560a62c9143675755358157860b15515d545a49474be224bd972315b19) (br 162 (k 6 11 0xb39af4ba4941bc946ad2465286ba3f8952579449494e4e33d11d4ae92bcab22d5419c8a7c8cb5d6d92c514127a56b24bf608bf504892a54a5669b252929c862e54b54f59331) (k 8 17 0x182adad298b24628975364a98cb51925656a33232625a92a568c95064a4b63230454ab2bca7264c9442aea529413264a56d2461a4651cc45fc66de25a88cec492332523220e8ec390e12b69445ae4bdbf864c51929c8c96b6912e5da8d114f76a11f39dcd9311260a62c324ca32df23d3885294ad25496c645f98660c945292a9ca4b31ccaac4c549648a9325312d65a919238c8894c5192b4a52d43054d9292a32d4a5acf46096a5d92361a342da891950a5a92a8cda45ac44a355df44291a528bf14a60aacc9594b59892328d2a2fc98c8c972d58a12f2d3254b29b41928afb249da632d2e661a874152c5dd1d4c6bea5c8c5a8c1a0a5a91ed67a24a4aac4cd2d632c7)))
(br 162
(k 8 18 0x15553d1f4c45f992aaa822fc51a9691334a991a632514347d49918f6a0ad31d0166c695976c192861604b52565db0439628929254227c30af48d284a5274cd2924f8ea959313168ec144895a3b4934895a3b49cc82868ba0ec6a393d6ba24629a51d556d225f854c4594f55510a66c94aaa4aa13159249495ae2c55553d0c560ab749ac8a50d447cf447c944789a5da4aaaa8552534a525ca4a22989314f559524922044d284a51895951d41447021751d536d26d13d524da5529a610dac2a92aa97a9d2c22e8a5c4a22a6aa42fe5645d3e5d92ec15ccb50d)
(br 165 (k 7 16 0x2fc9ec8d2f26247d3148ca31366d947535c84e67aa48b531662b9be8bf5cc5ca6c89b7836e355728ec22d4a355d115586494650a93610fe518a3b0cc4988da51a253a5355350cc314661c8c629131163cb4c688951aae147312a7239c9234c4ab9472d558528fa4d9ae2c8ca4498b2d63c9430d2d639755943acb498a46b55a572247554956516549555a6a632db0c650d) (br 168 (k 7 12 0x2eb235042be79584c95be464c6aaa0c944f646a4aab112ca2947b25eaa294c2ae413d72c4a7355a48b5554529025eae4592ce52626669966217264e1442d2463adf553e863ad5555f5619e84bb1cab62c4ad8eabdbc5191eb0956a12ae63a726592cb50d) (br 171 (k 7 12 0x111494a354d5b534c118a44d3b2e637a26b65a8a993a5ca84a4a32b5a68a92e442a5e66a84790db28d72b5528a9a27171765793e4495cc708f31e4a18f259eb24b560845d533ccf48bb34b1b16b0cbc459371336ca34b8be977a9ac33d28d572d) (br 150 (br 99 (br 183 (k 5 8 0x28e95d652328691926bf0bf25d4a6196a54b34a1a5691a325592ea3) (k 8 20 0x4ad475651f4bc66ab2979cc49a4661a2c95a8ca3ace95a5ebb2b24f5415254d5d74ebeaa69da864f4cd293755668e4f58319298d1d5b50ece3353d585538f88ca04bd2a5855765f631365d946559a3575496665ebf94351ece1674bec6972ac5b8ff3c262d2abb2b4ee7addaea2a73d27aa36ec62b3575a3b064f63e6155d6654997f0c4bd234aec64bd3b59f160c76330c9348efa48f33b72e651ea6b39314768651da765d8f60d7f5dc4c68ea1d9ca1c7d2fb1eac336a6a189b28cc327b2325655d4c6ba3b4327a5fceebe69efe50d3bbb94356d1fb38c34ed4358cc928e5f9f)) (br 90 (k 7 13 0x136329024e9561466de157212eb95fcc4a9851986b9249b55d44d61465be8b92fecf4911e5653a2fd2330cd725d7229497aaa844b9765192325d1e4c52325d7260b141b4315c4a9525723058b3d13a5592f19) (k 8 17 0x13b2a7172ce55a2f1f4ad234bc2c8ca554c11d4a55c9428c8c1284a92964a194ac8ea42cc42852fc2aeb490795095ec50eb190a1548f29ca33253683149736952b91728c9429d10eab098655552514a2a8ea0e965329616158a929b44a1c44e9f452ae5192928ca4a629b46e614752a485304a5494b2b0aa4a32304a92ae4a6d24e3454c89ab28f18aba8eab92aca3a5e7fc696c5d97a1f4928eaa119a61a2519408a730cbb2f4a52a51e294c5284975c955214a54e89755a8c50662a1a7a274cdaa93113eb91ae4fa243699aa15298528658e9361465655d50a19a36947531463ba7ab0a3c4f9465da3a60ae58b69))) (k 7 14 0x1314bc31cab56d4728f539eade6da5f2316f91a5697afc668b1cbd3daa853d3b18b7288a5475baaca25e61ceccd5ac643153d4651f16b499186da7ab5274cd69565316631d23e5ecb1916ccb1ca3e1c63e7d1f2eacfdbe462fca9c8d41608cd324ab5566325)))))))))))
(br 140 (k 6 11 0x98c9d170ea4a90b2313f4c4ead292a42acb3346c2f4b332e5e8f85e9432f173752fe4635c9532ca18d85364699a36bd265b71512a4f5595356556a2b21) (br 100 (k 7 13 0x5651d5042856555ccb2452a505313a98b5d23646d27a5887ac8cb46c4894ebb26e5e9e97e1d4ad54d149b8cb938b3b26bea4acb30e6615a4c97a4eb2cab9193349d75496262273550531634451555d25e98a834549636c10a2c7e869797647cbb9989350d1f15665d7c8fdad2f8d82456e932eca4b0c4d94e94c7e26314951d64721) (br 95 (k 8 13 0x27ead2ed1d2669fa24568a35e9a42ae4618655c8e4e5d927898b344c7b26cbb99aa448d132ed526d1365da66790ad659768988344cb30e62da2641966ad0b9469524c936bb998bb0599955a5da8333a2897aee7ec1173524cb149a0b5e2ad4ead918a7247479792352e2626cab11254ab4429b6c58e93344d772117a45986295964d959204aa91b2922499132b90cb44cf242a84ea057556f2ac9e45ea252926457b05064ccdb50449c4d7715) (br 85 (k 7 14 0x197214542ccb790b6c88a6a27a90d3d3fa08cb65d8759cb731d1daf89127c60a42ad0ad2e5b6b598ebb474598b3b5b5e6f1b15350e9658c9354e365d96347451a86a9d2db66185ccad4f5965d9534b36eab27151254db4e83e906c72bcb32e4bd5483ea4493ab4db608a94fe8a4f54b32cbd2e456b063636e2a214a52b4a499656b064323) (br 145 (br 80 (k 5 10 0x28a369294894555525255528ab0c328b4a74912655acb2e422529488f2c5) (br 75 (k 6 10 0x2bc812549792abd1824ea8a8aa42cb0a92f566931223c9522a4ad2cccb90a2aa318a8a97a60c4c56a42244ad6092162a3adb) (k 8 19 0x545451b4c12a5214548a912224521c8922ca5254a934117a5493360a8aa0a2b5523645848ab4954549d6189d658a94557210a36c844ca458a14a830cb2ce8227ab49160a3430ed636cc62b652898c12a68230515aa8b4972a92aa92b05214551a3d22a15e5f0d24ca5254d457d2a2be8548bb48bd294594a5492a68251ca74cd15aa860c44772146dabc8aa7f1f0ee9e9212455acb4691c4e8c1348722f49d455122c933456522f4a331c7b22d1b548a529cb336cad2e4c53044ea2acb4694462a4a8a891484c12a495456d2456822b51d28915aa84c99663c84b915a6b92a63972a914156922c14551a5b0ad29e8a90a2a6097a4e9122c9335453f48515948c529cad2353224ea3a7ec12755128b21a4994598f6479168d9b64998e295962a546274b335c9331c60a2a52972cb1528a93aa3469bc62972608c12e59679))) (k 6 9 0x22e65e5eb324c8baa697b2c58d338da5eaaa3adb13f10b158992f9b89d0cb1565844a52911e4194ad2264e8da75b62b244a52911e58aa1))))))))))
(br 102
(br 128
(br 147 (k 8 15 0x1295ad3914b4bb1ccf272b5a5e94afc50d1722f332669ca2f3b0a5baa732357852abd8e28292a73052969998e47c644e5fea993a6382cce53182c8d624652314aa15e893294972bc91a66a327d7ecb17a5fcac24c9f45d5e2b698cb4a9a529da5f1914a62c8d962d47d224c567c6c4ed4333ca54c64a9992b5185a54a24d2e9fc642953199a871727f1d6581e52950d052d19f1911e41b2467cde36bb23a8c85199e9bc65319c894c653165898a3ccb92851a667b56c8b024a727b22d5b5797a554b5a4c8ccb13a4595f3b12531e0a8e9932b838cb33e3ec3) (br 153 (k 7 14 0x23b2f28695c2c6397a68c6491a534d1926d8a951a332547c3c8b2a495351cc7496321a31d5352394b2c1a31997a9a92a0a32cdb8f9feb71172dc7141c852848d9b96a5048d28462a8246a4a5ace45a9e4c4aa6a091b2917a50a76a9918269a25baa4790b362b2a52a8b299693d10b6d2d4a54b496a72acc963216e5a95257a3e9b284494f65b9753aa8a5aacc59aed931b) (br 141 (br 100 (k 7 16 0x546a7311f5060c2571ace62d526b7284a91269196aaf33c1a8e22af5192957256ea25445b284696caa0b695c692d634922558e2ea8f1ec713685e95f753a86d1c481284891d4b7a288f11e2692435174715aacc0f69b578a298e7b59c2c2bc972751e3e9062d5665d5651944d8cb451b542bb) (k 8 17 0xa449176579627913192d64aea24a919e63a165d9391a4a922526598bb2cccf50959624a94e51b37122c091a18aca94aa2a5c52a9a83948d23c823c793464a3a94a975482a4b3bd8b33158e31546979c9292a5432d12a4894a639621ec96d4cba94a5798b411946f18aa12365249585314d23c8c524abad0462cb44e9e4629628d9c857a77410eb2d1e451a3492a855323137aeb0217b4d9686d34458d84588c34d0bd345719eac38117a68ce433ec2a6cb64a1144e9125796250a1455ba85190657913753a83dacd57244db33ca331c499b651adca6a4a50af52a1b53d24a9ea446127ab690ab0e045056d6064b99161489472d52c6420435144912c431576599642c8a45992672575392733d091599432d8c90748caf2626794abb42cf209326d074794251accc72dd52b5)) (k 8 17 0x1929cc2d2b48cdb0c72be4661a562333b4144e5459dc95434ad768f18e2466d93e34686af30cbd0bd44b0ab38f92b929298e859ce58912e63a261618f2f25ebba8f3b36c9fa5ea38b363c2c579b71f4ae32cb0489a3392726918e52a0aa92249cb12a491254a9f612929cd34bbacea398f43292315059cb2e461066daa425d3185ce64a25e6893a63c2cdb4ae3294854a472f50d0b4ae3aa313f30e76a1a5692a0a4652b28d2950cb37fa3eb7))))
(br 131
(br 138 (k 8 17 0x988f294952952627122499a168d9b7250af65b44252af2c5962a5434a53346d662bd2b4cd8667a8413b31554438de4f8ce27d2eb3106c726663adc51b0d962444e962688fb391469f13552d59534c78d93a832363fd2e6f16e619e57a2a6b9b2c9b28cb330c438f66196e4fccc4fa731b5785799e61a36831964c91e9f17a4693e5299e5390b61a454319132b9b1e4cf0223294a8cb330d7a30eae4a5454dcc70e67f98f4b2529b98f2b42d9626f0b50c28c8385ccc31d19859feb32168cb0d5ebf1554a819d2a8dce5791e4a95e95e18e8daf4af8c854933614c48dc6542b504c93acb8c912b289ba8a6393acb98899c6551564a91375f94e9950885a66a11274cd96a194661b455f05) (br 141 (k 8 16 0x27ca8a4432cafc4a632308d91ce45097ab990b9d933c08c0b32bfb1b25574659759daaf3d4d522564579179b26a6726b991f5811579aa4e85a4aa7a678d19e99dfd3e1666de3c59e0457dcc5e4d62a6a6a55254d56698b2c67a1699cec4d57a7d9cc652b16698939624a9918a95096b1d0d1468f28ca568eca44cd6e2a59e465974cc2d6324e5574ce4abd5988923d5e09fa986a46acccf5093b02b88635a453325c9f5eaccaf16642a850617aa5accb7898bd28444942af31e16c9) (k 8 18 0x1492f448d6d4b1374c50518e51cccf650eb64651622d731169aa6232653492b6bd9189d2f4a92d45094e274a733d1e671053254e5f9525a8ec48d052154e548ce5a97e5b22cd395351537c784e4e483326eeaf9db0c4c60a5f9929bcac828a38c8948bf8cc8d3b18733419194c49dca6fe10719496e2119aac8d3b3384f4c5495194aabc97264b1246a39c861c652265dab56c5fccd3e12e5f947238e83fafd054c51d95b2c117555c4c94ad8667c4c4ea3226a9dd55199489733e6edb)))
(br 130
(br 138 (k 8 17 0x5e496ce42bd6e1d46d234a56585897e3c96e4c93a528eacb1b71f38858932cb1971f2cc6450d2f4c8f255c4ccb6722dd1f8c9f4b0a5e304995852f4f89fb88b0da559a395995899675895d4b4d854d0bf65a3f2f8c9228910236cc344d6e4b51f9785894625c9f57a644ca242246db4932a565b444643fe32a32a65e11350d375da6691a165194f2f2bd32061d2d0bbdb1a4aeae20d4699c64536322ea62b0892892c35913723cff5d9465297e57a6596a1) (br 147 (k 8 18 0x106a1a6725266a1a8b2f25ea1a3c62a6698b0408344ab660bfd2b27ec613e97a2e3d92f4b4ac4fa0ea655d211771725668c7e8628a9f21d1799b2c14b3b50d339293b1fc8b25cc71fe8baecbf65a4c9ca3223d45274c7182ff65a8c1071951c166323e98b3965c8c2764aea68f31e4a2468f31d462bcbf2849f28c9d6589b9c49d22582c30bc91254c95214e502328c1a28a14eb6c325695d9266d895a32bb30d7d4793b13) (br 153 (k 6 9 0x19297a2e89a474919653582a1cc431c95a46ffa4868cdcc73feb24de632527295a3e9192532c57ce4a48a992a332f639251c4c52933740828e4a62acc24caf62966bb345fe1f49ac653b21) (br 156 (k 7 13 0x1230bf4ae469bcc462b330b123666627fa5ea7a6ea4d84bab02b0aa2ea87928c8d324c50b2b0a46e216e594c7323fd2ba490b54c9414598935a913798e74e229b193297d655352ca1de9b313e8269c47dbc9235954d514652bb19a492b45d373fe4a2569195ec74dd8b21) (br 159 (k 5 11 0xd15253119231e92a0a632512b3fd6e4acc54c4ff5165e6086297f2b50cb347cdb4dc5dbfe4b21) (br 162 (k 5 11 0xd14c497d244c5912444ae63793251254ab22ecc9a4c8555) (k 8 19 0x9d3fc8baa6409fe4ecb43fd1f418ea47cff45d3e648db2df232329d42cff90abc584d18984bea6959fe9bdeca392a2e287374bd0b27660a5ea6ab6b7bfc8ca7642bb2569188f32e4a4950b5196e978c34dd1f4bc97a8e95b2d870b3a3a829d94197c2c4b65f2390897c850b466bac723e9d9fe978db8b9632ed7f176c94ae263049bd854185895a2e85dbc95a3e2949785b1c8fa87373fe4357055c9150e4a6096ebb1632dc9d4c952a389a6e9d95e584652af3727616292a7a166dc94c132d2f8b8c99190b4ed8e264c91fed1524859fe6dc94c590d44585890bb51d2bcccc532a0831da222c96b2549254c59250c4aea663c952fa48c350d57192a39872f4ac176a3b2e5e618c332e5628d7d85a46c71855f5124c4fa3296f4de329d0a6a0d9695a4651bfe434b)))))))
(br 133
(br 141
(k 8 17 0x5c459a83391671d0b39ca3b31126599768ec54272971c64a4e4a959912272348e244c96c2224b31473998897243591665794739629a32d112ac952264515765195e59ab68fd64a99685dcb6965c51d9ba845792215e63e24b18e8a1548af26c57952c71965ecdc9ea62979cc8c284b16594632ca352824eae51a7c28eee9bce55e2bd8e26c57a7652cc431d3798b2c25e2ac28ca42896c554d92a6ea15d84e942488ea4a93f7104ba34a35d93f8d18e4b9473959c648c95220ca131497295322bc8ca3a950918ca3aa12724cb150ab516a54898a245ac64a1578850fac128576112549232512f214c4284de4dd5e1a4af639ed66c9)
(br 144
(br 78 (k 4 5 0x48c9525cc908365898b2e2b19) (br 162 (k 4 6 0x1522a57e30593252f264cc4acaf29c96ac5) (k 8 20 0x495395d95e19c8b4954d50d2f2ec4696a9b63a6420d5e9197e465230bb528fe57afc976389739b2c9298a168c491aac8d254cb45fda45fd054b29a9c95f2317648c645d8ea9ca3a976396a112496654b25d2320cb539a8c659467f854cb54b3264a494cb9ea042664aa19252bcc5095a66bf4664a4bb1c5a65aabd0d460af63afd2320c971064b9cd9612d65b1c2a65a64c95036f286465232fc529394692ec71cd9632d037d17e64a46c1)))
(br 153 (k 7 13 0x2fcb526228da3391425ea332f14251c941e4b8a86a9a2eaf4fe6ea293f26caf63849ab319285234eb2c91b04638326c281274ff5165e2e2992f4a9133593249bc6464a32859285e9a289164b8aa2aead29924aa6aeaab9a2aed64586aa42a2acaaea97a4b19659611923fca9acc9440b15832d) (br 156 (k 7 16 0x5aa4c2fd2a2fda2af1fe579578c84baf6465aa8ca9ae62bca326e97a5c46b1e3258d3f91899254bd5fb2cc114b988a72fcb5464d1176539527d0bf68864c5176549b65798a5f18a3e952974c96625caf314c32c29ea324eacc1f52ebd176832fd965556517e5992f251322655d2f58e4ecc41888a5ec6431d7ed1062229a2c5518519fe9bc9492d849baea3acf4ab946aeb15832d) (br 159 (k 6 11 0x1314745097a585599690a28cff4ee3298cbc585855065a9e92d9892f55d81155566c2586ea4ae9a97cb6321558ca832d8eb2c4c65ac1) (br 162 (k 5 9 0x5ea244c5129298ac10a94498aa32d22e2aa964454f6b2cb152388aca85964dd2b44a6260c551d) (br 165 (k 6 10 0xb0a322edfe9ba632f12d31d3245c97176c75184c952648c9989614c7732d408a1906999bc9414398e25255665ac1) (br 168 (k 6 14 0x9baed424aa6255ca115750cb64a991415d9699684ccb6ae264791a58ecb0a1a576196a829ea628e8c792af2ac8ff12ec754a8c1964ab0a7ac1) (k 8 18 0x196649155349729532979824896b2d04de4abf8cba6dec9150cb59685d98a48cb5836f12d16196aed96a1983691fe5d896aed022ed3aa3232264b0a828c8d1acb3ecb11948d31a3a8c2fcb5958a35dd34aca82cfcbc64d0e5ac9896b2c9da656b53543098cb519a3a46a6a864ba8ede25ecb28d6b5344b68eaa97664d0ed2c724a5965e2465fa8cbb25d966093115ec9895a4657bfc4bb1c8151a87250a36393a14262a8c8aaedff2f0bd448b24c9478c8d1acb2c9298a9eb065b6318a466c2a18aa98aa1b1d37979835d015f1996c95434c8accb51925a972d5464bd1750d1d4dd2b0af1765195ea130c9d92ebba3ab347e32495194f55d346b2a0cb59624b2d14192b258357)))))))))
(br 101 (k 8 20 0x609671f27ac2c6d151069493d34672273258a9634e54b8fa2e95c8c8a92791cdc2ee9659a6e4e4914ae4614647d7990a95690d62734b8faaa47c5433927232468dacd0616444abcb32ec9098eb49468319824cd68312d24c7141c7c41a5b550838dacc7a14a0ce96ae74b8a8f68317b2324623636b32384ed23419ac57c7c2950696d5441a729fa464e4bb8dacca214b4191b23ee651c547b2256956d2b18e5197b23236b32d8af2c49caaa91a36b3246122a58f8b24792daa91b59a0cca0b31ac8f19d7641c6d5b2373b48cde20c9348ccdab2b7a47150d648d1e2963f1b17647d4a4c95f2d3cc64255754945796695cb6322bc49c9e3e2c6b98664fd2f4dd1fa98e6a19465e9634b24e48c8e2a4a4ac93294cb45d9225364e43c65238da849685da5b4b56c96cad234e63248d2b90897c65174dc929434327250c8e2abf) (br 89 (k 7 15 0x24b19314c148d1f50c5184664b2d28cc15d8c112e609465bcb67f131823d96ea3a2e4b63f330bf2ee4a508a348cb78cc5415e2bc89a0a472515f4ec7b2be4a91c85920599e8e2298cb2512564a24a8e14224c92a64b619696a1bc8b16246886ad9769759c8718e439ec9c8c7a986a244c76349f4e50664adc2ed7a57a8e3221d1722ea31c5422b25da532d2d58b1b) (k 8 17 0x4652145c4ace4914ac48d8a50c6c419465a992266a3a42a35f848546bf538a1982a346d9f1312d4ac9da5b3928cb78c85fcacc957d3703dcb69a6792d28d539fa7319928b1926ad946a5c64c590a6623264c943152e9f94a48490aaf4d17d3f33ca592862a5d6745ca75184b8f667a3cc55bcb46285b1f4a34857ec10b56294268cce264b4b50f62f4af4b897ad99f19125a096a9aa969688314625165292ae57113ab99d6725b278ca844a65a5ab142a6469433f1434d8cb463617a4e65a5782ca529719d6749d43195b4b8857d05398c95731e5b250c78cb4423cbd24e325f89328c9923232c6d4268c4c68cce2abb)))))))
(br 99
(br 144
(br 127
(k 8 19 0x12520d39052cbe769288358d6ebb1768fa722577358e4a930855592696a8c6898a86a2b332729ea4a5b94624d2d28d76b319299a96b184292254cb498b249d96695c6541929634ccb39792b14a4bd8d9355d334bd3951892a1b33314649229cacd6312b2465a4b956a360c2c306721674997c8c20d632cd3d346823052b18331183252524ccf446aa65a3156a12a59a944e487255665bad4b1906d18c8c1ac65da0c2bd365a977332325ba6260acd9227a98cec9898aaf4b6471b07d2152659916578891f54642d1f4153b24b2b12328c7b55966d707126cbf194b38cad2a4a52bb5285790a86a4abaa95222446b922a54a85f24c419ecb32245d922a54c83cc650d1f49511a1ec8d55a953a0bb8ca0aa0a4d731136327248a57236886ba572314b48daea394b48e56ab247056292b24b3924582cb)
(br 130
(br 133 (k 7 15 0x5ac648acc4c511561a465996312f3348c96acd332f0bb2af2ba4a5a314952a672a32566b85d9af4d147775292e0f2bb35d39326620f24895264a14a36e9672514655d1524657966d7232bb4ad4a2ed2b4e51a4650d4c88aa952a4c47d2553a48c3ca5a55cac46aeda25cc3ca938514a3da472b62b2c5991a4e4e232caf47d8a6e9692a4913261ac1) (k 8 16 0x88b061ed973b33c097b1aee7652d635cca5a4ecb418cb599472f1821ed11374b33065ec329a889ae20cd756d971f1869da8e4c98265892ace2fe1a62aecb30c527576a3a72cb9794d4bcc12cccb8fccc44706b58ae1072f4ccf62de762233b49893a629328d33678a916a51cbc4c54d4a9a24e4be3449347c838a9bab727e679bb2516b112726eb058620c932cac6af2a3c94a49269dce4316d69da8f110a362b055628297a944e97c60e76979ed1518a32ada92b05972b0f6b592e599492bd46608a39af0d292dd3449cb162228e6ba8c4ad471114b88acd2d978305628891a978b1266a5cbe8e8328f7128a1ee9a88a5f2b18a2ce5e88b5c4a8faa498a60ce59723))
(br 154 (k 0 0 0x0) (br 136 (k 8 16 0x52ca597661a4eab28a1e48d4a94a28cb32ad8a314a5245832313a535494a64630d7653636dd11d91976bf1765250d145468cb3d14a54a56689e42a67aa4a5e4611b3f27a92e95915f57314649967875a49e9769cd2d7e25c91a96c55a92b17dbc8d33d27bb9495a95459953486b32b7a7e35f0e2d6fa50e97590a34292352d4a449a26093a5a8d349097d0dae5d9229fa3a86a3f696e8d12d2d4b32acb74256c1346b25671222553250a2e25124ccf65b0b) (br 138 (k 6 9 0x2ec55b2cc350c32e8e499af230dd1a492c64b5ab898ce5254988eafcb5578d1272559a25f92f1948d970b) (br 140 (k 7 18 0x46d0a1f53a48d95951ae489777525446d2f6b92f46d4d5d922a514a5bb74c90e699a4661966176559628509b2cd76a52563608597aec914ac955181c48942a948d26452a74d10bb5296248e942c6a534495a669a97e5435cbb529a3750d74ad4a4893a296fb65255961a37569445594b2996722eea5534d1324b30a6a154a64b764a48cb324659c6c176b38da464592e990b348c8b4cce56b0b) (br 133 (br 101 (k 6 14 0x15d5bc851a3390a5254b16b98248a3a9c8a3acf4346d3f5bd3991aac6093a52a5cbb1224e8a4aad0a4c53d346ba2acc128cb3378ab3c9762451d4bcb44a8854ac9714192a1abb52982bf) (br 96 (k 7 13 0x374b5136a196651afd2305b11a4d154af928af1ccca2d2ab2a50a5ab243254e4e94a1524d18a54abc69598f62cc8d2d49d2a5861a5467518a44925374b54d8af25e7a91266a1a4661956574a91a5472b07d989232aca3628c95064b39) (k 8 18 0x4ab2459992b548d4b0b3648b36e94996a463254b48c68cb5332f04b9e4a996992156af16d0da58af926bf11a4bcb498b24a69874108f9a3492254a4cc93548ab6498add428c950424d524d94a59b749747c94648a5aedba4b864c7c5b1dcaf55858a24b99123b9a24395e5dd0c4d8c944a4c92a1b334283db245d966dd2d4ce10a891a5594e4e21522553159b242a52645936319666294add262b525d1e2ccbb0914755646cb44292ac912a52ad5320c998a7a97cb44c6beaf91c6c4952f25e5a12657b14950ee4995ea51252265aa95f8629a2bb2549155815725295532d2f244a1455e868d912930bb4ad1d5498a4ed25baa3))) (k 7 15 0x11f4dc6b906459263049d2a426d524ba4caf64c6c59a8c2dc7724c97a771b6e81d636931dd92bb0910c1a0b2462aec59b5c255925d9af4d17957d69628a96e9924cc763693aac608c164848992c128d56c318252d4346c4ee972755b2c51833a94c165966bf0c9608326ba27952a5abc64e0455966349824c91d35d52255933b8d9795a4a09076351cd70996293b1d6591d1a4c92cc5fb2e5f23))))))))
(br 138
(br 130 (k 8 16 0x1311f4dd2a4d14644ad4613295ac49d30506498ab4aea6cb06ec4451aa72f32cb7959febb232a992d97a0eb3049ce5ba263074bcb73051147d2d5c9a2444d154849a3eb728e32c32aea6a5e2ce72a3898ce5199597625b5351d2f65ccc5c96a54898a152d979312e45db451913a96cad964bc5c9533925e91159b2959ab9972b838c2952b93749160c2c2ab616052b222d75c86bae7121115c8fa68cacd7bc89554ae2b484a8fb555c4dd35ea225755584dd9c8baa72cb4be3323) (br 131 (k 8 18 0x9b9671b32cc342c13fa5aeaaca5e59858dd59c6ea8d591674b8d8972a67fa16ab2fd96565864cc2cca385d2ca5ab31b25ce430cb95a9396e888c2ccb5f99c2973930d0b6e8a5a830b2cd7e5a9d42ac932c4b328c51dfe361378dce52f4cd9661a0c146dd2d58655a964dcb72ad3365888d2d2f5649ba5e910a95f9ba5a9d6175516a9785f9633785996344b92d4dd59c6ea8e371d26a4d5592374b4bdba9b8b15a82f6bebbaac444bd32d4649a670b4bd7f2b) (br 127 (k 8 16 0x2fcb509b13196a3248a8cb3a3892cb4974648cad6724e52f496aa6bc2c519aeab1464ce4a5baec6e9a211f4a94697b754b23e59c6452d2fa9a872d9c92d214a36b892cb45596a51a4cbd5dc6c46d5b54c5cd2c34696838c92746c6bc2d564bd434e451ae6a1a5f0b5fb2c92996608c117a65ca4519625f5713aa656946465a4a83aa8b328c50d4660af45bd4b59d3fa1a32cb0bf346862fc8e59a3297e0492a5f2d1971f9c84993655906cb28daf23) (br 136 (k 7 15 0x12f615b496abac0a3aacb749c9bad116a2fc972acb5475594a8ca389ba2a49d375a3550b4ab2992e45f9ba592ae8e10ab4afd762fc615a63a565ae17260afcd19c8bf474ab25cd744cc428c98e7d915f92d286bfac8bf172b53753197cac529a25e8acd1d794ad125155325) (br 133 (k 8 16 0x2b2b0aa443a5eb91722ec65962b3162939ba5c489ae496728e8b95a4a5ce52d46c8c6b8b15d91b2542477232c991890ab1176b946c649ba5aaa859136599a34b16d2ca629528d599ca564ad554c63a2ae59c6cac92acb6b8588eed129d76ab15295912ac8855ccbd4b65e4bd3235c518babb26e98c7636296aca8aa92f64a214692f4accad82dd0a52e65a2d8ee4984e5327b19d1d5797a2ee9ccb4bd9798b0eb7726c5da3a851dc4daeebd24c9ca3aaf51919172bc9124b6b2b89d4234955c97a588cf3912343936bbcac2f8962e536bb1729fa7242c7596564a92e44c8b25495e32d733919642cad82bf2b22152d2f65e1771950cdd2e6362e582b5) (k 7 14 0x2f65ebb12f24cb78c97e55b2cc323e5d97e55d0ca78cb23c4e91f23d52b48cb5a51f4ca335541892a8ea323c9932d2f3a969146a592b294652253525b8858972cb495af23282ac8dd24ccf2ad76bf8dd17b232adaf1b))))))
(br 150
(br 141 (br 128 (k 7 16 0x156318f65d9fe67d4d4320cb309155b2c65919858ff42ccfa5a1c0971fd564d8f67f99f5350c4d99723153a692e91a0e967914a132ab5490624aa95954564838932a522345494f224e8f079a9aca992dd6b3d0a92e519324b522c99add364186796f534cc5b8da378f6835d8b5314a559899a46a996697465972f0a9294bd14ab91a25eb152e25d23418a92f492a8ad131556a3) (k 8 18 0x15320d430ba6593217467265522656b3d2322accb9e8516a73150d23a59e491936498992868fd9d595988d65a1cc1a663152260d3d235594665627b9733e722ad336b8c52f49d2a4b95da8c324b59e8bb628b34e5ba2ecb38c8b332e3f2f0a99298a5c9a28c89712e916046baa4988dd2eaec9bce45da7241139928caa298228699b5cc94e5233c93e7a4645492e2a5ae9ccf4d63fc1e5365792e12e534e4f61e5775350cb3abf232cc2ee60aac52a5c7f1ec63a9a8615e7b599ae96464c52869996791a82aca96d715daca97394393932cbb27a8cacc9cc8c2ee7b339792546426dba4b8a946956bb17667176752feada868ca7a97ce54628d7555d378ec2c51aeaa5ab28c8a1952d79e85d9af3dab85dcf5399789c976b34758350e6f11)) (k 6 13 0x30d4795a764044f6633920375536468fc151d1535dccf30e569d89ccc6462aaa5897b2e9e55c8cc32ec5ad0c5fcae031125661c6432cc19d83160b2595a8691a3eff))
(br 141
(br 127 (k 8 14 0x9ec8cc90e25056e4cad49d24664aba4ed3464d1420ca3a596a2d647390a6418d1314c1a093963501919396e93310aab2ccbb64ca44a94ab6ad2a29823242f56a9c9972350603312473513f346729e89e9431fecf399189c9532325ea248d82166954f59228a51d9c5cea294a822f5875951f9ccf5bb252eab28bb35e6a2ec9152847e9b755753d13d576eba51141b926268bd324b142d9416285276ca651661e4ab1f8d7bbabb352a69fa9e9ec967212a6baac3c94a9b2ec254bb4cacd6b19) (br 128 (k 8 16 0x8324cb311d19688d2cf2123392954514aa2aa49dbe8b5aa739514ca20cb341ca332c8599e5ba228ecded242cb14745f569a99674bafaac4996618a68d14589225e8a5946bd2c50b3915e5ea3ea955d045e8a54e92531458972889e45e936578b155a149d9c83d0a5888ab579e45e95f4154c8c59d3d859622cf5d8e8abace5e24f591751e52a58a5f391065d93659aa4b9a0859c2c59d4c59cbccfa5826d0a2c51d4cabcaea629c9399ec444daf646b50954bc4acf51d095155265e90b5d23e2e90b695155223b515153a10eaba4d732bc83a62bd47d6ac90af4a88558922328d192aca2557a5c82ceba95154654e94a4e56956425571baad33d1365c9ae59d756b19) (br 134 (k 7 15 0x1ae5d993315351d1764191d559ba565616484f593610b74946564d64b0da49ba47114883cde46b9228e8d36942d145053d5292acaacabc8d724a912ed1d5fcc9a2864d16ea5151d30aa2d06d228a92b26b24dca6c8e22a9176b19ae264b91aea9919692149d2646ba3a5daa55611d505635491d695634ca5447552a31534b2e5bb510ab3fa668f8b4a227922450ea2aea652228298a4e651553549592c1) (br 136 (k 6 11 0x166a1cdc4c5439cac6559ae48c8c3067a4f5856293d2f662b51314f4692e56a4e982dd0d72ed6a2d5b124e7319) (k 8 20 0x1591534ed4b57c54cf351918b356523a093d6ea6f390dd4dd239ce6c15f4b376738d1baa5dfc24ca9cce465b99e6ed8c315572b27224d0a549664f4b360b24599965a47513b54a4eb5515392449c93ccb9e8b3276b2cf4cb3593d32f063755f48ece27b3b605573c82759659c8c9ccdcb558833eae5b95edd196c195267c8d471d0549626297361a293a316ba4f56a246a0cf6a234491a6f3d9c88e9aea932452d3748c97549324f54564d4464d64ac992c10a9946a1966aba58a5aae822ccc16493757d4b91ce64a4e452e732598c2c9e85c97a952cd3d64851d9c9ccf5ba0d1315254eece9ece647290ab32cb312a65966b112633a8c558ab3fa46ad99f4b4f672244c9254baaba9eaca4f4ca41cb3325375dd4b4f64b39858c952cbb1ae5dda42ccce49ce432495c2926852721929319d2a27b39244f22ae9658c1d6b19)))))
(br 101 (k 8 17 0x4345fc0505057947232ad2b4ed2f83a3a8f880c8d412ac95c651f7fa22246ab28cbb080c1d3d10b194c4f292ac45192eb982ce46ba3e10683c351d4450110698a7280bfe461ae5dc351f4751121e6e1947d15d515630d2549ca8ab98282fafa45d76329d23e8891d446464692e15155c1d1f3fe822ad2321d119b89ece63291123139958b32582a528f85ca6292c162248c914a51f7f8b7a67234ed2f17b472529ba461ac1) (br 93 (k 5 12 0x4ec0999dc1482cae725ac65434740dd33e732b82a871115149676496670d21aff) (br 97 (k 7 20 0x304a9aa896a0a6e4195648afe152954f52f648276aa955e464b74d1192b94c60b071ba64a6627699ce55182c94aa8ab28e829b93b2164695c7460c7c48c8b2ac58a0a97ced2b9c849a67075ac646e96a8ca4697946958ab2733b244d752c554a99cabb2b82c4428b0728d114eaa235cbd2c50a2ad0532482a8d5224547325830d162254835a8a895695a9cb91525ec44f69292b48d1e2ac9cc654701) (k 8 17 0x4151d273190a9b370533e72a8c444989d29751306a62748b306ee24d43b5c1c8fa32ff2028283f2bca399e5ba5882dacd715e414ffb5982a71af4b13935d4fbf183972d6cddbc8ea3280a0b5b3d882ce410c7f57c1c82b044049d83a1a60af4a1883244d73d88358d4735c91468a32fe3b1155847a0f392d4c12726096b4914e3d91d55c451610a8e992488964e49d3884341c1c46c441fe82923395149d45905b591d35c915584e545b9a925ec1d6b50d4dada8d272309d214993060aa193d8ea3e8898358d4347dfe8c8aa9194a6721ed924f4bf8ec1c869fe9ca0ac1446473b20e5344b57a925ea9733))))))))
(br 138
(br 90
(br 130 (k 7 14 0x20e33d1f444f25f8889e542248b24ccc44c59e5f9c4111afb5d332bc9c88e59877a1b6cbf51888b0c6ba8caf226cf47888a72c351ccf83932b90db4cd6e4c8a32dc51b3c8547c214cec32fe5e0b999a26c336e0f19272348b0aba1ae744d1029a93595e15722bd79566dac1) (k 8 19 0x8c972bb17b634fc8c9722aeb9464956197e50dbaa3176374b310a58aecb96b8856dc6c2e4dd5fa645e95e1024df0aaf5cb0426ca342dba8ca621c49b11b274d22c8f24dcb72ae32951025591edd0aebf5e95e509721354ce266da5e8b232464a94a88f0eaa15ca8c5ca3327322c1abd8611355e36254a72fd469316555dba328e285146419164cd1b59986a1678852f4af26457ae583071274fd374ad1d4e43597a955844acc4a1946b96d9664bc51b6d860b2a9a98de73a26b0a54ae4650d798a545f9524ca842a57223c652e5866bd5417f3161591237793cab2075c2d4531063555646d5c89bafc6d2ad32dd85c44598a34e5075f91b2ad6e5c91b1192ccb98daed9e2ec9b50d23116599195d9731b14213e529572d28572162a15da8c20d4689956143134cd76b76b84cab29cb74599563b99e2cca32fd5e8fae582ff))
(br 87
(k 8 15 0x414ab20ccbad694a7c5f89913e48a261642cab2ca222acbf83c95551668ba46998b32ad1b7f92388a0edd112548a9106659572916699a3841aaf295e499aa8ab224b3166dd4f88911329265230d06d8f243a7d39468b24b49a90253994859966dafc3fd0b54a3448e6a8d8b283b74eab913247996494dd4de2e197531194797259b6d178d8d12846da428f172172bf2aca168a6411ed758ab225db71b10626559465624cc835fa42cb2b286972c18594b36cbf4862250c6dc9c8bb2c609965bccd190b9658a960c2e0a484bf1194c4a9886398a141ae73745d3f659834b0b3414b960ccc8ca4a58919495a260c6dfebb)
(br 93
(br 127 (k 8 17 0x2f52d27ea3c9497a8c97adc92a5e4c95682b4492afc4652d92b3c495319697ac126e82868aab254bca35f854c94b99697a4b5376b93750498a4b2d2f50560ccc33eae2632d2f58297a734b0934e53247892a632d2f5824dc97a6e8f4e53352daf0b13127ea7c644654689b3c59d7c26ad78cab689a634b5084654120dae93a8556232b39992069ec8b0aa119eb94c5251365caa65a4c513142a3499194c5255e93549d294c539226bad044c5425ecbcab97b4b2ada22e4ab60c6c4be32968b199d2f5f92f2fe6e4de7e24e4dcb733c96c5f068316117e8c9543b2f5739b841afc589fc29a7e4e4de2e9fd4c2a69f9b890c65674de4e9fd8c2fd19939ae8ba8e9658eb64b5250836b88e55cce52c4720e4e5bc6636cb) (br 130 (k 8 16 0x65956b1089a668b17d7d609461824794a5193b61969264c56114ac125699cd44526b8512bb0a835d65898b2c2fc9d93b6c3a94a3e95d2a851d55524ecae22b9044663793c932274a3444995c91154a841a522263892ad8118d28f336148498a431110247957694c89b8da795143ea3cab204551322cac21651140a8a478d2855a6f21554b52188a833723d4507d88aad521e44c92d53622a09f4444faa919572d1142152a3429269c8b12856e4cc16441548f285608db0a32757290a732b88b7429a8f5088f429324dd470b92770acd97f2f4cc99a5e9bc2d960dd4ed85372ad6e2c4992e67319) (br 136 (k 6 12 0x25c4b946b934446e6eac89bb4696a126e8d88f3047952c5392ea35c8db28ed230ab9acb7425d46ab4849c9525ed699ba8a28d7b5c956bf) (br 133 (k 8 19 0x55c79a8a5a2fd372ae8290aa4409629b95719163392569b9414dcb9967475165e4dc506266898659cbeae173509064bcbe9a2c286aaaa8cbd315152b25aa092e55d36c64b52f4de862ae724652d25e7e8f12d4654b5091a2e5562a65cc64494eeab6891925db65f92f234b10cea9274792e429d52bcab25cd0dbaa30b18c8f254855942b111f2f2bea59063ba2ea3688429e45d23d591425e90a47ac5ae0d154b742c5af1914a976dc6c4b8b0a6ea120cab6882145b1f5372ada2529732d24c9b956a15fa64aba6209babaa5ba564a92e234952c29f4acb744c53940952b996823d416eaa5395eb04ac9720f32f25eaba8eb10de4b906a313a4b9a3218c9195c55d106a31752f9684c632b19b83bae486d552d46492aab4514f99a869fcdd7ecb) (k 8 19 0x6e956a9237190a926628e361bc4725e26776e82a5ba53972b49aeaac4d4b4dc3bc6d561534be26c12822529f29cab22697a2ea96ea157e236d733e33570dd49d3745e4a5b9194dcdd8da4c35d3750c20c411c4b389a674f0a92de26999dd1b11b4cd536126dba182a596e51c4d3746d5646c6da7ea330d332de32bd23646c8dc653728359161a0b1eb9956aac4d9e5f853a8d252dd86a117213658a84779b94106397aeec1a66a98f74b143a5a6e99c5d7e49d534dd3f0b3979ecb70bf97ccc26e6f9796e498a367c6e32cb)))))
(br 134 (k 6 12 0x59a3edd2ae5994665afc448cb47d3254961506aa49c65d56528309728d2746d432a55636ca32ad0b30cbd2cd1f6e825d276d95685a142151651b2d7e9f1ba2acdd2dcf21964291323948593753291) (br 130 (br 110 (k 5 10 0x44d2b4cc5f9565396e1e586c088fb9a1449d176d8a361966555514e647111565396e4b9671f) (k 7 20 0x25b3930a9ad640ff274cd3e49d33958a99c83f8b2298d64091e5b94e792a4408ae85a6488996bf1114b5524ca34ea204a92648d2a9352049912e27c6740a34ca32c88a5b5d25a812a54a1111dd535519696e14654eae4446f24d42149a4d4c63ca2647b1a9f089ab3574fa23710b9514ea1953a485994d50b2b0b29097242b334798846a8c4fa5c216573fb092289)) (k 8 14 0xbf09726e5a375375eaccab1669899e559bb1b1665f97b231565fb2c48d96ab892d64b8b5b39272a9575852e2c2aba54d865a5e82a6c2a0a62576b32d2f5ba585316b440a578532d730b25a5fa6e132a322d372c69746dba1d5996b52b614a95c8a2956a325e4b110fa389394a44a50a659c4555412c8a341859205227d5589105ecc696a0aad1213e3ba82ab5c8a32cc92c2c2948d13f4198859576aa92b2c44e62855f9390ab29cee3497f571464d96e4f94e61af44fc9ca8db65b8bea8d8685c45bb07))))))
(br 141
(br 90
(k 8 18 0x2328ea84b9142479192328ea850ad72b455962214ad6db7428e5a26642c50a38c9529caf48cb24498d72e4cf262a11463cb165a166d70b33899e5692d50926a3069214a16b9e4b12f4c98cbfc4ad726e98a3164215b3d374629bb2d25a64cc616c112d2cc2853dbaaba2322095295a85314f65ad72f459b1425e5ac91924295a62927215dc4c142974c5b636c98cbd3d485ae36d2f28d21628b92b4dd60c4423cb32b67a284b39792f284b93c8ad2cd46174791c54b28c4653125d064da148c94646562a127a47946969dc4dd19978919e947116b8a94654b2c57a30b2f1e43686259a8d8a2f48524c7964c0507)
(br 93
(br 127
(k 8 15 0x5d60289a4a9aa4492a02a90af2f49f948af908a918a93152a12be820a3a0adebeab09124a795093a549355c96921690cc4215434d14f98a4ab08939ea5cb36284892ec52ad7a1664daa49722698a025664aa12e59e2e433cb351a5ea165890946378f3314ac54c9498972ab60cb44ac89d84b9968a91967a9c8c55966225b2f1e5594f6023054d4c53d12254983139293d5d475196b98b3a0c945592ec510a57996d190b249a90a529312ccab93d1e6d2294853f8a5518b35a47948b5c28d42489664e972cf3265a24451a147519667cd5259c95f5cd4b33cc92ac41992b769c898835be5c2bda267a5c4c5a25994b6716555d0a96883274ad65b5e4319)
(br 128
(br 140 (k 5 10 0x2ca8521725099ad26d142915294d9283cd355b42cb55d30a529929d) (k 8 19 0x92aea79624855a4694a55d2e46b8db92aa49497236e72214a55489d10a3893251b5c5e95e97a58972c54bafaac3c97557488aba795a428a32a86d2c49a4994896958c932cd339c89c9a3451ae4e49942dd4a54e833d0adb35d25548589393c9328510a9294aa910a52a74285116b99e68a44629fd57370b3295b6979259e9460b25c932c51325c936a54942c8d24ca149d4b84bb6c4ba8c92cf48e29439664592e539288db174535455855ba9a6639cbd3d3289d26459aa4b9146a5378a54942bd8a4c9692654a4e972973c8629295e94a4c93a972a5063152518594867175724c899a599453d4394972549467725e51a6c54937a5cad4225c915142a4b9b49223fb6c36ccf52e9eb38cf93a8c5e97268cf5572d0a2cbd0a214f21363ca1525548851953aac9451967ac9))
(br 137 (k 5 11 0x1595a46baca52906a92e4a11314d6d212f42acb4115525548c1504a95cb749d97a50d2c5e942c9) (br 136 (k 6 10 0x55e7a68a632d0a125db628b7360e5f370f25cb7496a7319052a644b9e4b92a66e13a4895337508a51d4b96ea330d) (br 149 (k 0 0 0x0) (br 139 (k 6 14 0x52ad24bb0ab08bd9893962854cf4a31e5375c9a32d0a34be5aa5a844be62a5ad22425d598908e32560b244f531969619294b57d692632d90b742e6a2286b2548a930531648b1585bb0d) (br 140 (k 7 14 0x14d1415646dd34615972f52836892a53249d244a6914a0ad66da16ca0a597b2caf1d72abac85352ca24a792149ea6e99922db12eab8eea3968dd324529626899357296ab98fb7875a7b5c266856b993679089bd9475496730b) (br 134 (k 8 14 0x1592f4a92b4b916925f21243593c8aca5f21156c14c8c15c9524ecb92a498d650b4bd1b3713a2ad2254a842f2c535d560ad48aaeb25c8d72e5522a4b950d048e9375f54ba89274d51d25e57a3b21b48bd4ee624750b2c53752c8ecbc8eda4514a11565e58d04a793692a8a28ccf52c8552242a92c8c12a572dd15953d31584488f265cbd3da29455a55232ca2a6b2f4f5824ecab27d0b0ce4b96e4ca4c4d24a62b2e42c9) (k 7 14 0x2c2689badb28cbbab2b4aa250559516ae545455758597cf4346b29ccdc624a6983599685c6b2bbcb4b8d166e2a559a089b8ad6b8ee1dcd74de82a96e8a91e592192b326ec19cc94145276c23b9a2db28b4b4f44b8eea396cc4284285525cb74a19a298cb5b64b546375631d054c94d12d2accc53d968346aeaba0827676969e4514a5ab9ae3baa5ba664688b392d5ca1ac7770593767a98a5d9321)))))))))
(br 131 (k 7 14 0x36d5a95b749cb1b2326ac9272959292a4a2ab339a097163539516be58d514ad399b8b8de4a92b4c68ff5cea6a2a83394a434a6d9e5419cae256d46462dc51956af6e8a8aaf4b564d2cf51364c9448d3732672a2a823252394cc44f95a244ad9b945062a6b793c912b4a4454ab6466e89aabb3d495930d) (br 127 (k 7 13 0x314b94c44aeb22ce4289c9425646d6539929721569f1572b629252e4c53c892a7d394bcb44895b2312157565428eaa295908d59a6721151505665599f1392af2496c2242b3a2691c955ac911364956518c92b5394c529598a32c55edd) (k 8 18 0x1729f24450ec6c5374c9051ab49f549124c92d2b4b5cdd41ac87964c9426e91cf4b128d4b36c91956cca1c64c5e4b3915e8b8a5b2e9ecb672505374f993310af28cb295e96acccb4b896a4664b2f0e13e56992cbb39632b4dd15a6eb26ae15e59b24dd8bc8429693d0ca94f88916499488b9569712c62113e3d14a92ea59b164a8a82b4a44157215a51254972ad9b8af2d24cb2ca288d2aed22c9525cab4a29250dbbcb149b3c912495329191851956912cc592ddba2c24f99e5bcbc795052108bad745a5b0230ade939944bd668599655131a5a5e6967b3514d90c95930d4a44f65aab95a31567296462e4c52b66e6e8a8ad22468b37123233761b11122569ba64c4d2b)))))
(br 127
(k 8 18 0x93c8d73216a32cc22712aca5244eda1774141523246a2a26c98692d312cb47d7723f0b4ed65988b2b0a4bd044bcb523326934d064d2491c369b75064c3499c1576293334d946a595652ca4cb4c92d626658c92d52d85d5c5d90d45936859665190d5251f99a5632cb34b6472f146918fa23e91ab6da2c7651d59551693391330b3166666295b0545d7605652d98a1a56cccb382a2ebb4d9465585599f632cd960bfac933a492f2d2ac2cd63af92d55e66c90b35daae51ac74185851a67059584eeb21565faed2ba4cb44ce16bb89dc2c9f2365ac91464ed2d5dd062725)
(br 133
(br 134 (k 7 14 0x332a094ebf55c8f943ab99705374519475dca725d5e2834759c9799a0c4c6d2bc8af25cb248d337128e53aae5192e32e662a49757a7cbc9329111a2fb4b48d412ae921470548d52ad057d1d7e16cab2bd2e525692a6822f29910b6915ea98282cd253b18b116eaec2af6532825d160a2fe7d2ea8d2b64ac9) (br 78 (k 5 10 0x5253910a82a256d2627d0c92250a8296a192aca368a51a22dd1ba9196a82992ad) (br 153 (k 0 0 0x0) (br 85 (k 6 11 0x27e7f23c9f11e56aeccb18aaf226519965995e9727e16d694f46ea8b115d94650c7320c89106c557856aeca32bc6f470b34592e5195e8708ba58e65153d44576222bbc592ea7) (k 8 19 0x3749710a8296a64ab44148c3155e6e97773192919ba518c94ba241f4652b5925a8bb28cb56ea469b10f2b16fa5a7e234a75d84d94ebb1a92e224ad37546888c9525399e8af2ed3f1765798d4d25ccb3989eb2aaca22592a4c90ea4f95a3999295a242251d770a351ccf6729a39a9ca1c5c64a72970f8735dd5715e51c5c9715264a929ccf5111696755cb1c5c324898b9234b90e8d704b1a56325239ccf462913954447611144e25b925a95d246ea0b59324922ecaf32d3915a9898a389128d2733d4444b95e4f67e41576732b84f5baa099282aec829baa328282abc8fa629ea573f27f2347891abd3f20a64aec4c592316b22af63a4a73952c65f5ba96a46958ad4c59244ab24c525326728d0bf325239ccf42874b4fd7e5264696c44cb45)))))
(br 137 (k 7 14 0x6da762ee83572831f1bb11292b6aa2a682fef3576651f526820bba0a63796e9315259325223951114ed256ea4664dd46e9794a67648e9252d23376228fb14157115253b1351fa58429e4a95251fa0a46a5) (br 136 (k 7 12 0xab2562253955b324aefa0bb93a2e95d65399bb7450d3b4ae6e56479264a92b2b2c7d572509ddbeb20b2abcc85e4b359124899ba72c55142a5378289bc9d9650d454bc58e4f376d846aaccf36c67ddc82b0c56a92a2cbe76414cb25cdd36e3e2964f6c68313371252a2a4482a8a52ab6470d) (br 139 (k 5 10 0x2c6b9ab73b48d1f276b9a862ed6652d9691a67371ba56a74449ba47d5b45) (br 134 (k 8 17 0x4a52f414122abd2e8e6199e49c28ebf4594992d2e5ecb0b75cc6333d435d84699ebbb1aae9f966619491cd635355719282d0ccb286b1cbccf1926e8c982b0e4f3b12e2fc775d9576e94627705296a1afc57a76dd13bb1986a1a533793b6c4dcdd525474a5b6414c99d99e518c94dd9637586176519665a5970520b410baa1525a4ac64a676dd1273296d5364ac997ccc52d27419661174b125536772714d5d676af61857b0d3f14561c9e864153737453541829bac3998a3a6f4b55c6ec9d336dc7cb195a649494ed7116261d1cc9a6865987275c491196c928d4b2933fa1856a8a64d265f23) (k 8 17 0x4ac52d3f4dd3396a774314595a7e9da3e99a6f5712759485559024ea8b4d4bc9789d24eab515379d9235ccee4ec9bc8d33578a1a663b89d95b0c61a6641b6cb38fb7428b2b27c75988cb55d3b594ddbc84b9671f2fa9bcc6b21969dcc49d9bb799c9c4534ab8fa469591e9aafa505359b92b246ab35246cdc48f122259345b692b5b5992a569c891f0d3274bf0a15e4393e51956a3d0cdb53ca1c7d2f48c9b9576dbcab4959969d9668f8c336ca1a9636e77271872f4ae6e1765f95f3b32cdb14765d2c42a864fe76968a365cac15b4b50d966dc7d572524e8f94b2bd3b14328cee969972b47c96c8d5625e959778924e5d95f791665da8e55e57594e66ec5))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, true), (114, false), (116, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, true), (114, false), (116, false), (135, false), (129, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1.main
