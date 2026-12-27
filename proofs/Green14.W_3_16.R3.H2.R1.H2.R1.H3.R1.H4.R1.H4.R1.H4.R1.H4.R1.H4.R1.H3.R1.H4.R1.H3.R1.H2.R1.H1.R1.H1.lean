import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H1.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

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
    ClosedState 113 238 (0x1100010020000000000000000000000000, 0x20504444000000000000000000000000) ∧
    ClosedState 113 238 (0x1100010000000000000000000000000000, 0x20504024000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 94
(br 105
(br 138 (k 6 13 0x10d25a2334393a7a0fe49a8d2745cb79d91749e6a9cbfc8bad65b91d47d567fc1c8fa569aa7a5ba0e8bc0c91a7713) (br 146 (k 5 11 0x2364ed6608eb142e46ff4ac599ff2747d4b26a47d339488fd4cb1476467fc1c91a0e41d470f) (br 154 (k 6 11 0x1272fc2c6469488124cc72dea657c0d4bf4f10e4b96e7f21557074ec4ad3352e0e5064659a1b1720e28cbf15d9486e2697668ac646ff276a193e5894115ab191923518b72ae0f0f) (k 8 19 0x1ff4d29a7ea2489ab29727a7ec1c5865aaea3a1261a1a9fa4b67213ea7c2c83c5cff4e53309f85a1e217237fcb499a3ea4a5a32bf4919ff0d14683c76ea1fe56d5d94a67751fe9dcb4fd2470de28fd58493a6647d0f3fe5a48e1a41e3a28cb17edd76a47d0f3fc2dd3b93a2e7fa0f3d2da268ca4a6eafd2ea7e95b1dd29533fcada0f3d27aa0c34fd1628fc772a4a539216879ff2d5944b6eb1d2eaa8a830dc29d4a08d743cff9687fa1f2d4ce9a2fe3a2828ec8c8ba5e1a50d3317e87858c8d297fcb496c36ea85))))
(br 93
(k 8 18 0x48e6a8aa8491a331749421a58c8d3f9a90a9287b4b93f48cb789c3c20c41ced2b8cabe10719a588728c31ca321d0620885a4cbcb1194979bc20e2b1991842c54b32959225a92c8c52a8cb187bfc26a5d13c86a1d3d5b9ae25d15194a54d49ad64a32c6461ae8fa5e3227d2345d195044e49d1ee2eb5aa64f96e4ae4696a331515a65122a5509352dd1328d1764c0c64a3a438973251d4292d3fc832850f1429ed3443bf54a4650f3264b0b)
(br 99
(br 135 (k 7 12 0x505751123ecb436d1328cb17ed944a54a1123ea965b4d57450d0bba8b1135fa3f54a750ffb28db52c34a68b1919519793950e1694c942ac9f97a9e5b8a729ea8a836f162a0a4e465bc5724db625cb11772c5b6b7a0f7320666283079592f5bd4127e8735) (br 95 (k 6 10 0x95a36af93591c1c99a6a8aa468cc5d2d12f45e6a86a2a8f88aa852383c4c9aa1a8aa5a4bc932c646ff050cf54aa6aba14244a95fa8e92747e4b0b) (br 140 (k 6 10 0x27b4d4e4449244888233aab25d12588ff50c5485a067f8899ea2aa520e52a2a4fd4f24707246ff40e9a2482055d50894b125e7335041d0d2b7f9ae23b3f4bd2b48d336d858bfe364be1725) (br 150 (k 7 13 0x42d0314a8a91c81d7c7f87d4354a3fe6a42e4aab15685a566b852a85156da264bcd78196c92925858ff95855c2d4335e4e8fa0626b3f899948a94a92925ae9024e54d3f50b4954236d132c4292045532c8c6b92f4ad237f92f819bc5949e8a9284faa5496164fd3357c1dd3d89cbd4f48db60a15296e9194d4e66b2f16e52a6b2747e06972caa692f47e2a49e6a16251c8dfe83) (k 8 18 0xcaa0cd4819b68f9ff151472511f8a94aa691727cb726b2f839134bd6b54dae4d445295b6858db3fd134bc4e54d3f66a52a3a4be4a8ad4c295b6ac90b899624b0fd6d497a066aaea3a86a2b2712f4fcff9a9fa86a4a8aa8e4659420741baa9a5360e7fc56d229483cd44be6a5292f92c8ebea126a24a8ad4d2f4750b5084b49c92a3b913284fdb68990e65d28a525e51c8c97a470721a8e90341ca59aa2adb35d0ba08db42c53db68994723be88994f8bc8c91c1c91b5c4352991aff0342ee61b683c550b19565296d229483cd44950b6dab243c8ebe9712f8390d819fe42e4a1ed4a5f489a862a11f6d92f4ce0e16e50cbd1f81c543ea7a869faa51ae2760e50d9d4e6073542e82141819ae9392f839ff15b49350fd42d4a9ad06beab)))))
(br 84
(br 135
(k 7 12 0x3f5392c464a8224644bfd296565a851293feca4e9d4ceb0a272652247d96a9436c40c1edebe95a05d645430735e5248d3f295ff3517ea58ab3fc97a5a7f985956d883a857d4b5464b5632512e48cb17f8f70d)
(br 150 (k 6 10 0xab2867ebf12e39c7c26a97284ab89b5c4cdae8590b5fa3ea5946db13f6ba4e9785b4bd275383f8b6489753d36d6e51c0cbd922ab9231b658cfcfe48cb12fd162fca12ad46ff) (br 145 (k 7 14 0xdb21abf2c425ca52151e94a1a378d7559354357f410ba95a973fcab2fe6a4d5a55069a2af0742cff928d2a15354963a17e53a3f0742dfa65051a366b16f671f51f8391744dae2de06496164954d435297fb241fe5b58cc91ff4d1ae8ba067fce4ad9aa3a0ab83cd5fa858a392a2aa1) (br 160 (k 6 13 0xa6aea50c544e53a47a1b35214a51ae4d60e529946ba0e6f20e5ba0c8e9078aa16b29076d8ca4366a52a5c26b2f5ba4e12f8b27ca147e0e49d1f41dae85aacb3a3e4791d85a1abf) (br 100 (br 185 (k 5 8 0x10b1fb134f46bb6cff20e7fa1abf097a5e0e8b86f1fdae5f9ff4b) (br 190 (k 4 7 0x13d13d4d51783a06455ff4b) (br 195 (k 5 9 0x267253f54d4351d24e99cf42751b83a2e6ba26819ff4b) (k 7 19 0x42c5853392abaa8a9a9ab6cbf1fb13052d5d2e3fa673d0a58ba2623a97c9535839178193d7fd2cc6a66369fbcd12745e6a868ff4be4a8e8aba5d271fd339e8db49d1311d6652f5e64a9ac1c8bc0cffa5f0c6067a456a245d039aee46d97e3f62640c4752f92a6b073fe97af0a599a062370745d1335d033fe97a512e368fe8188dc1c51c0cffa5e6c52e4aaea1a45d5d7e9179a8854962b91)))) (k 5 9 0x1fe6520e859fe2530745cff42efabf454495153fd0b5f8eaa1))))))
(k 7 13 0x559928c935296470719247a3291c5c43ccac88d7969924cd4b12e5bc3c8ba1ed72462c61e565922fa651359d21683079a8a13246d963b51ae32c34ea1b661174895284b94f0f156bf45c2fd0f2b93f43d02214752953a55c1c83a7e4794e55a5a1366892250a5ca541e1edb51bf4ff)))))
(br 126
(br 82
(br 133 (k 7 12 0x524599b6146c74fcdb4b9072d04baecaf2b5466d8a958c3c8d89f0d6ceaf28faa65230acc8975ce929328d1363896a8c8357cad9be42a4d1347afc2caa69f8da6d9666152521e6527a899f552c918e6da569fc8c9392e44d1f0fa9ecfc50e15235ed8ea99132fd0f47e564fd1f23ccf5995aab) (k 8 16 0x13516786a929ad04b10bf86ace22963172269f18b2cc63a86822cc4ea529f09733d526cd7d922f28faa4c75f92b22651b1e1e10259cd4a08b39ab1c9aae2a8a832b26a94a731791c1c8f11b4b59e46d5b63841992559627d0ab918e641a26518c749a3c25d5e5191b63c343255e6392e418af31d7e2fd636718e4ba861e504c913b4e6478b1625b8c75fd9d7912363a9648a84b38384994699c3d4b2f2479136395ebf19518f355d6822295b283713d8a15a563230bf042a9276822fcb322b262edb2e6568a1a77411155327d924094b4ed394b94b4ad7e24e92d2c4fcac47b1650cec9da9a92a6b43878c5b2449906a15e5672ce0e26adb33d5925a64ae35353450cec5097f2717f178993b45e3edf))
(br 78 (k 8 19 0x40a1aa1324b112dd6ab29caa2a4949544ba86868cb4c9a68a09749198996d36aa1b68ba0458aa63a43468a1b4d10da6d54aac774a2474d45d41da844962a92528ba56a8a73853472a851928e92332448d27a0a7a5c65a5d23e91a5b4d123689937d117a59234cd176dc76aa65107436462bcb12dca38797d23aa0a7aa966549435424b4d1649d48392b43436d5286a868256ca0a0e9dc6d391129fa0f2b47c32adb2c55251903298793d156db11746d296d91b9ea5c7b53592256df35c25d4d4ed296d9630f52d1f96d14096bf8ee51c8d4b20c579865194ec98b9176b825c89bf89b4af2a25cee51b6d278791720c618c98ba528ea5cab43dbe2b22ae97270adaae971d050df6832b2faa5c5d2924e6da5630c9f8b94b8ea52c91166d98e31ebe2dcc7a78a357c8c939ae55ade63a8a948a8a847d95c3e0f35) (br 86 (k 7 16 0xc8d75595448ea850d32a8ea1b2d13b16eacd04c94b48a4b72a1630b41e3b455f45f44542d1d4b5294368a550bf8e895afefa216b243a7a899942852d51a7a439627528227c815c494d7489aa549434d13a9454a50d2a85fa2717434d132dd4649429497e6992b91a5a4ae16868a32fcb157d5942e1f25226434ab2cd4556da6a98bf34d3b44d274acab43dbe1cc4f967292565fa5287d1459aae0f35) (br 58 (k 7 17 0x13c6b5cd3d36d669728c911a44b922b710d698d24d4314354241ac443ca134d0d588a15ba148690a6195ed910b47c839688133cb720e4636d132de1e5888920ca142aa44298e236850a57d548cad10868e640a5c832268b26da1548a294b94a3640aa50ac9) (br 54 (k 7 14 0x1414b419f414346a96ac4910df2055658a84550d64f942698aac91a607936d57655d55236c79489a2142a924cd322d92439b2651462170f4b552489b22852d58c9448e821ac81968ab27c4fa25422a44faac6dc34a0a3aa2a4b1b589b22a5a21458d9023592651722a9174875659285) (br 50 (k 7 15 0x13e40aac918f620e6ba17134f4679ae839bedb55aa412e91c4c6b5090ebb041db6ab54a4436cbf578815d846e266daacbb156348de8d93ebf548204891655243975228510ad956443d13564db55976438a942b444d444d9e3dd949a86b2554976699b22ec35d0745db65fa26a95650ac9) (br 66 (k 8 16 0x9f4348b08dccc6350d2357aa651b6c4a55323d1b4591b4d53e2ac55b7c9aa8db6146db86ac46d93e8685d509029110d49d7e5197655b6416257c3cf20e647a1a42d238d9e57e0ba588f28913544e444d523c89055611e8d9e447a1a8dafc83a0d230d749d8946e1e9d88944cbf5b9654d4faaba090f2fc5fa47412bb551642a19f0f47d0b16d231bc830b735aac4186b55e2481968839aeb71123faac9f0f28150aa41625156e790f4515a61e43e5a46d0b5f89f46da64b92d48b446d8b70d6536bb2951444d9e91a3cab282ada9a9191d5354183c6c1e49a8154ab2c9) (k 7 14 0x790552d21e1e64658c45a0a5aa90f22521e41cdf43d56435a634f6a128ab37cd3aeac431e0e6b9be878c78b839b1c9128db618eb72ad524b855c4c8728d02a102dc692052e50aa46ac913527d0b4749a93e8edd49ad95426c955063ed5994e5299aa8562649544d4f296a1a27a5d9468121e91cd50d508b14890d6c885c8c8590baac3ca14b5520a11aa7a22aa59325))))))))
(br 86
(br 146 (k 8 15 0x2fcd349d2b23e95ca5194b52f4d42a73f4acab9697e152a31425f946bb2ae462cc5fabca354cbb8c8b347d2369d9761c672dd2769bfc9797e4bdfe14296aa45493eff519621a2cf5d9b219ead9132b50d1b6f9a70f1a6949fe9f8d31f4c906546cff548a921cdf40a86568f8af57d3e34c9790ec90a4978f464c7da2146d33256634d530d62e96243a5ed18c92f48db30715259c8721f4347da227caf49d1f5992f0b) (br 142 (br 154 (k 5 9 0x2fc6796e938973262e97c0cd319f231be284974e8bf34d2fa284fa8d5707) (k 8 19 0xa92cc812471b4a4d143481a2e5a54148d2db38a6b26f2192969572f2fcb18f92945d0b2c494e45422d65dc0d2920e8112381a0e8b1029f2a6ea28269c0d17868b3aeb1b4374a2fcb16452f1234b6ba4095375caa1458821e9658c7c27eb5a5240da4b4cb5924b54255a972f8197e0976f96ec9504bf8d89f99e59b249e9be67c64bf8b84b966df56da645c96d9c5359ea150d1f2ce161524fafcab27ad30b34fd919eaeaaec660f45)) (br 154 (k 7 18 0x5354391853626a912b9793ed92bd9f0f14b2fcd38ba5295a4e19f2b50e1edf19e529232b33f33cb32954d5094dd2887d5d4dbe92f50e82ff246a59296fa4e69c0c14b93cbcb128c97962652869da566f46450e5e58c3c8693e9da56bf2adfe43da634ca1c3dbe13a948fe879b2df2acd38993f53c4b94e57a472f2dc5395e53e5f2781cb507) (br 158 (k 5 12 0xff1fe69c348190b4ac5bafb0396d142ae067f82fd5e51976ff46c5f942369231340e1a6ca9507) (br 162 (k 7 16 0x57cad1f11b59d1747d5309787a3f439791f061649766797e59c5c4f986a0ab65fc3e56df34c28cab43cb12fd4b959a62fe2e34e3eff08fb24ab97a662ae962ad4b959a7031fea190d4a67669a665053b34e564ed33524586832b87851aa6a94acb3858b3cfd4f21658c7c23ec9b395622c64d9d2e53cbc1744f2ae5e58ade072d4e507) (k 8 16 0x28385525a52469d8652c6824ed414a54220650cbd294cc3fca197e96eb4d2a2a68a6a66a8a52a1baeb43fd298f942585718690d346ead285fa5f1f2847faa76720668dd72a2f6bac0ca910bbab469b2d25e99a92a8850d05494286999e6fc344ec0ca90ff59a52204aeca60648cff52d3310f97d261b75969d409465308aa18561544552174a06d6442530b4a42d0412b3692242d05bf595470a142878611b5462fd91674b142b7c40c8b27cd16fa5c9121a2060659aec3fe5ea59465fabcd91b2216c4afb614e54112b2258e965a253031292ad0b6f95ed1ba8b340c6f95ed114237caa37cda42c369aa5))))))
(br 105
(k 0 0 0x0)
(br 82
(br 134 (br 129 (k 7 13 0xb797a7e8f89eabcbb1229eb1d43415552714958d4b14ed496eab10a4cb12a197851cbcdfa99892859d2165249d3f6c66b2d057936979793e53aae25a8da566d28c6793ea929cab6f8d14ad298fa4ec925628d9e53868a572f5baae4d8af8f92f2c58e4bd853464f23) (k 8 17 0x12324c4bcb1918e649aa454a5c26d52a312f918731956249d46af0b759cbf33cb124e1e4594b296834ac1e592509574314955e5e5fa9658c8c91acd5e43c57b24ab4e841abcb30d654b2467afcab24d465855121f3b58d5b54c40ae74b25eadc8d76093cbe86b192651c3d2d16250c8c9792d9eaac4be46bf63bfc2dcbb27c9326d5213ea94b947130a1abcb35082d85d36a8a45cd151aa4a713a3c89e51abd9228d2f52ca5c7d1b5585a55b97d0d1b52c50d76a5956a312f33d525dc4e1e15c2ed1f8bcad1b57ca724cab5fb7c48e5e25ec918d430f6a1a3658c8e2e10b2352c9710a4bb02a5cce1e7f8792856617e50dbc1e61e9697e559cc4bd7f152aeada8691a368ba5d8e11764abcab25c8351867a3ea9aee9792e87a36ab23e4994ebf146af2cdbedb)) (br 164 (k 0 0 0x0) (br 150 (k 7 15 0x548a96d98e1b2656747d9abfd2b17e67a3e324bf6fc4c52d395063e9f9be50d6747d4f73591134a6a979d4f65e0c7a7cbcdf4fc4d6766b030664af50906649524bc7b55d0c6dceca9943afcadfe31d2b91897a72a2b6d4337c9fa466dbfd2b8782c34d63a8b67344ab24f5317e9eac2a2cae1725) (k 8 17 0x4d450b02652675509f28cbb37cc7345355fa323fc8f19592509342c6aa2ad1944935389352a5b9328c926a743249a18e591693275a58b44a1232649424da6838962689434dda8c718f3534426962a937c91a3264b9a9d2838d329b4ce9928cb02535395091931cbf268ff2eaacc64972ead8b3a5055938aac44e82bf3254d20683aa2d0b234b9a8af44cdf40da2504dca726534447afc269a2c924e81d55533d17b4cca35492f36cff63ad2aa8a6afb0345d133fe46509be7d10b9194b4e4df42e1e4d4d9649552ab0f4649aa845875a456b2c918eb88c9548853fe6a689743275a085aa992a9344ba3d19236d2f21f4b1e9352850a8a9f44d6968790f42c85b1cd98c953509b69a41c6cb245367e31cff2ee6b1913583d2e7b25))))
(br 138 (br 100 (k 8 19 0x11e36a8a3faa4df2ec1dcdb07b1a986d127cf2104da1fe81a0eaf15661a1adf30855541cea5a268d552348a922d422ac869a29aabc23cba1aaa4bb328a92ad34548a9ce94d2094d34ec42a9a2328154821ec8f3289aa937cbb2e82eaa45488232abcbb1446b890c4b7c35285565b85d194795d9241a2611446957828abc6a5496e558a932942850832ec8a248450f4f23a8aa2dc579525d96e6b20c8f2690d08f28d5e53956db1716245d15482a90f66d1a881abcdf2ecca99) (k 8 14 0x6dabca909cac5fe22eb1819b63fd1340d561b6835490336cab3cc8c2baff40d62619b60da6518e7d0c267512328d21947f42aa55741053d8e4595259ac5fe689b65f53b2a46fa4ed155cb49aa56818f215e3cbfd1337d03688b340c7fa2681b448955c64206af44e465d8184fa328d3415546da266bc8d2d54a5c246c74ad0345efa8e82a9ac979a969868a0cd57d1355750d63916369525dce8c722d031798ca9696cd55d2aab6b42bcaa46fc369a1ff3545c2c5599ab1c8b2068b9162c4691d493639b489a7aa99c85baa50aa1)) (br 156 (k 0 0 0x0) (br 142 (k 7 14 0x2851925c8325a4c943914f4b114b68a92548d15242aca1224baa96d9629e99448d07a5a7a05d54995b6450af4096e3e8ca5092f28ca76c962324a155d33548a0c0d1737e1a85123aaa32215427512f35d0746d0b55854a1a851415e70ada8ca86d35420ca850ca42d35934520e50d2f41d274293f2cd074bd2b49dbe8b9274bc64c1c97a4edf45d3335) (k 8 15 0x213a8751ae24c4a469f92e5d0ca2eb0a9ea641d6462645d4b96761021d5e6196265248b11a8ba1b25892e654c91450992550ff4fd4391a7a9d90f94a674d14225355a6a5a256a1196462eca92bd061ec5d558b72acd94b9550a350d374a8522e43c4ed17b09a2c92867e132753686fa072f4f497a1f2d47c97a7b5954d174ed2e59850a1f2f21e81ccd3b3fe9b4519255d2745d0f4b957103abec495ae699177504b1abe7481e4c7f9b689a2e81dfc325af6b14b7fd0e46504509564ba14a0aa2b9a7a999f8971feab28566246ff18526ca350c3c1949b87b269b35)))))))))
  · exact (br 114
(k 0 0 0x0)
(br 107
(br 106
(br 129 (br 90 (k 8 17 0x28a9cc5c408b258cd49ac8d291a2488f2b892342d021ac970d6a326c912fab19a891a6f3545d418a9f499282a2889d571a2464bce545506fa505291a294d56da2642914456502589f44fe26aca96712964d96e419a89bcd49cac29ab3b235062a9d2469ba8aa0845d0b99ab291a3e94d56da41d3749c48da3395044cd378ba36a0d16fa0d15190355c6929b2a265062a8d2822c66abd03592d531a2cf5a45d1e69609f23cfa2ca0529252d12654624eced2432afa5bcd529515631d) (k 8 17 0x252c354c94a2a8dd1d3523e99a5293c2c479324883d8ce47aed2e4e847aecb3176258b68da0d8e5a57f2cccfa582168324d5ebd2c4b330cb74a836906b125459906992754631cc32bc5d99e61a454b10d0c576688eab1254b73cc8c246a09bec333d464f95e2469d264875d97a89a348b0da3e8bb25d3a2ce91a825bd34a0c745151d455556059d68945454da9d3c8b326c5da0c9740858aecb7428b12dcc30da2c9e5122143d1b47d0da409e46f18665162834c8a29454553abb37caf468af2357b19)) (br 133 (k 8 17 0x5a4275761dc4d5a95e4bc55a32bb16afd26ea1c757a2f51749058a1e8c95646a26bd5d99e44c58a26bd5ad4c091a4b22468cabd57a54df09bc7d572f562c196a5b4fdaca2617e5aa8b375542fe9aa2c642fe9b234769217e5ad245fa4c5896a5faf6ce1ff232bc57afd0f2f6bac70555334ea3a7e923491231f59444e4659af5761ec5a45897f55aec8ccf2cd5e2bc4a90248afc4994e5351d4ec650f638896f8bec7caf215254742aab3a4a3a3da8efd5ab442f51f4489b1dc5d98ebf4dc5ea5f19599374650f2bd9f17) (br 137 (k 8 19 0x12a11944a2c690fa912557aab2641b449a447955ac42f556a714e4aacc11242aac55a348f153a0afa1e9a246a457a4982443d215194cd7aab1e56e59847a86af96e9322e1dd7a91588932048522c8d2cd32bb10f26629a892558eab5751522a8d5e8ab26b19236922ac8d43d158faae9d0bf6391a2fc8da491742aaea30bd51e4e8da3e17b41978a32ecbd5f89d469350a75ed055747e1efd08597a2e9a8a32ecb72c57e4d50787b7c52d378b8852f68248ca4c7c85aaa5249c4e95661966bd1a24593e5597a859a94104d5ecd62ab5) (br 145 (k 8 14 0xd133c63d5d6393abd1122f48d57e051f0b12649d2355ea330c68a3e2751f6389fa6a86aba92ac57abb0b130cbf5ead42555e1814dc549d8d98e2c4af47c7923ebf5d8c76188d2d42d50f20d352dd3aae91a86abd47170b11e4bf2551f24d665e94e2144c93a58c7c274371ac5d97962bd5d81dcbfa4926c7518494b15eaecb328d6aff0bd34425e6aaeb1d568b91f13a4aabd6661823499a5a4e4bacc850d623ec7588f2ab30d6b07) (k 8 19 0x12509d2c57a57a3f0f45c7e92f54d1f21d6a63828d6a4c91a5f92aaf2f4be8965bc7e2e2ecbd274a317eb57facc8f8b583946ab0bf8b85eccd5747ccf87887aad192fc3bad4df83b0c0b3a5abcbd8ba0e17b1741cff292ab95e5ea1a8fa9f411ff9111fa0e1c92df48b96e679ff7313f515294ce2e6f9ff695f863d048f95e42b7d562151f0bf5790a5ec5d579b86396a2c49d5daf4a1abd1f55c33d5eaba8c97a2ec3878bd4951f504344c7595be87cbe331b)))))
(br 126
(br 141 (br 146 (k 4 5 0x42c4b99f374a4ad99eb2a530f) (br 90 (k 7 19 0x12f50d3f5d5475f42d37563692a9a7e4fd53b6d049792f1673fa0a868fd94a0a8e17383aeead92eabaa69fd050f99a6e8fd844a897a82b2d6d852828fa8e9bb3d3fa4d64a0d44192b34fccf8ba0f1d27e2be2f29149a09a29f8751754234d4125d5f3d) (k 8 14 0x97af5573648bcdca0a3a9e9a2d343d291526c8d9648ba274c9344aa114da13aaf55d1f364ca43cd32dcea2a54952d1f282a6a84d94a9492933726f3f25e869a26ca933347d0b4521ea5992524d913a6ca852a5e8a2aa32f45d1d1b250d248ba5e8fcfd2742e1464952524a926436ceaa13652a5b465434559424cda62dc8f579416ca557b7508d328c91f4aa1434152d0f34cea43cc934c94a82a8a3a8fa4e651557a05fd0591549415e942b48bda59932f1932734d0b65))) (br 133 (br 103 (k 5 9 0x30cb315255aec970ab29da24f9668bad4419666dabcd9) (br 89 (k 8 17 0x4392a6dd5c2ee3e4f95f4322e68ab2409926dcbc345734f49b2fd6a2d47d9289d31ceaa28c74a9ec2bcbf5a9124e92a6c942648d32bcbb3d8fc2fc68a7a4d97e7b5a8ea234bd92a8a490f62ec979787b1e4874be3e5f94ca91275648124e92ae85dcdcc72762e25b1fa99b6991573f95e9797e34d578f868a7a5fad57527b5517e9ea5545b48689369e97eb52d25e8db650af2fd6a3ed55451266da5525de8a9ab2b5595255174222ea9ad46d2f45ea570a255655169a67) (k 8 15 0x4eaf4af13ac716b1736c4a9525093a1b2955f81959dadd9585214955e8a1344bd5da245a97e49d3d5dc5096a5dd4d7114e3d9a65dd9d5d6158e2975312b4912b5d19297e157a0c32ee8a63aa72544d1d18e6197e57d6ca7e15b64f8a3b0c7b50d132ecd316a2557b495c42557a5a9775357489a3adbb4a5c36cd154d7a344fa2f4a9364949b28fe5494a3b854a8c736cd1aa85ed4cdb3450a5c55d54cd947e8b4d))) (br 137 (k 8 17 0xd2d568e9bcfcdb2925ec3483a7f350ada7f35af8adcd6d63659e307072cd5533d3f65c43d5f504c952e0e214d967a7eadcd6a614b9f99f41a3c9c4ff6a4fd0db2969ba867c9c2ad9e99a870f2ab3716550672b8cfe6a31d750c0d4d3387a7e9bcd69b2d47c869356496b2a686a14752f66a5a16569a54d6750f02c8867d254d50ee2b2cd42f66a3add44e8ca479352dd5663ad65a4d42eccf3b93932912838ab275a35313554d562f4a95d84aa75b76f1832eca79a85dcd57a3a9354a96ac7064af569a6aaea4c361e43d635c4db4fc8392a5e9075ab1c5c66a5a935cca742a499b2a6a64c368216a0ed0abb5ac878bbb7aae6f2f15b63aa6555354f5735a55f2a74131d6a2866e1773731d7e364852f4b547d920bb5066e8698eb341da717) (k 8 18 0x56e822f697174b43262e96c7c53454d7ba6cce1e2ce2e67894a4e55d04c943ca08bd3461f3383b0c8529a8b94d56c284bf59c5e66679bebb1432cd334944d686a597f1d47e0e0a12f696297374e63e64d775acbba1a66b32f64dad6b1a6651697078b859cbf5e9925aca54145e1ed327e598af2ecc75f99e33d9213f9aaae9733d5b2b6514519765bd4e9ea5a67290284955a48db9d34cfa49674fe66b1867a7f49a5886a66a9a144297e55654755d495adcbc1635eca5339f99e33e6b250a0a8b29ada6717878bf2965fa5f1d1565fca5250b7a4aad99f5358d4b979259a8b72ae24c635ecfd2f94c3e0edb))))
(br 94
(br 91
(k 8 16 0x612252a2ac7b43d0c41c894aab29ed4cb58b62bc2d52a9797f0f3fd572321e1418babb154351d1158b9534660f3d699171b0d987a0e23ab58d86b57a6c2e73346e5e4be2e45e7a48d694fc50e465125e8987aec45a1e29c6b5a88b6c9474a50745d236992611991899d35133559455cfc4cd566991b50c544fd439aaca9ea2ab55dc4cb383aa848a84d9760eb59e88b27e8aaeca0c6e2634c9322c9b274892bd2b03156928a1244870c2951ac8b2ada64eacc4d45f45525558554954217e21557412850f4b552286064d92a535392ac85454752553a43d1740d5edb)
(br 131
(br 66 (k 6 10 0x36d474bcff5655d15634d5d276a634cdb7fcd454cff9ad349197e2c5a655a5e6dc742acff699b24cd3f8d9b725) (br 51 (k 7 19 0x12949d2f32497a4eafa969ca548ba325995661abea0a5293a5eb50db464ab30e729e9172ae667fa4e97c544e5294bd6b6d24e9791949d2f9ed9493a7291d744be2a91d34498558d57b52c1790e2d974a5ce491d35a6274af598aba9b3325f4326649c8d861931748cc38192352d036dcd46c96a36d1f48d294bec2246b54d492455232569b1d1574cd394be4634e96475238d87f22c972cdb725) (br 46 (k 7 13 0x274d92a44a5274cd2fbab2ab5266979ff151294cd2f5adb449d2a8a9535d12f4cd473fe2a549b2c28cb4d15643d234cd866d8b5818558bc8716da65054b675520ca8ca74a933ab5e28abb0d33142a096a58b4d0310ea90b63db1eea2ac655f49d2a69b3516248d3330d6a24cd3549b325) (br 41 (k 6 12 0x48c6f3248136c4b98e6992f579ac2bcd62f15c6d9fc57a4c92c7c619a69185aa470334cd92be8e2b8fe0ae8736c7fcb87f274d92bd268f) (k 8 18 0x11f1526a6495e3d93d4bd3322aca4d4af274ca4550f4d52b4d12f4789d13f4e8b6c72bc56cdb3b9414657da995b93a3e6a34d0314340e6ab52beca23edaae8af1ec954569a4654b9ece424693cd4ff535474f5a648d8659a964fe366da6725087699262742d5624ea1f1b6186b2c493558499b49124a8aaa44558e9d6d929465174bc59d6a328ea50c755d4e54d13d8ea4e97c54509665598e4e95f3516661a366dc94f63515e3669ab093d43e7236e4a31cd32bcd64d5251af7e2b889c8c9f36cfe31cd32bd26475258f82ac6ab523a9525e93d955d23a97c544aa2b4d15e34ca92bd03a6cd42bcd340e6aae857cd69a9ece452da6618a9aa5b725478fc1569d3662a3294152469a265994781a673d2c29cc556a162b50b15add45594258966d32bc4887b4e95f4d9a847b4c91ad497abd333664a49)))))
(br 71
(br 146 (k 7 12 0x91abcc7464bb042aec8130e462a4c7246af6da3669c3c48da646d766dbfd2718e579b21b35d59d5310249d357736cf62fabbd7585535710b1ada9b53176db4b852da65dd74c725263976db1a65dd4e470b) (br 156 (k 6 14 0x54d2305da15b6b5a46505192fe6a17f3559495a68bf8a9379ec4c10646a5abb91bfd1742c9fa324fd0314391a97178a86dc569aaea1f1b) (br 73 (k 0 0 0x0) (k 8 19 0x36c5d94dadc8c358a6a322b90e42cd43914d2166a8a9bc8163c44ac28cc8d7627ed9116b51414df1e91aec4d5235d9b24a96b0f5582a65a509125fa468cb1d0f0a14898e4661ebb6dc4c36d86a9a27171766dbfc4f5494b91291a9b0b0a7d05434fe4653d67979175ad234be6e1b7411363205da5c75ba8d41fe975a9244a881a9297145d55a895ca97425eea25d75c2aca6d1753aa248b9b6979ff152329bcfe7a15e6ca54a1a7a48d6b4be6f15a684ba2a9fad4db2acc92fc50616d34bc549473597616b4150e1651d2759d3f81c8c5aa2f378ea1e29aa091a8509d1a8ab2e90a950c997a4f651b68bc561b1b))))
(br 141 (br 51 (k 6 16 0x27e176558d4951f62a0fb15a6abb5122a4b9121d22c7543c6dc3450d4b4e53791a9a9fa2b250c32ed1d34ca148e2e8fa4a50d2912e59cf54d166a6a4725858af2edb64961e7b) (br 46 (k 6 9 0x95176559a66cc54378fe5fb2a9f85fc5d2f2ad238aad453616619b7252ce3a8d92ee4a2da4ad061a85) (br 41 (k 6 10 0xd64bcae5d8fe8fc547523a8aad4859b72512e5db0a5aaca12e1d3448912e5f9563a8d45a9f62a455755961a3fd0f36e4a85) (br 36 (k 6 13 0x9d2862e899b7151941bcc99e858c5d138aad4326166dc9444aea2ac9d1a8fa224a8ac2651f5855263a4bedaae9375b5851363ec569a0eea9d34a6c54c8dd61a2fcb136e4a85) (k 8 17 0x45422f2336cc98a8ea212d4a5afa45d0b9ba322969ba831736cab4bc97ab7238aa9aaece491923326166dc94344ceb2289a892a545193e899a5f518eaba11b15a68b5465164756d6d4ea878579a76919436f0ab2d048d8695d0b12fe470f176ff152db92a14284af2ac89246ea2d49d3652a04b36cc9506eb3d4fecaae91748cb09434127e9eec48b9439d13a55e262a2ad758686da2655c5465a694b5f48ba17374645062e6d95697a471522a32a1f4d57672102259930b36e4a535410ababca92ecb5a8c54a893b1d1d421cbf25e1e7f9762a5b725428d43a8355a8d94aaba2561a1566da46358a8879a66ca569a52d374648ba266dc554d576721930b36e4a505655d42ecb5a88db3ac5436d2fa88eb1d0952fcb1879fe6dc950a3f))))) (k 6 14 0x25ea7b64a92eea62ecd92a61b2304fe472f59cb15dbfc48dfed31768ca1e4b95edb49d1d17e4a8a6ac495a98bb689b70b)))))
(br 134
(k 8 17 0xc9364a98dd145511b36d03a28aa9928c23cd1b0b1246ca9364b130d32750b1246366c91b54c5555152649a21322eaa4a72bcbb344c9328ea46d03a2a2adf176698a934dfeb2aae579b62a4db2be3e8d9bf250df498df8f8b7818da206df1471b23c1763643cdf55916b72462fd6636a6446e1e7fc95522cc9ea931323c5354564c6c81b7c6197e579bf256c88f1c45495e9911b5495eb758a5420669d15651a65d916a98d90f3fcd31a68daa64a0cf55aa5032ed326f9362c5a26c88797e81aa4af34c9714434d7eb14aa1454aae579b22bcd92ed462ccc32ed454c83fe5a8faecaf3650a3248b92f45e1f4522f851233253d81a3f151766ca1636364a91527f9b6ab40c91a2ac95b8ab45d413250f0a764c4c4a59296c0dbe9d)
(br 90
(br 146 (k 6 13 0x28e5bb4cc31a28ea6a63c8d3f04cccd665592d47c8131cd14d5655d85dd4cd14d5a6ff246a5a6f1b25a2472d6898e9ac3c0f767ad9679189ed4d6642896a15a30b) (br 150 (k 7 16 0x27eabc4d1951d372072347c9a916a0c3ca498e81c2cff1869ba86505434fe269994351d4f91aae0ab68c8ccf30cd350c8b879fea30d131c9b98f355ac6f2145d98e8f89a9610b13998ab11e42b44b3099585765585b2ae26c791a3e18f232148f7f89185fc8cb3a4b1c26692a9214d185cbc949562ada24593e48d154dd4381855c8ca922ccf879feb7) (br 142 (k 8 18 0xf71754cbb34cc32ad2318e688455464793242b721c49921756ceabca08ba932819eb6467ab69fd2494d962e50c24861c5451986cf2e96753cf64c8b3265a73d4fc8513fa09a7270a7a8eb6dd583a0ace9fc8e071b05867ab3d0d3749d1f46e2a67a46b715347d298b96e1bc7b18e45a7c47cf64dadc5166a8fa4e94b3e064fd1f4a56750d4727ccf54d66558584999ea5293c0d1747c50a926ca3f43618a4d053f0b5c5cab54d4759d3fa599254cd934b49a0cf4a0ca636206a495263d04a5d0c5598f3591c1c2ce660c340d2c5d1bcb73263652d6f4fe0f2f) (br 158 (k 7 16 0x31ee6aba7ea11074ccb74bca2d0e2e59ac2d91398b89cc5da6af05bd1d5f55e6e8ca67030af175c0a8294a925d83845c9d31d3f49e0649d4257c1d7520e67add3241cb720e5ba64ffab89ba9313146a996e839ff3397cd50b) (k 8 18 0x48d5fbe9191598bdf4fb391394fd61b6d4431d5341149284ba9c59d838a155d039c95720e5bc0ca12a67f956852ae50a07390a9a7263a53032be0e41c4a60f0343eae2c4d9a190f45cff979b6db351032fac49f672a08a4863c0c852860e5b53334eae979f66a5d0acdb59514b8b9ff7d9c93932abed86a2a086c95f2f55caba7eb70e30721e41cb750aae8195f390752085bc0cd92bc9ab68ca999aa7458471126829c8b3ce551b6a0615339544a0aa293c1efa8d282b8adac6899132b716f570a32dd4230eae8195e40cafd6ce440e724299d2656b55f7b6d9a93941c20657c1d3226657a06516167335be97d46d54a19073fd3a87a5e94afa4d52f103ceac29d63423f17505354edf62a4cc9cdb5035f51b45)))))
(br 146 (k 3 4 0x11b1fe8f9b323) (br 150 (k 5 7 0x6fc0d2342d2f226688c740cff518db5b868c4d033fdbf15) (br 154 (k 7 17 0x1326d90b0737c64c5c168da40c506eaaccf4ba1be5ba0ea11423d326ba474e21be83a84819b2c9a68a19c8549625b976a148c5da5c5b9beab0b752e064660e919ff4d0ab519be838a15b9a2710a5c0cff8c8a32de4629f7d56683394e88edd49d3a8a93442ad46839be6896e9d3e94d156579625d9a29d42c5529) (br 138 (k 8 18 0x49cff48c549b22dca9649422aaa92845124481b64ba3246d9a25d1ed34285811569fb65032eac29ca9b3d07a3085a324512843d184ba324a9c48c9284792a69a2a6c237caf184e31d0d18c8c730ca72bc2be36bb4b9564e481a2e8116661a54a6d75422dd520a9819425d2bc574db5596e23d5236c511a55f4d64a742a4d92e89ab285d8e8a13251d5842ae36839bed12366fac371192952a53a650a12e8c92869aae8a119250975611c63a37ca923291b1ca5952c31568195e54b253a6d1899e9758e93db08e209238e25614e9d42cd4234cab285626c8b1688c737c2858eab29ca911e6faec55add3a7d0db40e9a368b73e92336d038e8b736ca71132dd92a92acb1152bb23264b453a850aeaed42548af29c47aa59230ca915247ac4d929a38b252a8d) (k 6 12 0x549630737cb704d4c86ce144da6ac345152389a2b086f91e4caa4bb5c4d1aa99491942751525596e47c91c0d0b37e9a30234b24a9b08e29515236d6e588b12a57685))))))))))
(br 95
(br 109
(br 94
(br 91 (k 5 11 0x4d51512f0747d0f12a44a4a24a84157151553521469a094296aa443d564b94ed9) (br 126 (k 7 14 0x23cb314b2f11e558a525e1b0f21a598b347c5c47a370b23659d7946cab06b91a268f286fe1630f26b172581acf629995792acc22372546aa44891a4294e55b64225424d90d589235a4b38b8b183b4c9a847cd51222a4a588aa0c2549945491e89528b78f64bc345923d2a25c734e43124a3d14ca912542c7) (br 131 (k 6 10 0x24aa11562864a52a6a34d1348c8d478c92350a4d61ea923e1a73d12d69479234fccec709125d66d9) (k 8 19 0x12291892af0b1254a58990691a2ac72fe44d173fe7a46aa49f81a81a8ee6d1148d2451e2246110abcb12ac2351ea98a82ce9ad9166509ed611b25d4a90d2a54b1b12d2353d5486b638639a654c56373923e2246920444902529b436b1c8b18e7fa5c44897509664ab4c7fa361ae4669aa4d947c942a454c54952c4ab294970ca46c36364652d1dc42cca969848d3240d4ca46912a9126979291d1264a92f2526ca9699b285))))
(br 82 (br 126 (k 8 15 0x10d5851b11b97c2cb390e5dd2f0f1261cd61436931712d2ecb9b12a39cec610aa4c352d23d06599264a60e4a6161492865e95a5b0d58626df04f60ea1398a613955d42a4d050f8985dcad2946d2549886c4e5a06ad5ad2a14b646c71262ce9495686c3e665984292ec09770f22f3913e466f92323cc7858c745c428934bade5d8d449967a122e6393e36af0bf91b23133332cd5e035359cd1b234cf23c894950aa9) (k 8 17 0x3449515442aa447d524293f579766fc55350df2a676498df578552a64b3d0a0992aaa55be25485929a24953b9a93b2867a4f57619f1f215525d1338f90a6391b4fd5e6f83b99ea14664a23cdf12e8cc94c72a67a24b3d9a9b418493479250b3929fc796f90a4b922123479beaf215525541e48540953255d892abca19ea3431cab6f8aba5f615150b13357bfc9710ab886254aec4991ec737e4a5bcb5490c715e8f24497a681e55f4d1a8ba4549113d4b25d3224649c6d0a16663a3c9925c968f23091a859291712e43a1467276918a745cc797a642161e8dc95765b88b9068a9672b1662ce971f142a48a7a932f96a529aa2e4b6562832f555515252d8fc4c53c7344d6397966a3a2e5054b9e92692c6dbf0d)) (br 138 (k 7 15 0x132b0abc85494df244d315e69ac41dc8d9fe86b4c8f91e86a1562166b1435221a2851dd2e4c86891b1b4e525162df2655e47c932bd8e55446a3b1f1624cabc8554842aa5924f55d0c98dd3459b7c5391707495b295) (br 74 (k 7 14 0x4948518ebb966990892cc614c90aaf34c4d5254ad4264b7c214fe58932b712637d0a23d5e2648d055214324c8d24fac48698e55a9c83a2e1cd8e6fa4d422bca1065b3aaa47a9250a155218e36916311647123455aaa8691e59a65b2554ab23da2fd) (k 8 18 0x29ab0d145528a534b348d5e99236509a22bd234ca15550bb33e1e7f90f3fcd14b90f345a72512fa696642aaa92b7c2ba228d73ada92f4b67a4bd3d4b4df4ad17868a2b24d112d3495ea91071ec89a4965548a936a844b99ea6a470d32825d526ca8a5592d8699486956aa4fc2bd2d286470f37ca2a370b25f079291315f2334c297179aa5a97a4a56d4d9995b4fe5622f2b4752f4960e284c92a4b185d1411a834cc89a3d526c88f64d8427cb12a60ec2a7e44e5e4fe669189fa972342e4b1b1761dc872de1e2de366fa0eab15d4d6ce1aaf2478919dc91da5421be770d5922ca968d496a46cf54ca44694d48c44a9a91da48d509232348dd34cf5889168c350afd)))))
(br 111
(br 133 (k 7 14 0x4fcad254a53352512a42821d22891ed3f12689ac5aa2ad1b66835547675254ad1051586419476751d2712b69448bb2cea344d4a156949aaa344e7f2b28abe885948992ecb16a8b9bf54a56a7a4f48146d9a5a53f8ec5c194454954254892a3a9344d2a1737ea4d131faa32cf255288fae69321ea344daac7) (br 137 (br 139 (k 6 14 0x11a42cdc11e8fbf66eb2aaaa512a42ab447d5552b1d290d95ce6f352046688f47d5514b397e95a4ecad9ab545d8d5b4b0a2ccbbbb8a30f693296bb528932cd9b26d4b25ebb9f9374d52f26d2f0d) (k 7 19 0x1294ad355dc2548d26566418b3459464d85359b25d4b0d26a9511659b348689239bf4f6137869fa7b23612d52ab3374d4f6b30a72ed5b4a4f6a32b89b2cd1f3188b2848fa3296acc4363e53a6d6e1770d47ca143cbc959364b4a1979775f2529323caa8509b32f47d2d52d2786aba5490d50656948ad3f4d59ab0c68a2aaeaaa4acd19e8d1969379a95a29aaea2a9aacd2b345ab3b)) (br 141 (k 8 16 0x6c993174ac8eb1cd112a9283469a9522e68c54851a295c96f624ab334492292b345db22cd8e87b344294d4fca28520aafa46ace3a92ab44998e8789dcdd5f5062a5689fcee4aa50b3b44c72c91724cd131cd6125464b73b1324b9dc3d8d651576af27661a4c1e532d959895accc73463ed5049aad592ce7e52a9a13f8eaacd3af89726e8fd3515618b34fc5992e52a2a9fd068e2e66c8a5686933722a52cac8ac9c9ba4ebfcfe2e15e3f9568311564d06bb1576307b2ad6b58e6e2ad27a5acc324a91b4d53349a45702b5b0e5f0d) (k 8 19 0x4a9ab375053d49ed212aaf09b9ba829cc7ca159c5c3562f071a22ee556d2d51aacd0cd356ff158ba1e23ed5514c4a726a8d5668d6abad556c5d0f2a441daa87cd5873b294598a4accd11325893d194854d55a52c5d0f9daec2ce5e4553f22a9696eb3a391d4567656d2d12aa2da5156188acbcb34ed7669851a945694b5b45457a8a3551d3367658d47a48b76c9454d547276a3ef5af0cdb3e1466d6e822bca10f6510c6371aa9a9ad89a58a2945586fab691aa0aca9cb553533632b326a2b565194cd354fdb48fd336b6324b1334d58ab0c6a8ad3f458b5535255664e5618ab4e2e2828f9471fd46418a0ced1f52d66ab0b355dac1cee75f1ab5ad479b8d5a5c5c870cd3566e22a4aa84d9afa3e5953515e8fb5682c31422bd49285ab22b1f8b850d1ed6af8a12831f61b4e0e334fd4b55b27655a949dc1e1f2b))))
(br 127
(br 133 (k 7 13 0x14687849b4d1f251544b69a24664d9e4a851912ce4ab4b546a97a17aa3264d5b3b1c56c8f26e63acd2333e4a5054796863c968a495459793713731d235991f256acac52846ae3255a8d35e847e4a856688f5567ad115a26eb331c8fa464e56f97a6e99d3493a575d52d556a8ad4bca5265555165b49) (br 141 (k 8 17 0xa4d05394659aa50715853966a54266cd52ab4504bd8b9a295ad41855d6822951ab2d2465165a4dc485668cd68d3429acd2b4b14ad754533a6886a4a8b1176da45d5a465415a4bb0bece6cec711fa4af4d1a689dd16bad5266a2a3e34cbb27ac7b38d512351aae87af45eb1eba51cb1a9f5f4cd455cd0f4f657250a32ce32b99a6afa465356d49561514649a65dd9d850d3a697a66deda246891a4e99ab6cd5b4bd1a6a595ba0cf62e31c9eaf6bb15) (br 105 (br 165 (k 6 11 0x23e91c353511549e1a14191ad30da490d4557a48d5b4548ad34cf9ab544d62e5ea93393448b9159a8b391f355e9a307) (k 8 17 0x49d4f14dbfa9ea3aae83ccc9aa922590747dbbab93935a6e47d9751d1721aa4a6abb98e8b9ec9bc1e677b20e26e99dec2d60f6f53caba9f9b91a6c9ca4a22ed54e52599aec2928b9eef63557773092c3549a69278388b98ed52f4b51416ac35254b6476b20e09e33a1e639ecbba4ef63652d47c5726e93067ce4d541f165eccf47d668b11f27a1e3398b45d2741d166b91892a5a6b22ecf1ec8ba0e45e6f33b59255ac6aa4b235dd8c2f4d99a98e68935a485e9556acd54999d6c9a89aab4bd5ac5ed84b55b853646a2a3e93d24b1adeaba3e87a6693a2b0d157a2a2b172b621f19555334569b356a89aa2ed526abd454cd4b6722cc8f26eaa8556255d5cc9b8a98f27d2e6ed7b26e464dd575994567c34265aa5095242a7a354b127d5a594b15e96b3513e499622e8e23d8b55bb464b3b)) (br 145 (br 93 (k 6 9 0x1252346ca4aaa8a32154b0d11ecd1a28ba6ab511654a2e9a9b2ad1358ba9a2d4a35994d6896b13757a3e6ccbe1a21b1f3658ed5) (k 8 19 0x54ccd2b15224a2c9106b0e45766a5c36af62253b4acae939223548b95e66354990dc49244d6af12b6aa0ec72d443ccf21aa729f336aa821b30d52517468cf4cc5626e83d8c8bdac8bace59c679ddecaf1196aa0e97c9d0f358bb98d575ec4e54f6745d07a5833d4e5ba2e6b19e830d667acc41e5c2f54e4bd6f8b296aba2f4f41d1613786a6a8bccc25e6ae2c6b20e1a8ba9cf622d6b63867cd49d95e63c952d95a8c23d5e4ba5641d8e03b3db1635916a5c35170956aaeebd116c720f2b51a4c5496a2546caf42f46b4adb25998ed5294b551a6c525359989241e4e21a97b348b879222f52b4d54641d5e334bd63886a5a9aa572f2ddb2ab)) (br 149 (k 7 11 0x1250cf23e4a96b34ad25e67c3424a96ccd9a4896a0ae67a8e4b666cd2d5461ed0712d92a0e9cc9c86a82b499296ccd5e505194b58eb30b6a34ada2a6a23ca5276cf1292f73b9bacd2d928a90f61f91f5b28296acc5196619f06cf9c8c75a55b26e63ace5ebb) (k 8 19 0x10d524adc5c52a8a9292a9a97a1ec9b1adaa3553256abc86a925ea6a6899296a2c2dc992b52d9d899ad936972440f6458d69bb361aa4a6aa30cd86ae2a4a6a68aa4669aa96b1cb505554f51a8a48c9493a1f2f5361a0ad6ad366a2d4cd688b1966b4b55158b8505aa354cd9295a49d170d0cd2b49bb561ab32a46a99a5ab1c49dab491aa5a99ad11556ac5e6619ad516a469aa9923c54ab6b6bb045cbc9389f97916d586952266d52a62e11a5ab55a34b))))))
(br 105
(br 133 (k 8 17 0x27a969fa29b3726f1d49daa474fd1fa955942247b25c9ba7296c8c93479370899bd1caf2524a494af46b22b4b546ac9ebabd1023568e534574b5515559b9234e63e93b54fda4acc12e93a727ed241b69257d75aa24e8da4a956c893509521397ea7a9527aa6c944892a58946d55e9692cd6ac7059af64a24659c956a9c8aecdd1b31dfad119e23eb3a288f0c7258de93acc37b3c545599b99ea7a5ab1a1f23929453545666e8facd239c88f31d2311391d1d1f2cdfb2b02ce6e95e4da77e93231cd551afe12949daab333ed612ad5344a92f6c228aaeb555a1aa3546f3f68ab31facf8d8d50d5aaa8a7eacc7eb3e7317) (br 131 (br 139 (k 8 17 0x1aac331c3721c5a5414ce52505aa5a557a28bd35533638a3d75515855957e6f2b129b3aee9b8a1252a2b0cc74590e7b1aa94a8a63a56bda6e356be9b28e678854f4a9336676b28a8a99f645672d3455651595d8c8e93d475352b44f535398aefda292b4d5aa2f4d92ccaeab2a155415c964d4f65e55549e7ccf9bd2c1aabd36566334fd31d42356ab13252a08d512ba3a669ba83297e8c74dd4b9ac8ca2ac29e92b575654f45ad14a0a7299a7b15508d5bc9294e49ca67152973db385b99f6b15f9b15752d37578e64396e7b48d671b) (k 8 16 0x27aa2a828acad675c434234a857923e571d13d60e3b49344354b5cdefe4cf2a9ecd49591640845cae3aa4929355339a93568a4c1fa8e846a3cc7929416aaf6ba33446e4abd2e2fd475a2474cd2545e99b5d28294b54a3aa29ca97259584cd3731dab4d26e95a971da48612a293cdc5e96a58aab2931c2f448abd49bfa4ed59ac8c2926cdac6ca928b9193322e262bf35282a2ca4b1abaafc74a2af65155950529b79414a52699dac5dedf4717a6ca928fc8e562bf1d15259d05238dadc18d7b59d7a2bf3d51467e92c895f9ea8b1d1739296a6aa8a26f9f6463b471aa5e953412728e9514e64b23958692aa2054247a5449e5249c8f25cb526daa4ae6ebd0b55566ea2aa66a2528e91acd1224a94658af5a2c328a23c5891ed5246b3959029a91f455494d552cf)) (br 139 (k 7 14 0x2d65ba669da8255c91d06aa47e528c8b35566ad50d5aaa7b390fe4b935554ae47cca5a52333e1a4d5552d6fa556c248c8fb3d696a9232cc9763bf49c95721a66b3e56434869facf8da664ad334e55552455e82a4c3455daa5554f7ea729498f3591c3d15) (br 135 (k 8 15 0xd53f49ba3eaba3604aa8b378dc354925a86cd6774d2662d7418da7613b8da3e92a530d52422e669dcd69ab7089cd49acee9a149a6ceeef472529dd6c7e9a25e925316aaa273524b2b11f92a5ad1949023f52b526c22ae5bd3455682a6bf49996eaba5696c961a494fd436362ce4ed1e8faf499a4eab957a091f53e770d276a0a72adcadaa49492af47ea4a8dad43da3695b558f2311b4948b958a6a4b355492523692ab4cd3f45055a66b561acf) (k 7 19 0x11b3b8c70d10dbb94e9f4ac9a9fb47091976d54cd555996a9e9fa9693b51d2922b2325b715e92d9588a8d52545996e4fc56771b4cd2d13b26cbba6957a4a2b2313b6aca61a435a221aad454a5a2a465555269ad525691a8efd9acdc21aaacd5aa345494ae728dc9ca38b52f4fd48d0e2b8c64fb1c5e952aaa5a7e891d5cb70accdc9761e771b3f61a6898f1f)))))
(br 133 (k 7 15 0x14aa30fd5192d91a2610291cbd4d294b594afd29b1da492d33525aeaa4d511d354a39ba4e5dc8ea7b271aa51cde7e49c7e93b6acfeceaeacc5251f365fa4ed1f36466d54fd6a97f584599871b3263b1713758ca325b2743e4a4965e17645ac687d151d6acac5191b28d6a236fd42828cab48aecb56a94ad1) (br 103 (k 8 17 0xd54ec9ba8a47a523f4abcdd2991a8c4d4d191c9c51aac9a9a24d4d193892a6a9ba4ea0a8e56c31fa55a524acd193c4c6a9fa1671d16aa29ab419592bae88f28435676364e6b30e68b48c9326e91b0c66922549629b8b8a49fa42a3e89ad5a31b152434d112d5a9b266cac5a8a3345aa669fb4b619254bca304fa8c936aa9a3070d1074d4b4a197ced7621c9734425729549a2869aaa31a23ba0c6aa2c9326c49ed65190d3565ebb1272ee1a549a2ab918a0979a49a2fd47ccd2854d2da8f96d4ad1fa08a55d6921464d986a9126bba2c3434653258d8b53f4d51fa6acd52b282525294d563565479785296ea925cad2ee9a535511467e977418d8bb2aacd365ab0d346270f) (k 7 15 0x26c8b1179ba832b24c47d1d1472f95aac4cd630dd2712ed647c5718ef615d1f24e56554b324ca12f51f558610c2ab5a53611ebd334a551c8c458d918d664d93e2f52624c9b26a66cae46284932f5571319a8e949267679193e2853323c8328c66acd238bc6c24e94dcd26418bd47e4647c49ac691a6e375f)))))))
(br 104
(br 111
(br 100 (k 8 13 0x29aa292b42d4a42e4a9aab421669c955a5da3452a549d0549752aa2a6a1b5750cf81a3669d1485c953556c746791b4b8da1b7452378d4b481a3636e8ab29b455528a6d15350a2a54e8d346c528eb1336cbb46c344d4551d5454e90b44cd32ecb742867a9abb468d342d5afd0aa368499b55623e3ca5abb20696926ab17681946af12d5d9565d4e8a31fc951b50a36c275514b65e8bc0c4d9b69e92b1b44d4b15) (br 105 (k 8 19 0x44d252bcb3032ac64a6d41c58a0e224ca4e4a93a9072cc6d1c43fd0758896ac5665ba264a11342d3b494ca3ca328dd349b92f2d4286509dbfd6683c94752151a41c96a1683c947556b3483a9a40925194754693526ab353449c1d5b1d06d28cb720ead66a6a58a545593b5ba8e26ab31669eda62e95855ac4af2ce0e41e1e4d62685bf423e81a5ab34695a66c342acff5b9174743ea4e83aac9cc6c83bfca314d1951d36a556229caf28d0a5da1b15) (br 135 (k 6 11 0x66ced2d47c96a4a6a94a6795b0b46c4b65e6aa1a9a8cd9dc4c2c4ab7e93a1572d3f59a2961adb08bd6dfa2251a9291f6a95a1b685bf5354948f906d54359ebb) (br 140 (k 8 17 0x18904ed3d81a574542c958ea6aad0af8da17250651c4da29a6d3e8ea1e8aa1552e2c48eaaab32ec4995e97a6aab15e5da0c81a5d3a2cc41aeca725d02428459b461274bb28cd0b7ab4a9a226b336a0e831629793b5b49d94643c760697568b12dd2a2aab3514ad2551ad513d5756e5395e5883dacca329c58aacaf2ed2f22735176ff4e89d2450a1f5452769ad34a6a6aa2a748113a41a8a856ac54494f255871494ca42eaa3a8b490363946ab12eb74a84ecff8a8aa3aac4fa46d0a2767fc5475254854e8952148592f255683f92651aae96c94651d4852551acd) (k 8 17 0x1294d48aa6b3b52c31d3659c6c2a4b33eaba46a7a56a1b0314913dbdb62a2ced2f8d9fe2be560f23291b2f4a60623e859fe95a36354ad234954f4cd81ac46699eaf23e959458d8d5334a581acc4394ebba590d49d3d14a4ab34fd09ec550d81a928f88a91e9ec6d1f9d866c0d074ee527fcded22c4cf2bcbb12f4ee369592981cdebe2528ac0cff14721db64ba169b90b50cb39391f839fe81d2eaaab22a549024e94a568cd2b50d4691d8590b95a4e29666aac8aaccbb11adb4ac469e63e296269a85bab53b4551d09b937432746b5898e59c4c2c4b389b6c2dd5a528b389c7d2f2d)))))
(br 109
(br 126 (k 7 14 0x33d07117a2da455c92a86a6c6e0e192c5afb358bc8c99a4a5f53941d5391a175520e4d451967074fd2f9189f4be3685842b259f4b05ed2d254ad1b2372383a26ab14b59ad2918a2cd5171355ec8e0e8593ed32264ea56a3cb4a399e4b90e8b851a4669a3e9e246add3ccf4195b33cb7b993fb389aa5a92c8c8bd6d3f958954ed0d32abacb5232469f99f358993b55d4913a5596e2caf60f0f) (k 8 17 0x156af33ca39928cbfd0b23281c5d0f19e2a45e966d32ac5d9a7197f848c8354cd3a7ace8f08f33e46a3a171f12d478bdb3aaf2b87c942a466a1ad3234ab4663e4b92508f36aaea5a66cd7f9238b92b435458799e12b4355e4eaf4a5334a942c6c40d925588d2950d2bd5515f2334d198b84ea4669a33175393e2ae96c951b0af92a5e9b2ae43a2f2b878a529d9ea322ab2aaa87a4a25d0a408d320d0f4494325b1346d19091495571f1a68cc5c4bc3d7a23e89aaaab17a92a8a8ea2ed323e9aa8b0f4a855a2ecd244a9206af152a193689a5d4ab725e91a5243d1d14d1b51d275931554881deca322a95da45ed699f8ab5f546818a38dc646169a4751f40eaa29f574bd1f92c8c97c3d9a0ab3fe6a4962abd0b75ec748d2725353994a4a95b35a707))
(br 105 (br 131 (k 8 16 0x851462ba26ad29646a6a55cb32bcb3aea58a971f56c949ca6e4e53794aca59dfe2ac47a6e7b15c7fd9443d464ad4c7f95659a6eb10ca8cb0e6a4ad3752c4dcff2ae32be8ad64cd6ba0c32c632949294dd5364afb355969abd1621625ad5d652bd1f24f03ba8c92c4af8a35fd2757a3e81ad69611e43d2cba96aa32c57b1d1194a9032151f466aa5551fc2aca4dd5d4ac5e8c314eb12cd5e8fc8c99bfe4a8b891d0ca5abab2a4b2b2aaa6ca45eae6a4aaf378eb3452d3392a2626aa2cac63dac9bd2d1b8ba9a2b6a5cdd1f50ca5cd466a972b8e8a72cc61962334b18e8b129eaeaf24c5f67254d379aa9a5363abd0c72ae72a3a9aa1a3a95c7e46fd26a8b9374d63a1468bdf51912a92b25695e8bd45d6d429352cab8a2eb4ac292af458a6b1d5a8af45d034759b15) (br 135 (k 7 15 0x96bf51b2364b54985a8e9d925435ff5b4d4287595864a2f6da4e53bae8c1c956d576a247d574eeaa4ad4f4ce52a484e59ac19632533ec1962b51fb559685655592d0d514a5854ee1a16aa712a51a3c9b9a90d31e2723) (k 8 17 0x8d89a962868b2a1d7c9aa529f12386d3e6eb72ca869398a90d2d5159190d46e531f026a5b9fe6eb35a5237e85ba473586c5cc71669193913efd46c8f8f87e8a31f146b32254e1fa56a36b38b84f5394a99248cb35abf58f0b51427c8b15e973b8d6455064d8bd11a54b3495246b5478b5254853d847a3e3592f2505719a48a5eb636d0d6912566d344a962494b566c8c5896a66acd5a1073b1acb5848e7655a4c6b47d0c15c7f23e762c6f64e53348d7655cdc2ec91cecab66855c55454a8952b5631f0a92acad66892b349121d7ab35b82c55a91967252d49e97a26d1f4ac54a69572d51e454b559a3ecd8dbfc53a3657caf23d5347c95a3f4721a96c8c58c756e2ae8e95559a465aadc5aa1a42c6d399388aa8a8eadc91ab62e23a47c552d4358f03))) (br 97 (k 7 17 0x1fa9aa4a4951f669136ac8c1646b57aca8faac2759a275ab191fa92b246689d175aa4dc8dc7d2726eaaa8a8ea466ac1c519196ab1c23cbd8395aa755847a744897651b550d087354955789551af52d4b856a9c476aab2a8a6ac1d1a2b52d13b1564c0c7e9aa8fc3c23ca72cd56469930b043e4a9aaec41abca956889a0e8d1d5fa8a8639469b92e15aaf47e1e910da8912283a35aacf) (br 127 (k 6 14 0x10e54a7a58acc5890e9ea965853d4352595aec9ec6c5aa7b0b1665d859a3f1516695a3e87b36361664d9769d25448c8b29d665d9224aa0c599769724658a5eb543daa48d193260ec7) (br 131 (k 8 14 0x47a6aaaad51d2a6fd16a91a1e48d493f50f1a5462d4a557aac52d2f5a9922d646325235786951acc5a8a4aae8fad44f5995e5892516b1d16b1551851bf4a5356b31b292126a35bd279aabaa69aa8a849cd55d5351554c4c648cd2c58b058d0c59579494e63e49aae461233253755abc87a8b1f24e564a51f2ce3613a4a94aaf524935185aa2efd22e91a4d5789b1c5149dd55295a8c91928caaab58a84ed555ad2c5aa5323465aa5554546497a33152d48cc74918f28c96acd6397b03) (br 133 (k 8 18 0x23e94aaa8e8a6ac632d514697acaa54f4cd4b4b532426f395188da4e918771365a23749545398f8ab28d5eb51b49baaa96a9a46994a49d44de5aa8a9a2a4afa4a15fa1717e9374e65a9ead4575715d9461668fd4c59e3d714ad6a8d92858bf4a35351b8e8b6897b2b4932b399692d9ea3ab5534852cec58b51dd66aba3e57c955a215731464295f252b54a14657aac47489559e45795a4094b192342fa8d5b6aa555237e95148e3ab523e95c3daacf) (k 8 17 0xee4da5f3747c5689d95e8fb54b55dcac4b6564b6ce256a3538ab3563f2313695a3f1b056dd6922d5659da464bcad9a94a15a529fb6747e5a46e1a4ed1f6ac4ca285594f47cbc9d97549d674ee5ead22695add6a2dcad5286496e91cbd4d16695c6e3a2bc9796e8dad45aa162a15ac92dd1b86823546569228f92e2cd5f23055518a35692e57902468970f45552c6428d4b466924755fa2a2a49d294751faaad5aa246b525c5a9152d51d9191d64a331b25b3922e12f2d48d6a286b58e84aaacb566a1a0b597a46ab25d4ab70c94662a3254a4552a12a8366a8c21b6904bac4a528ab21edf46523a9c9e646aa82765e5292a5196323051d66468ed55565556a22b2329b1d8cb558f03))))))))
(br 86
(br 111
(br 100 (k 8 17 0x4b50d5144b6273511f8ea5a7e88dc753d435a54a89ea5aafc2c51a5f0346e8a45e6a92cfc8190b23a9ec6c548ee3515669a0645a288fa5b0342881c7489a370d4aa4a297032269322c9b4ed1743cab34e6a9723a969fa4bc51a5f1d4f428e070d3f68a2270d40eea129968933661b132acada27039a92b4353592b3c2ce5e567aea9a94e15b56963aba8ea1b2959e9435e5679a8559a7355d5fa2568db0cd347e4b0710d22e2622c7143546435562ad1f0c2899470d050b4b4186aea94aa2a6b360645d038592aa5) (br 105 (k 8 15 0x52ca314225ca7819461f4a14fac42251d25d4d9694d5090d1fa968cf4b61a75ba84f9fe86a25072052a4dd174ac5059e4bc35aa92b342561aa290d6a9459690d9289ba2703435254d69a14658d145261ad521e81cd5256785268615f3d28d1e8fc74cd065368894899a89b5495a3f2583b0c4a9aa29c6ac4ccd2c59e40d0d4d69a46d3b2ad2eb727a26b0d22e2644d3d8b962bb2069e94296a1a7e9033fc969feb11fea321b139a8ab0ff969077eac53d20e7fa8e8a22c94a1aa2a24612647111d5359a899173fd469a8a4a4818cda5dac4a3a2a9a28c34ac66b190ab4d9064c92e3d11751a268d6a90d46d2b15f0747e4a27d3b2dcab3fc2de3a66a4b196942acb781e445b9225153d8cda4559023d13e559527fa352ab3) (br 97 (k 7 16 0x42d25534b344c41cb3a2883d152abaaba40d5da6a7a66a5a92a6b1914133d4d2ce8a20695a1745969fa669134652745cfd535079a91b4351f4b50b92a848f90742d1f4b4a19589ba4e43c7e1a51d3741c43a0ed520e6520e9ba5606233079aaac254d586a5a4349dcd69a25a86cac43a6c6ac4d1f678949aa92cd60f0f) (br 93 (k 6 12 0x11b0d232b30a34bd1f26a52c4d1b869354742a543132273b42e5a26b1346c89aa517878b38cb3cab22e9a88fc351787956d5) (br 102 (k 7 19 0x4ac14d435aac29b4a0a329ba5ab333c8525240a9606938650f4b323b19839257f85354b4124b1952ca09258c89238b6636294cf27e16ab10a4a94a8596655a369706d029a0a530d0da5588de1696504e244cf4a49674d292d2aae6ccb54a22e4dd178da96ea46d194b50b92a844952d2a6560c2a6d2b97c4d1b86a2f0f) (k 7 12 0x4f91659a5c4be06ab43c5588ca1a4b9430346d5e27ca3031a3ca755c0d6224a4ad3d4bd1349507192265290347cb494713968b152d2f46d2d92a8458a7a46e5e39a06ab59b3c97a1e899032bca314255acd9ed9))))))
(br 97
(br 129 (k 8 16 0x123b38ce43a6eb323c3256691cac2866e4d93791889a85123349127566b709ca369babd6647ab62de5689c9c2d65e668b54a8cd2566e2d4c92350e93891b4ca12d56f1f09a94264abd66ada471723e34ca12ad122d42056a50992af274b759a7c12b1f2dd35a6a9c9aa5eaba4e434cd35452daa668a0a8f2f49e5ab58f90d49d2f47d178989aa3291847cbe5ab51aa8d2ad6653b3c28d42bc88127a914789ea3d8b256ae5984a49528e82b52ac9e92a5195f1932429a8f2867a58b4e3a28caf15ed35e889ad4d36a91d4655d05b69a333d324a129233d199ead59b07) (k 8 15 0x92a5b2b0a15a95e2855335125669135495e10e8149c4f18d770d1367e94f170a94359e48d475b86ac34bd8f81b61a5497a1fcaf29cbf4d11e579ec2f51e2a54e4ad5f2326e9394e26d13549134d4a34fb3e1e33c5393629ccf89c8e2ed32cc5aa6a95a2e4895226ea0cad1b5785151b50542a94649f5193516a8f9aa66cae1e23c23ca759e922563d9168fab86b0e29bcad5e8fa5424d9e5395e8faa46794e46d5e8fc5c2452a5186922435a451ebd69c1c4954516a4bd1f95aa4579aa95acc3f502acc5d9f0b))
(br 127
(br 105 (k 8 18 0x86adaaea5a54e6abd324cf17a9a85752da991abd27d35929355acf434a32204929ab1927a92a357a435195b86cc3525648839b259cd56a9510a6a855a768da3d4326d2e2849bc2ad250c9ba6e464d60e1433aa9b2d4344fcd45e8f60f72d4653f2525425d278c86146a82d559885a468d92546cd54d64e42d1b1ba2e83acd9e0492157b2524a42cb54509749ca992a8a4ac35176493545d6aa320e4496f2443d07b5d06e94ce56607336946b34f84b66a8690b8126a8b92586ca52e0f6b32543d9dc6b1668b2476b41d1b5b91f26c4baccb75d84d64a6aacc25a6d2ce4a6ac359eb10752468f92a94d34b51168596aa6cb42a5428fa5b2524a6ad75662b743254a1a15a56144eeb296abb2523e92b561a50d294f62ecd) (k 7 14 0x1671b50751aea9ec945dcd4cd0859fd9a4896a26c50a930b5193f48d254d55e2d4c9af6af14257af6a3850c953593a0e6aa8e5628cb1334d52d49196a875d8a9a572535636b327a91a6b171362a57628cbb599569e851a1e43ca95d957254f6570d))
(br 93 (k 8 16 0xaf2568fc9c978dcb721c4dd1f9da461aabae4c3d96e262766ccbd1b2be567714124ca395a46630a3959352349aad6268f936a9077959064d5371721a19f0d589165e952434bd4ad173f445d0f56ccf2cdfaa182deef0f48cb125ca721acfa6cd44d48f9674d6788b5b90d22d4ed516654a2eb589b4c5395e4f51d12d5151d5a8b56a8409b291d4d1f4be4a354811bd852854ab316aa6a5e7ea3a14697cae4aa967c2c2d4a76684ba3eb745e264d4b7588870d55899a439dc4b54a5aa6a6a94186c4cb390e5ba3697a4f2b21a8e8919692d5a92fa2c7c97a2e4b4b55163ead92f21cb79593c2d4d36aa36a692397acc44ca350832cb51d46d6a21c8d919a6a90a36aa3697891cbccd8f98d9f03) (br 129 (br 103 (k 8 17 0x227535045d2568716da9ad6a34f4b7282a9d5c53d4b55aa6a2cbc4f43aa8ca396eb14be8a23ec948cab16247b4d0a4ac772cc4f48714224a8d1ec08a394c1cb71932f5a81628fa9a8a55c1d2f9ac74a5095a9f19504ab5191a4892e464a325d5e25f3525c8d25e52d7357e6a91a044be6a9926a910874ca5e489471d5a96b4a48fa5659ac56723c1acb39ac4da6d525e8dac234cb56aaea224a9324a1a8a522e2caa928ca952925e94dd49fa5e94b569a4a6da2148ea8211e3993e518a556d5ae836a229b47d1d5523890b4bd02b52967acd19a519b214666d0542366be2a51a4b8853649728d562a4a344c52b359249d1f69c342bd4a9a94fa28852947f23e9ea26a7ad44363ea7abca9226a31139495686ace5e03ae15755aa8b2fb08655855a94a9aca45056a42d84a794eb3d4e732d) (k 7 14 0x9687b94d366e4dd434b92759858cde4649d775349ba5d23a3adc5a9225ba96af10d4752a2dca75886ad3444a470d4b59a25b5f51e271f0cd2269f5988facd6e5392944d2e91c5c9a84a6eb1d4a89aa556a2d4b76a85bb5535a68b52de8ab3855a2e23c7d2856e57c74b30892052a4766abd9e91f2cc8fadca75893545cd58986aca4a1a9a94c751715658cf59b07)) (br 133 (k 8 15 0x12a58a4e89accbd4ac4f57a8f92795abca70af2c57a95c3c8e91d5aa8a6a859d14d54bc5c518d9246409aad325a505b250a27271a71f23e28cd396a4e8e937475276ad249792d504d55264e277375252769d9c92a926aa8b5d1fa9e92d5aa3aa29ab3f5982056a52cb55d5142c5a62bd6f16a649a6479572759c952f14693b56560775aacc649666696b3f23b2b1929189da5aa34be57255484092eb5294a0a7a8f8cd28d6acab0a5290afd574649a6879634514697962d50cd648ba6ac762ecf) (br 131 (br 105 (k 8 14 0xaf15e4dd0248ad4b13242ad6a5899a5251f364a15b95f2b33c33c47c8e92b9851a26cf2ddb224a8e9628999acf25d4224ab125494b35674ae3e5253514666b3c7b57acc3d8952dd3da9a8228b4b5d4952aea496657cf4b78e85b95e59a3e952aec0cf49a966a39292b5259aa910a28ea623a2be1fd3c7f47d27534b82a4d52149549a3c6fa38b11fa95156a344c495464a9352354d356268f9189524d3d24637a8c7b57925069a0a3264a54a0a5242a9a5dc99d066a6ac4d6ebd129baa725d63a23acd44d6a504a4aa31d4a91333466a56ba30e3f9b2b5464a18af59a567a12eb32dcb5a295d545454a66a5052915f35515ab17) (k 6 11 0x9ba52a925613591cec5aa8a40a8491b65461026acad5eb30a320656142a348c938b92548d19234d52524394666ad5671b0a49931b43dfaaea9a0b393ad5295bd0f9a9ab13066ad56648946ab)) (k 8 19 0x4a53b35535a694f49e464b93723d665352b5a4b348e8eb71fa5085365aa0cd5472d49a9b2d549d664f51b958a6a83355486cb552786b3c26e91dd5852d5fa6694150e6a94833e6abab0afd50e1a29c6cb3dab17046b5475614855d61a2470d5eada2d65a7e90d5b62f1f0bd918be48d56898f644849e470d2a54d669235a93b13b51a260ee7b5899b4d1068992a3552d4954d66a24b54f8c912acd2c489538a34ac69cd429c9f58829cab6a90b415252d4959a20c9b29cb127d4648c8d9aa929dd2e6cc34236b5898cd4d5134d9a6a91374ada626d2b8dc5d9e23f1b0f64499e5a848c71205aa92c35172a54d669172a4d6234891b4b54ab4d5e35545094a1b35356264d549ac90d5899b4d1626692a3d8b121b132f4872309b34c972be1a54b3d6f0f))))))))
(br 89
(br 111
(br 105 (k 8 17 0x11f1a50311a36a846124a5492524aa14ac34548fe0ffa6a34b121a40a72c6946a916244a1a4095275aa949434a915275b288a2049f4e54d1391147129bc15b5ad408da5b6e28d13d534dab8862b18a8b7234ab0f65b86d559fe7123a7fa374d4e52a1576dcecb3c7d0d0ffa9a3aa3c9d074ad1b92b3412a94a862e8f84692aa1899552848e8b78fa552566bf4564fd3c91f3f557898ff518434da751fca723283a56869848395efd4a8fd0da7ea55121e5131bc9512aff46a5251d5913e6f3fca391747d1b40d6e379fe951f449eaab491546a049da3e34a060b6928db3b47d034aa259a2573b1349d9a445d273fe7735077264fa449195a4d3490794c8994491651c6f45d362648b225375586d0f52f0314e4ba2e5bc7c1bcff36a5562d5) (br 140 (k 8 17 0xd90ff30e2a6ca74bb0c38aa34cf09d31cff1d6aa27a51b2a9cd343fe9a9cb32b0dd4a6d75552766da571d4a93b3655728cccae246cff4a91258b6cc706b69b374b677034ae2a15b9da86ff25b2b30c5793f366771b92b341e4fa3a8da0d26c95540877185c128c7d9a91d369e41b4813c9466f4e94b28d2e2969d4bd565241d1b49d46828e9aa2a6a9d1b481a571d2352a2568bdc4a6a4a6d524277035269abaa5640d2b8ea4a9515545525468953c92e890955269abeadaaaa2a9d668cd0fa3687724e6ac2925115127925d62d5) (br 150 (k 7 13 0x14903b9368d2ad9a5b986db2ed2b09d2a57528555668a17e8c74a50d52854b3466a1b155546799aa546c4c6798618ea522a528a751a3452aad9b0314a5893a494756693b4a50d4ac9e8a63bace95b35b64ed76ff) (br 85 (k 8 16 0x13b50d4924c50a771b47cff26a52a7a66a2a508cd46c0c8a94a7e8fd2944ae148fdd44ad944da7b156686dc351d07152b34fd6788ea8e1cab29523535618516571f3649326ec5a864d88ee54cf236570341dab411866a8d5234fd58915505755943eb559a6ddf4a2a3a33c6cb343543ca9682c78da0e4adfe19a9e8cf8ad05354760647c9aa3b036187fb35b7730cd2549d8a83363a95c29fabaaca2850d3f48da290d4f49536cd90a49c51595b34fd528979631b13781cad2719b076ada4a4a3e19b1f45535476066d9ff551fa4ec83c7d2b12ba3aee53a0f0346d9a4eca1127a4a571f26a669478ec0d874b) (br 80 (br 165 (k 4 7 0x254fd494aa92a92a82cd2eccf) (k 8 19 0xc752c349522a9d21a4362a4ab344bd069da5694a4e83bf4132a6c354a4e92a4bd4da2a6a26e2a7ea0f9b19a97089c354a14d235865bc550d4a9151865bcd4d92ed3a654a6e144add55d435150ff95a868fa372566849a86c7335fb3706196e5dc553a31cd94ad0d4a8a69b70d5285b926c736cc349d0747dfa5350d45486a2b6527a869faa6a0e9566a4b870b11326dc3525529fa4dc61977154e93d3f50d139a0a9b1528294dd47ed959b7d1154e8c34ad0d4a84a9b70d52825683155b56557438c348daca8ad359a3fc9ac1d1b928619b7174951f7edcc1b70d529154e886a0e7127a83d352a1c54d29a95c54a6a559a1766da95452269541d1f7eda49491341cffa6a1a9a90344e2a36d1f7ea4b55)) (k 5 9 0x11b13a4695292a1a2554b46c996ab0c9da96aba0e52e267fa36cd20e81a2647e36c7))))))
(br 109
(br 131 (k 8 17 0x528508a3c96aaa35bc09744ea6a147eab3f2a6beade4b8e74b46d9a0d34b5044ba4ca147d5225ea0a2e8ea8c675f56f1cc52d739da828ec6c2f64a8ea5db2c90fe5bd1e979292743259a7ea3c92a529aa3a7eb3ca497b2f518b7a3c7f1facf8dc8c4e92507e9fe96b4cfd1b66aac3644553d9da461433b6cc6d9a19a7f2dc46d9a675e92211e5baf44fd1e559fecd46d2e2f51d1492f4a9cfd1e25e8fb1afa27e52ced437f8cf48e36cd51c642ac5b8f76f63c48891b7a3d1f232b4bfd7a11e7faf5492ee7fc7c9288a4a8f6a16684aa845b1bc46d4237d24b7af45eb649493c92a6b9f63c6c94e8f33dfad3) (br 127 (k 7 15 0xc911b49592a52a486aecd31a652a545d9154b43b92d2552e50cbc50e5f1922ea1ce52b518a187750d4695cb4ab08951d544fd46578a35d9a7191468c9a67b928928e2c3afad314695b248f2ac28546bd8f7198db343354255a74086a8e5e8d25cbb969425585295ea312ebb8c9a6284ab34e7225cbb0a71dc8720c9734ca196a8c2c4af518a35d94369c664a0878aa7a9292f1922a52da636bd) (k 8 15 0x4fc8cccccf1153f50d918b3c552b8c8cd284c348d195b8509a6b755c559a689d1d9f1b14a4aa4aa28fd4951d67c2c08f8c95669c54bd11f0d5143bc96362370d2753234d3f145a0942b4a331b5bc7c5792e678955196e4c866b0a9511abaa955516e8dc542bd3f33dfa4c89933cbbbfaea9ca87359197513d4753597a52715844aa6452a6aaaa8afd115295455788acf5452552f1b6482f449585395792e67a8c5e99a8f99eb707f5b9454a54e1d5352555e67bf499699615163317)))
(br 97
(br 129 (k 8 17 0xaf4bd1f33c04296ad50d23255b345794e8baf6c28f22aa2a6a868b5516364919c4b5355aa1a5899a47636710c74799f4d09aad51e23ca119d7b390af4a93a47c4f49b96a3b2f5a88d12d4d56a58a76729922a8c9566491a4f41bc9925cab5a5199ea5f1d1614e67a97c556a545492333d12421c5347caf27c8f4a88ab2d345a9928cc559a16a8f19d7b070cd4a8aa6ad274e8a093e9552d2f2bd1923ea5a5e4f21c992f52e1dd0725c4a99344932c733d5622acd0955799f230935799e8b2ac57a744aa5d1a09d8990e66a041b4b25549d9a9455549dc288d21cab2746a7923a3691a9907a12d274e8754699a7108d2768a8aa6a235324d5ab54648c9869b212ac966866c65aab7) (k 7 17 0x23a92a367ead4cd0ab5ab548999a22ca9469fa335aa4ad1b578995842553591aaa4b956fd494c919255a33151264e88dabc8f33e7a4accf48d332831f9789389ad423b179b917aaa3223a951d48fc94b591b344a9123d8b645a368c9194c91b4b95644c935ab558f07434bd))
(br 105
(br 127 (br 106 (k 7 14 0xfa2bd1aa306d1f4a33b86d57a1c578afac95db3a544aa1b7512a1dea628c712aa268fe95164aaad281a4a1a1a42dc7c4d1dd12cd292b68b4a826d5243dae8bea826d869190ee9722ca4a32a366ac411a20902cd0fa6b5d52e0a28ca253e4d88104d9d4d23fa3461519190f56958949435914652abd11a6697ab5) (k 8 18 0xb127aa6a84af47c495334651b9d822ac48d2a65a46d078f89eaaa4ac1c3486d3fa324aa8d420cac643d6948d2869aaea55655552da48b741c9ec6e2ecd1451464ca8493cec66c7c26d3d3364a9ccb6a62e2a32548db362e1f5394b66ab50892d59a4a93d4dc4da762335dbdae248ece9ac942864a4ad3499dcc4d8ae9991635d0d461199cd4d495754d1438cae7258d8872465352548e3645a8e0e0614a99a455dd351461d489668614a9a422d466695c5192a9f5baf4137370ae35a67432874d518b12a49e9129511655af56f0d)) (br 131 (br 103 (k 7 17 0x1170fa4c840a65539ecd5252aa949714d4f22790e51c742c4a18ea9a45e2a284af47e4acd0b55945a9c4998ea9aa28af929418aa34579b2fd07e82a3e9ad575353cd2d3252d02135a5a67064691260c8f29c9b2248d43aea10e99b38d989894a34812259a2929923e9b29d62d5) (br 87 (k 8 15 0x6b0cd6ac5c95866a183fc6e46a58a5a87230cd3652cc7c189b0bd31c534a9124c9526bb59bc1be96ac90366895334638b8fc5652a51a7a6684a96a4c91ad551537a5835b5536266264c7359bed64b0d52f6969e8a123d9a519ec358f69187128c7b948a2a4a498d8519331d1a5025ac5ea05356a86129d1e8704a91b1712a3596ad52f46a8d538b348ba8cde0a0a339b0d8c691c6c59e376b52c4c9aa6b135495aa26b4b50d2339a5219a739592d0f47) (k 8 18 0x7b16e334d3491aa6696a55a465398e3356f0322e9196ed916a4b8f65baf4318bd378b53f41cd4281b344a8ae15d366719a5a83645a8c45936a9b550e0ae399aa873d866c0ca10d543af5562debd324b12544ab544b956cd5b8319bc9183648d3645a1c23723439ec95a36b70ce3896e91aa6abe78631bc7b0d528f36bb8c6b586728cd5366a63da1c3550ec58e689adc5a97a50aaf7e21c43dac5e9b3531ec2d6063b9420f66aa1d7aab08b1ecd52ad0e39a26b7d78b7b36bba1d6b48c7b28e91aac2ad0e89adf3e7f066a471b5ad4b01ba39232ba6d0e0c22b94f23378f6354fd2f4d95b83f96fa3a470310e4aaf55626c4d68e8eaac7b24eb72df23cfa3c11e9b67d275dd475589c9555369295c8cde31cf658c4b1cd275b95952d9f66c638f69b5de2f1f))) (br 129 (k 7 14 0x13f1755cc733d1f066a974344c44d27a3c7d3e22e952f5272d55e22e952ac4352a8926cb56383d8fe43a6a4091f4491a9f22d9ed511f5792e2d5454550d15644b559e53885a4667912d563a3c5a88fc56364d5550da1eaab5d23491a6e8fd3445d1f58a971d6aa6447e1a4563a13c875e8a68e2458fe952c42daa59a1fc9721c8b29a86a3a22c7f66a544aaf5aab7) (k 8 15 0x1472ac23c8d8f69f9badc6696a1624c96b3b59c51e9295a5269594d96a9facf2464ae8e94a6b272aa968d56161a5552d4349da8699a5afd448b725d7a4d9554b6ce51d8f1f0cf47e4a51a3647c4aa3e5896ac71b28f962cf0b523495a4a56af6a8813551b47d9a2a644d8f1f23eaf16a47ea6a4b3dfa1aa95a3eaf5ec2c9ba8a554b5514c78deb598e9523eb5b1ebf98e6794c639ec5798ea37e8bd2d5458d82bd2afd4c91f12a4491a5a97a66a045edf44ad5e67dad476a8348d52df3e9f63c4f98e17a9f31daa3d9336f10d365aa2773748d635954b365facf1aa4cd397ec7e2717))))
(br 127
(k 8 19 0x5188d4f56a58c9457895a8d6b2d16a27eb58dc544652542d7351892a8e5683919324ab41c8f1498ca56a322b238db3466c342468da568d6691b42d2b11b4ac9b1351a52abd4658906234aab34468fa66a8d6ad5282267252d53591a561ecc9192a2ad424e2b231192ad4a5a993258d8871238aaba952742765e4392ab525e4a93b0d4c816325555415092a8c8956492ecd12b0d046d02a18a932868f29d03da1c9b22c9564a92a55189d19ecd25e9589347caf5264699ad224cafa0923aaa0c4fe3624c9547e4646c9b4ce829725e24d9a4ead5aac70832ad9a2326492e25556cd12a95c3495a2a1e59a9d1494b556435152451b50a944189b4bb558eb702d942a35a892a8d9a0b6a487ea352a9a28cb120cb56a88ac9d235dd178d8991323ead50d274cd142a493a52a8c24d064b96ad563aecbd)
(br 131
(br 94 (k 0 0 0x0) (br 103 (k 8 16 0x2c64695c94548284a39bcad1992cf43caac5491e8d20695a8e52d8d59e2e978504dbad2a4a0a7297e167a25f4b46555b691328c95a4689b8b6d113b69479d22681dd499103135321373a40eeb3d9a893cf54b48c91a52b8c6e4a52c5a53747a5263cac81aac979292ad2f81cec47a6e5598f230a5dc4f294c6e3ab529693892ad4ab2a68ba52c927aa4c66362365596e64c751f193274bd298182951547543372528ead44f55d5454b92b2569958aa942a48e2b515e63c941ab0aaaada92d3646cd1195295e25683668cd5587921d154944d44ad239ad0487a5a5e40d1b89db44d4f243a5f1d14a3c902cd5a866c6c253554556b031fc9790e40d9a8b11966a5e43abd1a06d31d9aab58b54a9a2e13b8ba3f4b4dd6a525561b28fd4d5d4ec2c68294c5c49cd64624e8ba4d232373b36626fd) (k 8 14 0x1334ac4dc7c236fd2951d33542282aacf4cd44d6a26d2b46d9219b3344e331708a94b3f0d62da367f5551f5091d5de3264adcb2a82b9a92133b7c9c7344c933793346d1340cfe1625ad051d8f92b4cd1319a89b3e7fbbaac8e96a7e840cd99ea9b154acd5226fda08c9cacab5ed735ad6354d4322a6a8a8c559b039b892cce332f1264b8a15ccd916a66c0c8fb784ccf631b342d5269528d5e35450cd4a4a9b1d15e6cbf454d2b6c95f259794d2d4a6957a1a831d272fd4963f23)))
(br 129 (br 93 (k 6 9 0x16f2371f0fe8fc5c2954623ab54c8cd479ab2f12346d6a455556691b52a9a25ab5236725b4cd4752322e2351d93c65aacf) (br 94 (k 0 0 0x0) (br 91 (k 6 10 0x8c993154b464942588a12ad3b0d19225e9555b341f4950fecd1330d558b143542a52362749b24c4ea24955589528cab418ab2c52ed5152868c92ad9a464b12adaacf) (br 103 (k 8 15 0xc94b52397a8c8d952af2568fa2604db08a72d4753d4c889a3d29519414f44cc7636b525a15e9928e1aa528296a461419e8e28ead4a13251948e36284b516a64a468cc6d46cd1235561a9aa5a8e99b4d16d1467d4f4204ab4c92951cb56a9ace45198e5783ea96324659a19b1931d6229a8aa56525711b56d4ad158cb3424e8ba8e46994682333523294d15553c8871b50238db426961aaa2a8d149506aa94b345c5353c8e20d5554cc756a1dc371fc5719c8ca57272248b14ad916a49b1d56d5) (k 7 14 0x4da16b525c8aa7aa29455aa1a48e3b1b11d57afe8f864d14436df350f24bcf52d2751d2ce3aad65e991955fe2a9e8899629996ce425f0b26d2e2831f23e93a6f2321a66a2a49e82b48cd91cbd5624cab42d174bc9799b3748d6a49d172168ba3c4e6162c6468ba4f1f24685a2eaf8cb5450992254a503d9370d3351d4a92b52b24d525e5e25ec945c97bf91ea3))))) (k 7 15 0x5255348c8119291cbc97a8c55875154b1468791ada944c5255f3d15f735abf424f5324f2b5ac942d5fb1d064956a4b1c9122d1b2ecd927ea4abdfa11e9e96251d4c324ab93cae4aa512f4754d1532ee6e9398f2546d4622f1f2bcd97eb3440895a9499418cd2651a1324794e919dd4b24a66a3b1926e93a8a8ecad6a116669dc6936556d5))))))))
(br 77
(br 83
(br 103 (k 6 13 0xb136464962a94541d55205d595be595faa9328a99283d946a94491acd21431c8d30d3258b5412f1309f54cf24bb6d2b42d8e5b962a5) (br 105 (k 6 9 0x4c9461472325e2f1337c6f96b0304098e44bf49991ad30f19a3348b2c5aa10a6aa4c40e526a9bc8718eab3656b07) (br 97 (k 5 16 0xb704652b3252a48cc9669b71f0bd2c9198f8d72f27d8e51c1cbb1fa66c3d0b25e47e0e4c96f03) (br 109 (br 91 (k 3 4 0x19a6fa0eab) (k 7 19 0x274993f4cd09d3f592a9364a51fe8393a7e932ab2c452a8219a3edcc1f21666a5d5f41c812a45cc9757dbe9d13aa32643da0e4bbf59240d2b3fd07264fd5583aa750619a2ea3a952449919a96a9632c7055b1c9722c8fa740869a24a4ad9282a9152858393f11a592148c91a9511c7f8de469f47fc3546246a0a963790646d0c4e98f794b4ab1238bc35fabd)) (k 7 14 0x25e2f95ea312a5898e2c4c7899138785595ec92c4649125890652adcd913e3d89797b1e0614a54b1cb114ac93561627d0b2a4c735576df15257a266c9aa4bc2ae7a3cab2669375065f0325e3c99a81c8ca31032f5564ad268b92b91c4d8e5bc1c2f4d52ac95a46bb1aa5aa3f0b6396eff)))))
(br 103
(k 7 16 0x28c45946bb17655a146fa0e26f0f42c95a768da16df21e859ec8f0a9196562c5b7079289fd346da7e86c96aa41e2a051ca56f6da2e86abc8baed0acd4d4b70df638cd5d88f2ed0d5890d36cc73656ea5)
(br 111
(k 7 15 0x156519b2699765896e4685b9a6589f4eafd05596ec92edfa85152579625d9920dafd3a83f4caceb24bb9a94d6248a42a74579561d463aacb12dcaf2ec85146435ad4d55d22e9a42b253b1505dbf47ea2ad91266d6399258a942e9925590b46cd340d5e5892b4fd1f2971b4ed2f42e4a0fe58d350d13b31e0e9fc948a2346d274ab2bc36ac62a10b49b1ca4ac54a41c0966da7d12af2950acd)
(br 109 (br 82 (k 6 14 0xfe45a3c7e932c718e8b9fa929fe11e6d8380d1fc753f43f4b87a12f073daf4c90753cadc85097495035b99ad9) (br 66 (k 5 8 0x19a4ec1c43d177e87745c97669a6af09f7eaa4b7) (k 8 19 0x1463d956a92dcb10ea18f0f41e4a34cff31c3992e1644b549942a49731e4a450d39ca4a7e9d51e4952f47c204753f8a91d4da1d52e48c1cf6114495b87f86386431e1e2f3fd0b3690b489d4b151af48d23a31c972bdfa152648e28ecd60e3f50d1fabd324ea1968a2f48a9d22e23abd2aca6d54cca92aadd539174718390722e8f1c5557e828d7a61963072a72311e872ad0d17a58a1a9727c918e251b1c46abc44a0f1f42e4a15ea30a90706b1fd1e85c944957a6195e8b9ec8acd))) (br 97 (k 7 15 0x47d1713f0f23e1023a926bd0875ecd51e1468fc5413c8148e5e4562651af45ea4afd0932e8d63c8bd45626b524a22a2a5ab358f070bab123892fa6a72c725f174793225e66b1d4613d28d2f8e8c74ead46395208731cbb3d4551d5a946bd234aa8e24f5155ab360e27251c548aad50d5bc0d0b) (br 127 (k 5 8 0x27d2d13583a4a1d491ad546bd43446cd39ea5e25691aec8aa4b1b5b843ad50d4c83aaf546c7) (br 93 (k 4 9 0x2d4a597a263cadc9928cd3) (br 91 (k 5 12 0x13d4bc2747d1d4b52965e16b2f4f50e2d4f303206a311e4f852bf497c560f130bd899470f) (k 8 19 0x48c8716a9f24c9928c0a581a7d334ae7a66a2627ed633559af84fc0c639782d4a581cf413e8f5ec4d26474978d694b34bd3f4afa3e9797499559133364651c1c17a52bf4b58999a51c3c5eab28e94666c2c19abd28ca92c466abcb58788dc5c9781828c8b43af50307f2457a9308b28d7b1722ecd03e8ea7f43926c90b543a2e49aa44f5131fc915e892a2abd66aac1fca35ea0645ac45e96297156af838899fa51af483ad58ed3)))))))))
(br 74
(br 83
(br 111 (k 7 17 0x24d034dc95a4e9aa3e86a2a8e92e4951d8c84551955a570344e6e42c9328d1387b1c55ac463a26d5216d311f3fdb625e95a6adb27e26858a6b343d22c81a16c7095c55615359a18ecd1763a86da50f5148fa1e81b648aa75560db42e4acd4d50d54b243355649946336266a9b621a9394689c55a6b7) (br 127 (k 5 9 0x45a564ba16a32ac25d8e54956588455464cb1ca964857a3c8ca8c855eb6cb7) (br 109 (k 8 18 0x4b8fd97a7ec70c797a72429329fc0c2848ac65232665e48ca508b23e46972acd37ec4cb714a9f86196225d7a66bf45897a66a2b39234999196e264b76996151632174bab12a35847126593170a919a50952d32f56e4353292c7c7e9b2529625b89a9fac70f49d5e83891e23c29469669167126542c70cd2a58e3f9634baae3ca8c66c0e4648d452c51a11b232c6961529717a548f2a324a8e9523c91d48d9ac70bd6399411e51d351d4959a5eca4455b23ca0414635a69152ea759212e308f2c724463986d918ea324a8ea05458c80f2c9819fa4ba7ecd0be25a26389fa4cb1d562c4d916e58bf46196e55b35a707) (br 105 (br 131 (k 7 13 0x2dcc721c57a0656443b351e0b74798f3d564cd3e8478fe57cf48ac4d59335422b2b1d7d9f2476f22e91abd0fa19598fcac5086fb98a1336928f8a147d8e16246ad4cd81aac4dc4091e871bcab5a8b52ad934b) (br 138 (k 3 7 0x81adcc749d1728d25) (k 6 19 0x354d92c41aa92c347d23463bf4b521aa4b361e9ba4e434c74ae3e434cd2d535256898d645a9644bf62e8e8c72a54985a07230a987a3e63a1681d3431ccd324a985a0697))) (k 7 19 0x12f1c48f66c1ca925ea6a8c990bd51ce411d55cbd325188f84769e8fd4ca0a6f2f81894d4c50cbe2619a39a854940d1f91aac9328c504a9cdcb7a5e8fc8d5681823c7150cdcc961891cbd3f51cac29e97c4d5651a2e0ec71865a8284d6c381916af08fa92ab919255165617a6aaae262ad264592b51c3c51a8a5aa3a4cc2c455528699ab7)))))
(br 111
(br 102 (k 5 8 0x3249fa2a3d8c915e0eab0da63a0ea512e1ac9d434595187b41d56c306d25cd628d032b93aaf) (br 126 (k 5 14 0x24f418392ea6b0cd920e6daaca51414ad866d93e55a96b12bd372dc8392e5ba9ad3) (k 7 19 0x23f4d1525796e974fc4dd278391e8994db493995aaa8c92b0da3c91f4eb0c9355822cda1753ac32ac9f588869bc992055e2268fa3295b0cab5b899186ab2bdb22dcab2bc3696eb1698355349d126428854eaac2153ab764c5446e1a85c945796ea5)))
(br 109
(k 8 15 0x29ab4aaa64946c715e559626988525d6e64c341ee567fc948392e41c6d1e441d625b95e3d038c1d625195e730ea36a46a911e5b94654a5d8e6c889b1cb745c5b91e51a5e6993f0717346d134ec31e47555260e16254c1c7b5a54b95c3d86fd10d1569192efd63a9431d56529860d63f93a8f47d5ecd0351758e40d390d69715d6e1cc0c8f65ba5dfa12e8f0d31a8f69c9fc753f5221fc9151851834cd672c705d1ecb74ba9639bf53a14a8f41cfd126519ed9abd)
(br 97
(br 129 (k 7 13 0x48c2ec554d16a991ec4bd8e57a8c2f4b5478a6a3c775fc972bd461b263947150a32c63a4eb12b51355a946bd2e88e9b24ead48d13acd3888ead5330714d5d4998a89d5a92b86adc41d192769a46a7aae88f28d7b39) (br 133 (k 2 2 0x48c97) (br 135 (k 5 13 0x2de5723058c9d958b6459568db1dfa31c8727d7a66c1c97) (br 131 (br 99 (k 7 19 0x1a6b1d0c69c4d3326a1c682649254e4719ba472b089dbd974ce6eaf9922bd3369a3291dec1dd6e1b2649991d0b7b7b0649a673747cd332449a3f239592ccea8264a3e22669a3c4f9c4a335d6c47cd31c49925ea3ad96c1bc6d1acaf0bab13651e38857518b14c91f49a2c459264f8c912c836fc8b67c9f056934795e3f63f1b1fa1e47322c7717c5751932ab) (k 5 9 0x2dc398b6ad8a98d956af0a0a466b95a9217a7e9ae6a4acbd499b28f)) (k 3 4 0x1b28f47c9f)))))
(br 91 (k 7 14 0x1198da46a32329596220e8ccad23499470307714699aaa8ca266b83926ab1470f1178a90d2728fc56260fe58a3f13a692e1fc7523a5e9fa8f07c5a8b47e8fd4749328e363063f95e8fc6cb659d6f5fcaf47c7195b1cab838bd46454cc7a7a3e1ee2695c8d0787b4c2f48a92e91c35a6434a52f49355bfc7f92e0d340c692ea4b0d5490a3fc6b24d3ac9) (br 87 (k 6 15 0x10748cfd02762a8e9fa58aacd322e0e0fd36aad324783f53a811d49951b1cd90ab8394647825cd647a1d0b3fc86a06ab2344d27da6cd) (br 85 (k 6 15 0x1dcff3649f11548e0687a7e7f828cd62babb15474bd3340d59ac4a3a474ba9d22a4e99a7183856d1f95a366991f498ae2a53b0742dfa226839069315d32c702751d8a97a7e8bb0722a7ea658eb1) (br 88 (k 5 13 0x9f0354e45d1c49981a1e45a167f8fd0fd4992f0769b1c699febd) (br 84 (k 4 8 0x1268f25c24d4620e85a4c4b4791b7e90ec7) (k 7 19 0x25c7527c930f404d6eb1d478f70749885af5fe4fad4478f63fd2e4f926cd09748e366991601763a34a4d1e4f8e70322c0bb1d1a526d3838d342dfa38841e7ad33f532236a9c1d2320e9343d0b24685bfcd351b1cd91250d59a4eb24a5))))))))))
(br 71
(br 80
(br 103
(k 8 19 0x8b974a90c71c4a91760e97cd50b1fe9fa6b2504f6a694c0d0b3fe7248c10f535169e89a7b0397a4b2d0454bb074966a22a5d54a171d23a968baa7385204a98a8619765895454996aa27a8ea3651c0c5f5659ea3b073fd6a47c5493e63c1c95a7e8d98edf152ff92b34186699470726a949154b5354bf23033fc92a3b0b5a9b606f20546b554956649b492a6aa4925369033fe5a42d498e9d42dd2596a0e28cbb34d0b8e88da4abb2d4a712522a92b16691d8aa14aa90aab8854565e14636aaeff37e4b0d19a429253344193266c54a49a576539566190d58a3412f9e92f96ad49125cd937cb731e0610d669beb1324b76d8b536cc9498b740d56a5)
(br 111
(k 7 18 0x1564355ec32c42aa4a9faec5783aa8d865887b225769d1fe093638eeb129caf2ecc94ec542edfa8a93a58a146194e5887ed2424d0363aa4505fb990e22ec34595faa688138e94a6a1b9511b9da067fa2f853290d29ad6d54589746dba8db45c552a4c71a88a2bca731cb18a90747d1b4ec58bfe4a2bc9f17ca725c892c50acd06db255649a1689a064f9622c58ea5)
(br 127
(k 6 16 0x16254b34d913a8694639abc20f251547551af412325d46439b72526a92a2b0722aa4c6d7a04a1a88aa4a1a2a8894362abd2ad9a4295e22a83af56ad31328d841a9c976daecb7)
(br 105 (k 8 19 0x4944a49ed35398388ea5a868ab754e4ea091154bad8a721b6448db1ecab3f8d6ea4f54d4e44a1fc972a46d328eb070ba248aa3aade6a04f30e7a30db65190f071b651c3c8f93f0b9291f175535399aa3b070c344c878393e5ba3f038aaf430cbb6d93e44ca316f27a73074dc6d9462ba263d9869727c4e60e9ba1e8590e89b1c41d1b6da2692add1f5ebf47ea1459d5952d1340e464e57514730d399485d2666b3d554a3a47255140f65d2f67a22e971d17a63bf60e47d274942f63b078aad448d6917b4d878215122f8f70f44c9729db6818618f64389ba572591912bd15653aa491c0c948ab92aaa42b6e0ecd) (br 109 (br 102 (k 7 16 0x971b48941c27f1747e824a5414e44bccaceb0b4d5750d8794b45d0f41c8a236a5995072aa5b6508d8da409959d14f85a6aca268c745e7a1c4858691743dfa25ea3a869fa7694d343289b652533d83a949ca1e465292531d4f60e20f237ed5418e8dc8d554654b2ae0e57a3e968a78ee4fe0f2924638ce4a6a732d4ac83cbe1f25) (br 82 (k 5 12 0x1cc2f4e62f50d4ba061353f52535af45e9345e9d42da4cda43522c716ed9) (k 8 19 0x15e6ca06c32c47ea4abb12220f8510734e753d434aa1549a175120fe498d6c7126a3368a720e48d0f40c64c1e6ac707329a098967ecd58e970aa25ca72cb177e9528daecca21ea922c7325cbb10725d5263a8c2a60efd1466d9283ba2e398894e473639b41cc5563a5c2ea445d58e48c0ceabd16e32a0e9c9fa22e97c8d0303528d03918fd4fccb075554b29e958a331e0e32c3c328d2c92564be2681cb4450da4ba9a3288b0d1fb1d9a84353d7e8bd9ccd4ea23687a0efd4768a9d08d27d1f5d956192fd40d5e5889729d1747c8d868893f4774656e85))) (br 133 (k 3 7 0xb52ec85234a52f4d9) (br 135 (k 4 10 0x27525574bd3365645a36c319aa3) (br 129 (k 8 19 0x18f9b92f151d5234660ebd4344d458c744e66a8a8da9d09ba325d4e67a8aa3abd839074fad42d66b4ae0e97848e2aa6af51d8da1a2c48706983a4d3a5285a97a8ac1c247151957a4756b1b20e5a9ad864550d29c538d620d4d624aa1b6ea3aaf546c7035c563630e0e20ec72d5464f8c353907aa94acd08aa6ab56194ad92ac61883a36c35aa1a4699a52abc4b49d5a92d2758e30c836ca1a5e95652adc4558e27c2762a91b1d6a8688fc5448cde5d4b5475872f1865aa8cb75e91a6c84beea38c554d50d5566aec85) (k 6 11 0x56d2b46c66ab61cd7ba185e99b3732466a4b2395891e3caf57c930ad1f8db0c47d1b8c8b5a08b1276468b12b1d5255e92b8a92f48d9aa3)))))))))
(br 105 (k 6 11 0xfd21440d1a0b692adcaf43ca35490acd06ca2cc7838cf48c43a2666a470781a1e40d6985ad463a1ad5) (br 111 (k 5 11 0x46cb51943cd5096b6d0b4dd2e87b1c6aaac3349d54956c923e9594685a066aabc4e9aabb) (br 127 (k 5 12 0xc92ad0b09712e4089d64a8c51aa57a55851b34cf588c918c93112a357b6c41aecb7) (k 8 17 0x3d8c7234192e859462ca9aaf4cd23eab61cbd3912e95848d07030793258651a072b63a9645957072dc1526cad4b15193e63916619560b1839469786760e97cd67a4689ea925496243c1ca34be3a2ce43cbcb796ad4165075a9466382950655a2d6e25eb554b350d8189f31c9298ea940e16cf0655060e2a4bb3d99e2894a25e8bc552518681c1ccf2951a2ecc7378fd234f213f2965f172171f12f6397713099274a563a96334752747151c1d9209d1f57a6cc1ca52531342c44d8e9d90a57832912fd4e62e14b2f81852af53b2150383c8d2e31ccf09a8ea9717a512965e6796f1319246a1695c7c4b82965e9763a7e6788d8f96f0396841d174b8a32050663af46690a3cac4128ea66b24912645895e2f5924191aa58c90725c669224bc0c8faed56db)))))
(br 68
(br 83 (k 8 19 0x2dc2bb0d474fd48c975da3214adf3f5565889d2ad193356edb06da94fd3357636d5ed921ad5027d42852ac651d48d7ea2a579aa21ad55895222c9f40cdb4345195ea966b4c27cdb40c8d294fd0aec4d0369c34699b68194b355885bb34853f5522c4d9284a5235560eacd21485bf4a557b3c19535495424950d58952285152a53a3a885a266db7cfd41d651b65dc9483c54756688b36c83a266daac6fa0e791570f4654a1769720e859be58aac58b4daac70db97a4a23463a566dc1cb766850adc9941d0f42c5bb6d3a275aac3162839fa12e4694255c1c85a0e31d4246956fd15650a32b76d86d9aa8fc1d86bd) (br 94 (k 7 16 0x12e458fe63b4c9f08b24c9f699565dbf45588a8eb1343da625e2790f4d177751d4a5818d32edfeb70a56392e44d0720c7511525122a55bb6c1228a8ce248913f8e6d35b9164e92636d035d99a4f9ec09327d8e4392e6999e0ec3) (br 126 (k 7 14 0x494a5559be85b1cd910727556b70a52758ebb125154651d49d6394a494a55595e4d5250e66fa94752756e1415750d206d242d17bbab6a5a472b09d5b92e5558e8b886aa64ed05556fc4d76db1be26a1a4ea27d0a92adc9a8da86ac4fa13e6da14655d91a27c42abc86ac59ad3) (k 8 17 0x1b6bb2adbf4d49461a8c5da646d93251abc51ac436cda8395240cff23269c1c2bc6adf1ee2a2a4859b64adbe8f8af2c60f25128b118658a8c54a2a24a6d52562df2a857a5663962df1bf1307b6194d12525579630732b34818af6d89f22da634d2e1beb11162cb3c6351933494a35da14b713d4b70a1550241e6a0cf8da1457a6410a4ca4aa6a46db5d9feb70ba9107922ea5b6d7633d5657b7c0ba555169a92932c7868489266f9fe83b1e2a2ed9aa528a328b7364c718655195358685b9bf4d15e146c75b9bf073fe2a454656688e91d4d5135b92e66a0edb3650a9d))))
(br 65
(br 80 (br 103 (k 7 14 0xab3fc4fc940fabb2aca72bdbe43e4a21e99215250bb89a0655992df1b46fabd4b0d4740a55555640c0cc327cdb0aac7838af31cc36f81ac546da0637e1a8515546cd10396a2a8e8a9a53035193d2af2d4bd1d5b87f98f351759acf54533463a531d838839ff2b31e4ab5) (br 111 (k 7 14 0x2ec5b976468ea2ed0afd061bf485549565783abf58e5da742acaf44c958f251a26bb29ac34ec54a68c383883aa4a72a8ff8a90acd0d914e091869dece7e90f8bb6d764b93e5789ea5a7ea4adb5b99aa5) (br 97 (k 6 14 0xb71165e8998ae359273d22a8ea3e9d26aa28aa4bd6afd0ce38b3419e5e29a3e4faf58f0705aa4a5e99ac783c3d0b08394f2f18e6f27c1560e95c3dfa21e9729cf64c96edb) (k 8 16 0x8a913495fa5e91566aac8da2e5b95657a8c21d6e3a86d0d6550da755188aa0e4badc96a656a86849c54552f48a9c497a2e4392341d5609b151d55ea34e8145a39795e83c54452d59b0326a51916515570f0bb4ad4623653a56a32dc932ed7a28d9a5abfc09729d0a2294ab166885549b221e7f8ff92a8d7a294898fe8ca5d1f43cff5d89292b878a6b4a95c363e8ba944f55222e8faed2224546bd5b94d4e46d1d525051a7a7d9aa8a9289720ebd3abf420f355146d1d5463f4e29d036a8e4a154e222b358edb083adc41d4d5b962c71b4af2ec8d7ea2a28cb71ec43d46154a95b8f6750ff83c945b8f61fd47155e883c944b8db83a147fa3e95a0683c559a16e4293251a2692c54fd089962b72fa1e8f8fe5194e57846d6289adc93638bd335fe45c1d6ad3)))) (k 8 18 0x679171305e9268fc1d8eab12b459564fc2c1795566a9ead4cd83846a8a9ea5ab59c92327c6697aab2472b28d8e31ca54cc0c558ab63a16ff097a7a5890eb543455a1acd81a2622d46b7091a8c994adfebb1fa146bd3f5522f5193fd1f6695648d1924aff24b1f5d8cd28d626783660e9d434454ff518f6bd4946ca6425ccf89a2efd63881464ab5bb6c52820e8fb6cee9d2458e3f44bb3507548cd2a4c93556e40d5e364d531c8586cb24ab6da946d9ff155db7c4e91f326562f477558b741db6858cd67b0c6f8a5a16d51b685bf485c94df67866b3e9a2c481244c9288668cd3ea868fcac1133f62eb54095245d2cdb8392ed3))
(br 62
(br 83 (br 105 (k 7 17 0x5f132654ad1922685a07a121a639526da16818d4335aa510a36696a45c8127cc7435aa1b7735854f4f5facf0d531ca32dd2747e2681a16288b5216d523efd67ddc7ea866f91d435ab690854d5fa669ab4d09928e26819bf1529651a264d67a92836d8ea1324b52c5fa46854a6b4b44e2a2644cb1daa66c1c6a97697) (k 8 18 0xa9156c9364d50a1a664992f13acd0bdb9ac64707559be1265eaad171264fa2e8b5eca337e262ac4e8ea929aa52b7e1614a488cd389beab1567b42c9928e06c712b51885bf4d5295156f8a381aec6aadc41cc71073fd8e86aae4645c9f1466fb1c143076392eab898c7071205162ad6e2ad293352d4292625a43a052951ad50d16a639be86a96061cd2344d0328e16cf0fd6399e668ff40d135e831e5a86bf49d334cf2c4b712d41d465baf542176a12f50733e962f4cd2741eca36399a6797697918ff33483af51a37d073f46fadccf334b124a8398ebd5583ad245903aa6a92bfcc75190a5baf4a58c863a1a4c91a2852954956fd09741cfd5491acd11d9a907328ea9d1b231d357e86fcb46fbf4252761aa52f592db)) (br 131 (k 7 19 0x23e931fc2acdb9aac4a97ea3a8a858aac3592658a8d7a2a458953154eb1c2ac7140ca363b34d913a4b94a5e8f649b24b505d14a4eb6c46e2655a4c24dfaa3639b264adc2a56e638912a4971fe87a8c4b99c7b5e90a4686d98e40adcb12d5fa2ac9766b4c63999588d324c40a8d6a4694acf08566a2a4693a2759252952df) (k 8 17 0x16a69992b743ccf0a32dc9969bfc8da06df27e678435766fbf4bd5292d3f56a31cb719a5296a85b3c87a36d313f669fa52b7e4a206a537cd32067fc8c45cff5aa1a8eb3e6a16e699bf0345e2b2b1a66d97a37cb73fcc70f2d314a66a3a5eb6e9e16e52c346d2a4bd1327e96e639be275b65ed3c528df8a96ba935892a142aca925d9a4e94a8ab7c993f4ca474bd8c8fd474b54565619b0345d0b3fcdf19a54b4c52a3a4e99adb2f4ef1f0975b915554978bebd335462467e96ab749c63ae71f0bb7e97a63a47176992387a161e46d3242a58e6c9a64b8c75d89e9a74d21d6e2de2efd2344d57663a7442b341d4a55baf5b610a6ca948dad442946cd678bb16e589375dbf45d9b26799258a945da748c9a715335bf13)))
(br 59
(br 80
(br 111 (k 7 16 0x51aecb12dc578af6188533d254fd7658a35151b61749344c792be4ad1387b6d7626a22cdac7524cf588bb33d03578bb46c6cc4ccf1ed035ba94549b2579625b8db4fcc75d91b15ebb8aa746d8d63d90e21ad340d5e36d3f4352e45949498b151893528b14354e34d0b1ec8b40ca364845a9c6b1cc8121c9340ca3638654548d24a8aac42050d0d62a36a4aa36182e9fa1ad5469c9552cd) (br 103 (k 7 13 0x4945895e6d4b420640a643d20e97cd5259e8c324c8da4ad32ed0b8e89b96e7fce52f27f2596ad48d1324549752852c6d0a43cff92844d0abb2bd6f0d1fe8593744c5aa1e89a6e858d9171928cc0cc716263b6e0ecd) (br 105 (k 7 13 0xfe4b8f60ab83bfc839170f1fe879fd460ba75495151156ebd2641639d6150d122b6a1a751352e90e65162518b76dc957afd0b77ea2a850bd4951b3f51d91885264a34e5258a9354942bc7f9e9631d1b45894689af4639165e93d9c90afd83ad42aa42a4afd28d2e3d9038a8af25c4b9fc54a9e0ecd) (k 8 17 0x4567a13f0747d2f8ea5ab520e51b3428e2a868863692e24d4a2dd6a6686f06b8a9fa19cb75e86b0817e9e54aab14a5ac0c489164b92619d7ac308b2ae5e9f95ea3081559166192ecd83b1c2f5565199b0f42c2952b464618a75ea73232662e81a36266264f8c31764eaf56e265034ac4bdfa8d8752756f13638639564393efd0fd5d9b26495685264528ea4e97a3dadc1ec5d1b2649568521a5eadc99528c72f6472b878495763dc6ca731c24abb1761a1e97a8e93ab710d2dcd95290a998f825dfa1625bbf54ac730c2756e3d93549546bd11b8ca1ecd83b6c579626c9153350d28c752758e5a83aa1edb5e96eff))))
(br 44 (k 7 16 0xea2ee6e94acaa2a9ac97e8a934cab4ca346da061074b90791a32db1fb0b40d8e558fd47cdf40d765ba94468c76f96e5188d4288ab4c3252e45a8d52cd1865b97666b5491a068390b2ac83c0d9e5d9fe3f4bb63ad41469724cab2148d6d9febd) (br 56 (k 7 15 0xff4d51714adb1b63562e81a0f731b681a2e9ac4c20e85a06ab28c8b639765b852b1cb12dcc9292cd6d8cd2d549205a661d0c40caf2dcbb37cd319ac336e9244c8736d031f1be37cff10a6fc7db616edb40ca334cd537e2622edb43cd31b66a96eff1b65db7e8636d0337d0f34e570d) (br 26 (k 7 14 0x9d354bd2d444d8e5d8d381a162adfe6f84eb24b11925591abd335b642d87431be819fe22ac933c89a068ba5d2334db76710240d2ba489d548cd6d8bb2dd7b1f1528a932324cd2a53a2ecff31d6a176c74d5ab55067a2edb34dfa18eab30c64b6cd32160e31cc334d3234cbb3fdaa36cd32edbe65) (br 50 (k 7 15 0x8b4ecdb33c1c619767b1a6851a65e9fed51b669976df09935495bf692408cd548db2ed7b1f1be4ecdb838d33fc83c0c5db7cdb1bfd31be475aa37dfa36e0fa31525ea7f738febc7e9aa5e8db4fe4a21e69bf4991fe5db54df35d9c408df3f46deee92548d5898fd3546dc1cdf35d5441c85265b6819762edbe2a4b5699874318645dfa879a6929aa7f8af2edbf0d) (k 8 17 0xcd354bd18eb52ca81a92c88bd8c90f4660e454fd898b5355911fb2b5fc5a97b19b3db45a97a2f4ffb3c946fa067fcf45e9aa5a89d2f4b5b396540c91d245ec65a31be7edfc3a96a6a8b535632c886fc65bbbfd9d7344edbd316a43edaec8df43cff40ece3fcdf4966e36e0faf19a5e93a12e9d2f48534e2a265aa40cbb31d6b9d28a2f48534e2a235aa5a8bb36d0bb6885454d52d49aa2a6a96b6d35a4a1529d334bd2d67b430a966a2a4e9aa5a854b351527463ad4d535d54274db408b12d6922149d5497b1f))))))
(br 83
(br 80 (k 8 17 0x2ec34d5e558d35d962619fa8d31c7e9765ba2a6c8811d47eaad8e41d1343d0b26b034345795263c55869d07183a722c5be7e9492a50d063d3692cc9530729254a1afd328db2a4c71a8793f4df0a9839be6510e0a974548d6ea0b2db31c3da7c6d98663aa46fc364a31c92c3463aa62a11adb34c6da9286ac41ecab6da064faed0acd03fd1f48e4a7eb6ccd5d962156db4d50d6484b5354f64a44e1a1fd9adf04f65a64c4d1748db6fd0918f2db2adfa8a99b07638db2ac936786d9febb5ba94226cf45d1d36503518949030348c4591d40b4cd92be0e4e8a9669fa34d6e7f97634d0342cbb63ad441e5e4fa3e040aa4cd294f70749486a4aa347c4eaddb67f8fd0db42c6b408e645a8d8ebd) (br 50 (k 8 17 0x7fb6cd319e36d0324caf364c933d4a9c9a6428ab364c925e87a16c34ea6422e1661891956c7226cf0afae6a5a952333d925c47f4bc5db62654d25da6fd1a631d565d98631e165e9fed5156618c72acc96d9a610363aac63b0c40d924ba3291b6c7e9326ab4cd610348d8eab18e81b0c63952d3246a599269b6c6a40c63aac55b4c55b0c5290a4eb6c548ab638c36d8d6aa17aab40c48d8e64b6caf0cd63b0c4f4fd5a91a6a99ad3a18c719a5ec0cc319ad3206458bd639a6db8fc1c43c7f4fd9a839fa4e9434ac974650b354cf1cd0334d5e1270d2749f264815589e91386a4aa51b6fd0db52a1e752a444d0342d4a54b34d56386d93e63952cd3556229485354d313515f0d52b249d2a576df) (br 56 (k 8 18 0x69c1cff13d4756a66a3ecf045c1ccd69a2685976619ff171926798669a7c25255c748eb4c5d28cc91568d4b4bb5a855a2d376693a61c0c27449976fd528ab25cd32c5aa03a3ca759a4b5035ab1c16f2d2346391a55902fd5285d9625ba94d934d0a2ba8d324ab2c4c7668cd4eb6c668db5287fa2edb40cb70976db7c6fa06cf1aa66922d3a79035fc64c4c89a1e6f8cd245a681d3f2e2266fa074f1bc679be7943c37d0352b24d3c28669626aaac6d99e7923437cfd5299ac934e561fa6fa5c33d4a4699a7eaac44cc34694ac934e7b0d) (br 26 (k 8 16 0xb136442aa4c719254a74548a9514ff28d765b9be3258f1513a6388d27552cd08eb4d0b40cff408852dcff5497663ad42d58ed50a33f5231fac92adb6354b5184b10978a96a6a8c29d1d428cd54096230a4d8ebd03f4a934d92679870d3646d87a54a651a1fa4ba463659255b6d0333cb724a839fac7528d31e45da947f0ab6d9528d2159a1a681a04ff1fea92ecc75a8a531daa11525ca57f88d37a82204752a4a564956db20e6a8378a28151b1d7a59) (br 20 (k 7 15 0x1d4d52f44bad4408ea5acf4154253f4753653a5899a454753f4b75e8cf3f4b72ecc75a8b16a9ac2a9fa3a9b25899a454fd1d4b75e8b73fd6a6a91c3a9626697a3f4bb2dd6a2c5ab1f0669d4d52951a1be7e96ea53c9020ea7e9aa8d2957a12e75454bd0aa8d5492210744d165493ed342c122b728d9f03156ff2ec7eb1d6a59) (br 44 (k 8 18 0x25e5537d2518675364fd0db40d5e12b6fa7b251224cc350709748c6b19c991ec816dbf58e10edb11a86b7cfd5d90d3f56ea509192e8caed4a5b9a66ca1421c9f22c612aa2a22c973a85dbfcab468649568b27c972354a2350acd11a5299ad50326965253545c1da633e1633cb74f883a26d342d520cd5b88110b2951b3e0642dfe5d8913558eb51461467ea04a92146f0c925d077fa34ab6d96e234fd35586bd) (k 8 17 0x10b40c8a96a6ac4c54a062d67b371765b90a6c986668857e97a6a8a9698d35ad9c8a97a2e99a4690a31daa5a875214d52d6aa43cff37c8ad8442a2a6a96b07b68bd4d4699d4b59ea4a3fc6f9ff155a54d1192adb73f1ff231866a9ec8e2dcb53543aa2a6ab7cc334cbf430855498e2153a324b730cc78a858a149d13aa96688b2dc630d32dd0aa927d032ecc75a89f31daa20e235fadb2dcc35e9ac0753f53a92b24d518eb5408cd0ea6aac4b5a48cd3f4852d55220edb2dd7b1f)))))))
(br 131
(br 53
(k 8 19 0x1fd7a42a5c40ca96696aaf044d02488e63f99c669c55624d1d1d4bd334b5819162f55324cab3354669b1c8da8210ebd215a6ff15651840af48569adc47c6f09d5a99aaf8193e4547123a4f926b50b545bf451af44593e3cb358e5bb0c4291a1ec55a159a1fa5bb1cc952825da6499ecb75eb6c30cc94e90a1fa6511485668b12569ab0cc7928af3247fb3475234858ab7c9291b4a4c78e88aa4a5a8b55193e810ca7f98e8b1b6871494ad568b902439165796a92a159a2ac852c51a24d4acf)
(br 47
(k 7 14 0xb528caf27c8d2f4cd0ce388a96191b518bd30cb15595e2f52ed316a2d4bd69adc2dd7a4291a66bfc19a58c6d2e17a3c93a669fcb15586713a3f9b27116a994589769946c70c715663a8c92adc7b5e90a1fa5eb1d4a125518f6429fcd966b6c4e8a33fd8e45cff6694adf0da5490234e6a928a927cc78e88b1fcc736c92aac2a96aa31b68727c5199257a159a2acdb24d4acf)
(br 23
(k 8 17 0x9f1860e2b1458bd33546c704ea8ccd1cca563aac2449721d3a5a916338ea28d8eaf18eb73fc2c4a92ac7eadcc94e87b28cb75e8b73654a28d9adb1866495522f152159a9285196266b0dfa52b7c28c7b2bc9f1e4872159a52b3c639163687b28cff2dd7a0fe8faf5fa4289715ccf66b4c9790e5193e30c7317a66a8d8e30d5e458cd2955631d6e7f8aac0d23146438f64f91655b34a56788a90acd494a53f5be334fd31c3f96e3aaf5a61865ba741956255986cd29431d463d89d5baf5b653)
(br 17
(k 7 16 0x2bc9f033b0d162da3681899558cd51b1c2ac732958eb73fc6187e379567f93e28c996396edb0ff1b4fd5a8b75e99ad30b17e9a627cab2a4af6698e52b7c499463690345c9f31cdb6689352b3c2bc864fa8e2b8a316cab1cc8b1fd8e7f83aaf485186b5335a624c87b0c49916c727c52addb61566c95e58bf4d331ca51624e8ae3fb35be4d44f98f1d1023d9166193e639b631d56cd2959e53)
(br 11 (k 8 16 0xbd236c733cff37c5a97a66b4c2ad9a2dd7a52b6c2bca4ac4ab668ea468c719adb4e827e06c33fcc734d6a5287b27d7b5b1b624c5731c9f2bd862959e334fd295be24a42a2acd3f4a51867f98e99ad4d32f6b7a310346ca3638cd2959e7f9be335a611afd186cd2945baf5b7731565796e17a66b1d8624da6334a56fd0c31ca330cdf34dfa15755214a52d59a16a66b1cdf34e2a36cd35ec4c36ca3638c71bc9f5595e5b8872bc9f2f4cd156c72344fb6d8630c949fe8f8fecd6f821d7ab1365a61166d95663b3463ad59e53) (br 5 (k 8 15 0x27c2bc9f2658644c176265b40d262c45d26556274bd24d46c70ab63adcff0b72acc94e91a1eca32dd7a2f4d95289f28c8566b6c8e8ba3683aadd7a21e8faf4af7e90a66b4c292b13659a428c32bca936cd931ccd4e94adf0874994636cab3fcc76694acf0cd5793e162932ac8b19a45926a363851956c72956e7f851b0c4c916c71fc9f14ab76d84b96e55af48518e7fad43fb35a612e579626c98e9d1626c8fecd295be1865898ecd06f61e7a8ead59e53) (br 41 (k 7 19 0x4bd1f27c1c48993c529e4b1498fe2652e39848af4cd518a345b1c234cd31d8645abc8a9fa5e99a52aac2f4ab6394ab7156ff1036194a558931cc9114a8b2658e3f93e0ea92af4a55bb6c16e7f18e755e90a22caf31cff5a87f66b4c13aa9215fa5595e589a62ad15638214daa4ac4d91fd9a2ad4adf103174715d66a9289f116c78e8811ec8b31c9f36cc311642aad9a2c51a2ad4acf) (br 137 (k 6 13 0x639865b9be42845946278fec737e2a9d2343f58e6c992a50d39a8459a6c77e8c721cb728cd94ead4aa90a5296a4ee2acd1a66d98e4f96ebd) (br 149 (k 6 13 0x639fab522a9d2345b93ebd08b34e4a4296a8ab34a5049b0c66aaca36396e27db66984f90acd2959e3f525454a56f9ff8b069af66a4693d2f463c74fd5a8cf4299a5286fcdcd352e2ba9) (br 161 (k 5 8 0x28c6393eab2bcb70bd2d4cd63b0c5a91f43d7a66b4c6694adf) (br 197 (k 6 10 0x15ed33fc519a681a36c733cdf0df235fa30d9a528b73fd7adb0cd5895e6f8fd2349f6199e31d6a1463dad4cd698751bc7f1ecff27d7b5b) (k 8 17 0x11b4ecdb237671fb1f03fcd57a5290a5a99a8e92f7ee15cd17a5a99a8e8df7e91731d039be748da969d8bd1d4cd295b64d515e693418645b34df276065e866aad1b6384b4ec5bb0cff6d8145ea3a2290a5a94a37d4b34e2a21475294b51a715c28851d4a52d469c549a2951516a52e779a454bd3f4cd0af69ad4a59e85795654b347519a8d22a4559a9d18eb5294bd02d6c7ea4a3f752146c73fcab2bc5a99ad333cdfe08ab27caf146c737ccf19e639be65bc86395ed33fcb71625589928d8e5bb6c6694acf37ee74f15e5b98e6f9862dccf3fdb62bc6db1c6694acf37c9da3699a4681d9c5798e6f8c719adb1af069e36ca32acaf13ec315ed31fa52b7c52b3c6d8d336cdf33c9fc97834fad93b36c8dd9c7ec7c4d1fa5a99a8e94b8a95d8c9153f63f852066d9a65ecf753a3))))))))))))
(br 137 (br 47 (k 8 19 0x214b54d5151a687a16679be6d8d45a99a8a9347ed548199e6fab633cdfb3975a4885b690333cdf56d6de08bfa948519e8d9bfc125f5be6c345b98e85a1e14ab76d855114752148d294cd455be294b567dcca6a6a8a89aaf49d214a5334b517b151a8db45f3a4549d19a8adcc9a294cd456abbb16a8a8cd3f49a214b54573a2d54d4d515b69351bea52161ba91fa6696a37e2a2f4cd3f49a53535456da1bea52161b970cf9a8df8a9352f4fdb686fa94854d51586cac6d9a66f86f99ea51d48a94a8d18e85a74b51174fd6e6198ebd29cf425d1721db66998e678a90db5293abb2c5be6513a5a97b19) (br 35 (k 6 10 0x37c28d9e5b9a63f4cd6fcf4699be31cdf32d3c5b852c35158d9fa6f8df32cac6697b1916e146bd2d4cd69a161fac721c7b2ddb6146b514a5ac6cb76789d0b731e9a4ba7efd1765ba9452b35be53) (br 29 (k 6 10 0x992145db7c6796e25d15335bf3d10d456367e9bf2b19a6fc6423eb728d8e45d0f31cb769a1631c7b2ddb628c75264a51468dad4b76785d99258a946493b152145756254b35be53) (br 17 (k 7 11 0x2645d962df0996796e698fd335be33cdf328b737e6f3d16e435158d9fa6f88ab7ccb2b16a6f91a37d3a6697b1909f618972dcc769a1e858c71ecb76d8a316b1b2dd9e0c7435764b962a52744ec545756254b35be53) (k 8 15 0x14acf2dcd31fa66b7c6fcdc5196e435158d863b6dfa6fcac5a9a68d98e7e8bb2c5be37e866516a4694a6697b1916e8d895adc8a92e66a8d8e12f1743c13e9e8f93e3f96ac716a3aadda685821e55a95237eb1c7b2462f5033654a4eaddb628c96a7a32a6e4dd46b522a5296b1b0c75aadd9e18658a34970c7205372570d5d962a52744e863aecb752c545255d588a7d5552cd6f94c5b9a66f82956edb2365bb3c66a2adf1b6698a5274cd454d36f8d314adf9bcf4a634cdf16e858b76d91b2dd9e2ecb76f94e9e22e61a7c7eb1c5aa36cf18e21aa5215152757661962df328c734d0f42c5a91a66b3cdb37e3217))))) (br 143 (k 8 19 0x27f2537d030b13354b36da64be46998db81e2c36d0a14aaaa4acd22f1525e6dc35be434b52148d4c94f34dfa2ca86a2adf46cfdd4834cc340d9a34d03868d38ab7c8696a4291a990d36fbf72e651a6638cd2f5b7430d336d0a40c668eac334c6997663a074f6f8b52353222adf2651dd49fb5b17a9fa2e85a066d866a2a588ea5d90d2054a4eb7cb512e8516a993f4bd32dcc4950a364b52353219e9fa2a4bb347522a9d6f97a7e84e59f0322e5bb6cc71036693a7eb7e9e6b0a52161a5a939668295324eb630d4e68a8e91b31cb737d178a8d37ecac5ea3a668cd6fc646389906d2ed32638ff33d6e6fa94679b269a161a2962a8e945215154753a40cd343cff5a836d2b559a64b9865795549552df66869add7a30cbb34dfa53) (k 6 18 0xb524acd045d76489b263a948d274cd879179191731ccf8db6c3359e8ab4c6393269925264a54bd9f0b0a331d9a5ebfc49d39679a663c0c5da7e1628566a2a22f154e9fadf))))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, true), (98, false), (101, true), (106, false), (102, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, true), (98, false), (101, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.main
