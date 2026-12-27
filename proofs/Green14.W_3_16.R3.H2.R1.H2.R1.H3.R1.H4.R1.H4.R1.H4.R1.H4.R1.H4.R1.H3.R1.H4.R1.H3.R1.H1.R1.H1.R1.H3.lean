import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.R1.H1.R1.H3` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3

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
    ClosedState 113 238 (0x40016000000000000000000000000000, 0x2a07a0000000000000000000000000000) ∧
    ClosedState 113 238 (0x14000000000000000000000000000, 0x2e07a0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 131
(br 80
(br 128 (k 7 17 0x12f14e569626b99663d14a7b0245a7618e649553b918275864cc3e56978c72a62e324a989cd4274ab0fe49956a929d8f60557638b71ccab6993925c73618a71fca966962950971e49d69894a568db0d462ddae6584f12315d6ed32ca9acad576399212f91a16c734cb75395a274cb589d40fa3db4d6e6b91746d2315729247396399a2a59222d5a85084a2e4c9cc794e48529c42aad8e31cad2c5164b922a5) (br 133 (k 7 18 0x5292b612a45395a5756a5285ab3a81cc85699281c28cab0aced95791af4d4f4b2369522e72b35d2b290b59e8ad5292724f29b2aab490ad35e53450aea92b529452d954594d042564fb1cc922d4e5246bca56a34d5a23d6246c7922d532514e5295a54c144a49f61992529630d) (br 88 (k 6 11 0x39b4c86a8c3a92a56a746691b2556a4e96e30c8b265a6435a29708b2ba1a55a9c3c9122723cb0d3a5b96f50d1766a3c50d9a9f) (k 8 20 0x9ba1a55c9445c5c51aae69c8c35cad244d29c863ad61254992274772d44091e4ea1292a8c92a5c8b34d4e25c659929d358b519284a74ea2aca93248ba46a73f8c72dca9275124e52b25647956a749cf487855254976b906154815948556952559274e4b707126c832dd86975a8b569840ad4a92ac0be1eb76384f18f0f6599231c619a68351c63aae9f9a72b3249f5385a9530f20c54ab4c9106a38d34fe564f992a7358a4d94618de8bcd4ad04f1de6a18902b51352d4c9a18faa73a86badc9b32cc72a4c92ac3265e3da9c9f3f81d495274590b24ec24479e586a301bd473aa4ac351b24a512532d464b91669ab4ab13527d8e56992a912e538fe4f90f63ad52613e1f61ec735c5ba1e45b4ccd324429164e9a6ab2b49aaa51329))))
(br 101
(br 81 (k 7 15 0xc34fa747f15637a12cf2c4618be6790e4b98e1e549156c92a5091a9154ac849175324e87ecd6330c475510f1bc771fcb133e3621c7f2c492a12cf3998e40873204c7aa9642a50913f295594e4a49d42d8227cab274a7589867d18e6094129c59948ab33ca7295922c4c1294c93ca130d04e94b0f17c9f94a8e21f29498c13f92530cab8a892a12ab2b59e45602d7) (br 99 (k 7 13 0x27c7f21e4fadca709d35c9f24e525388dd049dc951729e2a4ad1b26b2948e02226539269f22ed740616a91269192b48e0224cab4e94e29e7a27e16a510b5491a42d0d5295653b3427d0b4a5524e956c1) (k 8 19 0x48cc3068aad3a619cc4ea154f1565b94e54d134d50b52489a472724a24e7f5752d527f16e0e6ab21c9367a9e3f8b1a4e830953f8b65293ab720295992418de3f96eb38671bc836baac9354c6c1ec7319c9320c9f618b7849a22528ac954f13e4eb444fa770954c3c24633cb669424470f68121e91a256e4049f20d391a562124895694e2749f29c43d0127ec64188349d1b1cea64064689adc4fa0253ab44fe5289a361ad1339afd528b09f559168795a52962247454dc8124eab106559262adaf1b54a44688931fc9f5594a44d535b91b0e64046685dcc8aa028590b19d4c8aa164d55545e03130d635d5556956935494e2b67d26ca761a5c0fe8d4a49f2049313f0b5489f4e89313e9d13f4ba4f0b5683f92e4fc54932755643c8b45c9f1dd62c114a549823e923165791f55580844adcab8a8c385845a7d6230d4ecd)))
(br 157
(br 73 (k 6 11 0x2528ba5d6311e4a67ec3a8c4f64a86a2f4b1156192b5896b0f14a5696268847a8cad6196a558ef1b0c99496a4a5525293f5594e5fd5f9eb1c4d98e26a94b1d4e31d5656887e047d5356acf) (br 59 (k 7 13 0x43c43d2755e535b09d5b9865a9562dc9b25cc327cab35c5443d27ad8ae5b93eb121eaba37010c30fcab2dcd717e36ab92387d1c94894b0d2393893cbec6aba9e4fa9c5a8b58d8ab156a5106b529d8ecf) (br 45 (k 8 14 0xad334c930653d2f9e91e9d0479125794d9423c8994d4415d3d4e9d43348496a61a829d949ac94d1c1f487a5e832b91e1a2a92acd6a3851b04c9344cd13e40956a39a266aa513150c749d639793e9f92f23d4f4fe524d50d4ad23a89431658b1ac6396e8f9e89fa3a9c5395a28e45c3c974fca335c9d5b8a761c042c6a319e4e4952f45527a5aae23c3351ead0d743592ab2d4b78d8d7106b74584195ab73261e2254d2527d1525ba3c4794f8b4358ecf) (br 38 (k 7 14 0x30cd72dc4f98626c835b9ae1cd1f0f0479ccb5679ae8789e6196f1b0d1589866096a19e8f1f4894e8e28b08b93a7ea727a949395c62ac722a3a8c7344cd2dc45d063ead4ad678a322c61a9ac753854adcad2449d3360285) (br 31 (k 7 14 0x19a8922a9d1135b29c22e4e87a3663b3c4e9930110fb2d1c4f463a7a6b4e92927a6b589295c458e5264ad2b89ad398a89d1ae0249d0f2dcd713d4553a44b1eb61165bc9d1b1370f11e4596e1f56ac7678918c6c752d3f25c6393a8b5384fa7e8b1063391e4fc3c4de26a1a5e8e69) (br 24 (k 7 13 0x2756e489925496a56b3ca8a5261a8ea71a238c542756e64c0430d1e2f9ae3799e4f8b1404cf0de4f91e67a7471458ad26cab30cb1a6eb7274c1398b1404d71925ab3cce27e8b5385153b2927a94b3c38c558e69) (k 8 17 0x48d2b0c94e94f2912f5054ad68babe8b529c4eadcadb2925c189d42455a2eb648ea2a3b3c0c651a758e4dc1f59e7135d6a6898630d931508b28c972756e2b59301047a7a43eb6a3b044d93d5b95ac3324d4c553a2b4d1324cd4551224aa7ca5414e48da4e2752ec334562344c91375b93ecd04556f0f46cad619929d808419165bc9c4790d398d6279165bc6c459370f678a5a5d3f16a4ea2d4e0b756d8691a2631a7494a9c48d1b9ea1a9c88344eb643e52cf1522a4a730e52b8a7315639a43251551cd14e92951d4e0ce8dad454956c921e45adc4ea268db1d9e1464badc9d15ac98090f53c4e9415c5398a96258d1b8091b9e9ac38a6e4a4d74e91b9e8c38095ca5a9eb1a7e23d7f53d3f8d8ce26c9727c8d87d1c87a4eb1d6c8d8b54588333b3c27ccf93a969fac627516a719e4493d538a7949415c5398ab1cd223)))))))
(br 164
(br 59 (k 7 16 0x4942d76551c5169f5394a730f4dc53ea6619472f45c58d5d29cc394a832705a9a666dbc5b9565a9a663ac67f51cc394929435261aeb531d9e504c730e031b2529389d30c9351daeaacac69a4e5a9ae4e94a6899e30d8e2b5930b) (br 73 (k 7 15 0x2a74b486828b892d0636a1a7e496569bc2c928aad05254e64251d5b8bb3c4d6368b91728321bc9214fd3545daf3d26a95a1f012a29fa42b1ab2a29520fea295660de4a2e7461982d74374a30cbf2d4cf43867ab2a9c94952d454f02a7cd42e95745ab957545454fc5ad746496aa9298d75e5414de7b29) (br 45 (k 7 13 0x416422f2a992a1b0b2fa43d5d49d63b2a4a9aa8b2912f49ea624e732c66334e3620e96cf073d1a56418d61068f1aea6618cf274c36bcf485a528da57010c3224a7948a725cad34cd11a64bafc569465fb0c8da6e94ad6164dc97a4f530bf1aec65cc534369e6ba4f1b24e41937b9d2d9e4a52f4e52b50cd75560285) (br 38 (k 7 14 0x595814d5454e94f294f49e8d350e5ea9a8e4954594955a0a0acf0995a9a64e94e34d5a2372554c2c1168a1a8aa3aa6aaac044bd0d4950f46d2767aa22b4b2a8a9d17d92a8aa916754ad65230cd7264d133cd329cc72fc94a82a2a4aa9252b5859455560285) (br 31 (k 7 13 0x15a24eb1d9493cd5454e92753ca492a5e9392559652cf14e609295a89d4155256c2cb3a82a3a0a31c53a98a761cf4a0a169ea6a94a3695c041869d1d47f2d493a9e5224e8d9cc4322f6318c4ea0d4324a8db4d9e31c639166895a5faa497a529bad61661545425395560285) (br 24 (k 7 13 0x11b23747bc92f3ab1a46d27b2b3c4859e61a75510c7324a992a4286c2c2c8922755264ca4b292a4a50ba2aab0127a2caa2a76521068bcf55f54d472a6a1cbc92c15296784aad49d1a264a9c94aa469ab6164bd354ad1b28ab2ca60269) (br 17 (k 7 14 0x5ba5c8b31ccd13524eb1d954594a741cd4319e364a52f93905878ab26da663b3c93a52a3a7aa71168d8e6639a70b12fa2b0a2aaea3aa6aaac0492acaa2858e36a1ca5374e5270cf2f6785158729505054e92549d514a54e13ac734ca7146c318e618d169afc6394e9b92b94ad6162536561545425395560285) (k 8 16 0x4fadcab6095a4d4b188993d95454e97f49d4f290c34e94f3d13d90a7287941929255954594a4e49d4b50e5ecf03ea7c812449b264955a93a2d54e5e5a12a73d4a49d5491b25cd356c2c9ea729a9451d535596524a63695c044949534a29d954529e52040b0cc9b292a0c37950f0aa2ca5054e850d1764a8e4f91b56e1f29253374e43250f94c9ca9a4ea5a872f678649ae3259e45aa4d1146ad0974e8d32455a1bc9751b0c639226192e69afca0a6e50d2b94ad6160611265365615450bf97a3655a8309257395560285097de47523693d959e24ecf4eaa2324a9514b2a8acf13a64a567f1d454a9e52274a5324ad2fca9252b585965425395155580893893d9493cd5454eca43591e53cf413a4aca5214956a344b5538d35689d4a5530b272929655065e4be4e9e92515b6551652cf2729aa522ae3695c04d215))))))))
(br 73
(br 178
(k 7 16 0x28aa0a7ad331c55e86a5a6e9f93f52d5b8bcd50b4250d43d130b56791758a2a52d374f61684c944368282a2e2c5695466a9f8a0cd67a15a64d056192a131b24a5166a5a4c9a0ac231c9f1f543808d79ca1287cac639ae679a60f24ba957e618bf1dca733c6999ea322c97568ad2aca54e844a8c9b274ab0ea1aab582274a55887d0b29ade456cb29ad0d6b29)
(br 192
(k 7 16 0x29e4a50142ec6cfb26c725c4255163dbc5895650ca35a4cf54f164ad39df96fd2939b8a12d32168099f4b16394a168aa022fd9f1b22a4ad1b14d0994a9aa3a0b0f109101b48eea999f7d1355a94a539d48b54467c958e26f2142d0d26f151871744c9ec952e30cbf33cc7116a98d9434f4a1aaa3ea1abf53c2c9fc5695653a3c5ab3da616b29404cf455474161f57)
(br 199
(k 7 15 0xa9a8f2943482a8f1542ca1ab6a3a7e9cc5d1327f252de9fcdc2fd0d1dda72b0ad94a8a928919fa6e80a571b0d794c3c50d3790a8a50e529ca562268db1c9734e4a4e485c952bc9894d0d3d2533f4dd154e52546d2ba888f0bc7d252c718e3e9cc94a2e9746cea50d1342d1717da1ca51b4586bca61f57)
(br 206
(br 171 (k 7 20 0x46d09549865f9564c94ac7304b52c49ca02d326a94a5c455354a58e3252b8d9a72514f45d8e399173fa963e9624be4c569825a9d49a9354b92169a375111545d1b40682a2a7246e6a46e528b2b256d2b94a0b0f) (k 6 11 0x4aca1a2e34e6e2fd7f959478720a8ba1645da651dbc8b8ab51e4a95d2c699016392b51d8c8aaa285a0294c6caaa96a2ab2a791b4de52a3a0b0f))
(br 213 (k 7 17 0x4d5394a46391e22e9a11e3fac4b24be2c4d529497167d1294b91b44f3658a9a23682c55172c72942c30e5253a179b534b147917495214a4fa4851b5349bca50545cd77927ea2a7251d0b95a6b5514a4a56255c3494a568ba16d7101a88ea45a4a2a45497e53b1cd343d1e485292c469a1e639628f534949f6f24f5394dd2b12bbbcd6aa274c12c61a4a50542daf57) (br 220 (k 7 19 0x9ac550d252a3c84b1a7f1714358d45949558ba0a9aa8f2b2564567e1af294552b4161e4852bb7d4c20aa3917154067eb7ac687c4c5898b50e5280c6cc3921b794353d47b1a370b17e151a1aaa6bd85a940471434b18b5398bca8a4a7d256b1a4b9b6393f50d0b44d1622f435ac9bc2c82a2e9ca6f134b90b4345f68717494aaa52a1a1b2b6985f99f4315255b3658a3d0d8d90d4dd1b4ad134161f57) (br 227 (k 8 16 0x4baa49f2c4a317e4f99f8b14d7126a8da42146c31ec9f54d1b94a16751294ada65194553d0945e7e21b2b8d97c42c9c93f1551cb14793f46c973589f4acfa51d0b33f1651d0baa91b86c94898cf9285fc54a790a168da2c8d95b4ad0d35e524a555a3a0b0f0a796d1b52d636394d399622c5a613e692152e14f2d8cf39ac6c752c4796a3ea1b1b14e42a5c3ea1ad3928588fad32568ba4a3eb1c92a5f2631c9d3043ead4ea53d4329e9fc953d4e492cd51b458869af294161f57) (br 234 (k 7 14 0x9aa2e58c6da0c54bc95223e72b11358a9354e48958d448b8a7a274127e6a9cb3c44e6a95a3701282a3a869b8d395c2c6ba1a58d6d514da34c731fc8b54c974fd1bc593f2a70f46ca72912b58d1b2a743948cf8bc242aaa7a7b4190a6e1558a94e67aa29ed064a9594550d3d4fd1b4dd2b858c92b49ec85394ae2e1254dd8ba9a168f4acd727a57e8b43436522a2c9515994e52953e6b57) (br 171 (br 66 (k 5 10 0x2b49b264a52ac539864ab1c5694a9d1174a43cc954d63a3687916a90fa22b29a1aaab5) (br 52 (k 7 20 0x1525596ac725c5a820c5ea927cbf29cb5638fe6d5a621694b1cb534c7fcd8d3589374d5294bdf48aa564853722f2b4d6fbbf1374ad39bea529aea41f56a25d5a539d44b96a53d63425a7252aa404fa869ae8b10d94a0b0f) (k 7 15 0xcf34ca72fcc7286aaad464c5b58d8ea592943516699434363687e6c5a9f45ad342d57e3b94e47ac4539a6235565697e6096a3262dac6c752c94a1a8b21ad321b1b43f362d4c13e8c72d4c3a682657ed32a562310ab2b5826393a0669290640a0ac746d0f22cb1549431f56a274c718e8da1e45962a92863ead49a15))) (k 8 18 0x9fac68b0a5304995f9565396a49552c70cfa5ade8a8cf9cad2948cf1ec7123cf24ad3284b4c2d4c734e5267a02a31295fa02639354a59f1b19e80a9e43652a694f4a68e82c3c46c61a273528b535654714f0545e2a274ad2a4b59491746c4fca59e2fcad1d5558091b858a723d624d24a8a8c79cad25a859948a7648a733d0b4c94323c7335d5216b2984863ce41cca44eb248aa02aca729914ea94249a150c72acc9344d327cc32d4a78a9635e56f43d1b45c87d6d621b49296b632a68de2c534242b6f24ed16524d52b46d2980892a2741515374a41fc9f1d58f2b859254a59e69089a6e8dd055951d178a91b67a0228b25484b18e669cae162a661de4a9e2c5f8be2b587434365285))))))))))
(br 66
(br 185
(k 7 13 0x28aa0a1aa1a264962e8db3c1334145d6a4e9931522f0110197a570b0bf2ac310fb5d2054a6191b22c9728d5a14e590c4815756a4e8bf3361b292528a94f12d4e106539aec746d0f22d5229ccf35d5a28e8097735d9ea929c9734d7e13ecf1d50b246a735d6a29cbf2d58757)
(br 192 (k 7 12 0x115066b19a641a9c8098e68aa433ca766ab424aa925cd39488934d9e80a2abf19e94a1658e2ab50d331d275387d35d3ac312545d9e2d5178a9254acc985a022ba40a9487a4e4b946ad33218aba40ad49d4365365) (br 199 (k 7 12 0x19a27d4e3aca4324d32b6529d17e6196a3a9634ad4f1514a569525ac2c1cc8363a8e1ae531ce36878ad274ab2d4c769b3c5f99a6494156c046694a86a2a324ad30d473453a2d529544b1d1d2b5389d334c94a4a52b4bf2d61626e87ca53926f2525285a832767866ab4c92fc4a5134e54a64b1e0365) (br 206 (k 7 15 0x84a1aa0897a8f39416268ba365c579425414151792b3c4e4995e56a44922585394e993151866494a5f95a5ac2c8ba2a8dc045750d2054a61840b4d5a434312053b2918e459224b9a6a393a8a8a7c8d6334c835389b13a53b1ccf3455225c90a72cd5684a54744a022375350d9e53aa49125c94a024a93268b4d7e13ea72fd8612149e828bb3ca0c5454c2d6b57) (br 213 (k 7 15 0x202c735cab152cf25cd1334d329c404a7669aead091b3ca7548a74892e264d129da6bf19e539aeb530c5050d44d2746d17678a0a2eb52729d17ec98a9715e569586164ad39808bf30c4b98651ab4c2aba40ad49d4365365) (br 220 (k 7 14 0x2d4c9272a2a8ea0a868ba36cf2729d24e95a9c4e99a6494a5f95a5ac2c8dc048d986569924e8714042255a5a99259cc86259c8f4084592e51ab4da28b79aea1b2928e6992a4b95a6499a2534328ea8c8d4e4e8c73442367f5492e3aafcc30feb528661a9e2a50cd345c69a6ea1c6c90a72a28c7a0c8d9e29cd134ccd25cad12753b0c94ad616334c92b60357) (br 227 (k 7 14 0x86a828994192a2e8db3c409a25f9225a9931507d95a370117e56992506f25aae2b0a030b13a54d4d5054511e591f71615a5296b5d1f43116a669126495a591b6f2202811b68686ca44b95a22ea3c552333d0b406aa4ad2153d4d52c90cdc92d049bd54fa3344194ec718ebf30d1e14ec72faa934469a2aa3a1667ad454b2449cd35396ac3a185ac2ca1b3d016b8698e65fb1e1b57) (br 171 (k 7 14 0x18ecf2449734d472746399f1512b91ac669906a7136558b39069d29d8e6b8c746d0f679a245aa44b8a74059aad11b14a4fa8e89404a9a46a1b3c45a9d524b92940495264d169afc8b87f4a61628e7d50cd76789392f4318e40964699f54eb50b58a94e1791a91e3ea9d3ac3) (k 8 18 0xcf29d0b16ead2ac99344a330c61b244c853ca5254e55a5599261b3433d0b29d4a4c8c364b1c85a1a409a29d08146d17678819492953895ca616b50d1244bf2d4c98a94549547505172a641d2d1b678a7294c92fcad2d61646d2b809431925296453d1e3ed74569b48125666c36525b14a14ea525d6e56986648d2a16ad2acc930d9a19e8594ea5264c96389499ea3a1785204d14e89bb3d1542d6a0c797a4e4095a82a368bb3c40a74a717e5a95b0b257010fa2c8da4091e1b481a1a1b292d81c30d5a4c9292b4ab1fd4a4a50514394ab4ab324c3668d14e88094ea514ab1986c91029d6388bb3c754a494c2c948a693906a75a8fc5b94a34c9f6794e5589d404a32950b29d8e4252942ca75a8ab64856a9d8677)))))))))
(k 6 13 0x12e4389b67b345899e9f29458aac679aeb512e48b245895651d3ec116a236cf5591ec71624fb0c638d358d2330eaa34f1634cc33e891b1c97334b134e1aa7)))))))
(br 133
(br 83
(br 147 (k 8 15 0x1494c455692ac84baccad30cbf95f9593ea7a62bbb0a04548692a6c2a296320c5b28c4faed8b17745959310c33f8b34f9232ce7e2cd9f610bbb0e2e7a9d15b32d463075f9592b32ca64f5311472b61a46c72922b4cd2a4a1142c98a659a4651ad450996a5255459eca46187f0cd2316c976599e4592b2144ed244ec444ea852d5d9622851132d9a17658e2c57518a314cc348d8f0d27e379464b86713c97292a78be67a8f4627e2f99ea3c1865a23751e42ccb53799e4fa7666324a155cc72ee4737) (br 107 (k 7 12 0xa930c6793a30ccf2b4b324e96972d40ca8aaa5928b2529b83fa5f3320cc3428811ec572153727494a3d4223c9ba1b2f2a65a4a48f4dd0d88aec1beae4df0e9782dcb49521511256a161896a2250b0c66286c631842a3c54a7d26c7) (k 8 16 0xa5ac6cfa3c9f2468aa5a90a62ad869d95115252d95cfc30f0e67ef630e96b1943187672c669a2b2b56e7f5f11e95afe4d93e30c9b9fd5c34d232fb661b895cfeee27d37370c752cbe4ac86a5263ae77f2cd5b3f8a1ac680b1cb1a2c59aed3726f7f4792534d3d4ad214de9e20264ca5214b469cde7f1713f4ce7a929a69595758d3fc58855252d86a6e50d5b05eb18dd9f62c18d5b0cec6958a6cf9466992c3367a4f68621ac9ad91152656c314b50c63b192d51a6d8f2f1169992e6993f34ec25d8aea3869d6994a143b1dd2d4445762e5e05f33ad697a52d32a488a5abb9b92d44424d4a4a962d3868931a625d26a50ee4989364a64950d23cad491aa58ebf29e9b911595494b4859f8bf26eb52c5a60a697a1b1116ccb10d97b4cce52c2b19248aab33196a320c58b4d2e192a92c4b54593f55d174dc9ba2f0127d8ecf)))
(br 80
(br 107 (br 90 (k 6 11 0x136c7274898c6429fc1025912692bc87d17475256712b65227a8127a92e15498495221e8b6190f1fd4abb) (k 7 20 0x23d375f48115392911a8a7a8093a4924a69a488b1f5114489e9d4a5165c4c96525142065e96a26276568527aca9d443e5647a37052ca96c9612bb27c9b05292459425763c932b332cc91551d525414a51c44ac89a4a1576c70fe5d8ad31c8922c40a5abb4292aa9)) (k 7 14 0x30c2591e4256f8988f1dd1361aecd332c9f93629e8f988a52b4b165845d768f32cd39ba570f0d343d2e8721f2705a9dc8749e5615753d275d96212e813da5e7726e6e479969f1964787d1760a27c7d4288d4a83593a3f93249cac959dc3aa6d6a24d4625f2b50d1326d4a26c4d8eeb5618931fd370fe2988e2fc4c8ba1e9ba3d76c7))
(br 150
(br 82 (k 8 16 0xcf0d644d0d6992954afc5fa564dad495854cdd2931d0d5faec64ab40fa45d649bca45f966c9425762ec94afd6a2fc9b23d8e519dc2fcd75d86998ebf0875f8e2419aebb25240ad4ad4288c638c723d7e2fc5ad1c34d7f1b154812b50a3113187a2e23d0d4c62626286a02bf2b48f9b8c9afe5616a83193134ccad6b89bafcd7a196c22d8e524a99b88f17c8b8b854b1d332748b2b4b3152bb6b88f35c6be14a987a4c8da7e99849aa61e3984da7a20d135faa4ad4b90f51909095294f5514049d1d58ecb) (br 90 (k 7 15 0x4ac49cbb6ba8e9fa1f530ee87a2e812fc1dc9b878771ad0f67856b3c872ccbb26dae5fcdc2a65627aaca9284a7c7924c49a64a95f861a5c87274933b96f2154b25ca94db1cb9b1635d679e93d52566989479ba871b0d7c29025496335e7aa4a8729) (br 66 (k 6 11 0x1ae9d13a49b444f9a226cbb67996a928c2cb2554932c7146c30b2934506a6b491367c049ba8729549a628ea924c975dafcaa8a926e92d6529b2892a5359ca8eaad) (br 58 (k 7 13 0x15b4916ba4a658745ca1a273326e8696359445091660d29d5d97e485715696958a23551765f9322fd595a5295898256e54274d35998e0d29d5d97e4f48150d376085de657156d94609491a49bb24995696325) (br 50 (k 7 20 0x3dd051e4588f22d02083b38923eb528791699d953e22d2626e80d96ea13d4ad43b28ba49c2575c2aa454a4416c5f93e4d5484d16d9e6998e6196649a64d101a6ce4351687d9576658a960986256198936559a74b6ab226eb8937d4a02a92024c98688e252926e2a67b59b2965c2959baab44f4612c233c93aca836527a1c97552688638c249aa4c130cb34c9856342a6c2b8a824cd955b25) (k 7 18 0x134591e481aca82308c4ab26d0ba819eaa4568941ad2b6c240cf46154959588256e2975959e85d8093d94aa494b04b4a5236ac4808958d3494078a2069a9d152c2a9234d325b595348b240ab68a26e8091630aa4592047914122d52c9264c11ae9ea869ba750d1615654154932265411035956c96ca102288d29d174213655496325536aa450a2aecb34e96256a4a55))))))
(br 136
(k 8 16 0x1554044ea02d13244ca6668ab40d2849d5654e99a335225693742a2abb1662ee6e89ad4255714ac9b2b58227cd12b57634c972ec95ca49bc6d6abf29e4a51b5fa4e658346cac2aaaad1a66899eb51492556a68afc4c53e4ba5e5f91ebb9b8ad2fcbb808669a2b532cc9262ad304bb26ebf95c3c24c4c61e91a6e9b95937a189b1d62643c753b9090ea338934f89387ad4c95f93751976c713349d1b455665955a12798a7b2912a8aa7b1b12a67cdd6a13626c97358feb53258e10a2aaaaad0c74bad576d7)
(br 101
(br 99 (k 6 13 0x43c43d0147936518f61bd0943c46e1e3fabf2549aa41fc5328c935492a9f11314d3e51926cd13e21ea984a2e9d12545d0987a7e35d1e14ca3274934fa941d50f4054a44c7514c932553e27d82bf) (k 8 16 0x4e92ead0de3e8a3928a360e6e95b045192ec3097619fcb112548e8aa4a7e1de629ba3c9b826d92a933449966c130c37a9e9f93a87ab4a54b89d2950f1714648844a8c91568a36491b29e93a8c7f2456615c671672745d521f46b06f4954645d3aad4bb3c25c80a6ea4c3c1942f4dc7347c6d2712e4dab55215aa94f887aa54a266cf1bc9f53d1b1fc4ea5d6627cad43c8f6189753d1b49d0f08d20d2e4093649aa456a7c27c3f13c5f53d2e27aa7cccfe07baf8ae7f13d4f1069ba7e4e0913f89e4ea6f4f8dacd82d721a106a91dc8724e3611e8da6ea92149187849e369491e2baa4fe2b5091f49b0868daa64790689aa52ebf))
(br 73
(br 107 (k 8 18 0x60ab4a52cc4d9164b966a9059d25292255a5490f4e89d52aec4dd0f495522957e2a576c72fea39334966e4ad374961fc70a92949d5d8ce2ece64592e24b4730f37638a52b4a987ee445d374565290a4a64e562ccc32fe67ab1165492e2b4a92949d5d8a96392918e94cc5154961f9d0a52757651d2e4958e4ad314de1f8f0e65492e2a4a51529d5d8a963852ca5154961f810ad424a92943891e9d5d83f91ebb33823d7737398bf4593753d2e2a52b4a537639374554515282cad0187d945d98e09d2a666b3294548d2bb3f8c71fede4852ba78ad30c4bacd3e2ed1e1872b4de1f57) (k 8 15 0x8f05510cc146d766987d264b54b86096b1b4ae9337137478de4acb52ed7e44d374f8b9cc44ae5337b792b0e737af89b1868f13689cdeae237491365fcad1355e7ec708730c7f17d66899134184dd6a69994c98be574349ba1b735f91e11e4daa4b52ec3aa4a5a976bf63c5c5fa8ea7863dccbf1ac9b24a8da2e8f137572528dd266eaa9372aabf998a78fb29809254553317f55958a3a7eadafd4f29abda933717e26e6f8f4ae630f))
(br 66
(br 171
(k 7 20 0x13343d3a478fe4b9226494a4faec5dc5c20c2246950d3a4895ad75db3c20d2b44d76d111e8b90695a26d3136cd0bb23c952b4896b93668a2e26e8f26e9b67aa44f844a3d2b1329b35d52c721e639ae554d750c8367ad44e99a4885db1d1b5a95ac3)
(br 185 (k 6 11 0x12f4cc6b91b3997f69aa73728e9bd0d1313750e5301099a94cd275295dc34a3a6e24a8aa032f4dd0f63a2e27daf2b097c957e4969e496866b89f35e562fc9126c95264c3869454366f49) (br 192 (k 7 14 0x141585294cc8d9296989b51aa73725284d0c8b98e45cc72c8c735aaaa19af2b22a84a4b1309d4a5762949b1a57f0d25284a570112756d7e17e5a9f58b1648fa78b56b84e9f55513ad795925a1a6e30a9bca5558085157663a961b49) (br 199 (k 7 13 0x93d052f4cc3b9a6a989b99cdc4ce4b434ac5f682b0a1292c4c19e4fab4a943cc72fe5295c04294d1275295d895a6692a52a526c995fc34949125a92e618c3639462fda619287b4b299b8b2a8ac2ca509808d795844902bb1455da961b49) (br 206 (k 7 15 0x35d274ac8db1cd12a669a5668a262a491274d147906112a924497295aebb10946c89a028b5491b31d4a4892e11245aa48d2449721a94a12a55d9a229499415a6bf30c95869cdd2b94a0aad2a284ad4252a9264b55f9362eca96b8c735e564bd474ae8642454ca60213aa8ca5052d66e089244995fa961b49) (br 213 (k 7 16 0x1552ef4f25ed709f28ca61d936478d297a8a6bcdc4d9068b8c75faaa6bcac585518aa9a84a4b130ad94c04112a53449d4a57611248a949b2657f0d0a7c951eaa899986c5afece51d2741936495ae4a4d7555454166e2aabf35e56112bb0d35f98e4da961b49) (br 220 (k 7 17 0x9b93731ea28d937c4af2b89335ed51b091b54683252de4ec244bd33899aea18c99ba57151871a52f9ba8650d1731e572951418ea9334ad94c04275295d97f0d0c7b38fa47aaa4bd416b893ebd77a792fa1869b1d29959295a541556020d29792b299b844aeca52561b49) (br 227 (k 7 15 0x1414cca2a9aa0ab24ccd394cdc92a8b4f50c8aa122fd1731d4394caca0a1292a9b1328218ec9aa4cd2b653011295d8a526c995fc3459c7d23d5565d5b5f9416ba9e31cbf35e56a18b398ea5ca541556021a7299b8bb2961b49) (k 8 16 0x2264db3c8f45c224914aca55d95a6196ad712b44d526196ac723621c8f2949f5d92523d134351611ea52648b2b5a62949b2a4996382cca4d15aafc97a669588da9699c968631cbf2d66e2b62617e6694356ca6022eccd264bf868fc23ccf3448354976106a95f9252572956941425295a847aec11ebb24a89a2d52639a6bf30ca0a1294ad494ab4460717e21abfa7886afe862fd0150d064251528699c962621abf17ec728e562a4a525cbb19252a74c32d4ad6b96c28a97cdc8318f134acd75d863a94d1264d35f9595c5795a54d505094a56a51434e6e80a5729569dc25263d9c949f497a3d5556d7e23cbfa79831ec8dd05ae136c72fcd74a65645d2f4ad3fa19672874b2cb4125667c26025052f49c9f9a6a8ca66e09f44902bb0775d98ea52561b49)))))))))
(br 59 (br 178 (k 7 14 0x1334bd1546c295762ed8664b5c5d93e64c9ca799e4391f171a70f0b5619a6c711a4891e20cc34b8975993e649a227b1b5bd294ad375a89ea6e95aec4ad769bad4d13253a23c9f33d0f698b55187334cc328d8f49) (br 185 (k 7 13 0xc3059cc5258da6eb51669d052cbd5f6ba56a393e678bf35d2b879455de6ebb0e669986c71864781fe9eb33173726d9e4ccd325d154f8c5906b1a9e9f26c9723e1e1064b9665a94abb30cc96b84599eb52ed8f57) (br 192 (k 6 13 0x246a9a673726c295765ab5c64c9c8990e47a571743c4d94ac7166619325198e6896a17664b5cc72fe564a553415699e9294ad3d808a528c9499263a761a4f5291a469d166f49) (br 199 (k 7 16 0x14f56c8362d7758c9b1534ad1325cb330cb52957667992d714f5991eada5689c5c9ba8f0f0975db1c5698627b1b1a7294dd6a2d4a52cd3a518c328d8e22e97b5ca3a5e8bd3d3713a5193f2b5d85d992d74ac9f43d3731e4f49) (br 206 (k 6 14 0x1a68dcdd011764c9925ab5c5d9932722695c5c9ba8f0f1375ab1c6188f25cb327cc9345761ae9b9663391ebb34cd13253a132a9a3731425254dd6a1cc6334cc3638c72cd4749) (k 8 18 0x2cc69a46a9a673726c1bc9120c972cc48ad4a55d98664b5c274a51fd764f993270b7c4c89d3d5b4ba571728a5aa8e34e6f0f2569b99e5d94ac714a4891e4b88f25d664f86758c8b649a225e67a1e2954192a7b1b23645aa3294dd6a1ae9b91ebb0814249125c8f27d76b3344c94e823e9e9bb3c5f9770f698bb1cc6334c4db0d8e2d4c72cd47490b326e9e62c9b9b84e95a52aec5da02c3325ae1374f27b134ae2e4dcb551e1e256b5638ad30c2fd0f2348b244975693e648672b54abb13327dae2a6bb9b936528cf25d271224cb5d669d2daaa8814a64a54e7a95ad469986c728e93b918b26e6e2ecc3325ae44d2b8b93787895a6e67ad44baed8e23687ad48b274c728c4dea6699375993e61946bb1066ba6e4d9669726e730c358d764e8c363c9e93ab)))))) (br 93 (k 6 11 0x308b62a8e68f0734794320cd745aa42a8ea9111663ad44188f569929717ea1a6e95a7c4dd4347a569d) (k 7 20 0x299748d4144b8ae650caaac04955f93e23435255ae6889b266a191e31afd9e19e46a550563aa4d30ea1f49489b9ae7aba9944513d4a4ca22d145d54b04609ae9d30c46d3f19d7e12e7560847936c333d3a122bf4dd2b69ab412e61ab5ae27c4b93ec33449bb1d362372554ca9cf52b27ac727b375f9292043f92ea1c6d06b5))))))))))
(br 135
(br 138
(br 155 (k 7 14 0x1514052951cb19a7174145a8d767531948b12ecb58ba0a35d13c789b264b12d702932a2aaa7e4a4b9c5eb620b51555392d5250595aca6a6585394a50599abc49ea6c1ac64a5534152616aaecbd7d5ad8324d5389d5c151576c698c953394a6a1479ca53338bb2cb593554531554994e56a4e561297354c5a256e2e99c442bb69aa9552d622a28588b2aaa1a4c992d12d6a25a58998a533b) (br 137 (k 6 16 0x4bd2b4e44955197a149fc8d3513135efa2ba54b1f1631d8b35ede4d6a6564c9868c95751f3b2665dcc735d3351d314ad814ee6a92a4c92825739618faacaf244a66b7304a93453a8698ecb) (br 149 (k 7 15 0x2dd5749cb9a7615e69ce5995a6ceaa9ae98d142bca928f16444cb16a8babece2a29dad4c34ce6228cbb22493324a96bca44c56e325ae810b1254cd9498933532b49930d099608935496a388af133114390d64b1c32c83ab8ee93865d550d8b90e20d3b1dccb63845d333e9dc8926ccb5b865a761f5465db0cb52529accdae9d) (k 8 14 0x1332a24ee529a9293255599b2c94a5e4a666bf12999992d71334fd5d9d926aba2258c4ea1a94ccd791535d0a6b9b0c9da0a88b45962d45a91b5d16ac3223336b94b24cd330d63223335fcc4989a66498e4bd454d533435315f8c70c98698ebfb9899abc85446ce4fc59e8a86ccc58ac33509d436768897f31658a32bca9325af0105cd524c96a8516d7e48d2f45c9498eaaa624cd7f86afc9fafe34ca3ad95bb1897d6ea68f57894afd7f4989face8f434c707d17552669826491242ca4a2a4ea5a7e9cc5d964bdaf25))))
(br 148
(br 149
(br 88 (k 6 8 0x5a9873b1a661936a113a54b2c2ecde8b89524cc15a986af196284de334c12ed6a3ea7c30d5e65926bf) (br 73 (k 6 9 0x2fc5797e43aae8bc34658b5638fe43a8428c329a6ca304af28d9b3d9331830914a4d9925f9f6a6254c913aad304bf15abb61b5c136c3638ee438c34cdaf31) (br 128 (k 6 13 0x3590d5153166adc1dc6b5baec5b946cb3242556e3fb0c5ba1c3e94a8ba125d8a32ed86c709526d8b1ad0d849238ba6632d86af041c254a4a95a4f8d699a1a98986bf) (k 8 18 0x2dcd7278e654a74bf17e568c72bd3a4306f50a1a6b8fa2dd3a1a5534bc375b0ee8b90d4c56e30dae5fccc284d72991735d0d228de3e93345c32d6e4190e6393f6f13e63d2c508fa854e44f98e5baa53a5716e5695230c8321c56d336bb1698add3a610c15b9923058e45c6f578a51f4b7304ad2a57e4cc834f84f8e76f2768898463a144aa6aa2a229dce4a94e9ac1146f1f4bf306ca4a9171be6a324c1929171ae21c9f39dbc5b9844d9064398e4fd2c854e53a751526598222eaf648a95f81dd6e4fdbc5bd2c5b9433916e8519660aa53a7f13b2be1ab38af204a7a7645d5e771fc9f31d420e6771fc52952870a34ccee9f3e8af21d5a26e699827731cc2952af2f84ea8c528a11dd3a7b2bc7f2668914661a1dae2a450912669825690e52952b74182a50d4bd0aa495ea527d7ebb))))
(br 155 (k 8 17 0x58c5ca7a4b5b2d435d764955945ce61cd57a5dcc3da9635cb5c1b46a308635ccb679461ed26a3b5ec187b2c4c4b068898924e2f654bd57add8c609625089b5aa9ed32d24b702bda4e9fac6218b19dcd726d4659557ae873142d328c931269b176589262c4933eacebf176d75a8b2ae669abaa8a9635dbd6beaf5958e4b530c12fc7d4f84aa7d4a292daa96a628495588285673b9369f25aaed4c96ac56a14286a9e349829b27f7319e5317c304d34d9ac5796260ae6b0a9ecb0971ac7dbcace86afc25cca228455296ad7b28a7d95ad176679ae50e6cc19a6b129f5392ccc518a4a8cb4af753574fa1765899e35e2d3135d6b3b) (br 128 (br 107 (k 6 12 0x7b2de6a5195e3aa742a8eaa126ac4aa450a5425a65515955487551543650ae2288b3da5e8b8a2cbe66a5) (k 8 20 0x2bcb12dca9b24d331ca290d28b31d19796bd312c6b626aa294a8f28461c346399a52a8b314d8519868daa691a8e8f1770d28b312988b94c86a629b2f8699768f2f6b1a3691937791770d18f313b8abaca2975e8f1770d26a52a8b3141d3c29612698334a14db0c91986c934cbb18645d925d94c619a65d97c6197683a7e2cab8ccaaf5b62c6198e98a6c51586b2aa65317cccaae86a6277a7dfc4cd173b945cbafe16f0d5e58b18e7d4c69f730ad30ca334ea6c1af6b1a46a5d9c9189dadcc92b4af28eca15a22943651d4a5c49334f851cd5852b6a522f455884b947350cb4561b2c41a465792e63976149a610aa90eab1255162a4c9294a62a4a53096743531998b2a8aa915bb391eb0a1aa52561232586bf)) (br 134 (k 8 18 0x33ccd254a52c4c93046094a2c52a448951d8a5dd8591d4c9ad95b61cc10e89727c95294ca18266adca51a6b115e934d8c931cc130c932a6bb298b126cbe2ec9f2c4589269b3b8b7162528ca8f41d3c246adadcc722eaf294c14e89f324a3678ab89e9b1dd62cb0f21a8ea3e8579fd2f14d4a4a87d1949560992bf039a9a24c895da74af328aa4081e6cab725cc7161b2aecaf3aa4a4a9921847b6241dd765f99257d4c8ba4a57cbd4ad7) (br 164 (k 7 13 0xbabeabec4a5e61d1453c9b6b8cf2bc935fad45f6969dcd44bd5344849b5e516a68f4c69eb38c12f2ceace3ea257e24dc128d966b87b55cd313354d5269afc4cd5251b2cd7678a354cc0a8aa7a62bf0934395e508b6bcb5d7725) (k 8 15 0x2bcb196391b2c15b7f2fd97312622d73529467c9597615b4a98b12ec9347854a3f3a24cfa6547733ca3658932bc9ac44ab8f6cb98945b68b54d454d1e3ea623059725b0dcc2c55e67a2229545658c0aae85246998eea9abc518a36798658b2e4b670ab9269da74bb61b121764ead54597855d4257aec9faaea9a4e4a44b5c4bebabca66624b15aa8a2c68512e47a62af2629309e31da64beae9b2cac0aaed72ca272a91658558b2e4b5b088df72aa693f1766ba775d5a957197232fb3b9a9575753f59e8a27d531af54d1e5087b30d5355dae98a4c3248755d65479aebb07d2874a1978334d57b198538ac64b4f))))))
(br 128
(br 154 (k 8 16 0x13335c4edbc398619d58f5d25c302a6dbe9e32e669b9338b93397a622753731c529f44ca853195d244ed338ba62a98cb54e4697d64196b72c4bf2bcf232eb254c59a4de44ca5612e9d5698e5297e2932b6055d25d5e1472b13b1323cbf5db245094a6992e23d46578d11146112d89a564b4a12bdae1dd11659a41a453659a2791ae994e832ece50cad2fa285d94657a7495264a563ce495850cad31a292344c96a5f5347999525794c66e2ecd72bcb11aeb73443451725afe45b2d3a53c9924667c5d8ea9) (br 136 (k 6 13 0x24645e5697a5a5352d32e14751a2679ae6598e648d1324ca6197e5ddd4a49499ba7e97ab2a6a72968d11a8cd2b48a4e5615654d4b4cb651864dc9d5d97e4b5a355) (br 139 (k 6 16 0x2ce3ea9e9da972b51d3f167284d766e8b33292adcbc95a8e9fd745166759555230a159e564ae4612bbeab345556673926eada5e998849124c9932b564b19a7374bc9585d29742cacce8b0d) (br 145 (k 6 12 0x1334ac848c0ac2b6c24d130f0a5c561ba9892a6ab2d099566ea54aaa2a49952cc4429425855331eaa4cd4b39) (br 163 (k 4 8 0x11b4dd334e5134c446d395798eada2644e6f2f) (k 8 20 0x2b6a88eadacb5394c496a63550b75f6569ba6696d145e68ac6b0aba93baaa5a4ce725e66228abad253b28aaac34a2aaa3acb531b882ea67455d42ea1499d54b8b1ac2a3475547724c539d6868d543a9a284dd484a971254531cacbca7ab6a2a6e51656169959aebcace9bd165eae92d436a2aa830e369dab72f4dd2ba48264c363a8a9bcbe73651554354596a369890d9593330d2b44e5f5f0d7968aacb6269ba662cab717c3e9dd37959372cb4925abcd5551257452caaaa8b3997d4c2aa57a769bd155126f399792f98d6410a4ac3636a2aaa9c8a135d4526f559684c9870d95a62085514286caba94b135d9495b95e44d635fc245fb0c324c36b95556d7e89cce5f4d))))))
(br 103
(br 137 (k 7 12 0x18ea3ce499a4f4d2130d07b27e6a9348c574b53453398a1a84899a62849a29d31e733b11b4dd0d9da7e2a32fa9a9a1529cad4b3a1ad1237339a96f91cb49b9314263607b9aadcad2c46134505277094ea46cb) (k 8 18 0xb38fa651ecd355c4e98ea2cc40a3b7cbd6a9989aa0b5346d4592b5c163333453aae9028d86bc6d4592b2c97a6a91a8a988d729aa89ae99cc636bf1622bd3a649465284ba4e9d0e2a5254b16598e26691a4e9d254970a34ceb69b5b8cb31d065d897a2e9d90a9388549d5e9d25c9da8ccb12e93b2445d124be12bb6b8932c448c533254a68962bb5fc342a4bf65965165534e76f25e92a0a8bd6d47136659af4b21a547165b6621cd4b4d922c19af3bb98af0af399dcc732c65a22aba76a5a6c4da1cbf27c2a5366393b11d5e3593e6b97e3319a6395e431366b97e65a4ec62d49949492a6c68a4acb5191751d2f56c5a95560d478bceda64d53916a9d9a32d15bacaee35d6155e6a55d2d97c949dc9ea6525795642caaa6bce42caaa3ea6305117bcace5366215c696bc466737))
(br 93
(br 163 (k 7 16 0xc749c23d5e2f98f73246266af62ee70d2464ed394d51f4f1335fcc451b062768f24c8727da64bea69992f46d332f9334ecd64bd7f3721a2b63fa5eb78ecb7894511f4a963c9aa4684a4b81509394c6ae46d3155d264d5394c67713) (br 153 (k 7 15 0x28aaaa1b1710545d393badc49e6a2853188a7cb397ca4a3696a6aa9a9a8894913a97c261aaca6292b5c48e8a1ce568da62324d13049f2c61abf1ae285792fcd7b2b2a525395a84e56e5655e772d68dafe0a34e8dabc972dc5bb5e2f3712735c96a77615f53a8d9354bd3186a6f13) (br 178 (k 7 13 0x84cad134dd272a6c5a9286a4a9bcbc424d15365692a6f05256a4a4a9bc5c345179ba96a6875a7a93111ad52d355349aa733b95a0a272a2a6b534dd5530e5e5665a25ec92254d1a2aece509416264ad1318ea4a725086130593354164a525095361b51) (br 183 (k 6 11 0x4e98e2dcd628daf2b2fc8f4349ca1a989795769aa7c4caea9e69b468bcdc3265a4e569424c9958a7cd545556924be6e5e569525098692d525694e66351) (br 188 (k 5 7 0x2462a663c8eb7252a697911ada2f370939ca6e4965e2866b13) (br 193 (k 6 10 0x2fc35e5686a6e98cec9ba4b052569ba4b171592266e98c4496a369889ba4ac924b399aa0a2fe4626a5acae2351) (br 198 (k 6 12 0x149a998e61555656a28dcac95a3691a2f4f2fc8f272a7a62a4a5e8bc950d0c74be72a6a9e4b5234bd0946d0d4c6762a3394c60b13) (k 8 20 0x1254bd1104b4eec725e8335e569891e344b545e6e2d4d14c6269d27244ab2436764365e8bac492a5e88b365f95331c8f53d494c5254de722fd4fb4ab2125accdd8f24688a1d4d18f392c8d122c9bc95122772b435258489ac4d491a292a9e89cdc358fe4395e5fcad93510b284952589125352f4446391ea7a6292a6f395a468a9e30b2d8992d92a56c921a92c26a3b52724b5274bc47c8d05445174e94929325445124950d45d6224aa7cdd45434c729eb5a4b4926ea2a1a63911a48e45fa9f6910568916b5a4a8906324d4f9ba26c925689a4b091ae47a9ea4a6292a6f39a8eac5ba2e6890d57917495ae47897c95315f8d1495179b8d1496262256924b59262a4a5692a6f3921a92c2495a6ec9a8e844df424ad3744d3a5252544937978895a5624dc88a256910dc793a9bd249ba26c922692c26a397))))))))
(br 88 (k 8 19 0x2969cb1e4e92e7f53496a6f2f4ec4966ec3aae4ba4c9b848a3e2644d3a8d8abd658986d1c44eb2b48d39895d6054b297595a6a39707f65e469792546d0da3e349cad2afab24dd25a985bcad37a692d49d1b4968e29e5fa274791a2f832969c94b56539c08a12be4697848f06489a7732469a922cb237812e646e2757a3de423cbf1ce469d8cb8d9274b5174e66e51c9dcd5392ab2d898a8d646922499869692253959d3725ebf95dbc9aa5aaca7292a9a4dd454b525979394b5252b2b8aa30da3d9465a5acbb0eb3aae495134368e4b5254365e4dd454acacc36764b5698bd6c25b134e9395449cd152d4c54d95a4aa992b4c6364e66e196a893298de61b33) (br 68 (k 6 11 0x544d3344c124cbf057a75519aa1288a0b2b15582a9ab0aa25255188cdc2dcd74eca15453a86c4d25) (k 8 19 0x4d51744d0d1111a7394b66e92a2686d9492a6286e344f95e305ae4d1318d90286d445f8a96b984349494359252971425825a98614639cad1326295a1a434a11795a5857d4dd2b436ca4352b61b2cc134d6e065a7735b0a1298a5a49edf135250d2929aa232b0cb88a8f374f8658cb42a4ea7c349c9174450a45e4e54cac2ab174c67254a4f37579350c39ac4ca4aa29ccad314dc4996e4698630cc1869394b66f1714986cbdae9d0b51966e8da1a40865a5e60ab4c32d4a506909e309ec84a9286a56c36586169982b71966896a619829f24e1592562f3949d2d9ba6249e1aaf0a8adca5324af868a4a9735546569ba62d74e9d444d1b9aa228b923434939055b8c13ba2f2b26c3498646aa6aca9a98b5c294c12a66a97c4d3a7f))))))))
(br 137
(br 88
(k 8 18 0x24c46e8e5bb2c99ad60d2bb2d526509962571b34e6a24ccb4b6b22dccb4d69a55d3fa9a8e2ecd346e7691cdc55a1a9b8aba4abb2d4ee5a5394b4435765a93aa111b4349d5da66775bcbc9b8c12d57e48d37152bf658cb4f92e5093d96c9c2dcde978a124cfe4bf164b61a25ed32ee6e4dc50a5a9fa5d1e4357f1709d5d9a699a364c4d11224b96a595a4991e49294a5aaa65a1d5412d5251a69f9472dc978da673b3488b8ae398b79ba1ad32c286ccc51ed244c6c434b2b48d269a3699cb4ee09d2de7e7f13b270a94068e3a95b1b0de8ba4596cf)
(br 103
(br 101 (k 7 18 0x1371665fc5c91064a7256aac850be913997e1cd6e2dcbf3d89d4f90f2703ea12a7a6e8f1bcb710c4f24d5235d27398f2202a386747926a94283791e49aa5231b15602faad672de8e67404d727d522ce6baa5227f2723249f4e4d14255645d5a10c9faa682a768ba6e7316c49527b0e4c9daa77b2776f13a13e49cfc339263fd1d569bccc57682a1a6eafa9e93aa6a6849d068e5055315e6a82c6d5297) (br 136 (k 7 16 0x5ba753f46c599568d97e7f0995995a5fa446496e5fa5c22e869136555505089125173dad2cca73354e8389129d4899a4e589165592255abb09945d5a2dcbb4eb4c6493e5db1c5693a332992546534c9197884a5cd32ed2731d3e35c61c9d8da648dc244ece4f62ab314853d18e4ece4d2b5) (br 150 (k 8 18 0x1768d9a663d3cd74fca6a7a5ed992c693a7f5334537436b25bd4d31a9ed66e216a84e44296a4d1b48d19c9a92b39124ad1a8868aaabb4fcc780cbc63a368691b4365e6b8c754e7e4f55393d044bd3ad09614e51b5c6ca5968253e66808a0a9f65184751a3a1545014ccb64dd2731cac9924d1f8c718f4f35c80cdcee31d1b4ccd74fd27351a634e5e152b796b2f638c79f94193c8c3d9a90f6a0d84d14e82a6de6493abb58d1e34ca7d8d3f4ce6e34e1a20c9b4f58f17) (br 157 (k 8 14 0xa7dbd15242b4a2b752df5124692c2445edf9310d5be5e91a6a92e1c4ea8eafa9e55a5e57d2fb7897aee1b332e64353123d2ec38ad5b84cc04c99b9731762dcddae25cb7a786917656a368f1b06b94ac92a4b52dd2e4c4d72ce373f0ca27a5eb6a2a10c5b2a29caef0e30ebb10c73cf94727317c995126f15bd92f2dc4496e8f26e7e4dd4f4fd478db1c559365696a2dcc751caccdc5bc5cee18f394246226f4115c9f4bc7e18eb0ce479225092693715d2f4fc6716b4745cc72d890da49916e5a98f39424d2d3) (br 73 (k 8 14 0xb29659fd0412f739bd7cd724a9ca4299d3c98acb4d2c699843683254dc86ccecb4727e9ba9e19d1b23699d948daca99ee46623d3e3dcd4b28bb4cd43a0892aec7f25cf71724a27f254e52128f332cb3753e820669ba9f4127e6a18e99d062fab1374e6ca21a90cde66b7abe6b93346d21a38c74cd1b9a935485258be748d91b4e53326e9cd945f23725a08c72ee2f8f2428da666b93382ade26a90d1ebe26b1b485339b96531e2f81) (br 139 (k 4 8 0x13a4798f3913f9bc050943525) (br 130 (k 4 7 0x93d05514cd094e42255325) (k 7 20 0x28284cbc31e830d53ca0a7f370406ba86cdd795b56157d4353d3f4ce831b28286c9c43682b0a12576b299c94638992d5093465e4be6692ce486a4a8dd4c4ce72aaa12869519293f46c6393b394dcaea1b3349e83470aea1268cbd339ca8e13b2f25f3349e1b4d))))))))
(br 138
(br 73
(k 6 13 0xb517e4f88dd05052838f152cb4ee7e30ede0bf5853d4e53146e8347416ae152609565f8fb41264b59bb1c275764ed2522d52d7)
(br 157 (k 6 10 0x11b2cc574b55dab6b7a7ec713e9fd1c8d8b55058e64cdc435374ba7e2a4b58d88b494c32d4756393718692a672f57d76d7) (br 101 (k 6 11 0x11b13f27152618c7d055627c7f5ba8e28264aa58282b5c548ab2dc8f27e8226ea93780ff3f46d5260d064a45b1c2ad12156318de5b8ae3daa4fe3a84faa58ebf) (br 185 (k 6 10 0xab35c97afe6bad53727c5d9928287f1124ea36a930c27d3a54aec91ad58e8513e5a892916a93443aad50abf) (br 192 (k 4 6 0xb50b55f89ed05ae17f419b8bf49e4757) (br 52 (k 5 10 0x25ebf8feb721c8f25c9f26e8293997868d05254864e85044d050a82a6ad7) (br 45 (k 6 9 0x5faac5fad4b316a9f11b275526196a2d57616abb2ac3f976a913922d53055fa1432682176a92549d3250a82a6ad7) (br 171 (k 7 20 0x10d5bc68abb375a59527223661abb8f4284287ebb1fd5bc492735c9b412c286a6f835f42ed5b5bd3397a4e9fddc5453997a7f7127e25cc35743f23661aba4da0d944cd3797adf6b13397a7e938a95a56f5f27f5916393a7e1773797d4c576d2565396756523697a4e564fa99a14549764e8546b97e2319230a024e8c45f8fc939ae4da0d1c1de4e9ca6e9f9af0512f4dd8e45a7e938bb1dd7f23) (k 6 13 0x1374e52559c46e829b95d556d28096f4de732f2866ba7f5f16757683272a29ca669fd649bd4caaa729b93735cc749e834718e939af05)))))))))
(br 128 (k 8 16 0x12d12b4b5395292ab2aab4109fa9f4191a9a9ca628dd1c24d654b67f354444cd9a4e9522a5a22828f53c9f5d94748c42acaabd058f3726621a6f152ac9f5794cc4b50b095d9a26181752a2654a3aa6ab2a842e254d955725555a094186a149ca828493261cb422576b59564cc458f2f04990a994254a24d2a32c852255225d57282999a33731d7669afc27e3fa76c213f9aa76de2ec879b9654d61a09797d5d634fd1e5f965272a126e61a4ccb4342a54265cf5112728896f658a9aecd58f1712e8d88b46c286668d92ea9649664cc5ccab9fa2c97c6d6e6197e2544292aa9284a52fcc363842a2e9aaa442a848ba9576d7) (br 93 (br 107 (br 168 (k 4 8 0x5a98244d644bd1144de5691472d57e97ce509) (k 8 20 0x5a94125d822fd2f548b2ac92f9ca133d13b8ba128910997909afa749cab2549124950584e8449d9b5dd175f90d46e5eafe5c5f8bda56aeb1d534351b97aceaf95f4f64e8be344f6ae93a6ecf8b9a4f3daf97f831735092f25f3daba237912f4453b5a847ab297ced398b8a1565396189ccbd0545e136f2ae9388491ec754d0d97abe22e92abb3956449942a9a6a9da5ea6aa4892bb099ed948493a17e3b8feafd0492cbeae11284a3c7f2e72f508b1aae8f0fcbf17d2624a8f9dd1c8b8559bd6f4dc3faf8fe2ad0d46d7e4e51b4365f33)) (br 139 (k 6 12 0x2696a63d0543223354ec55d1e23d7f9797ea795f2fec21829797f7b34e6f3d0359669d0813a8ca82a6a8f25f37097334a147b1e7b6f11e31d2611ec7ab90d5f8b7a3e774709d4dd0d4ba5e3f97f33) (k 8 14 0x54c5b52b55ea73d4cc54a671b266acc345a9a22768894268a2468ce6a253e67370ab27c8f508868a950d965e46eae9dd1c54d1b436ae3391b4352e50459682ae95544505998ad2ccde6896b510c9304a95991f3d9b842c351b085b2cde8ebf2721bc3f2367f4bd42286ae17e22968a516555a6e8da1a854b5115f842afd112853d4b53f2725a4b67aa19519d85fcb53bad93925e4fa844fa4c50927734ee8e5949e9125f979328bf4ec2b95cbede2b72f4ed2db38531528f5bc9f14a5a952bf0a14c5592a64a2fd6a23c7761cbeae46c14ac94e489cca37512c75b1395bd1b5092646c9f9dd1e9e13e97a856f12fabd6c50d948da149aa7b2d4464e2a3415754714fa88a9ae9f4a8ad66ec7))) (k 8 15 0x5aafc9f182d71866596f1969f28eb78c29c9532f139a3d3c5596a2649f3252e32cc254cfca096a4ccdd8e4b45ba864e424994d446eae9ba4eafd0450cbc97cb4a09168dcedae4fd2f53c34cfe4e52349e7e47d84aaaf29d94259854986c7479af6f2429f8e669cde2e29ec3a1a55b2cc113e37cdd3f4bc27daf5aeae9b937af9654b67e2de96cfe6a16e7f0ff5f5bc4f4fe8e57c64cfd594e6764e51b2830d97b5c324ad5bd374b90d2de5e37867244fe0a15b9fc5b9bd2f6bc5e669d))))))
(br 145
(br 139 (br 149 (k 7 15 0x439360dd76399bca38aba9d774f08730d4e55d2d445a67f0afa9cfe2fd2c84a5a69afc53f26182619dc9ccf51117c9b04386ace5090d3d9365992951d4f2db2cb3a9f93b78a2a1b1551d0128ad5a2329ab92d5144362a80a535722a5f8d7930ee4d86ab7b1abc29c5f26d9f3f8d5ca5474069e286a732d5e17680d5cd358d7ec7) (br 128 (k 8 17 0x15d5f4a12ba1765fa345d428abdbd5d2292b5519442579224952a6fab6a94152a55555e508a565dd45055e429969d989c0955b893bb6941ae82bd5265d05995e479b094152d436053f4ed57acc54c4ab31115d8ab0a4a9424caaa625815cd3b28552276b689bd6d5dc0c555529592048abcd3b7c55334feb33d054df4952dd3a32ede2fd8e223552855d9b96115e509773731f0a52ce41875d5e57d505594f5854a8bea7ab6d05852c54b292b650d4f2b6a1b5667d5d5e32a4dcee9e99eafb992927b815cd424e55d15e5fa53334fd4b31d9621a9bd65395c4c35de7735) (br 134 (k 7 13 0xa0af2aca2289282bfa86aca22c925b09022d5e8db2457aee824951acf176b128a2c4c3aca1255ca132d73a09595065b470c693b4164865d0545bc94584a23330469224eb2455cc164922995790a9d9962bc50d5f7315e2dcec8509d254b15799aa598ecbac979566c3150ea2c9062849d294bf3057609dcab6aa545440b0d9329) (br 146 (k 7 14 0x176225536108918682cf0b0e25a1a3ac4a2ac31518917660b26c33d0bb5899a2ed8d184cf28eb14f55266533810cf2c5152ed5e2ed154294246cc131d9779236a289ea2a58aa48a9e6c37125ab1aaea59a6408bb33d3d63a6f5928a32e6e2347f2eccf6397332d2d9ece42cea91b682618ee0cf4f55236d045dac4c357864a9c6195ebb2c5422bd3f1931b31d9729) (br 161 (k 6 11 0x57a229dc552956c4e91e5153f9495d51cc3639214a4b38d92952c94c6cc7658c746ee627294abc63b2d73508cf2ed6146d29888a75057f53ccf566773d) (k 8 17 0x11b14e6795f2dd4757896aed1e52d274d6528dd9c8d98ea2afc49c9d4cd6723ca14588b2dd672fe366698227f292751b316b7a76afa368f1624eabea1266b32bfa311e8dd9d5e142a0d1d8ecb15f59cb3a67772722c3895068ecd941b1e055e34eaf11e5b99ec746ee62bfab70c9ca8f3327299cfca399290c6cc765963566225fd63454acac3479dcdc2cca13253a0a76495a5ddbd4b47a52a28969069d9425da3ccb6385b8f76f4cc58d1e5d8f6c728ecb9bd6c57ccf2bece15e9d65ab63997e5bd3b52d3f478cb56d8e15e63b2d5b4e68a34cd393f58d6f4796eaf2de6394e5d99eadc444e5594554157962ada8e67a7e99b2d3b9bd5457911b197669a8a9fa364b51b4dc9ab1259aaabcc844c95564c444b5115dafe5e567a3993290bb34d2d556de4b67e93d667b4f)))))) (br 99 (k 5 12 0x8aa02cfabe28e17c069e5d91167a3c5d9dc8aa025dafc1dd76a397f371292768e45602cb) (k 8 20 0x27aaba4ab3d1c1d4a3ac4379921b9a2bb57947404d2429012ee2265cdd2d1662cea3c353d4c57e28eb99735dabc80d5d119bcbc2c2af4c67a2fd4394865a86a7cf68f2710d4c65e658ad45547938a14ec68d8b1acb3699526697f012b66e346b98be444d60de77cc9533749d76b70b724a8096e2391143a8e8f1de9e09546a5eaf0a9264c99da7e8f4444e9014c8f2779b91113757a22b3a190150d0d1767729eb9cb5115f943434125c5a874753c5749d5286a6e55b24750a545553012b4849529126284a744f50da3a4e9ba8d96cf)))
(br 147
(br 141 (br 148 (k 6 14 0x222d7222bf32c2aea12bd3b61d414b5ae5f94165cf4715af96996aba8229454ad54598d3cb2b0696a825153598d248aa8a5a59161d1752c5a92b414fe7b43) (br 103 (k 7 12 0x65c4c53d6b8cb0bc23b1a8c92ade98d4c2393d445316b8a60dea5b5cbe35d0c6587623b26a9a86298bf4f34665843b2c6b9aec6a1cdc222bb2d68645ec64dce6bf27a1636b97ed1cf69298a4a2bccb4469e35cbb27682a23639b8cb2be86b3) (br 138 (k 5 10 0x13d157b4af29ba7b3541432e7ab0a86166a1d758f5ed3f9bd049a92b65cc42ecd798a769ba8711) (br 88 (k 4 8 0x10d2f33d0b3d8ca117f432ce7b6925f31) (k 7 20 0x12f15f2b53d432a6b194955caf4b686bf12e9b9060815994661b5c6b98e832452b324ae27ed721cb731c862cf5650e8e20f0610695966a1b5c872dca196661abc45e834f0b3578ee96afc5fcbd7612e57acc8317e97aec275078317f43358a3a7697d242ed49b2ad6a3a7697a97094c4ea20d4f16e57acccb2fcfe0de9792f53ccb4197e4bcc7631ae50976a350d133d))))) (k 8 17 0xa3d8c2beb6c34cc51ec64a51199986d728aa5acc4cd3b5799ecb2fcad8a2d9ccb0bb25e5a4bd42579975b5984b652b0a8a63d6d862c2a2accc39d8cf16635ab66b96765d7f65a7457e734599cf4539292eccfb09331cc83448cf5f95b16f6bb1abfa72b314ea5976c335ec3a973b4ce7b4921a5150d1299ed2d662973d14e65d1cb12ed864bd4b51ec74f04bb3cbf31d9632eae2aab0a74486d3291926b97ec7578c79d8beac22ed4bb2ca55d2c3492c34586d0c4e98e86a6aa28bf17ec364c1fcaf4e94ba297eb315f439e85797ec364d43a38bb15f32dae1bd9b27b5f57a74a4a8a81436662750d5882d4b1b4863abccb54d862b2b27633d1559986a18cf51c5d99f61455214088aa7b432eca3d8ccf6385552dcc9153cd65815e4a7a8e67d261b25))
(br 149
(br 139 (br 99 (k 7 13 0x1875752c69a86c9a9664a6e35c2b50ca91854b4ecf4399a6418d320d3a3f88314ad330d4e06921b2a2fc67652863e9eca78fe5f95f4130d27291ae538fe2b68329c7f51e9e50e5e25aa529d7ebb13baaa7a26aaaa8b69304a1aa6c22bcd39c861a5f4351d4b516531510a889264dc61e6c61e049a924cb5099529735454fa51d4544515505358686f136af4be8701) (br 87 (br 155 (k 7 11 0x23659e0da325e5b92645637731129785f5b93d455478db3ed32e651cb74bda649e1c46d0d808b0a1b555162a5251594d8c50a1a2bb3925a9ed245b693114a6d64e5ad445494a494a7a4ed04b165961444d7d26362c54173c86e3d6f33) (br 95 (k 6 8 0x4cd3d24b154042ed662c43b499871b292a091b32d574be8a731124a91b4bcd65a5112373da19666bca494a8e4a62b0d) (k 8 17 0x236d9acd5750c649ae5aa3686a53330936b92925286ccc4a50d99d8cee434be1ae59926a1994299ae49a865996a5b9a29d266a1c3426c95598a6aba864995cdf8721a4e96b53db360cb68d8771aca735daf192609be6655c35edebbb1eab8df33398a74cd1ba19879b1432d8a91bd2999929b186f2b6a4ca56355ce60b799d055750d3b51e1a4cc97d744ea0249d25570dec7d0e37731290a71c4774e8cb570f894ccd571d963c58b324c599ae65b789ca2a54a5333b096f62d7d4a56355ce655d63286a3ccc738694955d4f50d472d294a4aa0a92a39accb8dd7c284a5439264d9664a9432ccca14a4993659ca4e625e5bb5e6b1dc9b0f2352cd3a0b64393aa1286bb8be51d49d79ac8aace365a589454a1a66888eea0ca61ad3))) (k 8 17 0x182689fc6b51c9493a1324e8be599fe028a89d2c4514fe37c051535a8ed315fb18be13a7f6193733094a361fd03632c66b4dd422c69ba85125895a25e8314d335493abb0e62795211b42a5aa93f858c6d375a843652931294352696ac5012231569849ab4d1324b50a49fd574292696a9496ac446d0942a5aa95dafca78e62cd4b3f8934057e34cc320c1dc93529824b55a54afd7687042b0cc94e96a6697e25b6750cb32ce2c4c3509672915c2294a5696a59a049797f3711194a668ac3453c6f4bd6e568b75a9669d69821d8d6f55cd34b4698c65f8fe59a1c57d4b19d57978fec325ea7a6f3b5da9c4bd474ea2a033a4cde61dbd4b049d2cc3b78de7f2975f2872f126bf5d84983bdbcb75d9bd1b0b62dd9346ee6a5911af9fc49afe66d7))) (k 8 17 0x619dc1a65dacd4f2bd5d470e6618b3d8c3f86e2ba8f4f2c6618bd0630c61911a7a0cbe239111cd5310957aeed320cd62031159adc35976a384492aaf1bc7b2e6d98bbb191169a66772cccb5bcdc5199659a1c439730af33ab96e4a69a82a82a38c358d112cea88af0dcc3b7d5c472ae579867718222a852cd52b751e5e2025ddcd8358c3e91186a4c498a95dacc64a93339bafca091ab298624cc33f8499accb5798b12caf5f829986bb51c419a66b2fe5e0a941aecbf149948832fd7747a7821caf49a866b32e7e2eccb60cb1b069334e6ec712fb795e9f83795e9d29ea98b39795e5225e9d4dcd613b3fc182769e5797e30e7f293f894a8c6350cc3a38a4cfd4f186a9a8329999732bca3afc4955e5fcdc4a57751f0e5fa6ea5d3c13ab5506e69ba9614b732acbf52e52a3cbd7651c851872f41464c462ad7))
(br 151
(br 141 (br 155 (k 7 15 0x405152c43595e478eecf1928aafe444a0c56ca444a7a237f9e94145c8b8d667976b38099b222bfcf45f98f0129dcc5d91e35cbb5998c5df0c55d9e09e57b3d6616280cc6dfa30b76785db5c8f1dee60ad53dae47b3f46a31461cd7367847b3d661cc31aecb328cee5f97333cbf178772fc865053d5445457663358a14ecbcd454b4f6df63151b2a5aa492d35c5791e6ba8ec7471625da8ed3) (br 107 (k 8 14 0x1414452d52cb2aae0bb5794309213112ba5b55d55e7e8bca6e65951513bb294371575174d6822e65ddc45a94aa996cf44cee6a8a222de5da67739e8a7c04bb96d9c33d666182a522cf4a448aec84abaa7a8ab89ec5da6757b98cf59535a08b55165a2ca52a8b7352c5290ac2a8b2d133528852ccc3b2d06034929e0a34eadcb32fcc331e0225cb792e9d67852ad2a5a245915f09305768ac3412ecf275155a8b997e4b946cf545014c98628b01454a4a76cfa093b2869731) (k 8 13 0x20288d9c54e02c5987492f2b1986163b9ad2af30ece58cc3c5cf4404e6b19a661cc49982bd468f8098b06f2fd862eda68f9e8ad988c328c61afcef4f054876b75db2e2ba8e8b9014a5155bcbb0ab98ebbb9d3c5496ab79767334c86a636330d7e83057d5cbf25d1715ab7b989eabd172dece176999621a6bb5f8776796f3da789112e19c975794f8baeca7aae9896ecfa482beae8b92e5f8bf5bdcc1a37357d5e5b8c34457f674c60219f494553153e1ab3))) (br 153 (k 6 15 0x59d6cd709a94a4eeaac95b6822db4157535bca2235cb2ddd9f14e6bcee925254184c3480ab32914926d01b39496bd142eccf29cbf86d0c5cd5526ecebfab65cd3b6b8aca129caf2a4d9cd750e8b3d) (k 8 17 0x16f0ab9cedec9d6c12eafdbeb69baec4a6b73f09fabe76080a129dabedf5b5ac4eeb73f2ef5739dccaba762f75bb9a0c2526ba035b6386b97e92d6e7e27ad7aae92abf5b2774f35d76c31739ea9e9bb4c5da4a455019b853d3b57c345053b57dbcaaa822ee76485594452d1773b3989dabd6737ad90d3f89ba035b6393b9f9a76305392e63c36b6a4861c04bb6b861a12b1c069e454b133d295164a1776314cad94e5d99eb39b84e62a94cdc86d3da74b13b285112ba90abd73bd90d4a451529579af0113757b3c5fd6c80b1ec6129a4a5ca496d7321b1128480a2aad99ec7a594504da9e0267b1e7e4dd7931cb1ca463cf5a743)))
(br 139
(br 134
(br 153 (k 8 19 0x609766f28e5dadcd719212e2da8e17b2cb30892ee82274c12eecad706b25d375b19294cdcee264ada6ed5d04331926915c2449529683951767b30c2cd2e69efc27515a09094a6ca61909cad7c960a5b2aba4292b41286b0d5464af2b0c544da6f454693b4dd2d88abcad8af29cb7598b7324a529c5babcbb6b9367f0b0d54b13a8226823494546abd922749b264952148b294a71154eaddae11249a6ed75db3c2ae3d9969b9ae77115aa90a8d4455e405a60f6a5324448fac12c576bf) (k 8 16 0x1655d5455051528e1411a59251e92b4d5eb62d2648d265d0d478aa7625c30a22acc049dc5547a58cf2c4b0af3158dcd429301a2975595411654ed4980d15358d8137973468a8dc06862c6962c74552eb62969dd8d435ce8e504aeaaaa2e24792c6992aaa5de4a0ae665da62b372c6aba9652579564bcb25762ed62293655e55b6784cb25895156508964963596049bde4a0dc5618ac94a58618f6a0d6c59213655d835d5e5b9665da74c92959e176a5d65632d26aa4963a39414d547ab856565b48c36f67c5b8a1caad34f57cbf444b1a5819325a0962b2d5cc2c2480d2e8729))
(br 128
(br 153 (k 8 16 0xcb2a469976659bc2b7412c4de61adc2eecb2ccb14b9a632cb35bcfcb3936a185dacc9b097c39615bee6cb1964dd6c59942444d65c58756d964d93da2d0d3a12e2db2cafb37451969b3996150d11949731863453d59d0e36515474a5592225667aa4ddc5ba93411a253ac66eaf0618fd663da362cd5e2bece5b9454a54e7f09d46ca54684ee82af2945055e45a9d92325665cd494ed6e57d415d986d70c39a92a2cecb29749a2a362ce8dabd494466e5151b2389ba52af44493599ae4deaabf) (br 141 (k 7 14 0x286a7a8a4ad04b28479af6330cd3a7949b38a552585596c216261a9f45a1ca4b2aeb11454c28d750eca5a68a32dc335c8334c8adcd912de52b0ab2ae78752c575578ad06773d2ca9d8a52154528424c852855253cb2aed94a2b133ba093ba48a0accd39e8b1a77494562337) (k 8 18 0xa0c54b1a834552d4914ba4ab3110b0d154f556ae9f833da74557457a8abf99e63a9f574fe8655d5d4fd3727f5bb993f50ed62fd8755573179566ca88cdca2a6e9f9a62a4bb63d0ec6292b2aae6132ccf13a638c364c469735192a4ac2ac94b2ccd39b959a1cf464a92a296f19e67ccf57d8ca2a2aa7b4d4b9bceca294533c2bee6a7b1d61a196b19c8f1764b98e69a969fd0e6e585459dce4aba9656d652cb896ccb168d262ec65a9e5fd2d864fd4b599376993f55c65aaf4bb987b2ca699a4b2e24b1b58b4ae74f51c5057eb9cfd372c34bb18b4abf454d453dbb4f57b6568a2beb66bd9435eca4aeb465ac4a795ec31ae52a924ad068729)))
(br 146
(br 148 (k 7 17 0xf257b0f574fcab85f6caacaff575ed5fa7a2aa2a7f431a660b0e8aa7eaddcd6b1495fb4acdb0e5e559b9a6e55d73524a10c767abe876315a28ecab82614f452682cf498b1d95575250a6549fcf54218ec165d2c58d455685997ed7d3cb1acaafd0d7650e8e658a2d059215ebb455af1b) (k 8 16 0x166c3aec67a2b6329e5d9164b9834b112588679625fd775b50ef266432d6581283795c468ce5618a9434eccad2e7a55ca7d2caf4fca5ced4334caf450a5d14b1ada2a2ecaf34e7a56e7e516767304bb3c96a76b1aed15b0a0411e67abd3b1cca7d6ec64b8bb33d4fa59439f92d285434eda737286a3ad6b2943b19659d8a198747ad9431862343565686af15260b2d4b15e9fcee2a19c539429dd8d2d30d762a4b72c669a9c9b20d9ec71ae35cad1de922ccd7b096316558d4f33e834319ed3067d068665a4cc3a387f2fca0ae34f2e6698c9265666ba86cf9e8895c49928ea91524f6f321588a1d1cbb2ae59a96afb24d75862b1b))
(br 161 (k 8 18 0x1692ab590c9566aeae9155667f611859c9ae614bb2aea5cd54561947588bb4e4d7b296552e832917fc0a222ed8d186a0b5cc951e525851128f099dc6c668b58888b34d5e65a762e2a52af352d6362d53594c84b2b0260426ccb579ae2ccd767a7f614e8cf408cb5fccf2fcd78dccc52d1bce939a28b3abd3f52dae58cd70d19cac36515f654cf23ec64867e8dabc334c12fc756395e8db2cc2969aa95546aca9aac3112233b8a93f0a12eccb46a22af026caf391955558d5e8d92e5db3c4455e8db5c17c9b4b9762ce8d4455e8dafe662aadbccd6352d3f27e9731eb62c7394d4bf95e678cf668beb39434122a456428d17e47efcbda3635e6657c8f33ec79b15e509969dac68e33cb1a726bd94ca963526ca8ad0465ac65337) (br 164 (k 8 18 0xb596ed311aa0a6a5fca2d8cd7b2c6c5966a9091aa0cec5151a27eb193b052d575bbab2444bbdfd6335d551770f4d71a34557afe35d45678af35d7eb1ce6ca15a5dc168333093b19a62f24ed049cac6acd95a199a77470b1d9667291ae4b69e51d29b394faba7e4d49313fc5a8ed39b894a36c9635714e461966cb31b9712662c9b32d8659865b0cc0996932ce9ed725a67a5269a73674de9629e9fb5cc963571272b8d2d47b98a2acb39166b9b5d9b5c45d9aea3893348d75c4f646c6ed6515410a2ac34b4fdae56afe64a8f292eb214d6b60b34797635d5e51e9e449262ccd767c6c5ac8430e37359d9a53245bccfb3af24e4bb5996f33d3f658b78c29cdcd2d52dae9d2fc5fd77b3ab66ba5b452e6b39964b541515af1b187b29875957f5d6ee2ca9fe95772cabfe868a20bad35f0260682accde673d) (br 167 (k 8 16 0x14b2ec253a76ed4b2ccb74fc6796ec7add8c94b4c2bc4311ec7b1d1cb7a8eadceca3c6c90a729a830d165db5cc94e6524a5a364c5d9aec3639394b68a9b8a124da61ae283292a57664ae2b3326b9a4c5065290b0c177292657f5c5669bb4e362aab29af835ccb3126d30bb5fd71325669b9af1bb582ecc9a0ace889af1b485352e66baaa69b1c50559c1ae669cde7652d935ec50a4c51e5263a8ac35cc4fd6f498afb98bb61b5cab95e5bd575daceb73d) (br 170 (k 7 12 0x2b32d515614e4426b6b5c84bfa8b3b09aae3814e8b2a5b614e6b29d99b56e8b330bb59ad6699150b7b7a7e63d6ec652d6319ebfb4e762c2aca82af0cf0a650a7ab0abcd7a0b2c2a4d19ca2a9e903652b264cb66737) (br 173 (k 7 14 0x212b4ab264d84c75142bc9330d7630c65b02a2d2dae5cd4128ac3a39932918f3b2d2aca5335186b998b0f661b5d8e4d65321161604bb485093246bacf594e959a2ccc59941516661aec5ea67ea59895043f23d2e07b49b5d8e4cd760b74a5ae64ccd8327f73cd81276f2cd1ebb2fc8899e1f82c8ea5db3d335bb4e5fabcc716e63cfec658e8f37) (br 155 (k 8 19 0x658f64ba4cb30cf28566bb142a3b4c94a8a14e49d154b16359088a7aaf659a62bd7e6b11c337455055eb32867228aa5ab36b1455655fa72dd7f5d94556541648bc9415e44b35942afa38bf24c4e54765abca08d253adc66d412dd5e6705329ed6d38ce5baedaf3317e9f85bafebbd045e559b2d1433d1c88a5a50cfe67630a3aa5892668215f32ef2b0d062a19ed72ecc9197479a86ba8e64d867a5fcd751d63b496996869997471929fa5b3328f3d90a231b0bb236b36bafe506c65cd7f58eca2c7415fd118a98319f6334e8f3b) (k 7 14 0xb997f65ace5dd5c65ace6bd1c4e571599421733992661b46cba3c4bacd9626b651872d11663b2c33d96c0dcdae2cc59aec8b4d51b2de8daef73142d3b3d2c5151b236b7dcd7f598a731caf166cf18f7f65824d1ec9986c746c4798659aed7f33caf6bcecac9921395988e35937675fc2cd5e9fb2c30ee62e696a7761a0a7e50559afa96d74e8a5ce4d72bf7fa2864dcd672fc506cac3a7e96acea2b5e3733))))))))))
(br 107
(br 155 (k 8 18 0xb528cb315a448a625c8f2dca0a0a889cc3994c8898ee61474126525c185a95e1988651d045059696cd5114eec6505054b451ced11598b997f7f2239ba1b3c11e35d8c57d0d9f4716aa09431ccd24f54d4d5475494328d4f44aec0b76595e9daa4c127a5fb26822a56a92c542c2d6d94bf2bca2ced4928682a7851966a1d069a50e8e53e2301086aed15b282faa25babc5770298d5ca10c967b2d49a085261a80a7b41a6a8f33) (br 159 (k 7 15 0x13506994b06cf19f51282a9a7688ccc594a32cc33d57286e75330e52a3a2282cf44ed1198c5467a6a88a2a82a634316b55d49b0850d95531a6520caa7d05539885ba8d332ce7688c0426659ceccb2bd9f25) (br 163 (k 7 13 0x4a5090ad51a66cf2771517e17eb3a0ec65052d59546505af4b567a99152fd873d094d8cc354e7b4f0a54d6829494130c75968b193dc0a53414152d92d24c3a5a53e8299a528a844907419ed0c67a9627689165095da2b0d14950e5aa5a7a30e76514752965301) (br 179 (k 6 12 0x1055dafc37b1e9db577f2a65da86af60c98b029da136f06fb98af59a862f2a6a190130d7e432e7332662de7b30cc9d953b5ae5225a6bee729a98b29699ea6329a690188a0b4f) (br 183 (k 7 18 0x4cd7f27694a665dadab320ccbe8d8b25266d339a898b3ea77326630d8f4257b9ed844158d6a57fc0b16b69754d66349149255650de57cec89415119e816a5292ba5a4b0a90abb3d226524c57320a51d8d5312e9898d9e4a6674f17398c549d89e99f5325267cee9f4317521515a0949b2941a99334ed31a68a594a23012828a85dcb5494cd15b2941a99334c69a88a6b0d) (br 187 (k 6 16 0x1152024055254d4340512bb0a1986bbbfe0c4d6e6c58ab61d7325d4ba1b3c5853da089ed055153535b9a87331416fdab5ad659e9123f9435e56567a024f69a5cea69990188a0b4f) (br 191 (k 7 15 0xb2aa6284af94a22bb176d5c0480aa688a0a7f0fe5792ecf4cc8aa025d92e61a865990e4a71e2ed6524b29406a653caf9d8bb58d4325c27c18b98562799611eab2fca75358c8895e43d0ca9a6a9da22b3679414453554d3b5ce6757) (k 8 17 0xbb05da774159666a19bd830b354ee635e73266532cd83379fc99adc21d76445054a62a4c52962d1180afc5fa3c658ab32ca628288cc52d4d5634050db993d4050d4ed2559963c589ed066626341445294d5531573ba1b3cc5af6152a5cf50d414893f8574ff296ad114ee022fb4948490a1b4112194d344b5655ccbf524af94d4c5a90b1135e2bee6a5ced76525213362a54b59946a1d051141451a873b12f536797399d3c299862257e4f531435762cd5e1968094d8b2229dacd9e2eca0a0a96a9659b3e861fc1fe5288b569dc04505115167a54d4150d956154594aca4460286aec2bd6616caf25d464a686a9b3e9f8f22a8089ea03434cc4ee82a98f646acd9e33cc347880b3f1e145a493da9ca5211295d99f3b2f294d0d0d28282a53254ce9f87))))))))
(br 103 (br 155 (k 8 18 0xbf15e7716a871622c6ccaa5692649ad2682595512caa0d267628349828571ee22ad0549325969341568ad88a9b9b13544505568adcd9d44f68208f11ae76350c3b9acbf4481e8a7492c8a4d04a4c453b34857accbf548a0d245faa54d0b52ae9286c4736bb097a1a1a3e854a4c631cc9726446a8ca51464bab4b1aad1e0dcc71ccbe23c991f4d63665304f87514ab598a0aec97535354457ec9126b0a7658ca3a4a5a4cd9632cd324d333b93358d7f47132515a2a796553d572bc9eaca52a8b3b169b2a8b0d4fc4ed4fb2d26822ca9da8b41a68a0a3cbfa3a2301) (k 8 18 0x358faa1a62479432390e5bb2ca190e5bacc5699280839dcd6ebf0935daae2ed8e588c398e3a88c1ed5a5db4d6e61d0544450cd3a0ad6a6a0a88d5c572dd7e2ecaf22c5f9a68710154b1ca661cd32fc23caf69a6651adc5b97669b1cbe15ad32fc47e8d9354d3312631d8c5fa0a7516347c04913b850d315697e57a5c871dcb76589332c2ba9a12a5788a77571092af295d922772dd674f09392847e2e7a0cb92a3c94a429de2d7910547cf50da78c90569572525cd334aecc72c4479224e95e4592e43b2e860cb92d3d8b0b534c9753e4b43404529a258c357f47)) (k 8 15 0x11e9dc0428cde2f8d347aeca791e65d1c10e93569628a8a964a8e214cb24d47446022d4d3131a0a9aa39474f66a2d622bb222a3c54224a95d95aa6a8e65a5ab128254a8f019bafc5697634c7347996325312b4a0c0492d1c092a4e8282a22c951e2a2671151d3528f25152d15d8a6aed47588a8d054780cdd7eaf2c29e95e0febb17c774369e126bb435155f94f4950d658a0a8661ca602282b0c548ab25631462f850a4ca3478b52a57ebb11e35a8e5fc066e4dc94a825fa6f0151e7ec7))))))))))))
  · exact (br 109
(br 135
(br 87
(br 151 (k 8 19 0x12d4e5156559361c9b91e1dd96c9a56d11a23f9bc0bfa3929ad99edf98da212b31b4486c3947b584361d6b1fcdf630d764d9e218d6cb8fe51b0e7312d4351b68c8c8da8e52cbfd6d670d65dab6d72fc86caee614aadd35395452d91c249a83f99f150ff45336c7172c222a6bb9a32264a58a3c554b9aa52a6a92cb17fa3868bfb2eaa2e6097336c34552d4d525970d1454a48965d572e5ccad508c746cad4440d745b0854d866aaaa2a09aaac561acbb3868c3486d86b602f97e3b9470db9b2c86d6d3604e9dca925d4a3aa6b6d145b0a3286a6a96a76889944c91a5897e5da442ed3a64a1a63c54bd6bccc3f8860a14ba8e2396e25efecb998d64ed1e5d88f2ed3b1ac439ba56c3) (br 136 (k 7 15 0x31c8f2b49909acccc323d2b5d92e20acb56cada52c491a9b26a82caeba9d29aaa8ad8dafa63a5221495555355e9a213595a9e4da848d3c895a92ccabb05214953445b657355553b3918927eea61885244ad194d1b29339a8d12f6ab2d050a6f4926f394c60a968691c48d286ca26c5253668a76ea30c959375d4ab3498aaa4d91730d339b852d354e62e61cdd23478aaa74cdb09234cd8f15) (br 141 (k 8 15 0x15d2ca52cb45293fb2885b8afb450a5a7365ae93330d392ca85a2ca44248d52b125748f97eabc254fb29191af1f4de8a295622fd1f32d860f70912bad0a1336ca52e25332c44ab0e534d0d19ba9e30cd38f847e8ac394d1c255659c96594a6226eb39dd4f13235a62bf23c61b2cd7a28a2cdc35d37a2ccd2b4c61b1725a9c90d1ed772350a4b54a162d72fd0d4ac8c45cc39b91f99a762851f95851d1e9bae6659af4f4ae724ed39a88c92a4995e4a7a5739a68c35953b0a9336ca9998745a48bcac2c4ad29d244a2d244ee8b513361b05) (br 101 (k 8 16 0x4ae73055b5554251512f355d48fa57572134d0adb395b4ed174b4d64b51545d096b88aa9a2a66b234652d47d841477727cc399a9635d2b58495ce5579d88ccd69a4ce8e4ad1f8289cddd7558495b0e2f452569d8d122ec627c45ac54608b9ae4b1deaa9a9ecb191845ac5ad9989d11245ac4a12b5872912d33551426463450951ac624666a2aa8ccd054ac58ca49da9294ad32d1478acd6c24d51f4b531ba95d4a509a6c3448d63247333d89aa8e31ac691ddd89348a3b284b28d3ec7) (br 156 (k 7 14 0x47c9b14b8bab73712b56cd64da6f6117e3baf2a7a6e4d8c38f9432926e3b9369d0935f986679179b81ecc267aa4a16393a9911f4ed8669ab656d2931c9b35e468f1366b92b47cd79991e2771f4dc8f699292576131ccf9188f61adc4c5369b94f31d674dd1e2c5aea3) (br 91 (k 7 20 0x425154153524661a6494a468523e4da4661ab46b93621b2b47c9b35e66309164ca1223d874d11e4d9aeb18d799e9c4da3e47a6e6b88f9366bccc8b30d09a6e7447a564d9ae47cb135c99424c3a6e4c4ae1a9b93735c9b4ae522648b30d09a6e2461ac62c52930e66252a8d36b62a509456477f2b64358b31e47751a6618beced054a4c3a6dac53d1e35ae655d339b884d5d336b94d62e5761) (k 5 11 0x4d48f09927cd330e6a9d5f561415231169998729)))))))
(br 105
(br 131 (k 6 11 0x54cb14a8cd426ca34509272c3a2947515494dd6344eab292568aa3f0511f8a9158c8a9514d19488aa3ec3346564a519456d689cd4848aea545f97a58987559ca0a95847d8668ce49d2a54f5766b23) (br 136 (k 6 17 0x11250adcad04acfa9d284d15b99e5697a639dc4f97c5b99e63a0c455862ecb72f4fa4ca3c68a666789d334a15b9355697b1f2b69b1154b5324148556936bf) (br 141 (k 7 15 0x3450945c2fe468bdd462d7f5cd1f4dcbf33e76949294c62e4250d45ccb6519a84aa28ca7298aea4a54742d17b2a1a9505b98e67ca63e5f9339b91f5fd574de76276bf20e2e4a56554d4d95d1499a7644d3b9ca1b05) (br 156 (k 7 14 0x18e4f99ea9274c32c4a108f19e9527d522a532264955886b153a793261a3d3a5e91312a9aa8b2b53c8f50adc20e3e89a6e2334f59d1f0b719d864cc4d3747847932a9a746722c852a48d4f815d1e8ba6e912157e67ab456d6747a6ea3) (br 81 (k 3 4 0x25643906b7) (k 8 20 0x3b99a33a8e9b9864ca3c5490abf33ccd9094c9454b498b3450a155a0a1a2aa4c3105aead247d2ba2a7494a324c986aecb43ea6647d86cd24709a692954d2345d0525296cd454a52b49054d5314a68a66a5a8c92384d376247d37276b1a6e8f44c334a9265334263e22d094cc9942899425425ed374e56c8f47d134dc1f4bf22eba44cbf4de663358684d373a47d7356d4f2a641a76b1ab68f2fd1325a4c98654d2384d372629a98d54751945499a848eaa3a2f6541515c493521a8ca6a9194584d36fe5353515b0545eea33c95a1abf54d3723c9ba0b13162618c39492d9aa0b4db5886d24aacb44dd1347af23e89d86d5ec2b7))))))
(br 102
(br 86 (k 7 12 0x4c56720a9da178316f732b682a176344d231058f94288945414954789d5d4554b53e2556ec313e4b897b391b4dd2fbc92948d3b445650a55169eb39119bcb51e2a6a3d15758f895d155982b4448d1e53d36959971711128e6ea391f5b86f3452f33) (br 91 (k 8 18 0x5d455195855554508a1a8ca444ea446f279145aea93392aa8aa8a690ea068d23c86aa2ca50909596e76a484ed2e33ce4351c4d230d332f247a635d456221fc6726684a763e9506b33d2e5193e1f51711f4370aaac244b72ad68ea694ea14868772152a8905348a109e4714e93e2fa1693922a74d229229a49446523ca75020d26f0d2389f46145d0ac5041d868ba3c7d4e90644867275361dc5b5183451747912419a52eb125e9c8c21648925f196892f23f4d24694d54a4c361258ccb4cd238ba944785519545454d229e8f1ad134ae5a4144497484d348ad8441ce596345094ce3ea9) (k 7 15 0x32ca396a1b0945c8d946839331f4aac251765aa4252a3b2d1b41e9e11365a7c1dc5b47a8c47a6da29988d8d2d1575334ba2e67ac441d1719c911cc97478cb3f844a852f26d2b2ce2352e4fb2c4154265c1d46c30a1898872c489a5ca7a268f9a2225424b9628f8d891a3d5b4bc834ad46bb0a12760aae8aa4aa5a8a89d25c30d1e9f20aa111e5f1ac8313e4199f2b47d7711)))
(br 99
(br 84 (k 7 15 0x4aca53548c416ba5ac6b22596519158395d416367d29e612529ace52f14d0d43592ca3185969c8a38d86b13ecb5bccc65a6a8a90b8f8691ed3542d2625e8323d3a26d9e99145175395295d2a8a14a92d5242fe5aa515450d1495978b1a6651cbd1b858aaa955d256470919e4d53348c91ce5965b899d149cc16362b73323c8358e5f17) (br 82 (k 7 13 0x4291b22d2214d3a22c9d216733313a45042d14912a739999849ca5a13a969432f1150b6289d5ba643c8c94e9327d09f9ca0e2372d4e6522933982a474f1265952f9c93b170bda9b124b545b293e17b4d514a4c34bb97a8e2a697d3497a370d556465344fd5165af4a32ed1b85a2f09) (k 8 19 0x2229d4b4a79124be0e958754da84458c23ea2e10a4b8c28a9247111f1c49339111b4945a4935574aaa8a6290b499c9a49c87d45c9f6588f88a3e7913925c611c58a3aa8b094e915215124251512b3ca52449158fa1222465a4a752a149256728525e88cb51522f0912f3b91e27d969d4c817427a56752567209e959d45d1f65a7912b8495451656b691127b262567241c894ba74225323ea2e8550adc0ee89adc97a928f1058da731f10647c453a49847a7546274791f53e47d1144847a749727d2228cb72225b94642d3c5190a6787d4256e7710a17cc351cac9aa2242a25424444ec6ca364aec232949932d0c34890b39187151394ac254610b3915428d0b2d113095b81d52224ce496a724aa9b0950af425ec5254994253ebf)))
(br 93
(br 136
(k 7 14 0x284c517a892b44f94f15da7a152b509a256ce41b47d2154246992790c52152b5099268895a8ca15e851b149b8d23ca56a14888556cb4a88c3aa651ae291d3d5b478d6418b78f935214aec148395a74b09a25e96e1dc971319ba3c834ad3b15)
(br 141 (k 8 20 0xf65bd349dce4549a236ab45495330d1e2a55a2af3b45d6e4527294897a473925f29a6a322168b3465a8684ce169da5f4d2e28d11e519264b8a918522649768a46545caa14968a6a74488da54ab45492e56a144bade8a86994215372fe5e8b8c92f49d2b4bf918a6ab49d4350922f4532dd42048d2fc8723c91324bd2dc9325c6ba8c45a5ead45d0a2b4bd324b722ea9424cb65226918972fc6b94e662149d2a4fa12ebf8484ee6649d15238ba9414c7711a498ee9d4651e3f8a78ee8f4392e5f8850ee1947747a7450a5d6e1e509528531dc834dd2b51b14b0a565cd3b9c895ab4a1324a514b392669da72a92569da48b4992a4a74a4a461b05) (br 151 (k 6 12 0x4ac4eca68f2fc6b92ea2886c4d6e315462dd679597f092136b1ae4b97a4ec5b25d6e508b725d3e9594656b0c274892f4b12842dee61dab6a325dae5697f3326717) (br 91 (br 171 (k 6 11 0x1153b91213a969dc839591345d7495a264b4a9546474f1525e95ad109d5152d478479129d2c4a16b9068ab0d17) (br 176 (k 5 7 0x4b44b66aa9424152d74ae7648c54cd65a3169339) (br 181 (k 5 9 0x10e7753d1f35c8323c0f65eadac8a5729a6a2b53) (br 186 (k 3 6 0x11516f9cc8d3741517) (k 8 20 0x2566ba47535bc959af295151722f3724654491a532d3e8418c689a474f458774ac9ba7f1335e662922da743ccb58635d2384d34a29695251996a1211e9d2a4bd29461a86722a5092ea2a4b509454e22768bd94690ee9f42f1454a5a515054eb8aad091cb5695169e44d1f4151635e666194584eecb4a521665a8c923849532fa9aa7545226959af2945d3741673b108ccb5695169e22691d3d169998648e12284d1252a2a0ca7a6e8fa2691a3e7223c89a755ba725a4a5494b586848d747d451ae9d23e8f4de739d099ca65aa298648e121ae91c2456b0cd145e7393085ae94f5ccd1aa92d2755d30c8fa7e9dc269a314a591a2a82a2f8935630e8a0f6a9cccc3a8a1244d3747c5313a5297a5895250b5c849a28b91f618d191a3e737f))))) (k 5 12 0x56d3b4c519212d70e72b2533709aa628ca2e91d3d1f09ccd50561c4d1e22d175f99ead)))))
(k 8 16 0x12d4a51725a4aaaf2f145554d259447a3658d33a28b72bdfc8923697a728d429455b5655548d8f9951853996afc1cd4523d6e8d946d1226838f64c850a147d2956ecf161969634ce8aae97358d131b6ca0ff7f22489b3d0a13f2923c55516aa5548990765117aaa9499d156e51b2c47d295352fa2899586fab692bb292b4bea229ab0ca6ba2c2a2b2ca396b2414d646ca7f4b5952250a07f2251e3eb3a8fd354abd))))))
(br 132
(br 131
(br 105 (k 7 17 0x23e1531b8bce48aa8a59545a0cac45d7aa487f33cbf95a3f1d042a851f5b9865f99a23ec7334bf548b728ca928451942955eca44a51f0615eb028fa96a4a5295e15a52871d4a8ca2ba953a939465575344ad04a0c76ea18e8fce55752d4951d414a6ab23) (br 99 (k 8 17 0x14f50c9e86297aa4acb5da0a8a8acaca4aaf532a6a4c64aaaa71f534a6b0ad2a7a50eaa146bd336ca0e365554ea2724ea7b85694a0a7ade99b655554a2725ea835d628a55957d23eada874d29aa99768b291395e996a49131969a8f98a4e54d50ca1c7d17a28b7c4ca720d5b54ca3282bd47e2b2f13d5063623d4913dc7b3aa4d059f53c9f466868f9635367e2a76958d43978b19925d586571d1494a9534ad294655153d43628b7abb4111b17a95c2895ba8cb391859cca543a691f2ae65a3f391968fca54d53d4914743aa9415252f4ae3b23) (k 7 12 0x27e4b8c523c8725e36ab13f25d8a64a9cc30fe8dadc48d7e5e953126a1c7d3d4e4a2ca4b1886299264752fa9a267f9f93f13b8aaea52a8b2f28b294b8aeb3d53276a0a3b152728fa7b7517e6696e952ae48a943f92e2be7320d435b97f458daa44fd565389f46d862ca8546c775b8a518542aea4a6aa5d55552a2ac9142b722a52af552a3)))
(br 133
(k 8 17 0x5f94e48d52c712942a8a62aec0353149d34d24bd24ec22fccf35c6b99e9a2494511ea528a3a94a62a84ba388d71a64992a4bafd0b1b08fc6d7e1532f639a69911d4b873998a547ccf2cc932fe36292c288a45d1f5ea949f2ba4ba9c52ababf16764d7d0bebed14ca5349f2a82e956aa4bd1752aa58e12ea728a27d4a42aa53a25c9f0a554b1d9acb0beab8ee4652f5392f13c5f23d7f4d92f34e564f92f46e8e46d9ea3)
(br 137 (br 101 (k 7 14 0x2ae97a768ba529712f2fd17b0a53332ca17e8fd053b8a94aafc6c314a55567ea7a3e27aa51d4c51224c8ea62c550d9784cd1f97a94555569a47cd723f2f91897a947531652294bf2a62ec70d78aaaa52a3e8b896a7a86a9475272c5246225531563a74a087f4cd1b31e5e31e3e31e2ecd) (k 8 17 0x152970a54557a4e93e282bd4b4a1549865fb1c2a4cd25c9f2cca1b28c78a98abb19a4bc4b551869571f2a66607f4cd524ed842ac8b274fe4b893539f84b50d4f65ea69ae8ba3e9f9fc4ed55456c2be8d745e53335d8a1a72a12a4ab10239a1b1733da622e9fa464e6564365ea114d308a5534aa54af4294c54565eab9419fcb440a72a38698e65590e5317c55a0ee6208ab3b9292534d44c7d8eb716664a66273415854d50d170c51d65a2a63e50cbd8e69a6454d194cd61a0a865055350e7217b2f9e897a574186aba152668a92eccd97d051950c5ecf48f94fa0ce45baae9f92e639af33a689eabb4111fa0b1ca0b34d3a38b2b4ac292fbdd355d94899ade771b)) (br 143 (k 8 20 0x95d0d3f149456af234cca2dd56b4ec5b97f33d8e9491f3915e6394331d1e2bcc74ccbc548a7d0d234cd8e2a4a19acba9329cb0d5ecb13352d3f50e825cd4b0995a67e97a9ea5aaf410c39790f5fa294b186599515154b959575454999d061a505651526990abad1549a994916e5f9ae2e2a4cccb330d5e48857d14a52548f176b74e94959d526693330d8f2f50cb3a9699a833930aa7ada2ceca2a68b3fa685793a639a7454354da3826685264eeaf29aa2d1ca3b3cb494d998bb34e8ab79d8a1aa669a15b12cb392ca516a62976716cc7c28b350d539fd36531b) (br 145 (k 8 18 0x4ea52b098eba8c78a8c786adc5bd0c23d0d4a6ae368cfa59299f8af998616ad8ecb0cf16e4e9925e976d72ea69976bf50c97aeb0d17e2fccf51d6150d41bac74cfaf699e94b9ace505756baba8ca8795428b3d35434a5195d43372b0d18f1d14d6bae6b3a32a7aea8ee152a5745997ebb3345f98f1d6282fc8ba7ecba0aa29cd84476c3671ae8bd0c57a7665abb198a9956d5a56155119e31ccf5f96759a8ea1d354b1b) (br 141 (br 107 (k 7 14 0x4ccb33249912aa1286a7a8ea9a9a53553998858e85b9664192f7322aa0e454b9789594aa44556e16e7350c53579662bcab6498662a74428b72cccf3251d4a55ea30bf53e661d4c5948a12a63a4cc8cd1e5ec70c58ea722a45b966bd166af10a62a7aa1978a0ce52f4ce2e51652bb) (br 139 (k 7 16 0xb38cd2ecbd30ceeaf05797649a84a969ac6cf31c10e64a14712655e10b67265522a4c35bafc638a9434c52ecc75fa0c265a6b19062ce59434c55fd3c2baa0c54a55155e2859e2bc9d34d323356eb30af2dd7f59a9e41d0c2a4b4acece4a5394ee863269327743a7a3c5992e5f96e998572866b28aafccccf5784e62aa294aaf4e9571b5336692f4cd8ecb) (k 8 18 0x59abf6712e51ace33a8f7f0a56599a55c21a50cccb365a5cb717a5b9ad5e5ddcc3f95e47d3c514a928c9d5d99a132b351ca330d5f2b266266599876716661a675797a9e2cd8324cc3a387f60c4716e6b09e8872f4a51d51d7db3ccc35836dcece8323c57a76b35489718a55966479a27721d7669afca0a565f88323cbfa392b2fd3f8e8a38d72b0af53e66cb266bf97b1c165455a6a5d1e56afaae2ce7e478c5085518c649893b19a68fa78b1966a92ed7e12b53d6e4baa443a8d96cf))) (k 8 14 0x972863998659aec12e5da96b357eb66ba9e52e86af2c6c70bf35ca2b24cf57a864ad5b50d8e69a646b8a94357e31ca29524e98e57d5c6395e59cbe564ad3315f2f4e676103452bc9d15eaba3c69c344d91e4bd06c7a1adc9795b94a562052925e9d22e6613a52acc94a729da56c327a10d5baba7f431618a90a5292f474c3a28c9284a586a53335782dabc5a6962da5d3f1b42ab414554986a53336689f857d5d3fa1a8b294e4a1cbc49adf2b28aaa98f276828eccd8ecb)))))))
(br 105
(br 150 (k 7 15 0x8accd6f37222c714131d299ca6e88b3c9da8e8e947638a2d3c9da3b3767c6c9fa3723169a693594a865067234428a99b6eb72fca7a935751cc742995514aa8ad06371f23ea293747ccf8d8bf33e230b) (br 138 (k 8 16 0x95c7d3b2f4af05499424a6485a28ae2ccb74e98f390b329cc72dd3a5e99b1116e23a91a22bf0ee479335fabe6e26e95acebfa384c952b3a3c9b9dc832fd8e2764995ea93359e2bccf0995897a5d96e132af4ecbd54afc830b7a2cac67a7e9bd0c2649557a225eace2e61cc34cc2dcc7afa7ea194531ea2a5d045056eb398f5351c344c313a99a2aa305272b2aa3118fc6c4e63e4ecbd2a263a0aa3c7e37130b12fd2646d3d565174ad3508554c757a2fc63a9c31d524699a5e9625f0dc276828b9cca9a3695ddc5397a58b0e3e16e519a26186955a748d2fcbd3362307) (br 141 (br 162 (k 8 20 0x345050f651943125391bc5330d5a4c9172fd0768942911a2b091210534da55a8c9326d137284f6518932bd3b2831f4ccde07b4692a48acc9321c9720cc72ceaba762eafd072de2e16f1f41c936891f2bd0523e6b162934caa41ecc323c992824c986b78f8991bd8e15e959dc578fe5bacc838b8b12de0e9d04eade3e16f375fd3f50d4f4ae2e47e0e53c95a0f1767b346397e12a4e92e568a13349d5b9dd0720cb3a1abf8b88f0abd056e506671f41c4992a5b95ebf3783badcc720cbf4c8254a35b9264cd042ee3e4ba2e83ddd53235a285) (br 130 (k 6 15 0x42ce45a69a214b795a7653666cc933baaba5dc49d3d134ee722bd3b9e87d4cd17665815d63aa902655e3f96eb38ba0e13b54d05118fa745ba0e8babad116e4e59e8ba0ecd) (k 8 18 0x1294c479226c095d98aa428d3394a82cd5445ecf4a8ad31d43411b39ae8da2facad75522835d6b5954e99a27467b369a282689333913928579a0a23510bd234d6bc91e50d750a3363a86885264aeaa4aeadab4a7a86a23510fe63888b1ebab6a7b3910a248dacd228429a2346baa910acd13b53eba9ece4ab85133245854a89554835a3f4d5b67265129545114f53a23a86a559a142855b6727529aa494d98a324e45a5794e549a0d34a4abb114650a4e4cd2767a535318685090aa93363a2834d525194445ea9b3115e5097b3d43454c74aa23e42b353932888a27391119c99b3d4650d474eb7512a2c8f24c88ea142b54d52682265496267a9492942d7450549aee658123b750b4a155da0a9e8ed455210aba8a950d3baed051730d3d9c86f47d071f483c5cc312a369159a252cd2bb393a8c31f51722e3eaa4994e4cb65))) (k 7 16 0x16e9c93288899aacdc508ee9c97a88b1c5766e94846abe8a514215814ee8a650b326d5e538fe9d31d299c850d3a63d74852aecd5144e97e515294dcca63ce56e16f4353a63c149ccd6231719a28ab78b932a685645fdde8b174eca295663cd54d9c905335174d53988c7c4dd2931e7266a232342ca3))))
(br 138
(br 93 (k 8 20 0x2ccc32774313b5499a62962578af4e92eb705a6aa9aa63634fd7b4ce6e4d4c5b08b763c441a299cdd7e23d3f2fd8e26e5fd04479261dd2264962d122d9e2f357277654151d4458543482d9c3ecfdae4dcbf0b35796ed11576b96f3321aa9a56c3978549123cd845f8ee33b56ceaca244a95ea77390779d97a4917a2fd525d1624e53a712731112b549264b93a8512b5493a4bade2f1b13731e2226e5fa7e97d053317ea199e5bb448b15ec3099cee7b178dc8ca189ca74bd2c4af2a56e1a29d31e22145b8a1a0c938dc6634154c6b96f3b2828ca8b051a3118dc7c4ea1a5598e4f97e2be3baaebf8f8fa6186b98e3ed048b30c9994124cc53e91612da0aa69daa4c5ae9a24b8c74ea145492e6b99e7b8d93b1a47930a99ce44f51e3e8854491f45a66a9344b4a72cd13a8f8eeb131454916999a24baf56f13) (br 87 (k 7 16 0x23ca3a672f33c658cb46ce211e8db2cb79c93d5649d88c5c11f5f4dc9ba18e649986b991135ccba5ab617e6ba8665ccc9998c47a8c8b932b397e9313752c265399ba97471fd1ec38d886a62cbad71795b1c46d118b8959af11152cb2dc3b97e4dd676ad8347c6d8f232229796e2a4bf658c38d8cb46cb74459b1f) (br 81 (k 6 9 0x4ad3f33ccb1116888f55d1b61c1c65a5626e6bb0d1e4ce5e6785ed048b28695a9c95a235d2568db0e0ec712f33d8f23) (br 84 (k 8 15 0x4badc7b2a68fa2ecb16e4cd454e63e22d9f1b12e459968fc1c25ab725ea3b2e8209db0a72cb216664b4cb24d3227e4eb2d2f2de2e44e5632cb70a3b2e82aec4e462fcb997e448fa99c4e3e0cf2fe6eaf91348d319f91335d23978491965d4e4c25842f194893ed0491aae65927171135b92e498f73311f3f8c26792617e47c4f46998d853a2ec7a4c97a2e8da56cb12650c934acce21a7e8da26bd286a98e66bc7e0ec7) (k 8 19 0x41c53a2f3f44c65a22588c327ccb2ae0e5b99e2aeb733e269716e2b29cadd118bccca0864accc332e2e2ae0e4e4b1464895bc6c4092a2a89b2268fa0e8bda5992237956434ce53a47d1132ccaa152d0cb54c8b89aee43a75324e5192259a2372d24c4cd1d4ae7e2269d3352b97b2d1112f46d9688c8c2248ddce271f11f5952f25e3493b114c93747c4eb2d65a0abb075582645b4e99acb2dc889270713299cad1f4f84ec7c774b496a65862649127c9b45d7e44c8341d1725e8ba0e9b23c2252e951543ea5a10b414cc8b8d9135ba221539fd051b23a8b83aad7a2148f126cb083a992613a9b17e862f74361c1cc0ad69fa2f2b14318cbe999074b5866bc7c1a47b30e2265c8d4ec7)))))
(br 99
(br 141 (br 84 (br 153 (k 6 17 0x7b0c60fe2fa3e6594d2b2bc6525496a98f651926850659bc935087482895aac891969594244abc29afd5324d0a47d6e2fd2f47cf66b) (k 8 19 0x6597f0515e49946950bf3d8a8a0f4d449753fa9483a9a2e91f9cd14545392be825d63a25541b2941a294f82847942a19aed5d0448c8335e824b22649a46a1907d1b3ca34296511ea19ae50cd7a0a1496aca4927aa0c172a2871d415234bc28ccb5086b24d1e53daea1d070e2629cdd56d2836529f45416f215e932aea7a5f1328ed6414c285ea16ea10a5fcdd5f4fecaa285095e5fcdd5f55d3f23e0b41ae9bc4a80c9d3d4b58f5a44da6cb413268eac2a8a93754285450abad0531529655852b12bb292b68d4b4f96823f2bb4aa3418285052942d949ba5b754c45265665c16ba7d15e8f865c4c6310a4aa0cfe47d2d218851949a1f53a23d9e23d0b49a64224a15ccb9c1ccb3186b1ec47a56872eca65151d41498e553d4bd0621d93284cd11eaf32d2612b5d4164717)) (br 150 (k 7 17 0xbf44c8fa8e8ea229199e244c9274a11d494d94a53ed3c10d35d763a8fe4999e850cb655169e6f0a9a974747ccf978cf91a169928ab4a5252ccda4a7225e6ba1545378a8a9285124911b5c94e5334117e14924aa285d294f47f022fd1f5d92966ccc59529a794f2bcbfa391367a6f5d0a32bcbd3a89d2668ac3) (br 102 (k 7 15 0x1ec7110aa11069720a629374bc379ad1f0c6379dc8fa8e3e8de83428611f46f6588b83aac83897a3c835da8c1268f50d2b41d46c30fa9991620d0732d2e519121a545605514e48b8fa619e5292253ab722e509373b8c32863e50c4490a9347c6b4789d22d96af252918f6859190637554539a092f4dd1347c4522e6632c8f41e2ea5) (br 156 (k 8 17 0x4cd175ba14bf2ba22e9aab0855b956992443a98a22e61adcaf2ecf224861abcc52ecab3684ca6645a2f730baa6aba82d3c32e824ca668bcac55a3f0742a844cc5782a2e9782b97352581a29657d5b445cb365061a28c73213245a2ea28514c2b2d049945d0a59c28995148a4a88b9654d22e95414f2a50bb82905194c55b5450c31ad5e4547f0a14655b2c3f95f73446ba214751565b9426290a3a9a44790699a484291e618f65156e694aa744cc12469bab0a62d750a328ea1a52a254755094a57475594a59e8851d53d284dabd) (k 8 16 0x11d42a93755949541421682a4a94c55e429513691e44354a990c94aae262a829888986a925060a26489294959e85d68294a228510a44af2948f264a545054fa48619774934af2b4911648f30513f5b956c5aea7452c972ed4a1765d5354228c65912229290c31908f17cc2c9a09168ba9499a2e910c0a2429926bf529069925497a8267575999338b87741d1620c53224cf604794ca84284811a5168b8bf4cb150a22e61a627910ac929a4350a9ea2423c83bca64a988552c2d97d24528a0e155da6ca53b45))))) (k 6 11 0xa74ac7707b5391661c4454a8e8cb2c6194a28291a529d294a95b85596f4f5753330e221f48b65c4c152b732e271f))
(br 141 (br 76 (k 0 0 0x0) (br 102 (br 103 (k 8 18 0x146319268f26e2396f131dc51c1c5166ea396e2ceae2cd2b51811876a1a3e8f1ac7744c4a8a12a60ab33795754465514a53145214648a5565195055145155d8c892648a5949846f4106da0859d068a0ef41ab9148982ce8a51cdc6721c8f8ef57a0a0e5325a869754ae0a16e51cdd5751d07ae8a310c97146bba79f42b53d25d1eb98b1a87455ee6e23cafa78bb2bc6b1267795a0f1705bd3cc6298e6518ab2a4b783a3e8b) (k 8 17 0x4ddbf166d11bc68de54f146c9a465989761d1c59aec65a9f33133516be1dd5e1665b5151e55c24a8a51849514a3688fa57146bb12e65a2733979372aea295ca322695996a1ccc4ccee91dbe9e5153328c1dd4737a3859ccd2b4dca39fadc61ae60bf7368d975785992aaf4bece196afa1a9e9b8a29accb958398a6af30c9315ecb53c2355eb34acee15ab30b332e8aababd0e18cb3143abaf653c5b52e8a27f459babd1e1674517639d5c65a8659a57335bc5c54d6e254618e6b992659abeae0b357d5c921262a56e86d048b09d5b91ec30952256e55d1ed1a2859a86a798745434da1dd3732c4de9244a3254a72b7999231f0abaf8ab32d0b51e9e2aca39fa3e274a107394a0b1f29e4592eab1475083b14cee42a8d1e47c8fd149fa8d6f07)) (br 150 (k 7 13 0x1674ad0d122ab9474157448b1a51b448b0bf9796e22d9e2fcaf2de3e2a4b1275af450c92ea9a8ea8233caf2fd4317f3735c4ea8285c7d0a46422cb75495a5e93a8532dd421b415748f96e7d1ae8b42856922588f254d3d4130ccb651412fcb32b44cd7e56d3cc29b8d74dd1f33cfa33d16a505196e42d3c1dc535094655a3c5f07da7a1aa0a672f6b8b74ce6e2dc8f8f97ec5) (br 78 (k 7 13 0x2468f4acb32940a639a467757a860a53d8e2af599060a14ed3fa290b3748c9747c5cba9414ed29a294a504c382c7c8fa8a1244358745478490e7453b946b711e9f9414f60a4290530c42a242490b494a68a114a521442d25791e6a21b457d751f18a428d3499c8a2a14a51b552d7) (br 84 (k 8 19 0x504a0a9f5d4a4aea2ca0a5e949171d23e439061a4af5f84a22e339af3b479a31acf651812ab56e08b1753cd11a88324d4328c6b96f3311e4990629c5c8fa668b08a46b450b452d20e68f2a6bf20d1f11eb708b4e50ad7a29948f91fd192f1a8af47ca13586d6d29cd045051668b2b4557499a2e459513ec750b7515a36812529b49ae48aae4fe8b4113fa0d74a311e4192629c5ca0a2eaea527d2ae8b4286a26f4135c10a56906491fcdeb722c35e3a7d28649c5c8bce4cb651339b8a29463ecdc8b55d9e1473720d6e4dd2b20c568819d90abf2de2e0611f48ba0a1c5168299ade3f0511722d5e4997a45c8b1f50a45c8320a7d5b946a5) (k 8 18 0x29e95a84653443468ab1146a51335694a22d333469a1ae890c28bafc831174cc8ba4899d24d236ae21a51940ab411579504de1ae418e76350d338b91f45a84449564185f22c835294625d42c9266299268b8b750946c511956b468a35d174dc7f4cca308f9ba86959062b4d13157e6bd16ba20a8ea5f3353d4134482ce6a285117529333450a524bf6288b9ae629b58522e61a67498285889a8f0daa6a84c52945d2668b859435495e542629a285047c5cbf47ccfa495f1b70a17e67d243a19ebc9a5394651f688695e51940ab4a3a286554156a9a42d144e5430517ec5ae8a2aca35e0a62924429059c8ba479465928ab2a0a52a24529e6a291)))))) (k 5 11 0x141344c32ed3f21b332673717699c7c2dd765052ecf0ad67c2caf)))))))
(br 107
(br 135
(br 99 (k 8 18 0x34d0520b132264a52d13a5296b893d91b4449ca3683a225710e4517a5a9767bbb95b52d1326653a22bb20a425055da671ba984e94ebb2724ea128a8f6a36ac8c196a5906a74249b919095da361aabb5a91b2ee66898a344cb5a96a1a26dfaed0e1772318306c4b2ed6b20caf65a47331771b14a425335dc4cdf2f14b4bd0d416361aabb919260a72bc9b99cbd1b48ca1a66919274b237056591146ccb415a7171156491f41d1b4e87510e9d24ca75088aa0aa346d11355760d71147ca15a895176a112a9b29d7ac304b692994d8b52f58648d332145b18c6b13348d0abb30c5fa0ad313a5d9a67b8d9054c5196a8a52c691a668bcbd056595150d815a553131a1d754d17e97cb6230b) (br 134 (k 8 17 0x48cc94b52926c932ca16ea5cbe8aaab2c12d979169d294bd1174265ea92c45391689d5d6e0a9ade66539872f25f57518a722d0908b2f4a72c4f74b213131461bcb79792958ccd966a851551a4a752d1641f5171b53a969e45162e91aa42a4d5314bd97a2f098daec6a96eb9a9609b979aab799896c8d8358c2dd37330b75da0e36459261dc8b51848e12b1a7653a2e2de672f26653ac54b414a365abc20abb29a8dadd3a548b745562152b72c4af2fd461a5132a4a32668b94eb12f596d3) (br 94 (k 7 14 0x26661a2e25a85314d584a2a4b4a52a515208b724c97244a52a50e212a925ca5899152a562bb10e355622764b96e5fd74958d916142b746cd5898bb2bb1b0914d9424ac4445a370735586292aec6d1135616b5048afd6a5096e0c2bf32d522d49b4a8b730d23898839531b32d62d30b122e366a976af) (br 139 (k 8 16 0x1114bd425b94e6a891455621646aa446aa154a276509149dd7432cd54cc873ba5f3510e5b4913bd253a1969d3544147924ceea11aab1368a1196979298d9aa9d4546aacb094082756250e5ecb08523e8b1b2364cd3b46e5eb754aec2dcd599854936855cd3b285118d88d9aa88aee4626294c6cd5858a161ad44ea66a5a862ec52aa48b255058d91b256464993346d430a55493a36ac4a2d654b41446e0a8b65abc829625487726cbb4ec8b2a6722ce57952951529d95ebf32abaacab109d9cc16360d622aa29dd6f4e8e694a36b10b7ced3a8591640a370565826d7e9aad51541622d3) (k 8 15 0xd29d2c4bf264444a14ca522cad4af0cb2ec85a8691e3d7b9797ba5828cbf44d6e49cec8da86899336593643cbc8aa728da53239f846e5a8ac8c48d434cd768993365cbc8d9970bb385948d324939fced4d16a8ac8cb39970bae891cb52f25ab2ca54527242ecea589da66bb97d26a6099c4d2f5b89693ab152d650df2f29c8b659654bcb151aec32e5e4a97eaf04492a4eac445afc2c565b0a6f135b85dc4c4eac5653790e19637ac5672bcbb49b4e6aa9)))))
(br 133
(br 132 (k 7 14 0x599522dd245498ea147c16654dd46a248b52ea9abd17e4d99e5d8bb5ea2e8516617b3d63842af4996991727aa4d554521552cb05a8e28db0c7b152cb2ad8e31d76264274c74cac25da9b4932d66524cb2154d5e91b274a92ed3317663d162f2f17e89a5e53875255662262eaf57612a43a2697b1d174e87722c8509ab32f56ad5) (br 105 (k 7 14 0x2c4ea42a0a2cd0da8a74aaaa242aa4b5a6649eeaabd145890e89cb422e6f416de434bda782a65a34a64855f8bd4363e0995493a509862a4995fb1c0d6a92856a3e92abd4351f1b1515163696d3494a668b97a25ccb0a12ad1f5a9525fb1cbd93c1c5e9322532d17e89c9d1b5248caf56b11) (k 8 13 0x282c7434bd21a598cb0e68514342c6d8f45236141978fea7c6e8b3309d9bc94a04a58b92f2c4798691f246a2b2d2f41caec6c6594597a0e8dccd8e9d04ed04c397a221e44bd565fb1c528a55dacc3090abd8dcb445d962ad32838ab1accb132b30bf31d171f48b4292f2c596bb8d8cb41c9797e215771b998cb2655d132479666588532d771b96aa4ab83ca26c31ecab839515151797929476221699ea528cababd0a121439a4a53172ea42aa42f6eab491f2fe8a2468f1bcbf8e97f52cbfaeb1e3641d2f4442fd2f63c6e6612f5e96652cbf0c3b3cbd1f63c6d434465ab5)))
(br 131 (br 105 (k 8 15 0x9ec8d1f51491aa69ea8b2724f1d4a45755224ea9a8a96a2854d5245cce7223ea98acd42a6b723693a2b6b57d522528aaa50e49cfc464a9aead2a58b54ce7e085aea3a476eab58d9234cd2923c54e82536471b9c9535953d4a494c7491a535d848a0a8e9ca3a8fa6aab30ca5a3d1b8aaf42dcb530d3a4096b32e521624a8952cad45b9622556a61a74631b48116a42a3abd28a2856aa98d854adc9b2fcc31428f95eb523abd8487327420aa0d1d434fd4b9ca671b8ac5c4cd4f2673f1058fa9f53558a5aaebe17f5b1fc5712a328ea5ac2457eb6178af274ce462f481264a127449aa62e226b5226bd28d86c7) (k 8 15 0x8bb0c978545572f09f97dae6617e63cbf4fd4c4cd6f65cbe261412d53357aaccb9193344d236192f4cd1704ecce5e82946cb04eaaccb9792661c4e2ac727e2a62e11f53ea62276b94a3abb8bf91aac5f8c6a1a9e57a46459467b2466f05718d37170bd47a3ec363c6c26e5e4a93e32d1b48d135597e14b55c6c9344c32a8a8ab2d5232c4f97ec74fd4618e21c6b5eb0d2344c91a26ab152a35a891a966794b4fd571b24ca306b1e666a5a4651b2d5f09)) (br 141 (br 139 (br 105 (k 8 20 0x4ed335044a6ce4dd1c4c96e5e8b4a46b99dca92f5620ee3a91241adc854a93b48d4750e0a48d475be96af2965044c90ab58ba88d4d474154bb7858acf374a52352f1e7f050ace7b214993f8bf7f0b55b98632cc730e8e0de4dd1d5e0652c4794a912249324ea1a40adcbd26cc730cfe514b52dc855dd3c2f4771a4795b90a3a9124d8bd2555e2baa2ced114c9152dd624ecaf0de9d93644a14b754afc414bf18d0a1973b8e6b322250a1d326585990e9516a54a641d6ea9ea0a9d1732ccee44a856f3f) (k 8 18 0xc9284b32a4850bf192b357a2c57966912745eb0a318da3c8d559916cc93924b122c8b3548a12f4d5292549422a57a9b84ad46a83dabd328894254c50c8d6b22257932478cc23caf91ad63f05795e4641a664b25e6317a1ad5e429ed36c725ea593a438a7cf499cbd4b63b2c4f6225eb122c8a1454bd84897af58ec311591a6e66daf19e9f91e41e1c2e94b410a9a4a7222250ad6ba8ac8c2758699cde7a2a4a52cd3710a65986790f6679ac4799642a1e9613a47996275aa6f52c8a8a14ed155ac8ca52469badd6231e4e9662228d5df86a0b22832ceb1883a7aa79b18659cdca2a52b594b4b978a4cf541042a473e5853d1ff1a274a5b48a52858f392829cc5450a7a9c8b2215614f459a494944d160a272a516722d3b428d257aa57ebb)) (k 8 17 0x5053b4a4a94249daec54916598184b55b94aa922cb35d94d324cf51e1229aa390ea92f4814444792f3b69cfc5a8a527e8fa5ebd19eb35dd4c5ad6e9d98622454515a0abaa95d9321334de82a95755134e130d1761a68e90651a3d71434bf4fd1f212a096b2f1476b4391f4bea647511153a8b2650ae2b3a1b2f13c5f15b536ce6f0855ea2296afc4b511416a69fc7d562f4bb27293976a9a1b2f0995a93a7f47d86c7)) (br 137 (br 105 (k 7 13 0x4fc9aa2e2858e4fd47390815a8fe9995623f395366a53482a464ce77614de7e4262e17599a4e84d5e1ab728e5ba4648d3b5ae5a51ca1cfd1f8a894d7c4d4c74fa7f4723f3b0b1a3a3e6f0ab9fa3eb799810a9f1bebb334fc99a3f398b92945c9928612cb25a9c8c74fc3aa7ca35a91731d324b53d2254311) (k 8 16 0x2c2b99f44796e559aabd204196a9a0c34464fab31373567e59a1b3322cc304596f3f4f8b0add52142d55993f156b7116d55e8d5aead4166b1a2d514fc799c827d163cce50a55c4bd562ad3ecb1359cc7d3a09fa089f99a2ecb097659569928d524d450b545da3c85156995a8bb11f4e8bb9f8a191f4730d16d528250a6661916a312f5845e9868219cde15637cbe6645b2e2a28c91916cb0c351a22919419792365c9e5aa6b1c122bd5593a508a12f62e59845d0a2aaaa48e2acb2549910a4a91799933abadd5227ebaa1a97aca25f0d5762a4aa52a95185f93e97a8c8faae10d535224aaac815eb5428556992a65ac819793f4bd1f918bd2a62ecb6385baf4d51326ab1c5b902a3a473f45d6b09)) (k 8 14 0x6accd591111655999a4ec32a44cc9ba869cced235b94324d23123b0a74a5a7699d1454b12b4ab22cc35961033d4744896a4e89d58ce45a68a9ea7279225aa27699cdcd588aec9385654b3ca5f431432cc93a5c54456875b29753658bb30c9c952cb1966ac564622ad52149ea969785ecbe2acb26666c70c76a96e2dd764ccbb31d862dc4ab56461774b2744a5335493b3d13352d772f12f4f6663269691abc3c8d64ce5e91b1c2cd235da1d97090ca6389d4ee661865fcee4e10ea92f437a3e8b24e7b4ec2ee4e8a97b91a6616282a7677395b8b121491a864f5432c6669d2aa42a6a5868a2c67e27c934fe96a913558a7a82865214a5cd667391434ed230f224d63334e8e66396186c54508d64c93d54c2596176bf4144f5355accc50c5622d3))))))
(br 131
(br 105
(br 94
(br 132 (k 7 13 0x2369ba668fd4c44d5954e6e958ab54cb793d749baa699a56a4acf3d11354e6e9ea668fd34a9889d75aa5749ba57854a94d50eca5a854ad67b2923294a7218f398a96712aa150e7b1711eb6a3e50539536ea328a0aa74d141b391e2ca3e50e14a695da0dd52a0614a97e89967506535d6a96b2314da5847e835345eea948c0ac2a695b534ad499e88f5e57f1d) (k 8 17 0x10b9962415f3342ca53daea1f55049a151b626ba8ea7b751941a95aa6a1f3524e102508ae30a67290d63e8b215e4f192a6ba4ce961ab5d555352a685c9e7e4a549464938c254cf51d8d84aca5492a61e44d114f49e9414d511a491d447132711d575537927a8ec6d0f27a8eda6eab50956391e0c29555a3615388a475b1224591eab4acba953aaa6a9eccca3a224acc79ac3c4f65291859a0c6d6a0fab51944996335548a0aa6acd7517093a475da0a228bdd4c2db4446eab50f646e94acaa6a3a2f65226919532ad2399a1f5542ce4aea6a95899a335d29f674fc8caf335b582aadeb208f31e7335566be0c723e73354ad8658d2724eab12c5197eb3a7ab75ac9cd648c9755855253e72accd6a64cd3d2a73747cb09618ca7335a385591a61ce4898882dec24990aa98e88da9e63ac73907f2567a9aa24408d2a95662f15))
(br 139
(br 132 (k 7 12 0x34457b34256d55794e66932b713d44cc718e4b90a955b99a6189512ac757a849c96b61c9b94a82272bf26f4ba2863ce4b2d15418a8cd555414a63a2875712aaf285499ead4204855388547d7e6595e28a735b8aaa873d2fd1363aa4ba92a6a857aae8fafca1a28cd8e9570eaa150e7aad) (br 141 (k 7 13 0xb125291a6e4fd4752ca5dcc4098f6532f166b27257d4ba2a0a4cd5d8a8af2a44d204779e8a4a964cd4ba2abca2aca8ae7d7735854afd4f1fc8f6705f5b98e9f947a78936786046e3ca529fa54a2b4424d2a91a96c757d0c54aca6696219b4f095b396266a97459ca824e4912d4cd16aa99e939575412729fcf62a2d5155d4b13363aa11395762aa4a3a7d) (k 8 17 0x14b32c52eaaa2a83374f4bcab3350cb4467a58450a868f8723449247ca134da4b0aa68a9a9454d6b32b0810a49fd3f5b95256895a82b7578af659869dae8a1cf529554549292a6bb355a87f4fcbf256a485891aa9216d64da96af0bf2f8964d9429f8d557b2c428cb4b9414d55212e971fa284ea334557549554814dc8cab2a4cf5110ba88aab29669614d5412e2638cb47e8aa0a7a2495d504d369141cc8afb4ac2a91aa46854c153a5099b791865797e58d662b33296b08cbaab4ba294b53e6eb18da9874531d379589bd942cc44cba983449550ca14e8619ad7950cca504c363abd7f16e579fc63afc4e8c363c7e6739)))
(br 104
(br 71
(k 7 16 0x7b8aa1e93d6c8aa1293dac2a75b2a76b5b96c18b8f8ee88ae2a4a12b7a98f68b2225781b63e88d4e4e84aac2b6a3ca6bac0aa282a6a2226b22cab9388b4d5272ad4d9c824e9a8ea546514e75214b3ad6132322a15eab93d2c8290591a3abdae29f8b55051d5b4852bab4a734d5d5454169223a82c8d39c092351c49b0eae4e4a2ca63f1b055c9d6a5f9870b)
(br 161 (k 7 12 0x1262472788a9e6f33e938c324d4e278de3395313d2e2b29552d2363c7c24ea7adc87a9cfc47d115b9465398f0f2365ed4b46c4251b618b72bbb894cacc71273fb5863a56c31223d91229dad5646d6b4ac4490eaba394d555054d646af) (br 143 (k 7 15 0x257355554109aa92b7a992b61c9c29cc5add1551c93a9cfd392be26ab7a98f6a3c3c94a92a6a4e9cc2415f479f85bd054993a720c3b397e66d16531b13544505a985660a9ad4d11559355051160d873327284c8d0b34e39ac6938f6afa8e91a174b) (br 62 (k 6 11 0x32cc34250f06921499a499649a22b70992556e7f156429092256e5a8b71a48555c9954b1c334c35596e2dd5297) (br 170 (k 6 11 0x61956524c3a9c9d4b2530b135a9c3ca099a2c238d765259d590c72ad5f339c9494d432ecec1ab3398795732d4984c8c4e6531124e9aa7f1d09cd066715) (br 53 (br 197 (k 6 12 0x505471ed0b12e5387f558de3d90e4164685b2c6389e3791546e7eb2a4c5aca0cad6e4ad294250f46e8e4a54756d8620b8f4ae46af16a9c905879394762b11) (br 206 (k 6 11 0x1274cca0a4e99e3c4ea2cc75ec99a9691cd449d1546d7e3f91b87d4c9aa137118e858c721c9737897278855cccb24d115f8b721d0b3fa1e4cd0943d2746d4b13a8dd1c84b0c9aa9a82c8d5f67) (k 8 17 0x57ea69fb2d8f595112a6c7939c09298890bb2d6c93926a3a66a5a1624caf42e377331ec0aca88db44fc58afd0f6594b48d5e4cd0f88acb190b72c59688c4c91a3a94d2484a362dd0b48d0a2dc8748d0b65a222fc6f2373f498445294256f3352d1b1564ea374726687a12c31299aa9a82c8d5f6718f1bc58afd0f6594b48d5e2d53988aca2c46f1fcaf43c85cfcbe353816e58f44565bf839a4e438464d772c0b1ecb28ea5b0291abd6525311ad869215b960511596da162cb44626236bf4fc6f23693a1691b2c8d91b5b941a398691abc93a1f6520a8aa9b11b3f0494a729a8ab42d0999905919355c752476da27e93a1ecb246af445658c85bb2d1189887a1c8d9772366693aac8dadd53212c326a82a9b2342ecfaf))) (k 7 13 0x3f8de9f9155faca9316a42d5c549565b962cb29691abd1111b59526152b72c4ab65aae2533548d5e888958de8dd1c7b26693a36a9aacb5a1289a36a9adc8da12c30939aa0b2342c8e55caf44458b2c9a93545596651325a9c4888a0a46af55d1195957d18ee2dd5348d0b659118991c6b67)))))))
(br 99
(br 90 (k 7 14 0x4cd094651f5552342c54e4e84c7454cd485a465753f4d55e49d09b295342d414d6ae889092229c92aa1a4cf457a222bd42444ba252c333d5f2d695a53532ba9ec8c2293b350a193a670b4ad9c475414e51b679350d638c455646e4614e55c9d3385d2c8ea1630d4147494a3acf48d0b50aae4fe231303557a228f88dd4d5f498ae2151123cde46e16bf) (br 106 (k 7 14 0x9926c4cabcb72fc559365f95ea89329115e5f9e45b89548a263ca84444f282a26ab8889e6a22be9628282c9d1942e8a57c9342e7e32cb747cc328494a46af8d92303cd76b2b744d0529e1e9d057903054d5325f8595e469265431505bb07414a51d12357d9d2a5fa2709) (br 84 (k 7 19 0x2652aa591b24e0aaf27b5f11b43c8fa533329ca7a3e87c25275302555f3344d1b4fd494ad1fa0889a56a4a3f4115c7b9a9096265244e3a4153daf87d1148918493264a34f6a6b71274ad4b44d1fa0a3a47e6a94a8a47d294d672143734751f8aa1e4a51384b3c55996538a9d3caf2fd1f9991d416364d61e54c9992653ddd4124ea0e251b9c859d264494e9519613231493790299a7e498994ce370b) (k 8 16 0x389d56551424688a6a75514f33911234a722bb4184c545796e8508b0f2349f4a4a3e8923d6e30c899f440a8d2324c8b50a160fe8f8de619ac1c4813e9370528d5608a34adc6f24d230f251a0ac35790b30c82aad4e9d12630d5e55861926a32bcab0fa855097e911262dc939c956368919d50b14eab489354e62a48c811e4b7428c342c2de3eab88f5092324c6f0dec35794e690a11ed1f5ba1623691b0d5e539e40df414d52330d5eaba3e894ea548e856513aeb4aa2cd511246859c89236851a22579b51d8a86d5347948e122dd0b2168aa9cab0f661a16a3055ddca365a16ab987134e97e99))))
(br 84
(br 159 (k 6 11 0x16b1b4545aaac29d6a57a4c5251fa091322b6b58860636a1dad134563a4550faf893b2c66c7ea6b71478da4f0b) (k 8 19 0x1332dca2c6ccb42c8ea7aaa93982a1ea298c46e7a8fa524168a9ca1e9394151d29998cb4ce167724e8ea8a94a2c9ca3ab6a7a4f56a535415ac8fd1d0ba2889d053349d0f335398293d4e62b2b23e9489eca65620b1b52c84cad158e9054f51d91a177b0b4d05754f4b58d91b42c57e3749a29552868fc75454ae1287a2b7121e84ade8da4ea2a525ad4757d0b48d05536568ad9c9c8aac8d458493351537879556150b46d459482fd2a4296b2357c65abe5bd050b938bbca54d23547197412728296b2342e568ad7443d15508b1aba3e6597e27aaac25454a48fccd3930aa293982c3cbaa8b27a4d4c898b7292204ad509534ae3eb593a5215eabc9d2b4a513ae9530c590e50a92b7a9a56a594b67c9e8a153ad8ab998cf95c9d139c857226a1abe7b21c9351ccf54c50e8a4ea6eb1878af1625fc7c44d6e55b2e2b35))
(br 149
(br 64 (k 6 13 0x4995653ad433d0f50a22498de3ba3e53b0ccb0694e91356842a2a9ea854920b1f4aadc2b4cd28cb5b38b24a909454d53363ebf) (br 59 (k 6 8 0x19e5595a61a8419aab274d550a54878fe6787f55c61a8e91abccf4ad9c67887a7eb71fca3a46af33d2b1f) (br 54 (k 5 11 0xcb15658b3c7f2b41bc8763d4745586669295059e91abc458af8f8d6bf) (br 49 (k 6 15 0x23eb721cc333c4c94658afc28c7f30d47334cf2ad2357926122c3505094ce3e15b2ded6a395667a46af10e559328524ece30cfa13a538ceab10a2aa12b72c54295) (br 44 (k 5 9 0x509cc5aa2a84b552916eab10a9c8932724cabc39a156a2d4b7508b524562425aa95) (br 39 (k 6 10 0x2dc871bd4710ec3252cf16a84c8d0b14221cb3a8693252c333d23579814a53f1f69228eaf48ccf42e3e95) (br 34 (k 7 15 0x11155ccb52433e2223d0c5593b1f1f44e9563f9965694ea1094aacc348d5e13561855dad6e67a8e91abc2bd6e5a96c5b99e5aa16861476196e6792955a46af10f48d5e6955ece0dc794a53f8f8fa274d52d54295) (k 8 18 0x21c4e9acab19f432844394e679054a63e3eb3a50d24509139c8d23c91244c79ac9455ae9294cd416aaf618de91a1628484b34b1132b5558930cf2dd4748d5e2daae4990b43056932c32355eab8d242d9c84a671f32894d143d264791845ba3a5fc25aa07114d1f37abc8fadc93284d542c5890e8996e669a428d5e0d23fabd1f5b99a43a253a9511f5b8de3f8b16791f5f81c50b4e8e66a97e5a9e549085a74d52fccd2d4f3290f22dd3a66a2a690af6199a3f96e5f91d91c252a3115d214d633e863e86bc2a3e20b1f50e9216d4d2766a30c8533417d0a8f926b719c7f33c2d4b18fafc59d8630e868f95621f294fd6e5754167abd2a3b))))))))
(k 6 12 0x145575191128ca9649e8a9f962a8a74aea964a5751764eb5055a8557a9a261e434a7667390cf0e67bbd89d0c293ad6d62bd370f099175395a93a1e455ce44ed65422763f15)))))))
(br 101
(br 102 (k 8 14 0x13b28c8accd0b44ca9ac257652a2aea3293d22ca4a529ec254a46d1d82a2aa92769189d2ac99a93294f87346cda212c522c7d3b91d43d1b42502454a554cac21245a94f62947b378a715e8accc6f2668ec6d095585253f99a2695cbc4594e3ea135357d3e2663ec9e16109aeb32c2909a4a7489212a5123998fa84aa56ec72528c95d25e8eca52b939274a52ba28556a72744c739f891a9755297455367213994d5494d1511127a2a3305536661d5392c494d9c5d50555a46859ad1f1f63627694b2b4d5d56525355476124e51912e45aa48928e8ea44a3a229d8ab4418f39aaa528ca7a8e8a7acab6ce529267454753d8d863a375315268ccc8db0e2b17) (br 99 (br 138 (k 7 20 0x4152b29f130892a469264752f4399a851a7e2246cba09f51aacbd2fc960aa5e917351565f97b59444ae47d1b31d4ca99ec6f089a3a8da3f53bcb4a2fce24ea4c44666959274ad3f15753476265ae0ab721e9fb7e5455553f56b796b3442bc9db3d54aacfe662d7354feb62749fccea60aaa8cd5534fe9695cbcb984b9372f414a5cf4bf9998b26c9d5dd4fa9905174bf95a3717) (br 135 (k 7 15 0x4cd1b26a9fc4c51893daca6e0c3f2729392c570965ad7b5264e4da7c59e8a82af616135d15555466aa689da49ee662de9cd450989933a5cbca5a375f028c89566bb355253a9490a4d55226668ddc5f9ec999a32f9c92f3561323) (br 132 (k 6 9 0x2fca34bd1d4f45f94645e5e505675567aa6ccc4652ba99194f62e232a54f4d53165f1316eafa2f1b2726a939526aaaea3b23) (br 153 (k 7 14 0x14f2bd6b26a4d55d5553d27b4922651a253a2dd0b4f4f35120a8ca14050c14a34ed4d562747b5465e2756e2fe17452a62a755a0a56aea46a4a7a516522baa2a645d05e2edd66aa90b9a0a4d0cd515265e2acb7a992f2fe47390b7a9a468ba171b) (br 156 (k 5 9 0x2acb70af2feba2f4ab5395da095d68c8cafcac515054a6a63793d5ba4653cbf4f62f1b) (k 7 20 0x1565393eaf95ea79139ea932715393d2c089cd52b524aea0b411953d4e8c236a644f53a891642de6a95a7a79939414bd4942d441469d93cfc9493d5743e94e274af4c8bb350a79aaaa4d485aea928ea7b755a64e4d51b9faa4af96e9785fd4ca385893a7e9ea53531bcb742c9ec5e3745)))))) (k 8 15 0x7348d2946c4291b4883290a9924442b12b4a3258b562a162c312335a3e7b4eb44b19062de6694a46253232dd3a8daa4534661e5aa47cd5418a6c18d54fd052c4831059994d3a2c4851e6523448b3188aa772f415494ad8606368a561ad2b4c9869d51a7caca6697a7a4cca348cb7295494fd160de43b551b2ac91a74b73249792f99a4651a944765e43946ad68897a7e9eccd2b2667918c872929ea5643b0c55a8d3e5844a51f9f9a2a4d356d2f250d7443d2b52caf978610d4b1c7ccf5f92f2ad462cf4b2867b4523aa2dd42ac9d2055d428ab5527ea0a92ca8814a6aa6949dbeaea15f2f08999906bf28e8a22e8da53675567aa528a49d2f4749fabb4155953505178d8934ec555309)))
(br 97
(br 99 (br 138 (k 7 19 0x5b5455656557d5155936458acd0d3d416d73514688a6e0ab26d57c1ad6aca0a9ecd54127b1199d744dc5c2be6627a97ccd519aaf6c2ae2416bb5b02bc455724d1f4e89347e125ad5b2a8cd4f5162ae9d20a51a2d0999d4c9e93d335174148fcbd3a4f5921344ca129ca847d9bcac1329ccd51d0b54ca726ad954211695a86e6ab88b4752f4257b13067d7682afa72a9a564ae3a2d5572bcbd8ba3f1b) (br 132 (k 7 13 0x46c93946a2cad1f1274a9475511e67c4c44d3746caace6ba2aeb5585395567aa2ca49e93747d434ce534d050cad43555339e92bac955668cf89c5c9ba3e9ea92b399a5193d28ccd95c74388bd9cb4a4e6ea1e5aa146beab3390b59ca869bca45aaceacd04ab95713aa8526eaaca264e54150ece9512a452ce652ce89b569a535494ad3728ccd8ec8c143652d695af5499e84da54553569a4cd1f4ae8b2f) (br 135 (k 7 16 0xb529c82abcbd15193a8a94dac5b2729394682a528b25e94a6c2f4afbdb5626f162d4cd4a6d64e49d2d517231425ec4c1111866aa896794a935d49d3a274b3dad53535294be8a26a2e8ea79514491b45394357a228fa929d15e88b467220ab2ce43aca545669293352f44d6a5ecac5254594a471b) (k 8 16 0x149b7b3ebfabea7a851114291911a1abc2869ebfabeab8d54155f1b12e1649926a82a7a9d23a9e9e64f5112a3ca26505555d5350f25765255a333d2225ec4ca9a6b2f93ad4576162d65623e5795651a74948f2b58dd14a0867a2c7b29cab9188b2ae265f5052a711345a35054347e5648d1720a67abcb520a8b96b491225ad945aaf51f8dce4508ad9acab18c7b20d5e25f35415554f497a7a79a88af6054f1dd4947e8a153a8a6f5b23f2b9c8711747b264a2cbc9acf48897b135a8286afaea75452d445f1ea7ce49747e373325e959554ae925267a284af47e3620b11a892b2531ba2855c8d134ac0df05255232d54257a3f1b9c8714e5751d555514ae9a3054f448d0545d5e8fc6e66cd)))) (k 6 11 0xd54e495c544e494a72a4a544e65689a7e1eb521f1b116518a368c242d6371711b458a34f857c6e2ecd))
(br 133 (k 7 16 0x16b1374dc6c12650a6c5f47d5252d7712a9b3356a1635a936935f88ead57a27ea92fcbd51899a3e4dad4a32fcbd17d162665aa6c5eddd561dcbf20a66a965057e8b0778d8864e8cd45c8c14d2ba9d8c82a529ec4c27cbf45ccc335565f9525e98c46d3f0c68b10ea62748b99a266b15627a8b5a9527323e48d3a8d831a67452f49ead49d335167b1414750a14aa95149da48c91d4ab26542336225ea8e4ec7) (br 95 (k 7 12 0x95a8cab44d1f11f29e568bb348da229a887ac668a3684a2e9344626b50ae49837a82539ec8b93895a4e1254ca31125398b2316f49e470908b91a13332a699c555654cc51268f126628af2312357927b398a8faac1bc5791a8e3617aab246a355c2531b23d5543ea691a2e9344626c7) (br 137 (br 99 (br 85 (k 7 16 0x24d110fe97a824ae2249a745bc5769e4ec7a468b2562865e10a95b3e9633d26670a19a935a08a12f5115064e8e80d5adac315a0d94b516abd444d19799b3f1515bed69797a26ab8a7e2dd675857b2f8accc506a667895a865e919270915350ad6b292b17d679afb5d755312750ebaa9e3d4f12664cfe82286cf4f6528e97b1b) (k 8 16 0x1295aa4cbd17a24d6a6784ea6d6e97c553322e9fa3216ebd25f6555d362dca94f51595c252729e3fae64a61e13d94a0a8ea5693a989343ed63783f96a52d94a9a537367c6c2156e5a95246d7a19e4fa7f094cc6059e9fc6c99a6a82c3d26889ac424a52a5261aee6aba227312b87a6684957444bd4da4e139478fe932530f1be36830935e887a9e3f93e934456a10587a9e4f8fe934456e06949c3ccd49e468ba2c5ba7e2f91e37822d7a88d4d3e1322a8f284952a124c9f4459e5050f91965256bd4465e2f63aa3)) (k 5 9 0x58d0949c2d5a31b04f9aa939aa12689370f22ecd)) (br 85 (k 8 16 0x1a31b095aa49f34546578a34ad3d8dc244248ea1327958b54ae36cd14b4fd51b992f0bb35476864f51d415262748ba993f22d464dca322c47d06a19469d14639a86b5abd3f939594f49ea3f4123f2f848a7d74ae89d41b34a3286a9cf449a864196ba589fc556d297452e9832ef4356d4b53d534fd469ed0420d2a9e8ba6693f51c745ad83498c7b3d464f45156b4ad413263f2726d77a9c16362a2546a7272d6a9a2a94ddd0913da097fbba9e504bd47ea659ccd94c6d2f99949444a4a2c66952431466689528e9228ccd416229d2f4398ee41946668a13160aaf266ad889314a0ccc4a94693579392d4cd678fe3351dafc6c47d9a5756d536b25194d97c2646c7) (k 8 15 0x1030f25e948a5d464e49d5249d9a34443cf633caf5d25f875067210f2beb6bd9eca9a828b14262a6e66c72561ecae9029b4ad6d4bcad941459374d4758f0920a142a92d49e92abd09ecdc5b20d26af8b905336be254cd4145797aa4cf64623c99893578be3786f47a1e2bc8d4616295b3495abc0843b224932855224d4348d5ec70b5334b1549024a95e23abaad4b12bda20fa4c86f50926a92923463a3dabd8ea3678cd43c549a2a326ea6a3a9193725c8348e7a5954982841abd9a1bc5f1423068533509a4926cf28294a4648e3aaf20b0f4fd468fb1d6f1b))))))))
(br 133
(br 105
(br 136 (k 7 12 0xd546c95c3c958ad264aaa764e8d887b56675126e67a3e159aea64a89e444ebac0ca4639a295932a4c764e2fd3f4dd3d998b3a32b9ab61423ed65316456795d761eb50d15e9325089d2f6eab28bd34450ca499aa867d6c879fcab26e6399e87c64598c743f32995acb48c99ea382b4d1428cb6510a4e9a3752528ead64e8d8b599898a5b2b5361ecd) (br 106 (k 8 17 0x9922533538ab46d42c71328ba3646afcbb12b14e55b1c8da564cab33da297a14993d15338ea1a91093a33451279ea63516392795a3e29d3331e2e47e3611f53b1e1e9d17e2eb492ae9923a7917aabca64e18e5eca5198785093ab32f43ba3e5fb1e36b50b52557e47d9e12a46accbb2ba89ab453ad5298b84aaccab1334a94655a44b563859aae8fd151d9588da9699a568caa22fe524ae3b3755d4f2532747d1743d7b09) (br 141 (k 8 17 0x2ce98af4b33450d123a4891d256659cb368941346a686c9c59e92a99a2869315ee6f4f1675e9a259a4f47043aa4b5516920df6b51eca6594f51c6fc7a773f1662b497264cb0855496a590875497a5896a6b0995a89332e8a66cc45499b0d0f64397ab35fc5c4ba8e9f97a68a1a59c7c4fd7e152bf16a952c57a4b5056892919a54cc62e152bf54d3f2531743c3c659425197a5a9094b4850873466e2faa443a4eb5478774b4cb2856611e35a1d2704251e6b2250e3d92e25aa4a32cc5f5f882c9c5f8f88fad4ab28d86c719a9e8b510291b1d0d4794945d0d5f8774ed2d10291a856631e82d253f434c729263a0a86df63ecf) (br 101 (br 166 (k 5 8 0x2aaa2acb3f53d092129fa0b1f27e2c4bf958a927ca16397b0f) (br 176 (k 6 13 0x9489d3a91d428ca546ca29d4f50499a2c9cae93da8a8ac70a9ae8a9264ad27485a2c5c8b88f53d7e63c24596d65ad4548e4f2d25ab2a8abc929aa91e3ec3c21b274e99b05) (k 8 17 0x42545414a2a7e96882c3d765e882a26a90b390e9f8b90587aec27c7b5499abf21254af6d68524e589455fa12285098b8bf2c61e2a4a3284b343cb1aba6427d098ba3e2c45ae8b05878a73f92e22e5e9ad6f0d7295e440cc57ead0bf45d1f19b0f42829c99b5c9cb3aae84c5c8b98f0f47e8a49c8b98f5751d1f2af0fb292747d174cd0f594ea2d71711ebf28ac747ca2c3e0b9d23e47882d449fa1a4fe2f45336d6414638bf31e2f458790f47e1228a86afd5728b0f2271f96e4c53cadd5eaa49d1f96a125561e43d2d426ca49e0b89312389334250f42847ea266a7e96a1e84d54ea328b5c9d0943eca57493d44cd43e0b7f0a743486d164e99a1209f5493a5ec9c96a673f638cd29f455753f4262e344bd31e1e0a74f91f2753d3f24e96a7f1f086a7c6f99a9e9fa8a5154f93a3f1743eaf75))) (k 5 8 0x214cf51412b1995a925ec3ca493e5f8bd8799ea2c242cd7f33)))))
(br 99 (br 101 (br 132 (k 8 16 0x96aa24ccc594a3691d9cb7d245468b2b282b7ab6b2aaa5155d47555c792b4a6b227a2d97f2d4cd2f4a6d6354a52875591cfc5854d6697e9e923ac8734cd2397d7c27d6528552516de3159a1bc874bc629ab891455527e7f57145a19664fd45948aacf545998bf95a5f172b25055150d174fd2b668a4d3545979235f84fd4a6ad355589c7c27f2d4ad1b48d29519234a52b2c64dccd7e4b559535196693f5246f49f5dade58553452934d97c3c5555da0a524fe5a564bfa4859a4640d265e293559989791e50aaa5992b55a9453aaa599d499a26479967b27) (br 135 (k 7 15 0xc52249904ca9d4635a5e5160a9d10528d02c2a92a52445195d1b5263a8f64c511408d152b348892f48d442449945d4a6899abf2f44ca36a69555754d62449236aea666229acea368bd1652a906f15d474bd273354e246a75f85facf69265a94a51917797ace5fd252b9989f3345edd4ad99b672feba152aaa64584995493a53a95a32d) (k 8 19 0x89625194a4a905554a52256a58cb441f55294d042ad4ea09a35d2929896155d110a1315023d863528855e93f4fdad4e292a28a9a889f3ca9ef227e9ecb4afd14a4ab2829599ea62a2a235d28b794c93f2a24fe8a6690c26496439562a54952a469d15347ed64be8e5d4a5316472da08133895667a82a1a8e93d6cd47a4d44851e4a4a532d14acd097a3c572cd4a3495f4f8a541556a96885fa7e97aa489966cd5162f271122c2aaa473f54a32a38565224cd44aba5e2fc42a7caaa92a2cd09757cbfa29e455a5f6328a559451a351978b32acfe2ac974fa764f33119a2945548cd17da2aa26125a991be8221a8290aa92a29d33411f2752cb5a214391a8a98cfc488faab97aa0a2327ae84dafd5f2cea4cbcbf8bf4d8961bd232ff173f99849aa4a1d1454b362f1b))) (k 8 16 0x28c7b4bd1f0c32ee2229c5b25ea119b11518b56ac3c50a26b994e4fd5d565555452f1a2aed2d3152622244a2a3a9ead5ab2702f93a2e246a92acc325ab3152519666bad93f43cee30cb3478d1265411aca48d19694288acc5a99b2314945d6a66b0e6e48c9ba1ea310a96dd4cd4f426d525596a6b27e8bace862ad432cc86b0e3f1b1865980fce627952b349cab25c48d6ac34c95747ce23d91f336361432f518694bca344c89c7dab09)) (br 103 (k 8 20 0xd546c29c832fd0a4ae222b542a312d95b0c15b1722e8a689175a9520812162e86d141dc87a0905574fa459a250c32e8ab32962ea922e5f89b97e77285668fad6364bc4eda2619170f969171664594f47c8b9f91f68868aa52d86a2f1b93aec32d572ce4e568c92ac872fc3f94ab38da1e51423c9f54992599362cd4a50b2c599a29bd3418654966accbd4da294aad16668c6c23d5a5594a59b557655cd5458a12b48b27c3197e89aa52e3449f12ba29270dd5729c874284bb2d1b52aa5464a53722e5994695a7f451a29fcb52317e4f4775993f8fc6d552762ce8a48e3ad55ac24849174ad0d97851a5f2da18599473f1ec8514642c342b54226cbf42c5e362572d23a96aa228c719fc3486c6c95c3e22cd) (k 8 15 0x9791e9d24454a4e688a98bafd1f1275d843c9d3d2a493cbd4e27a97a5c97933244bd164772cd2ebb1134bc875da7e2e29caaa8a7f08127d5227d4a56aec103334fd1354a5d7f09029d2754afc93a7e12a317a585295154d46d7e252ca94b455954d97851a9c9f2fcb1414828a74f8a947d7f2b14e5f94a4fcfc446aaba929b28ca6aa0ad114e4f962bd25e2eaba5888f8295514597ccd5d175a2c154e4cc935fc5c51945574bf4162e5ea5d770f0a721c979fa8e848ab4352b0ce51acca9256294a986afc4cd7319c55accc353a7c53a5e4e13ebb2fcaf906aba225fc9c9724e5f92f098f9332ec4ba9e4354597ad616689d5ccf278b90d0548b648a0475234a530d2f1721d1f8d8a2a529f46c515294f97f2b131a2ade8da124fe528cc5c94a3682a228cb461ecd))))
(br 105
(br 139
(br 135 (br 101 (k 8 16 0x334435526692231926b108d8299a6aaeca2a1a514d12b5333d9aa45449912a90e21f4ee869529d588a2ac6b20774ccf6539629d24d9ab70435228c9dcd122a9ab22a95886b236a943486b460a2350d2dd9aaf0b3ac26ad152b4ec93d0d71465622769d3550d276bab074522286ccc4e8e2b8d0e0a23298a56a1a748128695c352966a7c344a98297ac7062cb638acf6b60d3e514f65b9264c422c3676a79475fd6753db35c64626c932de3653d334d438cc4a2c3656bf) (k 8 15 0x119595312c42bccf27e8b05163351862749f5a99e15f5921d834158e4ad234ed7e0cfa18d6989434514e9d0a195a9f29133a2a8e2ecdd5b392e69ca9e434a2a1359334bf4142847d4c6b25fa0b3903ec14bf9cd86564ae6e2c693284af27612acd4150a21a40cad262c542a716a54c814352a4390d58854903454360a83a1adc28650ecb5d28715acaea2a7394ed691675ad753516a4491a5ec557e262a1ace9d2fcad829232048aaea9d16b294dd9b110a994eb1a18bb50ece29d3b9b855d7f50c674392b67959454cca7c8caa84623a6286cec436ae5bcad7e27691a66a7272bf1439ccad0d445312731582b54b38b72eab3a8b3726ecf3b9672c50633c57b34872c536264a9272a4a2224e52590afa29ac30d6a6a9652bd57a2cc57e15242d145f96f493561a169526569fa7745444a4a56a7acea1ce60b1b)) (k 8 19 0x355766195a58a7d4f1bc2c4ad4fb1ea7d2d3f1fc871195fc0fd7d37998b09aa9bcce7e3fa9eb716e61b1c2235d8cab29492946495938b7232d5446d24cc992b6962aea1cce7eb50abccc99cfd6e4c8d9b3a9f2fca0a529accc4fd2d3f65aa42529f2fd96435294dd6e8890d4de7ecd1225a84896a9a92a9f25d3a55cb59485ba2d2b28e2b8d6cb63861b1ca0adc4ea5263a6e5556f5846531d37bfa7c355292553e63ebc2dcff8f1312cdaa328b3196c263a6ebf47e673919627cb716b556a9025566e354cb2b6528c8abadcad50ccb9e8cb3561b09))
(br 141
(br 135 (k 8 16 0x33cc3a2abab3cac5aa673f1478997ec7133848da5496a292b56956596af45156ed107d4ccc310a4aa8a6a99b098699f434b151e922fc9527f132c57a515a33b16aba86aca54d545391ad3116abacb46ac357e18f75254b55fd3621b495453118e5e8d7752d4d5a188d2c4d565c8c2feba2fe5a9599a68c4425699d74d154aea668a6cccc3354d1a88b5986a4aa6a3ccc67cad3ba2a2259ca7a56a9aa53f2466796e5f9866ab1e7305) (k 8 15 0x1474ecaea56a390e9f9111fcb521a98afc574a1bcd3c8f176afa3b3f5bcdc27f4128d47415295bc9c4152d5b89bd344cd3b5bd05114b61a139a6a229da8e5aade7f1f02acde5f91f4ce7e688cb95d045ac45292571da386360c6947447533cdb062cca162daf59c8fa3cfc2854313c8fa3d3d1f5ad6e24e86a3d4f21b1f61b1c0c5dae6e4b4b46fa0a8e82a2214d4156e40a8e59d94a0a0b73147a0c7c5b92ea3cec5ac467e3168ea6251d1d50a0a40a53651419ba4f734b459c465622a96d3c2a4cd5bad6bed04c34261acf))
(br 143
(br 135 (br 136 (k 5 10 0x12b3449aa72b4868ad489234bd8aa9abf0c74ad3a569a3051a2cd) (k 8 20 0x15360d5b48d4714faccd4afa470544c29aae12954d1454d452d256cd2a7095b8cd38899cacce4353531cf62469dd3d8721a4168a66a4696ccd0942889ced5b4792d425334d0bb9a8bd56c99a6dd44f95e678cd2c513162aca273522663c8c4eca9a2c156e254cd44d054788aa4e56d645b90653ac51316f054cd0c4ad3f5b8e23d90a27691cd53f4ae5250d3b4ad6751d49a2a6e44d8e17646c8d5b50d3b47845b1d454ad5b28b3b4dd333926a9490d4a4c7918caa4f354a53e4a545a393528b394344d509a2a1aa3d3676cb09d546763582fd762273950e7665cd5294153e2c49541656257354a5056385a90b39455514257a424b14561ad5)) (k 7 13 0x33d2351c4ee6e4badebd93a9498e5fb449c8504b5a3a773950e2a968d54ecc799cfc5a912949aa54867a8eb5196c79c89cdf4972056f354bf31e6624667ce65a2f42dd6a9998f3932d438acd44756eaca4631ccf23d4fa1884add3fa69aa08999d46230d))
(br 135
(br 136 (k 8 17 0x2b294a66bbd4c456b6b9a0b3b04fad6522fccda9851a7d3a565912fdaa263592fccd4e62a27315b68cd153aed6591b289f2fccd96866b23652769a13e36a7456a04d582cac19f2b2b4af32ecec184fad4ad5f895a760b352ca51a6a8285b8f629d3e8f5f5611495653ea3a773715d8cab23ca0459eba9aaab295a9394b46d4c912334ad46975564cd4eb446584ed7555456b2ba8a3b39674dd6a28c8b26c1ac5f28c77b3cad0e2569d3460a2d4d15fb1c24661caccbb3865a8c89ba826e724a6bab54554dac8ba09f96b45332449c913150712448147aaa98ad57ebd) (br 130 (k 8 14 0x47abc992c4a91323991e5958f3914e5f91e43495d5cee08923cee9d2692b2633bb2898a669f18e6899b651a2639ed0a28a8698e4ecad15498346566b1dc8f57adc50c9c9aca1d36565153f9889527c611b4a99a9a2ad09d664990af27ece25687394c515958a72dc9d0994c656af63a1ad51434ea2a57cafa7d2320656534455514ecd54554895d15a224e91de599625695661a0995b94653a74d12464faa58ecb066aa55186a6a17ec79c89dce49ce2c54e8a9cd0c274855967266965a2cc65749) (br 148 (k 8 15 0x13f26250cad352f5091379daa6958b54d545ac90d3452b899134dd5b2baa299b2ba6965554b2aab4dc493528b592778344c59535aea5aa299a84d36d6435552ab57b0adc338f6344d6899424fd353444ad6aa2aaa9a95c4fa74b589fada56c7518a348c5f99b3b18f1347860d594feb635afc35dcca72669fcdc2f4a19a98e4d49568c4c2c5432b5bce4af93529b459994f57e2626aaa9273356e8e071aea5b652935529295d15352caa2a6a9fa57392ab619d95d4250d4b46897a86a93554d646cb0b72fcaf4a91a5882bd8e95a548d2f50a27c6d25432ebac755430c6f3c8c227e72cccd53a2553f31c6d14285a2855e562c5311c48f2857a4ad8eb0d745e98f5513155d939584ecae722fd8f455a818489aeaa6bd2cf2b13b4cd4d4ac3612d5) (br 145 (k 7 15 0x2d4954da7695b0c498b56195c98a347b2c454cc31ed8e44d3a2a4d111aa347ce496a629aaa64d5555d52d33509a68bf4ad13274c79c889a3c899ac5da76a70a7ac99b2ba1adca189d54d759ca12989435865a52454cd52b2f69aad1024e58ebaa1aab89d31c9cafc93334d222d8f31cf64551a2ba98c3562cb1595e6a20bf59ccbaecacc7266bd9c8bd5a8bd54d2b848c7204bd8aa622c61ad5) (br 163 (k 6 12 0xa1a72d14fd492ce2d7395369e9b8c72ce8b1168f66e860a95ea2e26bd94f4dd4364423e726a98667c4e76227394d98359c639024789f6a8df1358d430a94fa4f3b17e9da4d9735) (br 166 (k 6 9 0x5161a98cad094cc4ad3fb2aaaa2cb5190a94e56e638a8d64b3ce5499592b5d549516622ba5dd1575257398c94946463ce65b35) (br 169 (k 7 12 0x8aa929ba322c4cd96d0c958bd17a9dc54b3cb4acacf2ba1cd423296cd686ad17d6858fc1b764ceb22eb4f5cc5398e47aea96d0c5862b5915a5dd9cc793a5195ab397f2b9ace42fe569fa1a24d3b2f45da1a5ea77154cd270a1d75514554f4ceb28c9599ccae6ad5) (k 8 15 0x65cad4344c464a74ded64796b658358ff6b898cb4fc5f8bf9fdae66139545334549ca2b65b5d64bf44e56b7031739accad6e27296ac24ad4f49d96b789ddc16b2f561aca32d51424997ab397f39958a71154b58e9bacf6b25b5fa193915abd4b626c31165d8ad4d857551456b28cb5431c956a97f399593925b4389b3c56d3796a6a98ab28c8a2a135933486afe562b72d46626232d125a98c3423e4e98d253526aa4a645b99b2ba193f4aca108ca132b5768a9ad0c4d6876156845535bea749aa930d2cabb881574adabd145898f4ad9a51a274325aa492d9aa336165898a3284a8b2b4fca8af2c0a8a8a84f97b158ccd48aabaaab1298a130d6a85f6b255cb789a7449d5944e6a9fa9295d844651349e6a9f95b44cbf95b549aa56a4d16733b))))))))
(br 103 (k 7 11 0x4e44da7b435089aa3aa1b99434fc6aa57399dc5431d479ca52868b9a6a56a7a95ce5424fe872718e59a6a2cd0d57d272473fa18b34ad5a4d54f4aca798f3f4de732d0bc91294cd64ea3895c9e722d4994b67e24e55ad4d563a1b11) (br 99 (k 8 17 0x4de66ada7c7f53c479569586b56c9f53e4eb70b73fb0652d1e2b6a5a3e4e49e9ec30a797f5b10c5793c8c1867f27d4f4e91155d432dd6a548b49536b08f1acb365d849ad0e2a15dbfacea09fcc32ce9f53cbf0a91866a68c567229665a3c32c952848934585bf90647a7c65a874f13e44afc4f97ea7cae4e2ce5baf4a15c52b84d1c998ae35af61acab958d509f4e96a54ccc65ab73909ab2ec24d5319cc568e1156aa828eb2cbd445571529ccb6473f) (k 8 15 0xd54e53b2c286cb46accc4ad154fd336aa721a2c34ce224d51121a68a5643454dac5dcad3ea787b5fccc998d6bd976c1a473f147aea569fa473912d869a295a8e91c242f68650a7296c5451a8e8aced6f371332ec898899632cd11ab3f4ae8e27288996bd3450d1973f9192b434b16190d21a95d5c1d4615e89f56ece688afaed4756e7e95ad4aba222749ab5529435374f9113792b4357ea7ccc0d85e218ae3588b2fd4f99a8d6f27)))))))
(br 101 (k 8 18 0x52d1321a9fca55f27ea4d344ed4b3996b5195189cbd1748c41ac661939a18d530e4622b175c46d575494fd3523694a4641cac6190694a7ca1a46a9a586a943556c294a36d11a30d13b46ce6a190d91aa461a862ba1a94a7e5e0d127cf3391aa39a1b1513e9111b3990d46e8691aa5624ad1b4e4a1ac6958a691a36a90d16ac560a10a4490648b4455d8759caea394e8b21a94a7d46af26a16ea945881354b388393a2e565753e4b49386e238ee5baa4246a9869aa4bc5491a36916885ba4f3b21b4d14689cbd238492b0d546ef24e51520f1e64d0c9322a84c8e2ebb) (br 97 (k 8 17 0x444d504da450968ab443422c952772745daa86a532b09545d0d95a873735845c8b48a2a84b54734a51f435061096aa532b213171624a98d0d53abc1acbf43883938ad2531146d2a2529da22aba5e41cac9da971f08741a3e9bd0c97c4c50a3e49d4c51d253e2226aa372b10623d8d3711b88afe2eb523646e2e4f89546e1acd16a4d895a6e8fa44a10fa4b897cad429ba3eb52eca76a895912a129cce2d4f623e45a0ca12bca726d321ec45509509126a9a20f226976a1334d1489332b48c9b5184ac9b2254350926a33562644c51a6e36c7) (br 137 (k 7 12 0x65295550939a9528da5668ad486b345089f49b1c28d8e830aea2a309a284adc46d325088528546a9638ad66a6c9ca366a852d35514b452aaaa914a329aac78493e46c6ab1c9da86979429f5a88da873b1a49c95a8dcb48dc7da2bb) (k 8 17 0x25ed3adc6698e8311631e962da765c4952132f95a9c5788494f2f63a6c6aafc25a6e638b53357ea18bf2b48b9a24bca324e5645cd1a1abc5498a5292d4256e28c939ba86c7162509521533144431a8649aa74528b3928b298b8a1a471737a12cd4da3f1b26e08b45d4a2dd4256cac56a6d1f418d52b52627d095250d26c5faae3596f3f20c10da8ced494b5116896a4352f4b6132b5188b95abf29a6acdc276d14bea28ba12a69165365b2b29a9dc7ea627e45926bf45c8347c499472ba588b4354d0a320da220d165a8af3262e31c8329cac9597d3722e45a6c9dc7e860b12bda24598e8317c4395e9d9dc1a56e9795a88a6c56946bf1aa63c7e4609da6258d0d238b8c7848b14590568a6c45ea69192624e569b9dc68a2e3451786a6210aa345f16bf1264eea6a1c7e36bb)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, false), (126, true), (129, false), (109, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, false), (126, false), (129, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3.main
