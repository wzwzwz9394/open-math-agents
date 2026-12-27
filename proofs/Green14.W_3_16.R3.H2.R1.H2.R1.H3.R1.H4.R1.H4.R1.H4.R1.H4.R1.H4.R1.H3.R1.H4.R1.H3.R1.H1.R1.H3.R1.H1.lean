import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.R1.H3.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1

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
    ClosedState 113 238 (0x200110000000000000000000000000000, 0x20400240000000000000000000000000) ∧
    ClosedState 113 238 (0x80014040000000000000000000000000, 0x2207a0000000000000000000000000000) ∧
    ClosedState 113 238 (0x80014000000000000000000000000000, 0x12607a0040000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 115
(k 0 0 0x0)
(br 138
(br 99
(br 135 (k 8 14 0x4aa24531dc36e4cad33b1ccafadc657314eaca8ea2a969da66192a798a464ce1b4f25a9994752d339886fa7899d1d4d8cb2ccf85f59d0ec595e9d8ab1ac7b14f3d94c4e96abb53933156298f65da9cee29c4ca2e53abc97e2ca3a9a8b97ca6a2f4f65d0c182952e4d5314c5a766f0ce609f4539992f4c92f1714be76c58e66b09d2574a1b8be29ae2399ecab5393b0f655ae6af3056a102aeaab33544aeab2c6cc69f07) (br 139 (k 6 13 0x15f07194a5cf54f61ca7b050946c46898b5ca753d3ac9266a792e64853d6a6d0da317045a98946d745917d468b2aeb14d529e819ecb4316a5ab33d47b3e4f577af83075a6aa6a40cf69f23) (br 131 (k 7 14 0x99a9f555ac13b53cdeb99ae9daaad212c7b25e4bf3f4b0fcab5ccc357a12b5252154913052a42853956af1fd2f53c556ba86a657d5cd5f4e8a725e94a74c15ab2435d3eaf95e2fe57e1dc30afc3e7d5f9d93ba78a7cee960f655abcbfade7f0de57a96d7956a9d3e6719) (br 107 (k 7 15 0x65ccd3b06f95ae6a1dbc8da568f266849425a992af08d354c92d44accbc3d5465c64de4b555464b646ee61aa4a96b3ba5d3c4ccb13569ebbc8c5cd4f8c92e2bd4f64a476716150d2b99919286124ec6b4acdb5a8976195b5b5010df230f661ad4b6c6457946c9a7d7c94aaa35453ad63253d9253e4757) (br 167 (k 7 12 0x102aca6a62cb4952e68dc8c96a468d24659a8695ad42ed4e1ae56c90c3354c51aa5dc64deb992d0b323daaa1af83565b815ad5f554bb5597716665a34a71bc1bd962f96653a365daae4623261aaa97a46b32aa556beb9a468f29d6a254b51534bd3a5a91aa70c34bd6a4aacd9347) (k 8 20 0x20cbe464c93b883478d1a025c97c171ac579868fb78af13a59a9a8cebc5b15f875cca2aef4b326ff2b18648c874ed662cc5ba0d3b2766f57d6ca72325fe6691b2c5973e4accb43a760b54cd0659cad7356c41b2cdb0be548eeab57d0c17659a77439682354eaea6696ae65ad0d31648aaa525796743a591e918aaa76b53245ac8e560eaa8cb52365cbc65a969d8c914f4b5cccb196ab5794b5cc9748d1e27aaac8e5f670be4ee56d98ab15649cad5e61ae697884a772b4bece17caf30eb612d4655d2d46b28d219d95e61d1d1e11ad99aab512b46d6aaf4bc95ae697b0d675f0a8aff2b50d73b7861cad43af8b7caccb9793f57))))))
(br 93
(k 8 20 0x30c8b21c97264b50cb4bcb432cb3649426e9562666f1ba5290e8b14a9911e6a98ac38f861d4796c7e7eaf12e2765a15323cb9b9a1a23833ad277225564b935cd9730ef4f227222e50dc3afadd0774f66aa38ab4cc97a9c64435536e855a44a94e96b2d099314db978b934c8e3ea704e96b9b25cab8c8c3326be26653a74b596a46b710e3150d16e54a9ec14d84b9569d294ad95b98b1425319adb24969532ae66a2a76324a527cc598d3cad94a295821932d27d23a7c354e25ea3d749929d3327ea3a673153c29e9f196584b972a7121434635397229ea7408dac90812e486a8a53d3a5cb254e4fb74a52d42ac5125c791215754f4eb254e77025e573c99237a04a5264b92ad4e262a74f96ec53542652e4f90d5396ecba194d29e4baeea6cb5454842d53353ea73f4e5310991be9e5a862d4d4f471626ac8e3f0f)
(br 87
(br 135
(k 7 18 0xb583933ada3e8bb145ab2499a7290a5a53850d2f3b89d299124da642752923ed6c3a9c27473a3a7eada86c588d2c57294c5c2750bb0cce620a3a34c94ea8a234b15c9573113a329566acb69e50ca7aba96a6747535298c88b1bcaca645899252a9e1a1454354f478fb2c1364a9329d1fc894659686898d1d33464ee45d1947953264b551e3edb)
(br 140 (k 7 12 0xa5284d52c452b04b70c61b562278b2599b6b516a60a9d0927a25cb7274c529d67a98b530ec3a68b529c5594e65b0c4de1e8f1f10e53996b38dd4d44096a4ea36c90a386a365ab04cb6bd3c629921aab522cb711a58b05ae2547f29c4dd1d664ecb129d8707) (br 110 (k 7 13 0x2447f4c9353246f538a130f6799b2ca3aee4b94ec3196589726096adb1722458a609922753327a9891e6ac8596304cb6d8ada628f3551b61c5c5a986998ada62b353ccb50d338bcfcbb8b14ba8e25cbe8b94e45c9720cab61cb48fe99cb596498b9304b56dc7c4351b51592589aa22d17274b129d7246d8226aa3b54b95ab5c24cb12d57264982156c5284b9a24b129d8707) (br 150 (k 6 10 0x5553d53c6dd0c629aa4e96a6dc7ca18db8fcfcb72522dd3a305295a8b124daad718a6a8c5368b240865a74d58faaa30ccb57d4ba7a6317) (br 100 (k 7 13 0x18a6d16b4d2528daa60dab94a51b62a3439a3655a94658a753d3f6b96e52d4f8b8d7839434ed4b4fd4f4ad07be9214ad2f41ee68f85a902d736d2fafa74448735392623e97aab6948529468afccca753d3b0d) (br 143 (k 0 0 0x0) (br 90 (br 175 (k 3 5 0x4e8fe58b5d2f) (k 7 20 0x304c314745daa539826290735cc15ba5e6d9874b22e3060e97a0c609b65b9869720e5b9b6ab0c1354c383883a2261d2e2e97e6c51e562dcb9354c130e0ea7a5e8be44609866d96e29cb16ba2f872aa2574b30e0e4a67ea79214fd354a62f7d0508c69d1fcb16a982629866ddcc6a96e6d9862dd8b69)) (k 2 2 0x18b07))))))))
(br 81 (br 135 (k 5 11 0x8ba3286adc4cd294c58a6d93360c1c8f18aa5916a73554f) (k 8 20 0x30cb3119619668f186838cedbaae0fc5aa5b5f16b730ceb5d2cb5a67239f848e7eaba8e4997c87c789e9232f8ef3fbf8649665a9875fb792d52d23279235cd5fa784e883404a56aad4b12a425696afb0cfe116dd2846aad4afa96c347b5c61a66598589122d50736cfe3592399cfc9fd7c8f6ba5c242dd46586598c1152c320e0ef3b445ba4192eb96ba7c5cc97619b6246b9d3c8f6ba9c918a52d6beb789e2867e4f8619bc2d5927f2aaa5cfc9f83adc9a8355af2d1aeadacf4b1ab239e86bcb535285233269e4d5334a60e4b66317)) (br 96 (k 8 16 0xdb25ea1abe13a65b74b54fa3e2d4b1619b717077254cb8f91f9796a27566a709f21d5f5aa32648dd324b52c45cdba4b992a76184d5295aa129f6dc1c2d4619bd3f27e0e05592eafd4e665a9871913a5acb458c8e3eb721a8d89f47d4f4e849a94b146891485332669ad847308b30ca7ab91f90a66b92aa90c3448c6dba22f1f4fc58d3e462668ba94a713a3aadd9208a869529d21a94cce5a1215548d3aa7c9525ca708aae92a90a749fa9e8fa571b28e9fca56ad70b541d2e14d8f90d83a873345c4ead56e23ea1ad5174f85aadd5613150c9e9b6dd4b1028b102ab53a9e0ab2e6662262e9721ac5ac6a7a9d970f) (k 8 19 0x9922c1bc9955a5c9f87827c7587ae62e53b2c14e99b7572d71964794e97a0eb3025eca9d27cb187a2e4a9aeb71534fc9f4ed2f12e97a2ed596b0c4b9554649721cb91636e8dd2a4ea4392e27cdd629621d4b18cb0cc98393d50d4f41c4fa9e8f8b183b0c252968feb34fb14c98b9073754e20e8ca9c9711952d738391f53a2ec56d91f45c1bc7f1ccab22c9f83a3ec523e8bb6c23e3ec35b84191e6d0c44f2a48b0b11a4da1fcb2459529b1193752d13c5fb78a50fc9712e5faf9434ad079f95b37487a7acc37894c654a4066a9f05f3f8549345f2c246636dd3a896c6e024a562c329c4d5213a94e27d4f23cc325ca7a583a9524b94edd236d227cc325ebe4cd29aaa46b91365292e5394da297229d3ac91364589e9968a28f194ad079484aa6c9ea2d3ab76b84cd3983a868fb142330720eb720d6747d8adb3561eb5))))))
(br 106
(br 99
(br 128 (k 6 10 0x2c48da1a93a5257d2f91a5c9aa7a9ca528d9092161aab0bd5754d4ea72a1091a3769605399e9174ad1bae83dc5d23426aa4268ab5) (br 144 (k 7 17 0x123aaa9a0f68f21c9315f23da19b87f6588ca475b4b43f90696b2dfe4b6feb327ca314d1a51ebd16a96a9a83abcab9ea7438eb343d6a4a8932c6ab28c47a5eb32bd3b29025eb68f13b47c8e6e10f91a74a96589ba741bc694e90319132a688ca3c9724d3ab52a566bb) (k 8 18 0x13726a275355aa83172acada571b02ae0e93dbe8a5bea29cc8c2bcb52c60e65c3c2cd8a5d945428ada6691cf4a7a834d09493d3c92eb328c87ac487aada24a4bb2f68256d4748e662669e9e45eaae9f454e81fe91dd5071656897b459ea749eb1a9ab03292d29c88fa2ac49192e59aed6b191aea1a921399ba8665a562c49944c66b625253cc327aa3c5eb719598b1316d209d2c4a168a524a56a61c6549a6a472d20e9ba566b9962acc34492329b192d4ab29ab2abb515891b11ea199659a671916699ad4ab5d85953a3e89996c645997a44a0e91a344d52d91a36ab62c245595e24699a57515748ca1e55cb4a158a7a25cb3464ab5da530d)))
(br 93 (k 8 20 0xcb56c90a1add25299c64ab25a619722963230dba30d4f2646f55817e4e1b90e8f26d6a26ca694b1906fa098699b74ab57c7d2301fc6f1f5532f90e93ab494a1a8916a908fa71374b94b82b4892f84625a4e972984dd1968a8645a5c873b95e2471f375554b4a6a5a6ead2aac649bc3428a9cb747b13a895a49bd6e334f47868d0d3728a90a82a6a5b192332915290c35970f23e0da408ad2bb3d59c853349d1f9b862d34a50a5a3a7b6910f5b1394b63e47a4e598d1505099ba5e3217723eb64f5339ba3e979188da475b23d6753cb193a2764297a4e91a673729a5293691c7c9b91f8ccb456e6e99c256a4352d4e51908f8ca6691d3e1eff) (br 101 (k 6 14 0x23e5593e6bac5335a52142c8942443a4e4b41bb3d8b93249e672122e99ca5094e84ec661611699cb5194a509588aa90a215352c65a4ec650962886b74ab42602af) (br 135 (k 0 0 0x0) (br 97 (k 6 12 0x8bc050b3144ed7b26aa3c5d2b4244fc6ca2c7e0251c599ba4bb5e16b512223d1f5aa12464dd2ad8a8595b20285accfeaf2422be16a9) (br 85 (k 0 0 0x0) (br 87 (k 7 16 0x4bc64465269e962dd4044d84dc5d0946d1f8087f8588328c48a6ca15889b1064d95a6d27d3ab5045d2741e42b52852d2feb6ab7294253aa8826e2e9589e9847f8da122bf2749ad6025552b24e97a77214a55f22f1985acc6e962b90838c9bac5) (br 81 (k 6 12 0x2169696244a5c4de423b9625c9124258aff03fa0ca15893d4852d56c9ed1d0907d84ac423d3f27d3b2904fcf49b8da125546d4d647015a891a1b012c572d7) (k 8 18 0x5088b4252e4faf4b32e43da0247e16344ad17c4f284bd4e9621ec5f3588fc041b4e26ea025ea743d922b1152404dd4f4ea525019d9fd361bc7f0632a63eaf9fe97418630a518c4f8fa7e4fda2972a50e25c4bc2d16212b10b14bca449d294bc2c919370147852c851f4b53513a52a6b2914a94ac50907b4ee4e9ba5284a3e8dc053e35c1fdaf214bc6bc9c1fe7f49e431711b12c9b22dfe97a7e9722e49d2e8f0939094a9f41c3fe432d08da0f6f6b92e2751e14a9d4fa7e978b7a7ed725c9f8bca48ba5e4dd4b94a568489ea5284a6b0791a36424a5a6f291375067a4dc6cafa6b236bc0442449cfe2649b27dbc4b87e80d7c4e63293d3dae9791f0b59ad4c5)))))))))
(br 110
(br 136
(k 7 12 0x29d011b4c51962bd8a9106bc04c596a1443caf53a172104ab2d5e569665c98a9d09f29caf49d8a858c56d9724f54742cb9405ae15e35c04579fc83b1586b5121479024e97248490a742d5219ba9298a3c96a42812e61e43d5ebb)
(br 128 (k 8 20 0x35c9f24695c1c3268a5588524636838c92f48586a2eaf08bb6c631b55e629665891765a7447c9f166af24e959458fc1d862a69da9257682a2c6d354cc8dc9c29ebda39479bcb48da8b0b11ea2c1d1f48c9d6b91741ca762ad48d825ca78fa4eaf45d96117b292daa94a545399aaf48714a4aac5ae2bd174ad664dd6aa9081918619dd3713b270b530d564b4912d53a5158586a9c2754e5aa1c53a3c5395a978fa361773b90e4ccc34b88f53c7d1b49d5ebb) (br 134 (k 8 15 0x60986651d4a50fa15ecb4c89b2acdb23257b2d4e29d2f2bd87471364854e13aaf29ca511aa92c429d5e58af4919624b94eb96b8a74dd0f658af61ccc61996325222f4a12c65a324b9908af36cab29c4aa4cb1608cb2e4c14e8af29cb12e4cb54c7c2f4b96b94e5596635ca760a5e51c2ca0a9e284b96182666fc395691d3cbae15195392146cab135a098699a9e594852970e1dcb923d5630ee71f57890a3e91a5ea70a79692d8fa474f2469da2c51d4d48d2f539194bcce1ebb) (br 80 (k 0 0 0x0) (br 150 (k 7 13 0x87a9d3d4ccb114e599566db1447d33428bd1b58a29cc59aabc8f94e47ca760962970b360a742ad4e156a76289bb154749cbd5989ea8e99a9c3aa3e99a76b1275ae31586b51375395657a7a4f5ae93a1ea315b4cd1f2ad4e4b8a7102b7c3e8e4cc54c9fa7b169dc3e6e16b4d565474ed3d93aec538a74ce6e979752a454adb35187452d63e2eea38972ad4f1f1952d58699cdd7616abb47e1f21) (br 152 (k 6 10 0x314bb0c52ee8a850cb579ae0daaf6494521f5d5da74ba90baea7a4f4c55766ac12aa9a8a71f49ac7d0fb595142cd74f6ba2bd8647d0b2a62e156af47e6721) (br 154 (k 7 13 0x62a4448aec22e839164fa36c56d9ae22ec561976b527a9989364c7529c794e63e62976c127614eafde63e0671f1253badaa210252a9e7a0b360a9ca33a86487960c7d5b23e9baab514f48faa4a3448ab1fd3b9991f4cd261865a8558acdb4cd4f1f23e93abd7721) (br 144 (k 8 15 0x4fad4af30457b2c52543bab0a5296a50d0f4bd27aa90f4bd07a29452ae9a16abd30ccb06f3a96a57b067aa70ab57a5e3a8fe4f51235d27330b529ac16ba5e18665cf62e51a1f0b192619825a85ab5cbd30ccb0d75aa967a196bd2e4c91aeb530e8b1f0fe4fa5e2825ab0aa7114652944bd4153d145ad363e274b923c11e658a64594e22d04c3a294b1f061d163f2f578a1a3f6b5347d14a50eea57aaa45a8b5d2d61ebb) (k 7 13 0x2ad379c95e8d8a5baad42c8da40a44659029d0b32bcc536aeab297a20ec52f502c10c19b933a0a3695a4e2d462b067a51c7fd95ad0a53168f7d5067243d775d17636c85962d730c5d48b87aed6a12ab5488bb2d53a13ab52169509d53916599b6c512e57aed834d18a24c57b150b42847d8699992af488cb4e84fb150b1629e98adb0f258b5cacb0d6a13ab1aeaa70da5eabc939996ad759ba7699c3d7745)))))))))
(br 134
(br 96
(br 154 (k 5 9 0x20c9527a91a5e8f8a32b65aa714b290f6348552b46d21495a093e931fe5796e2bd5abb) (br 82 (k 6 13 0x4dca892648e3e5d96285a2c4e9bc5b8af5d8a32accb2ecd62ed26859622dcbb17693aaccc519928793e5595e5dd3c3fe663269241a0e43c8357841c64c948dae48d6ea724709) (br 74 (k 8 16 0xc92347b10f90a5e91a9c5354e89097ac2c948d0f466669d2c4308de61887d9519538c3cc9194e949585335b5b130cda428a0c3d23465b5c689bc66bb2913a9089d216ca32b4164519585494871a31a4baca8ca4289b4c7c6b95f0b18622d2653cc324e3e4a5094e88c8a24b8f2aeca54e57509588af85e94b4b021933310f64afaa730e5214ea1a6661ca63223329ae94d576424a52125253c8c3fd3f94a16c9a4dd46491a3d8c94650f4e92343c975397521e4ba9cc35765355) (k 8 17 0x26e41a250b2c4658ff4ee66bc93da0a9e84a7417d127d0a92cd3a9490f212ff36d6285a34559665798685976ad08344861114599bcc1966a753c5b92e41c253a28299a9e2ee129d3288124cbb1957a08326cb932e660c2c79ea7499a529346d5441b5a24cb14693a18db4cb57a2b635ca73fd079ba5c4ccbb56d1f31e5a9490963683190c741ea2be951b3916ab12d465414e8a720d5a46c3eca2d2aea932d4a51921e8cb3ed9b522352930694cb51943eee2351922d0fb19295251948599b691984d976a2ec1734154d2fb2c7c29eca2e91a61ca50bd2863d05290bd2b52e3c90646cb447e824bd291e54ea7c3c4e97b19c28c71969d2242f6d2c1a9ea718653ca48794e5790f8c8f255aeeaa85))))
(br 99
(br 74 (k 7 12 0x48450c24af25684a221934555632ba897d55655d54d909071ec97aea749093a84891a0e9d64952509092a521ada9cba95212e8f5ad81a2ac48da566485097a58c24852449d91c04648c9b2aeaaa85398648b264329) (br 70 (k 7 13 0xad966b4cb427b2d5393a58a53752eab4e54649212a6eb8513390abaa88a3a9e5a2a2a18492148d2f14f91a0ea6ccd3a25aaea745e9732117a6105550c267a51d5d09d91a5699d4456d3a99cb50922855544a8a84b91e52d94d5428e4ba747599965589944b88392e9d59666284932e652595755756285) (br 66 (k 5 7 0xea9722425ca13a9514b5452ec8c94963070a7918cb559334b857d15754860ebd) (br 62 (k 4 5 0x14d2250709d6489d326ea750f2baa5b35) (br 54 (k 4 6 0x4b61e8c9934512e8c99265) (br 58 (k 6 14 0xa930c611772110750c240f6978d35591841c8d65a0853a5e5a1062d8de328f3235d5214a52d878a725d074b5924b575425429d) (br 154 (k 2 3 0x1092a435) (k 8 20 0x29cb121e225061222f8c2d12c55664a7422461156438b63792341d925c9424519250d34478e230af4464c2654bd34dd487a3212f5b9692151593654e9542e4c92c53a10f4a5215750920345a08c94650f252ab25ca1bb90f2acc94b4a197a74c32a97480962509716b59d565110c2ce8ef411334068b4d4f42f68adee34083a2ead3d9192e50a1e88a375127a99c84adcb4bf8ee88a029eb1a48e1296e942dd233250fa2a425665b95101848c94c8bb68e144c9a37512e44b0aada0e598975892d9ed953a65))))))))
(br 93 (k 7 14 0x15614f374bbfc48d5650c7c23e6e2dc9d2f4a58fc3c528ff43d092c6329694221ea52e52e2330f3fd7acb26e1d8874dc43936974e88948c975e85592f451d4919124b942852b54e14e9d13aaa8ca3e89d42a5ca12ac4b94287a3291af5fe424a193653ab56ed12420975343bc8d4e1dd965c937450ee21e7b25d4e5b9d4579953a2bcc0922248da3cd1444da4b5c854ac923e5696ec3) (k 8 18 0x58840a35865b97240592d70bd2cd3330cc953921949194a49158c1c64bfc53c3c538b1295965c92d464ab41d860854b5098c91abd2dcb96b81b642ad090956aa36a34a50895154a9164abc20eb76496614ec9235ae162569923cb5ca743da210f52942cb2e42f6325b972d714e25d4d4fe8a53d4aba9455d565296ba5553f96b255e9d16e25aaf29d234dcb703291a9d214952963e3a94e4b5630f23e53bfd965c8a72dcff5e8a7156af41cb7618b12cc8db0cd132c6196256859d9499d551a42cb4344b9468952949758c8daea9))))
(br 98
(br 158
(br 140 (br 101 (k 6 12 0x57a34bd17a448da57cb50925a46a448b099425664f94b4dd23539560c317424a5a9cab578af27d6e45a749b9367f95e8fa4ebb13a55a6e6394ec1) (k 8 16 0x12745cc73fc8f13e8b9fe9b20e3b91e2353c6b50cb9973bf8a223a460f26d9ed6527cc32cd0b37898a0e91b1cc32cd1a2ecc73fd56a70af83a862be3e4e49115eb54b4c108d529825adcc8f96e639feab2732353e8cb387fd9d4e34698a9aff336b9c9d17a185ce4e8bd0c8f26efe304af2763e83286a984da16af30e2e0a763aa717a7857a36b522eaea75097f94d16d4b1832329b5f83d6c639865b94a2d259b1cb730e1218e5bd6e5a4b56346d2208f57d4f5993e2fb395c57ac714d63aaca9ab69d93eb74e89db1cff36cc308d42d6661e4c24cb1639464f9b66d18e53a4e8fda4b72124ec1cbaa6b235356a14e8593e93acc8929523534ab5d863a4f5d45cb729d1f2f2acabab4cd58337)) (k 7 13 0x24eaca0f1742c8ba174b06dc5d1f42d6b3708316e63d6ca74dccb8b9563463f2d1a22c6ea6087b2c68a4fe7323065c5ca75798e46d5f5542cd3fc29a32d5a831385205669fa352241e8aa88a8a5a8d918b5604345234ecb55155c445794e6d98e60853cdd855554b1378ba568dd6d6926a7f95e5bcfc9b93a8db05075a91b42d5709))
(br 154 (k 8 16 0x45cadc1d3347c2be0e7f8c19ba3f530faa6a5a692129c87d1365a18f094e52d5ed9457976c30a6a7f374ae222eb1183a362a72d4e5458f89bc5d2f4ad2746e1241d3f15a96ace02182ad134a99b47d0c729d672d13ea9986a3d3632b50c19b9318b8af7fa3e16657a3e9f182db1666da6427d82b75aa0c137b2bfd0718e578af839fe61d1d338c92d4262297a3618319405378faac46d6a41a5f2325e8ba0e2ecb55956ec9) (br 166 (k 8 17 0x87d6cab47d2b52d430418f29d5390747d1618e9d6898632259254b19349d0b2ad0f230ad26d5656b1921e64a56a58af5d455184912d649a9e688652c4a5164491557a30cbb9909a36ad45796a53ccbb1aeb698cce411620f99b59a3194ecc449cb529e6e30eb530d453463e16f3717aaec3cb28fa3054e615995a9a261d1c3fe862dcc73fe6e87ca457c5f66e9dd3d8e578b529e1f5b16e3b94e29d5ba79865a9a31f8ca472d2462688b244bb14e68b1e5a0c268c642f48a368fa68cb53a4a523185369a32d5256a30b2da8c4416f1f4465b01) (br 170 (k 7 16 0x2148394b2931cbb4c50142483a16a1891df440974891a2a58ca7210f326bb2998971889118095d84a742869d94a025aa136d176949295aa12ad0379a29d22d6318ec493a798ca72bd18244966a18a3a6695cc4c10a3d0d4f5391765acc8bd6e32918bd204d115b5e9a29d1663da46b5889856b45bb4549576122d523426032d) (br 174 (k 6 13 0x20e65c3c4dd3942d2949d662164fa754a4cd432fb3949d3783c64326533126e87a3628e99ddd8528eacaa63da6769137a7a8e87d6c45d0fb2ab7318ccb5011378ca1628e4deb7192ae5b09) (br 178 (k 7 13 0x91232466624654b94a12b8a742bd0a6393a4e50b46d2f84af431cc345e32a7a2280a122bd1f22446e8e5ba6e979378bacc8ba125acfc8cb04b209d448794e49d98851c5cb759c65015e90f2dc4bd664487998b1da32d) (br 182 (k 6 9 0x12346c41d1f50d6a64ca5010b55248391a230923e32d66ad91747e6ea18b356d2322e87ab73188923848b731e032d) (k 8 14 0x2bc166328097d94ad45aa3280a445b97657c2442d565a9014a592445714a4ba0a880e772a2126d204d1528d117595569512a68f953a3a17191795a9a32940491c26fa9d0af31c3254e3791668a763221e4faecaf31c68a7511988791b51b58caf31db92169d9c863d1d533fd0b4451b4bd4b0c73da5e58c8e12bd14e55894accab7f844b24ab5ba1e29c45e7ead84552662cb2668b98684adc7fa2e8495b8cacd5e2349f2dcab36c4259659abd3a4ac2cd238892394a628d26e44a62598a3a67694e51b1911146e6291a5eab262a8889ada5291c3d8e28f312cc88c3c5789d5385730d6ec911943d119891291aad7645d1f2bcc328695846ca63e3dcfc0d2c727e6e9fa5e2534953d194e5478b9477facca7a3e95c8d6a32c63d6d334dd430f65851a4cd3b50f5a13e2ba0462228b258569c2c64c2c25832d))))))))
(br 150
(br 90 (br 128 (k 6 14 0x8b2cd36a7884a3e9708f88a6e4ea133f2cc4ea37235eb5c49e464badcbb27ac29094dd2f5991bad858d1d274be46c723e5788f1811fc8f57dae97a6d2e2bd2f42566c3) (br 143 (k 7 14 0x344af35cc3135d08974d56d616ca4ed6c344db4eacb4d30413a9b24cad29d821b6a72bc932acb76489b22cb729cab36da216e53b44c95d8b71367f2c587290db2acd734458ade9a618ab27ca72bc5e9a2a6b5cc34b89b24cad09f2c4b7b58f6bdab6a72bcab162db30d8319) (k 8 18 0x20c9b25622e90a32d711753eb691b1c5e96e95a3290b046b95656d2363b467a18f654fd232dcdb29e9fb044ba7ed154d414bc9fa4733a3a7456d196b88cb1cd12ad661ae5bd6c68d353f2cc90b066e484d1446864dc63a3c9b50d27290db26d233a8b3305234e87f95663acc8ca42c148e7a1831918291cf71a27b4f4df061698ca4288cf523b7937304b30c7599374bd833db285796e639824d9b71751d3b50c88a8f3743eb6534d72dc87b052399843e6f4d50c3dd6c11a48b2487286329e88f4bda2b326ea1a4e13ea9a8f355763287b04939fea4c8e52a72b6a7a6e53d3793a569189ba66ada5c36d344db06322b646e92d729c535af1918287cdc609a34394ac49fa46236c751d234fc9727cb7ad95b4fd8629aa3cdd694f54f043c3cf65bd6d23538ff4d8b791e51ebea7a4e97b1cff27d66bb))) (br 78 (k 7 14 0x14eae9170142499a8e32a7a27aa09d64222c7580dd43067a959334ad3d344ca2ecc135c653455d8c8aa1952b1a232c653f42825c559e9629990aa7c5e136526ea1a56594659ea9a0832bd4f472b73d21e8bab7338c868cf4a9d1e22446035514e45a66263338c9a234642a089ec651148e13450af2dd9254962598d729cab2cd82305762cda2ad) (br 70 (k 6 12 0xc335cdb182c934460a4229e1280985232b12331f4050a4dd1748c286a730d1f2ccea42c8444a7b11ba828523a3a3215e799ea9c5794697c06aabd) (br 66 (k 7 14 0xd729cd10c15594268aecc31470cba3ab69748d0f1335f58e30aac91a1e55d454e0ab4266ea7844d1e321824b95f0fada9c53952cb26d76464bb14e9754562106af56c6b99641a5d3f48c13e5594ebb1e6429fb04a98f82c52f4ae468db1e02bd) (br 62 (k 6 14 0x6898680996bb31c5895ac10ad18436d5a5bb044051f6157aa9264914b8978c825c7b548d730982bd41856b049164942751764f96e6b986649514cd2b2331f1528494663c057b35) (k 8 20 0x109404a928463a1258952451866b95e6485db04d7142c33266a304a9aa85db05092a42a424af3244aad0bb424c248952129824d18e27689545012a4a11826b986ad9a8ad4052917b35096aa5d0346aa2c8fe8f9273d3cb1a84a6a8094228585549621866b9a2914245d97a61aa55a550a942576619ae6086593659aec27a892b6caa284495ac18cc7cb12aa84acb015e994419923ca022ed5140480976ad9a93d2c4448d654926809625dab4aa35cc32022c68abd304ca6d1665b9ae618a747d01648639853c8c22b58225d0f28552a7109247337f96e23e1e4cd094846d2a58ebb232b12421863c8b1116cb19609531f04194e4d95a97548918f6a918e6d5094664c057a75))))))
(br 135
(k 0 0 0x0)
(br 154 (br 86 (k 6 11 0x19255a9cbb0c925d372acc32ee4254c7d010973250913e64b04b7538c913edb2dd2620e59b0cb98084ba9cc32cd76b5) (br 82 (k 5 10 0x29cb935c36a02b288a97b24c117624ea726f1f406a629cbb46c7b42501b291f4065e3053ebd) (br 74 (k 6 18 0x1f51b4facb293254747c51d8e579665b9ae608baa70948ba8bc1d5b4febb010f616e57c6507504c329e6b9ff334bd1749d234c43c8c69b91f094454e2d4c18f8aead45ac2602bd) (k 8 18 0x1ec2ac9e9e64288855a3291b1c4652363a3e1257849955096093748d52a71379395691a8612f3748cab90861cde22196538dac7304af13eff4ce32bb055aee422ac2ab1a9cc658254c7c9b90920d391a52f91911559930118664a52445191825c9758c855b1cb335cb72aac184a233d12e99a0e8489b8ba2293aa697d1d1f13e5d47922caf3067a3249a2eca54e1f459952bd266324af94a3e20f9b324bd599ec57a9e99a3e306134111b306528fa7d2608ca4294d6d4d48e6ea7a86213415954d4bd66c723e5b936c309753b6d7612363a133d11163d74639567d2dc919092bd8e59af4bb25645d294ad11599175553783b0c266baa2b2602b51211b52942501b686ba9cbb406ba0a098637907192d4aba3aa2a70c749e6ea19964daec6496a9b9694e42f8eac12d6331f16a64c057a85)))) (br 128 (k 6 11 0x5458e51c8c5458e6bcdcab574a52ea446c657a364dd0b0a54fe6ea0c6d1116246a83236b91b2bd86b514a55aca26e99a4ed7236c71656b09) (br 136 (k 5 8 0x22e99a36b522e95aa22ab5b90a8b3746445d3fcd97723) (br 132 (k 7 16 0x1071a4c15ac851b4accb18e7f89d614a52c62e858c750e768d90745e6620c5ccff5aafaa732e4f19085b5cab14e1ec5f1b4971651e50b1cb72ec2c51e59976c35a94a2373b4cd2b4bd0b4868b37085a0c5f15e4793ea7a5ea72435b20e5998261cdd6a2fab0a36b511bad994cb25e65aaecb41) (k 8 20 0x2949b91622ed22d2c0d8cf2578b5a9f698dad45a5075ad745a51b2bc919e4a55ad1431c8fc6caf5a8b1ab2b5a29b44de726391b2aca32eda231d9635ccb31d5b41eba9d055aa8ca52853a164ee056a3685398f4f0ca9f2bd1fd2b620c753ad555b488dad71a13ab56156515555aeb042b7655153a595a55154e8586b9a2c5a74c754d453fca6a4e7fa8b7558c93b06aa555452946513b36d4e8f97656d074ea3660ad430d6a8d9b8539aea9a36638934f96f478bb54cc7af89d5793746e3eb5a08c12744eb4aaed94639feb1983551ae6d986688c730ce227582b520f458c91f41c5adb4ff515562748d16aa72ec49d63aa88f5ad0647214fc2aa9d305b11b569634b2ab35d1654ea17458c8306aa8d2c52f91a8331)))))))))))))
  · exact (br 133
(br 99
(br 89 (k 7 15 0x25b011d4c9232649255361293a2a5363621ac94644b66693c04bda6693cacf61932d193094547e4ac913250124899a7e93c041c6027547caca3284a4f2b13d5452a50b24a646d152ec444257e3792e2749a4ad132fc973b9014ad42a325a40a36aa88daac6fa3868c6c549430980891af7094fd4504355c9e56cb03ac243aca494964a9959111023fa8592fd) (br 101 (br 85 (k 6 13 0xa91a51946d3f4b450d41166120cf091e9099fa8a424a91b5071fdfa93cac1fc8d214c62994689a7c8c86b51d558aa4e8da44968c55761301) (k 8 20 0x21e4892b2450143d52930fd4651549d2353a3415549612a2a7e93cac8cc3d4753a64122992354e9d2042450f405264c902a11872330f24f73318a62a50f2c61591d26a9a269f0d644a02434a925a3aa4e1893a84a648ca354ea321e2470d2330f09348e5687a0309256a3bf527538931533190f49a9d134f9094349951a948714a4692a24c754c8f649d154b44a8db090ea994f8449229f205011dc7b265522648d0f248a4c5310fb1a4f2312d4253246a8d4e4249f2650ebf12a868465114ccb5151330949d4e29d3a11aa75092d4041665680c252743849a9d3e27b094a511405254344253246a9d46c5)) (br 81 (k 8 15 0x37a1e91e2c7e9ac4ee12a2a6693a1e18b2d8c8ab21e27cc955cedfa314afb0e15d2787a9e224251114e5f2b1094fd33558b68786f2569ea332d10b65233114ed4f4323631629cbd4d1274ccd629c94295126294e3a91942d0c8c9094664aa6cae5a4244652986cb5262cf2522a84a1f4324e87a9a97cae762028c964489ac4249595b142665a7ec3622bf1194cc7716da350d2b9d8c94ad0150aae4951588c1c28688a5ebf2aca996a7e2a5159992548dfb13) (k 8 18 0x9717e9f20e3ba849d2947e93348d0aa712f2137f5355714f434c84bd3315339132fca792818a999699294a33252573342a364551b838c94ac9f7eaac4cc635389992792a148a99d1b41c9593e89bf5566b14e27d110a788cb4959330914e29d924fbf55673061e57114b523538ee29cb55f9330a63198a80a46bf1278890a48dfaa726691c1c999dd567b09142453a26671d5150ef0f4c85a92b43d154b50d53c44f621a31471889032d4282a4f62aa23a2635a3fa713f51d4e8fadf435fccf2b25689a2a8fa524ad4a7527c516570f7e880956bf8da4c8391347d4313e4bc1d6a52c96d8d532128a8c3a7e86cad15495fa9312b8890a97ccd4e285574b51f26552db))))
(br 109 (br 83 (k 7 16 0x4b497895ace6761e5aa29294bdfa8a92e28650ecf2da5a8c296b132546599fc445255ed9796a3e8b1661d487224851f54628cce1fab354cfe45cfcc3a7e24ca321b435cd4f2cd2e2578725cb653cfe45ccc4452d47d53418a6cb51132d4631888a8c9759a6727) (k 8 16 0x32d0ea788719e569b865bf51b4560e43ccb3248696a56a1ceea334ca386491c8393888942a31fc88b4d0e21cde28cd3234a124c519967f3bacc8b10714396a13574fd46a591625b134fd154251f69842916834dc6726e4dd96a3146b334e4e14635cdc9b9dc24e6e89937b9a86a394f15b133bd5d279984493a6496262a5f370e6498ce6b20c4247d26546298b12a54d2b506cb87a7c8384a8bb112b44dc831f90950a8cfd59916cf0e649946698fd2b48cb046495a609fa51a5f3759849ace9e126b3ad8ad2c48daccd62b4a3a194f56d272968da5e94d0d06445014653f22292bf460c562621a8ad5c86a02a116a56c460e97)) (br 103 (k 6 13 0x1094655a23709465467e884a4ead50d1b0c988942a33f67eb30bf29cab31506599071064494ea32fcb364a030d09baa325504ad5349bc464e22d439f89bcb52999822e672584a1f2b) (br 105 (k 8 16 0x7ecdd6756d4f304cb22a80925445013c892349472b48fa7d018491fb492d515158c8694a496c667e4b54f4f5253f51146488a333faeacc9faa48f8fd5999622b3752d3f3f5332cf1f20d26878fd2227ea522ae4a80a32cb20c8ac4c245967e8f6b3059d9e12a5a4f1f4f87ea1252b2c7eacd074389f26448a94a92cd7ed112e5f849d968f92eb130449afc8a9fa99dfc99a4f8d4f8a512eb12ccea505454b51948896d6489466e25652914abf25251accabaaa030d) (br 89 (k 7 11 0x10907f3b90923a8e4b5094395f28d4e29d41424fd454e73f2564df264dd01bd93720d235184dd3e49509558c67f2181deaa959fc9f2728f1b12e0978c95264d4e364b43bc9c95a1a1023b92b2b4364f1146d46bf) (k 8 16 0xa2a330f1fb2710e3ba0e29d3787851c25153f4b1a8651c3e7e07d95a8db368c835ce4e0b6b9a6f274fea69f20e2861e29e4e29cab14a9f9faa414eab0aeaacfe43a0d5348e4e3989f2c47f20e1e8db44132949528cd5e5aa294e4b6de51c4c92ba0cb67e152b4a52a355dfa20d5348c2acc14c94e54a52a393c34659675bd453f4ee53a0e54c7e88b88a8e4e425115cc4595280cb52799816d3b338ee5164e4aa8ca1b2ca98792d32c24b67969dc49a9d07051d0d114be5b4b053a6f2d51916970969963baf2a794e83d8d464bc540ee6495294cb5073f54641d5629c7725c4bd0d1141cfd45ccc29d0654d3345a464b8929833b24b2d0a71151899495972786841916a9a4727277331271b15253c3da2bf))))))
(br 137
(br 135 (k 7 15 0x12b4348da5a295018695295afc8aa028695224d9eb734453c772a461494b55b9327e88d91a934b45f8de35ceca151827d6e4c9fa9341b1c2769f9a9294061a0d6b72fda2d304cac4a5214c52d4ad22afd0a6c14f83b906976787ea52b52a58edb0c59a9b6639293145d4c59aa7f153e8a94e5194a4869b7150db8cb164a0573f912b112ab731c80afda24344e64a96a6ab4a331531532cb) (br 126 (k 8 16 0x693d8a644a7cad304a32acb70f2b32a45594618e935996eb983c9124ca4d7e698b7224d39d855a4a46ce424e8e4f8c79caa56916e8965854b1cb3324b534c8950c544b916b18a999a361154cd4750a7c50a5c9c9573b699464e5694ec932a5665b92b48c9ead2a09418aaa33f1cc4f96ed312b4f5522c912a311f1b65ac499a2e868991e456aa5515a5394984cd1ba0f24a0e25510b369aa3395a67651d351933346e22cf26a4354726b5519e69a65891a36919e6598e89326a234cb331c4eda659997171476992e99cd6731f) (br 138 (br 101 (k 8 16 0x20a9f58c27e6a6dce55527e4fd1b28cc72fd22aa88c99cbf9c83b8ca9ea3294acd0d3a85bcfcc731463b6d0d8090d06735935a3cfcc722cd34fd042dcab2648b63899869b76b0ab52d2324753638d352c82b1d73245479a97346e7f4f07f9f89f2649c8994fa02ab22cbf2ccb76384f9565b966809fc8396c6d698ab2fcb12de36d1146638b61b663a349924e7208e2796e33cfc8b08ac727e8696ed34f84f9673f31cd14352325) (k 8 15 0x5bc6ca3126558a359cd4a91464991615c8b60c9351d339d9561835750e970d156d113a3b85a9533923645a470127d26404c955835a8e5b1dc62912a110d5f95654a4d4651d331dca92848fa5a4b4714e98aab13a2b9392a4b734a4d3213550a76ab83b1c5183bce47551c8312a939a855add2546d0716e49a8d8e142a35993b4961acf2ce2d9428f8b314f51e728dc7c9ccb451e728dcee6a4b4a19f8c11d50186b4c4e49323d622c64a2c6368391b4cd8a2acd36088f41cc13255241d6a1a69b92e8f59855926992744c9269f2a58edb)) (br 141 (k 8 13 0x246a2a92823ade58932467d84166a12159f3915a44a569a86391e69cf53a5895732c65d1d2b6289ea6b3b4b59f19132267391e5193253a5dd891ec8d26a68a765254cdb8f894993652663e9a66d9325716b891b67b6786da652962c44a6b32c488523f753155da086294abad36325057d52c5a90abaa8265d767259d39574aeb165212b50e8339179a0d348fa5f112bb29b289dacaa0996b327f431b68f2867a2f295d05190bf458a631cfa99ce60a2ba5aa66c72a44cd8e6797f2b2ae2958e99b6e5b01) (k 8 15 0xbcd0539049272691e53a36d9f114946d93b2920a50d074462e9f9b7012d230525449524eca14447594a030d2668f8b1d0d25a88cfb086596e60a7c5196e83326520d22853a3c9933313a56a7264ca4595334f529624d236cae22f3328d4b3db3c4cca8a66d2c48b545e52c58893f4346d97e5b98e4b8692c70e8b2aa4298a7d0b1114a9b2aeaaa98b5d18e3a8db4350a1854a14aa9576ea62d04554ad3499234d1218b0d5765254ccc548b23ca52b5808c72ba5a8afd769f0114a3ab42ca8c5496e33d13e31d17b1a0264ca6332d)))))
(br 105
(br 153
(br 131 (k 7 13 0x11514a2b501245565a84ea6441ac5012ad5e4544594ab122455c056e5fb449ea7e49caf4bd2347e0a94a4a84a2aa9162549825948fd4cb15b99e1528b25d7e4d46d2a456dac404f654d2d5e5254333cbf2de37170af2fcc12c6aa559230d) (br 95 (k 6 11 0x87c349695e88c544488b4f922568d68da731f1a2a18fa46e3e4aa6e27cbda771f06b3dcde2e52c4ba2e1a9308b59a6a4a94347c2ccf7378ba1acf0b7445715756623f1146e2e2dd1168a1b01) (k 8 16 0xb724ccf1fc3053e6792e8b16c5baacdb46c0ad2e1f8fe22ead405395ba366b1464b860a231714225cb763d73b5b4460c34f64450149d174550d6d90d558ab1acdb22e530b61591635956b7029abc8b6d90d55d5c9a9229cc6e3e2025493e93aa686adc4e66a86d5d1b2e22dea6ae8fd4461a9fcdeb61ecab36c5590daba371fa79dc979b647d1b0a98fc152d29254c35629495d4d4a5153054b529094b04a34f87948c353a2727551c585827e9465ba7e2a236b0a0b3951c4aa4aad22282a459e414b5286a6a22ad46c204ab1fc8b2b53d4e95215a694452e1fc974f92ab721a88a861ecdb9ba8e02b3093d6c93d2d3e4d50d45911414b12751550caeaa7010955b9fa51a9f0d599012648d8ba38acc35a768dcd45b9fa88c363e83)))
(br 135 (k 7 18 0x10d247254dc7f0a1adade48d3b20d5b32cdb4993b2fccb2b8c232cc12fcd64a5391b719434ea32cff1513b36e2b471198a92986a74849a25b9461a2b745e861fc8f1455b93ea92448d284a365835ade6e1434f91acb4dc65c5d5e45cd14357e2228d8fed145d6b0122e4a61a8ca468d9173449fa195b4eca3a523fb2c6b17e6eb12762352645d0d5f90da1906cf) (br 150 (k 8 16 0x6593926a52d1c6959ac44f5668bb3c599b68bc7c5aa2f2910616a60942595c4812a56653c9f5c55551c752839f2d67e2329bd3d419a8b51fd698bc548f87f574a9a46cf598a5aa66dc7d3732e2e4f6930909d5997e22b534266ea19298ca4b11115595552d5452aa8da82a2d2566455232a67e29e3ec6cb34dd1f45511425b701286979274bd1f5c5062d3151b6a5c7c3fca53e2831f48854a12b7212cb446030d) (br 138 (br 79 (k 8 20 0x3b88fb997e21b1f23cbf15ca64189d599730dd9de3e5320cbf1582de3e5320cbf2cc963dcec8b2aa24e7765561a9b3e4d56713d8fa4f534fe8e2c3532a69fd1ca3e259fc19270989ad4d5551c80a339f22e9fe26f64bd3749d1722297ceee623ecfd4d475cec64060acb101465969b8b64582dcec7b21ade16ecb1dc8b20cff6b13a80aaca28b53048fa5ed116aa9a989ca9f3b9a93b4de7e3061b5b1736249aa2f47415962d4ab478cb47d0644460a4d7f4b11e2bd6623e3edb0b634a22304b76595e23ebf32cb71a4af449428083e942cb14ca3a3e83142b358860912bf32c8f36caf20d2613288da44cd1437a8d3b43) (k 8 16 0x1c4874dc8dcd56350d3b0ee8fa0edb197170b1274b5688fd28d2a408b12761a2d2af2fcc12d4a32d25aace8e2cc8fa0e86d571a16a4eb44db2cd171b68ba1b55bf9194dd3b13b97a4755b885f9665ab453f36d1709d2d5a24aa1a40d56c67512e5789ba2f531b74b48cfe36ca7cfd35678b31fc41d5e6597e4696658bf45f9355891b6928cb53a9294bd1b5ad6348d43049cee3e83997172a4a1ac24ee33350af478ee9db6ccf3923692a329c93946d2916244933252731968868c950747d524954b46d1925e92a3707b891941c83dc4838b38fce66a2cdb6274589525f967635c61a8308323f392bc50c7f8f95f755ad6eb094320d7356d4f2fc6dc7e36116378fab34254f093549124eb4450927171430d6589bb4465a3f1736e0e3462301)) (br 126 (k 7 16 0x163213470cb48d3b16f4b8b8b7868a12dda226ecb56c4f9425596a8ba1b4b21b233fc7c8ba1a04cab491a9b448d276a5a7c2d8d63b89f2dd969dc5caaac70d8fa4c6d8505972550cb341d298ba5e91a0a4a4b38d9355a44d5a3392b2b4a72b31399da97174a63e48cac94bbcc7d2986ac41459d8d62fa971f41c5694abf8ba7e12b392b482a3e88a44835990945d11166a3a0f1b6da1acf) (br 132 (k 8 14 0x86a2e6da7c8351cad10525d3e2dcc1aa8a93068e45d5a41ca4a2e86d2ca4a5e86d8ca3aaa9ba835348cff1f26ea19659ea2e13e46b445554768d4c3b8d69d93965c5e3e47db626e92a7c835c61a930a4ce5470f44b0ab47ab48fa0d664dd074451b8b8af6d88386b3c429425491a55d8d28c7f32a2731b47e9b8569493a7248e9b754a94db28518da3fa543fad232d967a0714aadccb8683fadca3284cbaa9412cca9cf56b01) (br 156 (k 7 14 0xa9a46d120267a7aa6c645554380a7a6790150d7f1747d294d4aea6b1127b2519e8c93a8393f28654c5e030519e5263e122952bb654f45f62ea09535053d68d14a316668a3eb5808a4a9b1f9a852e2ea09a34528cb59485aacd1734622928b3283011671736e0b1b) (k 8 17 0x54e831f28a3453f45c56ac4899e8d154c8936e3e2b59f194d4a2ca467a7651ccf8ca3f252c6aa8aca93258f8d145e5220d9f0d28e3463e489462b54767c442869ed253f8c9438f87d86a2e519052929fc656114586daca4a7e8fa474112352eaea1c5c7d659655d4b5416221458282b68b4394a22d183c042f335282a8a8b498f8b10af59b3c36e8a3471a12658b44dbbfc7e3251ccf2b4599a319122a8b1b1f929252d53f4d44eb46522b52933d1f88812b756658d21505a4a8a53e7f41119599f454d66b52a24a96a5068a4464e4ee7a4164651511505515363e10b45162b594b442c69e83a3edb1964a6ce2ce86a79675e54f5f93d48d0583c5e031b))))))))
(br 109
(br 153
(br 89 (k 7 14 0x3babc3252e4bcfe1159e49caf46cf61fd2712aaf46ca625cbb111264f92a45c91174fe2c47739a364b8932c4e2fd32e3f87d1fc9153a8e2047f3ba4eaf854c550d9b911284589dd2ea326e2c4ee47c471264e9227751d173fa4e1fd468d864c351742449c952e24d5ec11224a9261ec77579014952ead) (k 8 19 0xb5afe8dabc9317c93a8e2ba7c8d8f654b1c4988891aab2d58e2b4ab6788ba4e5694c8098ca30b6cb84631a4e7b55492c355e1cc6096cab24da75fc7b28d2751d3e114b1163730b12d62a22aa393886a8e1e9f06b4baac8088e456aa274b150a1abf83d94cab1ceae43546af15e3995649b3e6e459dc2baaf33cab29886abc9724cf645527ab88baaa86abc9333cab31e5697d6c51cfe67a3663851b9ebfc3e6f4f15e2f98f431171829295a774bc3bc6d5e15b2715c5790a9795a774f88b24d9e44499638c72fc7c5853b8aa6a829532349f1422358e1fc5b25d8a5a9ee221330d4051f97814c63648c718e561fd3e49a664a27296a13114bc31c939593f2542864c45254e5014148082d993254e6570928715518b293764a8e4f67214d4328c2398c9395abcab24a8aa2eb521ab17e9114b5012569391696c5d5547d5aa7))
(br 135
(k 7 16 0x679cc93101a9a8c24c9f2cea34be524a56211a9354ca36789f28ede45cd1808bf2b1574bce63d9262bccf27c9395d6c4ad463f92e63d3c2c59e2a4a363a0c1ac80abc9325ca994e6e18a948b180d3d468f0730ce93589422c53e2c48f5187328d5224a47a8d82568218e651a56b1304fe27c992a515638c715c6b1fc688de455336328d5ecb)
(br 141
(br 71 (k 7 15 0xcf4949311609355abe41d1cce2c46b0c6cf4b8afd1d0e11658b3cb38bd0c51a2e59d9c94b1661cab52d2d9e896cf6ceb991751d73a4a86133478c833d1d3992b2c10ea312e9f98cb367892ded453f68e16d274f17357839aa6ad2c59e10e935cc775583b96caf59c7c3bb062c4a9a8651ab4c56792e162a320d5707) (k 8 18 0xad41c2b9dc9309328d5a468a360b2c21ae6b189d31506315012354632c6b1dc8349aac426026294649acc1dd26a98773990e45a9e2af1fa194b50e0e47c3d9fa5b598a12143b28e43acd46cf1963b8f6838af9dd0751842a74c509d849164c9a44d4d37712667895a1477358428ce4886693126431ad968fd0451c51cad8a679268d4bd561329d33c6586f41932931ec8fa1ca354862a2a3aa0c3a9271f41d6ac707328c4750ace4ad5318c938f8af8b6558c72ba188f9cc53286a36583a93a8d0cf1d46b3788e8710ea3a4d66af12514656d0c470fd28e7a92dfd66494ee2cc7733e9e031d1ceea318a588ee51aae0e97))
(br 126
(br 138 (k 6 10 0x15b24acb27211a54b264ab324e9c9473253957d5592d0c539662c4c1245970d05b1a67629ca365c1c9f81dcce33c9f634fd4628654676a9d8c598a78712757579553264f37) (k 8 20 0x14b2c682a0e28e7f2525665a0b272871721a8b9112b49598d835ccb995a5324e832cc64a8d4e112a32ccae11659946a73084ac87435cc5320c732ccd6444a18e659c5c59c34ea4e463a7f2b52cff290a18af4eccb526132727e93a0f251422cd439597397c44a5a7e59c5d4f3d2124ae2e4ad1749431d4b28caf2ce57092563a9070d94895ca49ca5648c5c626524cc467a9327e2cd378ba0e29cb341e1286850e1aada9c28d4354e76abc1d372ce4e4dd0d49e2227241d5b6515c56992a59ec84a8b4194b3cab8cf938a3c9c9aa4aa3ca494a8aa5a4f2b8689392f4358c57996932ce2eb1))
(br 132
(br 165 (k 6 12 0x127107519479392e1072712a4c942a325d4ec513a53b2428d92a9256a3a528fb044454e8f87f958a98fc95dcd5d41596af23e55467d360eb5) (br 149 (k 7 12 0x33a9c55b3c419262a4ab518831329319ea3b1b1c2aca92d58e7306655855a0c7324d8e7f2e6a992632e86978a72d62283dbc4393e19f6354c658f660accfe1968311fa194d8e60ccf143ae9033d28660d1d472705bb79562385b33d5f2ae4eaf1660bec751d2741ca72cd5628f0e0d7632cd432394328d77506bf3f) (br 169 (k 6 14 0x25ec70832bd7331c975be5f571575195e63d1c4bedeabd0cb1af6b7aaf07192a3a0256d4f41d2e53d07c3925afcfcaa9929c8b367a8f272ae4fabe444cb6394757e4f1f) (br 173 (k 6 12 0x59cbc49865acc4314c933f8cb39cfc8b166a194eb496a08e4bacc9350eae24edeaf0cbb195e25ca732cafa18ab20c9759c9c4047527c3995283658558ea57b2d253891724cf64a57358c3dd0e0ec7) (k 8 18 0x2aea7a7e65a8c55c9751897d1acc5263e20e65b1e5e5dd7f325472febb93b47e8ec71b44f6fe21a8cb5273679394745d2741d6f22f1fab86396a51a9c6b0cb41d8eb496b6f9fd0c4fe0e65a3e32d6649d6f15e4458f931968b1265388aa3a1e0c16d462ad6629ccb23caf28d5724cb30a72d58e59946ab8c52ce4e57a3e6f083a9ca332cb39395e28d1f444cdc1d8e3308b29cc59391e41d2524d1132d8e24d4657aae86afdeca186492680a8ec71fef650d4620f01555479f91fabdcc59946b98579172723eb7916c72d441ccb2bcb393b5e0c655b2d0763deca32df3fa1dac5188d1a49f4be0e29d9659d662f63696b2755c5984c942c5232b32d54e49a8c28d4e4cade2023a946a70d23da4d96202cb358a4a9d6f839171c46ba3b1e8763)))))
(br 138 (br 161 (k 7 13 0x1294b44f99619d1132d4e67967274fc58492c653d969258888f0fa44a9d9629c8749a8c59946ab9194f65a29cd1889269711e598cb2cc8f44437b4860b249f4068a40480a4c60acccbab84492aa714c8f2cd465aabc499252bc6924d3b53a222f8d623244a663e2bcc50fa92aac9ea9d9616b1f4ee0ec7) (k 8 16 0x5b5792e51e4e9fa6f5313f8395749e6ea3157578fe4b953939539facc5796f51865d4e7e45d8e93e0c20fa332d4659897b1d272cd5f61c4fca749d473716697a9dec31e5e304cb41e7e4053f51caf9b81ceaeaf8f883adec72033f9ddcc25d6651ae610763aaf2f15f1f49d3726f3fa9dac088a8d4f679d9274fc4f6ceb9ced962aea296aaf16a88a4a32c4ba9ea6a34fc35c9e6e24e8318c65a225ab2aa383d8c0862988e838e6a9b2c80a4cfe0c1599075724d2e25e8b9b47f11729cfea2cfc2ad963ddbc3452559916b1927572d55e0836595e9bd8ca3d4c658f657a224bace4e0e6a991657b2ca71ecb994ea9c1d8f5b12f45cb0ae70d1739fa4f192e73d65893b2d11ad89728cb51114e546a79b860a22934bc2bd9660a23535ce3e2769ba3f7309fa9c736398a689626096b53197630cbbca8e0f4b)) (br 156 (k 5 11 0x4dd1f11167a3ea6a7b192562d67a51d1f14b3d8ccb496a7b2927a96c9488c042bd1155d9f05) (br 159 (k 6 11 0x95d1ca4cf49db3c28cb367c45350a6d1633292230745c4459ea3c149e888a5e64cf5478c94351d3b94864952b0a933d5964a32d2f2ea62c454180a2f2d) (k 8 18 0x524a392b5058acb304a3ac32f132b28a5cad3b67a7b110a3ced434de1a9eca40ef2f4ed4695996595753148b88c04628c75461b2509ea033750c92ceec6958a725c4bd3c7d2d4731fc51d3d5396aaf22e9640492cad8f19296ab8cb4958f1f256b19671716165a0e979825757945e92526a20c5a4a76a6a8b4733c54e9aa4aea86c7e3228f5da08aeb2d4947e7a25ea7345179a95151ccf12b18b43a3a7b1916b1f5051796864a8f45525174f52d57446462d85963465e50cc9839830d948afd1ccf47cc52c32d25664cdc5259d4ed2d3168e56d9e5267b19928a9b2d434ec5464a9aad2a095b63e32c509296d3714e56a0ea6318ab15aa72be8659c7c51a0e8faaecf8289d634ad3247f15149686a99663fc7c4ef1acd907b18a4d9451e6e56cf15112b4c8d28ccb49a524422ad4b28cb31bafe94b162327)))))))))
(br 101
(br 141
(br 88 (k 7 12 0x8b20cad22a992568090687a4c9d09d2b51641926b326a16c43d515b9cda228cee3451620ca33f42d8e651c04752456643d490e63b92659c062e8f0459cc5306743cd68368845a0d730cd5350d23548a99cc87c8e2eaf12350c4983e1f51fc38b72b45837dbc37d1c7d1fa0bf19918de8b22e379cd6687) (br 98 (k 6 14 0x1094449293228cee49894d25671272b1334714a50c05562649d2950f4056e203194151522487c252557b1c4ca8292cd480a0451cc18ca2a968fa2464a2750184acc4a54580922a3a1f17) (br 128 (k 7 13 0x27f4122c7d292b2a2b09575531415751629a123ecaca1861a08a93e8932bcbf4587d2aca32bca9246ba2a69ea94754555d84b1ca28a5414750c23a9145794e82574de3e851a951584acc2fcad499565b8a0a9493204ae2287d1d481214ad224d22949124ca910a44926b72b449afea618ea516656adcab978ab274b346b4431c8f2fd263a8bf408a9a74932ccaf21ead5b8a2a7a571154a2a4932fd1b17) (k 8 15 0x695048d4251916592a92a1a7ac4925a091a4acb28ca879a48d8894323cb38ca4ccaaca2266a7504cb1d8d28e7a1173d53c5791ed1266324ad4327256cf61282a744e58e51eaea29223452b4d57725292a134108352cbf638e7530a915cb3638de5fa35260d17ea5a82a332b18257d1c912b5131f11254849ace32838892a529164671d68e2dc9112963a0c519229d2f6245666097e2648fb1c9d57946759c8a0a5ea9b44a0cd6c715))))
(br 145
(br 135 (k 6 10 0x24a84a92625772c61b291559c95282a1a4e65229ec74fd2b2a4b196a9b012b294a4aa7a869ca0315) (k 8 14 0x31c8094194c353d4951722e9aa1a29eb32029caa49552c48aaea2a2e7e404494aab9a0b5721a9a9fd455782bd4e2ba6eabaccaaa030d4d546624aca535541454ab28cc043f9268f93d28c8dc4a0b3963c543f91759d9322d53ab88b54c7fa58a9a5e7f55e7e4a4a0896a9d548a99d712a28fa5a9fa532b152509555754da985454b4d5d4c22a497014e58e0a76368255d4b2b8a797c0463c54a0ca5470921a45d0725658c36520b15793963c5e7a5543a8a19291728e6f39146918a953153b18adababc41a5623672c78fbf4a4a0e9e88ac35374f6aa22a9ed56fe2de3fa0cce2ab1522b193f52245ca1c652d545094a67227a59c65094155a13a4894653d74369035325a9ed246391640cfc8aaba82aa44255d106c2b997f0d1226395b5beaed108b4898eabc5e0327))
(br 149
(br 135 (k 7 13 0xb4c452d43496c24b3aee5b8a72c48d20444adcbf399375349d343930c55253e46aef632c52621ab759d0614c611f446962a751ca4418a149841adca1304af62886b147318e93539635b28a2862c943454e60a4ed458693b4465a29e9b01) (br 126 (k 6 12 0x14345c9488b93f2959857ca6864452541d0da894628e8ea7109087526ba84c4517948b345d559ea4c8b82864aa594a9aca61a82ac4b1a86a993928f6527d536390551d5e4e549272a9c264f1f) (br 132 (k 8 15 0x1fc6d5ec36841af76327292a22b30b362a3f533f8bdd8c8fa026288653d0ccf271a24f96645b0e3692754cb367cfe0a7a1aa6b9da69614f4314cb3bdabc2ac97a82b49ccb3282933f8c536cfc88a4e9c93224c9f106a1926ab0e649b6ab2a0ab715fa9a86af1263e93a92acd8a50c24c9f62d8c9d2cd4e1c499445398f89e86aa5175398091115240975254e652c70ae3f926315274967a5387f15c9329e521664fb1602a3) (k 8 18 0x45d1114386a4a8b9598891f8c9194051fbdb1c86a4a88a33631478ca2e566234b162264b192ad254a7a80912a4a32a310daca22a48b310d4328c51aa6a1906a5b14892228ca1a9da388ca2e86d1d6215f59a9c524b6495054447d45d66b187d41b16b62b2b1274b4b1414a995a54962c46a21592a61a8bd1468a8b1952488cb48ca5b41809532cc5462296a336b2d6599078715350d4582a6a96a33418fa7b27202a0a5a25b112a4b19292d25b011675b8ca7a94a0f3f0a0a2e3e942a1c14b59a2a0a2f65295454b6029e9118fa5339))))
(br 157
(br 135 (k 6 13 0xb59a245e8e94c6486a8f610bfca5275161a8bd6c2fcd1948772fd293462b5522f4f28eb1d248ca2b431198aa5224e8e293294558f51cdc424a78696350c7368a2f01) (br 147 (k 8 17 0xbdacc8306d3196650506bd9faabd8d4b17e2fd5fa98fd2450616e8329e8629c8f2dc8359a2c52d37a9ae6a188b47d062b2962fca7a19663710659a8611686a2f431354fed2bd9fb6313eb35790c2836364d06a996615e3ba0d5f2fd164f12947c55a9cc5b18ab2727b22cb3aba62a0e8631539a9819d7c4720c53aad66c721a8b8488da63b18a64d506671153155620d872b859a0ecd8ae9f23d7f244ad9b97e07d4f87e8357cab2fede574589128a97f25a3823cea428ce8d4dcbf2654ea3) (k 8 16 0xa3a530d53d3d12986c052518e9aa1b192cb17147a58a0a4b0d28e8394f3f29e53a8f3551868a1a8ba6a51e969f9b459aa645a7ea58dc8ba96b1da42ba8f5726aa35786b17544499bfb1a82a7c496b2a8ad294d54464d64e86b5388ca4c9d1f8ea4655582ce44fd1ab28934fd1d8f150d11dd3f2cc809b42bd5d5e09f9faa6a0a966b21aa495c9329d4624a8f91f4a6c6835c4a993d4455328ec658d5328efeb8a7c8ca3f3963c244f49cc564a4550928f0d9488aca6224de2e29c55af6c72724895b6f106a9d2e3efd)))
(br 169 (k 8 17 0x47cbf15f2fe3e49a6e51d5c202c721d7755d5f2fe3f6f0af22ca3418af14e56a8c83b997e9bc9c518e657880cb5173f6be454c55c66f3f0aaa0254a1a465a31597a7a3453d50486cb63e4b62e9b8b59a32f2aa86a7b2d1558acde7e4b53545c4de2b199c9554e43fad33f22ca38491f10d4de2a8fd540f6c7539625f85f90243b1c5747cc62c4a93fc043463ead20262a3e8328c8caaa8fd1e4e49c9bc7dfb4b) (br 173 (k 8 15 0x1174f5354dc9f91663a1e47d3513fc69674fed24150163c9d454e48fbf41679f9fc5bcf9fb092ce93a030f31d8c97863b449922d09939834e61e1fa87b1d8f07d93a1e9fb9a0c47d174598e31d3987a4c26f4b55ca5a6a8baaf1557a8a9c9159f88ab368caab2f45d4b51492a2b3f4e58e26e8babd3f31dfa2965598cb31a2b58c292a0c2b501319173db365f90d419668b08b68af65988b868bf2ce2e5b091404bf3183729c87558462330d59d5d418ab59b1e4e18c89274c720c9322f1524ac510993a7e9cc061f43) (br 177 (k 8 15 0x31c968a751e4e5cd7f97c34a2a4e9aa7296d244fe528aa5f4f30e9398e29c8fb992724efea7c648ca6a8a9094664f3d05ae2b3f9798e9e9fa93c1c14e6787a5a2124ca7d464a4e6b3cdc4150d4595e6898e536cf1f11997a6e928b4a532f4de228f829d8f2f4dc4bd8f1f84886962a5c7dfa06d515579aabc45cfc4d66e21c2726ea79fa8e2a464fd4051111963953491258faa294962809012c6bad108b5bda24958f670ab1a52f68ae647d494a63213e3a92251a9c835fc34cd95659ae69b946cbadf3f93822293a7d2f25ea5234a324d4e344a320d6724d634712586c542c65a97c061f43) (br 181 (k 8 16 0x10f24e27b2743d8ea391f41d0fc1a0c2928ca9e9ba7e7e2fe1a4f58ea30b757e7e4552d3f55e519254bd8e13d558d2a2a33012b53993886a32dfc5493a5f0187820cad253392fe4e9b9ac45e2a80c3f2e22b0f4fc31e7e6721d770475fda2868bd947014e67e8797f27b78464ab43602949326291928e7b2710d80a72aac5486a6efd12d536029298b8ac3d4e5bc5fae65ccb38bc9c8baf6494d1434c72190651c3e8e31d4b0d165d192fe4e39897b44bf63c34a5c5e3f43) (br 185 (k 7 13 0x25aaf2027eb1c9ba030f14129e2a7ea124de1ea322e9aa6e4a51922e8ca1b3587a4c4550f4265e83a0c63a8e5194f2724a8896f52d554fc97c062a404832b537849377e9552b4809664055e56946a70c718e43a9c678095bab0849a2518dca78090daa9493450dbfdbc9294ebca8266c1b12cb498cb38bd1e4e12d53d1c43517a3ac486a2f1525e9f8a727d4f96c061f43) (k 8 20 0x22a84cbd1f43c8b12d424fd25ac712d8f98e738b9354b5679fa6e465354344d62aa3cde1e9309ecd53e5494e8698e5bc3f29c8714e5091a49d7e8798f4620f476ac0629c3ea83471994f425a35589aa3286cfd37498a3c9d2f53ca3c1d37d992d3f51521b09c1a8c5be32a59254367e9ba3e25e92a6a2fd4b8bacec704dd8f5de729ea031759d35a589ac7d47ababc9ba8c4667280cfe2a0732d8db4b15f570daabcfc8f89f9fa5ec706731c874fa8253a5ea38493f4dc5789f6b58f1f7e884a02b0a324f5193f501446bac71069b916b3222a8a1228e80c655142511aeb4480a0a1a3018ad9c5fabaa3a4a25ed1aa8a8b455d65e030d05b90e639476f29d569bcfc29d7e10e9659c5e4e15e4650d4dc9ba4ca353d1c43449d3e54c5cd1a3ac46890d2262e92a9f15165465975bd4793a9a9f909978a953d0d96c061f43))))))))))
(br 103
(br 89 (br 149 (k 7 14 0x2928fc9d3313b090934b4a118e4f3d8ab57c49a5b2553516192371446b298b72e95e2851f2bce31b12d8ca0a5c4919067f464b7848af57cbf8da8c999272be128d91b51ab40a309999178d93349d1b25a93a367b13a4a8ba5b95a69bb8829ecb72b4a32b22b4a39387b1c4ad28e3632612370ae49d1b3d80c5753345e721e6b29495d84944939179ca7ebda36849aecb11) (br 141 (k 8 15 0x20b532aeb6c5c7ea0a88d6c4150962e4b490c75c4699282be4b534fd17525923a8774ed114b4af10ca356dcc2a4591a64a3c93d9ca8e4eca14b511649393a95b4f26a325894e62296a527e857c14fd92d0c9cae254e8e146911d4c951cada7838a44c92b44795a63d1eb615e51ab48895ec9b9c64a390e55e2e28a9ed4c2b4b7a0a134924e6396e558ef3f25317b98526529c9ed232b4b7222499532da3eb652491d4d3d4fcaea7a8b2d49e95b17a1c048095aa382d8e68f2b42dade922dcfd639472b66b1f) (k 7 15 0x2bc5189347d6e7ea2c9398eab149436e69baf62b51149cc7558c5af74f4f51f45ccc7e91e10d45c9d2b509a49a4af3f64e093158a645cf6fd2dcad99d6c3d91f28d163f51f29e479fa8faf68b56e47530a349c8f3f51649eb6558af29e8b26f7b56c4458eab99d0c3256e5684eadcaf2b4d228c8f468a3588a9c951545d111fa92a22a3c34325395b95a88c7e673b))) (k 8 14 0x16319434928958c92586c9d3325a11692b2449292929a52db2c444c84c9ec6914642a364a56933296a383a23090af45a969590d2a4c74ae8220287c353f20ec7c485b4acbf2a51a11680a1e95c34a95887eb1d3f2030d0c94061a54a5629d8f410a4a0c9158d8e95a3454ac556282a72fc8f23495a6e538a76391aab49c8cb288b13c774d480d755220e5faa5461194aa8c4a9ecaf1dc870ee2fd468b17e3b90e9395854a3c779f888a12a310c8b069235565796e28cf60beab45c1c7747c11b2b558ee9363a2f1b))
(br 89 (br 99 (k 8 17 0x64dccf65fa3f6b22c3d8ba074519791aab101544c53d93d4152513349ee6aead2829ee12315015ac9ea027b968bb2b27a86a3e1ed394fc5d49e573b12b47e7284992404b58c98a4041e8ea48a7446922b1b14a4896cf686a7884a74c595a4b330809069da48ea2d98a8a95f5b13d153334b529808b54545aa0c3d9c95f16cbf0d254a0c80a7a628f65622234ce48ac648c9e4a9488511e53b3aa4cf71b0489d43d9ae02256812353a0e23aa34872458a12b48e1282a328aa354ea3030a3e4ce23014a8fe02f8da2a99a540c29541612929a2831f48122a4b1d52640488cad5562856d1f46636a195b47c7799c044067288a9b2b1115ad4d4be564b4e8c52363ba5a88c04256025952adc1ecb7959060953d8932b22e91cf45311aa35392b24e3e2571f29cfe324934e62a4a57145636fd) (br 73 (k 6 10 0x488eb1751c3052ab70773d9fa2556e0655a8b0ad0dd2b8ba8e2b44b2b88e46c8b4ad0eaf18246c8b5696e46dfa97) (k 7 20 0x2d49ea869bccd7159c9bc5cd14352303aa8b1b4b509a4ace4b533ae8b5a8e9ca671b8ba1a15b47d335b90e3dc6ea647d171474716e56947332664d9d91b4b488a9a97986562bc57d6d1f9184cc7761c8751d5d308deb396a848b76896756e2f1b15e51c8c8da132b2b84bc6c7b29a57a8c5194ab726696a2b1135c046088e3d96e23c9151cab8da4e27cb72354628cc10758da3d5e1ac5bc6d2ec5))) (br 141 (k 8 18 0x2a418ab3a96567720c8a912498890ea9328e3a90687b141ecd662c058e24d0113246926c59585acb51554afc24d2a1426b18a35afc43a0c5f9074341d8eaf23e3588b28ece28d33958475e47d266419466b1dc2555e50c1cbf06159d0a83c7d8e4ac8713f20d4f1dcbf47e8219847cd28528eca1deee3f4a32151ac7498849a23e9432b59d4f0a14197cb39dc4ccf63491b07132524812556742c7d3a29eadafe406ce8313238c7d0705fd250680a3f4723294888a4b091422153213d244cab68fc652963cac63a0419d0795a8f3f106466562ccd58aab2c49982226110d2a8363845533a1a3e0dd1f1dc6635b1d261dd3a0934192b358be83b1c20d0763c058a4cc2ee2fcbcac1566b959276717c499dd4f27657c1c24c8b95952bf51962b7) (br 91 (k 6 12 0x24c8520e95926c71331cd4e28d266289ea5f1f13a62c1c848fe12a52933096293328d234e9260fe7b5065a7ecad8eab) (k 8 17 0x92a5e27a8c9ed5da185790a499ed5db394f27a8cceee6a711994a022fa7b2b13b849fb070930f64991b3b0f76b19f3dd2c579264b63902435162bd2a24d2d9a90f4052d4f65654afc426568689984aa1aa393884a669557cad8a21c774987ea5a4986393cac5b1cc2128b4b488a3f2795ccd4e1926255d416729914e49bf449a8c80a7a8f98a7ec1c2662292a468ca3e0772fd8a5393a49a641ac7f88a027b03da768622d9341a47070c53597b64d3fa3a0249a8e121013dc4480a7a62c1c20d8aa38ff25059525192658a80a8e4e11a9190668841ca5655094d20cd14e6a264932284999ea8ea7109436528fa4dfb2b20e5191aa08a889d406ba9ac45054352512692a728f88d1ec9f88a0f0909f88a3f2d95ccd8eab))))))))))
  · exact (br 105
(br 135
(br 140
(k 8 18 0xa2a5ab39b689a5f39089cd672969845694650d975d286b9997271261af431824cded8b4d82f6878b0d7a1ded164d4a7b450d25eaccfd9616767e8eb7d4ed628e49d0ec6565470d1436ca26d7ac0ae753ad82c3535164a9c95397cdca9a5f6318f4b65e9cafdb626a6898ecb36c4f9464a89558912bd29eaccb626286b51319cd3c6ddac4ea5ed19dc544be2a18e6dad52534636b194f22ab5346764dd4d4d4db31cd189ca4085b2ce459595a1c9d29ae8cb36d134ec65a269da766a146cb1a2bf31c4293ab7a28b758493b2cd58a8bf36cc726a8aaf44557b6b9696b26c93a535b0f71328a96cec9ca7696c6d6b0104db1d1743686287174357e45c9d946db4366e89b3c42aba8a82d645b6e5a98d1d4553d534ed4926294a5e9db1cd15f8ae96adb24aa788f2fd6abd24a88b466e3459631daf0b)
(br 128
(br 90 (k 7 15 0x7f15ccf088ccd7e6b91e91a861ee277b26635c8fa1a6e89dac91a8a98a5288d6c9b9ae35d2a35d62444d50e3395f8a1cd53f346273b26a548955195a2fc8728e229b42c287654ee72a2a2208f6b57e6b93689d765231e5b1b) (br 84 (k 7 14 0x35a5a995f9494b4a324d6226d435797b3917a8f14f4cd175fa865e9a2ad0d71dd629b91e2f54d2b7575f9314e49ad3557898bf50d4d276b2c4e0ab71435ad6367d6249ece4c52753563828895f929ad830b5b61d179cc151512735918aba866895d3f27ea19ad4f51e2685b2c526ba2729fa7696a65331bcd1a28969623ed3d17b2b0a226a1a9e265175fce60b1b) (k 8 18 0x4451346c93a668d8d1265594a50b4509527cdb5f9176598e2b5a255495236755e83f926488b2bd22e37916ad2849913ea293256b450a2c4a12b4bd34468d145ea14922f4cf11629afcd11555e9aa68942852a84a8febd2bcb7264a191e4150aad344c2344a32dc27e2e9a9b62dd1b68ac4a13cce424e9f43441597175b95e11b3b93e86b2d6209f1fd9656a36b1445a232caf63a7428cad2449d2844eac5160b28bca875215454d5322f4c72649d2dcbf2c69e35d1336cbf2c6672d045f2ea7b0ab74e9422dca14a8b7255a21aeb728c48e2e9a9a286b2c86b5562355115f91126621662c4ce4692257b15)))
(br 136 (k 7 17 0x29aa3aceaba4ccf32c85b5c2724dad533455b65e88aa8e4eab3538b9a236cbda685e9a3534a51733e6b371b65e8db27eb0a52a8c566f5b26e4dd4d4ed5d4feb6a8a8e678d15761622e5ac56a75526f49068afca34be2a17e4ec566267d0cad9b60936393e26c935e9a34317a0eab2d0da35b27e68ccc2a697ae66e4c57e99b6e2a1ae65b1d490ad5fb6cd1859332930b9491731d9f25) (br 130 (k 7 14 0x2fc8696f5b50c25f514e5314349cc4c89ccd524d51724b0d4cd821832543522b111798a1a44e669d15a26e8615a5193142aa4934e4915fa26cf0cb8ba7e689ad4fd3534676ada666d89acec2c55d9a93168b2e2715) (br 138 (br 137 (k 7 15 0xa92d49d1526393e31c9f6ad365ec8b27cf62a4c7c58a7c349bd76d64e5b72d1465b9626ba6e345359c9353450da19396acec6084bd3b53d4368a1a4de7e9f35d622a4b15f8d59aca1a765721a7f5bb2c929294e47f5196a5b92a4a5391367f4f95232ca3355622a4b127c954a512bd0b5254b722571638b5548589133f5e89b4bccb9a94f868b732c5b99663a65a2a1) (br 134 (k 6 15 0x934b42a7519ba6299c9458a6e5f94f1847d4cd465664a6256160d0c50d6f56c7f5853f4dd314a64a4a5a299cbc45c8fa1a6e5ed7ed527e9a95113b59a195122f594a676cb) (k 8 16 0x31c7765d672b297d1c2be5e96a669cafc639a291b2c8ba16d705ed75352d44d996d1978db34423db69f9a35358c32e5f5b928306a697b6c9fa8b5b1b668c2ccbb085e5a32f585174ced24952f1a29fc2d334ee52181c492fa385fc5cd75328f339ccdc2cab9d4ccb48c68aa6acc2e4b4f196b5ab63453fa89539c8992e64bcb2a927e549a2b925f792d6aeaa635e2f591529f9475e9a33992d0c5089fdec8b4995e5ea5a5e53726eb11a29d658639691362e68d0c26cbf8b9a3394be76167a1d1ca1dbc6b286cf1fed64fc4be7f3bad93b4dc4b53b5b9ab171373f346664e49b95e5ed6d3b6d9255d52f31c2a48f31cbf65b4497b6c97cfe1731))) (k 7 16 0x36ca91529697215293b04454de921cd2707a6b9464a9aaa91525c984929aa79196910a992889aa53799a4ec1a88356a2a92674524ec1adac45b9824be669d1a28b9132af6b45c42aaa93ccd8245cd1658c15455d32e9a2dcaeb465e22493162c192ca44b451aa64a4948b14c6b50d5b20c4b4fa29c4d6e6a8a1a2e45add3acf))))))
(br 138
(br 79
(br 73
(k 7 16 0x831dcbf0f633d2c1d9526098e2a4774eb2c1c563658f617c8f0ecb61c536ad9b619ca39993a859bc889aa26c7760858a0d371dcbf5b89ba6c773394647a16b5142162bf2d41fd96b73c93949632216bd2d4b12c8d24ccb1285127d10a47820cb679214a95b8a927596d107b112b728d7e508a16b8715d4509b457275968b)
(br 78
(k 8 19 0xb32acb131c852bc558d131c43c5c599465498e57957434c8588663447d3c92b6b28cc716f8ba86af2ace22ad0a1529aa64530fed118f1722eeacb0aa4aa2612a5b1a52d132cb2bc85a1adc44d3267d6f31c8cc7d2d1a48507ccb21e86c118e5b9194a4a92265a1c4c12648f348993048f8f889146639194c47d50e7e305439a9529915659b45962acc12dd0a32c1ed3251acd5f2f0b31dc831f48f22d322c5191c87d4649216d3552c7b1623eb2d173c88f1dd52266b730512d51718b8579167e20c1d639856d865c5d3f36d2a31cb12667d23c77549192334723257c1457a5e6a2bc2aa7ecb2148f68ce451a5236ccb10536d675b23c6da2f552668bcdd1f3b8b4ab29493523ccb3cdccca44981196792f220d45a912589225399e84cc7f6da7ab3252b531da311)
(br 88
(br 96 (k 6 12 0x21b7f0d55328c4d9124a9dc3112a5a91918c7c8f96a692665189b5acb42d48b2b9294e6664e4a9baaf4928aa8b879d08ca22eea4c92acb) (k 8 17 0x564792a51925a5095f2f25e5095f6b15f6124a4d65a8f92f5095f430fa3a92a4d53f4c5895ace48fa6a548779f9134dc771529b47d7a45d0d1dd7e1ec5559b552905b0da248b6572876f28b1f2d49ccce761064a96c7f2bed616c4b8aaa12beb6284afa586945adc448b52dcd53b845a16834dc772cd7a57a8c2673e1f465b4899bd92522c991f54624a4c9968a4954145c5dc5950e7e9aa2e990990c8021c9121328bdcd4b3cd64264f2d8c645ea6a1a62f69368651f5451196a8b345d3292a0a6d188a98969e9fca3098cfd3545d32266326d1e84d68e26a9998a0a45d35b49b43c99424b4736af492344a2a4a378fe3e8ce4594657169458f63e90b3f9255192b75117496b21e489b49258c9b41fda237a2eaf2a86f1549b0f2453449922c9ba16519f552cb))
(br 68
(k 8 19 0x102b72ac1f48b659615b85095f610fa82a165e116851ec8f2accb2bc4bade4aa911722c6f5491a5fb54142851f552d123e3b90a8b892689425595e990f2951163f98e5484296e6aa22458a637d742875d4fef6d898ea2c94458de92d3c43c5c9286e298de8bdccda1bcd122c7f0b6368fe7916ea9419112de662dd5e4bc45adc67116d54baf422d8e3f946584b5a5e92d65110de458a7299988987629937435544726b1f23d3211e851a47724b1f445b6c1)
(br 128
(k 7 15 0x2146d232348dabd234a125450ca34468ecfaba44502b51665e946146b52ccbd6a96e2851f659fc354b72b2bcad3114e56a6889c9c4695e87921d424a8e46a81e4eb114e56a4692a5e90c6a8554f23fa7b114e56a4697a4f539509346a88b26c7f5a91a4e439164695e8795095ca9)
(br 133
(k 7 14 0x31c7f234a123c99132a310a5e8fec117a60b2c99868a65299ba62565899ec441a57a1327526e9ea63115a8bf23d824317a1464c9d49ec456a1fd824d1824c84291ebd31c39acda219647af4c75088c982929d4d75a95ca9)
(br 43
(k 7 14 0x63b042d93645af47d10a0cb2fd06479e53263b442d93b52c9b22c51b6e8e36c9bcf83c9322cc95430b33d1b719ae85b1dd02b51964da8426689a6c4b97a964594b22d6e339461674726e8fd4d5b52d966d9fca9)
(br 84 (k 0 0 0x0) (br 38 (k 7 14 0x26a68aba4090440eb50516a60881416a20aa409e505b0a83791054ca826915d124d11c56a4685a9e5425e91134da45756a469a25090260ca4345355756a1aab55e983191422a9822f4d1284f22d4559ea0b391aa5b94644d3d1965b8927921d422850a408a32ac21d134d8b23b9068fad53246851ccc832bd7a608b5304b3235b67f) (br 33 (k 6 16 0x3d9b71317a608921996f4b0db928661ed6f3323e5996e518f75315e638479465ba237135d3911f472056a21481435aa2cccb23d82468a30facb52c8716c9b5e865b04d11b52a75) (br 28 (k 7 13 0x5aad2254da63d74551428125c5e9a21a4af16d6a31d424a982166b51f495345b7471822d4d12f495306ba1f495344a129651ad4c136e8e2a8bc575472056a688795089b5e92a265829cccc16cdba38aa2b33b5a51952cdb408c71b52f1f266d396e35cf6518d71eed6258599823bc4c97d4d3644cc115e9b35e9628d561bcd125436a64c1658b3345b67f) (br 23 (k 7 14 0x28c439e41e47d5e9a24a94222d4b0a647a6cdb5a88760d1cada2e99851b2c5b26cdba3e7c24b2d2bd115a9aa1a4791f57a2f51a4a83cd6529465835d116508fa469826d954608fa4a9a30512a82a5e5185598245b2cb51829b35e961a4d132c8d254c12662626ccb2cc7b28cb7a98c71ddb67f) (br 18 (k 7 15 0x94d745525d052729da520da99304491e4694a5399296928e6e1e5694e67b47097598be3b8852f57e6b916355054dccc2d5691b4c7a38aa22d2e82c7c6089b194f22f48db48414ce720ca799491123477348c1248cb1567716a5799660a6d322cdb67f) (br 13 (k 8 16 0xdb2728cd0d3726eaad2c63a7f1316a51ad263cf45e8da5092a608992bcdb5cc8144d6a1b49936ef61a58f5b1961d8c1459366d93f8986da26b521a6da27691b77b31eb79715336d4b5a93dc68a1b4953bd98e1b657ad486b1d7bade0c31e5ebda4e9da2653c8cd0d131433da3dbc5aa5a35d0a3495e1e4695e8795092a25583330c11b4a12f4b5ac8b526432bc89227b59544f2284bdb48d22d63251c559cc7c32ece32e6e8b9068f9ae2d4832653d5a4a38988fa27694f511ad8331e505254a3998288ca9b47c8332ca3a988fad4c12bcb328db67f) (k 8 16 0x82439b657ad57b15e6da8cc702c8f35d4e492a6f472056a215aa468795092a21b3b0ad4b22c9b5e87735c9560ccc2d6b20b3595058231ea2445510c8b5bc868a64922ab7917e32a7b59544f23484c8d25bad4bdb48b58c8c725c559cc7c28f4f65ace13260b2e6e8b8f6458a7b2c8b8f857983372ce9bb2d1f20cd7a58b3a6ecb47c8335c4f59653d679787d9b9478fd4eb61825a9046a9b45a9825b98e68a644da0e260f6790cc4f1372f4149528e6644cb3345b67f)))))))))))))))
(br 107
(br 134 (k 6 10 0x266bd594854b4a3041d8682cb12d555353ea8228cb799cbc32cb725d62428b121582276a32ac932fd721465bac48b1469354c948f92999a1707) (br 139 (k 7 14 0xf2b5254c12243e8ea3c8da598390a4694a52a44ac40f29b58a34b90fe3c8ba4a91212ab741c2d60e9b32d62a10b76585b8df4123512304cb2dd62a913d23e99d0d6e63936429314f63647e0e22ca9304a1a8ab331d969d0f65893160ac24ee4a2829ea6a9fd2c9b83a2250d3b1625b961a59b52306b54b1d9693) (br 154 (k 7 15 0x97962a9465291772c4479f4b550533a1afe505338d94f41d3397b040dea9256824be9e50d165650199dd447a9e23e82226809f66653d33504a65047b4587f5ad841f4610c2c717495a08c128e662c5015ace4509015a97b11) (br 159 (k 7 15 0x5b996b12e41d64aa08faa10a33e91a306669d2d420e7d51a9e36a662dccb24e4aa296aa913353cb559a045b9964eccb2d5528b1165a89eb2c6959a5445af6a787f92913254b14bd3d99a8a1d4b15aaf48c9194c55f41c53a0a9e50ccb44507459074453d4be6644d3d4be4a12a7f1d49d2ad6ac7) (k 8 18 0xaccb519554fa30a622c64a45dec45da47f514589665bccc3492a5595258ad4284b54aa4a5047d494b554897d3c3aad57a4a4695d492a3259b0424d464693ab909355af44ead44cd3141d8242a4a49aa6ba505250ea4ead42ac93a08a6306664596a92a235dd694f5e4b549541093b28a965a5a42d7a5550b88d774612650a5b411f48b153250ea4ead5110c15e9265047d22d9632e5a2a64a88d77324b5390abaed045e94c8b10b498ea3fc944ead71e0c3412827d2328b0fe3a93ab512635c9442a5e6592f4f60eb0896c4d4f41d82888a992d770a20eb50eb2525f4f161c5aea4aabf410d22f632274bd448a32349d2d572405074949354d76f622480a7a83ac292aa5192822756a4591992d9ee2c7)))))
(br 128
(br 84 (k 8 17 0xa2cec2d71691c7d2d2c29697a55ae2a31a232a9ebc9329e96728cbf44d054f6721a29ed0f122ee9551468a9e9ed0c4d5539cd6efe50cab56eea44ca7d0ed60d2b8cb4bd2bec2b727e8b9a23451736c3f4fe72b0913344db4fc922849317a96adcba2f517338268d257a8b3b24ca99b71f2a72d4c86795657e3c2f9369328a5a926871a25791a9d428b72f4bbaca37d145ead51e26495514ab51c6c2f50d45c6fb485b5f95e2acbd2bd7b2fcda264855ad6134a50a7b39a28a59ac99415132fd8e51b2c9a8af16a57a86e64d5735e93f4f49ac9d9622f3928b27266a9cd63f07) (br 156 (k 7 14 0x16b850c5332545b9625f96a505332ceb559cd428cc292a9aad5673f1625a966284b52c8b32d66a236a3a62b51315aac434a752b1713a5a94215e288d250a74b59a86217eb52c8870f6b51a49d4ab1c58b6c4d69e8b86ac5d3536e6628c8b8d28d07234a54c24cd174291b23765142d51aa24ac5894c56abd09b2ad6a2f45aa4cab26d622ccaf2c49f9e53a594308e4794a8c7266c6a8a7921532d1) (br 140 (k 7 14 0xd136c4a93a15d7a24a8c2d4bd276362d4d12ea3c6893a855d45055d1b72d8da641e56a589336109d428b14cb3a344bdc4afe2c6eab5ac2b72ca579355ea7a8d8bd938bacd63f07166448c74c916589355eb5447d3a6884ca6a9d345660c569588853457acb) (br 180 (k 7 15 0x235531a457a1a2250d2056e59a745ea2644b544eb448697a52d131b4d242a845e9666d82260e65a7a6d688624eac4225423096239086accd14e956518ab2cd422f4db12e4db449d5892445e4e99d64b50b11b62e2d5162d48d275021aa88ac2b322c89234b1ae8b1275a26da1a79) (br 188 (k 7 19 0xd50ca354a128cab2fcda2acb7408951ed4435432aa8e38115e598b34e92a6122623ebf44d8e4aad4598b34353a2cd65688b35092a2656e2548d5f8a9accd15a9e40eeb316e794e85995e795091331d6a290c72fca32acb7184b54c879508994a8e4284d5184b54c92a590c22349533ca12dcf2692f42d53218e9a92a6da64b5a88623544dac2b32fc59ad4f359) (k 8 17 0x5b9465f883afd4b28c955ad4c68850c1d1b50c8b4116744d6a689427b0a1344322847d1d4f21426d249074e96ab10b36597e8d13136ae24c4b2ae8b39fa6a40916585318bb542acb74e91a6a97a588a32d4354b536b0a675810db3d4b6bac7204950c250d55c0c5cdb0b32dea242b453216e9d434d11a286ac4bd2d4920b52c6362c46165a0e5c5755b55d6053d6aa64b231c7f4b5315044934e2445d424a8bac1cd5588a1b556a0d536e0483a840cc444a9b6852c28b96e88ad49f87f8ba6a6d92498a3e4aa6a6dd45322c2190f4551aa9d10a2a93a494446a97a88d45124cd5d2865899683c5c8bcd4b0a550d36cf359))))))
(br 156
(br 51
(br 154 (k 6 9 0x2db474bd332ca65a7696c4c4b6274f25a9d99e284af0d258af4a3c460f431134ccd654636a392f1f1a2a096151d6b19) (k 8 19 0xc12849797e43ad45096b7116a358ea60a545b9561e53250457498b522cb4a8a5ad9d622bebba5297a22a0c6c58ed4b3e244a95497c785f9728516d45124b528a55c285f9564792f1f24cb8d9511156cbbdb4415c8f95e65ac5a2a91263a8d6196b168af42bc931fd6a4cd62495795ad335e90727acf2c55247caf445a223699af4c58a69ea54a9d191f287374bd6b1a2b5a82515615ae4b1b58d132268fccf324dd0744c3f8aa4956b25ed18d8d682d9f1e445252973747d2f23ea5a5f1b25b1319e499624ba8f3bc2831e962dc7d474bd3758d6b4cd3b44ee2db02dd11a59b6d18fa6252d4750e7a47eceb08d14f4ee1de9e4ed4b04392f7b92a7b434d8a5b0e99a469b1b6779b8b124cc72bc556669b136db0978f8979bd2c4d8b94b96752d5f1b838438ee57ac463a4d9717))
(br 58
(br 130 (k 5 12 0x26a2cb1c8b4cd7115e9536c4d4db9d9971350c65a233d1669f9b719) (k 8 18 0x2c5592fd2f41cdbbd96c1a4d12e53a24982c70a126ad69bccc99a7e9aa8c2f75323ec6d2d133f87f1b69a9a29d2149a97a49b4883cfd35287171324e926db13a49962d15a8bd22d3f2553520edb5189fa82a5c4d434f49da86a5c7d8e1b73753d4344ca9c96674710a438fe4ccdb3453a479262f53536d465522e9a97a344b3137a59169d99e4dad71736d359987b3f895214c12fcbd2858e136bd31c954d499932db51a5c92a869e8928b5284b20ed9c31638b38b2c7b88899135983b8527a7729e89a328383b7118e319f8c74cd2a5acb3a269eb625a8d563c942eb4f92d4d335e9672cea1a3ec714699a54bd9a85f9e4610bf2bc9723f1e38a14b92549d2d43fa662d96ab12a644e5e58af43daeea0a4da21074c92b792a2afaa72516ad15ad336d8a5d9d6d2a73d12d9ed3cce92a60a7b4318e5ac962f1b))
(br 37
(k 7 17 0x28a9931caf1468715e8d07e949b6469fc1fd2a5e9526898e9319628753688d1548d1b39662d66a6dac48b9b652cdb9ab3c25c5f21e0e0fab52e4a35f8ee21d062fd9628c28cab2bca1b2b0288c1d4f18255c7d370a15e9a2cb3f8c74cca30d1559467f3587f1a34507d5e916549b6a31b69accc5fad56216a2a92a42b6c5a9525997f1723e8ccd43bcfd9e59)
(br 30
(k 7 16 0xb507e3996ab331cdb0720b5054c8f2951424a962bd0b1228ba2c57ad123e999414cd46638a317b1b5acd42acbd5a892254aa3c87b1a4d5498d127ab5304721aa93218b2b1cb336d054d4d12f49a304791f4ae1e49530895358a2b2cd5264c117aa30995fad5621328bacd3f31c5cb6c58a545acd59e59)
(br 23 (k 8 19 0x5a97251afc8720e2390e8f17c7732c28ccb3b8cb438bd22cd136e0e3044963a6e2ce2e7f182549475a8e44c92a197714f4d521d2643132508bf17c7723ccb499348d8f66d9166595c4a91a610c728f0a19aa29b889a1d0731d171175ecdcfe6b0f2548bd51865a268741d3745cfe514b528d5e514b55fac44d4db14396aca8dcfcaf5a9462be6641c7744cb363b3c2fcb6578d53c971428aa1a47336c6f2649307e63b548d3f88f31c5528ca932cb311aaf4e89a9242556e5b0c24e9fc689529a97ab528cdb588b8b1d3536d9e83) (br 16 (k 8 17 0x354af1968723416e5796c494ced636d469a8af5a8a3a8ac413b1b6243f17b315a8db2fc9a5c53516ea2930db45d2a4ed4b36e6acf16a99ab68f88728c3631ca30a3b18a343b1fb926651cdc51d4445cb6a3ac69bad52628cc7304852d4722bcb510e388d19ba4c8628cbf4f49a28c9b90e38a4cae2bcb5152c1464952ac2f4af4d6665189528d6ab13093331ca30d12a68a99946b13581ac5a94a545fa828ca0a31d176adc42560e8ccd59e59) (br 9 (br 44 (k 8 20 0x514a34ccc70b66aa6e3d8d2b512a254a32f4ab428a13c8b32558254ca31dd6a7f1324a91a111324a94621c8c9a4d51ed261b12a2d5321ec5a9a4d5498945496a3911a2664a2f85b1c46dcdc874990c4c97a5091a0f70745c7731d264d26e3890e2d4c13f95c5a95626495234fe611426092a4c9454ccc728d266b0991e4c13f89236d353468a26f1736d534d666182bd22ca94d4db1b646d05462acaf2fd6ab113d465b62d66a26eb336e7e2d47f8b93d4642dc1d8ecf) (k 7 15 0x1431364692658af4a909d27a931f858c6d334bd13bba8694b448f8b7d0ea6db14b61c952a571638c721db62c47f63525155a3671525a971344554e869499716786dc1cb347cff17147506368ba5eb6ab6a5a662f52d89a9e29707a18a3154bd17ab58c93b46ccb36e3f35)) (br 65 (k 8 14 0x930c449214a92e24a97151a742b8de4c8cb2f5622c5261553ad1162599461467f61c51b1ecedb26632da25e9b618f1b0c78dd0c6392f3b18f334986898e599b71b1a2a796f2f09b31e0e98b16a7967333f8952a4553453a67d4c4a8d2468794cc999844917ea1a0e8fad562515712559e5c4d1254554e88d916b1a966dc1cb32971f3fc5ca5a8e8ba66b6933b08d12a4554ecbd4b62620b13a788897b07a194f31d338f8bc97b6931e320f6479bcbd28ca5a5e5e9463f5656b35) (br 103 (k 5 10 0x13b1075a8fe51a66db29e8c9373bcfc9996b350935a8ff170a68f8ee9ea324160ec7) (br 88 (k 6 10 0x21c65a0e2ac93bd97b127627f12a5e9b69a95268d14198db9bad69accc4947d4cd7a459529a9b6a315e264a922d7eb5) (k 7 20 0x1ec51afc5f0f6519dc5a9468f32c32cbd468ca389a23e92a2f4ab428428f6a126492254a13c8b32558241c8bcc54728e47c6d6a7f182549475a8e45192a4c95e5a88b96c714dc87498872ce8e4318e28cee9ea3268851afc5f23c519dccb415264d16a28485304b51665aa6f473f95c28d7e2f9192acee4799626495234fe611426092a4c9454ccc728d266b)))))))))))
(br 65
(br 170
(k 8 15 0x153434c736d462f48d4288fa624aac3535748fb6cd14ccbc89a5a56c7b1a2869633b52e5e2972fb0adc0535c9c5365a9422ce93af50d31cdb5188922c44a8c935b8d1478db0a6449655d345332518e116a5d956e5f8c756c63a6d4b57969224a3ca436cf22ad657a544db8fc1c136db1b6b3344bd5a894d0d1fb491f2cd0750d8e41d4351c4426d7a4a4890ae479e449215422cc6128d32146399e4495893acb)
(br 184
(k 7 14 0x14f47ccb25e65a76ada3eb70b797b76c9b12baac36723f972668fddd11153434db9799d436668fc1cb5a0f171464e917344cb31c51afc44f32b34c88526492a5f3120e5aa8b51113612c3b906ad056192a7641d1fa8e255244d1f25f3123f512624ca5aaeaa244a0f11b4899d4c97b1c9791e51ac283b6d17ac85a8c2c092acfad3534d45196628d62db132d131e3347)
(br 191
(k 7 14 0x565414b42c57a689b6585119aad4a9a766d8db8599ea323e9694f86da460d1f97ac345153a0ad254e233320f17169598b522c5ac2c8da3eb3166a94cea650d774cc8ca675d1434bebab5e1513638c72cc9ea8298a675328a9ea4e9de15a22f49347d3b6d9132269ddbc4b632b4ac288c6c9dd2ece5cc9d28c51ae48913298ac2a90d55d561a08dbc3913aea676913b199a91b12b434ce2f47)
(br 198 (k 7 17 0x2bac7254a9344db2971709920495a99525e9a26d8d526511aea2eb31a26d9318b84c92a75146548fe5fac4cf598bc3a96267892d4cbd344db2335d1ab175991411eb3256a65497a6d8b38b96c4a97a689256d8acad35336f46c29073562fa512541ea64bdb62f6bb0b129495113126aa229daf6ba286a341d116d92547ea625292a3f072b3672537725a92c9e1a222b0c950747e2f63) (br 205 (k 7 14 0x18b47cc729e99cd4d136c94c5d6718e36902689b654cdb253173474a71146658a36396a5789954a7414665af6a64a9a246d2744d8e4c4ee50d4b8b8a36da1c97a2246d5b22d3b6a82b8de43c6c8b26b3b36d462c47f65acc22cb3ae9b70b2269ea7693a5e1a3670975ea2c77ae8953456616ecb23eb3254a926639b46a644d4b49d2d4bd1154db6264cb3548cdd5614466a28c93ccd458690747e2f63) (br 212 (k 7 16 0x47d17276a314f97ac2b5a2e4f60e88da486a6a8bccc83a22b523e5e95e6596646d610c1cc51fa9a6aaecbc4d6628ca26d526b07446d2312a8a531b5845866a94c1d254456a57441ea6c289dd76cebd254a929f3520edb5185fcc54f464a9a369dc948d8ce65a5f1f25e92c4d8e45e6747) (br 219 (k 8 17 0x5a5331594a56a2175dcf885a969dd76d299af4952a4a5ad650d13aeb1c63b3eb4a66166b531d694cebad116ab498e5cd46db0bec6d4b5a8aeaf4a936d462a31b5bc8fd2d8e4ed4bb4d9cb48a5d9d8e5a4c7688b528d6931db636cd121c89a76a59b6c72ce1498a86a7a3e83987b48fe99c5c9988a52d1b44d0e25e99444d54ecd4a9a2e8f84ee4a45a9ebd43535286db5194324d3b276d12a4b3286db23f532773545d6a4ec9dcd483a22db23f532830d45c445b68bf16d25ad0b4ee6763) (br 226 (k 8 14 0x277692d545143c78d1b38ee146bd458352652b5d16168aa4b59969d9131fd3368acc97a969ea8a9db6c97ac288b0e93cd44668a99c348fc5c42ece3b885a8c972556642d169d93d1114a636b7a9767639254f53b25298a8a9dd9da25952d4f53b24a83a5f6712696ae68fe8c968bd5952d47ecf996d99f5a452ece21cb2c71194f6d221d8ed12d25a9075198e2cb6f0a47cb0da5112973126232cdb22e82b2ee44c9ab194ed299a883c6d6352d3350e2f47) (br 233 (k 7 13 0x8cacc8717a549594a519ae95dd18b7a976716732c70855a89363a8a99b445aa8a2658e51b6c5a8db518b56891f11343964db63a8b85075164892a73228b618ca533513d446369da8699c5ca5a6a8ba3e126d12a4b3166db2c288cd5175a8a191edb2cd35435464ecd12ccdb435174d51fa28b34eca1cd50d45e6763) (br 177 (k 8 16 0x54d1f21a6da8c2cdb62e5a2a99119aa2eb52869ea768ba328fa6a94d14b58f6ada169dccc8ca6a6daa686a2e19d515ac6e435172d95d435174651f4a535a290d54d1711754e4a97a6a8fd173e2f493c354634535435179986da4c4d1850b26acf2756a211b6858d136d0d4d517b483cad2bd4d50d36d4625234af44eb4449b6d3545d6a25a94ad2bd252d14353545e66751626595e598bd434db4d54620ebd344b3b6d3545d6a23e8bc94a0cbd3524b29a292f565254a66628e2259) (k 8 15 0x2a35319eb313d4654f1debac7119a9b4483946db2ba5e9a24bd256de8c54919ae9256d8a331d7a4ecb531d4568d9ca28d22992b172225d51122761b4a3294cd42c4af1aab33f8579fc6e2c4bf2e49258525444d5214da23c8522ed55a85c8f294af4954d492a0edb5185996a9922451ae497a27594a58e41d25999d440a862058e4a845a665a8c3535e8992e5194a5a241d2510abd345b60fac7344bd2b28caceba266b9565298b961113b0c65299a8f46d8a9638b1a284c8f288ab294a327514699ac488b3d6617e65a0f53236a5d9cd136e1659)))))))))))
(br 58
(br 177
(k 7 15 0x32c45b1a24d6a99969566a62b35dbd9195a6e212b5db3af48991359cfc9799688cd44a60ea1a5e8884965b4447ad6a192550d4623c7f28e5e83b6c83a3f171326da0e52c7b36ca0decfe2b2949ff1a27492252acaf4accfc9792b0d36d465046da2f291b68bd666645cbd3445c9335d216815a95345cb093a5cc36d355)
(br 184
(k 7 14 0x4955d24a9bcb5354456d58447e5b591515066eada9e4d4bd8393589b229eda44caba589076da6a495615e8996891b4bcd52153a4ac64929a244ec24bd074944ccf2d89836125e8fa4b1122e68d06f212fcca65112c83b8c267a651134860de51227ab50629d22683b0492a238125e99a7a9f9258ba1a791823ca26b24bd2d10d97a0f590b59ba5a4bd1f83c46d355)
(br 191 (k 7 15 0xc0983a90c7ae9a2c2aa6b3a6b5111f2bb2526a79226a3992669aa7b611619aa2e689535753545f3244d04b38b0cd517a0a2259ea3692a6ae92a5e9b68bd642b285d75355e96b24f256d86d1268393ab568c64a0a1a59541bc92f5e6a216b7988849e3f416057928282d87324b44e982c70a68692aa32ce8bad6b2446d355) (br 198 (k 7 12 0x12f3057244d05810953450da0de4b09722490a4c91f41d8247d6b592c3690db898b4d861a1730d59d175764b292528ba7a4f52f8f9793452992c4494a4a2b33d44c2e683254a468c65664fd1711a578fe4d9424aaccb65646d9a31941c9fc4ca0aba88a5236cb13463325438b95056925b195661747) (br 205 (k 8 15 0x2fccb2da4bd3bb39b64be7e4be6b132d665ad35b2ba68aa68b93589d3c99941445594a64b4328288a4a28687275a594ab3072c2a089ad86d21e569accf441cbf44ece1a22cad71612a87276862bc470bd32d4657a1c9559c64a091288859d0511b48b38c967acc7c92925c0a22222bd346c2415815949ea768b97b8fa4b1124a8fa1b511a286d06f249457a3eb29134164581125436837914192a8686d87321665954b2bd7a50c81cc92b532a78513d36edebdd9c888db83cfc51c36b22ce86d6482a2e96d844be3e96c46d24ccdb45d0750c2d4b125c9dae92a599b71320e92c365355) (br 212 (k 8 16 0x26e86a7abab2d1f1326d8c16394153d46b491f99cbc2d499da6c2a0933ac93394c1c5a93f5e9415452968851967730a46b25c5cb44b186897ca581546bb2516a184b55e93768c4426b81664c15c92520e44d3d929aa60ae68212445d5d92e64c1b0995415114d4665b69fa6a226a367d7a1fcb56891347d8eb9a8863d44493051217a68b2a9a8d14cec2b9224f246c9ac1d3d1379aa9eaaa269ed844be6e6aa0f5123f11b489ea0f534fcb0a0edb45c41d3da9ace9fa2ebd20f5d256b226b134965246d9d5accb4bc5ea14c13546d8b5505a29fc963347) (br 219 (k 8 16 0x199137aeaa69fa6a172b528c89a6ac7cc868ae4f231d7b44d4492a6a9ed84688b5226c728d33cc912e4d0454d6b53e5e9da4e5866aaea5a41d61a09435067b6913da989798d136392d4cdb65062e9fd6465a3e36d3f4d44d96249af4d15a95d49d4b4fcdb4d54656541bd99d35561b4c6483a4a608db4fe5ea0aef2912f306c2868bdb625ad9482e0551bc91f24e8fa4b7988979a09792e6436ca82d84596d685d073245c92a27990fe29893608bad4d6797af58543447d824ea56b241c932bc83b1c9524a88acc92b6cd113b92a2683d9d17286838b12864a284952c479b0c3652252a8cbc97a0b6125f4315368a2eb3b0aaec46d355) (br 226 (k 8 14 0x2c2b9283794449face8ba1b5924ec3a9649e6729172506f227b3f28717436b250d2d4bd9361d2752e5250caecbed2286a5cbe224b22eb4a7e31d3321aa35a4d659d3f45cbd344aa2976717a4ac5c5cc353fb989dca5796056944541ae9594460a2f28244541ae92a59da24cd2f4ed674f5b641ccb8b8ac9e4618699ca09252ba9aa7e8b91341cca2245d354f4aaa7b6126aaea5b11b496724a9ed753f45eb2565072bcacac292a7adb132b4ac3352f73f16ad18c91b4b4cb304aaaba6da7f2f12696d065347) (br 163 (k 8 17 0x1356644d48550925688c2b6d3f4d4b5a9e4973ebd0fe5ab444bd0b92a3ec75c85cd076da7e5ea6a68ae4f22e4a128cc744d44aea6a9996a639552e6aac97336126a688bf28d2f197130ada65664ec7c99a6a8bcdf3231cd125512e4d046066aceaaa25e96d9d534d5875ad4fa896b46d0722e9add4d5135b9d853da0933544999a33747e23690b0d4c8144f3254f0a4a91325507ae89296b534cc9ed757a30aaeacf2547d3d585076d9279f9078bd64839969289d25582574c736d3f9792f4693f227814b6823453531d3fbbca457a3e24a3796b9f5a57b04f1a6ba49d9c5a8deaf5e899504b522d7b9f8c12c2b39a88b136b52ba93a7e59591566f7256d8a0b05614a8a0a64852d44c9625ac95a319) (k 8 15 0x1a13c88b9e623792f6bcd4541102444d15ed17506f299179b2afa26683991079f8db496ce8b8b91e61b5918e52d4624d0b5a90799ca4889821e4c1604608fe85a5f1154468a1b41bc92f25e99a5ab2a0b6122686a3ebc91341cc9331967f17ac2902c12a6b3a1b2f10747d824ea56b241c49d7483d9ca1ac292c34a0c5e525851150c689b64ed27b3a1b2fb492c99ad2594b15062e5a6a6564b99f8a3136519424ca144c9624910a4ca229d304d6182589648ba9ebd07d509724ec3423d424eb44aa2a68bb1d3f30ab330a18b6c6da2e99a7ebd1465797e5993a5896b5d5730d2b294a56e62e54144488b5b7925e92a0e88ca488da6ba2a2b0de599267695660a2f11141d3d5e92a2f2b4a535d664812544a6bb856d88399688d75a22d2c725492b6cd1b390732e2e2f4d12e4b12561a67))))))))))
(k 8 17 0x50ca1a976722d3b28751102b88cb44d0e2268f9fc8a2d96bd28bf85b1c23325285513b8cb4590b63888a0e97ac70b5ac65c4d4b25285c6ece31c8b216b5a268da9767c292f4a497c2d6350d1b4cef632c92d9511aeb4447e4a51ad647e5e8da0e23f25264812548db4457a5a8fd0489daece227a558ca5a2699cdc51c2f464bd1b41d1f286a5a3683a268fd9f3226f4341d1f55447e4a4a5a2aa94ba094bb5d9f0a17e4da6689a3f254bc8fa271b23f07b894326ca1a5f3744d07aeb6c68a9e9994336d2746d134392f446c652c6dd0d3b9b91b3051194cd44ee6e46e862669b36d4b17ab2c6e0e8f8a910e63abd9717)))))))
(br 141
(br 128 (br 150 (k 7 15 0xa92f4524da2c9026397a31cbf2b4226c72dcdb3e8dea9266bd42939464a92add42a47d2f50a99994a982249136cfa852b4b1aea836529eb3aa64ce9345119b7ad2aea4e9c95342d292c57a35cbd2c55224e8752cbf44d8eb5) (br 90 (k 8 20 0x42b1256947caca4993544cc4519297411952f652c4989584adb49aa5a561d2cf42ccc732a152f4d5aee344cad2132d2ac25eb2b3d4c5535122289a7b390ad356d29c8949328cc2c7b54d514e4d5506bb8515344672a8856ca51154488ce541aedf48cae6aba224457a2bca15cc9cae6bd4467b752d29ea828c856d765263d3b9ca3f6d14b465539c971b48889434f4b19c8e49c964599392cd2a8b9e456aa46397b19aed94589431429b35d1f27294afd8e9d95d2747f5989ca4e2b6536555d3b8b93d2fc4dac5a345) (br 84 (k 8 15 0x27229aa0ce4b1ba949caaca5d4a687dcab0a775945b91eaf12251a673b18e5691e5b96293aea54aeb0253d330a4d34cb3e8bb4145ca68ba99346ea29ad12670a27f4145c449f6ca851696759599a4ecc927ba93b49eba29e5b2441f692a7b1ca1a8ca4a9e89a87339c9694e55d9ec1459d3153d0ad8a725693f4cc575b69fd0432efaa0a7717379334ed3f29e8fd0457926429968fcc53d2be9d927a9a174911f4eefa4ee0aa6a83394c8599ec6923553167412769eb3ab0a529cac5a345) (k 8 17 0xb3444a127abd282688d193a3e9988cabcb7284db2b44c9224d95a46b450b450ea639aa45c6f1f52a2eb330fa755e9a2284db2b415cd51a4fa8ba66bd15ad14286a8d7a2c5c6f1f4d115a509a28518850b1cb32cabd3447a36cc72cc9eaf45350a3ab44922554d1a345354a6a15052a8ad2cc576ead2b0ab2a7abd10ad13082bd668fa542cd2aa12ba9f9b6b128a4ab44f3391322baa8c1545559421f56e575396144cc9eb0ab9a3299ae83ea6479a8c14153a4c1532a0d156613241666a2accab2b502166a8984599626f272828f27d4a9314454111224d2444e249e9454c5113c9136912b2916e59c4f693455d5855998e4ace62e11ea093947e0aba86a2a93d4a4ea4aaccb16d9511b612e56915622ad1495215a29d)))) (br 130 (k 8 15 0x9ea8a49682a90bf8f966294b3678b34e96223e57966cf2e2b124d5260a4420e8caa3474e947609d428eb331cb12e53a42816cb321e8eb124c9d54a0ca49194e90a33c17a9a9323e99a8ab8a74514994ee044e99f7554892c7d174cd82ad0faa185991ea18b353d0723e92b294349a2245d973d4e8a91a54511ea1a748511ea197e9318f112bd9e2669ea871728659d439ea7e89aa49ea869295254676274c12a596b358ce41dc4c9023fb2d664a98e292b313932e7b17588a2a92b331e3ed7) (br 146 (k 6 11 0x14756c96a8abd183494fd350c1a395adb3442cccb31cdb96982a28cb162bd31daf0b14751539598b56db3c609af29) (k 8 17 0x2252256a7244e6615a9ca8f3da1ab6546929d2b656d3a6bcc44f66a4e5b644d4363a2ea4a62cf06d9a22c913792e67aa4c2c2449d2b53999a7a24f3554c9cb6cbd5a89ece5a31f1325a93d9f9a25e84e89d59e6abea4f5d6044d527aea9ac126a93a7745149a79494d4bd31eba53cbdb5cb68e51d5d1624e99f45216c128f2dbf89d33d35073488f2b49692f6973d51c858db2459e13b355f68f5d16651eba44cbdb5cb6e22649fad4952a697b445a93b4f52d5168e1b6b5506ca2deb6b10b56da9ea097a30a4ed357b515a216b472b74550d4d29ad15066a1aaa2d3e931f2ba47d3d44d662445963883a3eb523f416db3e725253f4d43e932b1204892929ac7c5a94aa28b5638a294ab3a4c2cbd6bc6496a8e36d492f44bcb15ad1d4116a9ea6aa2b463216aa0c65176b93d47e7329))))
(br 150
(br 128 (k 8 19 0x67a14b35153529ea0a665a9292d62cd6b1949d2328b0d518ad28aa796a63c652748d1f4cd0c8fa2699a4650d23436f6435192d8d62671328d3d5590d466761530d466d626b13152299630db0831d0aaaa6b1348d1fa6adc2c53b2bb1349d234351f458aec4d354651f4c889a3e86a1454d95454d6824fc9ac4d232a51fa7b2c296a3cd54d9fa760db2f555a6ad68519475594b50b55967e6dd04a798e2775d5aa8335898db94a4e4d4c72f56b918db5263f391394a6aabaa6aca859a2d3a569425544eaaa42d753218e9cd4c85acb3f0bd2ccc727481244618ca52665c94e5335d2325ea6a42d33955a9354a4591a4895a66711) (br 134 (k 8 16 0x6254924a6ad64b909b4ed7e1c6966d8a1adcc1173114e892865608912a5ab492e563331a192a9e49517ac86aa4b49b8ad22a6afab2899b72553ea22fe9f196d7a09438cc7c88982304b335d1f4584890a608d22c8bf44d245890b590b16baa4b9929130a963aeebf2ab3725e88b5e662cca3292cb306830b1112dd0653d5d182aaccd412225b997174f8cb26aaab05116bca420d0a16e835096223cb74e952cf) (br 145 (k 0 0 0x0) (br 140 (k 8 18 0x12fbab0a52acb5d53d492bac7272c9aae53e26a5a771729658d4b2e26ba629ccfd43a98bd36e5e5756949eb215c939d96b22e45a5d2712755e2e9a934a5159c5ae73f27293cec9fd2e8e1b4b536c514b54c95a91287694e46da8a52a7f47b787d24ab8a726a8aedaca552e8f1708bacea5a776ba3a26bd182db4d6cab126a4e89d9e8a54445c53263c94a359459a3d2245efe2de9c87744706c693b9eaccb8a72b7b6d5a4dd3f2d6abc5c8ba9f3b52e8ecf29225c6bd2c85a78a6cd4c251cad35d6a2969396a49d8c6f51eba2234b55e2f2907559d664f8d744d162cc9ba26db4fcc75a84fcadb3b522f53f36ceab516351e7ea490a529b663a6459a7e89a2eba5353d26e51d7359d6f4ed67531674916689b1c59a269bb6e4b0b1b69a86da9b3554d4ba7852a52b1d5c4f97b3936e2f1f) (k 7 15 0x27ecf27eb6ad70b0fa599aebfccc4e8da5a8b5574a54c959224934a47f35e2e566673d15d5ae169ed848b96a6795d5ae1633c65a2eb8a767b552524e5294ce7b4316a2d47d6d84caccdba9a6a5e82d697298b89ea97172cd3f16aa5b6e673709d9984fed6994ccb4d76164e456a748567cc46655d62469224b9172db2f61615aaab6d9f25)))))
(br 156 (br 153 (k 8 16 0x5654115955ebada95b23136b59b6526ea9e8d5214ad2de8610aaf524bd354b79b93b2f5ae27aacb76d5a6c9ad2c5edee0f170bd9a9a26d90a556ba29735344db9d9554f54d344dbabc4c56483d562ea49b553d0735489ab4db9a86acd69b1f1b649d07406a62969223edb28c51d4db4c4d2f22697d2d5f9a867914db16ab294ad11645aaf4b29ab499e9135254341c6aaea9ac04a19aeada0e9333d3d2fea1d7ebb11226919b641cad5162e20f355753788ca5250cf09f49afc6dd0cb3166b192a0e978a9c1d439395b4d4172bcb1e925798b54c1cb3919972dd3d40454982bf0afa1acca19652beaaa495550e96446f7078b858d5cb3131165018bc453b0ad4e91167b6c88cd62705) (k 8 14 0x2466da0a50cdb8b832e2f4348e633d09fc152f8c9439ed1c8395e2cd07524a2a933b8ca6acf11967aa233e2e839439ec951f4a41b75d554ab56d9e9da3ea9c441a35550d3588a7a828d12533f524344b54155dad967465496ad9756d9753838446d7432fc1ad47a1ad6246decb8ba3e2ae63cd4b55d4506ceacd553d0c755d97170b52f6bb19055952c7658ab57c16462ce828ee5bd476597f1756c82c451947e7701)) (br 159 (k 8 14 0x58888acd3767a16ad2c685a7c67a7a4c54585d54598b54de2233c55ab6b3a18af2c4ad956b72f60e3553516e5e95751214a923283a168bd15970120292a324950542eb64ed4bb9d1c839aa4d53d898d55554598a1635c8541cd50a95b9aa60c4e1a978609aa97c35451634f4f535918c1a5ed728b01948498fe42b5c75245552ab515164a435432ccaba77134bc98c95238282dcad2e626a184a6024895aa3d756683a6e9d1132cd5b41cd727a6e35d29308d742ad42453a36d2685b062333) (br 162 (k 8 15 0x41cb320f430ad20e0e52d515be86a6c7d31276a5cbca6a92a8a632315535e0ea68a5c7ca960a6251a5e524a991c345252e2790a54c952916a4b9aa5b97e9d9ae5363e2bc93524a4a2e5655356cab9ac7e0e86a1694c048f9b6639a2bfabaa384c53ab0cf54733e2e15a9d1e4b547c8bd1c56b3e3241ccf9a94794a4a4cd1f1625653a67d561a56d1f23e86a2e51d0c50e3e86a165fca9e5d6f51e2ecb18ea0a665aabaa494b197438ba6ad505ac2d434cd535258e54d4b4cda219f4b2c3339ac1e0327) (br 165 (k 8 13 0x27a85c1cada8ecb4dcae9014c9a24d529a0d448f9054c53580a522450186aa4a3a3e85b0488a829e880c466a94a2e51d1f53632b50db88a8268a6a554839ab691654986a0a44541227354c52935c5c9ae5889f5bc3447cab63c053a27c98a26ad51c9785d2152f28dae6ac3529063c160e56c055257535136458fe5f8a0c7d1345dae22c4d94d3f0d222a3ca450d4f4e9262aa892e54f2b63e83c158220eaba87354c53d26283953a6aca8b9019aa7b114a56b33) (br 168 (k 8 16 0x434d12dcb9244b5179215598893522485565494f60224b491e4b98683061ad727d4794e04889aa2dcb9429115a93c6087944d2213e6bc4d8f4a54727b5f4be2249488a771348e0a4342c9131180d74599aa2662244e1a809073552f4c50b1b71116e83c353a949355255d17e44d756b88947d135a5230d16249c1582970d550d2f2cd22a387726cbf4fa262ce4649507354c1162859264ea7c4d5656090a51a0e92b5e1a1828396ed727e52434a0a2685c1c54e9a83c7d4380aa4b1aaac3af243497d56224349fa690d9aa829e8cf434869629f92a621830d948929632233b9aacea9c7d3d09f548ea60922b111148b3c106894e99f558291f292aec2d314a68e3449904d54382b0a9eaccd14c895434d144a744d50d4e9a27928298a14abac2a193d524a0cd60ea926a4d4bd31d67555895a55988ad60327) (br 96 (k 7 13 0xaec64a0a6aa4a6288a1a9296b1f23286ca4b195aa3844ad24ea7e1b0b11349caac7e82a6a4a45d5398898c148593b7529a92a14a9a2e44d079ae04b9adaada86a4a0e276635d13a85a8f2788844c4c44c7c949628f926bf0feb326c276d2bcdc419149d752a2c2a68f295ba90a24ca4b02aeac64a137815a66ad715da4972b4ac225f5d9489d93d54445353cad22bab12764e42a461b33) (k 8 14 0x8395b35504a0a7b274c41aa6999c5c6da6b13266859226b99f0d4a44360a2629ea9b0599c0458a52215ae6781f60ea18852bd3b93a5483a1b855942f30793a52a6a2735808934a4d733e4a123a4ac52733c93c060a54c6ac2d1127b0529b0d46446602678ba95b199ed0c5253580a7a94a170721b370d183859c162e8593d4ed015362649d139aa6294882a9abaa86b716f2f253078682e67a94a1a98acc9892f41d0c4f566568ad5b9731321b0788ccd3b5d2ba22f5d565279a899abaaba87355495d49d790d5aed66822a691a3e93adcad35662262a9b49532a63497250d07a6d745bda9586d25c901aecd4ae89dc066a5669b270b9aecf6222ba56a6b3350c20283d764f11949811074999f5d2ba67c9e4a1174ecf52947ca3b3caec0632b5)))))))))))
(br 135
(br 87
(br 109
(br 101 (k 6 10 0x24a572366b276a5a36cf1fc3f88b80a5222d9e4ac3db453a33c979ac7f3988b51c462648b4944e9cc876307731ccf4ca4aa3) (k 8 17 0x1826318293146318b9dac80dfca3998b14044cd3731b3e5619f2bb39374bc8b1cc63ad9dc24a60dad7f9985c97b335183593b1533ea619e80aaa86ccca32a35395880afe97ccd9360c8ad4eb64994c223315550d30525264b563a2e09722b311ae2260a1b330c14343f998f667aae931312850d99a8e678cea3054c94ad28d9e49d4e6e127532532bb3863b0e4352e9ba2f332328698256a23531572ba8e67a2e63a4eb69b0e649a020c14b6a64c9531524c9d404b118317146b911524cb192af4a38c62bb466e8f086e0d7321b3349839d4c630e6a9d8c9ca2297ccc304ae4684bb04f64dd258891e4ca4e2a0d646e6286aab331331ce5e8dd8c5694a4ca4e020cd6b4bd1b11e8da4a931cd62bf))
(br 101 (br 145 (k 7 13 0x5855750d63513149aa62344c74ac63cd54d9c935295530112f8098a67a2f2d152969173454d86ca46299e94c949a9a2638a91165498f398098b0514bc598a5ce1a436fe25aabb073f52d39b3ab627ed131ca8ab294c36aa564c91a254ab69798f01a193f50d3927ea1a5ed127f1731e4b15) (br 81 (k 6 13 0xc70774acc78094358c9398e9f8d6a3cee2a67a65875ac4bcd52352a5e61a4348b3b8992568d63a9c4558e95a3725) (br 161 (br 65 (k 5 9 0x1178a917a3ac4890c7358c23798f8bc042c5a230a74c52ce9596765e2e37a4a24452add16cf) (br 57 (k 7 17 0x9d26e638bf0624b174fcc7ad84ac5d3f31c8b3584293ad507d4f1526a2349d24b71116929b557b2957df90dda91943525c689559f2e4952d12b15c184aa74a9bc925ad90d446a2cf1593548d3c97927562344b396e93cae0a97c04c5) (k 8 18 0x9f0c14550d4ad1626c8922d3e275a2b11a25d1352b52b459154953e68c1429e7e9586f4fcbcc7139225598a9173460a33d47456329591986a541ec4b8aafc9782854e7925453b0aaea6b050d53a9ae2a2324d8828292b154e88cd2c4593a46c143548b3a94a3791a956784d51b4c4d6234834b115344d2a2ae3051a2b58de2a54f2f809174958a099304953ac557e6314e6299e11aa7314f20b8a733c2198a67c14d62e8529aa21a9c9922d2a1164791b153049d588274951e62ad1214a90d58a98b5d18b250c6a79784a94e35c54b15f84c3693e13ad127d2bb58adc04cf3d86299f4b17429e8a60c145291a6a93e9514f2f2fcc6231175ed3f689174a8c13254d458d11bd2522d3e4058e29c23c8b27cd74b1745493e86a6a68c1467aa28a93a629aa4fa552f2fcc633))) (k 8 15 0xa9202c74344050d94a32abb448aa5254a5b1718e4eda23794e8bd6d2513aa89014952954a5b2b46c9a97f5ce1a49ecea48635fe3218d3f27e6e0b6a9ccf86dfd492fea3c65379d9191a280cbc9dcdeb69290114ec520a92b3c6788c489824325e8294e564ad258dd8c45e96bface27d3b45ee62e74b52519b59172768be0eb62dcc749c67911adc5e564052b4663656d494651b19f2bb191746cde52d6b5fd6756cbfaceadc348ca5b6325267cacc1c6d16314cf4564a83)))) (k 6 15 0x10d2f4b3b1c539065fd0c63a4a82cacb721a638c795b3c4166625f01496b64ce86404c518eabace95a2e3691e59d472397a9320295a8d7e24d5b50d6e15b65c5ebf88e32f172c6569b1dd9f1b)))
(br 90
(br 109 (k 8 14 0x1390c7498ada4d9e21cbd1dd4631c9f2f9534ccc54dcac4994b54616a99319998abf12b67a16d70834e98a1ae60cc6174f1315658925f791a4b985981948b94a58a27f2b2fd9f251291a52e546969385cb170218b8149e5a33e7337047b38b2988ae982969d4889821664a51a3693858c146c6093ea3216991a4298ce4ca3651a4c8da5f3b14d4d6ea2665b1162860cb46924cbd588932648dced1128d9f19216999339284da66c14bc8897a545633bc9492a0eb628c51c95ae304a335e321469709b24d8a68a7ccf0a624eae978ce39afc51b5e6e55c9690b250814d65a256ae54d359d8935eb062715) (k 8 18 0x5e9a301274c524c80a4a8c926b71395152f4b6026b50156d474a63292b1c54a4a4b888a868b11145a76d12a442883479aabd5f83f963192a52911654cadae2965f94c10d1b3049918233a1a6c98a4aa1a573348c5f8992a52946488a37014d98c538714d9cc1254cd37434acbf35e22454d23b8bf4be5a9d9ed8e11f194a52b23692ace44498a9694a77192366ac057e236bf3b8c12cea1afc955389528680afe56c749c2c236589aabd4ad266284c982c513715137010938a8938093a8b63895a4c24d8a4ea0292849a6c838a89345b1d6e4543563294a4a8ab1ca9679af130a721d7749e569ba265482b88ca5275858974988cc2d4ebd21662a7c2f47b5399ea918a67a0292a4e0faa198b0b88cad7e17a54a2691afd6e9f88b4951b465114adaea3))
(br 99
(br 109 (k 7 15 0x464714352f32c911849d12b5d6228692b4652f2232543527968cf495199ca2a4bd1b89ae45294249480cac80d3c65a4d46bd13327e56b3a9e2749f899ae2668ab5c3ba6c4549342d3292a9ecb5197ac122a858994984c917110a689b049332d3e5e880cb49111780a4a94ce54abf09928c4ca2ecb4be0292892b2cbf197134062aa9) (br 101 (br 133 (k 7 15 0xb294aa92568da4e9898311093a9cbf17f5d80cb45160329051e5b5d185432454e2baa74e982bcc6428d839fa32a1c54b997e17b2d2a529566027d25a36850d2b27dbd27608c18c9525452350e2b2513a8a952d1) (k 8 17 0x434a1d8d5b494a1926b1c450552c24f458ca6a2329d51e62232a7608355336b5e55d526a244d519691392853b052d888c182b14a2a5a29c7522e933161a92a72274c14b531496232914b64d0629c2fe633b5197359d26126b794f4b2fca30bf88dcd6ba785fa0c93ad8a75ccaea8e32929894e5190bf346628cde49f9829691428cbf988c235a1a8c9126296c51942711469da19615652925e5fc954f918b7284a92744c93b5d61d6b17e5b9363b926298c34f16e29e4cadd3a50a2c51942549bca7a7e2f4a12a4c5a39272517ed189c542961ce5f4341435502b2a8c536969325296d8c9c9224ea5b2b115828d55192f3cc8d4e2468da2b051262b8d71313a68cbd6e28ca73449ca5aa55f939175154b44e69e27ebb134bd7a594a54d46b174b1a468dc1491afc26536359264fc4ca3089a7da24ad2353cbd5301)) (br 133 (k 8 16 0x4953f4b6869594c5f98c29d79344c9c96864963629c7d24a8b6092d2845394252952634c899304869b05fa5f2d88a528a88aafd2f9291195ccc80c8c24aa72f536549cc5389b45519275825289b4cd1548d72549ec0a75f90f2d4549d889794ad33609338d8509528725a6092d306222e62abf92a4ca9a4a8a93149492a028ce2c53ad692a62c192d49ea66b22a92925a9a469bb3880cb489614b3c5426d538ac94a2a2aaeaf31924a4c62a28a8ac9427aa75d8cafe864bcd52a2264aea4ea714d9d96983114a5250a1cb6baa28accb64a0c32560c6656a3) (br 137 (br 73 (k 7 14 0x2ca9d54d1527d6e519aa609f45093a50cbf5762a46e528b1654149f28c8da68a96a92b4a5019c92d40686355474153f4d637331829ca5a8c88ccb4c14c58a948a12dc5ba6c8b28e2b25045cb51b286ee202b7cb49cc5505496a6294a9285aa99) (k 8 17 0x1425e97cbf2564ea367717a11315182c533e4a10c678da772b6678868715cfa1dc62a661a59f2d28532285a29b19e33e36a588d982bd2672d19d36530a799ea33e89b46c629124e99f3b285320754dc5496982c533e4a6896c5e8a3a6625c54c52767614e962662b91aa32374f139454fab73045e9848a8c16299f253448d8a52a67650a65366305b1dc85519aa3146ac54b2a7662c1451c06662673b308de1529ca8428e2b2d929a26b12d5b81b65ab72a5322648ac944da9680a5625ccc5b95230a4a6b33d467312d5b97e4b51b5e9524e8a11dc97947a993eb9096bf2a48a929464a980af546830b73049daca5ea8cb2984b29aca18a8b73053a4b44cd6e4f8da48946bd286028b)) (k 7 16 0x4e4b73daee6aa5f01202cf2e65369f3321b2919e6aa5f2520253e6667c142f4772fd1628686cb446af536a5a77151054b656baa5e465259484ca8c4c89951a5a50aa44dadc50c9b2fd46bd1055b9ae5f9428b8084dc05054652528f6756c6b09bb3a9635d0c51a672b03ecb4c151afc28d2f2fe5a4893a83628a5cac8b20aa5d6c7767829ae635a56a1afc4ccc5959dca5a4a5face4ad673150182a6d271b)))))
(br 91 (k 5 8 0x434b131529454bd0bf88a331b1334997a13ea9a56935f93713) (br 109 (k 8 17 0x44ca354c4550d89ac50b172454bf298c62de3fc5547519521aea32a53a28d2621aa31471524d6228c9345616991ae4d97a5685f9164bd1c4bcdc4d9ae62d4c1fd969bc2c54cad1b4994726c65c2cd746c85cad4617e4dc54a32b4c6131a3aa6968bd32e7e17b479cc5529172c589c941ed46625263493e89a1a4e84f92ea5a8cbf629252969cc64a3ab75344d624651b4ad3112e54c96174f05ca4ca95f845b5cbf658674dc5c445ae53d162c4ad2a57e226a7d1d8708999c37d390db5cdd274f84d62ad727d4653d374150d20b1313e5e9462f2b128c9d86a2282dc52f33) (k 8 18 0x314b986aa654a56bf04cb5c52daf3386a4a18a6bae33b4b46ba4d6754c99a4aa5cfe264a53395a225ea8c4e98a49c6c2cebb9ae8b49c952a57f0b2528a97a49cbd27ca94553f85a9c2656b95a4a458a742d7a42d3f4aca3a53358c8a3286a711a1dca74dd32a905fa65521dca3589162f29961c8b4f94348d4f350562093150d2344e6abd8a8bca651522cc5146a1a46a716262c952b828b107735c8315096c4d4328d624553a498a361d8a9916351a4628e62a2b4314c58a5f230812f65e58a8ed6c3a9c8a9295898a4a4c545646ada8695c961a21a9bc54c51619ba1a45d2d5b4ad1b3362764ec488924ca9274a78a905434acc55622c58b430a5e0ca78a98a52d2b49dcc8ac8e2ecb))))))
(br 99
(br 138
(br 133
(br 107
(br 134 (k 4 9 0x99ac253a4ac11832f24a53a46cb35507) (br 109 (k 5 8 0x12d22653cbd8352d1b296aba369294f43182bda3688a7b33) (br 184 (k 5 11 0x65d3d5855b48d551ab132370713d5499325297191195992689a4767) (br 189 (k 4 8 0x1975856b16691a6725554a5c6465c4d07) (k 8 20 0x22453af45a94ea9182648c1324d55990732d25444c9558cb22265aad7a4cc49c947d549594a5192a56a2554f5d14344d239294ea087317e43a5e632b2c4a82b0af2b4a3244c4c64e0449676a0a9729556bbc116a54a4a53a8217e4ad0d2344c7b2268b2229332ca1aaa89a7a8c996b329ebbb71195a93d5455592a82538ab304a92ccaaa7b331664f553251aa5ea2c94a869ea3254ad49ea86929128ca9ebbad1255f8bf839872ea96988d620ea5aacb332e2644d074ae8ca0a8e8db0e41e9620e92a4c45926bd24b2d14ecb446bb99226ab8ab2cd5797a462cf3bc394348e3624cab46d2fa5e3c4bc6f35626b5a0e9e90744cab5a91653891e1ca1c6e4b85)))))
(br 100 (k 8 13 0x28cc1444a9a475b25e6d92325c9fa9d4629d0d54ca64949fa9cbe4cc8b344a735d0c0ea4d1b65a053358eb25146558ea2bcc50a06b92a8cee286a34bd1b5e93350c48cf622bf09faa7415ad33518428aab92f4a92ac266deaba66a39285fced2d1a4bd60c4c1a6668991b4a4428ef411425ea233321b255197350d1328ce60eea33d888ccc99c9450a6488a9d361dcbd6dc1c1dca14c8a1091284ea36aae775198225b3d28c952fd5527b434c622b3) (br 79 (k 8 18 0x16b2df4355d2f17e53a6424f5661d574fd3b49f26bdb2ca1c44a18bf65a8c4b49d94892a4f0728c51cccdb448cb444d21424aad5325cd5451a66a19794a451a276761489ded0d2b33faaf1465d9644d7e44d4bb394e41c518ae62926bf1ac9b17acb286a7aaedc5097a4e97241d115a9134cc65a8e8fa9266a1894c1cb925e5397e83a651132c4e97e5e972a3aae6c26cbf29d8265a224c8cb5185aa6496ca4b9aae342653b2f49ec457e8390e3991117f2541d2641c994be26305875452d22cc3a9683a67532aaa9e14d117f674d883a4d57266838e7116d91350cbda4d960a68c92ab0a5e60afc5ec1ccb51dfc4fd968caae9d85fcc6228384994689d1ca3cc5454f4bf8a3b7aaec3cee4a17e6097a5a5569ec4c5b57ea3979114bcac952b4ae70715298ab2b4c4e6771) (br 72 (br 170 (k 5 8 0x6745a98ac491a992a288a676916a5092a8693a2491359) (br 191 (k 6 13 0x13344cd15fb0eafa975d36c3457eafa976754cad92f8cdec8c8a5cf561435199691b2b288cec5ce373d928b328d4b97a6771) (k 8 20 0x4eccb444b088eada2683a1a4aa97591a453a22aca248d92f4ce0e5455992aa46596648e26ad8a928288964899292583e2452e7ac8a1aadda497a5a4bd3d92c64b3ab6a1a262c2a92c2995664a0d18d91660c953f4bca1a972d8cd1c25ea2a83192a55992a2659d539e88dcf507434bc93288907acc949ea5b19b8edc304d589ab64ce0e4f551504d192a1a4bd07496324953d276a5a6713a3ea4a195bae94bb39139f919bd9731826ac4d5b435072f259552acc949693d92c66e39b152b49254b63288ab24f56156cb4ab31343488acb252ca41d6a5198a5ec66e38d))) (k 8 16 0x32cbf5ccb598755e4a97c4c53ccc4d9568997e538d129d135aecf4310757d3336e52ac84e97e5ad65324484d9424cc94a3445726052d4444f5114c97b69182891322656a4a93a4c582332a5a649244d641328b10c5592a362ce225191360ae68e25eaea6492a8c4e932cb4449faeb0724a51a66a1a7a4952f89d1f364444ca2250499a3b026a58130982b9173695e4509724a983594a71a226a5d9cacaf3532e70d2d35d25a88898a7b535ed0d5c8d2265114488dd0565446d224b0d2d496a869ed4d67226a1d76b347bf95544d0d4442746260aa35916a304b3554b528532190a4ac8e4691825ea244e9a2509075a8725e913695e6e275)))))
(br 101
(br 156
(k 8 16 0x2148d14659a84bd1244390a4697a4f87d23546c1236a3a44a5846aacb7898e6419135988b4951b416467f17e2fd0a4692a5e8264eab328d822646f344b35495c5796e25566166992549126cb7146bd344ea610ab2de2639906c19661669112485304ea6b146439664d9561f48b45d7a4c9aa2ada22f4b31a44c97a6d50899344829bc8992a82acd529315e3288a9a859a45a23e90a1fc5b2cc451f485548852a54253d175ec0435ecea99559f94656d015554347ca99234f27f6b3e87741d3d20a439b69ad646dcfc9aa8d3230e91906b327ca109927e7eacadd162bcb7304b348e2e27eab12a9fabcb368a742648da58de5f84ed3f98a7a8ca0eb3d2cdba987328c60de451a76862a6a18bd261574359846a54bf41646a7)
(br 170
(k 8 17 0xc521cbaa0a9d1841d4b2b8a621d6c2c11a247d2534622496c2676822f602184c1245322450126452182489064c98a29d7a29cb768a2531248d150501182989a2992c868d0571585114c4d38925e8ba4e445418fa4a10e82a7425505574ea86b046898a914c8609229915511404b207e82a64979132ad8452e5e93c450134de44e9222eaba22942869a24bd3b61d7a3450d4c92f45d3d49d2d44da424a88912a10c97ab48a11882358a5924a3e916bd4886b914269b6bd0954f8af29cea48966596093a17a910c56927452304bd1226090e599650d2486148a38a74493049102d88abc966379d582489650d02e9d58250906954cd646d94b20c4eabcdb8697b36d1798a0e3150736e2729)
(br 128
(br 140 (k 5 9 0x344a714e2745d68a44aca5a852242cc92488595155d30a64488594d532c50a34594ebd) (br 172 (k 6 15 0x9d2f41b50d576a24d44562a22009421291f4d702605112849222caf545811b50a4355d4d5229914262aa2a297a2866259) (br 180 (k 5 12 0x16743682b0cbc5065f1f5754516797cf41bd532d10b311419792f9ea3e0ee9e98d6b44e6269) (k 8 18 0x23ed11f5565396e9d2f40a1368ea628ba19ccb5209d55966509b425a885994e9d248bad056d24e96d754529e5fb53311a24ea1b516050a544b6a8aa8e6585574c525f0d308d116662e15614f55d4b5229902871e439675112459adaaea8a62984aea5a914c96468826522d12f67a989a48b94e29d174c43d96e4fe3c3f8c29910a2e933c92d8990c9454f531085509338f228b096c21264191174a1a45056d51531228d28509e994e8995853d598429454d7338f132196944cacc42a7772282c3b4aceb2b515f48fdc45f4b3a0d856d5955d0d7919179397b3d2baa0cb42f67a5fcc712a924e1fc8316cb3276ea1756d595315771210ac223697d054f49c93d0c91a4f3f25e9fdc56d10d31522a895361574a1a5e9fd14aea0e5753e82cd43ba9e5fcc53379))))
(br 107 (k 7 12 0x2acc129c6aacc4f94153d566094e89142608c129d137915653da49ea221bc9129cb3284bdb49a44a91249517508bd308a12aca74eca43e8de8b88d27cfe2349f538949bc612cd2627c7d29d3aa91664f98a3786f5597a50d4e2464b19) (br 163 (k 8 16 0x296a356d1b0db418eb530eb1316b28e96ada3628c4954fdda7e26377133391b4196d4318a6094320d5e518995092953d173477645cd1d29c4488a344850c4ca33386716ca3124378fa689b5063149a2fc832b85593651a256926529308a12ad13358ab264a149804d571324cfe28ca13aa1c2bca7a5851a274bd7889d2f3644f0e27cb609f3e9a24cc4d4324d5629c4caac7a46d5316c962646093319488993a89926c4caaca308968a2eaf41a744c8d29492f232549a294c6c51ced06126832ad22b3) (br 184 (br 65 (k 5 9 0x12f47c2cb233b1525fb6c378f6438e24998a4bcd53f93a91) (k 8 20 0x18a50a1c6f24cbd3547b189108f66aac288a64354438bad14ca236925e3d9ab5918a4e97b1923e22d32276d25a6223149d2f632692365797947c9917966a91174fe969d88fa24549826b16e4c982c51569d89854a33791c49d4986b1f46f51a7c664c15a51328d32344344a1a0da5220ba88a46f218a5ea458118599265692d311448991665f97a918c8f44e97a3122154cd51ed32348b35481427f9f8d649c4d3e4b10e1ecd54c86aa4b792cd528892d4feb22f6322634b4ec44c4ca324a38a5a934f964bc8e24e91348cd24397a6a8f6274688de45a4b13152a34f99c3ea3e28d3247ca11f4aea3659a6522244d214759264b275)) (k 6 16 0x12f6bd171bd1f11747e86831076b0d68b94f7314b2fc62a0e86b9d6c5324ca314b56e5e1a34b8fa2f530a397a3e93b6c5cd43126a3bd8a348a5b3b2e6274c5b7b061bc8b3574b358d122c6f49a3f13)))))))
(br 109
(br 81 (k 7 14 0x54d4b25a8890a5e99e2d29acbd454642dabe428de4194c1f10644ac29ee2d4f4307b0675f25f4b25c9da0e869b1dc445259d8a751e5e50d2fa594760e3629c46d7d4b25ca1aae66d725297877214934c8aeb04b92f516445732733b19280a734368d955386ba7653a4c77a08a733c9346e4b07) (br 76 (k 8 19 0x2357727c4f8f627c97838ab1d4895f87d2047b096a74af3d94d4e2ad4b4ed362fc4d95ea7098bf29c2759227672a3a024d14e5f8dc62a026794e29d3b554fc462fc57a2229a9d070f697c7cc64ed114b51f46d07430bd94d4ec18a721cab27e3e6792f5be8e2af4356dab25e83d2c8fa871b41dcc5393615f1f0f68098abf07b2047f4e922a726ca625c1fd6a42a7d5b41c9b10a488c2809125cafc1953a96a9c4eaa5075309b2d49f3a863629122fd3bad94e11cab09f3a912bf17c4ea4a57a5aa7a18a72ac630c6238f853d0c5fc7c87330a9419532a60e730b9839015f94e4fe6a106a3cec539d48b34955274713da4c4b9162a5064d97e2d4ee63d3b4ccc9274874289791aab21c9f304b92a43a98abf8f84513a62cbcaaa02690fe4ea7e5a2741523686abab92a535276458ea690d254d4d2713) (br 96 (k 8 17 0x47d0726c83af66bcfc4dced1b0bf49876238a62f8bf358a92249d6b9554e4c983822d1262aac62afd0724cc089b198fd0c5aa2e45d772349f4990731e0ca384dad5172872546d2628f4331dcc9f9174fee6193739d9cc14e0e2f8ee232b513eb92a57e27c9312c914dd4c4e4c99889b496b62e4a93249d6b864afe1a4c50d55caba4ad7a185335c5f1dc6b9925c952bf4e63f331164e4915587d4e8ab1d49313f291a43ace5195a824d7e9f26d722ad7a495334152d1f55313) (br 131 (k 8 20 0x20c9b46c2233b4fd2949a4ab0a377360c88955b086b9cd0c730b5495263bc4c4f94e1165b5a89f29d01629722e4a74e92513a6145d928514e4d9164284ea15572fcb92f62644ee63984ed043349aa63f06320e86b98e68988d96cc917253a750a4911f33e862734b498e623e9d8da262e494a725ca74a0a2ec94294c2d4a92d9922ac9b22c49936b5126a1a9cce5d14324c7d495564d9164e449a2c40682611f53a252d755571165394656a1269f4e4b53249b5c892aac4aad57a7123626c325878f8ee88a9ca647d4356d4b46d06318e62a49d1c52646d1f2cf2f496e67b) (br 136 (k 7 20 0x9f93b431af1b26692cbc136b52fca72be863992650c7316a92c7d27a9a362fd970ed7326d43999ec26e862d57e6b893538ac8b8de4f56a53a4a350f697a6615697d0cc64cee6399264e501a98fc5a922648831dc9b2d53a27267ad4c92f4b9274e2490e2418be358bd2d63e24f43538b52e57e46ca76b94c29cf65a974419362e4b55f9ae50c7324d1b17f333d99c2d5174e5338f8db8cb434ce4a85) (k 6 12 0x47cbf35c253735856789899c4e86153414cc9cad63e126b52bcb98c8b91122fc89548a75c96c1d4cf5a9124698a1069b63cd72d57271126a98ea4fa1c57c832fcab35d364b93e54b264a85))))))
(br 137
(br 89
(br 81 (k 6 11 0x12f35418b3bb78d62359ea396c4ecb76513b5aedea3a67570913a9234e8d67709922c82b086b3b936a1) (k 8 20 0x39916c9a66b5ce43a9264e8198b69197e55d04a0efc6b98a64e249ca8e64d4d835727e47d834306b8fa5a324608914ea64ab1acc59d9432f022d32753143a91a9360c946b9920a9a8f399d9727518a4ea0c1857f8fa5a9125f01325331b12d22d1b2b86f3491a25a8d9d4c59786b244d73244c9224a92675315825d25ea191f1225c8c293286361d4931b65a1d493459392352f4e8469264a9d44392a49b5c8ca44c9609c56504593f3aa6a5b0ccab9bc82c8c6093646a6abf9c84cc6c9d4b48b41845a4cb0a85ae1326293b5747ca180b5427481284d11a2994ba460e694ce5064b56547ca1808509363492a7533d92b7))
(br 85 (br 70 (k 5 11 0x2ce9faba488b3472aa86a0c285321b8fa45a7c9fe3492a6645a1ad7142304a94999e2653b39) (k 8 19 0x2529a97f0711325202b713aa31324e8a39ae931849c9824ca746ba24c524acf9f851ce4abd0c4cc9492c1cc1b39253061a46c99253072dcc1ae8275359ca644c98b2513f9c83ba249d64a02b728e9999ea31674fd422d9333b87fab8cf9dc1c64aaa9cb048a274a32ce9aa7e2cce48da0f0110a49ab68fb5c99a3e1dd9ec907d049c8892142a6f242993418389aa7f3913a67b25015b982330abae69d9435b2baa1a6b331434747d3a46d330cd5d3452535864a02b724aa341c9d2644c922c144947146d74058a1069ea7e2cce460d1c5ba0e4cc0491202339060f3fcbc5e4c51c4c919889184cf14d2a35897d9d3f4d4ba25230a7f1b4e4cf4285e93a9ea7f3913b0109d45b256e0fe9a93b391164ec0483245324e491609a45097a4c90a9c93d1ac89928bf2258218a35cb418d3a5498a852f5469f)) (br 81 (k 8 19 0x16f4cd730b69c9ae1bcc94e4d7b796ba38bf2646f1dd2667a660fc4c95d3351c6ba8ec524ccf1d9255ad414fc4bcccd73b0d63b8bd1dc12c935c98a6097a5bcd86b1dc2b99b3599e4996f860b72d2f75e0f8c935ee665d4316e5712f5b9ad3341919324a9126b9378a995c4b1bd35202a3a4d335fc6c3599e549826288d3e8bf999471accf17f3329885182bd30843a1477285329b0cf19ea3d044997a50b7e67adf793e8cf5bed6a79472988533d472845fa4d3250c4297b5d1825ea5b3599d2c0593e25a9da4c8d6085f5e89b1acc95b8a12f506126bd20f5e5ac4b2368392d6085f5ed2cb63790152c9dd1c430773accc428ee891aa46a4d7e142570ee29a4e468b) (br 69 (k 7 13 0x308d62652d809014e8eeb709f23a1a35ae442a5a5e8c280afc3e88e8093ab52842743aa64235829f5c8a1254775a97a1d44e4c15c8d244a7d0109f1d4e243a5c775b8b52f4b9286461326aad48d14b83a7d7e93) (br 65 (k 7 12 0x1aa5ba4a2760e4b0676aa4a0ab4b8396c549725b9ac216a2354b54ed6c5497e2ee46d4c9db44e08de5ea53355c67235485a3898a3e9cd4d6551d71344a3d9e031b1264396e5cf3251cc094b4657a3fce4aec04b3b2636264bd16ab719285a885aeeda521c48952c99693a9b) (br 57 (k 5 9 0xbf1dc6b0e22d93e5fcec35467306f213379178e22d8b72fcbd305929b) (br 53 (k 5 10 0x10a6aaa4c10c9305364fae4429260a668b2501202934b93e199330d149a7d5532696b7) (k 8 16 0x1c46f133a58ee6b90e5f92c1de721da02a397f1b0ce274cf3f9574b4bd19f3ba587f2ca1fe5a9dd2f36356e64b8875f89da5a5ec8d7325cbf218671fc8707c6a96e6093f5653a475cc48a03232fd26324549843a9265b93e4398ab5344669b07ea58b5428b550907544c15e97b07555d82a197f50daa27d6e2e7354660f4b0874d8ed262f4bf1394056a50819ce4671a572938d94c2347519e728093e0fab527233aaab92f46aa0e9f2990120e9f5f9ae126468d53ad1c4991a2fcbd3ace425a49a656a41d525ec04549321d4935a9a29f13230a1a68b25365b14b2dc11e964b8565f88707258a5c1cd72d85ece501034ce572531de3648c2748d9c8a925d2262592a393f3b25e4e9aa8d91b4994373064a75af0cc975b96a5497f65132304bf3e8bf2996b2d09125ca6308911d4fa5aaf53663))))))))
(br 141 (br 81 (k 8 17 0x147aee0d334d5290c694a7e5ed6b4a53fa7b16bf85733d3353ee69aa6c5c5361254a50743a3947c19276712e2da960dc4d4a5066b1dc9e9015c6e682a5e3253f2e69e2029953c6b0deafd1eceb329e99a0251cc94e499a9f014d49a50c59404893149ca026b2a69accc9ca02931b898a8644b25394d652bf05d54ba1d052553d339c899d0c2bcd779285676496580c1c22eba51e9e51c6ba093141d3d5ec3adc535998949d64ad7) (br 85 (k 7 15 0xbf26649c7c9786ebbd3d07067d0cb36494f41e0250e8e24631a15111edaf5d1325ab02949a21fcc5599072ccc62cf26166c918c97c04d7b988d56d47111285a26ba18ceaaf5b1fe464e5475dc8d49d9c9ca024be669189ba18c940566a39af3f20e50d1f9ca8e1edaf35) (br 73 (k 7 12 0x9d2ce9a90531967c095b59d4f50d239f93b445a294ce44a8d15f95345d239ea0a10ea0868d057e82a64828991644e5a3193157e7b30522b32cea789da226acf6862fd3d9292518cd18fd1c41e7e31b026897e0f6a08662089e284a935cf48fc14951024a8d14cafd6701) (br 69 (k 6 10 0x6b8d73d16e5796a46a54a18c691a1d050873a8d644afc465296452a2dc5b8cc5beecd521c6b9e95b53d191ae80c7e0a2766883a64a52751ad7eb3) (k 8 19 0x15b41cbf34482a5e5fccc2fc8719aa69dd0c64a7250cbf808856bc8c4699e438de2fc0ea1b5f9dccf18a5c99e871bc3b18a6790e9b4c8952fd0560817fa39c9329d9d44c9426293b0135daa404c95bacc35e4610c53a187f23480a3f0523e3fcbc4ca5462afd665b0d5264b741e7aa594710e7747cd79794f56d1935c4b95e3f96e438671f41e0a6320e0875b495072fcb79995b4bd675cd4b35cc614c4a4b78b9a3834ec634ce8634492b048c952d520264add666b2024068691923258ce4895350d6748d9208e9197e910bf4ca4a47d259c9d40dd32549364e92b0105fabd22244b92a48d4d89d9727533d324ab25662ccbf2e4976b9ec5e99257952688b52bc6d214ea20343284d744899d1c914058a35d3a264fe1ec3d97454b5449501628ea4ea645492a4cadd6683))))) (br 89 (br 157 (k 6 10 0x519af432f651a7b252dc5f94682ce4d5146354a33157e2fe3e9793f54ca998abf2532f92897b24d535d559e9295061b33) (k 8 17 0x86d3cbf105a7957b3c8c59d4f51a5e25f4f2fe678b16c6b2666b8a7ccd367b097b574f35e66ab12f6b92fa7a3e24a8cd9c9c9aa5b92a97a0b1f91dec1aa8898249afc6aa5d364651f080a657b0bcc11fd372f0bf28d37251014d906d5918c155dcc496cea7ae659d01ab8d5305255789792b414f44aa7b398f99727aaaa0286a4b7321b1f99dac16bb3e25059c9414e53d928abb05275ee5e09d97d5c82c7d6e40482ce5aa30539494aba3eb7272d599d6ca7af6b5965ad9255fc972dd2f56d6b8f8c10af4b64a4be3e8caaec927b551ab0120ac5ab73991d4cb0ab2949591a52229c51956cf6492f35450a8e026b93562d571573f5ee724449aa826acf447caf86a6a9fcbc2bc8b24d363595662afc5757b436d62fd163da8e6743)) (k 7 14 0x25aabd4449106a13129797e82ce43255535e5e5f90f250a72fd929cb04325014e6863250120d058fadc0915e64aa720d3daa82864a60a1a8ca9d9225ea78082ad4baa8c72f29e64c94d55f8a9b3c0d50d57a5a5e942a72fc625414be1a9eaa64967f550933d9562853701a189e8ee419255fe25059c8a0a4a93296a760c92ccdaea3)))))))
(br 150
(br 141 (br 140 (k 7 17 0x13b272252a3a1680d9eba2972a216a344cb3c38a5214be404cf4a51f5ba767d14b4e442ccf40529d4d74fa5312e9c90a20294a1535aea2c4bccf51d3da490b51c3c90a44a9451e9a2454a5bb1535aea6489a9e28f535c5357252e30460a5c192deba2ba932bac54284993b0147ccf9c8bf36e4eb529a9d8db59e8e678b1b167a165b19129eaa6bbd746b90b8125e1725) (k 8 18 0x172948f4d5aea724b9322cd8b314d78b85fce4d725d6a99cf45753952e7b4f05ad754f9e8db4f6674327264a662d493948b36798b132ba62a4ea5a7a13b334f50b649ae14f4ecf6733114aa2897e544542a724b8428f3a552d3904da16ea2a94aa93e8bf44d4b4e5270bf42a969cd3d166942c8daa4e054b4e45450aa914aa99a56072a29465ba98b8924eba8ca21685244792a54a35cb35368a62dad325245c5a94c95364a52a4d2ca4a57c90a531692a9c9ca49454c8a5594faa916595aa739a09670754e9223257a1bcbd548ab750b4a7294a157a3c92211553650a89223cd34454cb16ba5242769295e94958db4f693810b35bb4626553ba8b7a2aa45e9524a58b5d9984d95689d2caea5d272ce958b25eaba5fce4939e41e673691265b99ea91132fecf295ac0525)) (k 8 15 0x80a3e8723e80afd3d0a7a590d47d1950525b1a7629d1f46525506864452546517a9b2c29d41495294f59632ca75060224acb8ca8c9e88ba8e8fa3359232a32028fafd3d9585197f2ba98cf45d294f5199dacc4958a4ea52678c54f52933e328fa2e49517256cf4a622db0a6379162fd6a565475454d9292b5fd7332e6232d1f18b5fa5668d96a317fb31cc95a3f831968fa56b315d59dce1aa093f52c5f8facb2825acbe030b098d055d6592f20d6722d43116cb286a786a2f23))
(br 153
(br 147 (k 8 14 0x10720e60a730526a5fa0b114945f92a82c344d60a4c53992905284b73053b8ba524bcd586892d64959a2b9c152f2fe22b324a5e860abca9284bd8688d27e2225627483b9961af92e5fc4566a30ab435292f64d6e6a9a1b0583ab625f0d415672318288955839078090d4f5294c52544546304b521b0745860dcd6660d594f6570b15750d5b2751f60a5e2feb0a932b1615397f4326b1f889119285fc355b9491f18253afe0adb) (k 8 18 0x5745d6baa92d497abb450b92a65613b2b55d79a3847d53690db8fd16024051f516a20c59597e83d745493a30aba42d16930509154a5664949575453242d28ba9545346eaa694324d32a98096b3d153a4953a78af5967a6748bafea7d265629f2b4ee2633aa4cac95c4d9e22e6aaa781105a99aa97d24bd47e033912252656a392b9ccd44e4a353d4dba8852d4a95f9396da2655e7b3112f5268a9c96a217832d513aeca4c08974e8913c9932756957c9e57ca79492e4c94a6561b65ca7a6aa932b3266236e869dae943545054293526a62a52a890b2b524a6a6aa4c7d316097957d694a444e7694a5cb92622e529aea156a44cbf36d2f5d535594bbaa6b2d34b19aab296b3d0b59ea6b8714347f06bad7c57535899495355357d4f29ea195c1673110a932451d52cfa898a608af11a2ccf66aa4e7325))
(br 156
(br 141 (br 130 (k 7 15 0xce6aa2ca916657a22990af32d6691c5c488a4aaca322e2645124692b3167112bd3a2cc35aacb75084293b492554a5054f45cb38fa5995e9954c048b93245d4f504b3942db0cb28cab2bd3a54d76029349428c8badcd55095b584ad88bd955b95a850a53ca9cac4e922b3a48b35795d45d4f44e22cf) (br 146 (k 1 1 0xdb) (br 128 (k 8 14 0x12a9d754a92a6af8cfa795368ad6a0dd4b5a828525e3c90aa7b0eb5e94a08a32cc792caeed522e97a82bd9b650517674d1658a12bcd1c09418f9534be934528245d41156b516aa922f49a2d9435519119a4b3ab297a88a56ea4c4b31ad7e5dd652fccea92b2acccb1236aa8ece2d45a996b2df4b2da4356cb41898a91d4bd6dd743452b2d7175755e07568b555d6586a94a915e8d2a54651534beea184754eb4aa5514d5a48ba9ab4b0d16ab0b7d8888ba44a9576ca1655995683abca1156bd312d1c456b3d) (k 7 15 0x89a96c393ba0c642ccb76a9565aaca44d311ad4360e9652d87678a1e5c689ad83292cf29aa98b24896ab2a4e333d1925259f5b29eaeabf512320d74e96b199ed1ca3a5ea6acab4abe60d435e45ae846b134cf275652ce659b6a4cf632594d54bcd15066a24d655151398c7c9a96d1274f33d5fae96552e7b29)))) (k 7 17 0xb5aa28fc451722283aacbf4f45fc6525080c4566ada7b0522255a8292aa253a7aa32028f91944686cb051cae0267d4c2fe3e67a5292a0b3b23267a7a4ad07889114f5474ea3e94b6c5f957576b61976b5753f9e89ea0a51c060e989018b9018c851a771941d0567a5323))
(br 141
(br 136 (k 7 13 0x119526c73d0999ecacc9095acd439ed1c414d595a6255c044c4753254a4acc9b28a6cad479aca50b13a3c84ed744ececb91e53252c9749ed622c99a795d22d0b5128e959aea89795a589464599af292870b33eba4a4b952d27575519a880c65891e4b90d79494335d318c972a5d745cd467ab50d74d56aa7a2e4d51782844cacc935c6ba8e48c2ebac1) (br 140 (br 96 (k 6 12 0x3e95e5ad1c5ad6c494975196a59c2c9d47c11a9394b061969344eb63168e264b548a3f2b16a8598160cc0d96565163e591465a8cb2f65285a3ed713a5163ec9) (br 90 (k 7 12 0x4f5614a5314d4688f34528e6ba0297091a68dba28b296e934ed1fa598436e3e85894a7f4562a0292a1417f45599b72713a25ec642a4e215ae80dd426d8a94a1625285d8cb28852de532b405474994735d01ab92f2029b132b336d5e4057b5d) (br 78 (br 180 (k 4 8 0x91a38cf56d29959ae80d744f68ad1) (k 8 20 0x345412448298a9a84924c51e9a809ae353526bae264a1680a0a852027118a4f68a9aa0a99308499f49932caf344f2132b32acaf48d7418a850d4712039d19280a66ba0e35d67523bd0d1a5893132cb2bebbb11a2524cb2bc404c9a68e24c984459a2196c44c996579a279aee94a09a25244918a82a649494d41602858f285aee340d7a09175d3459d388794d451ebb0544d32505053450a6ae04a0a9e68857883b19ae64cf4c533c9ec06bb75)) (k 7 15 0x2028fa1649a2c62c94990c4d15a418a80a94c94c8de459a29108535516a0891929a25515e5054f4954a649a214b1f4c4c525462d748f98b4f494d14298464a525e98a688d12f492b15226d13248891929a279)))) (k 8 20 0x1695e4c925cb292f48eeaa914b95a7e93d14a196932454b2c5498a64d9549958a32fe475d28e8084acfa59aeabca4e50c042f96e9dc7d5247ea21462ccb4d9e5653e5f0112fa78a9a0c7e8a47d8305172624d5a482c8f2d7326a241549224a0aba2a8652f4922c8da246a5dad4f57693512a3693244e9327980949584b2a5ea499301a294122e4ca8a64aa29d22ecf1895256b68a825069e2cf05b489915495586ba2668b015487b5742bca157712991e5455a56b3d091526a2a28cf5498335132348f2648a49935d4e86294a3cd16d2292aea76a229e5f9494a88ba16cb5d0a4e8c854cd155233210b99aea653d6256913242aa56b3118a59517614654af2152a216cb5d5497d314a51a34d15d4595da0a2e68a14504d1a688b9bcd142aa68a52d130e22eac2c6cf5455aca41476793f49d4467d0552628bca825cb158325)))
(br 133 (k 7 13 0xa332d2f27e28e8eaaa562cd835cd23a285f99691ae659d76930d0d1506a25768a548bd5acf4958ea648a32fcd52d52f80cc454aa2a296a60ca460aa2a2aaa2cee7252d6ae897a95322b3474bd4d92895ae6a99675d3453a4c5492635d26495d34b9afb256092b1cc635ccab12280acd6b11) (br 145 (k 6 14 0x152b0cf5454353132464983290c164c6415d3c95d4660a43b2c8322d3a60cd525f515189d5588ca1a829569d4289aa0a52b2cb3156a35496b01) (k 8 19 0x1ac88a54a0d2d3d2fc305512d58a9ea02732225b983630bf4f60e82a32344b588a4a8315b51e961565b94eba941b49069d4eca5aa4c1b1945122a9304e65149d2a454d8c8f952c19588fc4488cc4a3a571949414f4ba283589ad2cf297a9c832dd3a54c053ba984be029498b0d0d186af29ea831f494297014ae8a4ad831912f496a25758311a1b2c45932a08cf4f64a24aa08fac513aa2953014a449485434ea4653d488bf264752f602a765a8ca8a8a5498221a8c89ac054788a7449623511aa29acb28cd582a4aa90952fe228ca4ab5030b2e3286925576224eaa28fb065620c7521a92a22304b55a6332b9dacc3058a679538fa2e544b545c4aea25ab3ca1c7e224164a5455d9484aed660d43aea2e9d28e8fb074509945d8a8fb061a4950719eb512b51d8a8fb0632db))))))))
(br 138
(br 87
(br 90 (k 8 17 0x22e5e9161018daf546bf1332e68fc6e7aac93bb388b26c43dbd2713745d359ca8e2649348907331172de94d1cea13275488712549141c6c0f6d145e364be67013157e4faccab2dc929820e9314a4b21a4c15e9a24645917a4a9a33114e3be2424c9b25582428bf33d32972ef1b9c9691369917e4d94ead9339ba3f39b893d26eadce5431324290e4592a49afc51a9ec61264a936c123f1b1362ca143b936a3a3868a6d1f0bd1d49d2e546a71324290e4d92a53afcce2141d47f59aaa194b12549ba1a3ec123f110755f99e4da65222142448fa4e999fc93598932cc7f4db053edb) (k 8 18 0x12224a9ba6b333a98ab3075575334c525315668b9531b2aca5a860992ce1428c7f21cea4893eb3a5571031468489d5324ad756651cb327d5227c5052d8ca44489523fb261a0a19d4654c9169f2af6323254a53474e448a72d8a9e6a1663713e648ea5b21a4a93e21a8631966918bb2c4ce725193328d224f8a194c9117e24537331cca344851ce4998e651a24c20e68909144873333591928c47a664d99c2357e598994da44235664d9169f49893126598ee5b262aea6a4c6e61dc37ad8abafc3dace6e5753f4d6864e5358fccd19286ae8de45932266329124a4c8ee4499647a8cea24a37a2e99acc49e4a0b3258ca1acb0a0a4a53a9917599262ce671f3fb6cb7))
(br 90
(br 109 (br 81 (k 7 14 0x9dc1ca74dc8c85f41cf226e8cacd4341d825c99e7514e4bc7b59d8c2c8752747f5997267ce4838b64290726c8cacc538de1d4a943d0d7a5c88cacc9b50d8a8310a254b987629b14ee182774ed1125c6296d6641a7c5c5358c8cf83a7a0ae458cf11c653d26e5a13a4dcb47e0ea3e98a3fae4794e62241c62c649b4295728e2bced2f24ab8a6a9eccceed7) (br 141 (k 7 13 0x50ca3c7c8f96f42d3324ccf126489d6c622f4347d31127679c83aa0c7722c9322668a5e8ebf2868f9221fd0620ee2b1aac8fa321fd11306c659e7225c7fa3acc464aea7f294e52e25c95588b125c7f549294e53a2747b5985ec1c62a5e8ca1556d7) (br 147 (k 6 13 0xb319e539060a6a72ac9f20c97a187b1fcc1598c199d544fd07aae3429cb392a2250cbf60a0f630a8d0d1f2ce4a56d4347d8347) (k 8 20 0x11123ec123eaea6b071714d6a250d0b5cd53132a9a731324c94ab29c9cd8254d4344e5a54c7324d1345849aa66bb0507266965cd532cca3aa713d59514b410e86b9aa6d5a264993939b0449a86a9d2f3e54c932cc97aa713126556a74bc38539af4354c93306a984d90e86498c117e9959d5ef62a644d5550eaec141c83c46de41ca985fd6d5324ccf9ba869e92945e0e54e2757b1a5c5992e4950a14c938388ca5c5341cd70932454b35cfe9b60867a5d321271358c6335ca706326e868992697339571af2f14c67264851af07398838be3ea7c972869b35ccf20ea745cfcac97294a722868fa6e9eb5d8d5c563245398893908b25e72b1923113d87f33c44516bf4c867116772733745c5fa874711633b5c5849b2fc2994939ac9432fd134c889a4abf26c72265394dee297166445256b957898ab8f9fd8333)))) (br 107 (k 7 12 0x9da8c4d8b154c6d23031c6d3691a2655af427655ccd23141898d54467a97c6e6ab301fd395e9529b2ac1fe6ab38d8a144547670918e699af48b8d848d0246d0e58956a95193e1623faa49f2f48b8989ea5e8990ed5226c11026790e4fa8d673f03fa0c9e97f3350c26c91274959e97eb38da4717) (br 91 (k 5 8 0x2665199e9fc4c89a2e9b0bd2a5015fa262f5371b202aa906ab) (k 8 20 0x8d90a4bb4451e36950834a92e5eafc25493344a95fc2c07694af4a93444bc5d6719e3617a9690eb14591b9188b25e169b02386e93458c14b849a2c9785a7c0f294c2d230f3133a9394049f4984998a67c4c1d57a6295267c6e6a2a67ea317e9c9475549f14b49d164d8fed14fe16a711e46d239aa1641d1168aac2f49d86643d1e36918a9a5e54d1796a22993549f2f66612f1b22e3e21d270dc4f22ca31788d96c3caf48dc447222ca310e4c8df1b2191b49c4f1368b0ee1ba8c9a09b074ea39c6c4f0992f636971368da8d232b91b3461621697202a3c6ca323717628a392943a2e51d172dc6c4f0ae46d324fa166aa5d264cc7f49c48a029c84d67a990f6a91cd7e4387f4a8b2a3f4789c6c298fe29cb61d4834054288a8d9eb3))))
(br 109
(br 153 (k 8 15 0xea9c8ca9728e166c94e4914ba6c26d2f1324a222a355c88e5d2722255e529ca5e6e4d8972ac9b22eb626c9f899dc3b91249961056772252e1ac630de4b892489cc9ba86434d849ac4a92e4ce1dc9b2f51625d434948b8d955435612249b21a929dd46d70b9a7c8b28e622237313f61495662e6d74d850449aa84998916b0a4ad78690d2ae92b5eb61413bd5ca0aab2d2f539899fc27d1bb99261ccb9a4a7f59c7c0ea35a7c9b24c89126b12aca9398911846b2c4a9224932acb6112359269f2549b1268f936b12aca9458d78d83a98a812af3711217c891ad321b92645a7c9b0ee96926b12a52ebf) (br 81 (k 7 13 0x26f4726ed72443b9262cd2e3fa6428683d2c839af5f1bcabaea2c9889b8fe7726d322bed745dac46d2983a6e6b87d19c8f27c4c6967f1bd963b8d724d6f9d83ecc54396d0451c4ca4c579d849d4d6b35c24ea7639b93b97957a194758e1651c9320e4d9969bd4d439f83ace444b24d78d95551e4f25) (br 147 (k 5 10 0x64a7cbf25d4728e648feb3045a4a9f2ceaa2cd2e2cefea3d0c5987328eb3ab8ff63) (br 141 (k 6 9 0x3f87f445124eb2422e7f598b95f9d4549965c8a0a5c8745c955988bacd3ad71395897a4e89959a2e91) (br 165 (k 5 10 0x10745c5f996d188b96d45246863991fa9ac68b17339aa63192697) (k 8 20 0x25a94a32989f56b2beb98abd1d5f89ad644ec627ea72502ae0f5b49936599bc4f9569945c4ca2e24d43a290b44cfe1fcb58b64d686a990c217255ac372d875244fa51d5b1fd0b4cc4c27d7e448ee9345c27c9b2ae2624c6b90d67ab2729895b42c931fc37928de3e8b323c894ca2e73ab957089e0d4756d0bab926a29133f85495659927571bc949fa86499bc8890a4983b8cab323eae990d759956549f517bd848d5caba6454d4341eaf4145ede44ca0a2f7b0de8ba4545049a7cab2c25face4a1dd3b4dd2f4b535a0937b5a2f57b1a5c2b75344f0e37abe2868f55810e262ba16a98e649d5cabd152e8b))))))
(br 95 (k 7 14 0x519631b44c51922cb09b9da3e4991f4584c916a31546549d969f2764d8d7179465229c993538d84f9933156d1f19285cdc4e63f35998919dc4d9384ec8b46cea5b06b22d1b4c9027713598a4b1142d46b309f29e6aa910a499564ec4fa4d2d3154622ca359a4e464c935e461332da2c459228524c4893e49a8d2785853a8d5749d970d09b22c732b698c6d2759a4646d9717) (br 91 (k 5 8 0x7927c9b92d91a8c598f67f1468b52c52d1624c7751c4c59a46a5a26445471b) (br 89 (k 8 17 0x15c8ca3c2c41314858a71fd3f9b83e19ae62d93f1fd9f59e4651c89d9ede1bc3e8de8723c919dc7faba8c4dc5b519cc918de324912462b2667e8b14342d23518fe45c9c59d179c92264c6c0572365936ad91622c5ec2d2e0bd4b4934da7685ac4ac9ac951415c56186a868fa6b2f2c3132d6ab92a899fc4aa268b99826e769accd1309b9991677226918aecb267115184ed112bcfc4127f33684c5a3e99a633545e36d7) (k 8 15 0x24d2d13386cd49510754899ac57a51c6c9f08b4f824d12b08ef0d126a94d5471309f2f5163d89f2c536b3c2c2f491a96434fe8b04141d7a4c4d78bc6ca3c9d62123339fc4b116d732422dae649271b49d520c658a64931bc20e8bd4c8d4469652f0e37a2ca1c9d3e12a990ce85a6ea19bc41e9637a2ca58de918c5a08fa929330d0ce1dd9211a7d6b93ea90ea2e92a9189f434a9378fa0de3ca7d33350aed2c6f48d164e4913e88723c7f4dc4790e3fa366f05620c8e4a106d6bd51b2c4ce1628648d2c50e965b48c107a9a234b1cca9ad639dce7e2f6467f0993252a45899325521d5393257aa30533f8e6a1ac60cd3751a472765a9c0ad0729d7a1079fce4c954837932a34f8a92f53593a36ab)))))))
(k 8 15 0x8bcac5be56b704ad74854d4b595ca45689aab47532e53311965ba746b93545e564ad1796a62c515d4b5ae12a42d74bd64c2c55c9c9dd276d96e6b9971f0b14451f42d662c50b22d1f5e86bcac19932cf94f97a26b32528fa16bd6596e42cc523e4498a94cd42d4b32c6528f85ba4eb362cad7e22d2f5047d15a930da9a8b56ba5616b5d4b45ad168eb10b1a987f59a864487741c8749c7c28c992d51f488772fe562d4a096a4ca8ccb2fdaec504bab4d7948c998a5e574b596c2db719256282db569926b86b95b5d2ba958d732e6a32d7b4758ab6147a4a6a95afc4a6566bb6d8a10a49b6c65af617250cb599529f8b38ba565796e55dae36ca90371356ba0a2215341a2cac2db6951551a0cd49ac963e14655b6cb30db959226bc949aa2317628af47c4ad1349a3e62afc64ade6705)))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, true), (102, false), (105, false), (129, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, true), (129, false), (102, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, true), (129, false), (102, false), (132, false), (126, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1.main
