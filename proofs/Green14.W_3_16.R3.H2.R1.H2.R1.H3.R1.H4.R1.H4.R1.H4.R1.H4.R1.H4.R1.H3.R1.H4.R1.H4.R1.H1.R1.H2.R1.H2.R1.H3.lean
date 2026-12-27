import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H3` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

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
    (hsym : ∀ z : ℕ, 114 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 114 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 114 238 f := by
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
  have hn : ¬ Goal 114 238 f := by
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
    ClosedState 114 238 (0xc020020000000000000000000000000000, 0x4402107c8000000000000000000000000000) ∧
    ClosedState 114 238 (0x200024000000000000000000000000000, 0x105f07d0000000000000000000000000000) ∧
    ClosedState 114 238 (0x200021000000000000000000000000000, 0x5f07d4000000000000000000000000000) ∧
    ClosedState 114 238 (0x200020000000000000000000000000000, 0x15f07d5400000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 127
(br 86
(br 94 (k 6 11 0x8524529224a90bb449524a5692a5825154ae10a318582548f2c9314d1354968c54b642354a6a5e6f52d6aa6a5198a52595295349555582d9) (br 108 (k 7 14 0x1214a4649a6404a75f853afc9b2bcb52ecc536d344f9ae578b1538d1334f62ad4734cbb19a58976a72bc8635ca33f08094ebf3169a2c67249d2d6aa5c5fd5bb0aba2d33556eb284961246aa10ed5264c99c83169b2f53d3f4e6423565a890d52ad766996229d9268897a730150c53e457f31071709626494e4a5214b5394aa02c1) (k 8 19 0xe156462d3424a4ab05c2589a2628b13852166d94564a94d59a2ecc1708e14852962909385ab2d14a588a5265356685052d92b3490afc38af24aa424eb045a50955d834d70820582ad906e162858a7280b34bba4ed313296952b56aa4c0de3292e4a4a94694ac127483286cf34cbb7096a1263a90e40843a24c197b84db30c70a94991c29ccd59a4f824eb624d064fb858a182711830120da2af1aa306ce3545e4852745d2924e8b88727cafb385c4395e2f53c8fad870982649aa71bf85a99b2f25b393550614a9cb3469a9ac92d49490a5296ac113936d9a5ab5602a1)))
(br 106
(br 150 (k 8 15 0x34aa3966bcce467adaa0d44bd060aa5432872734d63312625999e519312d4bd314cf548b150ccf4fd316982f67ebf99eb1668548da5da9c955fd1227e9eb34b5509314fc67d1d2f60c6451d414d463b88989a6b12457160cea4c4dd4394755d3f2eb3367c245e94a5397e62836a94a92f49714f3f10a54cc5764658359d7514e92afc28e32b8a8254cbd822c4bb2f59ae114e508f6384bd9f84aac4b52858215250e44bf29d6d56662d9) (br 108 (k 8 16 0x3055b57d4d51c4669a29ed33514d4d6333f2333d2ee5ad39a3aae51d5756e869f8b11ac8714ebf36e2f311b64f85097a5d9624fc5d7ec38c32fd873394d3053fb385aeeeb3afcee17ea5cc42556b336bf3f17e9ea97691435fab2a5a7b4d53cac4d59753aef331425e96217a5ad4458c25633054e2c5b612aa72f4b52a586699772716a30cd39f853b0e8b16250dd53f34e6227c5a9525da2c61cfc7934d124c501465554e5832f) (br 94 (k 5 9 0x2324648998a4ac10b1464d1406a2406eab510a224cf2d63270982a912b4d459cf63292a02cd) (br 80 (k 6 12 0x45c52c669a688c92646495365184893135198a82c107120d8129e32549a280982b527ab0a7e99a567092b45e824666acd162648a530d57609224b946549174d464d5d9a14eb35356b39) (br 73 (k 7 14 0x2d56d2db390b528e869fc94a5cc469967272972f16a98866d1d3f9287121cb3938a6ae2c14065f73296a794393a5e49d2fb9eac9a8b393a5e27f2524f314f493aeb354652fb9e7493a5e27f254f53152d274beaf8f24e989355053f9294d97e044ad274952f608bc83d25e9ac1519a6286aca8ea0c953549d3d4bd9b65) (br 171 (k 8 20 0xdb545695668228e7f2518192ce53d12e9c92251952849a7310d734ce29c9064aab7191466d92e3056d464955f9a7271466b90e5fcbc0e3358c8a94e45a9825fc66622ec9734ca32fcdb938b32fca397a146992a6797e18cb336d2e27aadc648ccc451953274bd0a231019a8db28cd32fe4e2d4bf3066228cb39785f96667b045f946b5146cd146d33b8c45f83fad4bf31546306a5a72a32cccf6089aa129fa87254f5194bd27668a36982566b190c12fe3331176699b65fc9c5997e51cbd0a3f0b34b87f384c521d4628d522d243a8ccf2fc9aacd9a23c8d33cbf255a6273192333118a609b625d76698955fc9cb2ab2a69c32f42934598b36693150d4b4fc51ce5194bd82698a1a7eada7b194c45dc9d2f4296c4790e2cd2e6b8a32c4b52557e4fd3d4c59e2d6a32a4956993550d394fd3d4c45499b194bd0a69) (k 4 6 0x9aa62a6c244be3298b04cd)))))))
(br 96
(br 104 (k 6 13 0x4653112f52e62aaa02a8a42bd2642b66eaf66280ac2aaaa3714e451e5e9cca4908a5578992954341) (br 160 (k 7 14 0x62aaaab30c6295edb1174790245dae5d922a5057ecb250d55252aaa2458a8c9a6b10b12a54392a42978a1c95174650948533a494257a64629214bd3113f90ad284d2499aaf812424c6af653b92550d8115352e428ba3298d5d261475be9294a9545292bfb15259687755ca5a66a1a5ca74c55ee1092852c9581465214ce92485334aecacd3ba125955752542c9) (br 166 (k 8 17 0x12a52a848489d2caa5254a76057342842afc51dbd431a692097468d23db12a32aca74987726c3ba247124e4ba549392e3b92ac52ca62a52a5578a3254a384f34ca3939768f1365db5c51a9d7ae113a53826ab62f8bb35ce28d4284f174db5e85546b2fe4eab92eaf324709324657a49d534e5752ed92a7274a14a897a964f29c5e93264a544d95652d39578991652edb2fd6a17e9092eab36d8ad91b690a962aa42a4a51af44e65e94a944964284a8a6ca342cc9735d1a7fb688d6458359d4baf92f45d6728c9752e8626539a89a70113993a5613d399793913ece29e9612eb32d4bd1324251aaf6d8d612e8d1ec9ccbd46dd) (br 148 (k 7 20 0x1ba850dd6c95e5194296ad4589463d992a5314adaaa2aa6ead2adc9ca735cc54669629d494b68f2f14a6e98b9d296b088ccbeaa3756d4069f931496dacec1a422e6add255517653ab74797e2499a961af4b59e5f7f28ea59928086c992b514970b16c37528ea58baa43495554752e5f6b0dda4aaa4fea25d509a3c940e222ad4dd555b23765b39) (br 112 (br 151 (k 8 16 0x5a4c931a234dd62813262da54b8dca8bfa4ea1da4b4e9599b289fa546eb1485ba96729727146d729c9fd5e8b490b8a9d6514ab4afd43a4d540a56d545316dfa15a53f14e6bcce932d0c0af2a2e8595596923c8a2d25794c92d515521dd452f59325189aba5a5a55356e9255c54a5b495558b4ad5356e7e2ca85614c52af45a5c8462581aa98abcb0abaada294c5b49432b749b2ac22deadd253f908d0d253f96c64a184494ebd2be8a2f64a3728caf48d3750a6346114e9d2c54b31) (k 7 16 0xcd5d67e95931a1c9519292a5aaf270b2a8ab0aa3254652d9fa9225ca74653fa1a9695a67532a2214bd0bbba9b7495464e2ae5ec968a292cd515755467e0bd216eaa8c966250e662d3491c4dd17e51d0c685634fe9298aa254c965a55d434c53f2af2d8cd1c52686a8a8a36cbf98a7e5257f374a796a5616229d9a519b65f8d244d24a89e45c75a5291abea64a8afaa93264b17)) (k 8 16 0x4b44ad54bb14351e4b0131480d246dcc5190d39ca3225aa914a5ae25398089cd7ccf19a4696aab849214658a0e2b5594956c880a7317145ba364c526295a335f18aab33efab11ba6698a990519a6d2596925492154532d0b2a1af2f28cdb487122ed2734ee248498a5aa4895214b58cb2e5271293931b89a72f131539a65595f436c842d2489554d32a52524e54c84a4c659a085b2cc4b2c05716eaf44068abeaea9294963d73174a4a629ca12a52937d28ba10939a6b15dd53b8e5433509a2b0aba96b893b9214653125f49b289d62466d947d234dd1542665e8ba56b0a3284a629ca948ba5690a128ca7295509212e640a8f2546498a4292c0492a02dd5e829e7229e62b532a8ca42b2a55b2c9))))))
(br 146
(br 100 (k 5 8 0x274a534d1ecd1b64bd461a651b369214951b34d3b29dc2a5736697d5356a991016688f90932bd) (k 8 20 0xd34a5394244c97a11eb8946b126450d63591021e5a5555633584b34669a62ed592a6ae34ccd1e5592a529978d3112acb36860a569af4c527e6eb34bb518bb12957b144a94acd17a6297657a8c7e1aea937421562489525fb3466af457a52c50c542aec92314bf34cbb2f451b34a6374d72f4d32ecc5242acb346299a5da8cba152cd2f42528557b14ce1ba529b6af29cb119abd35c66b3cd30cd42aece214a25ca72ad625eb34db14aa6a62bf35c244cd5e8a54c57ed32ed1e334db35ccf34cf6157424795897ecd04494edd0f4795059a5fabcbb4cb845d870d5d731c32d1415651eaf18970a72aca159a2b254b34995e96b01))
(br 81
(k 8 18 0xcd38531374c2a634327e59a624c5294fd4b6e8cd324a0b16867113f669ae6996a2c5312f4b5a198a19b2f6ea14a497a578cd2d4af97a64525455646ed56e69586eaf5090dd5895e5eb34bf232c532687890c52f4c91eed221c8f29d09325296e92e59dfcb9a56a596698901325ba59d1719a84992dd4c497a1dd495a5a0ee539af3f28e43a95310c9669a6dd97dac29490cfcb3668506d29fb35012c6865a96d27e94a432f2cd8a0c5264a970a12cd6e9936114a28e8097b6b9f966988c96e859dcf0622e965a53f324dd17f31a1d5c14ac52f4d3709ba648ab5d96a84d3452eae5790196a926e9575259339)
(br 151 (br 66 (k 7 15 0x891b4a5284ab2c4bf2bcdb1765796a2bd06d140458a6a1358ca95c2cd0bb30cb51466234ce136912d91b22a4a727dc2dd05ddd4952f4c56c8d9314e14e9ba548dd57898b64dd2bd6a4fc5ed6ca53759a99) (br 61 (k 5 9 0xb2853a4e8f618dd6897ed90ea439c2558ab2fd32cd166d3) (br 56 (k 7 12 0x1212f4e114a449bacd142bb2d4254b54d67e9893528866abdba448dd62b645254137ac49a71924ea1c0458c859a334d335c66aecc970859a4e43abc4494abd688a74f5570e14aa6a2356a6d06d5a8ea9a9445d4992bd6ab28b530e6a132b536cc46693a2a8ea5aa25b2166af3349f1c2d3324db30dba8f) (br 51 (k 6 13 0x5a8278f2b56493a5e92ad9344e10e12f4899f8dbadb343b9b6dd13949db2375522fcd13855e15e9ecfd5b1c264b759a99) (br 46 (k 6 11 0x16c873254a464a94d566385bacd1924a99abb192689bad32626e8cd224dd3a8aa4fd4d334dd9a93f3752ad909ca94dd66935315b299) (br 41 (k 6 11 0x55468993454d4b5294989ba59dd45a92d2d54b61095375b21bad95ad3469a4f390ab6c99a25466934b567d5e49d4735d7699) (k 8 16 0x4526a59992b516aa51c26e8bd28495325b212a5fb656b4d2523493a588b1669ba55cd9688d964ce46197e7089d2bd5b5d4579af3f3759a2f46694ea15d8dd4a5013256a2d44aaaa9a96a62886314a33f0ca3a92a5a98a8926a4056b3118662b75b2990e1344c95296a1b4d11c268cc45ab7458aceea364d1326720dd49d7a64b64254bf6c922b5a684855e5eb34b517a62aec555352d4c59f8c528875254b531512202b5988c3315bad94c8d46e966334dd192b525a5aa96c221d4749e722d69a1e46b8bb2b8de3b8ff3f22c2b96643abd323f0772f5a22fcbb7099255535112b52f495375b22c48718c5f94ee10b54494abd668295a270abc3254a12aaf275126eb34b506d1467e5553531512988c36eb653249))))))) (k 6 13 0x1092d501374c90bf2c4cd262ada52a6e556a25264ad74a4295150d334a49b486ea53466b74a1cfe6a48529aab64a699349)))))))
(br 139
(br 99
(k 7 13 0x13521527285434e49ca5b190db6696a4c5272869f952a0c94589b6c15ec04335425eb24c50c92f63616adb60b74182c396b44494c13264e24a60af464ac5ae08f588ae4cb259a4d49e93158842cd4a966c6c2f5356692a589af2516264b058624ac3335b6d9)
(br 102
(br 95
(k 7 14 0x16b3254749c16956649aa38526324d56c91b264d55ee34569826aa723544c9aabd3671a264a52f4a4b279e28b1952539d19644c9825693149daa49cc592ddc28c56942812fa6d255c2385195e93914b196aa142cb592a4c951d795a5c2a48a4b24a12a6629c8b6a9f31525396c8a3aaad54e63335)
(br 107
(k 6 16 0x14e5a94a5887b1b4a5559766da3ccf1b233c732ee5e99097d2592a32b49892f8092564a325257f4b4ad62682c12a69a858aa6c933ee6969b33909b136d32a57a1922dac69b67c6c4057a9ca5ad5)
(br 103
(k 7 13 0x69ac5353842a4ab5cc54936bd285922c5c25d5694e6329913270a145057171eaead8a0b268a29331496ee24a95d04a19a73119292a5701b18979dca912e49a944d8a55390a61ac5c2c12725944dd5d2659d7f56d422565aad1575766230501b18854b4a12b47f30dc2d5)
(br 75 (k 7 13 0x2c4c5126c10993192d496d643a82a98aebb1525d95a4aa9c9f98214ac123e4a5949fd2495cb636c30c113661b84d94064a24e62a32b14d5419cb6c286321479aa7aa7a87316c93160861a9f317096d9c8a15952da086ca732738602d5) (br 98 (k 0 0 0x0) (br 67 (k 7 16 0x528f651da425ad5589925595a618c35486ae24855ecc4519925692d6a8a98dd6c6aa363d8bd51accdd0d1518a928c93559b6618bb28ca736d122be5f36f0a2ecabbb844a8cad10cdb132bb126abad842cc464d6cda1cc5b3d86728cbb59864a8ca72ccab528a92949b2ecb336dba8f) (br 63 (k 6 15 0x7b0fc59821b64a1648eeab24c7326ca32ece11665093626d2f55b6c3489d6c90a2cd26c31923d932528b30993bb25564d9c21c2d94b586a7) (br 59 (k 7 13 0x2d936494d5b1a36218db39acc2b8c1155608da60d666f938b1499b639a8c608f649d7b18236d8c9b33946ab036e0c4b938b14d927558e6bb049b0450952a346d7a4c8e152889214931d460b8562304bb55941312c111267d2749a8d9262c519a6599576328eaaa869aa73271a6319cdaaa7) (br 55 (k 6 13 0x1736094a498db270da7324e4e632b317a2d8da509669b25edb17a0b6bd58932649aabb2ac286926c8939372f25ec1162609b32546d7a62c69d8c9cc9daa0d99292726e5e50d55505aabd18dc2a7) (br 51 (k 6 12 0x14f46c9b49acc99262609264d942304b35eaac2eb5755946d53844bd36db16a5995656926c3101564d9143195e88c926bda08ab9a8499572f136b1d4d4130d925ad351b2c96a8a90f649af5c2a7) (k 8 19 0x1867316326ce67b0c655861a4e5b1cd262649326c2b1c231936433d8bc619560db850cc2f466619cca33d87c9297a568c9294b105c632c6d536c26db673598861edb30c6730e69353868cd4b9b8519232936195636c9b2ad4630c5b5da3c2b5262f4c1518d536d5b0a393ac624d36c122461837558b67b1864d9766db751e4f052af4c33992728d261147328cf62c8c61ec73215554a8c31823d926ab29c5b127608b16eaec24d8236d36a34795c499aa3d89c98249a3c3046d47b55566d84790aa70994b51b53a4c9b36c47acce61266dacc46d261664d28e33614f6a72d85aa4c5e8d249aac4c9c2648c938526a7518934b485355a65f)))))))))))
(br 108 (br 107 (k 6 13 0x4ca624ead4a725244aa4c114e4e9524c95a1ee361ee4a2373d60af44957aab08f989821ec992b51b17c49b057ab10732ea8f97a369295a2d582c9135565319292b56e361935b5653554e5ee1) (br 112 (k 7 16 0xad5d4d5176618d524ac894ead5f8adac9b65ac93d0d5797cc40b156c951b35663851315f94e4c5aa24da6619eca7aa697a93770992b4a95f8bf4f8ad24c7f325a617cc31435f8f2ac96363539773f1aa978891b53f5d992629b75b0c592827e6a4b502bf59cb16aa5c4b85eac4792fc92aa293a554e29d5a29d3ac1) (k 8 15 0x3748d0d32fe4abd1766995a5e98234d6234d7ed536c2b57e5398229c970ad29d0ebf6a843c94992b4c110ed55888f304bf163bea8e9ab55562b32526453956d53142751e8715a60afd921635fa1db72727ea8ab293a6236c29a8ea18f6bf27c2f57e254ab589b68f929754fd2d2be9c95f2a4a7b7a7f3149e5e27e5993f5be62b1a9c234b142932bf159afa8eb7b2ac0959b6aeea7ac68f8d92d50d3f13fb6906bfa034f12b51d43a8ac696c9c4b51b5f8d643a5e6dcc5aa2557712b4f36d6307b23db69719c559fc5892ab1a9d82c3))) (br 90 (k 6 13 0x324d1374295aa649ba272b69baa568cc4528d52f54e354c54b97f2708f27e021468f29d7a6da6c17b011fccf27dba54a322fcdb6a98a64b0c54480dd5aa46da264a8a344c1274c596a92d7) (br 105 (k 7 19 0x6897f313244b5656aa9c9b0c998b3c2a49d5e9925d8bcac69f24ca35f92d26cae1466aafcc92f8ce324bb378d52c64da8cee2fcc9274fe21496952d528d0e2b4a33254e2a5452b49d3259e2c451a5ea7126bf60b8424d82599920f64990ee114a9ab54c55fc9c12d2f65ec12b42634960c945d90e5f9471b708ad2f5a262992d7) (br 84 (k 6 16 0x1574b5aa5f9865097a64a0268cc42f5676aa026898a891924f9866292d27d576aa94b30c9354952c51edd1862d6529932f25c4994ab10a542a5abf28dc2628bd32602689bac1) (br 81 (k 7 14 0x2f4ab314bf17a50a72c913153d2796a72d525aa4956d71b66494a3552e25e1df07275ac9336c49d576d9024aa5dc23f9015f80cc96e0d2b1ec939387bb1b8501538e136c80a5c70a9d36202db1ec6d9a32d24daec1) (k 8 17 0xd13150b450a57096264c945e992992b4d50d5286aea4ce456a4a6197e6898a24e98a728f17a62a73256e8b10a7dad5194a62b4a32e16acb436cbd244c3988c32fe9e2735f545aea28c32fe4e49d8b5dd631394b64ebb927b1a945f9674f0a54aa5e6db0c5397ad76a893a952524f4535592628db49c790c36da5ccf14a56b5da21aa972ec4b8ce3fb0c2464e98a8aa76e8bf1e442aae49a543490a22ee6c08a7aba5a25526b10c525c9524d629b0b14bd4e4daf45bc854d91e538855fa4e36cbf4ba944b51294992ad14e278ee3f91e25c8f588a75faedc2c10d130cdd17ac947a7292932568c929abd1766191e678a52f5b621519264a5588c94ab847094edd17ad12fd829d))))))))
(br 148
(br 112 (br 96 (k 8 16 0x972fca74ac588975ac7719c8f29d07498933dd4ca58a755d7c93a9ebb9365f88f28d0759ca714ebf55d1c136d75d8fe20495539464b59b684a557812d4ea3a0f8b26d7710252abca3c9d56296a71fc8f14e4d91eab31854a62a723d7735d273dcbc0b6a726c972a4af4a96b51cc9978a72bc972a54712e93589755ad2f90b0c51d0a15ed751e9612aaf30cab41cbf939475ad2541c96c24a3e94a9a82348f6618e52edb28e958b12fcdb25b2f4af02257812783b94e83a144fc9864d9c969932f485522c4bf484db51d2ecf) (br 126 (k 7 14 0x2bc9727e4f9b6578af49cdb8386da5f314fc27c854aa6b4d5fb645195e28db6d7374539ae5192f54c975fb54498e64bc935fb4c5e9621ba851cc6dc9d5e3f8af488a1234b14b9092c73f15f3125d52c312d2bcd934c573745397e639786acbc7f14c8f28d3e2f4ad354d95589761aec569622ce58cfd2f1274754858abd474b9a6cf) (k 8 15 0x485090aa91a955f99220d5b62b64d3186bb056c855e0db90abd0a3c896abd224849112796a62ad5d8bb2bcad548bb15a6d29a429ed316ccbc2fc27e5abb34ca997a8c11eaf5492f35da6ba94b4fd7315e519a69351e120a232aaa649a65dab442b4a29c8735cf6bd15ac56cc942fc96a4ebd698c34bc978eea38c59874753ed6a88b72d0dd96af5760a79f97c6297656952589b4619ec5d8a3a5586976cb542f49fb0c63d5990cbccf5786dac4af2a4126a3a9c9f36d0a54a4ebd15210aa7244a91e57a56962d5186c915ec56c92f33da707))) (br 103 (k 7 14 0x354576c6b5d1d2b4bc51d33256c33d93f56d47b5a0e3f5695d47ed765f3112f6285fcfd7a2a56b58d5b4e5824b92d2f56a25ec1314d158d5e2d497304af5dd63a989aaa49712ec1344d53266695b5c6a8a14b56231db65f8c915eb12fd3d4867e594af958b58c183cb4a11525a8e66392eaee3e8f09) (br 106 (k 8 20 0x2fc64a84163474bd766097e6db64699466d97ebd15b565555353352e5e4b8ab0a7314bf25db251976870d93f50e559f68e1076ca1db72724e304d35654249e9e24ec16355d3f6ca51ca3cbe5aa525a9f893a6aa9a56a5a8f635d44b88f59a0f5112f8395483cb45454f4aa5f3f28ea7a9636ea251cbf9fcc5b241c7f25c5092264b6c2fa4a4492280afd6a12a2d97b510bd5052b3f24f2d5d8db254bb0a69674f58d1949db6970ce7f12aa760b0c6d9466994730cd35f8ab127531825fb0cdbb2843d4cbf24eab27ec326698a6adb162608b198b5220ac2c88c32eee62ba5dc1f1f476c85a8a7dad766093f5fd1cc3acf5328e9aa4edb0db2fe8e9fb0e5b091fa30d526095330cac96293cbc49d82db968c31865f9625e94ec114e55bf49795696a8d26d7) (br 97 (k 7 16 0x28e95a5ca4a8f272934b24a26425cc758933074a8579424ca5582284b13050a1274bb05075ab64495076c87ea9f4b15f2721582bd0974952f13e5097b076c95ac518e57a42284a4a645115ebd20582182972bd62dd15e9787f6083095ec15ec0415ea52b4bd608c56cb4463922548a76092f4941b4912a52a929ba62892a3cd75ac1c5ab05b2095374672d57583a4a60b6501a48a9244c12d526c9) (k 8 16 0x2124ac6f63dae98a5c4f25a102b525ea5a4949b2c9ca4acb4b24e254ad578a3a5f2716a92c25315f8ad2fcb12bd094c58ed92ca97849e0eb497e59982fd848c1528c1425aec512557a4231c9796249abd82424872958add06ba6c424d74c52ea5bf58301093c1d2f2b65a49cd7609b24e498cbd5ed10a9849256096a6e8c13769220e3f94e60ad453ab4dd20e9c8c760c9c9112a51cdb8394b929830915224ead2a5252d45ab165e4bd25314ad55b5db217693c1c848fa4d9226cce52f30484982a514b3150b244896a608a92d4ab6b94a2972f51e4e18e43a0f3102b5b26ecbca7bf55e4397f270932bd82809626299268b5db6bd)))))
(br 151
(br 112
(br 87
(br 109 (k 7 14 0x57436dcd8b4cd532e6d59454c54d506f2a594d2dab0d2eca16c8ba98d14b6b757155516ce28aa6d9d97145606cf87b9b1659e56536b6a99736ac9895da6a83793576556d53ab9dc264ad6797e224a55e81d97e90d2c35a1582d71594b54dada6727) (br 82 (k 7 16 0x17654b5d870810ccee1fd9cadd5c37153070bd55cef270ad92ececd8a0d9f065584092cabc7b46a98bba978395916870cd268794670a10d2b54c8b4395c1e4995650a566ba13aab66856d33d9d9cb3e6da34fc8b39952cf1a2629824c9415353311660d0c83aef3f4ad5629b5b4cd2bcd81df66cdd9da34fc6612459267066f14656a0e9f) (br 172 (k 7 14 0xc354c9f2ac54dba67a0e98a1c67a632114db3aae51557574a2cfd35a996755e568da97792e630c9fa5a879720e375314394b9095333ca9c1d31376f38d24e668d1116cf27c96334cf34556cdaa75b19e59d2b4fd9a2b5b301) (br 154 (k 6 12 0x1492d2a0a62605315cd578c8bfa4b3466a4e54cab27f36c2945a1a029d15a54ef2a48adb4b0223cad66aa428557a4ad241d3f55e8298bf4a6a7e2b662d91019f99e6ea4f2d) (br 64 (k 8 20 0xaaa9b214952d133b698ab2d244e92a62c6501165a4a5aa6a32c294992a03c729221d7155eaa92b0bbd2425969280ea421ccf65d4e52e0e1bdaf9f2f268475494c559692b08c58ca0395292ab9539fa978b2962ad9bc7ddc96aaa99a9a21cee45c9c4654db2a4b31055d6e7e8d855d25614652d99921a6a9661b3635d0727c5730ea7d715741d65a48afb1eab30e7ea58fd575794669a4852d40549e39a15c54dde92152501d494b5273e5354bca93f52f165254dbb94d1dc8b938c1334fd49663c517756d65a4af25352db492d5355d8ca03b3) (k 5 10 0x296b4a33852ce6055d3f4abb2ab6c1d0c66986689ae6cc0493a7f2d))))))
(br 96 (k 8 15 0x26c5197661d1c16e8e34cabbbb66570a18ceab18c7b45c9c5d99a42a4e64d334d85197c0f49c9b3d8950c62da6c31a565f09e4b4c72737864b1f931b34b11e3390c4290254aeca39925b61a9c368ab34ca311ea38b6c3186db5e8b2a92a7428c98862db0db30724e3254711e4f4cc47a2d561bc3749c9b24e4da3d7626c6dd575ce4e95a3d4608b93936a73d8a312db67708510245aac9b6cd27156631366f1b296b0d4e215733660e7f04f4d8ee428b1294a749cf60ee6f4191e45826f1e4f13663136774ac8b5d8939dd2d51829d4b37e3ca49b2968cf6b325860ee96a8cc36db5c42acebb8856ba4e294ad6d8bb33452aa4852aea38af7749d56bf0529529b0a94da2c4daac52aaea73b8b6a8b491b7210a5b2a9b310a5a4e05731b6a3d5d0a119b6d1ca3e7db314eb5b5cc36065acf) (br 108 (k 8 19 0xab60527292a685870f4dacb5e29b59d08d7c9b3ec58a72fc8f534db93a24a4a02ac94755d271dc8735c20516ba9a6bf1762715a5897e558d443292929445d9565897e9b7723296ab22fcc9604c0abb9556527a69335645f9874dbb9ec192a723c8b1ae6498aab36c9f448a736cd727ccd34cf75b28eb38558de5f19a7b538a723d361472fa9f3e19c8f2ecd30bb558f6bfbb8c585b3d8bea75dd47618324da2faac7b6bcfc50d1e4c95a30cbf27c9fa87b51865fe54ea2966f174bad1da5428fd264a3acb4919a2a57b6d404ad9a879694650db569750f57ac992853a4e43a36c31869f20253a4abf6acc4116a75e9b66b942548649aaa74f96229d9a2a6a72c4a90e6d58862da74b2886a38b73f6198b07) (br 105 (k 6 12 0x131678dea735c5094e9f12d29d574388f356ee6ba4ebf142ad08749e5aaba924b43f4f942bb3244591e20e874d9764ad3f22c5718c7b6b8a35f852a6a64a1d3ebd) (br 102 (k 8 17 0x7316d5328c9b2ac7925613a3ca5a56a6db6086671fca355895a1c6f5d83388f471435cd479f9b6a9c1d86146558f67793a3c354fd5d8f61e56241c95cc53f27ea995c399764e8ce479aa632ac989ec51e7e98a0ec35e95a0a5a3af55d050a8e732447f9f93ac32b52a2f4c92b450a5ac354a9c968f20abb4cb51b52975bb91b4ae62096b3a8e39e2c55ddcc39fafc4ea362364eac4c52fc4da66ab3b8dd1e4d29bb9d0f3815cc329bb494284399c794fc9d46d422b51b3565acf) (br 93 (br 150 (k 6 11 0xa755cd71ae43969a2a8eaca4e891b428f5949d135b13356cad266ada1c6f6b8875f93e354ad62a9421cacd1d3e3554e61a4edd) (k 7 20 0x2ac6ea3c6bbf49394e3f5210d795adb3f5d4a7524ee484fd1196d6bd2b1f9454d45d1aaa5d58a4d155d3f5754873a484fdc7853a246ba970228e40ebcb0e0d6d12349b9a14a4a7e6196c0ee458ad976b87723eee93823cee9b49c7f438ae11b5d53f3bb5ca73192b2dd5ca48ad23d525152228d3a376ea0f2549164093ab5a3d1b28cad90843a364fa2443a95fabd0d11cc4b15cab47aae939865397ea1)) (k 6 15 0x23699a1d7e17e85256f25595acf374d5344bd1492f4a19fa5ac30a9152ab6b91e1eca55393e12b494b483a62bd09553a84ab20e80a62a926586569a2679629d1a26e94e6a9ae35c7327d7ea3)))))))
(br 106 (br 107 (k 6 12 0xc13f55d3340c6bb4393121556304bf6dd5c19280cfc3716c671e59a29cb119c4ca9aa360a4c19aa92d4b18c8b2a7abacc5715a45496341609a22d602bd0b56896260a4f2d) (k 8 18 0x25a245479fa0ed920e6eaec4668eb50686b2a1584b150450af2286b264e06325b52d9c8b32d2ad8c39fa0f5920f196c939608fd5b543808b697f19304d9406eecd096a7a58c64c14e4b6aeea1c059aa530e48a8e83837956a728cbf14e5fa4716067a0ecd39a9c5f1835cc672fe9c4f99f872cb47cf8d324a69afc5597669a0e5fb36ee286bb13e95b4c14e5fd5d875de36339a6cd43841da660a844797e4388721717571696698365528a394d52da751d82a70a93042db6565a399d771655ce7e51d7333d824fccf27e870721c57d3f5ac9fad78753aef1b61cc4559226d9862638f266b359c96a44ab25aa50c1a5a5ac35392d364d3059acf5b50da645a5aa7438a6c648cac46cb24c1345318395b52cd98873195b55d3551d4dc195649b26529865d4c1a5a66b319268a03a322d1f27)) (br 100 (k 7 18 0x13abadb4754d5368cb3491294489464594b590a351d354dd14c30992b4bd2ad9a5a9a2d71fc9f2fc28654a9582ac90e698a511baca6c39eccb28c1a4ae79f142a48d226cbf2cd7b8b15a60e0454a323389d9a9a77709b10c7f16cbd28532698d350d8221ca156d14398b65e9420b650a6cab2fc936089b2f60f6d668c4aa44d97e558733045b49b34b5345aecf) (br 97 (k 7 12 0x2f419d828ca03414d4809a290d145896a90a024ad826e9a33119a7e8fe429a24653948457b45525ad648096ad715e5f8671cc4316cbfa382b1cc9f8397f51d5f93901224a52b521464d12c4c52d5aedb) (br 94 (k 7 14 0x5644dab255ddc4d8e75718290d1455eb252acea28733355b2be8cd2e62344dd634589b27e9ba68d6d3393abc5acdd4dc1c5788c9a29b6698a2629b345197e87eabc8d4d6022327ea02af498d140556d71017e9b2bf0cd604a92d52135d62262a92c42c531485327eb36322a545294af1414d94e578a950cd336e424c632cd608a51ae52b04b52bd59159505317eada3068630552cd8098a689bacf) (k 8 20 0x2bc1465695ed7a0a9a35e02c1202bf182b509957982dd0d7a0a726893e6eb142fe4e49cc59ab648085b5574ad5e99ac8c1274d74b47f1564cabe82344a13666acd0d7534c25495e29545534af9894d8084e5199a8a9a08a5aca62af304b5688c14e4d162815f454b66aa6ab25ac05216e8a4c04a9096b06da809429883f9064eb0453404ad5296d514d34111b174ad2854a909528cd64152a580a427516d5153146682466b2991594c5333566b3c5f9595dc4c4eeaf668fd1014c50e14a36a852d4d95610efd26485579495cd2dcf899ca84fe6aaf9fb3146521c5856a0f3148702274a126c42a0eaf2aeeecd085669fac1314d1679192d4bf11966a02cf34c54a3269b04c5365ae1b268a66af2fe4eb1))))))
(br 112
(br 163 (k 8 17 0x28a7ea7e36ea2336c6acd5c566ae9319b8f0fdacd947ea7f492b6a4884d6d855a7063f4a4d0ece6d957accb44feaea49494fdfa55e8a2a5695244956ba4b6d5996cc4ab9515ea9296a7f1b1694c6868d9b6a5ccc5da631924aa4a5a938b3aa54b49c9728dfa2ae5ea930713f58eaeb9b54426ae42a925ec94a0aae5ea931b2ee619ab271aa56a36a4cb59a55c428a68cd2492a4e8caf451527b49ba9fcb4a124a8ca5aab14e47b0d761578cb546dbf52d2aa5f5b91e4c998b4258551c2a7ea6c9498a9b4329a9fc6db335) (br 166 (k 7 15 0x63d8159444de4993246d94b6094669977212566aa7f190cf90abf1b4cc7ecc4266f2a2a42c4992a4c9415eabc6d0728cd3a282b5866b9a66794aaf274a3324bb848db3552750d191b62145569599aa8a264aa32546db2302abcac619aa5f97699c9dfb35) (br 169 (k 7 14 0x525572ab4314bc7a86145bc992a8cfd43aba9325167a1aae92a7f2d46414ec12957a35e5ac0cac6aa3283cccab9ba67a862927eddd6d5657518a649a65dc2483973bbaaecd2a2a4ab2d9928b4ab29f9aefd2d26ea9e9faae6bb565a5ac669a70755c83d0e3335) (br 172 (k 7 14 0x2bcc919a6c9ae579a26486aaae92caed6ab12e9fa62839274c47b236a7a86974fcdd18393a9f079ab0c66860c8b546af1b9a93598a3250e429691b4852d9f9455452d5048b34c8daaeaf95b3c3764e52d2b5064a3660edb) (br 175 (k 6 12 0x33696186bbb354b9fa8725465670af5390e6ccc936eee6bcac679926da373314a336621ae53c967e83866b753f35c66c1d8628cbba1ca741d3e2a460eae53a0ecd59d9e18667bf4d924e8cc1db735) (k 8 17 0xa5a4eef6528420ea9465262597d464debd5252d2864867f8f24aa4b2453d43989ba839254644fc6d2b1566ba368ccfd0753eef350bbace6ba0f419f898acf795452b60eaead8b1a0f41a18c141e9e2a462a0ebd24a98d24a14b4c78c6b394b5155119d6729e7e95a9ea1a0f356192b53c6c976c34fdac50d624fd434aed641cde4999229c8724a8ca5b576693f4aece212b5a4c6068695a7e6f3264246d194c55b4aca4ccd67bb85095f2b13157d0f0628aaaaa2539aed3cfd6359c646ca46ea2b3d5cb3cac549fa80d0c4652d9f8cd95a876b286b3ac62be57839ab3c12e66b06429882bd2e61c94a4cc519a5898bf52595a66266cd54498b64ab931376569693360e4efd24a8cc1e6adb))))))
(br 103 (k 6 10 0x92c25454cd314652b1016b9862c52d24c2152d58aa6127e9a62acab97a2af6d5096296c653916515747ab90a96c259ad5) (br 100 (k 7 15 0x4e415658a3cd792b34b516aa32b4334c793a3307028d56cd2ecb5a38b52fdb60f29fa36c7b02cd22ca313e53ad4d349898a82cd22c1a59aa334cbbb28598f6b4a629fc245a952c310258a7e5b662cd6c89cb3461b6542d5) (br 97 (k 7 15 0xd1404b52f4d93765696bf41fad9314dd93d35190b16c8c584a0325202a6ab4669baa79a2a9a33070bd66a5a40a725497623696a4a93d645090319127496b24954f4fd1b287035128e93cc5b259450d2b49ee249d2ba88b598b6440cb61225c5ead46caee02285a2d5) (k 8 20 0x2a2c1d5d432634f19a629315a9426cd7c2c632a0a72232934b612a78934b5af5317e689761767e94641d52872eaab84a9e21e622d4fa2d4bb5284b50f192541c4fd43dc45396a59d7c5dd27abaca96aad9b47043b64931572d84a7c05fac6129cd5d2d2856a52457b02214935ccaf52562a0a5a4ad2d50c2483ce59a24acd629ba3347ea7221ccd6ac9ca58ad3564f3124a25cc766925334c757cad2d6c899177bfb0ab49066ea6296bf4ad09793c1cd568857a12d935cb1354d18086cb554d41e32db101a38a395719262d966880aadae3746ab454915e669aad91ae96c05196d93ebd)))))))))
  · exact (br 142
(br 103
(br 132
(br 144 (k 6 10 0x2c2c5a3b7c3168f1b32d271226894f172349a3478d8d12e5be65cf4939ab0d2828bada62a5a505593264f07) (br 104 (k 7 13 0x4ba94a114aad12556b24a714e93acc4f41c53d52a8c968e2db938db1e4a315965a4b3d8c856d352546e16b5052b433d51c929aa8387a3cd64db93862571529c5592b3272b2d5a890732c51a44b949632af1469e95a4491a5c8a3598a5125454655edf059b7d254e51b9eab2838c3adaafa351942d46c7) (br 80 (k 7 13 0x34d0b08a6d996a684294b2734c9eb160f857041a6acce70a65a9b1f23642e9a65842c9c9ca5ac534e0e5917d505478d95357e72a6852c9c8d34d51838629a7395363f49185526372b1b65448d315466589db6e3641d9b0d) (br 72 (br 54 (k 4 10 0xbf34cde5474249a8ead17eb936cc9) (k 8 20 0x9f22cd0afa0d64b95b2506b2b43b3915b07c88bfb8a82a505b42c25f22a0a94ad3167a5197e6f29a83893c954d4bae75920e9c9aab3ab2b0a82a8d1c9316a5c98adb12e8395a2ff6646d39546faa39b6ac852cf4bf52cdb567622b551d0a9a1b68fb0a8220f4b28cbf36ee2174891949e9465f9b791505611468b97e6ddc78215a59c955535515464c554561504465465f9b771d68c45f9b616a5d20ea524cb3d1d5936d6114ab092541d61ac9b7b125ba1506939923218a56a833d2fc5054a62d64dba4e144fe4a4f52d839258d883a4b590db34de672494c71b66914abea8e99566925a56516a99627aa0bb3d59c872fcdb24a6aa2a5ad64acafada8c249539c6a6589e092737cd320e8db1519c28bf52d7d24a83d64dbb8965107528f247d2571d08c6a5aa527ab535515a094736da12965face6d90749515acdc6a259)) (k 7 12 0xd523499334455324699a510cdb08995190e6d98428ca0932cd1668736cc22e22ca948d15ec521ad68dacd28d442d4cd2b6e2334b5868da33449a8e6d4c9c42ccbf234c5334412b6a24e5454f42fdaa66ae22ca1b51389e46d8669b7714f4e2126529b77119a52a966d8a349a894919a83a4ca536e82b930a86915a0aa2c9)))))
(br 100
(br 102 (k 7 16 0x584a12c466ea2b3a9ac0ac2509628d4d4558ab588851ed225098c53ea2509fc9a871116a8a644b546248fe21d8e99ab68651d27b092745d3f53cb0d250d44e360feb4d250d4d551928a8a569b4120e50c8bc6d073188b544fe858ad4bd079394344e6b21125a18fe5852f4951b28ca12648d9aa4286cc4255be254a54c89549ec2a6935164b392a0f19) (br 81 (k 8 17 0x25d0731d19166539621d5aaa4a551a24ae348524e4b94e63d142ad2a45c544298a8598993c87166f445a374521445a378d6049cda5154b493c877e22c5987246b4438a8e939a28caf521d2868d4541464714e441ce31506b5596653a5438a4265214da1c5852f4c74543887295214c52cc36a2a5992aa750a442b48990a5a24ea1a1a89c845e92679a292d4866a484ca0aa98a36a120c369be3c879284a09c5a2ad31cb311aa78aa4a2b4a142a1c46c9c9e48b09731d07c5d452d17a58a9287489494c50aa5) (k 8 18 0x1724394aad2448513948a2a9913e5c94a5688da454f0712f44d232513e5597221cb91f562524610c59cac4d11a2254c59cd44f22b4c52c4a72acb990825c9331c8d1e50ead314a712e3098e4594e46932b92ae2a485150bd2a895344bdc6ad21165598e53a545594e89b44bda28a6d54c5908ab2e4c52f62b8b0aa22d1ba29451cad28a91b90efc92a72a2a2a688978f29f2957a554c590e944f94a5392158a1c52e7250d1b42e42516326d48862cc427d0e8598a4897255c850adf)))
(br 104
(br 90
(br 133 (k 4 7 0x2623c8a3256325cdd4564db48c8515) (br 140 (k 7 13 0xb16648ba6a7b790f359594b28952c4b9188a323c952494549531309073cdd424d59ba9238d27ab28754f461bae044fc8b7154a22f8914ab15068e32c7b4949328db739172348da3c92ada84a1a4453571a29562b29232d) (br 147 (k 6 11 0x62491564b908951a5e58a8250d1f1f4912e68e2c53d196968e4792e6b216256d052d6dce458a8a294b19cd2483a7aaa939a097321) (k 7 20 0x971bc5c8d2a55658f5041b95e294e62589343c9ca830725cc73f889093392e7822bc2d08c4112c112913f9a473294b9c484babc7312c6392e7f0087d2943fab26912445ae41e1fc4112c732e4a2a943a9d9171cc4b22e7f158a72b4cb1ec8f12e838db8b9fc720f22e97a911a4731f44492eb923d0c14a6d8ff391a43fd6489a195414a4b8af6d8af4f4a5244b95968f390979cd643c912348e65cc868671))))
(br 138 (k 6 13 0x7116657a42790a13c92a3485d1e45792e6f922639fd325cdf457956af92e63946bd8792e6da12e639fea21e4a3238246faa8a42a0abeaf28ce2930bd1fd4951a16db) (br 144 (k 7 16 0xa29aaa30a35e9669125d132e46a92a525392e5590f2d29aaa29c4489425192e2b5264491c5d5a536d453567234ab2449568628650a5555b696743c772a3073f8db2ab592725699683d064eaf0a6a44ea228ca4aa8ac7) (br 150 (k 6 14 0x858721e5395694244a1c7d12625f470f23eb6d59939073f8d532e32af2941e5aa51a2c46ccb578fe52a5c3fa1652b7cc70652e97a529965458d185aa2f4698c90b46546564932958e91) (br 156 (k 7 15 0x28cad24e3f89924d5ed5115650fe2a9d41c455578fa9515e5ca5c28a6a9557a53956598929aa3d051d654a2957a3aa4a6a9544654a4c9ab4557a444b8ea4a858e8b895c5226105191b9e8a5a5d0d2224ca53f84a922c6acaa2d1c938cb7c1d519254f2c7122544931c47fbe8471225518c711aaa2b7cc7a39b66d) (k 8 19 0x13251b5426525328a36a92a6d09e9c47f2353244972224b899479ac87f49c8da48acd44b95e68237d072a3258cd14174529aa8924a2cd66a254632551658c9452345189956a94ac95a550a397b54449aa5ce8a8cd345795a5cc1c0626a8aaaf2f6b2449728ca93250d54955e5ca5c22caf528ca2f64a1968a1e5192ab7c9294a2ab1ea3a512a6a823546a54cc129942f6b249c94df216c7d284492a6a8f3595e5192a88fd0d27234528a51f4654c91a524895198f5114da889abcd0492c668b992921a4bd265258c8a4a326a8238fe874cabcbd1aa92ae4b31325391a5c9b6971258c912a324a4a94a4cb1ea38d08da490749632196518b2d64ba46c2aaf2b22d07f57a643c912d52340fe9957ab44c8923c9128caf48cacc2655e970bd2cf1a5653da28aadf14a16879468a54cb1ea381))))))
(br 140
(br 92 (k 5 8 0x89ad42d68e1d6b2514b54b66adf12325162294a72bee624541c496154541a3c1c3c96ad5) (br 72 (k 7 11 0xa3159b0b7cb0c1c34d2aa28a4d1d8a5a8a3528af6dce4294db1592e37e934d2b29c855516fa52c945a5615a95951ca5a48a55170a314a52d4928a341d4acd14a32e14b24c54524d474e43518e57a94b55e8da99) (br 68 (k 5 12 0x12566d045fd45390a337cf22bc7d038ce5699aae286a95491e56a545490c5991e59ab1) (br 60 (k 7 20 0x5a9c49aa7a52828c5d5a9a6379f46913238abc5e5b19aa1c5e5339d9177d36ca59c85f46f9cab27d2bc87296d2b1272a1cc44ca666fd44292b16a86996ab116a7145e7216a69a2eb183b02a8d145290e4b95e2bc876fcb45aa2e25aa8ac5becd) (k 6 12 0x1f4585134c55e12e32d97524df4a932af58827c5547916b152827daa4a88f8394723dbf973ead43888716298aa2df4c94749ec22c471a688d29462962a8a664a11a4cb3252ac5511c60ecd)))))
(br 144 (br 92 (k 7 15 0xa3a4e5554ba7a2e1a535998bd59d1723527a0ae258d0c6d8ba25926b89636114e1c56a4590a2fcd38bc6c45d4f2d533524b156a572f22e504b5a38a78d99716b4359d5b0706128e83a4eaca468299a2e51d590f210ab33549d0b5ab54a9aa2a4aaa1ac2d4c7a7a2e9709eb24595925855a1f43234aa96ad313ec5a389f20cab22c3ca5c66a366adf) (br 72 (k 8 14 0x1844d1d58d4546a95a2d455354ad2e8d53a8ad3481d6f262ad48b45ca7c49e42e9433168e49ad2891891a541a38c56d917506fb492faa5a1e36d07938fe2834725f7d698d562ce414af249d2f99939a09662acb353a2e354cb454893156b592725a9aa9886ab4c5a916c549c8da395a2d5311a693d1c96564acd2d2d2e86370c8f44c969e4ad3788917441d616aa9b59c7885a4ed5584ad24f39be8c52bc93a162ead5b6b1) (k 8 18 0xd3234a31426d92649c6291636a4e21e8ba1d1cdb10fa1a9e89cd493a14939c820d62cb28cdf0d31512485ac8a396a37ab29523451d6aa7a8221449506b26da86921b64b8831fd6a53a66751a49f14e29d164f92e46ac4f2af17a5992e6394e25cbd34d160af31cb39ca9261a0850e8e6991353e6b3928e6aa8b495645395e4b8af29d1623dbe7958a1c1a48bc1cdfac8ad22a692c692cd03a957273147f57856abd1a5e8af3490e0f237d6aaf1a428d8a5aa6a56b344aa1d6289))) (k 8 16 0xd3cc8f248d6448af646da52d1a6247333954423525314bed9569668c5496a221c52b155115ad39c8c52d59596d24b2a4a5aaf4a48f2c0aa29cc34668b543ca33c88d9e6d219b995a479aca92a8cd45664a629255e88bcbc42c942c88aa3a9222e6adf46d9a524979beb0a37690cccf462294999add56a0b556cd54926a6dc6c2f50f9aa92df8a9435851b9688b2b49aa4ec3a6448c94a74cc0ee9922c87c5ca742859a1f1722ca73c85fa4d7d5645d48893294614d64ad314e8b88592a0e4c4915691321d32c703c94aac9b771133351b4e235507265420999e8c262dc5494882668697a36593154998ad41d5225256a368b5a38591d428e3da4496bd454b5ac879265152d66a25c8b4ecb552b7e7225b4317b6114a9ac6d250ea6a9b64d57d2fd5936e2a173acaf5711b54736d222fcdb1152266b135ace682b9))))))
(br 109
(br 87
(br 151 (k 6 12 0x29c5ccc426698a6d3549e72a4b0429d4d4d8e251e8693b449aaa21a25a86eab11c5cae6a597ea7142c715954579aac9e8614f43a489dc9c99d0e1b21) (br 135 (k 6 12 0x2f4c71a28c8bd484879cb0460a1417a49b067243a3c49d3526e72ad1278fa7a10f279ca429a97128e93af468a1e32d516731ee2c1b2c4da4298951588b55e6334d11949cc75e8cb25) (br 99 (k 4 8 0x1968da3ea7d2c84afc6f2728ca123057f27) (br 143 (k 8 19 0x38a44a3a1a3246b06a7828e87394d53126353bba1c6aa9a17bb2ad33935448d359354e322332d2faa0a32d7ce68650d1a22cb59a969244b5517364e428c8718e7343356e623463232a1d34662726590e17c93a6c648da5d1c9c9aaa68d53054d8c88f32cfe32d1b6704cd4d55d0d3fbb9392869ca4a659af6a16f5b6ef4359d4f60f12304d1568a32d45656d53d65a18b4a9eab9cb377b64ca6ad38354e8f27) (k 8 20 0x536668d24d82489629729c50c6732ca3c4921284d15689b21cd63052523268a72429aa929543f05fa1afe42a4a6b46c49582525a2ad378338d5624a61f90a1a25551a363455a6fcd8d528c3f1ad1b198ad133a1867bf87e8db0452ad41ac8b53d0ecb4b85891a43b0452c24b95f83071221d3305d533581753d2e1fd0ca18aca6a72a199c60c9433a4a2252e85266a9850effbfcdb2c224a12c4aaa355c9c538c1354a332f5ea7a7e10e1fd0c609624399cad1171b10ecb4b8234b1a6b0643a5f360d6d532c6612e2390e1587e42d0ca199c4588dbfa9ea314f6be869ea32cb55d1c9f)))))
(br 99 (k 8 16 0xa898443a4452d04a115a2d48544a5a28689de5693c8a750692124852d6b21e51b9c82fc9f21e8689a0ead46c83a8d732118a5a84891aad13685a36a35ccc44c5414e5491851347d5a2b50a15aa71f49cc5d41838a79bd3325e5ea9d463348592b242d60e9291e65c6445d0e4883ca327d28291519255047d2b53626d72234872429c9559898b170ea989f5330a5d3c8f47e6a4ad0542048b150b50a4c7b2b41ed2256489505193ea5c87a5e28898c3d2f5ea6d6ac10609074714b174794d1457145c4da1c8f1fcb890e8b9bc316768d89dd0e8f87a784ba7707494cb4f893a2f07b78a3e1ca3a0e3e14a5393ecb324c12e57f09) (br 96 (br 95 (k 7 14 0x10f4cc911271dd174590e0891d4ab272351948aac2448755a3c2462e21717568ee9325448a5c28685a9e18e4e87a0487a4d2e1f4934aad48b9191198bb14938ce4bc2c8d488771691dc6e9d8a290c5c4ac9cfab1) (br 75 (k 7 14 0x13b46c4d97655c5d9f10e4e549505099da36596865250946c26d219ea83394b5698ba674f0870fc8f18d3b1223965fa087eab1399e91ab4c5d33a78a7c5eff471224d9762445aa6c37e9d475585b1f919564d14e5493a891319195050b136b523285a44a6cce2f3f3063195663c750fc632ae7e28655d3e2e16a2ad473fbfa672714624b4d1625a943174d9173e8a312751aed0f0f) (k 7 20 0xad1173153349562439429b24c8b942cb10e92a8c2325b1a36f519224a92650817e4f1f02a97c5ba785f6f0fd562ad3624aa3254932849b8781b4fa90a2619d0e6691948aac952c448ab443a4c7311a9288d2c6a29a9258c98aa308e438870f95687a6d1e11c1f51b46526a30da48a42439514953510e9dc64c551a3c408d65686b4396a9b378bb26d0f1464da3cee24f1f1bd9707))) (br 102 (k 7 15 0x51ae4a12549b294cb1224a94abb0d190ab4838c9569350de41b0655c9e9e20e51997273f8cb2128cc1e7e12d19e0e86c84c997a622367b32c90ab48ca162ea715a3451914262c260e20e4db4531979092b63e8f097a0e90ac4d12b51f0f10ea385ac641ed430922721839214c65e41d4721e1e9f) (br 81 (k 7 13 0x1471dc4957a870a5242bb5c94164a32515552951568a4a24e4d8feb963cbb32e121a28caf448942bb3150947c1c3a8ab1d4be438b5314cb378fe2ed1e21e1e970bb4394f21e8e2d4ad10256ae4cb3260e41e5e1d54d3248787a7c3468650d1b939352e49b0be345093786f4192f27a783792f435fc43c9cfe2e49b1fc2f686488fa5cc9e7e4789b1f4b94c65ea7) (k 8 19 0x912c448a84ad11f53c8306749e3e1174353cfe47aad0f08d68a4247ab60e8712f1bcf620f094952f485194291e08eb956a9c10aa5245aa246364a9625391e10a4891ab911743d275cc855abf10e43d2fa394e10e5c922ab11c48e1ca7a4b0f83a7c4fd271fd2f6591926e0e2e4a1428d1568a74949524cd515ab9053b2e328da6238ac57e11926d725081f4a56a9224ac647126d395898b07214bf29cad4fad453c83cfdaa1198395ad12c55662868a4f3f22e0fa9b41da293d3c908fea1658408ab44942cb53884b1535464b14f8cb3149f2c61e1aa65a44b15f85f2764ef1e1f90e27b554b5698b94f4f1072b51b23ca70fe9e2fd1c324b1a7b2e4ef1e67d4fc3a7c9294a898a52d4a10e246942d12c60e424c92c53e2154e56cfc5395a29eb1b369d97c53b367f83c9c489624795abf20e47c3d7697))))))
(br 106
(br 87
(br 151 (k 7 11 0x47d1349ca3a6a43a4ec1173588c25c9434d527609074d47749d6a10f43435be24f4399c852502ad22b91229915a8d9fc9ba8959524568af5113696a9347a1832d773fa8687af99b2eccb10e5d9968dd1d8f2964ed1) (br 79 (k 6 11 0x47d0f0b9a38792863e9223c96ab9838792d45aae61f2123e23e5a60e4bac4b95a820d62b59690b190a348851a44796f97241e4309) (br 85 (k 8 18 0xa54f4d65892a3790ec1a5c4bb07671194d50e4b895d7cef772cf5310e3788728c21d466faf86f258912854a305219a933295359dc9ccaa664e6825089c96469525a24c899d0c6728d724849528cc584a324642d4e2d11a64a98b098fd1c28b194d4c534e8e28ea3bb897a98a6ac53d28e4f3f15f4ed352964e5cc559fafc4649088b1f46b1bc93265624a8b124c4e7134c9b17a4a99e8e3448b2552e21290a6a710ab1934d0edf029b9b1227a25d0d4f49c5892b3f44cde4d496a7a9ad0cb3c4d274389aab252dcc93afe6b25ccb1f8a1ade8fa1c6f127b992f53cd92752d3f0ff0647d252df27bb850c9b31642b95249910aa8a5a60c65093468e283194267707) (k 8 16 0x2330f47c424d126cd656c1c878df43d16970ce3448b4b88c9a2bd534998385a946a2c64d34d4314d3a592ca6cae3e22d4b4861e4ad4321a95a872143d3d0d123a4209647a0a13270939bf21264e3350ba1623acb5092148e65c6427234a92d13054193a6a0f265ac4c1294858c954849be87b4d0e22c9b133072571f43c9e91f53d5393a6a126478c9274d5192a9a68737a67471a6484b14b9190b58cb4509838df5f8a54d452a6b2704ba19a69ad3c4b9a634dbf4723259e1246535a5c1d0f3b))))
(br 111 (br 81 (k 7 11 0x2442fae447a6c2e632628ab3f8b12049585862cec6f4da5c16a812561618ab918a91a395c3793e8f8baced3f43d2f44d1fbb8a9a9695c2d134ed2fb39dc116ad3f9368c90b26d452169ac84915893d494a3a5a848814f50b194d44486d588ea9b1168593e979fd721a25cad24cc2c9690b191fd7a87) (br 89 (k 6 11 0xa3aac6f4bc25ec11fd369327ca38de9793e4712a4f9165a94a5c95c4f9dc849263793e970b168a42485722c4d1484fa52a1317) (br 95 (k 7 16 0x12a47932c122c91589724d5191fd564254a8709923cad116ab4391c5c8955594a57216979722154a24c992956a7709ca65722449923d6224284d0d0b465355596a52c5c26a3b9ad1b22e2e2c4ad2d4a585848ac47d424ad2952697) (k 8 16 0x489431fc45a969dcd5725a98b21264244715c94a22c911c5620aa9f91652a458a42b243c83eac4b95a90b191215c95b09087449a24a9321c55a112c15e81b5213eb05625a8674fc633441fd39439628b162991435ee428c96a9f5c88b45c2649509568b26a2909c46891790c2ca8951339167f488c9264ad48495192a394742e42b98484aa44852d54aab04707c835c94a1929158890a45092958a42858973192445cc856a173214bc8b91741d2f319ac5a8ce48ac48722e19e8e4393c2c44390689609474d5726d10a5aa7c9555a6c498611e58a5a85a92ab1316321364392eb12f421d2f484fa4daad82272b12b42450e429324ba6a2447d21d19214baab29422e9dd0c6b43a5e55a6d72242b91564ab0612d3)))) (br 131 (k 7 20 0x2c4488b645a1c90922971213895a4894a8c9361c51928e9749d130915ad0ea3c7c671dd3f55868a134f4fe7626d43314834fd1f8ba5e17a45a1c90c5d2f3f8465564aa1d092b49b47aec4ba5e14b193447f2e52142556b510e5aa328489354c2ad0e5f1bd0f1de4297897425193f855b04a14bd1ed312f1fd765ab2c8ca122ac5a90b1932490c25769f) (br 95 (k 8 15 0x27cab64a44811c4455934105cce4f248ac4245624d5275cc842e65a42c644f8a0abf4318b198bc244284d5138bac6428c91749e12d310e4b9262768dc5c4ccbc932428cc2d6224431a5d760ee93a2e7d1168707136a455621cab24c975cb0487996978529325cc6458c84c14262e2168cc5c8bcec934bece1968113cb318cb1c2c46e2f3b23e87a4c90a129f4b852a6b1742e4eb52169784fd2155ddd3b23e55e1d0b4bd0f3b93b1d43f43c9f4b852922ab21290c2e4ea3) (k 8 15 0x2868f91f4a941464a59e8a49e49130562bb27a4a962ab32c60aea8ca12d32d450555272b4a833d5269e53f1e63d1f211a6484c134e1617721232cb34e2e9782863d9431ee43175da5c49a1611968a430b1474864e8caed1e3fa8cd343c3c8c8baa975351c878491316248a8d92212ab12d2d562a4a7a4b41f49b58ad4c92163290a12bb050afb3d9ca922d52d2163284b4e2e32521978d32eca392eb545c9096ab916250a428bb24589729690a264b95ac661e9f)))))
(br 100
(br 79
(br 99 (k 7 14 0x519268d11c631fc5fc655b2be26a4b28e5e8fa8e49cac1fd092346f5688310ead2fe1788eb96f919519ac31a3257c973f9ec1ec8d19e0e1bd46bb06fa0ecd485134bc8e57d474bcbb8795f54c0fcbd472a70fa585c9e473215069b28e2bf434662e524994661e43d468f90f45d1f4264b0b) (br 111 (k 8 17 0x2448503fa1d13214bc99334a8a2a44a5498a8aaa8911e5394264a335219a921131545074cb348d8aae451d074890e25d4741d72a31073f916204915ca9ca524c48972528955fd25465138b83c90a6c9c5414844aa450e245414860e53af41171727e90c1d22398a8916914252d5293f22d095cb14a4a568388ac856154454ca39094422aa34ce82979c481a1951584512046a19a4564297d0c8e1159094b2e4a5a0d0cb222a4da169ac856154444a04366a290ac251aa866d454111281bc90f29f472269745c4d54966a5e90902a798ab429e8695a2610e5c9b5310f240b347d9aaca51535328a89e5454e4a4a86988fac2a464a524594c47d5288ca863ea452a0c569544812a32122d8ab1) (k 8 16 0x21d170a721d7e2fcab26e5e99121539214262e8f84291a875fab42191751c87458ce36887428fecb197070a74bd32141a1a9a97c5d471251462e136b11452142e1ea75689b1213faae0ecd0bf21c8b2ad323d8872955a244ad48487284c52aca565a0e9708748902c297a1355f92a58a4257e2717227470875f8ff2f04b53e2e3390ea396289a5f1f08d57e9e2f896899370f65887b2d2f29cf61b2b497339484364fa90c5c45d2e45ebe8794c6ca43412a266c9466a430921ea783aec2ac559967719d3bbb88b2129691655aa71f439332648711352e7226596a1c7e8e21e99d1c87978912ac73334334de29c942b676a695643c245c97a3ca660e32d2f47d0f27e87a5d7ea3)))
(br 99
(br 133 (k 6 12 0x2bf0f47d1724e5ae1e8fb0457d1f5189b294bf28d725e98228c9b568a5a1e5ed1d4edf15f87a5658e3e505459391f49d7a52e76122cd8bc9457e2eb3a4e21adf5268f1b) (br 139 (k 6 9 0xb929c6f28683a4a8512f9dad64be3643d3699236285365e9274649b53b0410643ae536df0633589650e364d431d0e769392144c26a1d36ad) (br 151 (k 8 20 0x49c13ebe0fa1e9b1fc8da6a34539af86f97e8da1a4e34460b7c3dc3c2f4d84cafcfe8721e17e87a354349c5f9fd0e331a2938fe4d8a8902609a35f1770f3d8fc939363f9763453926aafa4a9b17e5d9fc92c9d0e4b24e3f91b4d846d0d271667f1a29b4395c2646087e4c8f6a7494d113b60d4edf4d8a7494d1468a12ccfe93061d9b294bfa8ced890fc3eaf459a648719b4cea25470643df50f132aaa1f434d468d7d1a1bf2b1ec4c6a29ac6cbb3f81e52d51aec7f46e4e6f) (k 8 16 0x43d13287070f71f035a365da1d1a46e4e214c137e3253c6737d8346c6fa4cc19263f4d82fa3e35b051b37cae37ca1a268fab450b04a72ecc610e6b26a6fa4f1b2ecde09b9c98253d670fe3626cc16fa1cf747066d7cde2568c8bf8718cc3a1c8c9bd4b0bba1c6f4652bb3a963b88f5f6f97e236a1e1c6324c46a6a6f57c469464d8a728c9b498f6dfa786f92f8f127770f631d7c2f0fc539bc5f8384399b5f2fe4f3b))))
(br 111 (br 85 (br 132 (k 6 10 0x122a32569ca544978268a0483c84438814346d66951a5a426121ac089528da260812aead1a8d94868da90b649d8acd0e7295a3f15) (k 8 16 0x8b4655f42d6326c428fe6888166890902855c8fa52923a50858fc6f57ece1bc51d7f0e9790b0b14a91697bb811a1665d3c4a97cae2722fc953362a8597f4fe674325e9cc94a1c7c4ac662e24485304cd4860e4ec254fa41a6c97a0e7f102418ff0b53e2c28d7a8689a4092a52830a8c33916916885525c8b294959a8812e4a322cd1254718c8488a7409544f0bd2a9642b47d2a94a48b446890c4bd17488b2672ee8fabe57e568ba2cfe10a3e9b2970612a9fc95294d14da1c22d5a5e8876092a3e8851f49f98291085a1b345fd7cc60912c4c19cd0c28d2f8ab44d915353e2a588c19acc4e21b33512266d1418491a2a1466a56320818aa426cab412c6b2a886892144b62a42ae47d1264c90acd3f8a7254a2afe90ac260a4428e2a90ae443642989f6166d)) (br 101 (k 6 9 0x29cad122b10a74a8d99a90ac10bd28d4e4bc2c859eca38539327f26c96a8d0e3dcbc4594a4b9360a5438e68b14548a6d6317) (br 83 (k 8 15 0x62e868b2342558256a6c1850e17c9585b43d73a1a1cc626a874688716d2b8c815b35609a24a91b60d1651a1d374705ce6a8c93687a39ec5f94741e6a469318c85b07d3654c8d26c2349b464b60f8674741ca7d2cbf4388c96d4f2329741cf73b2a20d143cc50d4d88d26e6a26e86235432b89b235272f0cd3066251e5615c3f5dd671ed0fc1967287770cda74fc4b9829f9463f29651d1c7b9d9214b47d2957b0b) (k 8 19 0x2443048b43922931254392285a5c10a93a19061cd171e66a3f93f54d164688e33847d0e84c5c84a4d2e85ab42349543af422c8d1fd0e3392e992162b922216634b90e2667621e5e58ae49da168b8852452ea5276588f69793b17d131cc39e1cb14987b0c52b6761f93242d4a934b8974bcae0b92f95c97a392f11a9aa333b26a46a334761c3448156906449623b973510a1a633b51d2b1ed3538a323fcb4258f68c8fe2347f56c24a39723ba2d0e12d4250e158df3b042551afa9687316763792c6b2767b83a8c2123f8aa44a04a52c47722d0e4ec873da169b)))) (br 95 (k 8 19 0x1fd0b2ac439163f95699084a4521559328501c62e55a2c38a427f2150e89ab4498c6a2b1742d2f5382da1233a9c8b2453249c2052243a15250893ecd515558a7234458ce9512a46966559263c954498aa691267324565135234ab24585434fb2558831a4e46a4287a1d334255ac115a6581f876b5a3665c5d3b15a58c2d829710fa1a4eb089122c8126aa4902ad2164a24ead2665e45d2f49e3622e93a1e97a9c992cc176a2b2a2aab60b3452853c5c53cbc19d161c522ab60852c5d3f4be36212a72449729596bb27e878be49d1f29493cbcde0a593c2c572581dd2729c7344ca5979be764bc97a1ea727e87a5d2647c379324587f50d3b8498b271162b8ee22d7252d9d56a3) (br 83 (k 8 16 0x17325e9f471626690ea5ceca7aac23ae61991b3789e41ccb1974713d561834346cab9dc9d0b12a5190755a173f2167f10e8d9326595660921244ab334c3b64c1a18c1585513464a1ecab10e4da8c91334589765eb644d5254d8332ae4ec183cbc83935455250de9512a5f4fc93cbd8222a92b05223f82ae7ec132c7f4584a962c11fd2e07fa7a7f43465254bcd7b371b41ca9a659a22a4aa7e97b049fb2d771719a459225154628d7629e29a0eb5a5582063609468b1ec8d26d262f460a646698230e96a8cc15da96b5a1c9397821d2f4db056b08726d828b1824892ecb3344d90ebb8b8989228ab0525336170f) (k 8 20 0xa3364bb32c4c8c70b11947d82929323049955a3630495284c52959611f338a61fb051b0de43b2d771706d6090a489212452e0993dcec1dcbe37aac1bc99424d1a386707ca1a325bc8ea39bc848de5f558a197c4d927afb1e6f9d89b264d14965e875184bd5f4db04558f652a5caf893a1d5697a8d9614f3193d5f0bc57cbe8baac55c7c7b43c25d3646a6ab9abe8b868d1d3b2f892a6a93aae3e3465e87a1d7628cbb022aad284aa3294ad11bc6749436c254648852a8d2e66aac06d558768756c7b46d469312e6c93249c5cff07))))))
(br 94
(br 140
(br 96 (k 8 17 0x4d997170b1558afaac95264b128c6f63c51c7d0f43c1c216b16588ba8e914f45f27a428aa92a6a87558ab45c7359b7c4ed2758a965d92a5192712a9aa4a85a2e1ee4f0f27adf438df3991741c85c3d36a7095225223e9134d893c9533518a32549b53b1c2149531ca5a0e5ae1edd90f37f36ad98ebd8b55a4a35ecc73593695a4e8e92837c1d5f4fcc749e7651c20e7adf10a874949e946898854950f0749d56af) (br 108 (k 6 14 0x31c8baee5398e0a544e2e8f9fa4e51c942453551c2152548916875596a24d664f48752d3e1f43ca1d4628e9aa8d8e10f4743d4edf1394952658d3f9da2e1e48728d715044e479a28ea92ac53f07) (br 66 (k 5 9 0x25adf41d25122a8d1539043b7ccb29525a88a3a4452cc672314a3ae7915468a99) (br 90 (k 7 16 0x514b88e4891273920eb09074c8a2a3c531ec71264a3a6899a189126ca76588ba4f69928df47d0f1be8789383abc0faa0a7f4783b6249a7c87a9cbf1269ac5d279c9b117e212d23c9c451d179ace65ab116224a7a92855d1d170f248a4ca59c94d4e65ad1) (k 8 16 0xa5494b1b621092a5cd270964a37d071bf4d495a214663b145798ea54c8df24d0749573450aa58e642ee8e6586f24c38962499568a3452a3ae3492aa224a83a95338128a92828cbf49cc762d14a54c97369125295a2588710eab109362a4a4a94a912cb313447a0935acca62ac581181a3ad6d12d6b99916068e1beb14a9413454a91a28d15844c97291248a3926c528eb5d1495c684ccd1519be1ed8ab1254a528ad28ea5281ca54753149358a44aa0b1625456168e2c526650a35c926752d72503aabcbb589733536ce40f36126a3a98a176651d4db39535624493918adf5c8b9345232d)))))
(br 108
(br 172
(k 8 16 0xdf14f9ea7292b02a0963071466fa0ec0ae2a0b1c18ebba7e1e50d4b44e0e8fa7f5349c8fa1e4e5822eca727e0e6fd1c4798283b5631c1bc295da9cbf37f3618e9b27c93c589f0a327cd6c741ca718e53aeed61ac63a8e4da449fa5892b1d4729e572f0b3abe97a1c4394b476f94e1be47a1ca728d7e29e4eab09ea0e92b7d3e698990ec4b5f98e538b631cb329cf61a69f0fe46a9ef628646a6adf26a53a26c1558c5214c141eb62aca72957717)
(br 144
(k 7 16 0x27250d5142d0a44e82224ad11446a1693a16aa55541a28d32046f42e2a2a6b6ac6cda82ada974344c2f2ad2eab8b06e6cda97315566a8728e93a2e97945314a3a1e8b92c3929ea0a96a8aab35205be45e36515153160eb9043b7d2f49d072fd46588a390e8bb7ca341d3e49c7f539f49a98e4f92f42e1e4be0e9b)
(br 152 (k 7 16 0xbf12f4d4a528dbe4f9358f9352952f59e1e8702953228d456d50d3552e5e859358f91f1772f87b1c24d35a597e26a631fdbe87a9c5fad287a2656c92d0485adb69498c542d4a17ed3314de53e6b1704fa7b0f28e869ca7e5ad4b31e5e4e59b8f93944e2e14658c2c428aa50cea5a9c41e4751b55a4c8992d54a5d57335315bf47) (br 156 (k 7 15 0xab45ca0a2687887a1c3f98a89c5cc729ed65acb1304d1e2a4c5ada6596a224461629366f21e8b90f2ad17498c526cdfa149c1474347d13434ea228aa42a8a27cdf5a89162d1c4386251a26166df29da2a88d348a94132b113e519124c9c50e44cc749d36162b89c4895c8a5d054b35) (br 180 (k 6 11 0x31d270c797c7c4094a9aad73d30495a7b4d1bf0d2569ec6c10260cbc9f42d8e26d4e1565fcbd0b4f64f2529e9e92711ebf28d4b4f64aa693d4ae366089b1fcd349e0f41) (br 184 (k 6 10 0x10f13528dbe9793e87a1c4ca6637a6a294a326d026091fa0b1c2347f6f98e4f65e87a9c2ea52ad75f50e7707) (br 188 (k 6 12 0x6397e53a1f2f286ad5341772f57d1f42d8e9fa4e49cb153c944d50e42d352058e1fd4ea3b7c49e864d47f4f5be45d3f49e4a899634ed254fd4549e0f41) (br 192 (k 5 10 0x57d3f51d2716a4f93f14b171a70751f221ccb52164de4482148bf44d1237d2741da341) (br 196 (k 7 13 0x51e96216b926e7eb1dd441ebe9fa2e8fa6b156348fa0f4528ac6d3464440ae489344c1badb42ef0b57d3b13e9acbd0f59d0e1be92936225332f42cafa1b3b6385293687cbd3b5389acbd5f42e4e2cf434ad0d44e8f51) (k 8 17 0x266a5a7e60a368391f4fe4a47d1741e7b7508fa2f4344d0726ab5cf6eb150dfbaa0e6564b452eb4d0b10c2b920ed1ba91b41d25a28d1a6e141733dbaa9b8d1072265fa2483b448da0eb9badb48589ac7c4fa6b2f43c97a82d0d9d0e25f0f46c86b7e8e43c4953d87cbc3fa6abf53851cab4965e9ea9d1f2fe4e24a52a445294e813045d54652975568812954e590a526c53a048260ea4a991a93a242455a42ae58f510811f6ea60975107baab54a5a83e93baab04ad8a82949b4feeac28764a41d25a29752d5255148da683296a60dd6da09f97a1eb3a1c87a9e13e996e65e8fb1c5565e5ae1ea727658a7e95a2637d4b97a3e87d1ea391))))))))))
(br 104 (k 8 18 0xbb26c5dad6a58c665cbca39ec5d96b1742c23da65a88d518a3659414e576146ab32cbb2d4ff070a393a164695928d36348e65c8fe24d1622559137395d96a52a9c0499a68745ed65468f390959c96a96a946913925521225225ad64488fe46ab24094ab955851c959caacb12b4438e6a52648b65847d0f770794b4392c50e49d9c295724cc2c2a8713c95a7f23446c1d4611b4724258c5d66075205730b2347324ca553b7c41d5f43e8619c9923ca3938bb6986b52d2b10e838ad265368d976959bc37a56a59794334d2741c37cbe7625f4725e3f9a68710e339a6df29c698fe97a7707498454e247a44b11267d071488c2a5107a38de529246906143a0e3064e3f9368928e49ae556af) (br 144 (br 92 (k 7 14 0x10e4f896ad41c2fcc7272a74be1e9392f29e0ea30ad27e1e93a5e0d0dae8e5195a8b28f4129e0e4be36af048aac9b31caf8395ad30d33aa8a4898a42c9f15cc728a62d1c4c616a3c3d0745c9627c721568b92c39ac90b18c85a8c7b10aab23443ea2b0913a0ab3150a31a90b55315025d5153145193e208295691538a726d0943107d2355536924519866adf) (k 8 18 0x926d244b51c54d2b45a449b08c5194b51cc329beb4a1ce228c25195452ed132455a790628ca5a9c4f3590c23cab226d270d349cf2711a56a4a8d32974349e8a2bc911858a1735c563bca66acd0ca3a875b22f135b66a2f3074f50dd49453156b11783a87355a58752ec298ce418a4ab7cbb2b52237c75368af37d6a8911e5390746c3086a9cb2c3cab58e0f287a1c9f23da632c715a8a731c53a0e7951a844d562268eac684da14b525493a1f350d255d567a26aaa9a60e95a1a162a8cd49212c8d49c49e0e42d2795da51215625a6b151438a8ea93934b124ea38811acd297b5fc8daad1e8689a56890b5448e49a85394675aa92a5562a4913397a4ea3a2e79ac83434349d129ead5c513693a1495282b8936acc54adb12b8969c892f5a6c2b6cd672c1)) (br 92 (k 7 13 0x46d732375531431d0a36c942665e2195e69853cbd46166539468113e8b8f35921e8b98f356f92f42d3f45e371527e28e63a8c42a9ca527dbe22edfb0a372d0d343a1e6389f284c78b879514c50542bd8aa2a4485a38ab1be63c5d47216b215a245329294eaf132c724a8393e5f98a3f94ea34982c5513298a79142a8c566a214511be7110b312854b391438aa4a1633526a49ab3152967228b3951d2341) (br 152 (k 7 13 0x79b298d45d8a92ce44898b2d099578916f8692644c91e9126e2e26d4eb52ca10e2acd4b59e8d629caf5888aaea51d0c8bcd4d31be578af6389b50d4e690a797a2ea38e6b215ac737c42d1743a86a71699a91aa1abcf21424296ac737c1b50e22a16114854da9c46936af4c89dd0c63b4c9b2a2b296a3ad1e72c1) (k 8 16 0x9e9353a88192a1c2d4c231c6d46a4e23eb123e83a6b4b161ba96ac2d9ed289095495332d46d9e962a8b1a8a9474d772d484d95e3ea5445494b5b4a64969472252631a228b651c1c43b7ca7558df31ca78bd6431d366986f94eab14f83a7e93ceca7a672f286a7a5e89c5e6a1ad3b24e8faac9ac5f4218c4bd0e87a2e7118ed3b592750c8394e6f8a78b90747e5f7302d6662e28d578910737d566bac93534d272eae0ada2c551c8d0c45e87672eaa6adaa8d3ca7aca8ba83072a31329645f82c08b5c8cf4439be35942b397357e869ea276109b1f48fcb52a2a88a58c5b37d6a2d286939362a96a2dab15466ac2c368f39)))))))
(br 99 (k 0 0 0x0) (br 82 (k 6 13 0x146d9659a698843a2ecb6896a28d72df49c659665aa325ca4ea71be51a625cafc32cd35a891a899a32cb327cd325db21be8db657237c8ba4eb529da243d1f21ca72fca349632b1) (br 79 (k 7 15 0x1b2cb494569a65a8a319b1732e870d69729d72df1969290f1f0cb8b94e51afc1be51a3f473aa2ea29179284d6324adb222f35194b598b7c87c951f28d9a1213eb7cad698cd22f214958a364b52b57e33521122d928d96b1) (br 85 (br 111 (k 8 17 0x4aa1c4951525555439971faef4f2871714f29f7729f672cf1f438ae2fc98b353d484958b8a32c4952d4d332d2e4253f538a7ace8f91fbba1c571a665a5c52545a1a328fa4a9ea7f172128ca9c4f7d2be496ee2b8a1aa6b7abf8759d77439774fd4e4852d4f55f27b3f8b892b0440ae43a8a392b44baa8ab12d44f5923e3349b22c952fea19362fd662e1369dc5f0e2b317bb93b2b8d34b93b4ac95c7d0e1258fa8717d09bc588b50679d8fecd0fe7d19a5f19a9b8b8ae1a247b04bf2c50e5dc87131426ef3f538c14ba4c6ca1224296b444890ed965895588cd26c89244993656a1464b96a42dd57f58429d0aaa96a815c84f475424da6c89e9d6421b4ab7527a6cd9436a7ab560d1c3363219a5acc4bf5c84fc454966286a3f692d58222eaaae64251c9728e9b18245a1db335) (k 6 11 0x16243b04c534c4ab2d6149450d7245d3f091a0c9d21608a1a4a65c5c50d7532e2e3bcfcacafa9ac9db224aa6c9d46bf0c134d1e49d962c74f51686928d33f9439f8a19973f49d7ea7)) (k 8 17 0x24ac13445a89b60b2c43a8c60972699469709b1ecce23e2e3b89109560a6d0e1a28723c4d8e6439dc97518398ce9dc5c669227721c5c90e9732da6df07dd3843926271ed4325e8e51cb525525c3947bf85acc525bb83468eb561495516ce4c416a3798b0460c84b90de2668ecb34c5aa4ad187834e322d535989a2df9f92124b6951426c87609a2569970f29a8da873f1224392e68a3e2e4864ea70df3c80de2e932558219ca74948f8c81bc5db2365454c8df08d8de2e834ec7713b8b8ee8f2432729ca793225cc56095a931773b9219392d220cb6fc851916b18c8f127954aa6a1d54954479224995651992b04495355169e2d6ac90325c881bd592064a9165a1ad94391b0976f994754949126572bf))))))))))
(br 132
(br 133
(br 106 (k 8 15 0x12136c49d5a5296625c8f9dc5c5222c8ce56cdc2c8ce56c9d461dc56c9ca54e84892771605215a892a6e912d72b6082466e8fa4e52a8d92bf256909216495a28f2121ca55c89b22a3456196a424864ab912e5289764aac256875c92ead14ac551890ae5a625b1f4551b4853b4648f90e338ef250a3296cf2b5fb7c59c43a5d1796a4e2431f52d3b4b490c9e4a1465fc95212aeb3c552d29eaca3f4517f3f95a32cf) (br 100 (br 146 (k 7 13 0xa5a5ca1a5a95a36a9aa2a2b1c564cd48676554cd48656a8a96a2d5c4b8679b69719d3e2433b52cb34ad435154e334df5fd3ca9951af897a18a2a5e9ea589731d4b98a5b1f1465c595565514c59a196d3af7776cd4f2ba54b0acaab25ed4fb89833b5fa3f3719a5397e2bb613052134676a88bf54e9e17f4f4de6327) (k 8 18 0x4dd4f4844bc7ca7a9c4b66e8fb1c8fa43170cd2fd9136e8290873312a966521a291f46521c286399e8fd14909d45f99e85b88568f73147c850bf52e6e98d1521466fa53cb7cc4a799f4548543466ea4c54327745b284ba6e93afca745c23acac7ae8a7cdc4bc5c2fe6ec70cd5bd1731e62cf8ac6c8aa369b92d8b851afe3e2c2bf47d179394124e8baea8dcc4abafe8dc7c8bc659e1223eafdb2cb0a5a7f1951d2145e5a485635dd3f4eeaa59ca71598aa425568b570734b8ae4ecbf50d8eabd7c51677479592b257414fd651212fe574528b15a7853a333b4fe36276bf3354b256a28cd8a8cf4f484c728a4b6428cd1c549435fa431798848a965659f52e86d0aa250a374548455565b5a8b3150432cbeb1cb63edf1be17e635aca0cfd2a24298afd0a4c51924e42cb6ca1375c49548aeabf55cc737e2ac1)) (br 109 (k 7 16 0xc127a53d479893d51d319391f49e4a99099a2a2a53d273054319e63b2ec60b54cc9d2117e63c7ca323543aaa8e4fd0493ad624e96d351faaaeaab8bf52d3f14e31d232747e362d4c73a946bf955a1a8e4f88327e4aa5) (k 8 15 0xaaa2adf1be9fa9c56aaa8aafc489610eab59bf4daa890a3eb5d551556a56cf0bf6f9461d5156086fa4ac12ccbeab2bfa6881564489062ccbaa055b4d67a345f846b0446afdbe930bf33c679a663b7c3a92acba0a7caba8e8ba6e27b4f29f418f8cb9392725ca792892a4f5924a9324f47a686faae8de3c95dac2829fc7d1746525b5d3495a2a8ca2e9393b4f51f49e4a6fd659e9915547cbf20d2b6589bafd1f929552fc98a2e912bea097f2b51cb96f896a4a95a8edf29c975689721d1722e8ca4ea0d5c4f6564ae8aa091f4fe6296a2edf1555f90e5193e6fd34688bf322a6aa33d4895134468d56b253efe3a9514c53e60551344df95c942a57e629be63898a969114998b034d12341aaaff1b066c5d3f988bf8f8c7334a355ccb938a4d365a3464a95ab59ea5))))
(br 106
(br 149 (k 0 0 0x0) (br 139 (br 109 (k 6 12 0x106ab2749510e204911dc83529720d743286175fc8f55aec0fe91464834c94ab516a18a64aac9b32cbf29448522454eab50fe47aa6869705cd3c53d765a9971f96a865a48f46e7e23e7707) (k 8 16 0x24ea7a3e83aecb323ecb23cdf0de2fa3e9d91f17c6f4fd2e12ebb2ccfe1224ba7e40aeccb2ccc1478b32adbe2053e9505f1ce6663e7612256a72a53264e28248b3e608e34317660a34c514152b4e6e28647ad6bb1beab32e3e4ecb0a834d51632bf09ba82bb37e86305a609fa38bb64cdd8a93867c7bb5d0d5351c27c87a386fb8cdca4df41834334ca9c693b4149eaa193190dfa38de2fcdf64cdc3093b41a2869a3e8cd1d534ec9ba3e586337126ea99458fa33895065a37cd0a44813245ab04649a660941549238d232698cb549845cd414ee86bd8609ed9955d418ca4e9da6c842b956242296eab08c546672bb17e4858ad30ea1f93ab54f852aecbf3f8bb34cbf438992a4c1478a7cb53b0aa98b3757d765aa7c60a3e0e172529a66286b56a7c8f304bf6f85fc9ca395a4faa4558fe4197ed337d9f13)) (k 6 12 0x494c52e4c12d44fa7e47c643bc6c2790e2726560d412455f272ae07e908ce50d56bb1cc972bcb593a9ebf)))
(br 103 (k 8 20 0xa0c6486a932708da68a3214696494f49d3923e831b192535418d8a758c87939655065b07081184d14c54a26290b151927e68a432764864c9d19a6c949991f9ca4e1619ead56551404dc6cc4815ad544f6628fb4c9c955659315693d3370eb4c9c2d46598a8ab0c64839be3349f5997e1d4855155a8da686d91f9c88151e7a96ad420456ab2cb46d3993b2e2373d27712b690769d548c9a7451be5520e9c95a69c544ca32751be8a9478da0e8da0848d95531145f9b7410c54891aa09070727c38a325045592e9127d52cb12d62b7c2fd41155a0a733d489413ac6c5049f69ab54a09d214615e6aa3294a2269d22661a291b41e2aa90ea6fc645499a8cc9c2268d9bf45485194552d54b159317) (br 139 (br 100 (br 79 (k 6 13 0x31c95042aeca52ad2a3c89d31626668c521643070cd8a93a2434341d5f6cab45288a32af24c491123212558a8a8c524252aa53a50521464c56cb2c25462c4ccd9b941968a518b139885cb1642df) (br 70 (k 6 10 0x4ecdc8517e0c38d3651563952ad075274bfaa9374c62ac12ea4294a0ea264734ed06aa629335656d8ac1c25c8b26e6e90a3edf) (k 8 16 0x272aa9596562b43145484c2269316562aa9099a2c646fa0ec527f2718a4c55f46539a68a94c4b4d0d193168a32aa950cc58a83a9b24ea149ca549ca63550c2c68ad37d3a6cd14c527296a6315c48b0d54274851d6ab312ab21315190959cad299ab298c546fcb75a5152d2322b4cba2a2a96e549ca5bc123232e8a8aa5b7f2864dda4274c5294955f92c98a5b27cd9a4486aaa2a2a4846389d6fd1460cb46f99b1534914a689b2a5962e969c294db68b7d36ea233855d54a5d4a5968274963b97293954258ee93a54304aa610df4d8cd2e686939d6aa236659328ca74655966f9318de34d9a289b95d98a7299a3ea7d0c8fa0e65686a91679ba5a99a3f5f8ad041bc8711f51e2690aad2e3f86f20c7715c2ba5c8712d66a42ab6f8438ae9b1ad8e0decb13c7f31d7620e27d3d3f1fd4f53))) (k 8 15 0xcd2fc5fb05070c141d391c481b2aee23c9b2850729cf64685a99a83942539ecbf2369a991554549517eb526cc76091b254cd2851e242bb2e60e1524d8cf556592758d7117e639733951c45552559726083fafd07196975aa446699d322eccd2e4bf106509222ec915f848aac952a52ec12770746d042357e5587b6598a32d0763824ea915d711ed2268d9446d0712d6a63973419c891a385f8bf41c775ab2cd12e4c54186399a7b565772ca693a89fa3f0721576a5)) (k 7 14 0x282a691e9f85393ec95364a0be2949e971dc6f2824c94a62a3c47a9e360912853ec9535419685a9bc2798f2854e29cb537cfe4f07048b04b94c94aa0abc11a8f27d2e4192d55ebe192aca5a92d7c6f0a59695f5864a9f125afa377f24b4f838aca82abd7caf93b1c46d2eab94e3254d29464a36529328d192a1a73419389963a9ebf)))))
(br 134
(br 133 (br 147 (k 7 14 0xd10bd98b0496b255519b2ad92529a74919221d7b210a94ae424acbd4d5b2aa899494cb30521564d5648c94859a26265b028d9aa58b254abf2431f098a651b30592529a2c725666a92aaa424b48db3592cf) (br 77 (k 6 12 0x324a59791e4f92f3b090cbd92cd0c951e5e4793e4bcc44653250519484549573164853946c92bec7314b5a291a3254adf354b1) (br 102 (br 88 (k 3 4 0x1252648db3ca7) (br 103 (k 5 10 0x4bd2d18e53d056155d2537c5397f1b0c96fa371902a6ae5398ea337d9321) (k 7 20 0x6fa3e990df2fdb229d83350488d6388fa4092aab2745592639896a10ce3f94eafaa47704a95c892f8deb394e3ba8dbe37c55b161b8e6a74f96628c2434f6f9214c65ea71be92946775f89f12197a8ea72fcb363b2427c63afc8d8f6a74659268a9453982db))) (k 7 14 0x18e96985652246f94624a768213b41c094258d143251b51e8b1934495854b265e3254d2649f294872f45f8b12ccdb3b8b143887478c9294b136d4e4fcbc454a5515926db1d2237cc90bd6f96558e862fe3619258a9e5e919f8a099252b7d3f4be8f31)))) (br 109 (k 8 14 0xc9119272d14855e53c9c64a42bf53c4e64ea6aaea790a478673263692b3c66867a9636304cd3464a4e4c733e4f0718aa1a4e9c86ac9c58abc49d7d50562cd908638fe6793ea3295132623ea26bb12193abecd648a1abe93abd07262a4a7244e8264b1c4c53993a8662afd822863f8ee354b14e5315964eafabc4b64ea741c49d4357b3da32f20e24e8dd144bd2587a4ecd6055116b53d138790f53e4e2a31349e8e5db06622bc9b2db134ee7249d15182cd29466a0f412d260a2b3113652ce59213229d62a0b34af3043060f3b4c63335) (k 8 17 0x95a1ecd28e878d3a0d144ca935d18b392626393915296d0451a74df31e2628a4e892a834598818cc6d296962a95282ad3251d042a6839b0ee53a0f8b16ca0caca0a0f3b26a5fabf1b49c9da369a8ff4966b243252b5492db691aa188aaa5439891b9385295ea9192acc9e72d10891e48daf48da0eb1578a0afab112554a4ec966c8489a9293893a773954541609074cd6b2fe321a228e9da934320ed390abca521e176af0afbea8eacaac8743cbf33e424e56568851afd0f64c9c6f84d55e64aad824e52768c4e5ed5)))
(br 140
(br 133
(br 102 (k 8 17 0x51c8ba8e6fa3e991413067e68d3420d2b6f97e4c5214fcd4ba89ab7ec21756fd15152e8ab2cce2276df3d90a15122d15751d4952633521e9bc55324ecb1a76c59348798d6b2ce4a31ca737e3622ebf55d4743d1f0615594edf60b2446d92a512546d8e1fd3f53982db1176588751a3e28c9b32cab26a26c7312664cee2e9f09f2ad3b26c8f471564d99628f7f65c774f99c32f599295747d7751e6a13f354ca1dbe1b5674fc9fa5698acf750ea99136a294d20c99b189943c3c36a8b3719660c5d4eb114e5aa8228aa0ac5350bebb93f45ce69db25be162df4fca5a68a2cd443aef2b4ec4d5bf312d652d35321594caef0f4eccba6a468c6bba76c0b7e4a1933f47e36cf) (br 152 (k 8 16 0x17a60d0cc91625eb2e1ea72df4d0db87a3c9f0bd8793e64b1c27d6228d92df11523f3a2bab55446598e9bc55454c90a324b12671251487c56c251c5aa8a62b2e9a17b6513d5ad356145443d62c5608990bf28d32ab23e9fa2ea3af4a698a5368ab12ca8ab25be9121ea098e52d592c4492a2996c48528a9a96a8ae249a90ab2a5a8ad8428ac99fa3f756f982b925a15264b2c8f388c94295d515514c92dc49434ad63ba8a3ac651e56cba6a942cec99f8c79bac71b) (br 157 (k 7 14 0x9125cc95184bb255650d4edf02394f43315be9f4dc4ae6e8b8df3551b9fafc37cbf6493ec712b325be8d9aacf26e4ad476399e325478ba941bc4b21c64aadbe18a64b7d3e0fadf27d4e9b84849528dbe4fb258e9b) (k 8 17 0xcf29d9651c3c9f4ad4732435453b2ca38793e64ec44ad3d4b7222c4cf2f4c94ad3792a36912ae8da4b8111f4cad643e4b51236a3ac6a6a5692d044e98290a2a24521a293e22f2519258b7c6fb54c10d537e1e356574539896a6f0f11fa1aa2a0a6f2b1be519668fa7d471be9b8df3549fa38a587d150e0fec729c9f1254d686a2acedf4d92d4d4a1a2f252ae4b992d53046f98e37e1e4f8b5d5d2595d171628c64b7c5f92e43a6ea3992d51aac10275465fa42c96fa4a8d90f325ab45c0837e1e64cd5654554712537e1ea392595d16ee2ced793f1f7168fb7cc146eda192589414fd6ba2b7c2d57ed5156639b6c146ec6b9))))
(br 139 (br 106 (k 8 19 0x1768f21d6f0ea64b7c90a8228e5d5893240afa64a7c55c9d2d5b14ce72162b54ccc99685f92eb118499b4b0216a4ea5ab126502a084f91e6792ea91845f91ea392eb51369d272878bf5d8a9ca8bb4bec455e8f41324996068a25c85275a2a52429c939699829f9539680d2d3d087264c85410c26fac68a3244f99345bb9672cc7d28258d16da18b452fc9694590ac45068b6736ec6b90559ac5290ac51f462a743e98ad30fa54932b54f8b52ac9f264c1478c10a6ab87e7d1828f14ac55f85a952649729f2fdbe2d4d32a54767c4c1769b3250f21eb921e874b8db5f4992e458932a0a94c1a66c95f8a519c7543d9f27) (br 103 (k 8 16 0x1531349ccd2ba335134f927878cd575922833b49d3f13b44d6a226b549e7a2d68a3aa4a91064aa626639f4245a64580ea45355c4f24ea9463ae6729913951e8a9d84faa4b551cd3898b8a449dd1cc966c1c9e959b2a8a1a696c8479116558d32ae76b15c8264ba259269aa7c5591263926c943c34d9b9da83476689c9924fcec2d9935b09727cd39dcfe26df09198852aa49608b54a5a91275772f89c992a5398a725c58a7a6dce58d0472aca75a92f473264e09f25d22a919273899212c44fc4dbecb) (br 109 (k 7 13 0x294c93449c85f94f39548bf31d6a66a645494a3364a8f14e21e9891e89a5c4c54a93a26bf29d524b58e29c47c3d9acb1365d97f1233f57c2d536439770f4b9722d47d1135897655a44872e57e2a5132e58ec11761fd3f29d7227e8d515631ed772c59a4e45891aa08de3fcfc4bcdcc78989ca3e7707) (br 88 (k 7 12 0x13121ea72fd130b91c6d6224c5458bfaa4732e42ea45360e2cd4c4b95584dd1713156b95fb7c334b944d5627c873051f5d94f0714e0876f9acc58989121e624c4c593b2c659821969f41ca74d869a7c4c996bf09f32cbf246feb191adf898bb32c43a9cbf9385f956df26572bd) (k 8 13 0x132594b56085fb2ccaad2277655067adf305233117e4ca826c902688bb09da657f3998a94136bb4798e264cb5f9be244852d432d25b29419e94151c8d449314858aa94fc4c5d87b2959626c87136a5152bb63843d829c93265a1ca55393932d0f5fc9c1a6ab31ca7838a38bf59ec6ab31ca0ab2a3879244ba1ca7c4f916b36f8914cae4638a0b345d8a93657e2358e18b132953e06296a452166a164a176639b31318e5393238b349290e66a6a27e5b3b8388988b24d9aa92764592eb9226275314d4c55c8cd54a7c2a53e9b14127d9a989254d572ab6f8c51d4549b2a52624aa6c27cdf35935988a9364df62c4c5f92e4398b276589888d5069b752ea22e945053b66a278517e235416693f4e627254b42359a9d898d048d89cd582c9))))) (br 109 (br 160 (k 6 12 0x33d390af2e4cd4c54367a7f4717650d7f3728eb8a731f1729f8b53052131e26acc1cb394e23d3f27c4554d9fce448a8a5196acf838a1e3483d8cd18b2b3a873993860b24bb3549f28cafc1e6f3b) (k 8 16 0x1615351b30414ecd58896ae642608c14390f4d94a2ed5f5919a9fd8caf98264ade0c18398f5387a3616260c1d779f85e4c587976b55766f13272648974dca72725d94eb5c1d624e70243d3747e434518e67a3e5356b47d3f87cc446c8f24a9996abf4b91b2fd4e4d4324b93892d325024e4c1aa4bd5156260c944f99260976a29236b0992e4812453e6399eb519ed113e28d9ea191ea78384cd5e51a0e6394ebb20eb1a444864a539a299b2449545b2852c96fa1a2a29644c9acc5a69ab399389f0b1b0e9f5ac1c83a9c5785297262c1caf2fd3e64c94d19bcec8f95d264b516aaeabc90b3cc719e63cce261ab0fb1867ac433d628f19e63b151f604ae96a53c868a16a53b2d4d50e6212e519a25ac6c27ccf50c8f5393f0b9968f2b1a7ca733d6a33da3072bc5a94e68cdc5e543579799f98a46d9f272726096a99b1e7747)) (k 8 18 0xab27c875341f56a9092abd0facf1a44592b6fa66a919e51ed643abe999e487a0e9b94160561a3a644852d2d53e1630f679564b4c14de565d8b5b899214790dac992d4909634120ea3cce8a22aa0ad260d66da28b5f24b5351ec6b925a5ad3327ea399e83d068aa50df5c94557aa69b1470faa3977074dd624de424e53260851d3e33992df2fc27d2b325bf3741d722e5254dd0e264a384cad4b93153e51992df1beaf4d9474dc1856aa2c1d8120e8152cec33e1e6f858de481224992e47d31490dc427d5e3d9a6658cb2bd3367c3cc92ee0e19e95c3d0e05aac5412a68a14ab1186721a47d9099260de499ad619f9958e8219f45324b990b0260e7499b142bccfb5b36659765aa670fa394116abf31427d2b9db7e6f13))))
(br 133
(br 102 (k 8 20 0x30445d3f4dd7e22e9e8aeaba65be53d049893fa1a6e95cd4359662af63a184f97ec0ced4f9b88dcdd2514f2f183171fc4bd7e772870f10f9ba5eb5a868ba7c8b94597a36c709fc5f5a228b228ee227ea731d179ab7e621e4a355d250a198b7ed21bf2509997917929716f98331ac89fcc5371559d8c698b1ea21468d94192afd0f0eedf28a5d66250d318db1c5198e6fd65b22fcc745ca8b7c43d4e5fb0642c912f98a4229e2e87b6c9daaa9fa9eb388d95a81234a915a95a373505398e99979469291731e364d5bec99886fb24ad4d642cf) (br 92 (k 8 18 0x50d4f36ca32ac6db5aa48265becf36d1b9acc421eb198f439a8686aacda56b1a0463a4cdb14614650a05bf7d2c653e568dcd662bd045d0249d3d59aa8c0a049336cb5a36518bd6fd54b3a6f9b988bf46c5eb7ec7410df4d6c6959416db04409266d840b7cd35eb4425e9aa7b0f1be5fcacad90b54126a71dd7e4b93e2b2a0a62a305725c7743d1798855cc6a249682bf0a745e62ac93150e832f1434ad3b4c443ba93b5070e2f53ba894345d2b45c85be0c7415252109dd565e8ba564be1f311b690e04546624ea377722eab9514b65f6d24a97a374510a5189d4cd658ec91025192656a6a26b312aab1d057ad9) (k 8 19 0x55b7ca727cd52f490855543a09b226ab290cbd92c71b617edb2a58222eb8aa4d130468982795e89ba1e8b98e4dad6bd6c8bd17a95956c117ad94c848a64db33eb21b2bd2ae6a19ea745cbd14eab116a925e65a366f9836317e9092f43d464e8bf25d0f6c9820935f982a76fd3c2a4c72765e3d92f519824bdbe53d37a18bf31ccf37e373b0c128c1f5393e6f868cbc7f37c9f63a6c519664f8cb37cee14f5fa8e6e2cc9f6384fb1cdf4d92c177122a55d38855942df45cd142853166391478b928df2f58227cdf31d365505f982df17f3f43d4e4b89932d1b274c137e2e2a24ecbcc150d1b9b93763851a9cdf2866ca7cc74d97c4b99e4e9826392f6f9a44b94e4e9b2639be608a727c19d513065ec746cdf4d9cd9331)))
(br 139 (br 102 (k 7 15 0x484c1344135c0ae2991331b494ad12299b0692143aa93b2ee9e8fcbd5705d5488a4095a38c945694f1b1594bd33a1a6aa488d2c74392a3edf2ae48a666fb0682505532869acbc566862a65d56c9456c6c53b04284ad5d4815268627e6adf17e4d45d54d715691b6d9882ea6a50d16ad17ec1182df90b244d48d84ce264a6fcc483d659215a8d9bec91bf7b0c9b1ae33534e8217335135569166fb2642cf) (br 92 (k 8 16 0xdb098abedb2cb5b390bf4091a548c111aa2ab57b26d5f4e4996dd04b1a1e9c9314c88dcc4a094290ce59f3526268a4226b3124463d04d3364d11395066b215693936d414d6365049131cd13660e34cd14c93d4844e5564ed7b3153e4cd6487a7335205bebd15a4ca0e96a3610a3cd644da768d99e215572f04515d2fa1a6a46afc2370e62a6accc85be484909a283a36855db249786990847ec69dc8549242c1a5ea4ce66a26aa09499dc84d1408bf5052f17721648bf26db6d5) (k 8 18 0x1322665e2663636d2f6589dafc60c84b4abb2f36da12366f9826de5460a5e576c69c8df3071b59a189932cdf629434bc9d3653937edac95944f95631d325696a50a4232582264c72ccc12b71212565cadb1c8465b25521826dd0cd1b28c115a65a3696aa6f658d1b5ed2d3f85d98ec9364c14689f324b3484a162af44bccb649b236ccf2ce979b6c9a1d0429c91988c723c2654e47cc5826885398f4f4bd3f37c87a7e25ea9b0432d9b87a7e97a36bb5392f639bf3164854cc49122441d764c52d639316fb253e2a4c1344484874f92e4bcbaa8b21255be60b255630499262c934463d15b63253536daa9b))) (br 108 (k 0 0 0x0) (br 106 (k 8 16 0x2e4b51a3072bd392722863f8c1156df46936548df629a721176c9064aacb36f99ed12da95ac23269e36e7a9bce5720ee9ea6f390b915d37a1849ae5a628256ae6a254539608499b6acc953354c84a19712a4a7a646dae4b4a8a51ceea2515515064229f6d26d514ee72d1578d32db3928262b244db46272f2c6b888fac2ada86a4a9eb94ec509831326c87a7e2e63e4da5ca48c12a6564dd5e7256d1f1074dea64de5e67d3ca7ac69b177a1aae2ee0e9b93622cb526d53450a9c3cad5c55b2ee0e999072accfa7a3e0bb5cb12b498254d4e6f1326f3b9086941d370df458ab4ba0e5dae46fa6d9335) (br 100 (k 8 15 0x9929d5d4cc4966e494d183cec9a8bf4fe6e152a89724dcee0e2e4cd8fd045c89dae45db351322630a6d8e31c7f87913334d1838a1a6c66c1d4e44c89976b95f81c552991a3571dc9d31cdf1526fa9c558ee839be2b58f1314e6f891274c72a4bf89a1c226688fec7a8ada31e8637d1a26289b1c799a89aa26c74e98ab92869a9434d56d988aad0d251bf31ac861d25cda9eb3aa535286a7acf41a888d1bf3590b359f2f) (k 8 15 0x234d36b48131662286b8cc5b64e50754cbc58e8633456aa2b990a722a59757d43205a25444857f3733d07182688a94c8fe1829931d3658d5527cbba18d1af8ba2a49b2634334cbc1732f9093741c47a0e63cbd828d6dd042faaccc541102a0c84264ad37d5731e628d8e5722265c95f5115e5cd0da214e998ad28ca965cc550e632f0b997c8450e6241e76c125ea184dca757cbd36d10ad41ca35c93250d7b9892f41da222698cbca1c1d83416daf43a97a668b0aa299142750b516b2b4ca36568c1d5ec7311079cd05215c96315733d3fb194618e5fa64b5878ab96b0f60cc489ada182995c8c13ace49c8695055a5e94658d0f4e53b2f582504a74ccb554c85b735))))))))))
  · exact (br 136
(br 135
(br 107
(k 7 13 0x9b1377b5ac8b1ac37d36258cdadad635ac46698a54843afc498794aaccc726c66aa57a4c4972424aace66ab44d57a4aacd3226ea1a54cd52ab2282a68bf5e92b2529450e628ca4f1d0a54d966cd58c2c56cbb5692a2ec9e9e59a11e5ad062594343aeca991a8b262b588da1ab624b3d4a539a9935939ed7a56d9317)
(br 102
(br 78 (k 7 20 0x29c569723882a1298d928b6ac3352a8ca3a828cd50a4d451b2935ba98a26a92af4568fac92fcc4324db26ccb17abf98ddc92b4ab298a255191c47d3db5a2f4be47d3449a161fcc54f97e29cd15355613eba9e59723daab313d329a262a941527b1accb4f86b26d0e4dd3d345b707) (br 60 (br 195 (k 5 9 0x287312950729ea9a4e5763216652ac45926285a1c9454e16a1c54a19622cd074c6333d) (br 186 (k 6 11 0x8591ab6a32114852e5199aa7b310959a9362e4d5474d1858958cacc5d9725993653c54afa330712aa5) (br 213 (k 6 12 0x25e9ba96a1aa6294b341f33251315de9eafa86a594a2634b506d2a9cd497a2f3d11e5f90b6f9434d6d229cbf216dfc094326ef629e9627c8f29cdf42ec715) (k 8 19 0x654a1a168c94320f4b54ebb250a541e4ad530297aa6afcf42da9ee05655f4b6e85c96b662c2aee52cd454d3750d195064a6a8d59e856cc66bb10ad9894a4a8b3296325b4d126335615652b79d929198eda42b5b66a9be2b592528ab24d725e91726d6653c540c7a1a94b341e4a1b7251d66256c92a5f074c67a043a7c8f5691a5cb6cb12f420a3aafacca59a89aaf44694a56b54db3262b991434a5534dd615064a392d6b6331615772966a3555f54e7a4d49aa829ec749eadab0b0a92cc483dec4f6635749f32504b0d0d534f48394f4b14f574ce2bcf2cacc9aa52852d054f54d4320e94a5697a62a1e655d92842cc5192542c4db98ababbae4a59a9414d5432869ad5d338a88bacd5b41d314567bbd)))) (br 51 (k 8 18 0xcb36c42d6b56e628ea1c8ea7aa9e2ca9a8f7709f65cdf34616a3d3c5390e5fc9c29ea1c94c534236d83b6907351b662cf6625adad18b2923e9a27cdf32c64a9e2a36e0e2ac7b4ac4dab74708caaf1662c5d676310b55e9e98a3a42d43466ba2fe4e286b398b4d16d20db19a8653264a6290b23cdb3274a27b35496bb311be6594f1525f0713651d5697a56b3b1f3c53c47c9d1950e4a629aa4c52f8ea7a36cc98a89b4ac46ac50b13edb35483075214c5988f68a92f51d66ab0ad1f6628cb26c7bd12f50d0e4beee42e9e29d1d9392b50ca1a9aaca9e476d3311564f99653c555b41c5355662acec7ab16683a62314a7aa62a156328ea5898b311b66a993151b643c1ca38c58bacec7991474bd36255252e66a1f495346164dd2b8c98b75) (k 8 18 0x5cd04a082aab2fc5ca3a68a34afa166512ac92628ec64c515a4f91a5c84a9729f5e94a2148d16c655889f6a83f9be9f15a4ab1c4768ea9a2ea7648538f6b4a9a529fc5b5585894a629b69f18a8f10664b1ccb10eb5aa68ba9c43a2eb30d12651e59c7f4dc8cc5dbe27c95166b10fe48b254eab2185390c559965995345d4e7f14e5b31c5995653a4420d2163a2aa90685ca7ccb2ac51ce6a714e2b1726288745c855594e65b7c478ab45d4e5b1625e95226c9529d9241b1c3147f4f91e6589f5594754d175396632c4faaca9a2ea72a8a72d8b329c8f3098e2ac8ba9d0a28ea72cce6430f8cb29c2353e65883539cc2f4b15396c52a0ec70bd32662ad94a3260e29cab8aaa4314ad4f99659956478c9538c936d8e2ccab32464b1cc231c8f2d88f2ccab29c3153e4794f154890c6363))))
(br 147 (k 8 18 0xb9979b65fcc52b0c0a62871f497a4483ae562176499568731cbf2e5b621d921665d9564da3c7f36c549365cb1c55a5e4da9c989a659afd7a1222a9824d972b136cc920e3c982bd4a8b1324ac8e61a2aaa1e62bd1627d17a912e53a0891ce5ebd32485a5eb152c944b91e5fb145f9b62fd5b5654d4cc62d93a9cbe4aa7860e82db57d2f83851eb6bda4cb397eab63d2fa1c742acbb42ccb56e4a95a322eccb36d2e12ead304b12acb35fa0ed5) (br 142 (br 109 (k 6 13 0x2168c98a3169f31484a7b1f3d29f3917743b2e31d733510e83a9f5b2964f6429ca6b5318a9ea9e59525454bd316628cccc41d7ab89572f) (br 133 (k 6 13 0x1a3394d45fab21be5fad76731d77a5ab605ce9d6bb3aeeada1e9e322b11be68ad74b5668f3115d5ae96a18a55568250e6b190bf6390e2fd43c393554eef25) (k 8 16 0x9b53cb3d2c62d4b6395bc392e838c710e649623be1c2c67aa1a4b07af90718731d0e4da0ea5ac753c78c74658741ca5a0f5fb594b54d5b5554f41d31bba7c9a87927d75263552da5ccd57a1e4d315b43926b15298a52d19484c5648b32ec55314d332dab4727a2cb43989699a91a57c7552841cb3439364f98f8b107929352359731662a1d2c1bc8d539a663a976b09f5dcf23791abb059a1f16b5afd7a18a92c1d3d6a94326aafaba41cc5a9a8725296b3aca9cabaa1cc5932f1a6262a1a1cbfb38eecb8ad295254645288d03c7f43936bd09b9898259ac497a9f8323226cb961d7a58d4d4e2d76757d974b8c548443aaaa7a42bd0ad2766268ac4d517b66d4b5e98a6acf459d0e2f67a58c668eab))) (br 152 (k 8 16 0x1415856926ad690a7930e69d755aa68794eac409956a9b35614a952922c92160ca974bc64a7cc723d36db0aecbe864dda650d5b52d4f5dca7cde1628658cbd366d8c5b6e4ccbd752c4db1476359957696555995765e5057dba9b6b91be859562b4b997a966a22eac9b658c969abd05597b252e4916dace50c4d973359797ec50d352aea6294f9a8aaa7c5b66ac2aeaaad04489379ba38cdd1cabc18b1a8eaacd462d0e5e172c54d5b64d49158cf4628872b22e67a5fc5ca190e2aeb99acbc31d730b28630e60cdcc78598a9111a20a16bba6d7a15a62a942365e9b6489497a97a6c7f2a50b173351365cb15b715) (k 7 12 0x1a6b350e4a496aabd26ea1a7aae869d75a55564ad50bd9793e8b8b31ad56859b7151219e93dae8c54f66a0a99e9f485acc60d5460d0cc592a6617b5f42e562be9f332b1983171164b97e6f9a22cd4eab1565ec2e2b4f))))))
(br 100
(br 151
(br 134 (k 7 12 0x44c7d2264a94e9126cb1c9c2f4a72550e48b2631d3631ca727d9ab318e4d54e37d3517a4ec94d58e8c737ec621c9b29cdfa785bce4d357d252a6a3cd529898b731caa92aa79db04a59394cd4f50e4e14ebca9e6aa4b5515a469ab5d4e63a4951d4859b070abcd462ce54351433543a9a8b255754fb483a93a5ec9485a8f451365b59b353169731) (br 98 (k 6 13 0x4c51d13b52c5c24e5454617af5131f5219290744c9d99a2eb716e5487745d4a26d1d8ab7c454a9255224c626bf) (br 152 (k 7 11 0x11329463a6cae84d94b5d56a6a14b5d2a53a13a699b7452da69a169add452922e2ac75d5ec94a793e594a52eabd2ebc16b55d928a72ccbf14b6397ead9ab344d846a254a264c72350718e9296e3791655a6d5a4d50b5b52566c54468da22abca8ebd5b8bd698d352d4753d559aa871d) (k 8 16 0x24ed55149d8db152ca9a8a522513a291d30ecd8a883a5689c754535515aa85752144eaa9cc74bd51452a3b15c8852a0e95c741975583a6b27336f2ad19a83d84548a1af49d6394e1f5be2c6609a6bd354609a655ab49d069a86bd6355d63a2e83952a59d8488fa34e8abd1749d0faa2ab453a2e50cb363a964e4ec5296faa933546f2a1d746083fd754a189abc12aabceb40fa99a26d22dd93599825756952d4f5be0ebd10e599aa4e8c737d4a60cd63a12a9ab04a8a9e9da67075a6260e25453b52d412188bb1cbf27ca73c9413388eafd16b322a2ce2e4f97f4309f2a57e538b32a2c3a4eaeae6afa76bb838f66f9f59b25))))
(br 111
(k 8 18 0xd5535454548b85942513476f22f28994a94a9b3b16f33515372579d3e83ea950944d1daa8cd2764fa2e858faa56bc9430585535078e913475076a83692b4d23b0766c6485a6a51d078e91742c7d2254a1d46d214236a91e4bd214b19aa8a8e9c492aba85a3a516326514e5f9f59a4d4a50e2cd8acc441d2511741d3aa3475672174b52a2690845d46a54752144cd75e86d28d215b897116a312e9d2a57ec528e8d933535254e53541e3a476c64ae9e485254ce8a28a9ad2ca32fcc598829e8f314655f41d9a54d4560d6b5544ce8b5f53e270d)
(br 95 (k 8 18 0x46d7ab6c54929254d56660839cd49ac966221c918aa9b0904a9537557d335990b2f859c9456cc62acd2624b983131824b9665e8cba74792ec33976c112a9711b9d956b317b31438b32768d9968715258b6ce611b0d4746d93a8db1460b552212eada6260b6c8dadcab899252cd4d4d492c7459b153184885acd9b270b36690b84a2619b3b17adb42e4ec70871bca8a429f9d845d0d1b08ba1cae16183434cea626a90833916b35e92b2512b1524a9990b2de12c52169daa6cd9b89ccad372574315146d3e1fc9746d0f3b18245d4ca89825dd3b95af64eeb68dadeae4ed1b2363156eafc2d5393b5c44cd79293125cb3535356290944daa2a2ba8af251171911aa095328967316684faa6a0cc48925460c9484b162b17) (br 79 (br 139 (k 5 10 0x35c52cec7d62a6235d6284dd424b9f644a9568fa152ad988b329e32cd2829299b21) (k 8 20 0x33466c349493952ebe13684b6c8ca5486ac457ca961e4a8aa9aa8a3a98a32cd18a2a62a9ca328eaa34b9d9314a521a38a0a973b4253167d4f51e670713652a120da52a2aad14a95668ba94a48c95192430922aa6cc457ca992a326a8ad8ab360f371311aa86ac4a34860eab94b26cb14866eb721a24abd454c528ca529d2a2b51d4d50d5897910954575afa829ba0f2516683d8492a8a4a9f4a0cc483c342a4b241cfb1966853e16a9a8f555048acdd0790b5cab)) (br 167 (k 8 18 0x50c4b98fa6ab6db24d8321b470b362d4392af2b09414de6262c5c13d0e25c9d2f4b12eca36da8e8b92615f4da1d273156619617cb39dad68754c4b15d1724cce28cb10a3315b636a5c43a2e62a4eb332cde24a98ced172ecdb32cfe23a92a1adb24a98ced4745d1553c1c435314967689a6624b3b36e6e282c1abe9bb6e4e21a870bc571bc93a3931585258bb1c5451b1ee7615e2e24d67484978584de8e930b3316eac190d5895f316ce90cec9898b172370b378971fcb32a49091b37c2d47146afc5c7e46c555374da6aa8cec4b9630b45c9ed7) (br 175 (k 8 17 0x44c505294e54b50d0944db6a38972ec6f9da2f070b19da7294a12a1a264249a9338698b1359cb1938a344cb19b9098badc45cb75189da2ea32dc978988bacd9a0fc899ec89a8e8bc1cb737b5c476aab08cd36c8bdd54b929254cc6145e32475254ce1a5556119aba9b6a5c9430a668bc650d1fb1c22666a12db51d3b45e0e4950944c41e26b3963272273745d6e25493c9533425176393c0871ed665dcecdb45e0e50d274dd6b45d8e2ea51acf3b24f0b45dae434a352d6e7f) (br 183 (br 47 (k 5 12 0x29ca3ab655a7685c9d371fc4c47d5398b171b6aba96a1a8f071a663946d713724b4190a96b7) (k 8 17 0x2acd72dc93ae669b1d4b14e5592128d6f3719a6a92ab098a8ca4b1726f07276475b655862c2490a621ed6251c9d6e13153c9e8e1b6a72ab7f1ac4721a5359b674548596f376393b2764da3645d1c871630b2dc5bcddae0a59299a8aa9c539168db5cc5146b78b899a969badd6b26299a6f4745c9ba96db839bc8b9a6a59134642acf633a3698c9cde9b8cb36c7b1fd178393718b094744dd41909632745d6e0de9b126a724262962b728dae1f22e6ba2a528f645d378389d9b64856f2716ea3b1ca3a165ba6ed70cb5396b6396f1726644e6e93c1cde2f1564c5b61265d90f4736d0b63a6e06f6d90e41a6e4995685c9cfe19a8aa9e2e4dd5752d4345d478392718b0920e9b5b8fc5ccab9390b9b9318ba0e2fe36c7128d4f2718e62cdc495155398b170a393a8e63a2eb70b15bb5c5ba2ea3c1cde4f)) (k 5 11 0x6d92655a172719b170539525db6c939da2e9bc1c85a2ed710947642b7))))))))
(br 105
(br 106 (k 7 12 0x899fc588ad84a26bf0b7849369f08ea267d1bc47493b4a2b255b89b4fcbd472268697244cb12d259cbc5e966bf9292f2fc60ad28f25e822b42cd5abf2e4c584c9cb49828a9661fc6f425274b89d5f8c55d5194f462c253f1707f1bc8f5ba8e296659122cd2514c7d5ca1a871965dade5e21c5bae4974262f07) (br 88 (k 7 13 0x12f27cbf0cab493e42a8aa092757d0714e63cbc8ba5e8e9369f166282454ba42bf92ab44244f87aa0b5c9b569728ccd49797e8d15fa3a4e2ff2741e4a4666a2d2574f2a0c965e25e3cc95194fa9424483a4c8726cb36ba5e638598f69ea3298b5d2f31d3e35d274757ebd05154dafc9519344a793853b047b2ce5e18e53cbe0f0d) (br 85 (k 6 13 0x125436b2436269090d2f45e93a8708932cc192a951524a5eae65ea3915274bd9badc1772515a5da13155bc5c9f) (br 133 (k 6 11 0x2825ca4e97afc5493a4cb1c4dd2f2764a8ea2a3452f86adc2746baf5599ba8e97a7c2b243cdd6e2644c64a56972a2a6ab79789298b2f25d67939aea5) (br 94 (k 8 17 0x11393a6eb7136a58439267d2769597725344995bcbc9796629491274872cc8351d075b9bc1bd2f5bc5c21c5d93d13978a5cbc89a5eb783810ea55da26b78b9fcb3a2644d1597a8e2d65dcbc52d6b97a8e93176a5ade0e8f04495a4d90f2597821e5f254dcfe2992f4782965f252b50751cde2949b21d3244c878bb1c2ccf62f91e2b4a55bc931262f0fc5f23cf227831cb39ec5c8f35852966499367f0fc4f51c6f20ea3a368f438875bc8d22c43916b7a645ba3cc72a6262768f90b5c474a509b4ae4a38b1e5e29452a424cade6e276b5cf44f66f5f51c4f27a45a8e8da6e8728f216b89790ea54844dd4d4c4b321e7a90b5e2e9f12f59d174dd2710e624dd27ad93749d1da692713f1709f4ae632f2f812d3ed74bd274756635d1d2662abf) (k 8 17 0x98c1d252fc90c9c5ca4b2f0bb35d0e4be2612f27eba7d3c9170fa36a7d2f9e92b27ca94e959a68a3a27072629297268cbd278e92f2e4899aa9452a3429c9997a269097e1693454a4897283cbc97a629da971312e59952bf4864a23abf52ca559e9a41cbf4bc9ba2e83a5f259e889a5f259aab45fa9690a0e152b99799f15a36ced1d26e47a5e87172568fa4f9127952c5493a5e838a7304d146897c94a741d3b0d))))))
(br 140
(br 106 (k 8 14 0x4944f8ff3b44c94a262bf3b5bd37a09530b38e97625d3e41cec668835dcde4a13bbfae29f51d6f99c1caaade226b723c972ae4a2ce6f23d1341e6727196273134ed272e56e4b89dcf49aae48394a598de55b353f1719a8992959545177255064e49d133362ebf0b398b5b2aa92a7aa2accc1107075c8b4cec4eeef4b2965fd779dd1ca3c2d2b09f9dc1e3a27a22ea39e5714f8ea95a3a5facc2e33d4fa1a469068ec1d9a2bf5b09d5bb051741e26df) (br 109 (k 6 9 0x13157d294e4929a2a0cecbfabeb7c4c5f8d18685e9fc5eafe3a3458a31d5f66c9c9aa4a41d3166cdc62a6a9299b17) (br 91 (k 7 13 0xa1cdd1744c89c9c1e53ed70a0aba929e60e938a3b7c4957e58c9d074ec74929078e9911cc429ae9f4e67a24e6ba0e8714543b7d3db39911cd391fc4191a9f262df5182af1e8f24a8ea6b5f182df8991d4c57ebd17a41d2799af2306ba35d2741da21831d515316f8a737d3b0d22e688d13f91e6f8635756093a8dd7c7f22e9f37d4624f1d35d7ec5) (br 88 (k 7 12 0x655d4854d44897249e3aa690720f3da28b926cd72fe6abd08f28b0737c9f2acbf5ec9460a543c89729cd749c47a4d0b8e8974fa946b947838d72770767d1e41efe35ebe217251d53511d83a35be22e339643da0e4d24c9290a7d4f883a3d7f57c9342c9f41851d456f93f310a76f93eb309f59a633749d56cd16f57c9f6b96f5fd5f2de932665392e9f2560e24cab9397f0d) (k 8 20 0x19adf146478fe29cc741835cc741a3cdf4393bbb887b593b1fcd737cc7af841b7c5f29641a3c41a3abbdfd6b24e6b90663d7d260c741a3d7f0bf96d4e9357ea635ca71ae294a359d068f14641b7e2e8585d13731d072c972cd03ea1475a2a4a9ab5a5286ba6238a14c74d4a59e9e483abe9b88394b3d41a1c4dd9a529069519aa3044a0dbe1be49a86539e48b26e0f4b4f96f14e8f14e52b1c538f289b5cafa3a41cc757e8e87079519ae59b7c5d9469ea6a41c5c3c99a3349b4a946122dfa5a7cde35c53b1c4ed4e51b7c518834dd4e29dae638a728dbe871471742c2c642aaa62c1c8bcc67a4a9461be8bb6a852e5352559a9f468674e44c59a5ca7c13eb328b3166843923478e91d23b315cb7d275593749c6ba2e891ae93a3a85acd7ebd)))))
(br 95
(br 165 (k 7 14 0x42d3598ab6bd29cb494e99aac4354d4f63a4f6735f2735716f2b1aa588bb9633115a95c25135b84b25ccb0965e9aa58ced3e5589acc513336a653d250a1d557f92ae42b56e589ab0915a6ab35398588aae5b7370b14fa166db1c62a1a5564a234d52b4c52aaa7a576910e63acc31e6a6296b496df312da53eaa62c563a2df1d30eba843a6ebd36cd545a371516e6ab057212b4766259af49bb559b2f) (br 155 (k 8 15 0x6b89aa4b094f4d744d8ab7172989354958adb1ae3e96698ac42ab315a66a2ea6bcc64a49535a6892a44858ce45b5d3559a7abd09ea6b0935c81212ad5b92a555292aa551e4439560b8de8b10b46eaabca6a2a75550d394d66213595dd59946e76a2ae43c8ce4590b8db5d7a1779946c8bcec177414cd1a62cc5b71509192925c3a829984bd545a52f254d44d52556adb852768bd6c4eacc62a4ac128aa09029aa4b1584a7a1f4358ad3e91a9ea5ca7c54c15c89eb0626d52621af311ae4facd7a27c99ab4569764facdaacd) (br 170 (k 8 18 0x3144956eb38c1538bd2acd543c748e9875d51b2562a60ae457d935b94eabaee5ea6313109a19325753526a27966536422655154ab64a4a85693b2356ec11b69294e9724b4d2cc5ba9a59c2e1a16f09628b923495434c5558c11824e8a630a5cb328709505aa13b252b6a7265414c48dd3446d0eb35ec9c6d97a25d31858b3af84557293a26bd304d5182db97d3c15a54a1c732e5096da164fb1c438b3ced5311362ebeb7acf2b56c9dd5d6e858b925cb36a85e9aa60ae50955b7c42c6f24d5a49d6624f0b54aa6276a9c9c506768dd5d6e2dd1b42d3ed7) (br 180 (k 6 12 0x899128ec945917a66a2b6119a8ecc48ba5e23aa6b1656b08975e5618984255a62c9d1335c5698b1d175545ae93af44757a849aacd92853d82a8a372737c6f8df4bc4ccd35e1b5f) (br 185 (k 6 13 0x9c9af174752f37c6bd3d5b49c53c979399a6bc345699a84a3a5dc946092f13212899439388a99b2f53d76226bd2c5ae49e3a44e7341) (k 8 17 0x2dc979be93b545cb6cbd23a93b0a6b8db2dc45aceee18ab3448c54d53d60ab6354992dcdb8a99422ed536cb74b86b92266c94d54d456c814d58592c7450f224ac348e9af3d598a7a4ab9334df45c4750b5eb5e2a4353d2b49560826aad1964a4a8d75b49586a7ab30d759a242b64a9ec545692ac1d29e45349aa9a669ae97d0eda22e60a5f435c8a1c554db0897306261af15534c14be7a1aec8b061a8d262a299a848c18994344e4e2ac92a7a59b546ac54cd5d8a6c9d2f95844cc5152cc8aadc5eac5ae514df0c192973278e893d0d2b9cd048ba26a190d4756750cb923a6bc94849aec2cf58222e6fcf543ad8c1a691d35c92c9d662e51d35d611af3d4962a2cd2f3048a99abb1272cd156357a58b5d1d4e6837d))))))
(br 85 (br 165 (k 7 11 0x594d537dbd130a724a95da5158e91d4e50d9d8449969ca944e9829b246625ccbc17a66da64a68972304cb2f4b33361a9e9374ad0da685296e58c742de3a9e828952b99aaf4489370d16251d6785b3662df) (br 170 (k 6 9 0x263254f45cc54d513b51513af9314ec68ae51397cdc4965e4be624bd6795a8e10960ad2d54545c94abd9bb7c2f64aa2a3a6a95f53e6f27) (k 8 19 0x6dc9cc6ac69cd5c45d395e9b68ead69da574f51c98a86958bb2452b92a7a8acbc4bcb39a996a195393cdc8b832c7f8bd3e6e970c529d3125cb35ca1226a38cc54d2a562426d29f2ce26327b78bb58d39ab93d4768e26259ab4c14f49d0b9495129eaf492a7a5cb5436c91b1977154e65e0c58ba164c4c537dbc26c87988ad345722d289262a0aa715355454f67689cbe6eb70529828aae4959e91526acd274899892f4ed1d4ae4a354bd3349ac554d0cd1ab3d514a52f5155c9123359b4ed17929a2b30bd1668aae676979ac9dd9c4d57a8a96f319b84ae6e8ec944d59a8ecc6d286b7c9c91597a9ea3859a3a95a26b79389ea9a49d13424b962acea18b959ade6e33459ae53e11d51d2b5c9964acf495c9466a9a2e4cd598bd35acf37435bf5f))) (k 7 14 0x51c92cec2ec8b32d7229eb99d96d4d51584c5c9313e599824db7d270f24f559109629aa3fa8d13af8899469b4ac5196dbe14abb2e53eb742c495353564e898c53569e4fb6c2b69e4e93e6f89f37daab1)))))))
(br 134
(br 133
(br 107 (k 8 14 0x1352043c89eb71662fa2a9896eb3a4ebf57c9097e4798e55d1f5b8ad2a4b7498abc948b2d56f57d1f2dd3ed309d4856e6397e5a966549262dd3f1925cb591e2628fafc97a58b51f4d124a60a428daae8fd2cab8f64b9835f6986092e98ad4d18cac45f96257cadd2d694549dcc64a2d34f1671f34c2653ba7a8e8fa7cc72fe36296b4d3d5f30a92a6b1f2425f15abf6095751c9f47cb12fd6e2dc5aa5c95a6ac10959ca25154c5bec9) (k 8 20 0x3256f2f46432d32077a5b24a5aacbf192568b716f4b48ddcd32d36721e5ea7a8e1bc7d25ea3a9f4b0b7a59474f9569b21d196f869cbd8f3147c2f4ab1356093e65a1dbe28d2121ca59931f34c56450d1b4d9474b6f89e2e9633f5b80b725c7741a9265ddc6e2dc962d67625c9d9554cb2e65dbeb72fcfd4f16e5dd6361c96a7c7c24b435a5454e5358fa1d7e232698b364c7c5e9b664d1d8f1d16613f3f52c5e93155d1c55ddd6713151d1955996671ddbe37d0e5551958d3b092a3eabbb9dc2cd3197a3e875f82665e6fa3ec9284bf63b340fb69aea4a5556a43887698db1aa649625ec94b69064a89dc7531929f42a2989832548a9eb9891afa644e525488559926da46be2c5a627e4b96692a46ab5d1666092e4954f574b325eaa2c4b72f5a68714f59a7e98b3466ad57e2bac90c9afaab251625e90ed33458f27))
(br 109
(br 135 (k 8 15 0x26edacbcbc4ccd12d52e978fe5fc9c4cd873464e4fa1c93aae8f8bf31e5e4e53d4bea612ec156d311dc8731cd54be8f132622d67a99907a98b1ab3074c52fa3b354f0bf53eae16a63c9cab91f4f4d93115b6945460a4a629964798e9b11eb5a9e929aa87898a796b314559b350774950714d6594f928b583a5c7f27cc74d892ada9b27a98a4b5128f271ab193e86aa5f331aa979f4610ee5fa2cd14893549cc766875099b066b390f618c7f61ed647c948ca4ed513e5dc1d0f1d) (br 140 (k 7 13 0x1311064bb1e4e6bebfcec16f3b536be5386f57edf270c19dafc1626698b099da66c727627efe4793b5ff1eb79073544192e559fc9cafe4f1d13b4fafeb791b6396f31d6e94abe93d1c52ca3cf5435145fc9d394ce3b1f2668f97f35) (k 8 16 0x1371d5b93f2f334609311e49d30460a629b8e89b9dabe898b750d6928e9b3350921266cec97ca484d7e0e129af90946cfe3051b44e5eb73341f502a79384251394adc344c152d6f1d4d63eb52be2964e6bf3b0b1afa8618a9fa3ca60e50cc557c52d36afb1c2969b83996a1b2ec4a6aa797829a55a25074c65e20cab3f8c3cbcab4d69ea729e970497366f97b1c5354717c7f4bd2963d7e4e474bb1133366a94a128eb1c94a3a84a7e3ec91558ea6a8a836d35354a49ada494843a133523692c7529aab0429b3baa8874266a894c64e266a7a132724e8aca425e6a8ac4caba373bafa96081485131d305154c4608faafa2a98c4e5ebf)))
(br 106
(br 157 (k 6 12 0x4a424ab759e3a7d0b759c678ea45133344ccb526d6e1254dadccda5cbd4715f6484bddc2ad63afcfd4d5f9092d5a62fccd4cd098cc9c8482debf292be27f0f2f64a961665ac763307) (br 151 (k 8 15 0x3057e50992b741cd310f41e861128db7c60afca15ba6a27d2569a1c196bf4e521284c95b8bf5c50f486864e5a67d27e838954956d525213f8df38833c3d075489fd65479ab34838b148421d6e6fb24a18e85aa42b7559a69b069a869aa1ccd55d7e34e0f4f12192a662669293266aaccb46d7e2dd6a2ad1b53cb526da666c9b32d1e2ecd332e0e304b362d0732e1f271222dee2b08872acb7608d7b26bf47891335395667e57d298aa3e19aab24c87878b72a49b28cb543dbf13) (br 154 (k 6 13 0xdf2a23b8878b38fd5ebe4386f9dc8aab687a9b3423adf43d9aa7d1cab94fa392e9b44c27ea799a43aad7f0915619aab5fa8f27226aba8e9f89fa3f13565362b45fcfd478485fc242c612b54ce4eb7) (br 163 (k 6 13 0x4fc64ab30743c26c48582c92d460c65be4a5434848ccf60e19b1950cc587c754f14b94864abf2983895b25196fc245bc4c55996425194cd6f27) (k 8 17 0x8727e3349121ebebf25c25ccd1824ba1e3adf19a25e7e8f9334f61e839074cd1f4d88fd7c6fa1c4fd1b59997078ea7c99893a0f4352c4aebea5cfd838491f456261577717d13133a1a3692c9c2bf434ceef1f0ab5fa260a34dcfd1b4ad13afa3edf27e9ec1c4cd3daf94b8f8a1d7dbe83e6c59a7eb39778fa4e83e3e3a0a5b05935de3b1f55c94a4a8da67071092fab223abf2c559bbcfc4563f13b5adc1ee7e8390f4995d4ce4e27e8fa4ec934d4b4ce1223f4b4f62612f0f2fc5f9bf3f12e43acf1f0bb93689cfdbe4cd3d2ee4da273f8fadc4668699a7287c9c4f9964f56f078ed4c21d078e8871bf09559551778fa0e17c4acab4257f779fc756e41c4e53347d0f5f8d690ddc99a7e6fc244e5338ea1c4fe3b63a984fe3ab70b78ec1d3654d6741d5fa785f92eab41c476be2bf1d69afa42533496aa8cade4f4d)))))
(br 100
(br 151 (br 142 (br 67 (k 6 11 0x1695d5815644cd4fa6aee59a0f2113a6697b2551421e236d3312acd4555754960eb48d317a46cd66265) (k 7 20 0x4c453e0e4496643c5bd29a5a1f8b0e48d988c2224bd234e217a59adca715ac760846b05022349d588b75d9429b07b17ab71fcdf0b153a7d6a252168a2c197a4c88a32c84a1605795a450d66aaa283bad331929f42764aa28ca1954546899adcbf37da1604a162a4458a424d662cd)) (k 7 11 0xb71fc9f29cc734d4b14b5b98e152b52b5be17e5bb14bd4889b3e8ad43cc45a96e699394ce2a98c4c89933496864955f549754945d28cdfb6b34aa855a76aed550f539075344ab06666287d4cc7f3356b27)) (br 154 (k 7 14 0x3367e59ad24fcb358e04a1127c0b1263581a4a322241b4b32a88aad2d4bd9cb0437cb735e7ea7a1f3121e2be6fa668fa7c9fa568fadd476b8afa8ed79d90f4ec87d1d1f89933938a9a26df4ed471af3f49e1213fb094754e62df2c298c959b29) (br 157 (k 7 14 0x9f2fc6b90e59866ab2d74f956565135b866963072b7476386b99b3f5f9074e55793d7cd320e5a946a19831928e4667f4b16d9fa8e5256583a8a28b492ca99e05794a6aa49d4316ab298b073063227213a3e99b25514b55894260e445aa1299e06bf1d) (br 163 (k 7 14 0x27d4352d1924e49d5f465ae898992b59ab50b15a9d44f8cd9f8b127d5958ccdaf89fa5a1e89dd457d1924dae4392289e14425995b9560b746c24cd6f927576be425595b483966cd4fd546f8a3255216b89f43e6293a26c5266466629094d424a12963ca26c12f6a1a4f21196aa10f58a963ca26c14c487ab3212266690f58a437512790d556a284b14868a28d3117481285134858b1d) (br 169 (k 7 14 0x1390da4bb02912669c98aa1272a4ab2668ab5a8b5a290732ac4c0ad292a922f4b59cb05210d350d199facea7cc457d4b4667e89a86939071bf094c52744c9f85e89a3e1ecad235be9b2b63db5d6e49c83a3eb7438df14b56d7357d6d4667ed71195ce7e99c1c5a54b4667ea4c7d0f4f91d4c513424911be87a3e93b355729) (k 8 19 0x43c8ea2666c7c8e952df23a84d345f9be47d074fd331463d95a4cdbe56e0ed71be83b346285fe44c548942645631d4fd7c84a4a6f8f644d3149d7a49cfa5696a4fd4b4688fad56252c9b1eca5c25314f852d7356dae4dcfd134c5335552715f84a4f43c793f49d134ad31555391099fa3e98aaf4bc1907297091cc87256d744ed652c2face6b85597a6bafc5d44cb1bbcfc9fc1c5f96290c9c94ad65157a17a9126d57b30bbcfd1fa5a33a713352e3e83e6c95ab699a622d73f59e962c521a2e3c6282fd13628da3e9075e84ba651b91488c55084bad562226b559484a525ec95835f8e92b26d5b52d5927f0916a58c9d31177aa8ad4c64a23e93ac4a35a98a495450d4b1162b5142c5afc769ab7))))))
(k 8 16 0x495330c14c50e66b7c26d6e4fc7c6886fadc9f2ad2f9092f58d3349e521469b37d1f262bda8666c1c5bb5e960fab72aa9f2aee62dabda6b4bb48b749cd741d39afad4aa921245395453f44889b4892a532f59d4f9886fa3eb735d27598b735c2dd2748aa2b308748a24bf96689dc4b1afafc21c9f46dae0b368cbd2747cb55b85f2cd7e4c58e09b4398f2f2de0ed309b33487539a65f83c99aa72728387959a1c9cb1c53966dfa388395a6fd1ca8d7d3e26a31cde4fb56bb1764f9378b14e6997e638765ddac5397e639374b97851e6aa1aaa9387b3f9a646a1d1314e9b1becd55c3c166a31e4bf5b9551aeb54d58224d4714753a7687262589229f16a68ade0e14e5a94659866cc4914fa574713350d5f4399aab087558b63d8a395addbf19)))))
(br 132
(br 109
(br 95 (br 139 (k 4 8 0x8c972d54f5150659ab198eabe5dad4c5) (br 143 (k 4 8 0x1411564f892b053a4696a62c7515) (br 99 (k 0 0 0x0) (k 7 20 0x1131965f2442aca18e9724893eb729c055ddc3fa190e9ea371d0d54963b4d04f29d6192a7b3b4a50baa8d5a08d53163327276474d593d9c6589127d6eb3a4f5f1319da824a5159a941324d52464f5714e57e4f4f)))) (br 165 (k 6 15 0x4a48751c0e5158ea8285adc8d91923355928c12e4651bc689e48d334c516753cc59dad63a10e9da431d5654224aa6aa28ca3b3b51d1f4853150d9227b1da0c1d35) (br 100 (k 6 14 0x475251252867e988971fc8724a9f53c92a2b5f9da8e4c682277195b49db15258ec1c464c54c52e4554f170aaabee38bea390f294fa168bc7c8390792a8a4963a45e2ac7) (k 8 20 0x609b4592e70a40aba47e92a55153513ecd106b793b59d419f925af8b724e628fea7ced475049fca4949aaa6a8ea0d7e0e554bb1424a6831d57e3e23ab78b907474a68c69da6a94d554e23a6aa82afc1d3eb52ae2de825054e4f82e63a4ad0489c5e3eab29a6a86593d5bc74d59fa8ea0850cc53556f1db7abe183534eab8cfc2d4c52dc7f0c6a79fc9c2853e47858a9b3f23c62a7d2e23a8a9ab3f23cb629ab1cfcc3dfd062c4de494b13353dafcec27ec7f0daf57e7698a434729a9e93d234b58ed060e33493a671d31547638558832ad4a295aa1d4ab62adc99a3c20cab9fa669f31e3e2dcb923e9fa948523cc127e47ade8fc1c93b2c16b4d4760e65b3450d078eb14a68a311e978ea0ed58b931485258594d196a1b3e3f883afc5c53cfe6b19))))
(br 106
(br 139 (k 8 17 0x11525293d74a0aba8a9b458a8289cd450e5247e8a90a2617eb728d6b8ad846691d3370ab69131a65fac5212d55a34c6a644a0a6e698cd5aab4821cca510260a24cd268d31a620a42ad2c935328439233734ce349137a2a8290af22834da494128689d266a950a0d0d6944d7e11a4fafd6a524cd0972ac8d5ba8e52d14a1cd66e25c5052f212c513162b712e60a2abf69ae49491399a6a939a6227714857d18290cd494a6ac0ac260c566ec5286909715053a2c59a42ccd0d35066e8fdd48fd9c524839d9439aa8321a693f49c2c762d0b02a0cd6da4ed272864eadb35b293514a62df49adb44fa8e2c4a564a745066e90a6b4da29632d683a86a6a826b549316a2a2ceca2a929dab6a1aeb3528aa0ccca6c9e3b19) (br 131 (k 6 11 0x4944856f27126554c5584952672564955645612e6825a91f69ca44699aa096a065324838cac451e334b33466ad63b3b) (br 111 (k 8 16 0x4ad4725616297194ab9d93b92c64a4972b6a33410c192a3262b244ad3f47d6e166b755afc95a2a1665b983254552155495558aba085c96e62a7d2b20c9fc763255458a8690c951914ac56483390eab12e59a7e9badd7f3526e64a82456c21672117e910a35597eb9aa85199aacb22aaaac2ca6ac90aad7d6e2ce76bf9282eadc9f3242cd6e37afd8b2917228d212c56e2e4b1232c1296b7558b14644aaacb764831a5c772eec3ace8ca3e870819fadd7f0b) (br 143 (k 7 12 0x12a97bb8612454ac2983552825aaab4d2beb58595bc945595fbb8ce43843a9697a9a8e52d67564ac99249e3287232a495a5cac56f1d10eab894a7c8930515af8c153495956a5abf1d5bafc52a4224ab121d21368b234cc959858d34874093753d274fc4a95a4bd3425a9e6690eb33057f0b) (k 8 18 0x5dd5714d58e3ab722a122b78eaad411254ad6eb3a6b3b2c23149da3cb392ab652d7363cacaeeb1d7e87292aa19b358ca9257cb0d56570b44c5590e52d3f9489fcd4368b25555150cb19aadc554a198b355fa7ebe16f35ac9352aa5b55594ade9a2dc8da8659cd68227d3f2873553541a995d454cd13eb7abe22b43156b3554c55fcd6760c93064a8aa568cafc122568c4aaa24629757e5f0b32455b305155357eafcec278be51a6c870372e49112b2e9125f21d7e9785cdc2929aa2a57e570b27c92a2a3166b3b9ba828ed3c27e6a85d1c5366a24c875f443cd6764ed13948c957c569933715557e4b2b858b323cc5141a19918c99128d335664b1d2569f8c59bc2caa98a89ca56f27)))))
(br 133 (br 88 (k 7 12 0x17e65a845fc6465196951928c88f91eb71924b91f5ba7c20c8f25dae25d3e95afd6b250f29a93714a60d7d92a6ab45c8c94664a6895f1a650d2cc95055a2b5193451a18292c64c937d4a284651f493c945bb456b1d15a9aa3a5ca4a0da3dcd54d494a56fa4e1ec9319250acdae0b94fcd4754958ecd) (k 8 15 0x4945693223b4f5dc876598247c5d271312cd9a304cb8aac226f4362840cdd2792afc5059645572609175fb7c5193546d7e559662acb312a3d9824d6a228d279893b90ab64a2aa8fab519494c58e84fab4df31c56a4a48afd590ad6ba7f4b15a958a856a4b152626d1ec22edf5857f3f1be92aac9aa3a92acd9a12f1749c8da4a60b5d6ac922e938ad3058e6f83369664b7d2755a9449e425f95a4dd554654b19294a6abf233216290e4fd27296a0d0caa99669ad32b1462d4c55f90f198e85f99269a92536631f2b2518b52057e43cdc2d4ad5f95590c9e4a13f9b9be8ba8c4d54d5be6e9fd2c5c9ae6fa2e4096abf26e5fa1e2ab7)) (br 142 (k 8 19 0x46d1f27a5694a50e92196b4cf5218393d2c4bf8fb4c17ea750b22455356591f4f6925c850cf4b94d6db412ea2accb1565d996a59e852aeece5f8ab32cb159d3a2fd8b1910228b554d4a55090a8a91a236a137d9a464ca16515336f24d4cd1956a29519234b53e8e22829aad515b6890cd4a3a4e9f941544c14860f55252558c1544a1486aa2ad3bc2cac454b5b6c7c286ab79569351435fa84686ba9116683c858a314a50c5ae8c440a6ab113a5295ac11532acb79fa8615a719a8cd1c4b240d464ac9) (k 8 16 0x5d9af1913e46cbb6b94aa129a4ea2490ab49e8a35a89acf55a2b57f1515d5b5291bf359b8528d3358cb144a97d57531153568cbae93146cd58a3041b585575713055a5a8c12fcd74ad54284ab54edaaa922c52962b5be9f97f318a8b8d5531095242a1506aa98d3450d1b989215c531b692b35668baab2c88c5c39a64c6aa37e963342b4e3516844a8b266923910955696a62d86be47d07b5a7ca198a27cb19ba7e57cc583cec5f92e539beab1995b535629351655ab79287119495226ad17d624572366e8c91b262599a4a59ab140a34f91a5b543a0cc66a4a890c1cdf8cb341462357ead2d41c66aa991acd9892a24453d46a99a73162c562ec9)))))
(br 142
(br 140
(br 106
(br 111 (k 8 16 0x4f53550c4aed24ed244d9725f8b5a4aba9e4ab2fd660f23b91642ae4874b93d49459d25458392552571a6ac4a694313643ada2fa275552507536e2166b4ce52b4954dc8a04146b49f48726d0230e042dd72628cd3149da48820e24ed25620a34b9065f9124593eb91469b21d0251cb72e4875ed443242ccf23a912b54d9074399a079bba5d850972ad66aaa3f3f41d73410872d49d1f4774b9264591e2fc97588872c53d44d361cd172e5661e4b1116871163aae556c1) (br 131 (k 8 15 0x1132944490236ae4305455ca840a14dcfcc143db60da6d97a9b14294a956e1c49eae53eb5089a1e32aa33da08a8a7f4194941939bc5085edb45f1023697ab927aa5d6d13a082e91239adc972ecd303aad5b65da7f0e2774150d1fbc85cab69f1cc8944cb88da4097ab5b59f432cbd2ed3e498db27d7943a2c44c89d2d7749d6e25c8723d0f6d82597252cdb4d8be66cfd3e28adb49d3d52c811c4a4ad2a2ac447a7ec19dc9427ea12253b5b9a6659764589dadd3a274b32ed1e4ec47ac4db21d2e1cc9eae4873353f17) (br 135 (k 6 12 0x10b15cdb2ac931b62859a3ea268f142449662aca534c92accbb47a1c47d7743845976438e65cafccd4f62e2c4cd4f432d62a8d3543a3a7c4f4b12fd72216bf2ccbb3e94314c671ed0e97) (br 147 (k 6 12 0x58cfc8757c8f0771bc3ea3d6214192cf4f22df3d438afa763fa7f3d5194d4e53f2d533b382e62e92a82b3cfd6f6dadca0a671f0cb50e2e998899285bafa64cec6b4acbb36cfa24ca35c99abf) (k 8 18 0x25d472ee2392eb54cc519b65893d2c57218cd31fd0e544508e620cfa4e54560d72b108332d63752763990e5ccf444942cd4fc5c9c94da58a9abec133e6dddcbbace6636ca5a72c15356a13a272c119cd32767a871515167a791424b93a25d1e2eccb4fa76b12b69da8c37a3edb2bf138b9411634eece4e67a6da2717a385f196a48bf4107d4e6829b2e4aaccc106854d51f529460fa34ced620be34e2cb19e86591e62a9452a86264f5135cc5e7e49adc5fcbbaeb4359ea253469a825ed0ec6af9435d569516b62c6c110258a5c692b660ae4cda98c12ce6658c5c88b56cdb4ad0b1b9f4aa8a319c40a5cb33ecec147173e8ce182369f56e4b0a128e2e3b9545468622c9325ca33e97caa84ba04712c4fa690a13ec4ca094233acecd9f91722e87182b912e60906389727d27e59ccc4197266ad63ebf)))))
(br 109
(br 102 (k 5 10 0x32cc727d0f14323c5ed55315397361e2e6889f5ac1c23e7e8793f25) (br 94 (k 7 14 0x10a19c4323cbf51d1f14b3fa691751d1fb593f23d1f2d4bf9cadc4797e136b723cbf9fa1f2508bcfc8f0b52969aa1c7d6e26c8963b0421d46639722948f5b9254d88926d6a2e49b2d5620faaaa8698a733f1fc589a37f23d4f07) (br 98 (k 7 17 0x9f91e4f97e8f8d112252c5cb5a6899c5d4747ed63cadc6397e0fb172d4d1a690f2fed6c115b2e62e117344b514e7eb75bcfe8f91f4794b6393e5fd0c8fa7e5ba4e63a862acb98b9165ab2c4588f28c93284a52e62e5a8b72ec8f44da307083cfd0f2fd8241d2745c4f97f8314ac113e7ba89a325) (k 8 16 0x23e87a6c9f18265ae44f92e64976518a36591e28c8f2a8cb28c8f4591f27c45e7e8f93eb71ed25219750b95b974a3494f2106b731c45c934b98f0f13620cb926d6f3f1564b942b285ba0c9739a3d82a5083a7ca72fd6a1e4a5534675b93f10745e7e8fa1e5fad5823045b982b59291e7d16260881184b108b1560e478b6a6653cfd511f4795ba842aa4431e1e136b79f8a11f51ec152a14528623388793ea5659464783469aa5608b916e6593e4788f60a968613e3fa873b1d43e9728fc5c43eeaae96a43cb643f264793ba2a960e8d))))
(br 133 (k 8 19 0x2f4ab0b722ec122d4a2dc8b37e8a1aea1a771737e4a32cdf3a8b75144793e5bc94df3e8a5428cb30460a951a0a58b936535436badc5bc94688fadf32d6a31d7ab12ea312b5d2d8316260957756f8c1a7717929e4494cb37c8d588a5c7cdf51d6e1be5ba4b4b60d7a8710e17f25e96dfa394b47d755b85369747638a5494b51539ca4a6fe0c32cb3529566496b758ba8c0d44da2aaa162df28d7a2e4d743e4a495450ea92adcc91be51af4fa2ac6fa4abd428ab146bd468852848bade6fa3e6badc48a626baf4ab628b724c9f2f4b95aafc23e9fadcc75890e1aeb75f91731d3f43e862fcc75185fadc8724c5aac4c9172bd1465c97ac56fd9c2ac6747d7e6386d17d312254d6f8df9289aa8eab29596cd) (br 100 (k 8 20 0x2ad547149443994890e2a28aa91112144c1106b113643a264a2245108740b04b14c66a122aad05a160451544b1a293550883d04a116e55a4483ac53132a74274b13289d9a9b42c4b708b855747f2f64a2dcb12f4ca2847b2f4b1a29f4609495096240851e44810a3c886a44a4438cc4c15ea1451542448ca37d073057a8d0b144d4b83825cb2b10299f4de1f61e8fa1c9cc4ca16084fac513658cb2cc9da6c8951a9425c6526ca51072c9021824f916a71c4da7d5888bb5c9b24d4622f3f35d6f22edf43cab89ad46045519c8b0df2dd225dd44614c4a1518ada8ece27eb735d0f37e262dca4d0c51c9498b7d7ec52923894e22e38d44b15064a28c594c45894e5a922989c4a1a68b1544538ef310b544d35be16b3b27c9dc5e0ecd) (br 94 (br 131 (k 8 15 0xaacc5414a53934c639a621d36359160a39cd1e964ff16af8b3b5a4c28d1e2f8ce5398e3f86ba4dbe2ecc657c539663fcfcdf37893d7c7f37d0f3b10e56c9fcec8b539be639ae4ed6629ca55d9a7172763399a24aa2ac4873346f916a1d2ed629685535390f2b1604915068e172489e4b128d262454a9f302b4a4ea2931494a3cee9620cd343ace52d3d122629e45aa749fa3ec15193b52c7f5fd391a25389b3e9268bcfe26b7) (br 111 (k 7 16 0xa72ac3ea86b58a72ad7e3225a97c7b51a7a89adc1269aa7dae6389d28c3da7d6e10e51add575f16b5b843aaebf6743cb589eadd6755b071f05b9473f28b3317343b585cd0d3327b3f55af62869cb6260d454d9dc5c4c451244812c57f2ff93428a8cc4b34fd7f0d73a2489fb4541c4853a1cb160887262a8b3426ac69a2e57f4f6862c4875167347) (k 8 16 0x1fd5f47d4b0ce4ea969894a59a8c45d7148a8298afc47d0ea58b329cab5f91f4fc8f49c59afcc729d474309f29cab5f93f31c872fe262dc8723c59c9ca7166bf31d473913d93a3e9da9629c8f31d462ba8514e6bad562358b152c8796e6bad5851d440a9438cd6725bd5f4fd1f43ed61ae0f30f2ad3f53cf42d54e9fd9d4ba1b0415644a4551504b95b84717eb72d438a825ba7dae535775a4c10d75dcab58d73b59762df173f11358e7f5b29a9e96961cc14f6b6b28adde4c5b1a733b0ab4ed7e14652e459aad95f5967b438b8b121ccd28c9eb1c51afc595399eade4e13f224a549d4c93aac5899a5fc5ca5a26558b18bb061f25))) (br 98 (k 6 9 0x11f13b5c94552841dacbb6b9233d10737e7a7913b624c1838a89a33f4ee4a2c73f9c93f6fc4c6b956bf) (br 90 (k 6 12 0x278ca4f4c150ace3c9124962651a94258c1344d32d8c158c9d34cf65d9f44f458dac7959c23a8d133d91328cbf2597559ca32fcb616f1634d76d7) (k 8 20 0xb2a4aa25448b4526260cd4488e260c949286a2d996b1204608d3544c1183a5095451729d9e828582a2cf49d34d0e17325124c13c89d3044b93ab113a871e6ea448ba9e4c1275462c49d28cc11e6ce3052509d58e7e47ce626a50f25d9964fe2651ace5d4379bf1359d3a7527e6f8c134c9d3d8a5259654e49da947b2d8c75d9f4639662c4813d856c5ab6258d71f4b6659561a69f93a60cf4929e43e972b10b1ce67f1328c8952a1442a8a37e6a4fcc12744ea1c4e90e4f182b11e4a344d4a8d))))))))
(br 100 (br 98 (k 6 11 0x35c21f49555794092b44d555e94d355394a48ba3e94a7689d27229126a9c88794b17a491794b42a11ae52535136bd428ba17a9126ca54c9494d4bd56887d24bd9ccc420e9f4ccdf2dd364edaf21) (br 152 (k 8 17 0x15515516af48d334a50414c8ba488bd23455175829ced4288852366a5050f5ea4210f9a8fe3051a52d6e8711b50cf24690a9b2d25191ad70999aa1690b345a42cd3282a5d4c60e543c90aa30c19a8b245e428d248d73348726ca50da852648d30652ad09a9e4499b4599169921f210a59aa421118e519444d8c55a2b56a0d328ab50a4699a4899408b1a58734ea6ada9ead2d4cd4a6d2be95d2fcd747d4f1ae8fdad33a58b491abd33446ab61e711432dd294395b525136b88b4d8b69a62cb5a9aa1d2f44d4a42d9aa1) (k 8 19 0x33426c3a2daa1528a1484da4291a5b4a55a99a4845216d489820745d33542d52370a142cdaa86d3348d19ab52146a5b46d142a51ae52ad41a9369ab34821323ca1c9b1b450a9490a148d1369ab349a21c9b2948d14aaaad450a6a90b34b22845f96e28c816fb5521214b523446b34cb492965092b4d59a22cdf34d4b6090a468c1644cd1956a7120e8f897d0cd744d07908a1c1c60cbe52b4883a9a45e873b4d52906114e8235d16334bf4c8a3294cd8ba847113fcca56303355355d1688d29aaaaba1d94b0489a2ea7a7695c86924d483d04714e6f226ada842b6b4961672c164430692c88db2910f5554ba1a2695c86daad))) (br 109 (k 7 16 0x47c13132d13aacbc7f5b92e2ab075bd3e14398a7294c1e7e182b4ade3eb545c27e5aade3e47d438398f41156555419f98e4c51f26355979314f62ebf262a6a42a490754d4d4bd364f51f273315258a4c5499a8b3cfe170f) (br 106 (k 7 14 0x2425fc5d2f44d1f41c55912509721be8ba3ebfa488bafe524bcbf9c907172bf5ad7c0b72fee339af8bf6297290df46f869d24916062e83da48f91f5ba5e83d2c8fa7a0b9a1a277926b3d90890b1e9acf51f41ee2b491341c9acf6b294c3c8ba1e34e3e34c8bcd49ba7ab637d0f89a0e5bd4f4fc909a70747e921e4612445b9a64da869aa8441d42592869a9946fa1e8ba6ab90b78ba0e879f67b41) (k 8 16 0x2ad1b47c47d492febed32425f9791a6af92e55cf56728d4a34d3150d1f2fcfa28cad468a534432cf4ad262a19f56b4111f5b89f1395c94edfa082665e5067e8fadc5ba1c5a53147d6f1715a62972c70935b8874862e59936d712f3c90e9f6992128250d1390ae4699722e68290a733d122b8a429cb144d65e6fa869ccc57e1e4cd13e389125c98a68d4cb5976a5cbc2e48344d0e44d2f5ad4eab172629a2a7ab650cdf4e663178793518290a8234d4398931bc9f49aa2490a624bd135522e879be6b94e38b456abd131554815f9a65a9392ce9faee5f89ca6b0f5cd418bd0d562825cafc50e83175b84c6ab3f34e570b)))))
(br 144
(br 138 (k 8 17 0x18f2534c2ddb66acdd4f26edf079234d343d7a4bd174a49aa2e97cecb2a764981a55a5ede53d5866b4f12597a6b596a887a2e63af4879be8cb5497a2eb78593511b414a5590bf3166e50d6d97cedb6b92164dd0f5662e50c9a9932f4ec639bf0b4dcc48b89ac5d3b4bdaa10f23e5f0745db645e1616364c5c6497a45ec70b26a85a32d527645ec6db33897a0ed52328fb6c6d9931710e4faae8ba330b45b34192b794929559374d5b61ab3753cdb9dc4c9d8b52a4c5152d3149a0b24649a69f13e2b682b78b8ad26c55d5a6f982c90a0b255a479be8ba7cabade16d7) (k 8 14 0x49d4726e5fa1e8f8cd19a5fced136a9af351399a85daf5353264a62837cfa9ab05aa28d072262ce8a9ab549d17b250bdd0ae2c51276aad57244d450b3a29390fb4d5164e89b5489a633510f2ed393264e2ecc989c950e1d50f1be92a0ebd1be83b242774d4f5454f9be5f8c393a9f43cdf598bb83b559a1be29c9d60a0ebd2668b2ec5e976b124a4e98ab76bc5c45e629d8bd275ae35c4e97ab9628c3aa2df46ccb6684b966d73341ed43304b36b99b17059af4c96bc3e4a47ccd43dab0b))
(br 146
(br 140 (br 133 (k 6 10 0x1695fd433245e91eb1334274bd536762c5ae3253566b7c64ac66d972668bf57d43335af172768b9725f864996c721cbf668b725ca53245297ab1334c16bcdc52ec6c5b02bb8a516a66ac5af0f) (br 139 (k 8 14 0x13910e9daec60b250f14d575624ec8f43db7630bf28d7a4a9626493a2c49fa1edb0db87a733d52c9c4e50f9e85faf4c9192c593a445167a515275897e4e4bb43db6b91629a92950535b197649e1e5050f6a90f6d86da874d4a4a6b12911bf412c592cd27ea4a6a2f4d514a43add760adcfec6bd31522355350b736e826aa6b3f67c6096a4bb3a62afcdf9c8a0a527d27e6b3159313276c58c55d937515274ec93a7f133349f966bf5e85354b3b62c5b14a47aec1a6439664794f6b3d8b69d976bd58866a9b3b22d92d7) (k 7 16 0x6f90e5fa6f5f54c335be9f97f3b44c9d94a4dcdf41d9a89953144b144e1e314bd0954f956cd04ad859abe97b3b1ae6fd148395687c4d932920e9b94e638839933fa2899c3c26e0ecba665b97f5f46e26294872e4cd2fe7f49c8f093d54bb4e56e4792e3353e63d7cbf0629765c99a9f14a296aa47a9c978387d2725daf54d5b97f3f16ea18cd50cc54f97f379d90f4ec9dcde6adb))) (br 133 (k 7 14 0x1bf410d33265e4de2e3249763851ab2c96f97f3b06d5286999287a955a2fc529466dc5c489be8badcc75e831cb75faf45e952a53e84ba94ad438acc3c3265eb737d37310d53e8ab16e6da94d55689da9ebf34c63c3d7ab921e10f438ce8baacd5325be264bd1318b8ce9bb24d55f84ed45a0a62c919243afd1b63b344c55a6684ad2ca5a1c4990264afccd5e85f90f3755d6ed7) (k 8 18 0x181324d309b2e5a56990f4febe53d3b2dd37a1d045eb04a0d844fd7e83a6e879136754d3353943e8238ac26084aaf56d33434d1335d7a2d2a9af549628b232ada27c7b4bd5a66cc4810956697a5b8c6a9aa5335454c55b41051cc4e256a9ac164ca45e99243cc9ac85497a5296ea190e43d373113e6891e5398ecd21e97c4c63a7f45949315151313731ebe5ba872fa0868992a0b369a13f2f4fc34531304c55a8c164c1c64b1c5c90e9bafe76db05fab3634e50f5e98a16662912bd649371a741282d117a628b55656e16f2f69cc450e826289ed05a61a7419bced4a16ea556498ab32912f2fe9e9db542a6822b5a687af57217a5f9fca4b5415a7fa0a62c95b4ac9a2989c443e823266268aa4c56684ed7e2dd432a6824f445afda6314a987af44f5a63161ea50d298851ab68260b25af17)))
(br 148
(br 138 (br 106 (k 7 10 0x7d292c0d74bd232b8a834506f96b37b6907a48bd296333b15f5b91e2e4c5979375f862afe1e14252adc9b28dbf1313550ae252d4143c7d10ead41ec237ca0c5d07a486fa6e878cb83a84411446fd0632cd) (br 109 (k 7 17 0x17a141555525eafcab43d5a4bcc743c56a7d4a2950e20f3f23d2f43cc74dcc41f6624ad6426d3183a7e41e5e4658e5fcec97a7e8385a97ead31487af45696aa598a8aacae42d4c98388741e1e63b343157e37a729798e26e64d7c8f4be0e1359cd4d334be1f13) (k 8 18 0x25e2d6822ad5b17f412ecb55e8872fda687cc44c6834526e2fd0f4dd7ad733443d2f98a8643e3235e6e43c2973187cbd37172bf2a6a1a6f17558bf31c2e6825f96a69a572f14198c5ca197e25f5598cdc8bb5d6f0b0ad574bd0a1aa92f28dbe37e9262a32a59d85eceeb22165ea865498b2f52c63982a30a9979465ea6c5e8a3529ccbf21e26aad4654a8718a26c42b15195ea466241c60a72634c5569332d6da41ebb3b18ab72362fd576fc2ca498a5050b98a6f176b82b5be5fcec6f97e638df32d399ba0eb72ac5b55a9898b2f89899534bdb3aa6d559111313654a86929aae228ab45552f22e2e8caad50db4ba9324bd0754c2126b6928ca156cc483932b695a951be8da0ea6c659ac9))) (br 106 (k 8 17 0x44d2720e23e5fa5549b6d14608b926d13a2af40fa7b2cdbe52a3e93858966a18397e09f6f97e93a1eb329450aa307aab348984dc714fa1e5f92eb524e89c5c6697287a26df58b0221eb509f9da8a89b7c93a271750857d1337ec687aae93c1d85226b69579dd6e822c71349cbb27693a54bd60cf445d3337d66c094a5ad33b0962304a58989e97a4fd9a89b7d339d85fb34b1a2cd4b5aa24ae821f4589425914258e829507d50962a0d159a2dc8794a66c5c66a1e5fad64f4d) (k 8 17 0xb185a9651b5d3b2acb9146a5936bd44c137315156251a265eb245ea9adb254a697aa51926d97a62575a28688bf49e2e859af45a6b14214b55156235cab5288bc1c2acb5528eb4d6d91b214df1312859d5846ab686d3e92b4d648b5236534b36f91783893455e864d14c5193071b6cbae8a6966df23d1b41ccb14d83a3e93a1edbaa85090aa692ac9294b6ac4bd23cdb0956497a6dc6c58b2e6acd045a826894eb5a9a832acbf43c43cd79895793a262630737e8b175e89f35c2d51783a868da9adb14d8baf58a41c2d60e6593f8db6d9b3d)))
(br 152
(br 133 (k 8 17 0x3248d94b6faf437d6a5c89bac5ae4388da9ab55291b37d7b350c91625ecd458d35be4dd3f8d8ab28ab129596cd05bab5726b8b50a931d5aac96ab74693537d9a136ad21ccd4c84bb7c5065e51a969aab2b75290f4bc87c5c8db1c50d2fa08ea5cafdb631c8b92e639bea50ad2357ed708d62952910a337e8645cd731cdf8d93797b35924e4a7a8b7130a56d945fa7e8ba1e8314b2949b3367e63a2e4e61f5b14f5057e559928b8b74fa1e638b743cc752936668b74e4c16bcdc5fa32be9be9a84d57550cdf5f95669ab437ec66b9a361a0ae57b15) (br 138 (k 8 14 0x97cd450d3597acf372fd590bb58d4a2b5724f4a32fdae2947d5ad04a0a725f535173411bea0b5d395f96a1724298f4315a5ccd4c58799112f52cdc59956b969af49ba7e286bd97ab250d074fc9b8bfa1cbe820b58f98e282b95fab45b98e2e4995fa32bb05eae57eabad62fe5f630c1abac231e5f0f9a82e56ea1d04972d45697a2f55931522bf4e43159697a730f8bb6c8785e956a72d44d8e648d765e99831d5a2089a2caea32a3260cd68227e97c1cbf9d86fa72bf15aa30d3234a908d2b53ec5978ad314a9234c1519b6a513526aa55683f95269a957a871b1265395658a314895057a910a38da0e4d53250d2f5b4b49473556b362ec9) (k 7 16 0x226a535c5194a898a8ce4df2a70715383a9461e722fd3943da7653044e54a5aacb4d182a6cd46fa0ea6d067abd0a1a6c43d6aa59ab6c1b74d1a19cb62b08d74de9abd8b8b51831737cbd9ab145054d6f9455754d839174ed1b1718bc1db6cd0db44c6fa0ecd8baaa3348994a628df66c5e6ac9)))
(br 138 (br 133 (k 7 13 0x53e36a2cdc8da8a45dae9dce417266cdd4f346832f282b6cd453c272bf43c97a7cde826bd84584cd2ab4d5b55d97a6a9cd644ecb935e6e4dd4d9c93b35d4d9ad24a29726b9612e6b22b25bb5c6aae6932b1415758e26acd6fa1e2fcc9335af19) (br 139 (k 8 14 0x43c87af41a5359cab229264a84d15654a068cdd35b19769c9398fae6834528243c9eace9797ed55c9934f068d0d4f56d855253da09414d539525a62e5854f459d3d36d4b499bcec8782b66a6dcdc43d3b9ed05aa5e8c4ae254937af9719aa8246c50c1d2a505915c47156d259243d3d2e4c5acb3423660ad5463c90eac8876988d5f89eace5fd04b543ca09728798b595e848ae26094d336822956d3354215b46d9b4156d2451a92acb1592d7) (k 8 18 0xa09931b0bfa09a22e2b3d04d18ccdc28264c6e0f3f4cca09a627cab19a89c65be282a7926cd5151321e6e2e49b4b9415845ed645aeaea997743a6ecd44e1e232568872f5729f0cd5166e2f93743aac336a7135f85063e9bc4cb95b94f0814adbe6096e37e33374fe762fcc711358d43a0cdc584d54e62631d9b0f6d91323e8c985a0b3437cb747e92a0ab460b6c6d94ac5649af350b55b91fa58b79b8b953a0e63863c4e1e505350b7a097ab95f94524469a1f3d3149d9722e5139ece489a8a57cb526d0f52eb243d4b66d8426a69ab62626a58ec2ad244bb2870f0d35eafa9ace57210eabace9bd7caf972b726e5bcd44ed4f5c99b439ed05aa314336b2b898256d54a1d05932f))) (br 133 (k 7 10 0x14aa6a44a10b531cbd4ed4a2f53b2d5721be60af4194c15890ea5315af3528a31cbf8d89aa567b12b9f97c95a3e9a9634d225be26aab28ab129596cd1633262e10664c5e3e8785e8eb455c84d5bf3b2e48b4d895a6adf4dd1743d9ad5) (br 139 (k 8 14 0x29489a8b3937d07304c8939c089c9632737d836524f4115b938a397f279dd34508c19da7a5c97a1829faf4a58989e8f62db165dadc6f982bd6bcd449d3b515616257ab89515859249c52d14d7a691316e5eb5e6ac514d4d5be49d3b4d436912df649b65160e505351d50f65b34a397687957335479da7251c5ba8f574e64e51d271bf39898be89f4e57a46989605519eae464ac6326a258a82cd28eb19929cc4c508c258939a0a968a2732744c2f48d4f5728994b45b29452753d11a5ea7ab91725f9bf1305296644a85414f8bb5f86dd8d7787b366a283374e5350db59e729bcec5d91e52c9c9bac69d9712c66a93b369ad5) (k 7 12 0xbd294ab90e9989f55c874ce3e9b93f28ca2926b36f89ba9aab54d7ecd0df2945a98a6fcdd6e2de8f1306713d4f8ceb921c43b35136f8bf1725359a89b7e6f3b08f68a666489ba0e5faf67a49c539a3076689f21ca0cdd27226b5afd336a85bcdd3f2fc6a99b0f17aa68a6a7cc766c7e6adb))))))))))))
  · exact (br 134
(br 100
(br 102
(br 136
(br 131 (k 8 16 0x2a4b1152a327427e9696a4e1822c4e36d4ed27998adac32d57e9e252a93049d285be252c1274754ccd41363fa8ca5abe3cb0e69a449d37c993a853a6627cfaad2ecc1264ab650a3a863eda55f52ecac299435ab5d943895656946754a4de57533304713e89a9bd8725aab157192cb4b53894a43651d5354c92d6fa5457d31525695be9ea9ab6ab8b4abf2753e6a26d352a4d3a58a5d4ccf4b6662a5352bab0aea54a92add7d2d9dc9449581af91d2e3311a6a1d76962535d8c899a7698abb4f12597a774b0de539bf470714c6daadd0e5aa5) (br 111 (k 8 18 0x3ad15656451329f250a31c4c72164fa6c9554863c2c551c47f26cd35392f42d7e136a735e8755a94a38c727d0b18743aac4d95653d1d4a4314f46e163790e24e8e29cbf9794721c97a17315597c0eb315494634c2654e3e94331559b41d5251f4d75e883284a95289694a83465875388725aa721695a6731559ec17b0b4ae8ea989f46d0b51c6dafd6c34c9b1bcbf9794f57c53d5cd78589691d4c696c3a32a7a390b2fca926c4d8823ed957509d094fa50cd453c9556c1145574ab97a268da56ad92fa49334aeae42d5fa79731532d1075f4668ecf) (br 107 (k 6 12 0x9f30eb9906cf232b9ad2a9afc5fb0eb9ad34f125585199da9e8594195a9289d7cc7abe36cbfa994f85a772729eaf86390f5f2f845a56afae6969632746458aa59e4d5192a49928d3f47) (br 95 (k 6 14 0x4b55f25a5bd772d3579a860aa6da14a59aa6be2ce53aa6864c4b33f833d9cb4982528fea785cbc2b54a59b1c958a36796660853e5eafaa68eaad7b2ed2b42ed242d5396a3327) (k 8 15 0x539bd4f27ca7cc4b328685a6a2a53596855ae618e5b3526ab99c461cb655ae696aa4aea6ac6a8b19a3863d9cbf9468d8995493359e864ee3347af84665698ac6a2a774734eaecf15a2653612643c943f88e859bd335990b15b25266622ac1ed2b22d0655cd451966559fc255664991655ca7a5b4755aa43b966bb98f0b34d9e15a558fe2b552858ad22da6cf4f9870de8d93ac3a945a4ad52d2d2d2cc2c7612c4c7a0a8642cb4afaab9a935548aba4341515a62870b2a4d396b3d4f2f042d4a999654d50b609676997897da6fa1953aaf2b2da69e14a599bcb4966ab3f842ed32f69837dbe320db978aed6d7b4ae8ea1a9e34e8b690935bca9529493c8a324e2651e535f26a9da8653e8b2d28b196795f24b2d29e92ac6baa5b6914e99accb1a5a8ccc58f27)))))
(br 133
(br 140 (k 5 12 0x11b47c53a7f4735c32b4528d570998fa52912d67e8a85f6794798b7c55d4e6ba8ec1) (br 148 (k 7 15 0x50d4120d2b161aa8a75b4b537d25a1a6214e63e8d6d4968216368dbea722a98b1e972f282a58afd0d2f52dbf57276d725aa1a82a5c7c4bd432d2489465a95adf5388fd055fab85ab7cef3f2ae4fe5f27) (br 144 (k 7 14 0x1a6cf0cf53aae6395759dae8fa8e93ab4ad9415a59e98867a9d6755cc78aa6429eb3b3d4e3b93e2c6ae4ed8ea3863b3cb326e3e93a8cad94354d455052d6792d9892f4ad5734e2adf2821bea735d27928df2fccf28e9398ca0c956b4aa2ac1) (k 8 14 0x9798e6bd2d472372d147a19438daae4ad1f50d57c886b98f1b50d57ad9470cf5398ea3cbca39af6b1aec1d187125f8923f43306da296b1cbd1f0cf54e9e8fb5c30ab88e38da78c79d91ba2d5ca594b9791baba9e4b410995057f97aae29cd70c7979ae5164f31928c4db52526495a9e8ea2a624999792f92cc5be68c53c944d52f4954e93a8e6bcc5836926a929656153515b645beab859a9c955a56d97d148da3ac8d548f9ae2972f5395519e59d1569abc96836128228e97d0532a1aae24e994b44553341929694b429e5e8da8eab91f92d05465a55352d3f4b5470d738912988c735f1629aae50d05bf59))))
(br 109 (k 8 16 0x11d47d074ec2ad5a838a74c8cf2ecd760897ab497a651b2b6596d325163b4aea18cc497a3683aeb8110756932a1043947414a59e252a36bb04ab3511f12fa4c3c97d2d2d9a88fa373552d2d5668e52d438ea7629e31e3e33cc787cd429d436798f2f4ec33d829ddb68214687a0e63957354bebe7105693233c1d3e262ad284a32941e5754c95ab56389da3a90a530753894a77076b894a3a9db5d2f60a6c5890241d424889ac1d43948cf4b467c3cd7608b89832f474a1ca6d24cd6920f2f4753b18329b091d4ed29ac8678ee8398e87cbc574c14ceaa5aa1f294ee424bc97d4d474a52d98c9c4bd1f9a8b499e87cbe4e27cabaf8a735d4649d1fa1893cbd5f54d352631d2769aa8696ca494c860e7f24e8f89aa9cb52769aa660e5850735d8213f3b5063719) (br 142 (k 8 19 0x67497a769294b58e6a28c91aeb04296afd964a9a96ab12aa228caca92a9aa8450963451a5554b597a7637cb59ae0413a44a554956e864ee365164b4115f58b0234c8946c8fa8b25a0de44d52f1848959d8250b020d3c68cf57ef244c96836912f4ee8a5153b92a6a516ca2769b34d3530a9ad0e83610b12868aaeb0227edf46d25a0d6425e60a4d591bebfaf89fb7d0769899dd54b4fe861832f41d4393ca4604c0d2d41125504dfc693fb28adcfd75bcda66a19f0f52d53a1867a9d0f1dc67c1cd74eda731276292bfab65509baaa969543d852d545a184cd3a45d0cfe4bd0f35d0769859cbca32aaa1b045ac1e4f212beb5a76a397514e6bd553529582254b52ba998384aaaca2d1c55b3dbf19) (br 148 (br 111 (k 8 13 0x52d4308a2ba2c54a6c7b27e45a96cb93f69a8628248ad4a52f4ad2af13afa7cc3afe9fa3eb38c3a1f538392bc191f4fd6719ca726707bb823a1d6741ebeab2be2ad5b9fa0e8fa1e9994195a26cf156bfa3218250cd55f16b1920ead9469b3d84dd84992b4988b4d86db35195552953e16a96aab6d26296cd543a9856ad555a0d1c328fa5f9422d4c11524faad3626c4dd8d13af94b3f8aaa436d2634914e63c968626d6719cad0adb4aa667a9da72f) (br 131 (k 7 16 0x5ad3f4ecb49463d93f4ee4e0aa98e1d6ba195269cbc2a658d1e1e8f85dad74950c2bb9bb6ad7479784ce4e54abea1cbe768721e1ee5e4bcafced0e7f276d70f69d8c6c70a1ad6a7142b325aa33d860a5aa312a92acca79d8a335850a0c9526556cf0b56555559496cd46714ec22d44accca719db124b3a454a52e95f4d64a1435f465354c92d19ca9519312c5212855a9f) (k 8 17 0x21cc726ca49365aa8299d0c4aaaa5296b270c7af98b2ed3f27f3b93936266c719ea755cbf17e99c9c93c7d3fa1a8c51d3f2433b938a747d5f49da62632f57d572fd3f17e63a672747e86ad18e5593647e862d36127e87cc66abd897a1f31185711a654b623cb32b2d04b156887162a725ec735cf623e878d74eca79faa49f94e7f26d47250558f6459769dabb55254a54b65e2b59f24f2f4c4ba8ca52a5f478786f1f454c942b70f1bd3b20c733da564bcb6a7098a422db4c8353a2c3e9325487d17d252a5164090656aac938a0956324588720552a36791950d1f2a6a1c9c4c4812b5532f5f829d5d506a69327e5fcec296324ee4ecf13669a762ab3567c95aec1))) (br 144 (k 5 10 0x12dc4afa524a1a08b19ed2b87aaaa90df41d536d08aa9cab60841a9d5a83b4caab2e87a7727) (br 152 (k 6 12 0x2aecbb02a28feb6aba2b4c169a874133645513c592520d4944ed695da41ed6d1fcb1b3f4334ed649f362a4711fd4349f1662cb61a6a744e570f) (k 8 20 0x174d0a8469952b12aabaa4ac1362c5a3735183652c689a4a44c9549456a4a41704a15255214f5164a50aa54944ebe1492855296b059d496da494a7cd4a2b0289a935f28b6d38aba0e36d49549a19255b4fe494c114920d4ead69d0445a568d9a6a18fe1c492a0ed325a7fa4dc453a0e44cc0a6749b5855d0736204ad157412936bc591f95da48fa6649565b5b762d916cd969c5a369d853a9292aa460db496cd46f98229d5ad350d5da0d8451d65b094241d6249492a935f24aafe5c92cd56d293431256fb4e8359))))))))
(br 142 (br 144 (k 6 12 0x10f09b2447d9486db2912245651e4895e8439366ba8cc72ed3b550c25895a25c439aea0b3d3a1becf5e88b4509d2c4a5ca6c2c489493b5552d41a6889196b1276721ae9d4a55ab512fa5a1ec5) (br 90 (k 8 18 0x21e49244247732956519504123b56969ac4a4a568c4ca959588a535e5262858aceaca5f5f0b732ca3b6ab2b0d2c5399e5665e6dc3c589b662c67720df38a6c28d12368c2a527655a44496b2d7ce90f4655f52d4104de6c934eaf34d14761565255ece433a56eda50553bc893db51f4cd5ba6e94536b68fa87956d6724e662113cace53b52d4db0ab28caab810499164bce4c0cc5192f4fa34898b7cc725c5b98e7b2cd364647d0a6c5d656f6bdd428c63cbcbdaf88b274d38795ba5889b1a1c9635f162b734e8236e3345) (k 8 19 0x1191453c945a0945316f2deac2ac8929e54198a32494c550519488466babcc4561564c251579297315656116319d89b11e57912234e8b4121ea0cc4d8a9658c674a28b5f52d79504a298b61564b3a9658c673257d4b505592833118b19c694524e97a0f1131462d853156519c0a744be8a2c63292ac2ac92515519606637520e539be6385ba8d0f34cdf628b75e8fa146ab2c4bd0a364d4aada9a67d1432dd449c9b42d4642da663977251a66792e55976c54e8b115658966a55d4ad36858976188652c218a746156c945513a2aaf2bd091519a65db14f339))) (br 133 (k 7 15 0x31c11b34d22b759e5ea78df1de8e0a35a95a5eb7d4e4bd8f3133c24a53a632f638a36fa3ea527298a7626ca553a3e16a915b89d2d4a967c9c5999e988df29c93264b7a5867aa4c71be56ad49d908b52756229db6d7) (br 136 (k 7 14 0x18a93b3cb734cc737c9dabaa29079686399e58c9d3a13a67c9d7a2dd2756896c9e628705494687569259698a6919e6f9f463a5e2356e6fa6c2c5525b8d331ca9568fa37c58aa51a5eb5c6b98e31cb152d2e4590735da66f8c74e836db58555489a96519634528237e8b8d14658e0435ccf2e9415575a58cb49392f33d8e6bda552a5) (k 8 16 0xcb31c2a4c72752743c4c5498a93843a9e9daa47f50e8249ed22656d50d39ac8a2b02a94e56998a94979470712b65a29d2f9fc1d4a14d5b8912954e63cbc97d7ccf27290a5b1f12e9795f3159e99a970f18aafd1e260ad32d4a122a334d8b2d0cb4b54a6295aa908d1147326c7daa8ea5698b210b15ba0e2954656ad64e2429692da3a4c52cb63da564dadc34ebe162b71ee7f3b2569da5a90a2a4b91611696a8d072b56acf6b8a92f4248c43aa4a6294a44ca35ada45296a6d14658d74095595aaba9114354e5e4fd7551a26a5c5663290b52456593a262d46d2466233ca72b42f8fe538de9385a95a58b5c732959ea39d852a5b270a352b3e5e122a744d76db)))))
(br 104
(br 109
(br 135 (k 7 18 0x295468398353939595469e8fce449c9b47d519cc94546734b03b19c519ca3333272a7cc45f5599ccf4abaa605ea8c6741eb68996254e3b2747e7224b5154e669893955e9729031652b2b06c224e8caa262c767223ccfab9394a60f472da9896da8a3224a9b5449cc663b4113a519632da9b57d1e28e9ca4298c9c93d7d5f2f) (br 140 (k 7 14 0x37dbd5f03e8ba66c75829888ea52ab52abc2951d4455e9715ea722294a8e14a62b0465a72b58eb3c88a728d91b4e68e4e547afb5c5290e28dae6688ddfccd2ecfe5b45f56ca71ae66d7d1e476de2942c54a6bad59f0705596a3aaca718e85a9c65249c3355e8396f1d42d971f) (br 150 (k 7 14 0x1832f41c83c7c6093a57b3c9290e304c52b4bb5b8a54c5155794e294af67aac4bd0b9c9391a682504a5b490b4beb22dd593352751c2947b97a9c9ca2656b3d1f41c83b5e52b527253c8133e820d258c9cd741e5241e2297092ced2f444392eeb2444972d4d28d) (k 8 18 0x47d071076099aa508ea26c122a52abc57aed6e5391d294cd8383063a94abd078f84ea95132bd9e93aac8ea9a25cd722a90b3c5364eb39ae85a4a24aab97abd1f948accbd0b24eab99e83a3e6bca67250c2b55e67cbd5753ca7b5ca1c7c47d1b5ba8707a08839ae85a3f294e4791439c91f3489cac5794f6b23cd06fa20e8faba669af294e444e3e262b733e5e83d06e621649cd7a6ce5710d7b1eaf5fd1f15e60cbd0b9390b6bca46857997a7a334d747e5283d06d24ec4e64eaca7666ca48fa5e83d06be51c4e52598a768eadc5ba9ca7aaed723aa79af1f41e96b5))))
(br 103 (br 135 (k 7 15 0x54a8662cc44e6b3274849ca669e82a666acd451f4bd534f62656c55ea6bbab33912f52b1f33938a94553f4bd3d98ca449d6d50d96b59270a565ab71394d1c9096116b3923f2589a62152a521caf2275f50e5f410a1ad6fa1accb162979f47344c608d687a389ca7446c84579aeb5ac9592244ca834546431e333908b519beb514643a26979394bc69c0b054b1d) (br 140 (k 7 15 0x93ab298a0d2b18228cb15660ed70b149d3a6293d1632b20c75529af1111f6ba630b063a3ea32629fd653d14ab128a62e344f623811ae9e90e58dd4659bf510aa3aaea62ce53a37ccb41cae9629ed342954650d63395a8469069ea94c52bab51e57514abaa1d831d) (k 8 18 0xc144ca2a2aaf08d60a9415e8ea8d591ae46c86522b29c9599fa0e8f93f94adc25c7d8e8b3a7b1d52d0ca9a0835962d7282af13958a961629420d4b41065a174141abe5e15d8e9af2911b4a56ea1952294af50e5e85d06e615a6bca494d041475594a951312b20d4a89cbed2534d714a9eab25d63a6bca4898a316e46ac5134f63a859452b51397d06beb5093a3b291d55e4a51d528c10d617c97ced1f53d46a50a597a5288c4c5487f2a53a858b750d1d2c52942d6aafa0aac314672f4ad57856ac4a34f55952927899074e5ae28a52ac5410832b54a899ae6f8b193a5c52aae22041a9487546b2b293994a23271399f9bf310b54464ed78588d1626285bac56a5697aaf08594e9da9e88a144956a99ac5454195aa50b749cc59cc4e5f2d))) (br 133 (br 85 (k 7 12 0x29696d1d3b21c6294a4d95a28e56d2cd332d2598adc2e6b769887252ac92f5293188abcb196c9c28665d1d778ea9e30525938b549d6f1f05a99b5516698a7f2d93a9c5ea8e494a52c71514e578cf3f51c9fa8f7723e90a234f5659a2725aa434d28f7716a92b0451cfe3a14a65ca726d6b475dca3d9ca0a972f14153a8f4f49662df) (k 8 15 0x32c8ea8c126d35696a4db5c37cc12ce8e9fa3e44490c9c87698471832735d6aaf0df2be8e2d69e9fa5e93a9ca3a321a72f17a97cfe6250469a5b2f13197cfcc75655e8f91f37cd318d28dbf3f8e8b511a5ad1c92c7dae16a5692fb9b4c94ab288cb64eb715e439392d4cd59d4b21dae53a3250843b4c69a0c8d10f2d23e9fc64b516a5048d4b4b59da632f25249d1d5aa32a35ba94314234c56ba3ebd8c94a9912f47cd716e63a3a8f88faddaf4b16e2ddae9398e65dcc6bd7c49d319c8aca53274191f6bcb56a2532f47c273295acb44bd1f5ad0542276a6abd5f15f4f55c528a55795a66cbc5b95e65c7c29d6aabcfda618e35ebe35d5f4719a6b9671f4fe32b1)) (br 94 (k 8 16 0x52c6449d5628a55a432769abc34d19428af3cadc69a3213a60aacd35782a9e4c11d4853e89d3054a2ec57caf8cd1d9b0715e4659a89b7c4996e4691b49d0769b5c16f21242a333652a28f2484b516aa899a909af290c13c8a2146b726d435ace499a58b728ea7a7eab234565215ba8646c1c5596e50e0e46c7cd7a094b29c8394f415089f94fa1aacaf20e8749cd709ca1caf838cb2be4e8f8af6fcbc545225a92790982b724f3b6991f079a2b1aa8a664899a608c15ad1c145a394750d27bbabe0e19b4519ab56f94eab28652c87304b128ab8a5298b360e6bcec26479a2945296725a982b78c8ad30446c1cdf0c140b3e568c298287af862ce5072da65d0e8e21d0729ed6ab2ea57d599ca5250d4790cbe1f1d) (k 8 17 0x14734c51d0e498439270796aa68f12d639a75f107214932949754e3241d4269abeaf25aa5d3c46a522a50e12e83a3c37d7caf8ca8269b5c5392d60d7728e50d7d262bd8715f5f9d89369c9c31c83a42af698a52ce5b2f12d5893244c96962d75492d285196081ed0e58b4c2a672aaa5634daf2d12d898d729d0e51b054a2d221eaad3256aaa841e469a2aba6092996a3434d4a89d2c609362c4a3529bf19428a911a54cb43c952d35681828d25ca15192f89a4258cb58ab712e23c972ca3aa4aaf3160e5391326c608a354a9483a32c52b56e295beab)))))
(br 109 (k 8 14 0x20f2d20e96cc498aac5ad4f4966a8e8cf41e530f0cf35d2d2ac4bd574966b0f98d0455a0ea0857ca51d2f54b5054233d3141e5a3156d87c8487a3e9384754abba2b1f33d27a1827d62c3a9c5e838cd51d4a562b514e9123b5d2868fa764a68e9aa660e19f470b12866b0749e371921e96a3228292a66a79258ec3c266c557ca3a0f3587cbc23b293152187a331f4788342d2d1078ec6498a4e8ca4aa0a664392f4754151c3d9e49c9aa4e8c8cb0f093cbe1e22e3a5daac46d4a4ca855e46d0713394a82505314666b0f6bb0419c9f4759e639ae12950d8c508af60dc4d79685fd1d55c1cc7a589da96a9dad795741bedeaf95e67c9e3311) (br 103 (br 136 (k 8 15 0x42c7f56962993044faa49a92a5295a13ea54d6565263aa1099625795266a28616284fe8325226b51134c52ea62d64a39474f95b29508569af291e582143471d449d572b2b4d754cb44e8aba4f452af35294c5418b1314a515eab4c8a51d4af2ac27e8e6ba3a18cea9a94ab13c88314a62b5c51d2741cacab60893cac53a7cd75489590646d0e2951b579339dd1c4f9068ec1c47666b8a572750c64a48518ff7d117691e5324be824a65a49e32504a0abebfd3d2f49d525049f2b542bf11655d49a0a4a257414b54e2d290a8b5d5e4a916254c964e55dbe58d2f50e0ed3) (br 140 (k 7 14 0x9dd1d0f35d2b256879af7f25658dd42c6ae22dac4fd0c348ba21d32448c55884d6c3332aaa1d74aeaa29fd044a9637560c74bc96a8fa8e988bd294a890e57a642e94aa930462ac652162ac94a9f51cd716b1d9d8b1294994766b07098ad4c54c91254982a0ada22b5934855a64898eb7d1b08fad637a64a96f9555c636609af0b) (k 8 15 0x4d4ab42ca923ad320e264a90a934ed67b16d2b97c3d2d28e51e82a884d17e49226ad1355f96b254085f9a68117f514c4ba2d4d32fd7a4950737c5d528a39aeb51530f24a56d04296ae53a0e56b4d6250443d6aa895621f254bcad5faa53242cd35042f65e1a5be83b3a37eea454c52e95aa950ca4162ab16d2b878559168da5735256879076d57c87d0cb4aae87b4e8243c5a5a7418e84bd4e5a6ceab9af41858a910b6b95a8e927aa8a942e82bf0b651a666bcb455a5624caf28cbf2ad524cd2537d8a56d3393c3c53a0e1b57b15b692765bb190749ee224eadaa977162a79597b8e892a4e932fc55a9e1ed394b048d8bf34c9ec3e5225a29e1f2951d8243cbf4c82ac5b4ae1f2f34d622862c6da3f95729da72fa09419d840ab237d04a08ab285335525f2d8590f18341142d325ea0ac63b21))) (br 133 (k 8 17 0x2a5675dd3f1dc4a51d609423054755e22df26327093ca5414758259c7c23b4749d82af0b38896924f294751960a9c1296fa25154fc94cc55237ca332c225be5fa3ea18c82fcd349552bca522a63331284b3888559964754edf35c49d56248f2af60af420ccb28dbe29dae5798e146abb7cb6454895f8c72fd422bd6a18233aaedf49d1f2aa1a13692adf8ca4ea71828aabd56991562acb390a6237cbf08fa0cbf2d532112df2fd1f50af63235d3128eab2ce229f24a4c95610e5f929538df8fa4e57aad824c4992f54229e50a5e93afc6ba4ed30a0a629ad1d1d4acd31832d6f97e93aae2247d3f2ae32a514721d5e53894a3f2d57e4e46d5747c5695788982d32d5ae09fa3a3f192363893265ad58eb1) (k 8 17 0x98a64712b2bc9a694aa2a0a42b11625acb507953ac4a2ad2998384c9629f2ad9626248a7c936fc64505214a61e4a459558d7698a8d1c6faad3b8cb049495258854b7cb1a0898b1cd723a50883194a13d88ea8712a08b7c1d5f49cc718eafabd6287276579af5314e5798e6ba949d94757d8e2bf5d939be931062a74b11c589326f57c57abe83838831bdae2cdbe9f8c8578af55d632f4ec6ba7da608da96568ecbc9f13197a4f3b232b35f8a7d1cbb47447432d534797843a9f474ad1d99a0edf0a92860e59a7c8ca9c83982af14f272fc47547129564a7a395a5dcb57357caf89957c64d3838a793ac55711))))))
(br 102
(br 109 (k 7 14 0x4b4a153a6e8cc1c4755650a328f25aa0a33171070d2549728d968bfa855f0fc5f9b95f23cc10de47cc5078cb5c4c5428a956af22a8ea5a4dd762b2a7a5a8ea32c10c192a8b6929e97a964953dabcc49ec55074783da84b12b42c4ad3d9824ccbd8aa6c4da3c839828aa8dae2ac6510c51284928ea9ea3ac1152af8ca55c555f0f) (br 94 (br 140 (k 7 13 0x5356d5c559575691632d2d2a6a0e950e632d179ea9a42d1d6565ab4a946f95e2bd2745c33a2f9135c83c7455c3c6237caf64487c5c930eaab2391724d3b3994754c5dc5d97452168b93745c6ba955b5367a2684cda55d9486f91f4d2cd071e56325) (k 8 16 0x28685941495a7150935062a9292a4d0da23ca124cca1e8aa42ac42acd3a29d428669cf5b561450916499f62a328c14a84ec3c9542de4288ca28b0f469434de9624ab15e53d969434f4a55092d51525182ada633d69856d3b254f4a195b9ed14f25352d494b14f451562988be9e9e4520f29ec942c53dc28a2a6d14951cd649894b52a5a4292a41e1e35d2d284a52567a56d434f53152d0fa28d352d0f4b62a2170f16246b4e4b2902150f0b49d4e6595e5192a4da2e29ec8a9c9524ccb26d1a1368b94f151beb309587a8f07558df35da6b91ae839bea592724a85b5c1fcdf6bc5d0769892a8a8ac5c658bb2f1ae57c2e1e99)) (br 88 (br 131 (k 7 15 0x94a674529494a676d1a687dd56510ab294a194a5155652c95b2d47487a969b94215e5997687a1ca769cbc23a8d968bb2be333b1218e8a3968df23caf11a478ea21d06bfa3a569968a15a87976a7d151d1a896d94aa11e59a630f5fc5da0d1d2b64a62aac2ecad969422ee322eda717) (br 82 (k 6 10 0x2cd6494d2469093539ae24c8557b4c4be1e8313a4592d949a6a490f34d528d11e418e6459173489225e49a2e495a69243cada9b2d5a652a118e6b9291d42a4e6878790f35e2f19) (k 8 18 0x35c8f37d1934c287254f5458ba170f11d6fa4e1531957dae46d5f63820c655043d4990ed328493a6eab578ab2a69e0bb6b9bc8f142475a649556df232c73dd344a4a987a968c98a428a7cbc69a37172ae8a22e85c3c8795a5daae4a2a581a69654663a34c42d4387a5a37da72523269d148c9a6851432a54587a6e23e32751bea7a5e4795663b14f611ba29143c95424a14c529a2870f1532d34e4aa298a7b0c9454756527a55194879572515ac510f4b4d392a8a464ea629ec4e1193add54d14fa6a1ec519643d4ba7d151d07b2ad2f879768ec946a11a75232469544c91646c94653148511934d0b8790f34dbe34d0f6b919639ec873109b8b87b979564ac85a2e55c3d4e2168bc3c87c64a16392b2850f11d3a90f4768a92aac87c5c936f84d8de28526df13d4f13685c3daeb3))) (k 6 13 0x9ba5a8ec9cb491d608a7cde2a0b926687152b293a6e2e43721e86a7a8ea5cc4a12cd4f0f29a8a90f50656b094152e9e27aa69d4b6a94a9c56628ca4adf))))
(br 138
(br 100 (k 8 17 0x15f1436396f2f37c4b92f6396e315bf3118e879bf4f1be45cc72dd5aa697b4512a28c9531e8605922f3296ab49537ce2254ad5b8df43da62ecc72dcdf4dc744e90a67a0e6389b1c48eb4d432a50e15d63aae998a998cbd4f0c797c74ba12f4753196b1d1b22c9d25cd33582b4d623ab326cba43b1c83b4e9612e8b99e6f9074acc78ecb49692d54cc54510b6f99e63a751b22d4637c35942c725aa2aa52aa5286338955b94e2632d4744394690ab435a558e1fc9526cb731c85136a54b91629d0b1433f92f43d174d8cf43d1d85b1d3a42c7111742d3a8ea6cb76f86f90a8396e63cbd4b17a6fc85a65dae46f9a68b96e236c74a8a934cf22b46796e8bcb51b22d4633d0b16e54a54518f696a165bb16ea1a663946ad214c5908d35e86792e4d8ad4b61e3f98aa90abb3d529ba9cb92f5b6d7) (br 105 (k 7 13 0x37d1d1779797787857cbd2121d0f9b857cbd378393b26e2e217211733d6b82e51d97c1d67043abe5e85cde96bd1452655e8e9665591e5088f6b87941cb94c42e65f1d35d5a1e4d721d0a4ac569068ecbc1068797a0f4b12f43cf54ab7) (br 135 (k 8 15 0x2e450e6eaf1be57c748e9722bebe15e5cd0e5e8b9432ad36bd897a3a41abcdf45cd76283ca6e1e50ebbac655abcdf25a579beb927aa1c74429424d96657b5e16bd27a25e9cd947ba198a13aa909721d52a51fc95a8652d4b0b286bdaf492a92c5989430c785953315c82beab5798263d0ca4b1429d6728cc7a1c2e3a55d494f44b9664f55e51a434345d336bb3c6297a2165ecc55e4c5724cdae4cd2f41e3adb) (k 8 18 0xd745d31474af13737d5e98a3a62adc2dd5e9915a51a3aa507f2a4c5a7a2ecf1459c9960eaaf534d756a3a4ec814c451a7a85a4240b5d1d6284e4895a68245976d71af1d5e8b74753210e32d2ab75292f2731d15a3ca92b49439c953412828ed2d9ea108b274a937d06b88a95c4ea19f4bb6a565691733c6b2552f52ec633d0b37e9ea292b11ca5cbd3909c9772f5966ea0d1417b375065f3113785acf4f29ecf16edf18a2556e12ab74197707578a31634ae96b0a54bb2b441d5e6faf5720c55babcdf4d89742ca712136e8628cbb1879dadeaf5b94b2bd8b07062c1c9c946b729e972f20e97b7e3aab))))
(br 142
(br 96 (k 8 16 0x53c3c93abc29d4a90b7c0aa87aa8e65ca4a24e4f5134ccc78c98c558744ca72132838c9554a0faaaa845092ea54a887c2ca14b55a24f190c74ce33390a19cc3d21232349129ccb58acf09b2b4ab629274bc39b3cb94eb6c284ea30a269e8af33d46979192329ccb58a4aadc93a1e6991a4f52d484aca249921e9ea5b19aa8aca724ec3d2d4652a5552d28450a644913a9ca7b195284bd3150d3d87d64d35749ec664abd) (br 144 (k 7 14 0x10f4b4cb654f467a7a3298425a64972cf36c2a936abaaa7456e8689a7b4509da08cf36e1e2dda6750f22cab136cab4ea348796e55962648c243c8f28463976c924c96992b12ad3a952828785ca7479184890f25c9d44c992554f6aa50d134f68a274614aaf441d5e4d9924bc9d699434bd555253d878519be4e8bd2c6f28920e89d665ac5) (br 60 (k 8 19 0x24cdb2ac99324c70b1716321c992c4d948c8dbaa9d44c6ab9519e49992409565eb2a951b6559928cc94ac8a14657a41d564659e6d8cf64d146d90756e4a4ab2a6248db28bd36cab324cf28f19a2ec497a6292883c64d336cc9b2907a2e94a28a2b3cb332a0e41d2a92a639910b578751f5665e8cf2cd31559a61f49526d4564e0495a628c8d3464ea46531b292f4cd314ee4a4a93d4668b751a66395e44d3da282c526858b12cd566d9953a28ab133cdb1a6a0ab4ea32455a75194a9310328eb195893a9ed1483a557b392f22268a2f298d5539568b1514aaaf4ca1b655871588722294b31cdb2aeaaa29953a17a4eb3c5e8b94ec1d2b2d) (br 78 (br 156 (k 7 15 0x6fa1e69945648c94c869936b152a1c699be4a992931932f1452560e988df64966ab069a1eaf37ca74f54aca92a1be87c654f44d434f68a62af451d776f94e63a4f0b0a1ba847db4350e27d4f54a2848f5952a133b3c654f50d13287494f68a41d8962b3c93a0e5d98adb) (br 150 (k 7 14 0x3154128650a8a62d8441f0231e575514a62cc4324c726d4633eea28ecf31c2bd7a51d4367c1e960fa50b252a898311853158c64596cebaa265886b1847d1b755314ada5593790ada0e41e3289e0499a1e6120e95e64aaacb312c8314b22eb3cb136c73590295578118a319859e8583118592891b6324bd33d4a33eaaa290714acf4c73241d2ab9) (br 186 (k 6 11 0xa5927839554ce4a98b241f59283a2698d04a124a2ab0b98c3c30b4c95a4e99aa685c6469a0e89a7a49c49d9f0f41e3345) (k 8 16 0x93977afb2498c3cc494b4128498c646261e69942a099259633452623254a3a92b685774c6ca929254f68ba529e878d397a8e34d194953b83885936c913685c3d19248b912483962d324a89a92c9276a3a0f19a2ec48798e8388cd95952332520eb29414953de4d14938d2325b5194c61e9998e43cd32e483a92c95e49397799c66ca3a85c9b70f34cc94664a4ab2a4bccf36cd3504ab27652956575652e59f19127a68c51f59ec9a28c9464534ca2a86ab68eba52cb954944654167a9a233655060f4534acacc493990551f592564d320f193264a3a8893254a2252aca959524a1a26c9107beb52aaab2d0b1319a2864c9451d4d8ca92aca7b45cc864c94a48926480cac43998a3eb263345c6984acaf24c867ab683a635520e98d954564863d65a637cc741c64c9e3381)))) (k 6 12 0x44de545154b11728c8c9248879466f8b763ac67218f391a463972c922658c649a51519092162bc9be49b6a333930a948d08c96ec722caf588df268c29528a308c99c831d4a4ace572ad)))))
(br 98
(br 150 (br 107 (br 96 (k 4 6 0x2341a54246adca5069b2a16cf) (k 8 20 0x691626d97b1917a8914669b246480464ce40b220cd21c51264ac442ce60e2b144a9f671ac9516e67c4c32ada5eb6ed212e87ac4cf36cbd146c99c9b4131295be278beb736ccf518a34b98e69976311399da525ea2e528a345d9228ca541cbb2bd6e14ab1256166d8b142d9e3d17a0b5450556d1143da94bd588db859245297a8596e25d0b679b6551920fea32ecaf5b90725db667a166116d0f644aca58d165228cd3648c2214bd34d29acc841be47ac5262c54a8590b2859e2c5b6a9)) (k 8 16 0x36cb116297982cf2725da5e60adc6993b5ad4f518b79c8afadccf95b7c64942559825b92b6f9a4c718242a5e5d8b153d2e3f91e16297878b142c2567698addbe4c5132558e9b0cf1dc8f2dd4611ecf4591749d0743cb72accf4b88d43d8e16289b7cc723da62c4c912e47b3d5232464a329734c64aa4c22ac8591ecf31d3a25e89b3c418b2b760a9498887cbd0b67885a5ea11464aa42ab25d6e4a4ab33c950894a51936a4230952830593690b3912e7154231cdf699572b28e42a8aa7a630f5882965eab43d19095a72d34995667ac493c2d7aaf)) (k 8 16 0x8356cd787b3c8c94255adc98a26db10f34dae1a68356e621433734e2619f13227318cce4a5a1e46aab2126e43c4bcddae93a261a6bd2c55e2dca322c972ecc734c4656e5e9465d98e2c5a6d712f2ec9528d6e5e9b69b058b4c974996e1a59eaf4294a0da558d76499e6d8cf26db435d9250956578b16989b4d0d32ac7d58cf4ad548a52346d9cc9b17aaf4ed14a687a5685522d2744cd31a6af19256aa68a33c732bd3a15eab2262a99e5595e52c64679b70f34d822dcc737c69c4c64b5c2b6d234cbdaaabe4325))
(br 94
(br 146 (k 8 15 0xb9685194f461146579134bda125e89a24b12b73d6985da24b14f65a8516244a7a1765795ab1176894f65a790b9227193244497249d8847a1cdf1568cabd133c8d3324c20f24ca330f2ecc9cc95dc089e991a2c3d414dcab0d698b26ea4ad0f724391a661124891e48ce6433e1e95ae498b265a9d21e26cd7106d2cc9270eaaf44cd7ac9594c99256d7741ccf5cc8413639a2657a2499a26529369d4f6b26844926426c7398ada57a26d234c98c3d5d9493d5752d29694da632c1) (br 162 (k 7 15 0x9790b3109b4295eb31a68ca946f95e5994a9d21e59c84cf11a35c871129b5d8d733d1623ccf4e85ba628ce6dbe2279b698a31e494a7abb34cae5782c91369125812325c91224a1521184579e49d589272e4a52dcaf15e69b5cdf43ea641d1350ca1a2665ca4ac9929d2b33d978519e4aca76832d) (br 166 (k 6 10 0x52a828c941466aa46b04950d333e7246a15210429f531566aa4c5956070a4a8a9ca4612750b5054b2d) (k 8 16 0x2e5392146099e952624c4de2c48b2cc9d26da62a7273c9292e51a1f5925a48cb3c893052a3053d6844498295d2cb44a51934a8cce4a0dd582505194e86996e4ecf4a32546f99e87850cf4956ba4f0b29e89a869ecbc2736d0d53d4e983410b99ed4c519432533d85b5a4f65e44d3da9a33c50c90d53a304cf6867a44e965aa5050a1ea095d8ca95824a843e33395d50a41c448fac108cc9c44992d744eda22513d496d32519ca90733caa23519224c9988d337ca35ca145c8a38c8851cc8b226a321697abe524652960859324c244a965b8513b2528ccc54f565825653153e7253e421a6d71a6b926c2bcdf1849d529124f5594658222519b494728d8352cdb4f663530a9a1cdb938d36b9728d1beaf99eb1a1e34dae19ea34c4d336e4f0b13a2e66e2df272960e9ecbe5b55))))
(br 86 (br 158 (k 6 10 0x10f57d4b5053713112e55b3c69946a53057221455a5460a9672272a52cc90b3cc194931304b31414b8ba50b3d532d) (br 162 (k 7 17 0x8b31d6310ad32bc44c8b2bcd3c6aa44d8cf5ca2657a7439af654ca4349623693a10ab10e4679849d13ad364867ac49d2ca3093ac93c96533cc91926119e64a755244cd711aa322c97b4cbb0a45915e610942a83a4d046a8c251956263b2a579e4a92624c5b52bcf254d96d24bd5f0c254c1d552ca97c4e532d) (br 150 (k 8 20 0xb952cb70454bb3cab02ac9d46469a64eac453d3144d62948a9a8f270d258d3d1316e3496289cc6ca2c46ba27654c48a079b284ac968529184db19294972b1468414c69a162d095294acb6d0d3a90c146ae4588c331e28af62d3b19e58d3cd4c4cb6cac95ae76a2a4b296331104589022c4c146ae469d28db20434b24325ae89972b1caa149090f0d297235b625d9e26d3135cb96489b55d545493a6090b24ccf2dcb16b86491ad71ce761a4c9162d720897534c14d8cf2dd0f57854b3cc141d721a4b935e2695067985653491326c4b956699a5621e53134c899849d64890b5c9b0e4678ca612755233d3127433f72b15cc9411a50a15624585c8dab14b8cc8dac91a42c45543c8d63ae49a272c741d13949132529ca5e87ac5a628c8b25cc225339578cf23582a5) (k 7 12 0x32469ae464db441d7235d13332b91a4792266993b89b6c842e642d4b13810d334913574f215e69d4867abc93a26579e6db6916e69890b5d134c5921ae89a624eb259ea90a4a525ca430f172ab6d94a679a6c1)))) (k 8 14 0x2c48d0d720d0f1a563190d755702b8a628cacad4ae42e48996820e325ccb562678309125c86fda5632d64a142c4ab2dd1aa68cf9e8b733c32a8a2ea32b126230962c996844a1e28cb143f1a8d1a6578db4d1925596e4ac8321e8d09ac95884ed639144f1a1ae64ac4c220d121ecb6d2a912d2a59e11995cb454c3c75589431ad1325a58cc4a9648b1262a18d6c9a2a74464ab25a9ec3d9e5549e9d469b5d6ec1))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, true), (138, false), (142, false), (134, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 1 := hmem (139, 1) (by decide)
        simp [hcell]
      · have hcell : c 143 = 1 := hmem (143, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, false), (110, true), (136, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, false), (110, false), (108, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, false), (110, false), (108, false), (132, false), (106, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3.main
