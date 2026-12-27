import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H4.R1.H3` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3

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
    ClosedState 114 238 (0x220020000000000000000000000000000, 0x107c8000000000000000000000000000) ∧
    ClosedState 114 238 (0x600020100000000000000000000000000, 0x1f07d1000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 139
(br 130
(br 91
(br 112 (k 8 16 0x11d10b3910b2d484af92f2653936cd73266210695159b1a84a724d9e2c52f27d4ab518b58d9e52821e5e5893ea52ccc5b3da691011b4ec6c5817d3ed7b4d3163c8f9d93643a5c62cd758d9e4b9369894a326b34c42fa8eb1b3da69d0ad2e6d247cd14e6625fd5fad9b656daa50d4762c4a9736367992a909dacc972aa4fd6daa6d852e155b6288eacd9211bb7b1eafd6c4f87e3fa95316b8a54bd0e294974c52d4da8c3444fb24d7988d727d6321eb6314d75292ebb) (k 8 16 0x5f9624dcc4872e428c9d2d53e67b5ca6a3250d69989439095f2feb3cecbf9ca3650d3b92a3f1d3169d8277515ce6259a3f1d439312cd36275732f08d505434bc41a6e625053b234b14bcad5285452d9ddfccf47d5f11eaf99f4346c48a5a5d96b2f8e95746d1d5fccf57d1f1532f5c857ccfa1a5a8dad4af91a5da82912deafb4ca6a36a1951afa8daed107d2c4d1464c79d8d1324be4ec9745536274bb528791924c9a28cad464a3251a449d2edae4853929515244cf19e9709b51a7572c515b454b38e896c74b5688d1588b517c59a6e3288952454cf9361e52d9da8c67a2aa4ad28ca72a95c8b93253929a9f26f5f2fcb5464cf2748aaedaed5))
(br 99
(k 8 16 0x2624d642c916233d728c8a98b133eaf311673b4dd921225c9a7216e98a192cd2e452b5db32512d55d4a5c88f176b328e3a97656a945da2abd2628ab6d9a5849dc949ac653d6c8a7ae5311b2b4abaa517253b6dba295a20b9a49bab0aab35464298ce27d47374945893e5fcc59226ab9294c9344c533498a5a9ed1d9f1111d5293e5899e14f2fe3a4fa6426ca998ac2aaa6ead49454a8d92478a793e67ae5312a44fc84a9a3ac96e869a94b96cce4649394b69e14ad9344c9a28a5325364d52d4942f8de53cdd9a29e9294f9bab6a52b6a69ecad9a264c55ae484c90a8d3d926296290ce53d4963b1b)
(br 95
(k 8 19 0x2851922433d5a51ae44895aa922a991ae8ca22bd22254a941168da7e85454752b5ae529314445195a889fc8898c9fd7cb1a7e3493f97cd488c659a4451b089a88ea544aa45a36a31fd224752f46cad1725291d8c8ab3fa8d3a47452967254bd1b444a35d89d2b44bd3251b3552c925c09da7d7764a8dae324b14663a4659ac510e6d8cd2e632588bb27692a32cd648cd35e22d51768a92e1aa929118cb2455aed9a9e911494bd2c5aed9)
(br 103 (k 8 16 0x4e5725889f25c93215c25e893688b364c6c46d394f5c2509a262ab44bc955a55929298ce4ad7097a8ca3c524792e5c2384b1496728cb5446ca09a2989b6ad444d52226ab1572354889aab31ba62cdb5cab48d95a6aad456b24b17086897a8f52aa4aa88f928a938453ae4c98d89aa5b4735c53926c98886f0e67f07e6cd8b398e12e5111be9e26ac9224b96ba4c6492258972ab1214c4b1445ba92a3c2a58b5d51d1b4e6a7569196ab34294cd384709725e8b96299a7b8d89cb12bc8b244b84a92f429e932cd5258b34c508329cb37099a52b248e91d2a68ee2c83498e1474834bae55a24c368aea498b4346cb3a62b98a727cadcf8a727eef2f1c2b1d1e2212ae1464b94748ea5c2b5112a4b170a7daad3) (br 107 (br 93 (k 5 8 0x11514d4c4a537dbc4787f5f2722b4a3529aa7f2a6264b1354c73f) (br 105 (k 6 11 0xa79bc7715d3f1fc9295a5bc67378a5384fe2fa4c870ad19d268b046ce24aa4aad265922c488a95b246d112c5c29f2869f8c93853ea7) (k 8 20 0x11b1927f1dc4f0b16497a465aa628d527a7c3153e3da2c6a9a28f2722361f8f2338a53fa7ec93455a0fe854b46aa6a9698b1522b21245722dae2b5e8a8ef3f5bd4f2d65b5b6c1a2a58535199fc4693c709a2464e16a94a7b18a6aa7d6a0aeb529a98b3e204c99fade4f091648f25a972709aa9f5891ea30a324511265925ea9c36ca546d255c9624796a1925287f1ddb6a3628b52c515315aa5ea7446c67a7a7e2d4ad3f8c9354671926dcfd6f57c5c9925298a569fc6494a6297d4627e52946b12f4ad478ad15a47962a34987f1628f15a8dcfd4ecd27e17a7b214994f8bd4e4d14789f23c994984e9112458a6899a5aa94c92c546d9))) (br 83 (k 7 15 0xbb889725089d936ad475624bd3f2ed7a4451952b344459adb2225c96a335624fb4c0a597a22ad11197a8eb36696a2d57211e875d9b6e119a54866cbd3f1fc912749f10e9793ea92ed322e4e10c6559266d916cd2a4a51ba52a6c875682aecf8ceb7e6cb198a9a59cbca6a5e58cfc439fd46c907b494a321d722f4c99d851932c951cbb6685da7a5ccbd39445c2d9) (br 71 (k 4 7 0x1c288b54a5364599766da5ccd) (br 79 (k 8 18 0x136708fa52b2428d211471527592ad28427592b12ac56aa446ca32b592b504dcc492a371d10ae1648c933946bb1314fd152953a5dae4444ad28e628e8ad564a1529728caf45a84fe9ebb93f9da8cbb5c84e519519a73b2b54a15ac92c45195b214663a14f4451b59a7ead93f9d9212d6eea32edc2c50e12c4a9315a65db748c96a28c4be2296aec8cad572162b0aa2c92854116b198e8a8a329ca045d9528c9737d13a9698a5d9bc549731170b54146b696a4b922b3629922ccc969952588895d8dd2cd1b2ec709562e8b34557aa32ba5e91ad55c92518a469c227676a30bd2ccbb889025894270a154ad9) (k 7 14 0x771b26aa8cb32ecdb1b69b85e3b8ab36c5c9c26a95ad32ccbbbf9fc4c67e34e764393c558a35c9a65997c3858a5d8b3314bb9f9bc2e54616a5ca8c9d2a5c2559ba28cab47451966b9156b56a8a32cdb2355b62c499344d93546ab146ab06b369d3c3851d6aa4b1f)))))))))
(br 128
(br 110
(k 8 17 0x135709aabb2cc69a6a1274dd9a54ab5112ec93952c16484fd525aa769b474a55e8669932f4e511265c2222cd2f5b6a7060923271f48716b1d295aa0b534562acaeca929c59b4dc223a54b05b6972228e92f535115e9b25d99216a97b84515769da951d6aa7c52858c6c5955946e72b485d5668b2f475c235470a5e98a3a992b66a09f214a0a3e5e4bcb18db84978b18da95522726aa45111aa8da22e169931474486865489ea828ea8a8f70cbc8b0a93266290a5f1b25f1166b3c2f4992949f32490b3e6227b4346cc18e91d2951146ccf6693d32521564c14e64ec7)
(br 102
(br 99 (k 7 13 0x2d63d8b5aa28f2829d19ca3928548656ca3c6f2fe364c53788af4505379284755f43936ada18a926ca78d93146c4dcde2221d46c92429baae2c55f67c28e877f4dd0f928a1cc622db08fa18f61435151f254f52154a323f966cf) (br 95 (k 7 13 0x5048da5e8cc74464a96087f49d192a23fa32572a54610b5149ca956b24a0a7a9daa6a7a3633e5f1124e54a324659ea525e34ea7cbd92ab24e5488c91a69a164a49cd32a63649d192a5464ed2f88af446a3269888d16a2a6977a0a7a4f63a4956d9d88d29e3fd465e27e438c655b243491264a32a51564654a4bd3d60df64ed5) (br 107 (k 8 15 0x15d58e86a0a77254dd3d46c5c9524d9a65d9431529334cbb27a54dd56b2ba988d254c95824dd3b17331888a74fc69364b92a636bd1368d8a12868da6c8b60837dbd3f1fd4e1fca78fe9321d46c912147582b58b12a447a1ea3929378891153b6c448b64690a2a4b1286b5478a72d4f6234a9458fe23246b04a12e4a944526cf24e6094a5a9620cf3f0cf7f5bd5f14a5e9bc7f4d8b52f51e2325cc949fc9d375d99ed5) (br 103 (k 8 20 0x58d1112a50b54850dead0e1b1a9e2f8591bc4716677398a8a32549cc5f1c34f1538b1b8591e492a225998258aa490c64862a46f214a12b4ce8f15a3543cd6d3f2a32f599fc5496210a4b1ed668b0b55ece223850d0cfe494d5468c1549118caac5465eb386f0cc7bcf836e4b43535495154154d4746d1d4fd21b18589a6709cf16224a5244855b6ee0f655b0454ab5119d84491a7b0ce8f10c851bca1a8297aa7772fa9c4798236d75568ad46e9e1b49fa5e92b0498a4a97c444956553511474e133ab6ee4452f25f77d18648f2879c47f23453b4ce142892a233b17a55d3c5697a529cc5597cde93) (k 8 20 0x1214bc30469464a95e95a6a962ab10ea78c193936a3136439563056270aec5e92f6aacc87a5e6457b2d424e4ddd58bacc945484794a9fc9d5126c8d2a64b6508d4664b5d08d465412e4a992d544da3246b174d2864d953152de8da5e5cc757a21e4587f1dcde43d262ed0f43a8c939469fa5e87b043f92aba927c59165488aa6e6f2c4da8eab5920b19290a9bcfc8f0a59fab56f2de9bc4429676c582fbb9512fcbdb626236ca59ecbc8525f1d2b459c45c2a7)))))
(br 106
(br 96 (k 7 14 0x464679295258b4f53b5b97e979634554b1d0518a397a456e878e65f84ecf51d52c9c28e4e53e3a4bc57cdea191b9791f2724f631b697ced6e9b17eb909f91eb11e4951625094adb4d89b4652751848d7cb516a8f28d6e67893a3cb728d7ed7) (br 108 (k 6 11 0x385765a9726da5c59859b4cbb2f5c24892f5ca7c46d66b49224ba7e097a7cd51b4bd25515275ca9abf) (br 105 (k 6 11 0x275390be3990ea7a7627d3693cf44f54f4ed9f6710f9aa7aa693a5aac459a7e2463a10288aae8da5c18e6a88a2cb721d72bf) (br 90 (k 8 19 0x1669f23c972dca2a7249d1d516528c85296e67d1494a935d45456da4f24fd69454cf2cc664648ca7279208d72acb725ccf278d725c9f2acb75191525d6933cd73d0e26885293e4ea72b4b84d13c8662093233c97278a533cd60ba4c99252b5c8f1c264a7cab2dd477516e8792e1667922d9f67272ab9754e844b5d7a19ed727e4ba6e7a4e69e35c972acb793a76b4867b5ce112e67cf6ba35c912944b96f279288f5dc9f33e3ab127ab688dcfd536b935a78b79d9358e84fd4a63939454ed1d49ce649cb74889f28d72bf04fd36a528cab16d709728ea76c197ab34f9272e57e27a40a3ae14d543678b4a949d33d6f2f) (k 8 13 0x589b4ad574528f6385673d33caa942aea9a49d4f9e88dadc8f172bf13d2cf06b68bf43c8fabaee8a85162254a1ae87a268fa24ebb56a7a5351d27ec3a36a35d4a6a3b695745cd450a9709ea5d3f53422d4a44a7ea6d15762fcb12f4a6a7a2fd3da2aeed22f49eaeeba15aa54fd4d33e72911355fa7a4d84cad33d8e9ae17eb9234912dc9b17e5bb5ca8a4a9fceca185c97e64d3e6a9dc75471527e26d2e5985b43c44a45575291d8a85ea7c3fa5e4fadc5b976d714a464b76bafd469d)))))
(br 138 (k 8 16 0x19f112644f56e9dc74254bf28cc75ba94a8952ab2b2a69618eb6c2b5354ed4a2dc9f1b6aca94879885196e8da746d146469a65aab57217e609525d1829d1b459d3a8d182a5242b56b82566a569466dace4d58f53ccf908a336e77433054d8eb2498a3a528db6b89dd64d2bc8db25512295524c54f2945b982d709f4d96e469a6b909f33d5fa1a9b1d64af458d4f4ee6e9093d11eb7a9e67cee3ad10b92228d982d70ab2d552a55e8c714660b5d92d9) (br 146 (k 8 17 0xbaa5f31534c119e5ca3a93831d825ba6c8724267ae592ad0a34e94349d192a46d99e6d12aea8da5495485274474adde90a4ee6425f43b28e6afaf78d23b7513b3960a948e89391d489365fa5eb724d6228d4a558b71fc59a7cc726a58a7651a5f1d16e8798f2721e679829fb5c60ad2a56484c946c95cad46b916699762a25dcc53f2953a28ca55a89fb5c9b2955236cd331ca1a7a97c753b1a663c9c63a7667a44a52628daba2326f44493589b62535d27f1b4ab5d82bd14a6b84c55b43a7f270bf5669a54847c849dafe624f67e60b5c59a7eb90a354a957a2f4639464ba95b6d9) (br 142 (k 8 20 0x89464992ac4bd41a69434bd35988d360b24274d330592ad182b110a2bf1b5d52760a9452850d3b5be429e8f23b92a8f53cbf60857686c16795f2fc5758da1b3ca1a8e98a4ec98d85193e678cf5bb24bf97ad44c551275218d96e9788cb3cb729582b91123694a4c5274bc954ed359096a254b128c98a76db1619da628ddbc6391f4f13b4a9b65894acf57c5b94a6d91e67cbd82bd2425e94a4e8cf2b44b8d76794ab75a93d2432908f57d6f27608c1514bb966b52ec9d97b449899e2d33d0cf5a97b2927aa8cc6365a4cf28a93ad65ee1) (k 7 14 0x4bcb92eca335c11a9f27e4593ad75192f5696ec912f70956d90954fe4e5a9195291b6b85b99f3129c11e9b638d32352f5b94f272422c6364a6eab5927566c288b5c34a5ea9a958214ab721d4f1364994a5ba22d733da21b29f0ad445b2a7222d7708aea42a32dc4fdb23653fa89279099f2f2a2384cfaec466a1696bd64d92946c94aaca53311b252cd69abd)))))))
(br 112
(br 136
(br 110 (k 6 11 0x4b496ae5212b4bd13a48a5a5267aac9555d52d4f53531642bb254648a75d98acd0975d97a5c96669890922abcbc9db66b1a3cc0b16b1c3d4ec1) (k 8 17 0x46a3d5357d4f1b269a7cc6951aacbc28d2f5d93126c856095b2cc97b057a2ecd32ccc125d1a224bd4e93d13e97af54b2d1b627a9f1b2a794fbcaa29ecbd7b3502b522a3a28b326a9790a721214f936a325d3a4849720e4ba767a28c53d475b2ce5a27a9f35c6bcd5b2678a34bd1925eafa9e4b99f3d60b14609b22734755d4f50cbd8972df07374ecafa1f350a1466eb2d12e5b93f9f28aaaaba64e5a6c9839151851dbd4f0c1519a70f33ece1526cab49d2f4a4b1a9cdd44f96e8399f6d2ab650b9aad744ea726ccd4679832d978a79af5b0b325db38541c5498acf25e67a7635ccfa7b067ad5176167311f4a12b5192325095aa8cb4a3cf54e2b57f58d474d4c98394731429c9554af24cab50f3259ecd))
(br 140 (k 8 18 0xb71aec10a3b04d35b90e53d5c8389d9c89fa4f3950d079eb1435d8a2aeb55b91e4c8b53649db0890adaaead67213ea32dcd736c9eb3c4ea82c934e0e2dc4e9a7075ecd44c6ba262a1d75695d53d6084eac6ba9a74516a4b9476930498aa75d8389e9b6b52ec4e8fa3aa8c4f56ac11b6850b529ccf2cd825c9b6649a24f5a651a54519b65267ac59cc744fd4e12ab328c9fa9c8fa1c6498a59b3e0e474cf60b34aaa7ea98c5a4833d6e6d966b527ea30b7588f2359b627d46a5146c59c99b2d1b21834756cb7ced5718a5d96a608975bdd451f0627e76a1aae9fe7c969826ce454635d0f23e699b2871b29533ece083bacd54930460d758eadab2ce4d92728fa764ecb7a999156d67a3cb56224e2ce8a9cad4a287320d439ca74ada929ccb45d9ae8e8d793a76c113b4fa0ed99e8d333d9ad5) (br 148 (k 8 18 0x3250f5555a46aba5ea7a60b1433e865e5514f63650e733519e56d3d8dcb443eb6314bd838d559a6227ab0a929897247d8ab743c87b5c56b3c5690a4aa9d8243c8799e8fb052e14ec11aa6898a972cd315d8c113158a7a90ab4304cf979393067ad5698a4a43072931b19e83cbc55527ba89799f551b4bb90d0c33cc1a1abaa9ce4164c5344b912e5dd0cd5aa86de24d5a4d1434b0733cb356e8a2cdc16b4d19ca4e90cf5315ac74a5) (br 150 (k 7 17 0xa4ad2b159ccd15a5c8adad34f4ecc15196e28c87b39b7612d37504f99ea7d259919eb929f9f58aea1fcb7b399b1b23e9a8cfa78b316e5c9a6c194ec1374cfa4cbc2b48f374c133e9e1ba679834f59e5e9da82a997559e8e306a2b286096eb136d2f8f8db98ce418dae4389f5055935e9e53ec6b389f53e6e18a5b94eb3374c10b3a78e69db3e5f21) (br 152 (k 8 15 0xd7635550e22c46b9c4b95ea7a324491c4853e93a4f5325eca1af6b51755b3515a679828d89aab60e2b4c1aa8ad2ee7acd0b9324a2aab394bd5a33e365553d60b74649356155517990dd45b4f25c93521592a4d753a1d672292ad95a5cd5485608c146869c84226d264b057a4e429cea42b05ba29f3964453e72b4cbc4be72b4b6c9db424d53aa1ab636a3ecbd1b4e6cb2125e8da72166924cac446ed253e733d5a85455353cbccf064a9e5e67b0433c7f4bd6f53b46306930746d9b1d) (br 142 (br 96 (k 7 15 0x2d4b91519d927a38b9a194390a835510a0a764a75392652a2c859274896a890ac49d3256a2d5a5388d55cd242dccf48676292b797833d6b49614799cb1436d2e83841d43a4c85395054edd1615452124299b48b525fa314f4bb74a79c895274711ae67b16933d) (k 8 18 0x6ecbc8392ea4a8c4ca92589921664bb14ad16e5eb554615a58b4ed2192a3aea445c8b329cb96e95a3750a41c6295ab351ce450d3551551595554f4915697a34491166c50c983966bd51c843fa5e418b7439164d94e25eb72e4b1678cfbb8b94b8a752499096b9598b907927d8a5e864adcb12f702526aa6891f0718a2856e8912726d6e5c97a4794e68acd469d1214f6b62f521b4a721aa9f29d660b99cb551b2b43265e85485babb0d586119497a463669ac7496668a3c8db4bd7264aea4f52f354c796664ac6c695d5256358d86d253d632aaa4adf2f25e9aac71b10f4f6b743908688d15a6925b54929e7acf0fe47a4e4b94eb31724bd8a51d43b685bb448fa488f9ec1c51c93679364f89f41da65d94e6db7672b51515249ea76b309ea54d15997ad38386aaccad15a59a4d9e1bb2f1215453da1ab4a8899a4c1d4ecd)) (k 8 17 0x1e45db64a909f59ab68396e6b99e2ab4f47c9f33e7ac52364de0e5c5552ee7acd0ba4295b47d65568adaa84295ab95557a2aaad6688daccb719b0716aa1b5ca7d6c172acd550f5ab3d8a2a49919b693667b3516a5c9b6689925d86d104db4f6864f4bca7b43ab8a1a9c9f17a5d99a8f97809e9f58d6a4596247b3c9b1724e992a725c64b0eb1b346794e4bb4e0e26a9eb3d078d89741c2aa5aa04b13265e87a9c1b74f4ed2e53cf582dd)))))))
(br 110
(br 136 (k 8 15 0x9692290ac55922a6492d6d89f264cfacb1cd318e5394f58b64c113e538cf21d72324b30a0b3e424c90e649b6b96392f314d3609b33b0911e49d55cc736676a509b9ea5e2ecd329c69b056230556648595559ca5a8ab4d35678a1a6ac76dcc4559a66d89ac3c87cbcc936d4e09b1bd76499665594eb1478ad29c56942378fe5d88d5994ec926aa56388f172529565898e59916479c48797753e86632867f1424c8fe45926d33159ecd) (k 8 14 0x1829ca37311b6306b2b92363260e46d0767b346798e355b636cc729d824e4a731d15334c16482c5b69734cc733da218e6d92245b242c51f4b98e53b04649a2cda0939334b136c5db24c198c742d4d333cc7564db1a6d12f63a47434e3a5cb54bd608b6a371d98cb46d97260a7a14e5c95656a0ec93059a2369ccc45e98e53b0466a7260b263a20ecd4f5b3250c12b5072e57a17ab94e66a305922b50723d9e32464cd59a162bb34cc734453b04b918e50c8f60a5edb1a6668d3349621a6ad26b1b5c9a2cf1353360e22466c547922cb15698262b263b21))
(br 108
(br 138 (k 8 12 0x27a548bf20d1abd5b49e9b6505394d67636ec618abdac88f59c87324bd5669e28cbd4f49ab6e62a50a75698e8791b41d111521a687250d2ad64844a6b31494d15e8a4a22bf41daacd11a2438d568bfb19112b61e28a9dafca3335aa1826aafca731db6b90d22d4ad3151aa08bb23c9a91aa72d42350743aa57a2fca72d43894e4aa4aad27a4c53d8891ea68d32a4c5928c525498cf63683af53e0794fa7e3fa8c8530431c9f6995262af54ad7) (br 144 (k 5 11 0xd72cca35ec94c94e5073045e98a21edb3259a1a654a0e44982bd192c533460ac5af11) (k 8 17 0x3057b3d4e40dba6a7abf93972d533466a7b1f28a5e97221e58b559a6bcd43157a588c54648f6a8db13d9a8c743ca79ba5ead25e7d17f19344c56693717e9ecd49aac5396b82fe5e9ca76d520ecd15b9aa735d5cc4453471839829a8a2c1d9a2956550ca1a32559b7451455d4a55e9b73d29e9785fb348917e4fae52f5e856b35926dcd62331083af67a9a98227a6dd153526b312e62227a9f25c8f2fc9149dab2909cced4aa292236d72504b143c6496252b02a0a459a294bf3045167ac199a5faf5ae176b1983649b7452c61a69ad756352cec2c6915e9b664869a8654ac4a3564ab2f54b310b13555a5d8a731d92162a72ec59b1e1e192b32acd55fb3438a6a20e60ac454ab73d254bf5e8a920eb16698a34cc5254cd21e4793eb1528a541cc164b5e2325)))
(br 83 (k 0 0 0x0) (br 106 (br 147 (k 0 0 0x0) (br 140 (k 6 12 0xa2a722a4a14ee5a60ac6a50db2fd414ed25a28a32ed5396a7260ae4295935dccf549464ed394b53d60b5ca2a7a9d94754e5acd) (br 142 (k 7 12 0xa7a76b396e52a8c518996994a5bafcdb0b99ca769e9392d692c11825256a26ca1ab69da5cb723d4628c9d4391f6db44284d3544c19da3e524ad47e826888facebaa8c51982bf36e72c90519a65a982bf5d4dba1aa729) (br 148 (k 6 12 0xd12a427abb489424b9a24f5524b547111a21367f23c9f43ccf54977519822dab3a8ac1a8c2d58151982db2fe2ad70bb2b6a3a2945576eeb19822366b96a6996e60afca317ea2b6e2ab9) (br 146 (k 7 12 0x35d3d4ec516e2608cda09415b6a2c91526492d34cc19dac617f4536cc158d7228aa4a768f19259972a4a7660afc48a1ecf668a327c7b30466b226da7b4320e3d9835319e5f93e519833b6bc4436d7260a7b39) (k 8 17 0xa7982a32fcb90a96b83f952d721ece609675c86291a4db5c37adc976dcdc13968cdc9bd25aea0cf435e92cd2824f9833b1395057266c7ca3851ace6dd166e056ae4b75193e28d7660963376b8a485dc555b305af379e9492925cb5c6bcf50f6689f27b4f9d93d0d12449d2eca952d149dd3c9ca9e5d9454ed3954982b927acd97c440a16697240d24a4d4541648a14ec9c8a8a36bf36e2ab1a76698db54ae4324b98a9159c8b14f55227aa92c576d719233d5233cbf5c864a86925267acd88cd429f3936d72b6a76668a7a6eb19b69fb5d3b6896920e5a54a9ccec2eca33069eaaac656cbf33cd15568ab916e439164d93e4dd5b5a54641d152fd3d5d8d14f582d70cf2fd729eb36232d)))))) (k 7 14 0xb734cbd5c8b99888c98269af5ae14660ab4a952cb41f46dab52d274bd5ca622dcc908f54b3cbd6b8a34f54b1512f5154a2bea7a1e5299258a8c4daa4d331cbb6bb14294b96b9074bc4b4e28f18e3b90eaf91f4d5895643c7f1624b46751b5db6cd))))))))
(br 130
(br 107
(br 159
(br 93 (k 0 0 0x0) (br 109 (k 6 11 0x192a323c5a98a5fb54af0c93448523e869c8b525c9d335aa7ec544a5faa6a721a29cad4cd6ac644a5722caa8b3428ccf5c97ea8b16122d5394c49d5448cb359325) (br 103 (k 7 14 0x3da5ca7bb89d52ca72fed6c7870a7ca72fd5a1c31b2f51e928a3ab3191164fd7c589a343385aa4551935531344e17ead48c8b5a9c8f8d91946d2d6a9facd1c217b294e531344e17e85315b6b22e36af) (k 8 16 0x28eb6a7aa6b1b56b3b173b0bf9c2fd2b725126d59d95c4a5194546362e762726aa9ab1cecaf6b23292884993253f4d5a9e3c464fd1462991e3dc949cc5492d5c639dd7c6a8bf7725a4ed635055323c49bf45193a6691e498b54bb563284a37472367ea9a46c93a5b2ebf9294d5314b6b64c52db988f4c52db18b13843563258e4b432729ea1a2e6a19ee32286c98a87b92b66a314358c4b92a1a3544b8ae4ebe3f4d9c6c69925a18929c293518a1b66b1c950d457275fc785a866159b23f5435cd46699ec4b3666324ab9a1a8ae4c3dafe141d9b7631cad358dd1eee264ad1c2fd070dfd6ad523298a6a94a5a14a98b264a324d98aa8c364ad2857a589466a9c28f9d8295b27e9aa26252ad4d964c946ac344c91e23dfa28eb56ac66a69f))))
(br 155 (k 8 16 0xbb0d12f706519154d8a6e6c4b41abc0da7b20c53b78ae26c4b14c83578c69f2c636551193318a856d455c94dacc465a157889926cc5656222dfb5e9f1a2af948af5fc70bf49886f27eb6b715153e2a3354fadc44262a0adc873fd5e4252d2d1926cdbd7f2be4b3b1926c8889926ca7315535579589a9926ac555b848545465d98e57857abb3b49868abd6f1556c8ac2652575574e55b5364b5f12956d775353155e220fd3da86536fe9f2b6a6d7caf9283253ea7cc450d3f5b90d4c4f92e57888a72af0df4f27e62a68ad8dea79ec6d25d4d96a5252894d7c8896e6a9fa9f12968972af8a95f2954d4c4af25e4adb13ea689715b52912bbe7cb1d3d7f2de3611b4f9275b8482129fa6a9f1b5dede988a553656af84473e6c96e63d6d3157e5347) (br 163 (br 141 (k 7 18 0xa56392f4f17c314b92f686649aa28c9cb649d448d3274a31a65ed46ad8dc6291964b1c519a68ea5b6f5297b25a2798f8f5be9a3841ed8362ac4d54ba7c1464e96abb94b9f4f88ea95774f54db7adc244bd0d11dcb9256d6318b6399293f4d13da5c5c8d550ade3587b4b8be3ba2c4e5c28ca6a7e97a8f0b62545b3d85b3badc26a7b2dd92a75aaa22926ac657b50ca491aa091f354752d3159acf) (k 8 16 0xa793f094e45d99a5c94f6299f2d15b2253184a724265ac78de5defe0894f6d2b1c26be67ca4bb99e9eab233cb998a53190cf9484fabf5b4c453d6acf9c99a84909b78a7cc54d33ea2536bb1d2ae4b92d25c4b6226ae7d3e0be51adc7b2629f2638513150d3f7713ea5b7898a932d515094369e4257b61ca1a954b14b5729eaca96abd36be0e15ab55434443d94e47add9f2b0712555b478be56d312788f4b847c458eab8adce50d445294b4a8a729aa5a94a1b4b55efe23c4f2dd7f378a4d34a511e4fb82c7a9331435112d298caca6a1b2db7852ca50d4755baf861e72b4a5a5a6a2b7c75354ac31ccd3565aa8c469f3b)) (br 141 (k 6 17 0x2fd770b2a972b50c92cf45891b3508fb5aef4f5a85687b08d504b19aa4b8366d6b5397f57668b59ac530cd7722d5ecf2ee9f26d67) (br 149 (k 7 15 0x2dc9de3d9f1152956e17f3bd38ba8ce4ea12b73ddbd7722a318a33d91529427509519ed6f5f0a75a8ce45853ad48bbaac64b89aabe7b24d3acf11db4a9a50c8f28e2a455315848a9a2aaa1a952d298ae4a6db4b7d2676286abcef1e1398aa622bd755b69b3b64f0650c4f8de27cf6aba873bbb86ac551d436d623cd51aab52229ca8645abd9f4f) (k 8 18 0xb7aee5fb6c4d632928649eca6ad28aadcdb1a642c78db1255a9a6b717a569625a9c25b9aa6de3d1e121495460fe792756a69addbf2328a99b90e9d77b785894a569926aa1c69adcdb5fceca6b4e5f88fc7aee17f3b1fd9f439256dd4c1b72552a6a496ee4eca1b6e2aa6d7c26b194849ac556a32519455214d59acf2be5fd6f2729aa2b5f9dd2c5a509968cf5a6729a8b9426622d2c28aca6b5398de5771315b4e25cb6d5190931484d1325772735f8a8324d1c2ab6a48c99ac54d50d12e4c726a9ca8ccd88cb50d19253531456861b29725aadd351588870d6d4d4c5159c8b6af4e17ec845453123c99a185a946c9146e123e72172e1295fa17ea3292b5335ab1d9d8db5ad5f26296a2aaba1a6acee974f))))))
(br 143
(br 91 (br 112 (k 8 17 0x224792e4991317ea7a968b356856d5c370f6559492550ec5ac667172b1a5d9e09743b162e6c6cf614274ada2a83776a91b27d92a9314419562d87b2953127c6e19e5f2973ec584a94a7b27c294f64793e37b18a54d85f26cd533d2e2d7633fad45052f9ba92224972958a13f4d4c5922244deeeb5a5daabb15f2595f59c6e5355725e8e28ec7d8f3e9783d9664f92e37bb96f19d7325d8b09720eee20e5f571835ce5f9f52cbed312fa6b56534a6b16ee52855cdd635ad2e2e66212a409fa8324d9e13dafa5ea594c97a96d5a0c9369abc3f8cf62d525793edb) (br 106 (k 7 18 0x324589924ea1c5f0beb189615a96aa49d0d14ba2abb43c245a8b509f58cd32d6ee43a5c6295b1533e125095258992109bba5d451fe529122a4b8972ce129b12e59a2a2b4fd10e4bac6cf564b3455521fa8e91d84ddc64c5546b9) (k 8 18 0x7d534d317e9d2b424a952d4ad1bb3ec58a931cbb274ad258952f87b439370924a34c9d2d53197c748da5ea695a5253d485334dca4a8ea2a6e96d345367a90a5296dad6126e95a531b8492f2334d4255958d5e25b09465415245acbd618e93798b442a51abe94134d1b56a5a2b52d97a3a2b4bba74a364ae48a8572fc69cbd2598a3a14aa0a425c9372d55198cbc5cc6da2bd05cd1e62a8a32908599264195eb96797e23290ae5a625e5cd14aca5a12b2b2d52da49478cc74a292f9b85ca34b5a4cc5a2fd16990a5a8a897b44b91fb290a5a8f2b4cdfb198e82ee534754515485490b2da68f3d2b29ea8f372962c5659ea4299a6f5725a99b5e59a6e55d49bbc9612c5))) (br 99 (k 7 15 0xc93142957a6c9bafd062a945294694b26128e8b10ce3db2663251092bd4f8ab0aa6c6c0f6a7a9565324a6ac45c92ec2a7e3633498a9413eb968d37989b2bd7ed1c6899262864a1c9727c6e9a28f109b1a9e3250e7b8d866992ad2143361294a3e4a09f47662a4ae4c5335510b99899b2146466ac49eb45facf109193314764adb) (br 103 (br 126 (k 7 14 0x4bace5e561a3a3a28e4bdc5815268a1ecb595747067499562bd5caba5e62b954427cad58d722bc548b9abaf662244832b59b210a3cfd214cd315ca8a66a3b1907751d1d25e628ca52b123a2c6a9abd9f15a8ee1d0e1525cd54ad474abb38a7a7cad173554752e58cad556ae2a433abe5691b4bd3a69ae4cd17753d2e3bad68ee116a5895a98a8a152912b5728e897a457f58d1d2b55ed1) (k 8 16 0x19ab134cbf2d4bd374d10e14c509344c9126bead664a8f2f3384197e5593e67bb847cbc6e385352e45c92aa912128452b85293465eaf5850e2acbf274a925e87ab8d13152ead0c52fcb1344c9848b10ad54accc5708a90d15690a971c25ea1d7212ee12b4a52e4bd172c53256a2928caaa6ea3d771263250943972ad66870ab4773069757c6c4290933454a6ac94398a214ad23eae3152f251725884f9228e9dd6a2c42e48370a528cad52e34d3a438a493fa28b955cb1a0a6696a4b09125848acae68b29213191455c96a58b855229241a25551f4ad494b90a2a1c5f5de5699c659ad5)) (br 95 (k 6 15 0x2bca32632f57d5318c52a129f36c95a4a0fec93f4d53665e49abe4faa62bdb68711d2e4a59796b4bd566dd9c15c424b910eee2b99d4f1926aa1d56af9312e4a5978ad6dd5c97) (k 8 17 0x5296270cbc97ac657054ecebd4999c5d98a770214994ddc2cd9782ef6b7097a52cbda28703bdac5ae2a6ea1d375fc1a3773b95343a6f2f7e8669dd37495321a2874dd46ab24adb23646e5e55ae699ac69faa66d92f1ec6366d8f1465d8a6ccebe57ddcab176c995f531aaa695edb4389d2ecbba8caf0ce578f7530f6bfaaca28afc1a96a9a632f36e6e46c8d90937531d98bdd752f46eee4ad1b5ee9e46ec78711ba7ac7cf2365195a3870a614a36a9fa4bcfd6e858d2b5d96656b8509a6a62670e14269a26d4f58ed26ea624f1fa19cadbfb4e51a373fa3a7c2eca54c4dd14a5db4cdba397a19a5997a5dcbcdb57a3c19c531a67b18352c6ca637b51afe34e37474fa5d57)))))
(br 99
(br 95 (k 0 0 0x0) (br 103 (k 8 16 0xcdbb90e0e33519a5e992a90f656b169f1118a47ce4a697a62adc31b6658d552832b4b53d4e6d611e3b88d27d65474bf9f0c98e8d1326125c99b630c59c97b95d3e8e1a26ec2462ae4cd1a27eaa31d5045c98a326133523ab8a56a3d3eee2b266a8a9ca6b9f58c23e92a5a82322ae966c9316734faf858cd5635053d2569ed3eaf1b54c69e224386ccb318ccec98f711a7853cdda3c451e444bbd3eae23b5f51cc59c86498b1155d395bccd25) (br 167 (k 7 11 0x273154b47ec844b531888b7c457f8a92d5769aabcec8aa775f04bc453990aae96b6c18b398ea567e92b1a25c9fa6297b2d2623165a9f88d1c6c97a6491556d4d2c6bfa56bdd1da763ca0a3a90ddd3f1b) (br 171 (k 5 9 0x22aa6895c56775f07f9ddbd5336c9d93baf82dd1f3b5de568d86ea9b5f439b747) (br 163 (k 7 17 0x88ced1b13b46da2b72126c97515ac92ead91199da8a8ebf5395291b236d9ad91da6888e7c4dd2b475fabd989ba9f2229c8d92148f28cad3f53918b4d236a6d6c295452e6225195a8d9fa973753e256d1109629929f5b8fd4a5b77f1333356988a328e92b4de369c91146c62add6665d674ad3b474bd27cdb6e9394dc8e93f1bad92b47563a6d7c2cf3b8ea3223c98a7cb78892b464cd17268c75fb6f) (k 8 15 0x3154aad915a69b24ad156ec2484a37632367e9ba99a23452622bc8aa535f68859c256321cafa6c425114fa9b3164846e13772bf6326c20c9b2c612af62adcb7aee446be3f56f06e9ee22929fb7f4f888a4ac92bcce1b264afeb0a9a7ea7c444fd4fabe6f162af518af95ea319d0e1152ce22a6b1488b44c95bcec42498a2a19262c2531c99ed3e3384954d9d9615346ea4b392b6129fbfd4ca8ac622ab9295314f8de146dd3355e0a59db146f2bd6edb))))))
(br 155
(br 91 (br 87 (k 6 13 0x832ae12a519b625774ee13155345353b4c68225652d7cae58a5ed113b204d18aa62b913e15d4d4c5094bda258aec27715295a2bd14a2931b564994e509a6a62e10ad68a4adb) (k 8 20 0x46dc2a32950914abb11b425462193a5a9765887e0c98ac2451ae48db849e0bf09514e14eede0c984a77154954dabd7c13b48932c52c4b5519521219da5a4e9faa35c9361099da8d4a18b095da621371b4cd2b4c459a7321708b9295315e8bb2a45d99c275728492170a8d92385b69f0689724b6cd4d8494a708a3282b2946d114ab293eb538470972b2b244b5255c9c2d59d9092949d2ece13250e7f27618a6a9928da8dc232552528bbb856d4969a1774ec9b21d925cc8529444fd16a5dc875db86632f)) (k 6 12 0x1110b190b44bb384589325e956499662b52b88b342a2dd2953988b145897a384a52f50e4993e24d8b1b4a525))
(br 103
(br 159
(k 8 19 0x30e99b6e5cf1ea723251637472667ea5f672528489f29d298da5e2b48519ab8aab319281ce12a95149d34c8cb34e16a898c65354bd2546c51cad5ca63292c4d1385fa3f51b514345fb313842d5aa29e370911ddc27cee1c2fd2b54e354fd4945b4b8b3192489ba4659a70a9c49a724f906649dc98a8a70a5ce79f0c592a5e8d8a96a8aacc5457e9a66683b99245ad6199b77726294992849c2a70dbaa9929caff5725f6739e2c4bcc5a5e64d5c6499a6a9fa8dddcee25f670b9559664fddcce13e599dd772ee67a392c55c9759e2a869091fa67192cd2e49792d8c4e5aa969fa505398dd3c4c5354bd2d4a5257e83bddca78d8399077714a49e5cdb21a97d9c70a9d5aaf)
(br 151
(br 142 (k 6 12 0xe109320d6e51ccfb84b9192a72f8a515ca7106b7bb8a739a9eb51aa628bb90eb7648439734729c43b6629c83bbaddc2d30b92c6426487ed24c970b3457d3352c68972ab14cd35b94a1fab729d26af) (br 146 (k 5 8 0x2a488b2464d4541043c8557545ba15ead5559a5a5215459331) (br 141 (k 7 13 0xa3d250d554688a957c9d3f5612d5495c8a4c85474459a3f4d12dd5f45058b4c9eaa4cd15266db50e51d4555ce655c5496ab7c595e147a0a232b5cc5ad8551bbb842e4ce5793dc38a8b3e5fb5ebbdacc6e2d7315eae70d7f67e8f4f) (br 134 (k 6 12 0x262a2d1d714ae22908a91fc9d34c672b592cd2ea3370e23c8535516968ad2148f25ab74e9455d4cd5745bc852d69b844fa72568e12b48324cb12d4bd315314e56eaf) (k 8 17 0x9c9a3310b9aaa724fa6ae12aacd1c26686069f6b5f53524d5e126b596b669934f172689934510264956e1b386690e93384abab849b34a1b84872bd4ead155669a24d5c28f057d554970977244871736f2bc43d2d4398adc27a56aa4c5708932a4915c89eac2bbb02e1292aea72b0a8628f5532561a2ae53a34410648a14b7aa93d5693e9cb855e2aab4bf469ce42f6eaa4aa43468a9cabe6251c2eb5751d7252a62a9155b3abe9e4c54953ca4a8a51e9e98a4483634a3a9f7f0a1296926e94f52cb2d1662c926aa0a8a61d5751d7fa78af98ab59b1128e708d127e8a9ea9251e9e9ccb44d549ab922c694f2bed253eba9c8a5a72c0b854f0cd386ce5390ead1c2384bd5798ab723e432b0fd5c96a57a6329)))))
(br 146 (k 0 0 0x0) (br 163 (br 149 (k 7 12 0x8e5baa4b52125b89729cad2dd6a44543548dc29c539aa8b1b956cd12e424e15151b5493a230a95c971384d15a8b5334bd2e5aa29d1e1664fdde222a56e5f212a2a5a1926ec24e14c52d23699d15522b42331b4473ea70a2c6c9eb30b6c7aae8f19d9a871aa8489327c4990e47dacbda5d438d86716c66ccc9122c9d25e234f) (k 8 17 0xb52de623f46d262b5326729ec753519a52663110b9314c92d63a98ca467d7b5bd5d8eab2bbc6431ebfadfbb0cc3b96e53e7c27cee5b92c23c7b18a9f55cee1cd2e5bd8c244a542545466537725a356725ed3d6a6bc55d5f63f8e8725a9ae7c23c1f1726725e7296d3caaa8642652a7ddda606702aafd16529ca6ab953ca485f2e65a9e833d05779ab84376b6a4a329ea6a5553d94c255216258c67a0884a9eef354759b1b2320c998a93115543f6629c939a2aa284c650d549431513f4ababa871923cd52b488c24546226ac347e9ab1d14388a128ecb59a474275fa5bc650d0b78ca53775a9094469f33)) (k 8 17 0x33a2afd3551163c98a5a9a9214b531b5915a99715642e66353354a6c455fc382ad6b4babcae45421f0f5333d0c56ae2888173712b642fd354bfc44c9999433f66a4445699288d0e624cd313563b7707ea7288a5cf63391d444a0ac69cc848eaa6b5cb6876726a9ea629c8b8992aaa73212ef1599d5c50cd33395e19cb58f65ad8333c454d0cf3915c33aded5b3854c454d4e48f23ad54b8d544424cd3438ae6ae3eaf2b2e2bfa86b1a564b5394aed657c67c382576b579214bd045aca595a2264d1543bb9212aa95dad774f6af1b)))))
(br 95 (k 7 19 0x5dda733828d354a531294af2eed7773bace53aac354ae318a7c78d52beee37ced5f2761aa33ced2e53abe9f1312952e53aae57b6c2e4d33f54a579412e4324bd59c84a288759d67116682cca55192166b24b98e82dd22529521fd76c92d4889351fca96494acd98cbc19a172cd649aa6ca1c52d5e5e4b9b74f) (br 91 (k 8 15 0x7e9529db84629a2434ad315c2af0c990a36b919295a5286d14709725e85dd15214e4b564c744e52d243455c8910ce8726c524ceb7ddd47139649a26ab4e3a25a90a8c7f0992b5a6fd1a25698a9170870b14bd13946dc2d54e8e123692b54c954acc16b49555511925d9a721242a8b463a24269aa2c9b691d34cd5a2862d6d8dd24a4d0d554ad2d0c534e92256c9b6826d8a68a8cbb34eab210bb34d3aa2c35c211d4491d46e92d1112a2aed390e144a72c557d34514b952496c444b5225ac75a25253927a68c44bb1495a4a94b5a70d70911344bb274b93858aa509d4e4b50d32f47d2a529496a21f5252853a910855d93a5aa6c4eae5922d5391525696a2b4b569c84296b4bf53969c444ea430d708b509ddad4b418fd4748da4973214a47ec44a288390ad226c35a331) (k 7 13 0x2051131462a346ea7ebd1ba9faac70962166e15c9312942a4b990a22dd5e92b2626e96652e5ca497288d3c70a228f292a097288d9d9a4854d2cc90cc529294529ba98c446eacf0d1fa2a36b66dc22ed625594b7768a1c46dc22eeab90a22264ab29511b3899444de20c912ec6f688689c288ddc519bd8a770cd2ecb91bdc21bd62498a92c4fd1bd7aa7))))))))
(br 112
(br 151
(br 144
(br 103
(br 91 (k 7 13 0x3f50d292988e2b5314274858695a7e96a62a5b3b23e83adea18419b498e9677b30fd18d822d9525a8448b67b18da641834cf629a54892ac6f771fa598fd69906870954ac672455643886a82954c506af) (br 83 (k 6 11 0x4b50d535311fa5261a968dd3f52d436b25d12a5c8af5699a335bb111825997256a5a6e92d5aa049d8be57b6c6696a28a43116609661a6eb245ae96a996b5deaa5556dab97f5dd534ce8735) (k 8 18 0x1326b20c1b9faab14355a2c5a9529f132b31a63745134c731fa8357846abd1615eb5ddd332d6c3d2d6647a1c99a86118669522599c37a7b3ec595353cfe244205224c9ac5334c9aad699a96832d673578b59acb59cc834395318b2bea6b7aee43e86ab4585c9836295aaf15e912a4cd929a1952b54f98715a48a9264aab6b155b5dbd3309fc1ad74b5994b5ac178fe338974f16a3717c7321d1f070e63584c9acee1324a99c57266af276839fc54932775988d25467418514cd4b6d6ac902af43820e22af3251610645abc4ed9a60952258815799c6495c4095d444815792b9daee7755d9c5696a0f6a927499122628c9668996999c6689969a1c4c95d66272878ac631fd774ec53d3b6684aaccb954982670dc6095d5757)))
(br 91
(k 8 19 0x23a96ab4a9262a4a3a96ad42b491214ba95a57a36a928dfa28c8ecc54d5aa8a968ad86b442a5faa289d2b5a696ae4428d12b69a4e96abb20e98936519315d96a12b5520e59a9b0d1075795a59b45312e5a6bd1524c5455353a42885274bb2a57a2a4bd2155a345494c56a2b4b59ab24569523456a4e972db2a28da5aaa89b5dd120f28da6d3b49d662a32726e0e10651956890292b536298fe55c1d5e15551ad7072cc634e8969ec57c1d6a4745beeeaba4f4d5db14254b9aa8651c45dcaf49eaa1b63a556569511d4aa161a2ed3b4ac1bc7a555065552b435433cc758a4c56a4c44288113a55aac357a55432af44aeaa8ea540b640abb554aa62b29d4b57e8c514962c74b9173594ee5ac1)
(br 87
(br 109 (k 5 11 0x15a4f8bd2c581a5b46cda7637531a9cdc376865ca9298a9ec5a772716a5c916a7) (br 79 (k 5 11 0x28c8520f112b488a362aa894a5392b2b98395a4b4aab766ec52ec4c95ad3) (br 67 (k 7 14 0x6926aa90b12cad22ccdd348952751b23ca34495216689164a95688d4cb3411e892659abb222b90952351b44491338e23036b0a65d8d78354d1e33532d33065596741c6e932989662b4852660e6fb586ea5b6b2e8869bb551bb0f4ad39ac84ab7622d1) (br 43 (k 6 11 0x2669dc9c774dc3ba6e4b4d5111122196640840d9d3b50cee3049d977a1b75319b837686a7a669dd644a98b8f4d64e334bb34d4e6f) (br 37 (k 6 13 0x234b12659a6e8b1629a668c1c4690267099ac8cd31447c7a6b2720e989ba5d9a3370cd23a9cb160e16a6098aa0c1cee1726691d62c1ece3166eab) (br 31 (k 6 9 0xa1d653517350e0e9be6c9ba4f3b30270c96b04a8962ddb3858a54a72660f6b13907fb596fa9a0e0e4e51d43e4e54dab4ed439b976ab) (k 8 20 0x16f49c93a0f672573718a69929182599766999a83a0494af499889624b7664e4999a94f69d2759cb7c1f1f830a74de22acb1f3b182c29ba28c5f2cc81264ee12a56af49115a3998a59a34b12660e2c5812ee59d9d4f6b1726ea9a244bb262679b899a775963d3593937099ac8de40a6b773b8672d6a1c3d391a266a8299a0c5a9a29183aac41c7729e22c7a6a1327715ac0acea713307b587729d279d89c1dca7b58f22ecd394ab24a44892a53a77590918394e98dac5193b355e90d15ac524ecd34d023450d282cd23a98a1ac14c8914e50f2ec62a043b9036b18b35091838ee9bc455633)))))))
(br 143 (k 5 9 0x26cd91779b90e83a7c2acdb34c9b27e0e5da3d57) (br 131 (k 8 19 0x6696a214b560aac305b62f4b1c18c1a874f5bd8b55a8c6698268acc4d8ae31b4c558b92f4f62ac55b8f534cc6dd2d434d81527b2f5925599c2accf7f1924c4add28bc558fc2f9beee13599a637360c8e99343938c1324b30b537592589727b398a9a96a1a6c3da96730a6d0da5b7ab2b2aff27df9430672f8e636c6ec3ddca2a979f286b9b0727b88516e6c1dbd4b5ac4d97293b6c26cce458fe4c5455464eabc5a9c434b31ba86a8d927e8a32a4b3688a92c4bd26c5597aa8a9c9bacc56a2d9a335452e5b22e4a92c49a9fa5eacc5ad664ea3c47a9da6870aa8f2dd4344d5ba86aa4b56488b2ee555c36069e39a8d8a324b92d5b29f) (k 7 15 0x2864d956699768749c4c50e4d9561573118d371bcbe2f4d93d85f1ee9a1926690669a1c439cc9b15c63172649edba23a98ae637a969b62d825550d4c4a1a6686a77590b50f631d54ab56582699b281055b04a32b6aa5c8a2b34b5a4a620f64395755514ad6eb242dec3d569abfaee9da8698b6cc195199cd64ea71ba4385195add9b94e13256a9d771dd3798a9a9f))))))
(br 128
(br 135 (k 8 20 0xb115cb515f43a4eab156db0dd55d4d4c50e93aec2f5b25a9922f4b921ac95186495fbba1c3715c8f69d972ef375d9b69f098a669fa9abd17b0d2d5b205add5557ea1ab2cc54553458d052d28c4a952ad25a6ec459a17598ad2fd2b4b55c89a93ea9364cd2d592a70d98a65d9063310f6b60c20dfa5d91e4d92c4d91e572ad9a5c8ab2949ca1a88b753f688504eecd244bd2e5376dabc6495618b7ea9d2d5a856a9d9a2a5392d4694a1de54db3bf466c44ad096a1a6bb384c9fa6b3b8ad419168706641b0645a9d5ecf) (k 8 18 0x3353516ac914729559668bb1e4d92a4ab265930d12a56a1a5e922969521fa48a725a93ad52f54a3d8544a4c6dfa4eb55664752d2ecbd4349da6a622a4b5649b6b710d52a9a598a92d4b3649b69f0a5b4af254ab25a87723b2716294cdc88a5293a3a872ac5ea3a52adda221a4f52db39599bc6d2b31e1e4a95291b4eeb32728a4a8a9529ba52e63111834ec4bc782f6ee6f12ed688c7451a228eaad9a16e5cc75294dd116dabca594f16745545fa2e4b396a360a198accc92b4af15e56a7b114b59a0af66a731b35535958fd94856c45352dca3a2264b363a10b4546c59cb456aae9f8ad2be3696b361a2bcb30ab7e92a6695a64c444fe1aa8cac7ea1b291623385691e3fdac3310e238ee7b5993e57832bf4a52b52d2bd6f1b5493515eb74b4a38bbaceae5dcaf5bc6d6acf))
(br 126
(br 103 (br 141 (k 4 8 0x16ead17143a7ccf90e5baeea7d1ca7c757f) (br 135 (k 7 14 0x438e683a7422e0e3bad4d3262b10f62c494ad57139aae18c5b172589cf161a654ae4b143a9c359160a6731ac83112689baaaa8677106470eeaa9ba6897257b3860cd63990645d9c6ea1a98a867730645ddd0e2d619935a9b066b286b59cc52a2cb5ace99a0e0e2e63332f6b20d8322d4eaf0ae338b94d4be1ba9a10eee5ad4359d875dc3715c989a2bb9dd5eab) (k 8 20 0xad16eaba8e56cf4418b75693f311162dd3a51cb75a9a621c7702c732dd5f3913e3f90a15a9d5b956274ad599162b52227248accc8ae4ad548aa95a2bd9c575455a6cebba8699a1ca72dd5e66895244ad60c44b5a66a5985564a5b3a8e5b89dd554353e232d0b5a3afe2e673290c3daea257d479c8a7ce66662e97071115c8b9265695e44d51351aa8cd304b52225bae692444527068fcd54726b514e6622dcb568c754113ea0a8e568a934cc1152ad1574727e2213160d1e530d))) (br 91 (k 8 17 0x5c93a5c5478da1a83a3a8714e2f90f7725aa6a924c63a1727988cecb3a76b58a55353141d06af23e88a3a222832aa914aca4c752a19483476ca524894c4ea49d2b1d491528aaa3a955ab04112a5438750fa53a9582bb21a989425697225582bd2d2304ca9691ba096a2cc6993a54c1ca5508952cd2744459a85079e88ea5aa0b044aa56aeacd4d49d1f41c7d182b4a9a83a4f3daa9554ac9117749e8e95b044ee56aab4c6094a20d12bb86846c9f51acc7f47c852950707f5991252b4cc15cb5488a5693a3ea0a1a4750da6895a148ea4f5523693a3ab59885ac7541272baa63274360e17a48a8d66d10af2b61a9b90d07520eab1147582445a2db) (br 131 (k 8 16 0xb1689b266a1cc586e60e4e375369d8bd2e50eab10eb3059c74a9aef0f438c6d323a2f53686a52db17a4e9b249c734ecab609366d9a64a51d4e5666f166439dc599ba6c9b66a8b36988eb4ca928cad2ad725a9fc6c90d21eb12b53d52551262a4c759a598cd5a97215b2743d1d6088769a9c4759a5e9726e9a2434ad294525318e95acd37466962d32528ea625699abd21a9cb44de4e466d434ecdf1d43466c669dc9d291f8ad294b6b34dd19a2196248b4cd116b60d9a5ca1c963048eb34dd4e556af172519aa6e9b69f) (br 143 (k 6 13 0x772b24a52d4e6d630448b44ee6f4dc2a7314759a2ef6b565a2871721baafa8ebba6ebb2d5aa3557a4e54769a7c57a3d57) (k 8 15 0xb32eca4a62c1474958771a666a9c5e99b372626e92b66a1e221831155848c45396d8874e4ab36e521a260aed5521cdb2b64e534c11dcdb182699b6a749c60aac2cd43a49a298a9a2cda6878e8346929ea9f272eec1d9c66d7695cdc9b896938bdb3a9e87066ddd0f6b8dabc4dda66da7c60e4e399366999f286c5c9d563d8526e62ee86c1c9c569cc9b0b12b59a6c97249c9b609eca398dc3a4e3353549f164daad4e26c4dd1ca36d860dba98aeca3a96a334c5ca9a264b9699621e4d36687914aa6a66d95ea9d0e4cd372e6cda869b8cc59cee33a6e4b26e53ae693abf8314f6b086b34bd4494a5ca62306cd2e5ba21add4c5a28718268aac435316096a4cd9a5ea4e9bb6d5e2ec5cb5458b74b52bc3549923d0e5096229d6ad336c2954e5d955435a66aaf53f0f)))))
(br 134
(br 108
(k 6 12 0x304d32ec4c95a60859a749dcfcd315a4292ac193a9c6498a9f0ad5994619b5515ca4a7a88a54855154e29cc6162a73147f6d8649a6a72cca34391143c4ab24d53153f07)
(br 96 (br 103 (k 5 10 0x16115db4aea9fa5a6d056da51e5396c51cc92b6528ea5b331495553d88a37572ee36d5f0f) (br 87 (k 6 12 0x11a950b7a870709c573069da9cdf8f0ee8394e2ba9429c8a599571109b2aca36288323d4a20d2ab714daa92752e1e23c958e95adb) (br 135 (k 5 8 0x52a6cc1c9c4d86fcf86e50d4755c55e2d83938f6a7) (br 131 (k 5 8 0x93aaca33069dad655a9c2954e6998c55b6c4a5225dd31a396949e3a292a0a5592b7) (k 8 20 0x147a4ac33327757292b0a44a3057547b394ec5a62674db3e19c5bbb851d759f4b67628c9b11c6e0ca64d24a4dd5714b451da5614c64e33f5d14636c9d4b28298d5c3ca83332ae326bb8d14a6284334c6749d2a32a95294c52096152c9b5188316db7690795d85b41a3a64dd49da4ea39072d2f8c508669a5441136a31464cb6c4b6764d95d5d51b4cd69bb80ea3977cf86e274992564e6f0793316d6926c770eebfa8c368992ec9d2d8832ee663252bab82b93a95354c5295465f0f8488faa32c41e5063ea94a92cc52a9c1e58aaa8fa5e94a9b162851929d178a394929d7664a3a9b1360df1b2ac5525e2d3114648aae96cec51d228e9932727adca394a20c96ad220eaf274ec8ea6d6e8f))))) (br 102 (k 8 18 0xdb23c7b214a5162992b559286c5cc42ecaba3b2eab855d0ebb2638334c631ecab938ba90652af4bb1629910ea32b54f0f0ad53853966569628f55853aacb334c671f8b328ea5a9cae258ad2c4c534cc62b456962a76d8ad133244f25253a9f9a6a7378b12ccc53b8a72b4db314fe13aab12753af4ad2c48b26c588ce45a8c3c916b316658b4d0f07266474bb43cad26706146bd264662b6762cf9b1a65d917831175343907264ad19d271ba9888360e0e59a1c9626459a1cae14b671464cc9c8718387a228ec1d562b5b6af043aa4855696207f4ca0ec92c4d52b55623b1123ad523b072b56643d1114e991524cab51b578ad2c51ecf) (br 84 (k 8 17 0xd514e4aafea49ba5514a4a95a505496a9b45e9ba6899e850cf2b56634caf46d475b8b72b5762ecb7688dd5e856b3c88946a749cb764d1468ada2dd35b0a6233e22a48cf2dd920dd98a82a4d95a111b1c913794a53db4e944c74a4a5652a8a4adcaf2f50a15ab31a2b72ecaaaf2b2b4cbd19e9396ec9a2e645b8f68793e41d925d841b4d7a14a2090b451ac9512aad67899505ba1a651addab8d0a55b97614a835b4a75e9695843248d4a52aad679a243dab81262274852f495a2898adc2dd9269a9caf938bb5fcaf8d8a71929594dd4b115e4f94e5a4b35b85895e7527d0f2b59f2d) (k 8 18 0x67abc6e9a2bd1795255957b142bda2539b63456ea4888966af629929110a2dcb3628b768992bb0ba2c2aca228948891348c1a7a7158511214f236a9264b4c6eaaaa68dd2568288856a9e62309310f2a0ac345bc8d22ed3213e5ba8cbb64862a4431724699243152233e96925244a94ac913529298de5a124f3351f362f4c92ecce265794c70a585494c68745cc9114753119e5d9a614d257915a5db2499c69615e4449a4c918aaaa8641e8b49c0898b24992637914564b52376f3610c2ccb02314c96044a33a8749baa746986ec9c772cc8736d5e2bcd34f94e14f290874495e112539428769da47b2cd6e2bd9e27f491e53b2d)))))
(br 148 (k 8 15 0x2a4d9839828799ed5056b04a1ae8d9a2a723658b3d0c5b48f659982538c15861e15b55585433159f2d1aa535a65d85ba1e2cc8157b14cf3542dc9b2b4b16ab4c53aed222922bd8b4d2cccf968d32ecd59c8538e3314f4204ab4b4c95388394e6f5799ead0b3b58955256e67b142e53d5252d5ba1e67b55822d3915fca72e4649161888618b5d254bd664f22e5822dd278d9f45594e36d9e57e6c29cb9aa8aeac34da4cb43064ea58db3254da28cf96d0c5b8b767b556b1d) (br 150 (k 8 15 0x6e99f61605711ba4e99e6089ae16c2b9044b7460ae6aab68a897249d8b55b0a9f691825a96b36d355793e34cb93054e183474d59e13a50b54db2cccf304b93440eac133cb12cd223dadac519eb55bd2433e8ea896751e3e51d27a7ce46894e0933766d3319a62d9ca76e93721ca7528a5a1c9f598ab2e4db608315136918ab314362a7ac15b8c529c62a94a3aceb0b16ac9839bb745791ec18785498257a7755172b4d0c9cafea3d3d9f11) (br 152 (k 7 14 0x192a936cd916d5254583a6e15b0f21f45538ad5159e21f454acad57b35551b241d9b3d15743cafaead25553d9c982dd0a8b4caf52e1e34cb73f8c9345464d4aeaa3a32ba8daa3b515daaa6b4915e67a8e53b759a374a8a1f550da856084ea1565376725d56946caad74a5aba9c972649f429eba8d9659c99a51149aea97435ac7527) (br 142 (br 156 (k 7 14 0x2155e5d9a6dd1ba428ea911bac10b1324a3305ba9505195b07649b66897659828abcc9679829d16e879766e982678cf27cb757b143763e9e9454d7365851f14783ace93d3c5ba9e3468eb5cf4fab505bad4c167a1ed5) (br 136 (k 7 14 0x33c628a4b14bd579a62cd76aea445b94e1a2a32bd5112a689ab9963581155aedd545838ad0f2af67a7452ed2089b49925cd56a2ae90f5a55da4a7ac10af33e92314cf304b22bcc133d3221f795a4f233d92cd) (br 164 (k 7 15 0xbb48946d516e8795e67b14324d58399e3250fa68699ab0733ea29d0b353a3e33aa6acc9aac60e083839ba59dac572acaa9566ecd4db579552151b23d9e33cbb6ab3419ec92652a2ca7a389721695ad513799255a9caf6e8cf51c2aed2b76282e6d2b733daac115e6788f51c60adca3b4ecf28a51b796946d4b5744a1bb45304b0a9a60d76862ddaab5) (k 8 17 0x28aaed845dea35519a60e15811a2304b56e945305810dd6894ecc93d3052b51c4a6443d8da88cd332c14cea45455d489a620ea32ecb729d4533d3a28467aaa56d859a5a8a72dd822a2a299e9d2ecb5334c1c0b240d1a298a9ac1c9a98ab30633460e67d453a6259963441c5729d9f5d5a8b760ae44483c9935d5d5452b4e233d072d50626a3a90a5e96aa116aad5384d5554e98a6a9e59920eb55c836d355793d69a374510a5add5ba374cf41d3518a5697a6a9a629d76910b929e0e67a9a9d19e8394ecda8de4514c1574aab3b51c48bf9bb450da3c93b510bf94e79b0d76f21aac124eb55cdc4629aa1554ad4e57b74ad2e4c517b6d17b3d2aa6a98ac2d8582ae90f41c535b662abca8a7ad321e5b8c953972bba293d51434972649f464972513556a314cd935206c25c6dec2b749ef1d9b69)))) (k 8 15 0xf2c12a4d92670702ce8aaf4897641d394e9b22dd823059ec51074e9666d89ca758a6c99f352a2166a1b08c953d4557692142af6898a08f508a23cb3d079eb3415aa927456b35662a454a95772744eacc2b552cf0aca773daab056e13a5dadcc1478cf4f88713a6095aab10e3f92256b4c599564899a60b3c5493a60adc9f83907304cf87b542f4c9354bb34eaab68b31e4a8ae4c910fa8d553a41d57156a713255abd8215e83a1f49324796683a96d5654b85075614a5a4a9eacdd4d515eb498abcb1a9daa2a7ab35510752559aad96722f487149aea366367299abc2f4db57a9c9f0acce5515798a2b59acf9e96d53c7d2f26691253cbb64d756910f6c53355d3aa7d4457ce66add)))))))))
(br 157
(br 131
(br 142 (br 102 (k 6 10 0x19c6f1dc7f11a4a8fda4acc831565196626c630feab6a94f2f4ce8f15a5fd9f5dd8750d9ec791ea71065396698a9e2f556af) (br 87 (k 7 14 0x26a88ddda71bc5ea7c5b91a1ba5d304d74993e5597a2dc9f35d477531e8887f2d52624d6e55893b1e931bca1926b751d9c33e98add359cac624cb793aa2b124eb18c5a8967a2cf424d114d59e2caa8a9a59a4d85bbb4e29ebfa4cde09aaab153e32ebbaa2930eccf5fd6f4b) (br 96 (k 6 15 0x146db1bcc3a4d2709310d2a4c9622dd462dd3624d66379566bd7d7f0db23d465995628daf4f09520d5a12a47ad53a4c9725896e53956cf) (k 8 20 0x344d52f46b36c5cac43f955315291e4b32c4b72e4bd3f53e13e9d514fd6b94e2f4b347a8c5e96223ca751a44629665b9726b9fa971fab4a8aa596227acf23d5f0cf2e4c9cfce55d52c47edc15526d8b366a9fc9711f270b14f4fa49e866a87c5eabaa5a4e31ba8ba9b7395754b2195d09332672a5a4e7910f0e1a247ce45c92a356929cd741b64f6793e47b6e354fe4bd15274e8971fca59635f0bd5b93e539ba8f13a27a7d14f43354aacfb1894a7c3fb1e47a9ed113e53b243f8d166caa2c71acf35612b5)))) (k 8 17 0x1350c1315459ea6a6a85695eaea8a58c67d1e7ac535613293f453eea614a952a6a1aa62b64cf3f4c12bc7e9825799f5d1fa2bec7750d957eea519b6acd445198a6897559d9260cfc6c9475194759d633394a8b0d1b25e96a6299aa0ab2355593368a35e7a1759f93d84ad4356129d1af45212af192cd9a82bec73d28b352c657aea99c36521656c94b0d2d4aab34bacd466da66216d5356a6d95f359cc64aca9257951514478feacb3e57cf46b9934986a8235cad3266a59d9f564b1374db3667233e99b04a91b6d90db4f5ae56a72fd94853cfd9f2dd8f23c4d4d55bd7c6899aaf848609b2a2c34bd2d462cf49fb3ebbb1e4795ecd3563327))
(br 103 (k 8 19 0x13159d434f5fa304a98698b214049e9526ac4460c649e812f61e7b541badf4d292fd4e43054e4bdfc58a7a6dafe531665552b526fe67095608256de2570e4ba0cab24c41b5d6a2c53d52da6b71fa156b159cdb5a9a63f59a9ed0e3a5152d4c53347499ca61a2c44a93a4992eb71c496a869ca3c4ea649caaa99895535438ea7a6165a86b044f5aa2c65a8eb4c2aea2a5aa19dc676ab3632254cd1564ad2d4cd524e9a64b59ad5095335ab9b19a98ddc60a7a6988f50d9b1d27e234709f1aea393f2d88a662c6564453355e126ad6b12b4e4cf57096dfd8d5694315e54c453e4d672970917e93588a7224eaea1b5e4252c36ca6c1b5d875dc2b51c5753967d876ad2e6bd0c51ccdbf93e6712eb39ecb312e339ae59a3e3b4f0ac99b2d0a95895e60ab32986858a964a94719d0166b546ace6333f) (br 107 (br 159 (k 6 12 0x12d4cd312b459d82ac9ab2b10d609ab27054c35ab294e50117a5695e68bf416a4ea8b192a5aa356727ea7cdb) (br 155 (k 6 12 0x28d5136d3d2b656e86ab92e27afd60c85011b69a93555e433157c608c15dd4d88cac525fa1315dd3f8f2ee6c9837f88abf2928727) (br 171 (k 6 14 0x121464485193558226d475e96a465110f321254b118b5a93c2792a58ebd4b5b9214d5b68f14390a6a9ca6680a2216e8f8cdfc146b71fe335f0932827f5de4299a574f) (k 8 19 0x12b04e9a7875b92628cb534d3f1d286b0c644fc442965f6bd5bc3a677f0b934cb54fa5c6f1362f91917d06182a334d262dc96319196d931294d34f820d6ec127c8ea32d3364df6f232b7a1a8e8256a32f8878736d82add7c2d251b0413eb4a8d725eace6dbf46dad42d569ba8c150db6b3ce460a726ad2e3a1471d19e66272b136d6752c6da7b11968c1c7567564fd9592d1831d4ae1a364c91315e9464d572fd075254b57eb042bd8a9ac4462a6b39262bc8959ea6b4390d3c5356e568b72e5fa25daab1860a5cbd162932c623321bfadcb188cac521bfebd1e12119c7e8be836092120d6a54adcdb24c86b4ca314d2956e379fede24da750d6f2878f126ad95c23293a19bc233af09c431445fa690dad840a0c936094ab757860a3afd0c18eb54adce49cc66bf27)))) (br 167 (k 0 0 0x0) (br 91 (k 8 17 0x355434d53d27a202a336e5a4f65698c445e83055e3fd8c9f4adfa4b535a1c845294d6997553561609fa28c9694a59ad33918a2d5926ad345ae3ca909d8ea426dbf4fe14a5ead4a927a90b4c2c5218eae295921bfb049e96f90f3c9eb06304d390ebc6097a689a640490dfe879f27a80a1a8caf2aaac2bf94d306878f4790d15523e3a96a6a5161a2b612346434d23a315566d8c10a7674983b14d47432428697a6dbf4a69b66994a60ce55e1631d4349e9620aaaec75632b6ead52133921a5eab2689b6fdafc9c4d50118b213f4519530d10d699826aa3c9aa8a809fa86d7e4f5705bcc951a7a4aa7d5f889433f47e8ba9fb3d564be6dd7c23a6ab067a3cb06ac88ea1a7eb04d158a3e4f47) (k 8 17 0x3dd3460d0ca315659a3a6c97afd1266cb1e1f855b04c608360a4cae25c59a4cde0c747083499bc575e8b5698599bcbd15cf68f36c334c17ea72306333f192379fc84881564a50a34844e4b8ce47b4e936086095b7712613e3c698fe862f4d119a9ac75fa11d498fd5f9c86714324c4fa714313e3cbfd7c961271d1d54318b39242fd2b869d26a1b042ad82599a269a6423686ad1824c95a599a269ce466bf4de304609a291534993f43f63aa6a1aad4e5b6af))))))
(br 136
(br 131 (k 8 15 0x11d5554d5155f1835195266cd466cc4a294d13e67dacaaa8b53908bbab6aba7b219a9353663254ccf57d199c8a2b1535242b49b2afaa30d27ad594855dad7754cdb2733d56663431555266a8ca6215ea7cd56b26a6d91d36e735fa1d2c4257528d4508f519a7398e8ba97a6e9aea34f4559a6598ee43c6f5dd7f53855c759ecd9a9520b3305b30d4d51d21eb7a9e67b366257495364c118257c9f5ecf4a35353509f43d4667982c52c667c36534726a1b6dd594cd1b6b793f3d2dd45908a995ecd98cdc57862abd3e15e60d4d6e2629f5fd6f53e8e156cd13e13ecd886298ceeeaf27ac151d9f33) (br 135 (k 8 16 0x6ed654b0908cea1cdc6697287578d906b57b152e23da615c875389bc846c95e69d654b4fd4c287874392e2bca767d8bb3aae55e9e2949719a90d344b64266b06a6afaac0bf9f26d4e28c53936698cd565768f438112b9344a92b493519b2872552e2f4bb3045d982aca5c66982a755862a8c51d2c6c9a7594fd1c4d6eeb786ace577b392d474b7c845390ecd56686af866cb53157eb64aeae306b190eb794eb399c3f50d57a59771575f99843aee6714c66ab34355e8ecf16b6babe27eeeb3896aeec13452e28acdade3394598a337757d8f999350ce298f733a9aae1826898a9759c8f55e9628ca98b92f546ddafeaf1ba4a98a579a29727e6edb) (br 155 (k 7 14 0x1472a64f5215dd7a629929f0bd34d3f5f182549fa5eb6c5d946356ee6d8d7485772546b846c7a8cdb4f9570c52f93f1b4cc4d73f29af89ea669595a62d7cfeb71b636d3e6e8fea70953154d4d53da98de2f5b60972b53168976699b660bf4224a530531a993ebd242bb946c55babccd) (k 8 19 0xb73555f10f331aacf19f2b46c17ebe0f2a34788f438a35653d4f8cd59d4b2544b1728735d631fa6e98a669a423695b356756495b2ac66be6c66a96b39294c4d3770b9334ad314b38d82a5665ca1c43ddcd795a6655b5409549ab4b32ad9a4b8a72e4ab6092b50da71d1526992a9f6783789e9521c296690864b956d525552106b1a55820a9275aa529fa8758da6cf27c20d3ec189ea35bd1caf02792e87a38f62a4c909ebd4f8b92f4a96d8d509d5ad834ba8e49a36fd16751d52b3324c514a25c835691e4ad56c130646e8e99983ab8ae286218fe99ab44865699acd0ecd678db1b637ccd5f46d2b16b57d772ee6735e862ee675acd75fe565dcd78db3d5f4f))))
(br 142
(br 147
(br 109 (k 7 20 0x2b491274c91462ac9d60adcd70dda192e4a5550a6a54772e4aed384e506ef4331f616094d304975b9694a5497e86eb44c19cabc25daeb794e5b9fa3755e5371e7f2ee504afc18378ae9721caf5deb656e66b7ac70f51c63d2e3f90e18343534fd1fb8357956a3d3c439262dd5f1f) (k 8 14 0x244cd43c1c60afa9aabc99933ba9073f642304bb2f49092e83b14d357921099c8466dd946af2f899a92a6d9d6f58cb18f8af2725a95e6083fad460abece95107272c1b9a362f6b60b337b547d614932becea3266586822026f24cafb3b3e18341536eab1161609511a6a4c269a1a34d2cc5c4f6cdd6d499c84e94660d6c60d8e0f3dafadc669629e8b30716096669a3d2643828cab47a1c51956971466994ebd8c1a192e9387a3e2735b47c8f8c6539064b92630497344b347ac4870b4dbd5f47d825992f3d0add7eea304b325e7aa35b8d325caf9469eaddaf47))
(br 131
(br 143 (k 7 15 0x1394d4b72f4d51b6a48b1b3cd52f67a126cf324b736e72344c998a6ab51b64988f2c5564d9660dc2f67aa0dbd6e2dcab4bb0452c5a95a59cf4b1678fe4b80cdbb33e7ac7d8d4752d9f17d775bb4c60d9e514a8cf5354c6a65ae96af29248935559a623db64d59e5156352d5e52662cd) (br 141 (k 7 16 0x17c8749abc9f1214c4b1336eebf931b7898a8377b185ca93314f539a7931a5b3d9b09fbfadeb1e0c2b73d4c6dec3aceb1dac27ccf8484fad69218352d6a4e9a633b3c9f53e724f68227c6699f5ab3e6a33e2798233b3e534712a4394651e96c1ace33ed322ca32d4cd0dc2dc9f2d696519fe6a2c45898aa33058359e535f) (br 135 (k 7 14 0x15d90a8aa0a92a8cd44f8b5314c16d8db2ac7dd389fafce4a2af6baad2a48a3a88db2c4c12e6438e64da8cd394a820c1c1e7c34e9e16b8365d9b54d73b0dd5679cd1c2aed64f8b9c18b534c870875393655b34c1a8e8f311415255151e6a2d4c109ba3abea32be7219a60aaa5a92edb27ca3b3e634b19a51962a589f33ca3887b3d4d4b9c9554d5395ae425ac66d1e6343) (br 165 (k 6 12 0xdf7727cdb33c4e53dcfb0eb7ad75f27a4eac29cac6989fa4e4429164899a372c62f90e6b93cbb99d9e2739f19c519395aa7efe27a60cb3a4e739faf8c4c646bda50916a6d99f31506df47) (br 167 (k 6 10 0xba961a2abb3519e2124cc86a73d2bab1aa3312faa0a7b3933ec3d7cad949b1a8a18ac109f24d1eb527ad31a6fd9c87e9a7392735d2e6b5b6f519a9514e66347) (br 169 (k 6 10 0x2dd9eaf30ea8b5e4fddc57936988ba99aafbbabb8f19ec7d9c2dccf579199e95198dbd5f2c6e786724c9e6b8976df1ebf867a8b3db793f47) (k 8 19 0x1576b2d6932ef871315ba7b6f02fa4c871bca326d5f8f15e5590e8f2d69f13db79774fb6c4a5312aab3c855d4d71e4c54516732ca490cd6eecf33edb92e14e3990e69ded6758d831294c5395157750c2dd6a69d8f3e3706336d9b50d4e4596321d66b38b3c19264f0e62e4b3b190e676783079f58c9e45b6e4bad427b5edb92ea1aeeb9a8c286b1ad49ecf19d3e5ed9b5cc6a8ce60da35aebaa8a8a9f19ecdae739bf95128a2dccfb1cf6df4715d51563cf963b780b75add53d306c72957686a085b22ca3304bdac627b9fa193c5b90e558be518dd879c9753353d1395173f479a8ff5f163c7aeeb38aea729363c4b28d5e30ecfaba9ae3ca0a6b776793db799f61d6faf8b1abaa1a6a66c9d9ce7c668be39ac66b93cb1e3c9733f7f1464597b28c9dbab6e4bac69f0ba98339cfd7e8f5b)))))))
(br 135 (k 8 16 0x29c9727cab57c66aa294a8290951486624a65a0c7d04c94d59e4f956b5c84a3cc686ad15a15acf344c5579a65d91e2b6c3b3699b6c62d1d5f51ce40aec7aee93a9abe2ac4dac65da9e8e2877d286a5a4cc951d9e266b1a96671eca7a8c8f19f472677f29ea3dac53cb54cdaea3ce5b6c10d321c97a38f6334c1558a492ac12d294af4cd6d93e30658a9666df44b2973524c98a92db2865a8a74767bf410f4751821e8ea34b86ea1c968f240a861f8a355aa6975d9a60dd2e4975dd7669ac41baaddd68ebb8a6aef4726a5ea1f06a352d3e1dd3352c9721c3368747678b521cbb28daed5) (br 107 (k 8 17 0x18f28695cd4c90c1a1a4d831313049a992cfa1d4c172c123cbba8cfda1b6c60a9aa1962254b12257f5b860dbc4eadc8b34cbb0dc4f3792e6d8a3438989122ecd32e52e87286dba78a334c375bc7ea733156c2f6625f18a4e9727e9a6970c95192e894f825e363ba86958954590650c9552d2b4794e20c3713d6eb514e4593da194d9589752c8b2de36c167d1c9ca6661ccf50d3330e50d3360ab6678dc7e93e67a8699dbe8f5f) (br 167 (k 7 12 0x2d66dd1c873f48d855966cd60d3d3394718252d734347ca3c6d2e24c970b32accf47b3819c431fd5a45b34c928e49a3624da6b91a63facd0ecf024cdb2ae868fa5ca1a722734347dfa3f4ce870bba1d3d57d2625c6d9eaf) (k 8 16 0x14b1ad3d36ccd02cf36c2dbd8f6be7a1dcb3cf84594e4b8c6b159ccd4f68650c5319e66732862c4cd8d94319b1b39ddc2ce36a191b7e88f29c19e36b366a1c1a29aad4cd9ea1a33692adb060ce8f29cb725c8b0973989645e6c5a86eab16a43916dba1d8c60ad66d97f5ae8e24ece3f90e354d336c67cb33b83ea5ac62f8ce43b3d1e2ecd3147b186324c7b3990ecf4b843a724bab433ad6fd0cf36cce4bb04b38ac8f57975256a3a674d3f4a3b3f393161bac6304b525d8f57d364e56b57d2c25b3e59c6e2f8a5d1d5f4d8afce55e3ccf44cc5d92f631bade07963cfb160dcbb258a9aee5ca5d362d4fd2755eb119e5e95e5d992871475dc5b67c375ad823f94d14d5e9cb6d6f1f))))))
(br 148
(br 103 (br 134 (k 6 9 0x1826a9533316725cd77e93d2c4ad5786f21425ac53d60cfc15a62c84c16492159cb122c90962c199a1f0715a5b8c9a18b136d3d608c1458529aac12ddfa1ae3390687b052f47) (k 8 20 0x9ec1c8f2dd0920e87c850129a9ca8615b1f50d6e058a96a2c056b478dcb41629ead49ea5ac18c89ec6ca3c650f80b54b0a662d4c12e45cd4c87a495b98a961b4d521c6714e8e2c45b8a3a56ce43962b927e9ae45851736115f2c73f51d2b494c4b18b717c875268e9ccf44b90f4b8f8bad24ad4c53d4e458ab26d9459ed1d5b1624acce0ea18a5b5c98ac3770b72d6ea5853d304da4f693471615654ba3d7c4f9224f55b1f172989472b52a58a7b078d96d46d1f5248fcf642fd0b75aa0e2dd07849aa5dc9ec258246cc14e4a9a3e999830720e60c3e42c5)) (br 109 (k 7 16 0x3669a2e97a9e8a3a86b525e6b071439698ac11435366a47e7a58d1f43e5b21028e7aa2cfd4313d5ab5cc128ea5a66b749d1f628c196c2501056abc7f93860aba909b34d8784fd1d5350e0f0d16122495524479ae578af80af49f878a72bc51d82d78690d5b93749e42fd) (br 91 (k 8 14 0x434278df8f5fc86d7c26a86abc8fa1861e1286d0cfdaf890e3d5fa9afe16a4f25c4ba7d7f163316128ca1a1bd7e8e0a957dfd8f51e67071ae608c13f61a8da02355915fd0184941516324650d3f44ce1a9a9faafbb8519664395649b546bac5410fd588fda0a3c1466f6a9626251f7fa3c9c2949741cb6aba568c19eb142bf55ae83fd7c9fa6b5453487a9cb6127e8fd4e57f1fb7790cdc3156a5e9816a945489822c48796860cf456a9ad54b6124d45269a9bcb6422e561225494b483a8449d42a4ad4bb011d8c5f5dcafaf8a6a621fc673d8b7632eea60dc4ba3b4c5252a44a624852b5cb05fb1f) (br 163 (k 8 16 0x60d8c9b47946ab156b18559a651a6c7358d1f0715a9c8d55dcc95184bacc314bd2f992bba8e0e9f13e3784f34c37af85ea8cd13644d93e54962d3146bb3261e871072e61e5996a8ca12699766490f60a9c4f834e0e29946fd87cdc09b7eaeeab8397741c5dbf53e3552d12e83bf50e4f52d84c7c8c90e060a3ca749956a30c147eeda787c9c648a69fb0d465079f884a32c12f51e1b2c534cc94045ebf425ab56ac6464c353e378519a69f25c6f21a7ed7d0ed7) (br 85 (k 6 11 0xa98b528e0e9f0f633a0e9710f60e0e95a3c27307629a2afabc27efeaf95e4786298264d4d3f83c7c30507478c13455f2729cbba56b394eaf82c61e57ddd6729e7ea18c95fd0f57c57cfe0f6b) (br 169 (k 7 20 0x30539404fd43d196b9763f55f3f29d3350c6bd7d6704facea5962fd8790f90cdc31e951aeb14f67e9b8afbbabe2c53f50c28b2160d594f4b162972af29d3e14f3f4dc9727cae1aed39373f4dca71ae9f31c1c1fb7757c629fa9f15d5e5dc7c4dc6725d3e21a84cfd6743c2b4fd4fcddae539ec3548f8788f27caf83a3e87) (k 5 7 0x47caf4fc4fd47070c986a3221a7ecfe0e99b5c6a9b72be3e83a0337)))))))
(br 163
(br 154 (br 143 (k 5 11 0xb52f49d2ed3d36545292569ba2e531375624c4d99ebf42acd383926166d5504b13f59ecd4b4db) (br 140 (k 7 14 0xa5b5543051a7d8a649aa4790e21d9a69c1c334d383a72a704b827dae96c1ad4d94fa7a3069ea7c575195f4393f25c8f6db5c47946439a6bb95f55daeb71322db915dd315897717cf2c192a9e9b64f5a61665ab55535059acf) (br 135 (k 4 6 0x3f50136c36dfa80cb47e9b680cc54b) (k 7 20 0xc54f549141669aa5893e4bc359e33e7e5dc8f33d6e12e9f21ccf4fdae35e6e96c6d3305899b614f55152636a7a66fd405310cd4f417d7f52637096794e5b9fa80a6f2b1091a68f5b94d5053f4e54f27)))) (k 7 15 0x5dc86d3ca7c2457c5713e1a84b5c21d4f9e9ae28ab780cdd394cd3119e46d3350e1a9fa132d14e988b77ec9c25d77304db7e9aa26268a02a4bf4d59694386c3c93a724c67a4cd3d4c61a2669ea62cf66c64a299a41d454f4cd84a7298a5b1f))
(br 166
(k 8 19 0x16755ca72ab0f49d9a525557e95747ca4d55276e8d9a2c8483a4e7e94b39237314b467a4e8d99a96c2467a5a2de3684c042ae53a4ec146d9b1915583ace1b74f50ccf878cf2de5629f214fd5f8da66516630d27299a4e1af3941d3d49e32969fa4dd0f4f52b4ce0286b5433c4fa73070bbbba5d571a65e99eb72a7378f8db9395f33cdd8d857aab7747c36ccf8fa968dd5c4f666a1b5c83aae5559e6ba874f2ae6795537539a9a96a8a870f2aa99a7aada9f27909279697725d3f05d90eb78fd5ca70bd3553e4fd929cc1c4f67e8daaec1a56d713f50d83839534feeeab89fc1d398fc3e322be6dc9d2d286a7a7a93c8483a7f198493f53d0f4cd2b1453f4d9af9b72786919424b74360335)
(br 169
(br 143 (k 7 15 0xbd13faac25454c416faa8db5668b076e99b214b45fc6999a62c3c99ad3553260e58c5ca7b55131909629eab42d6b233cb558c3c43d55156abd8d9e34d72dd2ecb1aaa2d61e5db5469af447a0e554ad67b34589765e99a69b65fa1754b56e67b542d4cd87aaa64c1e3335) (br 140 (k 6 11 0x1354cd4b21a98a8a6aa7216266dfd5f9a8abcd697070aa99266a7335839aa679833f0b2c1d5750e6a41d434067e0cd9a9b307999822755d9ca5b0f) (br 135 (br 153 (k 0 0 0x0) (k 6 20 0x6bcd5870bc99a6287153dbaa58ace3c69ab337a18ad216aa5e555c6955b2aa30723c62a65579a8dd55d419c9832114390a7e9ac3501)) (k 6 10 0x13f50d672dc3f53d27b7583867dbc156afb7cceaaa28b6dfd5752e6a20f5535c5560e6ba5a9c89c9930765cd7a1cd69e31eaf1fa9cd3cada629e9ba53c9f3260e554c933ed75fe86abcd66f21))))
(br 172 (k 8 14 0x55caf29c9f92e57c1c8393e5789f2be3e6bd7c485014252b9ba4eab8fd8f90d46c7ec1d1947ebe47ed6b71fa8d96e8391b2dd07bb85bad4d3236cd3d8fd1ae9cc6cb721e6bc1d6223e6ba4286bf51b2128cc1d3e46d4f4050f4cc66c652d10f4e5fa96c7daacf10733e420cd83c861e84a022de1a96a328fb6c5794e7ea0e41c9f47cd7af860c650948493ade99a62b596b90bf52d24298a5a95c356e1aa5b92e57c348db348399add14f90a1efd67883c9c7ea5a66c850940519435b741) (br 175 (k 7 14 0xb7a1cd53336d4f06ab5d579aa573f1aa4666a4d61a7ec3c2aa9ce7c3755d0f3353f9ac1d372723f464cd4db8381b69d9aadc9ac25ae57935879072bc589aa7eadc5bb6e1a0b14266ab780a332726a9c886a327ecd43f66ab3c9c9aa7280acf375b84e60f354ad4f67c6c336129c82c5729c94fb0aaaa4bf46ccf446cfd6795ecd36e6b1f) (br 109 (k 7 19 0x3f53913d4e60e84c9d0d0bd8395e5b9ae2aafd334dd9ba969985ba9e57aef559392d87a8b210c16e99a98a5b1f21a66ac2a2a731917741d3d55c41e9e57cdc2bab2d3d555455712f3783c3d3390a7e80a12868a7ab70729caf4252d4357715e5e96a6bbf457ade4e5dc9fc1cb78c811ecfaba4e5796e99a6f214b63f35) (br 103 (br 178 (k 7 14 0x1435851b4fe569ea6696c34aba1f010a7c6d2b43e1a96a732121aa2a7a57c6490bf48ca423f61e55d7f83a9e46d0f9f96b4c52d4663e484a7a42d729d07d992143d7f41d4f4fc8cc7f4e2131b43c87c651f21e47e367ec86ee0b56bd5d3958c90ac298a331f21e96d2d2b12d8fd3f0735) (k 8 19 0x10f47d6146ca7c1c41d1f53cf641f6647d4f35cc655ac44b52b6ba1e83a9e8fb549fa9e87a56162aabf63e47d093f59a56d695455d55d3316299c7ca1d3d0f9090f4ad1ba5ddc23e8dc8531405ba465016a92b28a5bc8567869354853343dfa46d4b1aaab9fb0f15790a624852d8da574f2973f0abd0d8b58d5b2aa9ad3e4299a1e98a330720f1fc78b3a430d24287bf43f61e4ae9e43e0e9fa3f8fd3d0490a1e9ca6296a3695a3f9b14b4c6eeb1a7ac7b0e0b59ab5eaeb78cd3552d4642735790a5a8cac7358f84666aa5c7d5b4b61e4e4b74d51b95e0c43e4243d9a41d4f47d6225b3f287072f296a7e95d3c1fa9741e9e8ca571f4f93f41d4343d2d4ad4f25b1f6a8635014aeee435af1b09759e426bd0c6aa727eab6a5c3c35e369cd5c95a5b3f0a1aaf754d5555150d90a1e8ca63070cd9e8cd9a9aa98a5a8cc7e836b)) (k 7 14 0x242972eec3a7c8fa6aaf10ea713590a7a98aae354649fa8ccd63e9fc1c292aac85fa23698c1e1a1fb21405093150d4652b49e6a2bc41e6a7ea566aa0284cdd3e59cb1062d5d374ce428ccd63e2dec7a6b1b1219ac7c95a0eb3b5ed6b7)))))))))))))
(br 136
(br 151
(br 87
(br 110 (k 8 19 0x2773729d0714e3f57c991a2afa4c4c9a269a1c86962244b323824962fd50d351fe9e2b42c4e649a5450932b3286d109c4c91c4c95ece18b771624cd9cee1e56b554773460e3f449966d353b3c1fa3b98b772ab07679a65da7c689771a23bd9d071fa69a9d9ea513b3baba9890e19a9093b0767aac8ea7a928ad47448a1f8962d4f276b90b348d647996aba1228934469a6e554c5b394e83ae642234ab60a62bd2f23893a304cd3b82fecc66a63432a292abfab68d9b2869ad2ca799a56a63539b8bd33d4edb) (k 8 18 0x549824cb3cab2ec51a665dac4db1078ea6286a7a27b372ac629a70713d69a1d7a2be7f2a483b159e2a531263376d8bd28aacc353d2e42f4c590a5a529831d4c56ed127c2f4ab36cb1565655e54f6886899a41d3c6692a41e5c4193a20cd33350e20cb1138832388b2acaf6719a7717ab721a66a9d9e2a44dd4944b424eaf29eb44b10b76797e68ae49aa8acd988a91625eb34c55286d9567723abca62b716e6dcdc67a9d821262bcdc4aa1ca7132438ee53b3c5ea7ca559bf420d9e1dcb729d8f297372cd822c50d2f47e95a5eb3ca531e9bb04b36885e956c11525e956a52cc438fe516ce2a4a153b3d9b01))
(br 91
(k 8 17 0x3128686ad5591324d1ae9029cb049d10241c1c2249f2a4a11855dcb16993a54cec50a77596a89d628555aa62a570d13b396089d304bd808d3305a2a507f25aa36a9a228c5197ab3344cf7e92214a59a76d5324d16993a405396084894660b5460bf501acae4609764353914aa325a9c8ab52aec51ad22cc9d32448d24b944a1a9cb05aa14690b047f34cbb68851d8251976895949f1825c98a33da349182b2a736718252cadfb1d0d326cdb14ac12b4b17e848952519824fa72fd36d726485ca3a9cbf4a52f56514a8ec35a331)
(br 103 (br 102 (br 167 (k 6 14 0x1432a5013242aa56584dd3f4ce32501c3d9c0ce934ad0e3d906459662b8932cf0f771925696d1fd5115e0295d5c5cd83c396bdb8fd5142aedd1b33d1c51c738690643916478ab21dbb07) (br 134 (k 7 17 0x1072dec3a9c3f6aed9abaa194750543b6b2ac090151e8aac9358e98760d57eda1c1ccee8389925acdb0e8daae999cd4e2b51d6dd2b30e96d1d0f9f2929eab28e95759d07a2e2c2b4ce438c13b94950cd33f4abcd4132a9649825f2ae875388b24d7e21c7e98a69d5c55d526998a7e99d8759ddc4f541aba92a1a42a28d350d493f6baaca5b3b) (k 8 15 0x90ada7ea6add4b4c924a2a67aa489692da2aa2a957cded0c7f809326293b5bdbd2d74714a5490e5c8c12e54ea3d254321ea394f3d59dfa2749559c698c6a724c8f6e9cc10c7f1fa9aa628e9750e474fd4cd35505431354991637bb853aaea3a0f9f28ea4b56d1a3699ecc9ea6b8b1fa9addc99a6aa5a8e9e9b71d14b51dfa30afd4f52550e033139e9c809fa6a899a974741c809faa7cf887e7cc92575960464d151d4c50e4f51d4d4dd314a4bf716514dd287012dea4bf6ef65))) (k 8 15 0x12d17a4e5214952d5ccec9c939485ba41c995ec744295a4e9225e973454c50d276c53244e8992b4a717e4f93153c8322e8e5d42322cbf438bd5254e9d5c85ea1d4729c53a754a13a6aae42e57b4553c4e94f1d17b3148bf43f4d33154aaca9e314c91fabcc052241cbf2aca75c80adbca9c9d52aaafd14ad332662c109d4a427d0e45b76558fd59b54c1315011fa55b45721fb3b4c4649a28718268ddd6710f4741d4aa9)) (br 95 (k 7 15 0x28c558c3acebb9016693ad5202bd152c9438872d3574eca29fa9d952126c928d9a62ddcb13b94ea50b936eae1931d334ee53b04438ee3649aa1ac924ca51bcb3ab22fa9e9daac34d0e878d333af59a19c7f8eacc5e9b6648bd4944d6eac58a26d962b96c859a1c2bb246f276a7aad9b31) (br 83 (k 7 12 0xc594a4dcc421f4e5a52d2cce6cd374475ba495b2c9131335b2ab0a32a4bd304c99896562c31174c39a6969cd9a1a651b74bd304c98eac4a29255159a5141bc4f4d8fe4b66a2b55269b361a18269c74a510f439924c94a55ab26db3450d36cfcedbb07) (br 79 (k 6 11 0x3742edb2699b63753964cc4315372f54a98d1412296a1d215dcd36ec7496a3a0a52f4f255a468a176b9295524e93b4c45ea6292ae5b217691274d94ec5e92d5a575485395dc75bb07) (k 8 20 0x26c6e859e1eb2a28ab98a1c62d9a5293626d8baca8b571661521b976d519add345562acf6354cd2acd16d88f28cab26cd3166435a66892d274d36e95628a48ad299aec932acb36a8a36ac9d34d939f1464d8965d96669f3c8ea5a474cd30649acc45952ab6a85d93651c74cd6e8cd6cc3c698bd34dba34da2498d36488d1724daecd36a93d0e04d592b319ad3868d32a5a234dba870dd4398a68aac1b254acd0e0a95ca3a875d85d9368ea1da6d5136db338cd14a58982a8b64d13549a936ab2ccd309b33864b64d124d461c44726d56294b369a1cde28ca92acb3344bb1a2262c95d8c955966344932ccd527a1cee0b92a5aa68916489b22a49b08b6aa94995d8c91aa4dacda62754619a4893a54b54d1375568736cff07)))))))
(br 135
(br 109 (br 155 (k 7 14 0x1525dc3f48723d6c6a9a27ee0d46d72ac7702f85f7f1deeec79770fd46364fd09d06378a343b1c26d8263856b04519fac531dae970c52a4a7b54d95ca7c7e9625c99a689ba6392e2677766d5319a5c9ba3f5a3a733896a52fd5449b4d546af) (k 8 18 0xafb1ebf847d8ed6c719c7721c98af215897cbae631c9f25d46087d7b2e5f92f31485255274ebfddc6c8a325da26ac1d6711d9c92da2a96a48a6a0f2da08c1b4280ce74e9e90735d4d9a8334af25e6a9ca7add366425ac63e5da726ad741e62145615557e94b9a853bda0f3104bb75659a9a2a2a9321bbabf4f09b98a42a28cf6693115da75de9f5728a578af669214e53517a55a9b2da7d4c2b6d7bfb3eb783de4d6f5fecec396765c5b2e23a932a697aa316f52d5b5194c65c9f28d8e4b99e7b0d72e51d338f77fbb94f11d4c4ce1594d51ddf4e15e29b7715c3f51b5c669826e9b2c72ee97cd863b34b953c68b26454c1535464d98e67b5ebe31caf335312fe57a5f1f33)) (br 103 (br 149 (k 6 11 0x548ae4bb54c1404d12cecb98eab957b1aee1ecb16e963282abdddaacd25a9a9436e9a3310a92fdaa66992d7) (br 163 (k 6 11 0x12d374a58549224eb560eabd149ea6b631622e582689924e5bb311a26487b50d4b7e9396ec7423a99acafd4054e41d57598a0cc51d4b52658d56cd) (br 153 (k 5 9 0xcd6cc66a979f62caf0c12bd4e63c74a1a0f3120e20fb3bfb26514cd4c4f7772864398e50daf5f) (k 8 20 0x25c63ace29d6715dac98b16b9a92bf94eb7ace17998aaaa4ae6bfddd6f59ed6671aa68a63070878ea620e6a72fc7f669072f91d4c4cdb184b97e45b0453b35ae2595e5595941cacdfc8393141d8f6f125ac99a6ae1d6717eac945566ced7b58cb9af8f2d76fe5858ed68ee1c2c47bb5b5d07df8669aa8aaa3875bd6706ba5c9f3d89625b67458cd56531319578fd98b1355414f5354652135c92a735909915c55abd07c7b0f3109f1fc97d98a6359a635cc71dd3896a725fa43872436711d96959336429290798e3f3628a18eaf41cd330462bf4d535e731d20e6bcd525afd0c4e99a2eecd25eea608d757e8757)))) (br 85 (k 8 13 0x2ce83a1d8b2bc33559c3b2e4bd8c3552e23a66b560f4f29f57115a7a0e60a8a0876ac1cbf1b2a7668cd2ecfd8e84d962d13355f5305fb358ba995e29caf25d5754ec661d9725d0755e638f19a12f6741e9eab89ad3ea7830c526cc9a28c1a7841d3d5d94660b54d18e89eaf4d13266223ad55d49b11a3da3a2e907589aa8f2027eacaa766d1c166a3b34a5438eeab82a66a8ca5292b560e20ed526d013653e0d12257a873155f5f) (k 8 19 0x66cdd7afd0af3048f5e92e53b742f5ae66a9ed909baf5fa6c9baa528aa7a3a6eb24474c55f9a6d51366987326d4e4b85e9765cb64d33442f662dd5145346c9bb352656551662999073749396b340895ecb5396e8b2b759a25459af5a31d15d5359a8ea6a7e9765c9ba6c84651d6394efd34c5047b98a52d9344dd5ea950e19a8e9ba870dd98a3aa2a9d922449d3648f33412c475993a7ec744756647b4c2e4c9699b247a4c19a8ea1d667b0878e99aa3051ae454d771d438871bd66976ad1c51d5f14f5794a8e94e5d91541ebea3a62dd1ba57c04bf5e86ec7545405a6475475158a153639665faf54727a52e6b316c9155454551d3114629739a3a62dd365922ccbf4dc4b68e2ee5f65d07afae5630a3ae65a95d3c2a6b5aee8741c9727b475d853ebe5e90f475197769c75aa9f))))
(br 131
(br 108 (k 7 16 0x262bd2c58e4cdae212a2cdd4f52ebe9f129af898d2d3e1e49d29cb321c6f18e6bd7d7f0f2b193a518ce9f5ea9e35c92d7d7f27cdd53d6253c1fcf24ba7dab3b0b39629eb54c54365263c6f5bd4f29f0d324a7adecd98d1c0fe4fa125cc967659cb95150994a4298adea7898a7d6f53e6edb) (br 110 (k 8 17 0xcf8ea9f15292acd55092a2a5a4284cf48ece49099a485398ecd41738f335b6cd91d34ccd67cb46399a578b11a262a8c9714e6795ecd30453db6539322e53e5794a5e99ec78e84f95e67d0ca7afe9b15e3359ec50db63ad3359685eb1cc115ec54d64b3b2762765d99a57c566a3350990831d3ea79ab3b96cdc4d5519d89fbb9212bd093359b2a33b67ccc53c6a97a69a1c9f33e5a25aa327497305579d8c9304d333e729b851cb466da5579a89f33e6747) (br 106 (k 8 17 0xdb1bc4ed6e559668f25a252b7a3a76a7a66d709549956cf18227cc9529251a32d5f44fa34ad8487f25a5e92256b3c1fdb69f5c8439633b53cabd1d3322ca3ade9999e3fadc3fa6cc38fe9f6baa45b8b72e53e2c4b3a791e4cc99d3d829719e52a9e2463a2ce58c249b54a743f91e3786f1fd8f15a8f558bd2c433aac58a1ca39568b0672b68e8eacd9e4ec7f4ddb62f4b110e3f8de9b36daecd26a94a5a23b3519e47cb44f59e47ca68e9bb4c9b8574bd5166a9ba674f23aabd7c476ea25eb29ea7e8e4dd8b53ca793f4729ec5aaf6b558af93f4760c4fddd6ebb) (br 104 (k 8 20 0x31ecf2dc6790edb0cf43652989b77718e518b1ac55e47589465292c4a2ad26098ecf11d2c55f9f15f8fb3851adccd2c48ea628cb3eee3345899aafbfcec1466096266cee3a27715534bd436535f24357276c7afeafadf531832bf5d61cc72bf759da8a4ee5a5e64298d3c8aa6236e5a9cabe22b1d22b2d464afde6774b14f33e5a4ed294c61a29e5ba962979fafadea35ed4533e3a35c6bced9b47057ddcab16752ca35b98b3b54e2a514d753d314861a29e67d1d3b9694766ccc4b4a9454c531e9e27715334b14b55e4b4cd3fabf37) (k 8 16 0x912a55753c992955f0c71bd5f67d1ebfa9e10e8f5fd4f278fe57cec53e76c915f478de3b94e3f95eab23a4c5922baa2c75252863fabb311af2d9da9e4740b19add4a5596aea2cc52da3854ab45395659b24d799b3cb3aae3fadebfabea9a9ea5b6c9d95e1768f29caf558a892d4c676a7a96ad18b1d35c5a54b9aa9a99a5a8ed1d9e53d5f0c13163a98cedb626a67adf315849a939b6a523370a4cd2a508cf27ca336e62aac544de2a99a42c52aaa1955584c59d9793167290c745587f18acf13a489529f9d89f67d6f296cf99c959309)))))
(br 155
(br 91 (br 87 (k 7 20 0x25498ae43e86ba77212052b46c974c5fa4c545a6a7a54cb19689da72a9c55314b55a15651a7b152c54a54c9ed057ad103ed55151d4225ae9da55fa3f54a455314f57a92b040a17ea55aea2836942952349f9da969e8d1278d75153b5189dbf562c50c5a9aee58c24519b65158d5353d294ad4b4bd6884a962fd2953d4b5252f58301) (k 8 17 0x68993312c64dc242253652a133b1363d90626cb1265b69d97617664a2522d71fa9ea6a998629564a3f5554f4b1a395a17e3613d2c5aa80c94ac96251a772b46ede28a84dbc432a4d31f93b039334ad1b5648da8eae4ec68c258e22a60a9b0913684cec9f5f2420878da6692d1434552519a6d716728d3d8a912b4a9b09af8b79aed51aab93245198e90b15a71a24aab227a437f9d9fc146209624acec56c2422aa5cec84ddd46b926c1fd4627b5daa13b565724b51b235aea3172a694ac72ec4ec258a296a3404b1485929f)) (br 85 (k 0 0 0x0) (k 8 20 0x17cd3028c896eaf4be529621fb1c639bc2facc2f8ce4d87b19cb1378a32bf4f1bd8edb14619cdea7a4c770a32ed53a785057b3b54ca7a8e4ed7a5f17b46e8ea9ac58e146c717db6276a99b6c737a1c236d914a8aa7a2e4a557dfac71aeafa77015e8b935cb14258a2849922a90ae4a54c5ba18a58947809bb752a74b13b6ea126bc8592262ad1ec912c44552d6ea02b935db646c20d725696223592a313daa9f0d94053e0a94f4ad2c5536aa7dae35c315ae9f6da5c519763346f21d8e4b8a32ecc7af8a5b253e7f0639ee7635db632419db2bd0d75ebf4dd0f6489066bb6d3e27d8321cfea70bd1124cb75094053e0cd48551a9abe80af49f6b85eb4414251a6ca968b342648d609a226353235415ebf42c5fa5c8a19473b1473153dba66b1db6af)))
(br 163
(br 107 (br 103 (k 7 16 0x4b53d6aac4ad1aab92b29e962bd0b1255aac116e548a958b150910d35583013240f2a9ac92e278d6c18b7b38d52dcad2cebd438c6b067afd05696c204852d9425bcde634798716c913d8568f20d2a929cad2d8de8f1ece62a4992542da94a13b89e0e68f0e7572364f438a741823cc63da9d164ec7322d26cd) (k 8 16 0x1b4895e8c7344d328d4a871bcd52127e922549a6b70d93254e2f9464c469ac567262a6cf44cd1b4ad825da544aa7a589a64f1522797ca35b85391669d0c5317a6aa3cb717d276f2de2f9aa2766a8bf6f499925658359c47ac56f7f16214aa32f828d4a5f5b8c71aa5ba3cf62b2c1ace9e90951962b72569ea72bca5264a4d822a32b4ce9a2676f5a54d10ec737ab75f02f51ec725d0e2f46697a872786f6a88722ca36496f28c9749d3c14d4c67a58af4b9315b2262a692b597e96e2b2adae4952b4b14f4ad89eb72f5aa355929f)) (br 91 (k 7 17 0xa54243063a689fa9d97284d7c262b926dfa84a7c435a27e97a8f1624a8ac8d2a5a7a58b049734cc78e8d13250e13d8e952d5314c9488d32a491a286aced1d10ebbd644aeee355399dac74b1aa13b3b6f5a75ed1b7ea547e93ab15c8d1326621525893ad5304c931612cf) (br 103 (br 102 (k 8 17 0x474ab8fd9aacab4cc55118b2d07b53831a9db71dcc7478730e6a7cf8c3abeb9a3da730e4589e63d0d5743822c73a1a9cb35feee15645d0d7fa7ccc23b9f3f4a498f09515db23a849cdb30a2e4541adac232632a1ddcc1ad6d7abea5d8e6a13d56d5269dd4912b31d3165b1b23a6a98f55c8e8f64f54947559425ab9f438b385e2393a2f99c770ce464b669a9c8308633a1c86a2c5af3e33aae5eacc439664198ac7bb99f5bcb499c3d8b65990662b1e9f2b26a6292d6a86f63a26a28a33bd98bf50925ad539823c2b39eec3f19c9ad0d6b2389ea9335294c526a62b75454048ea8a96b572227aaecaca2ccd2d2ea9acc462a871d86862b1cfd4ce9f3b) (k 8 17 0x5895260992688d11fa62992689bab10a734cb358e6c15a87772029f0ab6093a6996643b56764b53146e9e344d54ce8aa51594f96245922564b16e8952c58a64863bf4bd68a026a896ced634c54569827d7a56a5ad540496b44c5548d53146aa5582b90a198dba68a326294b59ca7294ab2b4b1354c52366898ac77e951324d5162559a2c514b9da86a091953d4199a62fd608dd31cbbac69dd2d835d5594f5a71d13d2c58a292b115aa9274c16a99215a5cb4c9d315bb09)) (k 7 12 0xb90c5669225cac4669726c8fd36489478a7cc46cd345c9b2dd5e8425634d2ccddafa1c224dd57d0e1f8873784ecf6cd2e562990d94788f28ebea788f53cfd2e4d94385f26ca723c404d93751e1f8de376be875ea942944d94afd11d295fb015e898a02bd25d724f45cac58a8483c9732d365ba9f2be1be9e57cbe50c95a3646cbf4f03398c714ad1ba79bd0e3651d375092c53ec9))))
(br 107 (br 141 (k 6 14 0x11ea9b5aee0775baa48f29c348f66aaee8b246ae2c44f59b60cb92b6aed52aec1404fd4b81426326b8366eaeb5a3c55f1ec189e45a1d7726295b3626a6365f06b5a9d9a0cdb5aee6b0d63322d5ecf) (br 149 (k 7 13 0x304bb28c7b06998c9328d7f770bdc78d35b87b31cb7af843b54d9146b75f8ff3b1622c4b71623b90e5b92645aa5aa8499215252942d509eb166b3c2c5b27e9aa2c49f524c917e22aaca8d3ed59d8479626ab34c943447b442c5aa86a5c5ca92524b962b04a1abd9f4f) (br 153 (k 8 14 0x5fc7fa9adcbf0771fd7e5d98c36c7f13ca32fd6f3b22a6d8c6a9a329dd7c3f9b62de76afe9c0636092251add7f771b6d3aee334d557e76870875659f3183987e3b98c83668689226320ccd19896424bbb35b623cc12debe1065f94ec12a4979db3c478fe5f8d52f48f4f8de12e4f99a6312d3b67867dfd5b55c304bd8ea6229856bf946abdddb60a36a9629f19a2598257a76cf36ebe05eab68b478a6db3248717aaf90f9319ea74f) (k 8 20 0x131b890f5318f478fd3557eb7b6c6a9b65b869adc688793045d34c8aa626099ac769d0d2257a6a9256d827912c134d6f8f4785f09c698feb704fbf16e6de9d77b78d52f46c99a6aa1cb736d7f3b0162d9355774364b3b52a722772560a9a2c6db4d458d75929133b4e62b5f17a465a28483cc65aa277212823dcc5357e9354847e9aa294a72c61b3b66b3c4f5015e921649aa4b5394d57748480b23316d95725cc119a39abc3457f2e4af3350196a636b26b776793536ebe2fb512bc354db519794555b62551406d256d015453d7e8d163cb46a8b94393e305926d95d5d46daeb514b5397e8fd59d75b486dbf4d163c742aec527a8ad0da29a84f91d27d7750d4157b3c9aa2abd7e9416cc8419ecd4f4a336dfa406869acc6774f)))) (br 99 (k 8 18 0x9f20ca0aee47577bf93e672624899a1359092add2c4d1336fe7b1ba7ea3c90a63571a27e96227c7f13e5093239b750134480a5d72474d9cb53b5289894add4886323c319b65311e732c6479ec479fd9a1012449f5fd5596a7a9ca6a376636b1a2669bb3b36d5f4303d8e3432a5a25e9096498a23c7b1fcc52bd9a2f5ba0fe3c8f657b34c9314dd298aba768757c8f2d8a5cd47f315064ec7b2bc870f66f23d672b0aba876721cf63753911ea599b7f55dcb3183dd0c8f64f664d543d38dd3348f6d8a1c752baf859a3c7b55e773307b96827dfa631ed43988fd3147e98b910cd96a63ab306d61fa62dac7e9ef7e50d212a28a931cb8b3dbdaf661fa62dac50d0e4f98c5b2cf4e4ad45044c05fabd9baa1cc6ee5054352cacce6bf1b) (k 8 16 0x3dad72b46c1b59a4fd0c8da868b28632552911fa9d2024ed337e8713f5ba2674368abc46dfa336869d97760d5f4cd3b5486e962389534364d5f8709696b95abcbfa18f60a9a0e4da750d1d256a4a8b7733867998d9abcbf1fa6724295dae7613b4ccceaf17ec12bd9c5ca124ed6340531059ddcce3fcacbbaa2c7a8662c6d3366856a0299b35fa5dd834585498acd236fd48895ac64ed8333b345c94afd4e93b3f5434cd8215195a668db34af5715e8a94a8ea668d8b6a62a4c7555608a2a1a710958aa7a5296286aa47f1434cd1b5784ac75395c962fd0b15794ac568a122a44edfa54b060218a7eb044b4ad5c94aa96a826715596869a8499b645d0d337e921254912c58a8dabdba97))))))))
(br 109
(br 151
(br 128 (k 8 17 0x14f0b726b3713b22d7a5fa8aa757955515225c8b28afaa992a755d375159b21067c367698a8b2921a565452e55e10d57a9d574dd9b250a72dc5b94ad1374b95783babc9b2fc8f1215a59f2a84daef214cc5b2bee698adc0be47ccd2d67d6f476082a25551d823d9452bd4a98adc7f27c8f29cc9518b3aa22797aaf51c8f13124c4322c9b5455ea766c743266266866abcbf2e6ce2fccfab9315149f19acfa3a6f0f) (k 8 18 0x19e57ac457b044860e87b249099205cad60e2be4f214c451b263a12143d2d4953193a82b3abd0760b752909b244a54b494a72a094a4e63a98b056e8784ed3194ab29c8f36d05f9396f7f578a5274af67815b1d4c64e8792790abd1f41ccf6eb4443cb72fc4e44ee529cc756e19d575fa1ec153c272c15ba1e83c9c3053b5b91ea33361ad50a74d93129d0f41e4e29d0f66b653719a87a1a2a2cd92a4e5b97e6e89b2bc57942cd3764217a6299b2143d522c4af2a4d5948a4c7487a0e5bc9c2fcaf8790f5564a93833dbcb7545478ecc49392787d04989ba265412f6aa418bf56862d245ab1b318ec858213990abc608a6d256e20d4798c748f13149d3757c3c4750d5ba7666a4f0723a54a1e86877435212dd5ecf68898c3c9f49ca72fdb2fd))
(br 142
(br 128 (k 7 14 0x1693f67653666c12f45fe86c715aa71336098e68adc5ba7ca1a6a7e8a1b042f5369a92ed51434cd8263bf5ae4f8c10bd9da66fd57d3c7eafc28f436085295a55b04af058957479da42cd345fa286c15bb3d25) (br 126 (k 8 17 0x31cb5355252bc5e9625784dac4bd5a841962b56a82aa8e58c9ca399f334959a335231904dac49d62a9f39051d9eb798ecd1bc9f2bcbf588b187a9f3103d922c533542678a1b14cd83c842dcc761d6752d9ebfade2deaeaab194cd590aeabd0731c978cd0d4929ab0a9329155b7a6694d0496a6694a82c1afe4e2eeb5b1f314a46bace2da9abb93ac7ccca4aaa99a8327878a326cab2dcc72677f1295074a35ca636b3cc7ac64daee93c3e8e50462d64a3d24ada92aacc69ec109d2d4ab2c59e5b833d6a5697ad721c6ba8643abe9e232b0ab6a7ccd39106a7a93318785055e8916557a9ec10ad578ce518fe9743c3055e4b8feb7938a697aa321cab33c93ade0ed1) (br 110 (k 8 19 0x10930460a3c31c8f9c89b25c8f609aa92c3c9ca6a92abc6089ab1c87929ab1f1390aab034d50d39519425a92ec129e87a3ead4958e16aaac8446c25414e44e4aaa3182a6a72ad21325579ab2707f2bcad93a9c31c972d4afa1a4acf0ab2c4a76493527c9b1fca75c98a324a75e92114e6798a47c24d16692e13e5399a67c2467d2453ae4b14e4d15a8a517293c849cb24a1a3e518ce47c258e26c5198e43d368f07e2f95627693ac74f37afe87a5d8307) (k 8 19 0x2c6329089acc52164c1c64a82ad1318395667a8657b0493c9452a3e122408c558a6a90ad447d469d14650d1f33b1e0e41e4a47cab156bf33d820c7a78ab51ede276a731d9e479278fc1c14b2747d5e67b0457a0e8fc959b090af25c1afa1ad4952955ec115f3993a8e4787f2bd475b97723ca6ade3e16e4ecec8f0f647d3d9e28c9727447d6e45926519ae53d2eb53360e0de938be43d3c7f20e8f0fea391eb71824796e50e0ecf0b74e42f4271a56a52b0452ab64e67abc24eab33e0f0f86b44589226899216f83a3d4f0b793afc479af0f6086bc3c6f1fc8723c9f2dd4641d9a09b5bd4f4f8feb516f839071bd6760adc5b8d756cfe16a49972d72ac87a7c9c4cc1f96eb593afc5b97e16a2dadcbf60c7c47ace938db8feb723e3ea311e8fb3612d50d1648b7ad4cd6a89cb44c92a6d5273338f9514d61f15))))
(br 148
(br 128 (k 6 12 0x31c63d7c9f33c6399f0916d1474b6ba8aa38295556097264d1e630f09ac3cbf51460b5dfa648bf6a87eb5ca7928d54f52d84cfc1fa54b5c7ecc61f37) (br 126 (k 8 18 0x11e3fabe43c1c60b3d370971fc9f8394f3f052c3d825f8c11bc7f2fd6e146b1c3cbf1fd8e53858d4763c3ca74fcb74d8bd3650f271526a9272fdb345189175a3d05535496243cbf4fd3749c52e1e4798e5ba6d824fd3749ca724ec7304bf6ccc428a4de4a3295a399134121f53594a993eb2b155210248aa459552bd5a862c654249d3790825d42b523230942a097a5baa5aa296a322cc724cb1931a595f56c9b141525376393a670f28e87a3ca3a1ecf24e5babebf2ca225652d6c25942e11f8f51d364ee973f60b5c878d715ca749c7543e3290962136d724256c9c56a2b372829bac69f9652c5419396b98c3d82af) (br 132 (k 8 15 0x67a3f3d2a616ad75894b2d11e57a8e6b99f0d058ebf434fe0f1526214d29ccf5acfd1f5764a2be60d0c41d3e67d1d27869434fe2a26a8a923072650d57450d259fa4e8fa8d8ac9062a7c6f2be7f23d7f13e47d1e0e9fa4e5fa3e27f0747e4ad912733e93c7d6e6b91f5f91f136d70b183a4a51e7e5ba3e9f2fd6a06bb467eb523cb727cbf4b8ae8fa96a9aa3cfcad8fe438de4ba7f2714b5b91e9fc7d46038ad4a5254b93153e4391f072fdb211e3fa5b071ae3f9724796128e4bac36d4fa4b3f49c4b60ec2a7e4fc7d52d5) (k 8 20 0xa55c9824b94612260aa2a4db49fa1f2d27f8b2f55241eb2d71072d53eaf8fe478ee438c14b89721ece5b97e9bcec2dcbd5496b451220bd92a8a9eaa3070c992cfcbf9d93d3564e4d6620b5282b930676a2a630731c4c53e9fcdd0f8ab6412f3f6b8b92ae0e879b2d1484af0d72d68e35d5967a1e988b193858c9d5e16b471824ba1e3057f275645752d8395f60a4e5fcec1fc8725e4e0c9ada8e43c9d4b87a8daa0fe47c1c26d3356d474b8fe4394e5fc9c48cc5b30d))))
(br 160
(k 8 16 0x35c97425398ca4a80a1ad52bc22a93a5a86b5daa92b348aa6292a428ca4e84b644c62a80a4e92b746ea429c84550d98ab296a9ebd809aa43cbf6cbf46797e182fd92a7299892bf4bf908fd07eb1c7e9febe23eae3f59f2510d4247fabcc52d83855d776b99e84ccc1498aaaad755c53a9268c1dfa6ecc52d2ae305191824cbf5ae5f8d9374fd83c967e0af4fdfb194e45fc94dd4852d1ba9ea5a66c264e16eabc950749cb7aaf219b9214c69f3b)
(br 163 (k 7 18 0x4e5592f4d5203350976ba6a35ebe57ede02d5459ac260ed5404fd36480972b74f94d2dc7ea126499b3b638934d460a3cab19c9aa5c16ac0cd4a36aa026c8d97ea7c3660e7ea9e7e0c12f54a6890e3049f6bbf4b9334c94249cc0419b094b60ea196e80cd59f1943c4256e56dae1fb4f9a93b58e7e87c9d1f) (br 166 (k 7 18 0x3652d053c9db30d4546cc64988dd57c0416a8c8b24ac95aeaa8a7abf2750d3f6496e8083264eb50d758b35aa6cc249aa42928b735c5b884addaa7f0d13764256a7266a4a304b1344cd8ca12af1b2908d932612bf9391523525678a75dcbf59d571358ca6696a4ad724a7ec9e7e19e9f9094fe6b1963c19258b5632315b3254c492cb46a8fd58e7ec7c9e0e9b83f50d6ba5a84c869f3b) (br 169 (k 7 17 0x55d37263070a28c12c58a584b1af96f0792a66a7c242726ca630792a66a7c352d0fd6bb4e53909514fd2aa60b65310d9649fb3983c64405192aefd6b86eabd4f9bc844dd078a84fd5f6b95e5b98f25151929424fe62a1c1d4f8490753e1a4561e26e839076ebf464a1e6ec04d94264296925354b721b078c8d54c4b74963f35) (br 172 (k 7 17 0xc950d1920e92a73092dc5862aa8a724fd0754612d5212d91318ab746a92e6e9b257c042c4dd90a929c858af6026a8bf6ca5afd1318a8b19083249f55612425b29c9fb251926aa6b191393459e27f1f2d4c60e21cb13542fadcd71a26c9fa6a8fdb48b7356bec79fc609bb6f1223f5ae9cabcbf939194d4d54e4bf41d092332d2123f633279f86bad296c869e09ab5c9f7e9b26ec8490c9e6f3b) (br 175 (k 7 14 0xc58d73f26a92a6e6789ab5e7f1508f1af27b57456133b4de4a7ec1c9d8304b184a73255460ea1a9f0d2026ca9f0f13e6b9923f6723566a878a30d792c1c809b3355dd679fc64a2a926caae9ca4a6e8d5326121ab194e4d97e8648596ac24d9374fd9ac9d1f) (br 178 (br 157 (k 7 20 0x5f855e4aa1a729aa5b015bcfd6bace639318385ba7caf9bc542ae4fb164a18a9ac9467a7f3183a5aa7c244c60eb7ace96a9f0d13920cc98493f839fb270cf5e992b79625f8fda784fbf52555cd99ba4f211925fade578bfa7c8f33e0f19) (k 5 15 0xd920e53d3f5de4e27f255554fa886cc94b753d4398c24dd4b51f1b315465213f4a7a6e4b67f01)) (k 8 20 0x3662a86cc4938fd345af210fd305079fc64a782255eb79bc044c521464a7c04d24504c8e6449731580901868bf6c8d9406328d20243531485254250127f19b8ac4568bf608d731d4649527838c12b49bc9492c1d1a18ea31bb0715a2fd824dd2783a36e2232869bb075bd4f4dd3e4650137562c92a22669690192b5e7ea793f53c3249f8484fc65b24fe932583a6e41d3f2fe4ed52027e884ddc67d5c19b254e4d584a027eb5e7e24a19266dae7e4fe62a1c24dd3f60e10157a7e6cc566e41d4386a9e4e5453347e946ab9579ba0f3126280a733f4cd4f8780f6bd7eb5c3f4dd57a9e5bcdd072029ca9f0f90886d3d3f9684fe0eab96e35dab090d584ce5312d2ada6284b6521374a79626e9aaa4a722fd3f6cbf64e5fc83a72454bf6aa026ccfcb1a670f8c8a2a63154963f35)))))))))))
(br 106
(br 151
(br 128 (k 8 17 0xc15290f2709fd25594964e95b342ce4eba96a0eea1b5e478714894a524a54e68f2760adc5dd3b1fcee9a84ea9464b045e8e6b318293938a8b34fd2750e2949d2cc2f6aab0a929ea869d8915b4bd99aa2c10ab5293a13b27c9d82b55bc7419aa52cd0e2cc3354a59a1e4e0cd5298259a7f2737855d77a2a954d2cca6a929eaa2c114ac9aee4e84dd255151d3960967272e56f1b0fd4d63a8d9722949b4ecb92cd6e9f16a51c5759cb716ec121e3a9291d21e1a2a31d4947e91b1b66b3c5d93550d375a93a21ccf5c8469faa1956cf2fd9a2eca306ed87074755d430b31393f4f24ea950e49afe4f0f) (br 134 (br 102 (k 4 6 0x4acbf43c49c7f5fa1ec917e9fa0ed9) (br 142 (br 104 (k 4 5 0x2dd0f21ccf0b55b99f39) (k 6 20 0x2fccf41c4ace441d3920eb75ab2404ad7496c6aeadb9669996d496d2a58d22664b2cd694d825d754b49db75a54ab743c698911a4a55bafc4cd4acf94859c9cb6ac2a4a7a59add0f33e72c1)) (k 7 14 0x2a41394aebb295ba0ec1344c91b260992325563254a0ad59912d93250e13949522147a6ce4b3a4b04304b52a522c910e38b456e1735fce4a3ae65fca61e15aa916ac90b794b04d10d343b660f2727660992a088395b294b42ed394958250894b042527720582912d5921c5a3275656ea793e9b))) (k 7 19 0x23c9f33c93a1e0b526e92c1107304cf2fc60ade3a4ae364dd2b87ae42dca928cbb5cd148397ea1a1f2714793cf493cee5253d274ec47d731d9c8304b3a4a565d96a9cc7460c7c21d598ea4ea0c1d0f21ea8a36274878eb3da22fd0f24f076cbf525)))
(br 142
(br 135 (k 7 14 0x35ea2a0851a1ca53356251c9f35d022ad431928e99a4e56cb333cd39c84b93e67d1d274cd4b94ae450d56a394367a82c120e559666b99ed109f9c891519a6428d12ea6bc656a54c25d6b31546ab2fcd733d8228f193259b0d0d79c9924f4cf68a531512733da264982dd) (br 147 (k 8 18 0x8b2ec66a1c306fe3f9225d93a53546bf0c1112a334c51ad50d5f8519fa28d125aa1abf2f89728c93bf96f58e3e253414e49d1696368299a6aa8a7252539a6c244e94d84c653d11228abb17eb55296660c04848bf4f56a4ad494f5822d5a70daf91f0fd1a70164567a0a6a9ed7f1eb7040509519225aa7a7f0b5305629ea3d6e28c5ba3d2e28c970fe47addae15f5191e4cd515bc245b98c66aac425a64ea1c518b32956e5590f015fcec23d265d92e27a9e3794d15649b3e2e959278bb34d0e1830d4650951d7cb11825aa733d10d4a8ba438c125cb32ed629ea3c7ea72ba966c2a9acfb229ec7d6f47) (br 131 (k 7 16 0x2324cac5350b3afe8fca5254ed6e4ed66254b167956c114b564b184a325acb796a4a286cf54cafd1c5bc7c8fac652d31878fa9ea184fabf2947d35a38bba5ab7d0d4f25a9ad1d5657d6f2c44fadf772524fa6b4759c58ace9a99f50535a3c7d6ebb135849a250d3549632292b491b9aa3e1956d3465a94a4b093f4dd58ad494a333d0a8ac34747d4349467cee12608d74ed92cd) (br 107 (k 8 14 0x3f526408fd4054a287515071e9a87f24c8727d2b64cec9dddc1fc9cbf4b59de0c28c873f8c125c9e5f93f6b03f56a9f99d4c5a549b7afe4b89d2ed6e2ecde1bc97498a3439015bc5349e871bc93a788489d7eb048ca867e8835bad447b359e29462a8c9727428d7250bf53f472729e85a9469f99a560cd8a9fa5ca027f3058710e765a55b16e438f624c7bc2ab66793f8709b4f5821fa9f23d4666976370b767a86a6dbe8f5f) (k 8 19 0x54c33ade54d2ec3a7c34e9e26ac3aa6c197f344934d6774f4b87321c2677f1eda72a299d0c62c6d2e4ed1b33b0f4fbb8ee1cc870b1d0d2e33d3eceb7b3c4f9566791f23ebf1fd0eb3d7c524b96899217260d7ccf9c899a9aa4ddd6f58d6b52c304962d4ff5336e4385f3fd7e12515495052d5ad4d4e63225268d254514960a9a67cb45de33334d5397eadc5de12465772e5fa123013f519173090734b90650d0e45966b14f469891a1a322adfa86a12c10c112ab17ea7a9d08e0489dce635a3c8313c8b2ad62b388f5fe969e93d4bad4376bfced1b50d414f6024651f5052d4cd3546e12cd678586537753460a9afd2c6bba76276ce34c4f25c3713a599a73b58963a59454367a27ad343b3d6f47)))))
(br 157
(br 148 (k 8 15 0x15d4552522b5f3f50109ee7c4f2d56e364b725c2b1cc674f8b3a7b5f13e366b37f2d4fe304d93f5151b25a9630947c1cacace58cfc83854946b723efe07f86a0259e128cadebe9fc9c1533f4b5462bf3705727d46accfe2a808bd7e847a8cfd4052213e9fa02b92b4b14b87927c56c7f2029f86a2aa327e9710d58a7a8a98c8aadd6a21b2741d1557c4554658ab24787717c674989524d2e31cfd82d72ce6b89735eb2426964a89e90e6bbf4a59630916a84c368e304b921525455091fa9ea44b583b3c294934bace558bbab7554d50d21b014664e23c6767823d2667cfdaebf) (k 7 18 0xa54fa5c8a99acf1264659e33e2b57040cfe322a4b98aaa292a927e91516b5f4344eabb2580b5c4059e96880c552d6bd3c6b93940413aa6a96b1604cd84a7a80b3cb7366322c4cd43581284d7375513f65b47125849fa809af372022aa4e54da4ab709059d5d5d5655552443ab35b4fe13015f9fa6bc9c1aecd2e2c099b158c9faa8866a04465495a99a9299256a4eb15461307))
(br 160
(k 8 18 0x8ac354522a4da1a92c04455af19364232a92fca32ecd98aa4a36602b90d7afaa6559375b97e1acb1274bf67c242bea7aad7e43a3ea3a6e6b8a7c252d47d25454fd67b342dd47849ba2de0292c9c8aa020a3d9cbf60edab1c351b495450bb7ec6515405ae28b15405722bec8962b3cdc58acf072ce55cfc5d68aa6ac225428eee60ae4b6a0f910bbae44b26d6f67aac7c2a6ce2a4b1406eaa5982cf27ebf8482be8f9465fd56128c95f80adc87d1e4f29)
(br 163 (br 148 (k 8 18 0xbb28e1e8fa1c8f85dd660e9f0b5544c1256b2b3a9658b3c8ca8aaf93eb71a65599e5bd8d7221cab0c15363e4f636b79393f151306b250acea5a7b1913d8cc1c8dc9daefd0c151425d3e9fc6dae9ba4e5152787c0423d7623d56255010b0a729132582a8d7c4891f7f5ba7e54425d6a27d464add56760c19f5b52e7e95d641ed6b9f977770b14793f25d3e43977630de23c6f4fd27276bc346b85f4b56326d4d2b6a68b54b85a9629754b5d3e56c974790d5cd2b56495d2d679f85890d556beb74fe4e060dd443d9d59aaddd4d4fe3e16e5dd564fa54346b2870b71766ca1e3e9fd9c27d675fc5ac7d3f5665aa888f4fe6aa6ac60e2ba96a9b4b14d699824b552b10b3b3a96588b969a1d9f09) (br 128 (k 3 5 0xa2b3d3743d2b) (k 7 20 0x12d6bac4c9286dab1c648cb65512325698a9b8d72b59aba883a7cb723c314b94f90656b3d4f05a99acf8ca0f3f4dd3358819f6d536334b1838ca92b13350246d3f29666a04b711b314b75892e54b3e1a19e9fa9eb16048196819a54b5d4f58902a5b3d3795867a7f1ba893f93c24dd1b26b99afd))) (br 166 (k 7 15 0x8f96e83ca4b394355d534cd3f52e0e4fe3e2beb721d1f9bc254f083c253e23f095ba6c162b510248962a34f9372335f41d295b858c2515284fd0b59fa0f2967b5c5f9ae424fd67b34212bf94a0e2a309284fd2c2aa8569a75f86a327eca56f27) (br 169 (k 7 14 0xcd33c405334f67ed7143325558cc1d4f4dc2969bc557233dae20e6bc64fd66c3c6682c67ecf27f0784c945ba6f2d1b296a4a5653d36467a0ecd2c6331f28a1735983abea5a860beb941e7e05f21d632ed72fd8f9072dd259b93622a83a7cb3a66a5d7c8f159a2a5aa5c7d3f33e1209b8690d8c9197ea126085aac4953d9453f5273f1fa549270f0c1849fb372edaf29) (br 103 (k 7 16 0x15269c55250996b850b34508a154b5d711525c9a6818ac646696a58a9699846d0d5aac55910d58afc2c5aecd9f8b135ccd4ce0e2a3152c52da7c2435d094367e35e1e212b592a561aeb5a7c0480847d2eb1cfd3341d4346c25e7e83c55251457ec65015c94b56d330b586a361e5515152d8c860afe2a27ab57e88dd650d4f4952c5533f22aada1a87a67076b945096ac66a549833f41e1329) (br 91 (k 7 20 0x4cd4b23252cad2517f7746d8321a292aadde127ec9c50d19afc1c20e8ad7e127ea03370b98ac7c2ce58a329ea1b5fa1a661a660aaa9aa92a8a670d46d192368cc050929299a8a4257f7723283860a6aa4aa35f86a138313d54533afe3e4e0ce67d27af8fe96c24fd0a8c2563afc566e26f0924e5153952e135f4663f2904a56f849598aa7a96d0d4b8384b6128cca63f6b) (k 7 15 0x55c8aa1b4f47ccd2330727ea7a57092ce84909839198f89fc1e872919a4644d94343ca60e495292528cc9d4f24e94c7d7e47c9b21c146b9bbc3c12a58ca572a78b153d3f4951f52e13072128aa3f3703dcfc5c98aa8c5612839fa8093f86851cfd338ca564545897e1727ea44b1518634f4b154cfc9f9170794b5d3f5f))))))))))
(br 103
(br 148
(br 126 (br 98 (k 7 15 0x4fd2f13e4be721c57916d3ba39474fec687ae42e53e4193b9c95a4fec687abc584915c92f122cc9643106f2dd5e5c94a48b16952f56212a58a974743d0729b2f6092f90c742ea9552ca5cf4bf608932fc975949f54887d2ca8a55725fd6754d3390b5c4c9228caa345) (k 8 17 0x10112a80abc80b1d2107927ebf485ae1e44fafd4a4848d57aa49fa5e80922a387d2b4c295a80912caa5497c95158e92f2fc9ea5e5f8ba52cbfbd92f2fe1aa52965fc56622d74b4f47b13db292a869133f4844aa7a90c1c4752b476bb044c55e8e89295a52c749112247e3aaf05d4354b3160ac4404b11228ca8e86a028789a4495ac114a7d9884895ac140483ced5e112928fa4a95ac14844aa425eac4a3c063a2964aa7a5f93d52e1e83b048e93d2fe3687c052110f5fa42a96bad44396e4f97e254b14852f5155e43c8ea1e80abd0a1e4bf132af45845a352d08327c9322d1aaf488872869ac1d0143d3f14a45963476994b23e8dd1c5ae8ea5c3c90c1d8e31d6316a2349352a2a790a79fabe8fafc9d8bfb1af2950e69d8e2bccbc97a3f21608feb9)) (k 7 13 0x10f2f51d3f182d74c45a9831d16a69a36a3a3e4367e1522b56290c1c8ac6da2242c960851e373d47cb141d2120e69b258b09143a3a1e2dcb92a65e4952d2130d23656a121a6a5c6d3b175b1a5b438e94386d1c8ea629d91a46cb94c56eaf9532f1ae5cc3d825153b4246bc3443dae5caf42d4c1246865165e6bc75a301))
(br 142
(br 128 (k 8 20 0x3f53e489ecaf23c99638af0a8b1d872bd5a87bb8892e4fd4b98f12f7732583430dd5352f3b1433f4d36382bd0e4bcc44b93e63caeef1b0b4a8b3ba696e57463b3466cb551a192d5742a233eed435fd9a31f7fa5ced357e82c56ea1ddc872f74f18266a972d1632de5a7ed045ba873d8dd1c54d77a1aa22a2b19329ed0e8e28f434667614ab55b9470cda3ced217ed9c53e566096e8d9fa2ff479d8a3d0cb79ad7ca185799b437e8fd534a893343a39435b8af5dc4f5455b9faa0d1e36d7494968ad2e56a132af6e8b7648af15ed17e877242968a5286937e992a8a9c52dfaa1aa3471225c94a57add824946095a21d1ea3d0c6091e8d1fc57817c87aca9cab2e89652d6951567528a5a86a7499555954f545452c54b2ae8efd0af15d8720eeeb3d7d9b2f) (br 110 (k 8 15 0x23d1b2b492a5e4bcc78d8639a6871a72f18c1c60e4295a79262a52c6722b25894b39a0ae49ca9a8d853ab65eb391e11aaf1a49321c569358dae4aca460e273434be1e079578f66696b0723cad58c844e63e51ca8a8f3d5052d4853b838a3caca3cf5218d91f92c2410e879bd475694a59841c9738a1e33d0d2f46d5f1222a28fa3683df62a99579072b56ad107f51d5a1fd565890712aad2654e59907043ab52541cc6234953d94f4327292a364ccd48da0e7f63916c9) (br 132 (k 7 15 0x2b525454a52148b2449d122b508cabea8cecb0aa33d4b52127aa8c7e0e1559aa7b4757c5255f4f5479ac1e364ed1f92b345897e908a7a0ed3485334659ac120e8da4a242b527592c50af5b93d4858218e479825baa3474e55f8d94b1395a98eb121c5890f2d4860ed1) (br 138 (k 6 11 0x29654d338fade19ab95269e87cc4c54e42b2a9afa9aae6869dc844e6962dece286935f4b74ce42d1) (br 126 (br 104 (k 8 16 0x7920d2b590438da6f20d2b7d2dcab242ac96e8dabe97a3e5655f6ba4c1077d579665591b498b12b497a4caba3a7443837a54ab1ae9357a2c599565652110655a54c557a44589564cd3b46d1f24d5e5ba5c25565315624e55a28e2d9673b46d1f5b8955c83c906952b4b72755ec72b2594ea0de28906af25cb9274ad4a8af264ab274ad62b044891b43d5f47d2fac89792aa5c1c974991b4cd1f35d6e2e4d72468eb5) (k 8 16 0x4d675851124cc94ad0916292512e4899a57b15622c56b1926aa395a2a2a09270f51d3147c99a768f8cd3168eb18caf43c919588b12452a59d1f978911c4b15ea926689d0f47914a8b1324e9628524458b1caf14e579224c8af2ac59264ba46962cd98ae453d350b566a6aa731c9759cb75c94f629ae2ca4a99ab916e5ca36c583c8452d519da86afaba87a4a294368a747999478f850d3351d4eadadaa49d4c69492f55d4493a58ad585031114592f4e23e97256a945444f9797e6696325988a3cc56d53d19554a4a548cada4a95aa4a9450e1f25a09411494c6b22d49541c774996f2f0974984aabc97ad4b1acd3e42c1)) (k 6 10 0x26aa89a634d83311824d47f34e62ac91b49682c91264c89960993212c2ba9314ee0f1912f4e85698a5babe4223d19242b72b56a4852f29582d1))))))
(br 134 (k 7 13 0x107052b04dd80921688fa64cec68829d5edd2d60264d14578af8087ead2aea72a5609922daaf375a331162106af688af2f5212c5ba4e9a664a1c316c1a9cab2be1e9595a29c3f95250e629927692a9e98ab487a6707649472f58d584b14ed4f24ac91a6a19fb3160941102c12f456ac43051b5487fb69a6c9909412f4c911e6095aa92ceab8af5f24a20489634dda0889304a95e92548562fd1fe02cd) (br 110 (k 6 11 0x912c49a94a294b528e56cd56221eaacd64a8dcc5411629a8aaa73355cc84262a0a369957b442942cd6264b34b512653abe3656429e6256abc7eb361f01) (br 104 (k 4 9 0x504b190a3652483988afa2a7615ebd2c572fd) (k 8 20 0x3995ea766c3c9a9621065bd1c698834e95257c3d075eae443cad588a8c3d1f5557b2509f5cc6cacaaa43e9a5664a8db04236a7a8f314ed8214eb6ac52566d046294f4d5315691b53d6d4c42f48dacaca56a6ab9aa843907275729d94ebd4fc85391725294f57a765a82d4a97ea5abd2c4ad0f25c84f54f2baea57d657916a57d24b97e87ed05214b5455494da8abf1b668aaa9afd59466973214e466a9e57cf52d4ad82236cd648af2ae5b972c1514c917aa6992cd9285797296b04c914d7ea86326da26292bf6ee292a6a7a9295efd1faa1abec1acb342b4fd66d161f01))))))
(br 75 (k 0 0 0x0) (br 142 (br 91 (k 8 19 0x14ac113b93c84224b33064298cbc578af6997e6b8c72fcd79885c946814c491284bf8c8952853128d2f60898c1c5ca631f1794aada51a332718298cbda21316898262cbcbf31cd749e42fd1a28fa431527a51c28d8252966d134e4e1364f946b3a7a43d1d8e5f87b12a3aa5ac12cca508960ad65f012429c98a5a83fc9cbf47c638b52754b2f8aeac6a5d0d7f54c5198f3b159afa87273f83fd0d3b52d474fade2b2a3ce5418fc1c57d2a928954953a2757e8f96ac1182b384857d533fd0c4fceca0a97555fd6f272a0a571f2fc5be86d78a82facf5f27c172a35153a49499a36a3a558224299b056b2f2fc2253ed705ad7cbfad89dabe6f2665196a2f4d32f2fd8218269abe5faf4ad59c9e02c9) (br 100 (br 128 (k 6 16 0x5293a0bd264abaa921a1a76a490582305bb2f2767f02cc7fa891a2ce4ecd156c197afc9f15f2fd828da4ad70574b55653f4324e9493f1ba3aa660a4ac7) (k 8 19 0x97a7655a3290c1c9792f54c97d1e0f0f097a872193a32bf236d71079db1c2a64f14669abec79bd1f09ca778713c675184f2bf8719d215da7e0e13ea9851a7e77073f95f9394f166909fc2b68e3fa1d1f14a53d534ee0e8fa7d8e27ca33044fc1c9da9655ade7f59c3d92546d07b7c9d4e051a4c879dc9d7e0be43d1c5368ea98be46d4783a7daf0921215659a3f095292a28d092d5ae15a4ca1d8ed104fa6b5f5655359ccd155284d1306eab399b3b52d1b8397e8fc542ad2f25e7f5187f4993619a90cbd760a346e42988795ae72489762552560cbc7f538a38f82965e244cd17b2f24d4ea330466982b318231aa683aee1e25e9d90f51509a3a8c2552f3890a8aa12908872e4a55188528d230729d3e4e51b23e28e8e9f13e1bc9fa790e93ced8edd)) (br 128 (k 7 16 0x5bc449732f182dd0cd50c49b04d3376763f43354a609561326f4d4a56ec9c46a6a6ea1e5e1321824794a892c4b96693b2f21d4eaf27c21ca749cb9979a6bf276aca8e9984f9325ccec669679dd1c4fccdfa92a360f692a873b93b5c306b3ab34f7e8b4a9afdaf9ba1312968efd4953ec7) (k 8 20 0x9998a82b113244a62a0b044ecab83983191219784a65e8757c8f83843c1c9fa385cc1c5c92655a76a727655abcbf10f47d07a3a7719232a3d454125e83c859a21e97a3e83b34af6089321cbf27cb94841e4cd2552149b05ae2e42c4a1262b9a3a42870a12550e4c4a55c8a58ca429f63bf420ea8abcbf31d6220e5993eaf35cc75c85cc1d27284bf31cd790b149898290c549789da5e90a628710f0d1214a65ea999c28cc17e99a699666f838a9c1d2711e838ae49d0eafa9f3b1599090252a6241cc1535514c5fb2f5789da8e9321dae35e2ad125a4c4c760972172a5c1d4d3048393e53891448a346c8f578af608564b149abc9f15e4f9029134d732f0b983a4eab18f3b9084d9572f25e8714b2712f25f5390c1d4725e608f683c3da2dd)))) (br 128 (k 5 15 0x2d543053c9d82989523fa1e4f90e52cbc6ba6e87a5f250d74fcbf84a434d51443e4b35) (k 8 20 0x27663a8a5fa1f252625882c4a35660e9f15a3fab2c735c2c51b5660f5f2971f2fc5fcfc4fa7655a7e538b121d1f6397ea59290713ea3b5cbf176b75545bd158b0920e9397ea2c840a356676a9a4307136b74f860b069ca9b0959c24abc94262c256dbaaceac97307516be26f5f5acafad6d96b97e2fd3714b2fd3ed79fa1f1512f0a34dcec878398e5f8978fe8790e48a9cbf31e4e4ec8751c92a0e9f6b850e0ea3858a83471fd076392b4cc7f54daf5f15f315350b1afb1f4354c28f3e33d1c58947334860e28eafccd4b4adae9f20e56907acacea5851ac2a69329295aa5a7daf3f2fe130d16e639ae9f851e0e93d7c49cfd0f08793a628794b2f86a8ad1)))))))))))
  · exact (br 107
(br 103
(br 90 (br 91 (k 6 15 0x9ea8ab98a3a5c6d3150ca5cac36e86d1a26286e1c6d7b56d2b37ae6a59074712ba3d7c92a86c5b061db66b58736d95f20d6b3d9258d82d88e7b95cfc8d9319f851e1d73516871705096cf6399471f) (br 106 (k 6 12 0x11307b2052e4595e5994631d0c2be208da39212449bc814b85b5182e902a359a3411b472046f4b91e5989723d625791348543191425889122d1b0fd5f0b) (k 8 20 0x53d2d50d3f45c849294251a234b162a322350f4ac879ec968a6970f67323c4861e43e968ba1a8c46857c2c90d0c96a135f92a14878b94a47946af62bd8a2be160872542eae1fc3f8e6a323c46a163f9465991f2d12e59d8c4b8e647cfc4b8e651abe86ad06306f199eca32ee9fb6da763d2e58d7f25292ddd1fcdae6a583da5caf2cca3238aea82712a92b4952d1234127f2929294d0c5ca5284e5c8ba5389468a1d5d3f45cfe45d570a3a0a9343bd88d2c4564488fac9204f69707b2352ead22c40ad6a392e8f2bd8a24a90d3d1f11e45d5e16256a3147571465cc7ca68bb47173aca863eadea3a3e331b))) (br 75 (k 6 10 0x1fc1c8f2648a21e51a52b14a70813551184879444a5234859683da22c54648590ac49291b36c8ba18339ac8ec6c8b62a32af) (k 8 16 0xd6790f27321292a22354f25ba4c85a0c8592641a9ca5106a10735ba24a4992888a7948b7234c55448fd0c8bc6d113c858b14348f641a54ad908b7254a7106c92ccc50c92bcfe62ab4a58a892ac48d95e4f62292b144091ad518a46ab612a301f4f643906b102b91cf641a84952956e2dc5694a50accfe2c51a1fca5a366dd0c24e568d9b6b712a5294f0b57a14295660854a906508a6d521f1110acdae68fa7f1b28d5e8b10657c95d2c508f28da969591c4967e4acb9cfe368fa2e5b2ae835b8428ae4aadd921b68da34955380af1b45c8e2d86687a347d066a55988d1265291ec5568b71463302e97a2b6a95a3386351c8b8d96e6f08b6aa86519130f0de1bc37c6c673596e50cb7499661ad464706b22daa5196e4fe36790b73191651a845ba0d5e91)))
(br 91
(br 90
(br 82 (k 7 15 0x5753d4b49ec74934911d4b489a4de44b53d2369369263591461c54d1249144ab3410a69245da4889c4ab23949442851d06b2591252193751c8f2569bcfd1f8d89fa3d1f245a64752542d5f191628e8448fe8d2047d08f224c244d19b49c40dba90b474abdd4920c2508b224dd4ba06db691a8e86a9ed0caea6f85c4831a33692d38d5764b29) (br 138 (k 7 15 0x44d192929ea5ac0ae2b08afa9669d0e524a632a0a633f2c2213194b69a1ed0b184a31464aa824b0fe31a190b4ed418dcdc29a96d256542e6e8ea7aa08d390850b7c8f98c5c2d6bb9ed65475215052a3984942495569492248ec25195095f52d4660d6946d371f13720c4dd3f4a45f23e123cd7cf64a509485aa11f1b4fe8237e1757) (br 152 (k 6 12 0x51caf4dc4f4a3b78fe4f55e9ba3f4d0b4a5a794a5093267e9ba3f25185565439f90934ede4de3f5703da9683224815195e2172d534bd4f542568a6a248510637a6e7b4d922df) (br 159 (br 68 (k 5 9 0x12d45d3747c96d251d56486a3eb1a6f2925a5363b09) (br 54 (k 6 11 0x2568fd15751626acb49ea8b1928a1f6336911b47e8b613244b464d14c22548123c925b44a9f545b4ca4478b1134c53883d91c5b57d372b8a716c9b23f1f09) (k 8 17 0x26ca70dc7709126c8e4ecb69b9a64f47c254a72d8559b9a67f0ad9775f4eca75ccb6419a68f11a429294782ec73091e4c94a85b1ec735395e0fa3c8c2950c2388f28d215465f05b4dcd327a3e0ccd33f85b4788d23c47a544683ea72bc4291aa32f82c1b94e2b8ee11c9d96d3734c9e8f8adcdc3334cfe29c772bc830791c51a5950aa3252a0a54be191779babe6990647a3e102539ec8f1dc832bc1ec731c47946a8cbe2711e4291a4086dab6bba569d96ca684e3b85f2d85b479bf5f0e2898be8f9bed7abe472364dab6959b6afcdc58a32d33d8d4479476ccdb5dc16f0e3f9a73b3d90c518ee57902568574a91e2765b0be476bc5691e3f9be23d7c84a5b3734cf651))) (k 8 15 0x47e6e8ea4a96c252113d4b6134932437d571fca4c7c8f8d93726e8f9bcaba6e7f13c8f84909564c9465a67b0722c99226e7f23c4a9371f37cf64309ea8b1f26f251473dcb61290a825112a4252d34cf65f11d5d56da492b9088fa272d475218492d5250d4ac4a52d89a92a1a1b5f45c519224dc7ed251d1744d1f55c86ca52b4df2629b2d4ed294df0a4ad5f2531f4deee890a0cdd57b793728eab896c85299b9ec4d912430f6516f97f28644c5d2967d4763d1e5252952ebe45d472533757cbe48541a68895a4c92be95aaf49534afca4db5b)))))
(br 111 (br 138 (k 7 12 0x5dd5757c224c98b93755d13bbd6d8b23f6b0af34c5a25a699ec573550a0f33711caf34c86244a137cec4852d4653d47daaa08c19673720c6f47cf68ea6c29b11465512928ccecc4c5d419b9459fa3f1b2af0b) (k 8 18 0x9fab7293253115f3f95e51d2452a2298da4a4a23811199ba3e26d4b988b48b33156442d1264d265a85096d2531429544fca5564adad3114c65a610b2a489fa37374f5132cb2d4650d1373147e8b5113f4c5464c47db49e42cca52247a2948946d0a224aa47c56cc6f627e8dcdd3d44d0d4648da971f14a44ca531a29514a44913685a64598db193243d90d8da271a1938d154ac992a4a3298d17021138d14a448f49da626aa148fa6345b491f27e232c6a34551947d21566ad94a44af751aea44488fa3564892d5192d88cdd494950dad93b594b2cb50d47453942bd2b662495414c49894691a68d5099589aa8559c8415c5ee6e90a4a9e9ec4a8fe578f4969249ba429117c46d4b9b92290a269a15ea3c6d6b2d244d2e7e4dd294fd8b52cbd9a60ce36a5d1c4f636c5c5d6b5994b2234d1753d2972d2b66309)) (br 87 (k 7 16 0x34c28c93b58a585d2d2b28a96a1212bbbac69d95c499426db54b1a87410ff0b8a85956fca97251d0d115366252cdc84826caf773554136e2a4454d9894b671374ae9a28d695141fdaaa0cde2a52d7c4b47d58aca85a824852d23a90a5b091aa91a68425628ea8cad4f49b97343446622454b4726e98965114d5489255365a4dc8cb543ea33435362a112368e2794dc9b89b38a0e133f) (br 105 (k 7 14 0x4ed2b23eaf9655051f9f91e23f575348f91f1ba293b4c48da9b45c083c9328d2630b5048da9b45b4929546ba910b92d85392ac922529368851cc92214aa4c55b4fcc24fd232d24a448ad29e622b4a759c2429c932954d9f8a58fc542b4958f91f21) (br 72 (k 7 16 0x9ead23bd95410478ef49425291962a44906d51693ca12948c24fd1f505427b0de27a7e425290baa11f47720cf68d109ab97316d4b2b66dcdc424932151a0cd923293b46cdb1b79341a962350d22e93294b65f9fa4210d2f96d2b0785e514aba86c9cdc2fa2e5b52d2b21296adf5f03e3ea3) (k 8 20 0x894a49ba3e98a7e791122251e8fa9a2b51f98c842267ea6a622fc2447541508479e5694a5095694f15125535439f89e20c9dabf376354b3f8b3535318f87f47d3f4c4c2528449691251164a52308f29523e3f8daa127ab912a7d11298a3a38898a24f23e85d4ab14a58a8a5a6e4188d24c8920cb9324be16d4b4dc9e4acff3f0891ee7e55cd58a87fa685e29a8d0f2b9324bf5f2ae0f8c9455574ae9652cb65ed5726d4b51e6e1ab15536bf1f849371379da8684c5ca5c7e42a30ae5886f2553f1fc5f29cf66a87b1b51a26e95a6292a2a96cfc5cd379fd5c96b5f871254c67f9f04dc25319fe3c92dfc968956a91b6f21a2f2e6a5a6e4f484354571ed736483dcdcd51f5424251a15d06236967f13d4952daf95f2d91b55cdb9b915a5c7d4685))))))
(br 109
(br 90 (k 8 20 0x50d0b12f0922f19484204a52bc8d3892d4850a0b67b212974c44a90ac92624ba0457a95219287b09e57d0c57a944264a8dc49092befe595293149fa3e57d0eea324c5464cdb0e2bebe4bd0ed64fc974c41ee3e57d0cc928646a06c20af9ecff4314a9b3148dab83f91a2ed0cc9294812864dabe9aa30a7a7e7b0f6973f9162f8de8f91f5d88ca43771150b5789fa327f137465459f97c4698b1f2bd471b1465787b4d89728d8a858bb28d022e51aad13f8c87f1bc631de864fc278fe37a5d36448974689b43d1611a9722d224fc40a5d4227e46a1e9717d5a0ff5f0fe4bd0c0c33f47c7f3dc648112e3f8c244a35464fc4da5cbd5784bc648b234912b576d5) (k 8 15 0x8d932914552508f6291aad29c11cc966c9ed7cfe29632b90812649125448932c50da44a35464fd4e4449946d4213251b144890a8d56aec5694e41a6c0fe47a1ea35d93f5386291abb56862ab4a764a5c354fe8c888c55254c53f1957a22315225315c94aaf0b9244a12ecc516c8d11e8fa7e52ab6862648d28c8f21e7b0f23291b3f15f4d15e56a964a11aa6a9cb922abb2be362be879ec28e1f775a44d90caf1454666e9d9b45f15a57d3462c5622cd))
(br 133
(br 106 (k 6 12 0x7f508ee4dc8cab34d121a7a3eafacc94a25154d87b4551eb52e45a8a12f4990de935994f1273743e2aaf) (k 8 17 0x33496a94b51645392a4d9a65a95e2925ca328552853d175aa5aa547c9421ead2d562578a52b4af24d1f430baab66da685aa6cc729c8f24e624a53115e43c7d124c45798b5916a42922a8a2b490a734caf5a96262a246991657922a8a5a8aca54adf16a42906698854798e57966244564b996a328526e8ca52abc54166490e489a4ab25c91f23e3294ad48ca52cd528b308f5a91942922a899aa546c6c5793110c6fa1e7b2259a0cac720c2526f1455a2bda662906cd52a648c8a72be36494d3478d34c896a2ad35684869e8792126519a3a9c5b52547e62af8b552a2aaf6faf48d94e4c4b35689929d1b6989946d8e294b11154c56a5095a29298ad48552a6c8322c9d85acc53b2468e4947b43519aba1ea714e49b1dbec9))
(br 139
(br 106 (k 7 13 0xa68a2ad2c49b4fc4ca245cc541ec511b55a18d1b13fa39ed36b507b4fd15225768f08d8f6b54d9424cacc4c8b5324c52b4b14d9064391edf11247d662fa2a4649b3148d5ac2f89e3bd1c4b525afa42a79be87c44f608343ed688a8e7b2128132499258afae499284c926d192350ea3) (br 100 (k 6 12 0x18c26c935189b6f98f5b27f8b0b537ca34ddec6b2864896a1629b24dbe53d3f20d473b12d8eaee5889137cb52323fa8cd6addac4d8ae258c71b) (br 94 (k 6 12 0x90915485771123c88a641fd3f23d3d5dc6c2ee43250a5928b38da444c91e2cca51851588921496864fc8f8db348dad45295a1427b15a7f0fe93599064391edf) (k 8 20 0x1470e5430a39bd364789b59b7c4edbea1a8c9f91e5358f224b337c6d2508f34cb36fa868d8df46cdf6b29249531b49722cca34fc8f26edf46e124488ca8d6a811be4291e5397618f4f57cdf23d19a684294e63d3c33536df23e62033b347928d36df21d4f1a70f598df214d344c4458a92ad86945485244a32d6a1a36d3a7af64b4ba1438d98e5391e51d2451cc56a53c5d24ab51c8a78ba51d2439bc8b1334b52c84890ab32d4c5ac826d665898adf2828ea5b1b44512214612d4a35c8a3175118ca9428c914558a5a45956891215665c8ad14adf47c37d434452569925639476b62c378d36f91e23d8e51cec518df63d6c0ee736f8df3c91e9b58a4c36828dbea1a37475ac368e6518f2932be53c8fa690f53e631166866c452124d0a18a51b354a99))))
(br 73
(br 163 (k 7 17 0x8cd0c26e3e146cd8eb7c3351aa9a831111e2ded306d31d21959324dabc3ca8c8f8881ece66f21c8fa5ca323d5a5ed432333b56c259134b06d668c23993f57a6dbeb106d5155a388f24293290a3e9f8c522c9926ca129ca56f922445434654663b244b50d474989672156dbe28ad32bd2188af4589665e85992f4329a9fb149b57884922c52bcb923546d5) (br 175 (k 6 11 0x1be26e7ea78d689a3f8b11d9fa26a79519bd6cada268ca3a35a3f7b1beab92da6ad237c8f9fd2c25264c548aa7f1d465be25b5b2831588886cfd6556caccb4c992897214911664babdab3b) (k 8 20 0x1ec9b4dc51aae6fa7e9bcec63ace1be518bea795f3b9b88e419a68f95c478be1a73b44dbe9ba3e8713b9b8d3a1847ced379283c95f3b27645efdbe6a8a51be7b1ac8b2debfd2e3e6f14f37d3f4dc9ba1e7650cd50af50cad9d917374ad1f37ecc37cd54f50d2631119b259d84b676df1bea353c12e764d916af9b8d34de562c669adf3bab8d35ed3752e3fa70c79b8d390f3b03ccec7e4ecaf376f8beb791e0af3b26d2b22d5e0ae43a6c8b52cd58fe6c3791f5bd7f44d6755d37a5ab6bd8b1324d522463a953644d57354d64f52b1ab154352524b3f5bd672323ca7e69d5c579ab379de3c4def635b16459694c557a5ab68995b52c579f86ad458f2a34f31f6f58d670fe4dabcd303f63da63cd5c928af3f9de0c11196aae34e2aa8cee9e4ac494d6a58d537e778f1a64195e7e21d7b464971ac7b1be3f6b)))
(br 157
(br 55
(k 7 12 0x2d54b370b18da8692a234f0d388a4b5f0611e4975891e2958e29566df0a6478a556863ac5be87121262a691257b3562991252451b2d66e2d69e578b36faf40f6d3a7adeaf9229b91b5a8b12f48731dbec9)
(br 49 (k 6 11 0x3dabebb23c9b0df21d2e1be7b53936a514a9912e25c9b6f8df43adeaf88747ac4295be2790e50c8734d4e21d36c91625e96a5db54af) (br 43 (k 6 14 0x14663d3c8f17adf1be4dc5f51cdf23c37e6f5f4fc6f98ed320d4a4c89b9a6df16669d7c34dbf3f23d6217c7f21c51b369b8b6b323c9faec5990e47b7daa7b) (br 37 (k 6 13 0x17c6f97757c8d264a5518b6699fc6f9329e84cb7c8358b1c58aec4da3c9b9a61fcd3a78429a6b1324c72f5be87) (br 31 (k 7 16 0x222df5fd5f23d3f2044a4b9968b5c28853e892abeb5336a9a16b257e86a526456ab2aea1a3e881368611b47229b248c8fe4491a4a9325698a588b14d91e1367f17d3f598b5314b36f976d50cd3f98eaba8e47859972669fd571725891a9734e9e242b1162cd31dbe87) (br 67 (k 6 11 0x17663cdd4b34c58546928a6a1925aba8f5f17a589aa8f0ad25ad52e4a5136a1aa24f51951639a634d1f4f0cd14aa7a8f2d485620f29b1ac8d5697adf) (br 187 (k 6 13 0x2be199a67729c6fa22b588dad4d337c4ba6e35866a364932468b32eca36a8cd66d431a76f16d4a7f172528b11fcb32f5be669762f0a5519be6998e539765f) (br 175 (k 6 20 0x37c3245d2048d2f4a53f8f2b5334d320c5194ab31464b9a69b0852b49116a6fa5c5aa6c8d264bd3f91cbb18a4d9a6599dc6f962c70d629a3c888ad2d48f2cdaa5f) (k 6 17 0x6997adf5bd7f4dc8f2a2a19a62a28c84e9734dbe08558b7c5e37c8ed78dfbfade17b19538ee1aa66c64d337ca79f89734d1e23cbf47)))))))))
(k 6 17 0x12d3726d465d9331f1bc8f589a743324bd05faf91e1472b50e9f112b6a690a4592e48b548c8b1a197adf))))))))
(br 99
(br 103
(br 141 (k 7 12 0x12b2b4c94a51907f2cc93b187b2cc7f29cbe258a91264bd7e9eb9062d3e5686a4b1d23a51d3d95a42929514953d94c24b5aee25694a5d4ba39be53d478f85b5465f130ad28c6624c7f0f895a3b5f5dd4f2394fb994f42cdeaf) (br 133 (k 6 12 0x8faeeb7acead97316d4b97a5619252cbe1e2b6a5a45bf311be92c744a6bead810ead5563f3daba5709) (br 61 (k 6 11 0x53d4747d0f4bd7b4ac8f91f45d6e47dbe8891f92917ad911496570912b8fa2e928932562257e5eb915a95a5e92ab71d) (br 149 (k 6 13 0x57c57d5754849c253144ca555d8a87a3311111a3aaeb729eabc9452d0f548af16d6352d6e336af58d0f62abf2f) (br 173 (k 4 10 0x92a9e45dbeb3abeab96ea5a1e5b) (br 45 (k 3 5 0x11d15f97ae50f22313) (k 8 20 0x51c99d3c44dbe92c7d0f172a294f98cbca58872cda722652a9657a8e5eab91e21cb325c57a12a30afa8abe8523e4a11f53e2684abf6b6f90f22684b155f8892f37c2bc8f5498db311f54aae52d5792e5c7f22e87a5ec5ed91f43d170875694647cbc47d174be268ea12df18aafc479625e8ba3f314251ddd8af931a5cbc2a48d3165eafaa70f25f1711e519be9792fafc7f568c84ba1e44e96a965c8794f52e5f5125e8ed7ca7a5ec5467166b0df8fa1e978a91fe9e0a551cbcab89351c95110548ff133150957ed6df358ec226a2a3b4b6fa237b)))))))
(br 100
(br 151 (k 7 18 0x13144c912944ed3644c51a9492a9e98a1a9b43929524e20f69b3fdb48ea262265d53d4b5112b495695854954676222a5a7915445725463b5f13b4c536419114394ed315134e628e9728995c5da3623a8f9754f43c5c57c38d44d31d951928a52e546931315454a89913389bc2e95a10b653e913477224aa1a4556ab72d28a8b2b747d2b4b543662b192d54531529730b) (k 8 17 0x1254c416f7f3d926c78d28b91b85aa73705b8fab394309222928938d86f3b2ca58d166f5f22242e6eb3a360b742e122de8b37af9bc17c6f1fd575451b9d8a355d1146e2f4f095a1b1b55c2fc46be46caf89e37c469f4708e8f658d356e858476beb726e8ec5c9bc2e4a2c58942e371f09b1ce8eb5abe54d1d2c48e87d5566e9296351e627b1264b1524c94a588fe53926639d8de29eafcec8fd1d0e1525194a5a9a421d3753474b18b8849ec572c44ac756e28e8fcc616df1314961688a270f))
(br 91 (br 151 (k 7 13 0xb34545aa1a2b4754ad0d2d676514b5b1a94a494a4ac9daa5298aabc2573b5994ab916a90899a691f4f62b1d07d54a9232d2b28c9b529654a4a92e5418ac4c0ae4df1f51488b6caccba291d32e42474cb8a89122aa2ca5492a56a264a94a61b31) (br 111 (k 7 14 0x8d8f2912b43d95127b63154b51e52243cc48dac69894516686c6d229695aa50afa46768da3e2548d5dcb19bae24dc9b9d5311668e3384da350b5691b41c2445d368d89b9dc4c44c8adfd5f59e76a5931a3a3f1d) (k 8 19 0x2eccb4b96652a344894a7b14d8497229a6f9ddbc2b5554aedf0b26252866295594c61658abc8ea12989094449bbf89da7a96a669bd34cbb7862c4415284ac45742d1d3685a9b48615d0b2fd3444c84c769a8da22a557d1c9ea565355e514628be5351a58c253b276234a6ac6126f2be6f5f14dafa16989094c56f12b436d2a6d7e8f5714a32e124963a56d331773b475971578490b529258ea277f3f8adced1d1068891d65cc54923a88c648ec94a3ebc4767a92dfd1e1152c6125ccdd25afc5c0bb9e96362d0b95a5aa891b5868e99da612578a0a6f472ee262571b45e8a8e8aaabea3a8a32e6e57e6709212b1a82acabc5aa922df499693384c74a3c4e9a425252e51d59865a26a4d3452d96b9dac5da56a594b536d69bd5c58d7185a2e5da3b25988afad67b15d414c513109a6c762b1f))) (br 76 (k 7 16 0x975caa257a14579b457aa4978a723e2e14f31263478591d20d2637c37a9e479be87cc43791e6fd34f6cd07d69936a8a3234d191262b4c5379ba42cd31c455314ca4bd452217442d5a1bf3d4cd314bd298ea56879b487a145792e918a87d34c9708bc6d2e69a4443a172b18b0f5483f91e8c98a6f15a49a859aa5) (br 73 (k 7 13 0x46c98cad5b0ceb31727b25c590868d2ad8fa8536897b347d2e4f64ba0c988da0f71bad92e495671d23651e5e217096fa4a13734c9646cf6a08eb4742c629a657cbe561fc6f166850de57a8ca38971be361ed0b1be12df488a3c6d2f28c969895d52584b7e3aa5) (br 82 (br 133 (k 7 16 0x26e8fc2423aa395a95d7cd38fa2e9bb2c65a775713d5052da3a2e8fac64dccd5052d2e52947d0d56a3b1b12d5053123b4b8faae95884972ad4ae6f2514b9895e669964c51e544af5195b0f152a394b8e8af8df095686f52d1b488a3a97313361edf08ab0a96cee5254aa2a497229ab5436632f) (k 8 16 0xea8795b1137c96b2c25a4b55b1115b1b3d81a6ad1d4f71155ca7abf1ba38a9122a3a3a7b6fcecb18911de76a78a934d4f4ed1e4d88d19546538cd0ad469a7291a65908f699baa92e50e37ccb09b29e1e699ecae1525ca1cc64a4516535f25351314b7e244a6a26292462aa3791a66296466a5a5a92d334b524d24df2f109aa887549a66291b4bd754963a0c4610de4392446d2d34a14cd1648e9111ad1b32cde2586d23d3147ccd3d88d43c2484ae55a0de3294351234c516559237092a48da4a97cdc8db4d224c4cd18a69d2459223592a269aa497996b987a3317)) (k 7 13 0x2144687256a1d17232699bc28c952ec838b8a721451a34958583e90aa32b4954388710e53c2eb66d146468e610687a8cbb08345d0f5495a8f668cd4450e28c9521e3a29c955c9ec6f8c52a65e334731f4578b8a123e161465095acd4388f29c691f4a125e8c9a6878e972b3037a5673156124397297)))))))
(br 103
(br 87
(br 163
(br 140 (k 5 8 0x1430e31b13158aca515514263b4d121a2a263754d84a3aa1b5511) (br 98 (k 6 11 0x10944c97b58ee6b5ec418a3378d54452f23896c75134256e2c4d54bcac5b8a16a82384e8343c6751aac8e962a591d2c52f1b1aa6f9468b) (br 84 (k 6 12 0x126438db32d2e5599c89a368fab2a4a6284a427503aaac8b6aa1289a365b90a910a59672b36d0e57c8d9b69710add49ab498a5e88a870f) (k 7 20 0x25242a4284c7d0d059d735455f55653458fa7ab4890a3b1f4f4f2a488ec7d49b19554353d52529ac8ab36ccb565494a6621d4792b52920c8524551899454cc91485722571d2ceaaa9289b548dac612b7242a4a22949494a4cb8e9722d48da23692e69e32d11ac890aab1d2e56e56415a971bcab43e4248529bac744755990ade42d44e343))))
(br 91 (k 8 17 0x475563992642d6b4950629dfc4191c77143b5a7e52d3fc1a1650d3158cb9ccc1bd563b8a6398ab4bcfeee2ee85ad7434cf8e2174b5dcb1a173fdb8a5a7f1dd3c7c14c8e3bdbc4996ba596b998ab1cd6b36d839fd9c5347624d679f9254fd6b25849896ad1d52b4fe36475966dd7c8e88eaad1b9f88fc75874c6869989fa66a1aaece0e649c6ebedf2aa52e5646ccb2b490a1a55977a5cae8a20c5592731b18ab2b4cb46e26524792e4b0ca4a4a525cd2ca4a622c54b90cac21e5244972cb46e3b2f) (br 83 (k 6 10 0x159974f37d0f0a7b2d1b36e86710ada1a3620e7e958cb879212d495d3ca597c2c21d5a4bd9b958b187aa519) (br 75 (k 7 14 0x953c9734f23a56b0f1f43c908db46d2241a1e0792e63a2e4795694195d3ca8cfc4895a8eb0f1f43e867104999ccb4fe563561e126d54889fb6ca7a7e95a360ea399ae3e9356aa4a5931a7a1e2967e4951195916475778d956c5236489be46e7f19) (br 179 (k 7 15 0x12f43ca7a5e19a1f4315a22c33979967f21e979be19aa5190d587835b54df50d11a594b43c8550d114be5612648b5441b7d566d8891c4df47ca96599c35656354df559b66588b4acdb32d0e27087dac6ea272b32cdb5095619c9fd0d2f4452619c43d0c41b7d2f4acab4891c65854b2cce2accb8fa7e196872965e0c587a9e678895c446964451612a3e8fe45b55566d8711fc4861e6faa59677) (k 8 17 0x13316b6f9aa8dcfc48a3b2f1aa339568ec7c65c3c89a6624298a4a96d0c459973344d2b20e9e1be42d469119c85952ad23285c7456a3a48f5c28ebe4886642d1937f1cafb372b8f92b474859d43308ee1e96959968591c8ea57c71dc83978bbebd1f1de1e53cc3977a59063bcbc97c3f6e11c2ee85a448f7158c3f88e6dc7450e9e8f9bc8323e89c3f4e29685996ad2bf2b043bb9d4978a3a791d0a185a470e472163320f2e87))))))
(br 111
(br 132 (k 7 19 0xa3cf4e24fe926e9971f0bf9ba65cf5498fc2c8fc551105f1ce7b171479ec6c4767b1944c4767ea3a364f45592f7f32e3e89ca521039a5c64a32a70e6b755e7e16ead20d1d9ec942e8b72c4b3294fa62a7a23254b24b36e8a9314b12dc9fc2d5b3115f53d5a42d92a3a3b2d) (br 137 (k 7 16 0x45c7708d2a5195a94243cb52858a1a4c95686b1ece65897b27f1b52a5c1ac7b4ba1c64a322b552cb25a3d94b4fcd66595b4fe2e22b7761d2d43a8c54a32a7091afa7e1928eccd6316348cbd3f1929fa2eb1d6cf657c8ecfc49cbe36b7) (k 8 18 0x4a51111ba8af65bc7c9ea668da5aaca534315a64c348aa5a2dd6a12f0f325521125ed453f2a22a8f25c5559f8abd9916a392c62d65226a22ca44d44aa3c9165f67c4f4dda896a3762aa2d8c3392e324b54f4ad53a8f4f488b510ba8ac69f8ad3c91691398a94b4b54545151546506ad9ba913e833ac62a8f245a450f31131ba89fa37294f465cc5813e8a4cfc7946c558d5165a5a17a525e596535dd8855576f65dd4f2ac7b998ab1ed0b68c6b0d68b46f1b5148850d4f55af6a5a369ea3291a285ba8698d24a4b242175f4bd7f29ccba1a93298a94953c871f4b0a9b319683269e2c4b743d0ca7a6673436431d)))
(br 90 (br 92 (k 7 14 0xa725cb0a4a12295a350b4289212f47298ba0813da5ca529ce31b2372f12b20c81468772051606f5751d2249851c72499029143c834bb542ae2e46d435380fb1b4243f39a2693286c94bab44691b0b256a3456aa5194b82ad196491a40a5cfe42d06464a951c951528ca5d16cb) (br 132 (k 7 14 0xbdb12a957d0b28e51e66af89ec752d9fa3e5245dce2a494e37216244ad8f9cc5fd498f9494f62e5fab91f07d4f46e2f8e757476c2b70ad29ea3c767a51c9fc755f95a424f51327a56a271f94c6c51c5f5b8bfa92b7322a942e3e0b296a3eb71dd178991d53632d512e53a1625e3e2a5193262ecb052cfd6e4c46296ecbc7d2e5389fa63632fe8ca3e7317eae23e98ada2458a9729e9f25) (k 8 20 0x2e89242a9a96adc96c9429c86968f2ad0d6b792a15a7156c95495220f296adc9ec6cd50922c8f2ad49432c9594a628c9f45b8cb3ee2ca71b83892a3716e8da4a6aa44aa4a531464535175852f5ba36928936a95a91055a5e915bace87a2f8b258ac99291a784bcfa8ba3eb729d192f929325191aa92a44d2224c921e8fca51913d8da4a9139c7487a3e4f52da4a9a2fb4921f8932492e048fde45d52594dc63a2531dac9755352551682237458c91d5669e216c0a5b2546428e8b25c8f54a168cb2c4ba8c549252a85b42e7e4965ab798a9444a929484b5968da5c499dc39a9d5225d173f8a91fca3534d546ef623aa4a633f0fa52cbd1f11b214fa3994a28d1d6e2369287f65a5c1f52e25d1a3fa8c9f941978978f91fa4adebe4c4a3495294bca4c6d8a122a0a7b1b236929ab3f45e3313))) (br 75 (k 8 16 0x16e5395a1bc735658a910b72c4e6a51b66593f4ad5757d1f45eeecf88fa6673c5c243f8a52455a469091549110946a958a295431a5634f10921515528cb3e86490709454e611b52b148d956b748c4c3f91a58849cad5b52cdb16d6e87058a8d3131453d5364b2c8f2dd4a192ad354b123464a447d29425aad6494a4887d629634f0e26e94e6589fcc51b49592589cc5b96287848468fa6e99c05b1fec67b1cc6321d6e1a48d03c3721d2688ab41ec87568aa4a8fa3551a9122232d4b0f5c898b2495a966d95652adc649755468e95b2c51e5694a5b1b10d64a572524a96a82a2a7a46cb4d8d755168e4b5258bc4456a5a544674fd2d92c3e26a9) (br 72 (k 8 17 0x5d1d4c6a5a2b4d5a28ad3569e8d1aa2eb744b5aa97a4aab09329c8b23e3692839a36b592da6a4a8d3256e2dd562ac1dd1ab7315ab091665391e6292f25e92accc5568468cc3da564723e9fa4a9796ca1324ab5bcc42ad1e2356ea518a64a361b77357c9fd2d6e538b716cc955c4ca390e2256e1472b48bc68791e943494ab510ad2dea2850bd314aa1e95a42c845ba334516e45c5453e4b2d988bd2950b2b41c592569671751ca70a559a344c51f23e7323f8b21ea2ae9298aa5a45e42b72a225f514b5215b94f67e2ec514da8a4b198e88f85f2947321eaeb723e908b729e5647e531b14e4fd6f2515a5bb56122b4ab2f457e7e27e7b19c839786f1cc85a3adc3db362daf6adc5c5b95a8729e26a3) (br 69 (k 6 10 0x11528e5390f091f4a3a94146c9aba9eb38aba390e14b2d28e32e1e8d1f4dd5c91f4fd5f2bf2b2aeab51e12a9) (br 66 (k 7 10 0x1bc5d4721cb70b332c936491a5baa4648a751c7f2355a1d4468a15b996ad24ac913f51e9651ebf2b54c2456abe3f89fcacc95b91729c7f24c52cceaf9921f55a95add531304394f4b6bd5f9585390ea39b68d5681656e49a345d3aa1eb9) (k 8 18 0x29e95a2687226474ad43c548acc445c872de2aa523a9584fd6e65a0d4a508a5051a3a0c92c7562294a11e481648628e285c5c45d061bddc8d23e4708f6286746d1c858fea391a8729d5b092ee6aa9a97a8e5b8449cc8784c8464a1e538c4aa6ad354b723c569baa31fc47996a10b719c77399628d2261223451895a34ad5bc4cfa2571f51c15aa3649aa47d6f1343d0e15a3a98a2c51b092244691e7d22289a1e87988b751c871d465b2421d4628d970f5286a9969ea345d1f4234ce39d1c2cd1a2268d5b94a4a8b751d264394f2b1132cd1a3e9ba8894a4a90e53c3c23e9f96cf63f887539414c5214243a8e23d8feaf9943fa35264aab572a9))))))))
(br 111
(br 91
(br 142
(k 8 19 0x13f29651e66b1cc54d252a50a192d1b9f94952a9b5d1124b94a1338fa8e2948997ddc9d892d74251ab4252897de8a18dc92b4d894ef1a5ad5f4ee673f31a166b2449928cd34d2a7a4f54a5e8fa56cc6a29129250d338f88baad1b15e8ddad3b9f8735ec89434b55284cd448faab2922519524a7598a1a1a64ab29127719a6d1499a7e5956d29cc8adabdd4686a0ac2aa94368d614fd17a49434cd614be6250459d267a4cd2f8fc542da53d0e52a88f264ab21fca1ade6994ab5516924fe2614ec95654998cb4a694e57e7a2db4394a5aa5a8e28a53adb29073755654895f51965a2cf67e27ea2cf6aa51d5f4f52da494352ca58912bf1a51a8b3f156a58f669ca63e534b328b3f27ea68ba6292b3d8c93b2cc9d9473f92c249da6632ebfa5cb3a39152ce5e25ea5a0ca75266228f312ce1b21)
(br 137 (k 8 14 0x2be47d3d9bc6c8bd6c3e98a8aa8a84a6cb5d2c2d65e8f93747ef62632f47ed69fb16ad8a8a82a6cbd1f56e3613f41937775ae976315fadb16bdad6246969ddfc99a6e97a7e4b4bd21c7d0ae760bd21c7dafced3f45eb64bd4d47c5e9314fcfb3b13b4febe8bd6c96a585a9f5090fa5ea1a918d8ad83a1e9ecd52c43d8b54492e7d1654bd0a4b8d51f5315acb50d4db24354b15dd2f4d86118b8d5fe76252d5504b14be36ad) (br 132 (br 86 (k 6 9 0x1533f23f15322bf86a26ce6972cc0f27359892a4441a154a1cd2e8d12d5291f4f662245579f9578ac2c0e6b3428f221d4b26d2eb1) (br 100 (k 6 15 0x731453eada9292596cfc92da412a589ab19445179ba4296a868fa4b4d07b3566e8fa5296c5426d0a968fb31) (br 65 (k 5 11 0x46d192169f8af31217250aac6cab5cd7f52d63bb84b234d58b8bdd34974c68f37) (br 72 (k 8 20 0x1b47d2345d11cd527b91594a492ca5a6e2b99c4953f516ba5aedaa6a62595379ed8c3e91a4569a9e93d2db294c49ecdec7d30fa47d3f8593dc494d46969455abc515f5567ab6edc355655b54d368fa4fd695351ba926e8ca3e90a4a98e6ca691f4dd1a6267b8d28a9ea7657e5252e6e297374ed294f4c88ba0915f92e3c46a96ab7f27aa19179ba764de3290a625953140977356534728aa487d2366e4de522ad1b57d0b92a6371) (k 7 15 0x2d2c694e6d0b39ba634529a98c842366e4852a5348d9294e29d6d24337a396d4976e5347d22347d488aa333747cb4c94a6cc7361cc895943d1753d12e5795347c691f4ed4345d114653748429ce623512b2d56fe4c525b8846dec895944c6da9bd1ec675052953554f47d314d5234ea59))))) (br 152 (k 8 15 0x4c942858c93da14c51634b45d4192d535921e55ab52e23698aaaa8c1a685368ba544d3a6a1a5a8519328a8da83224a15e886cbd4142c311e55a910ea3258a3395a418ad2163d99cb534c569e5227307b41a6e2688552c4a6ca85aef5b16a8a9924d22e1ce428a8da4ba0cb097a4c95aa6cdd227d0bd1d43cab5228705e8fb694b53d446c64448fa468e51515aa8b524455454ea4552d56a94488919b89ba449aa4a4a13537494ea27e9bd052f26c58e5e5268f0b4194b62d7b5ad3b32b0b4f55aaf) (k 8 12 0x4a5411529ea9286a0ca4932ac88dc7d1594a8286a4486ab48ca223ca42aa9152d54a5b52d5147d294a95695b4554d22b43555494652564921454648d542e8f1b14527b158dd8c51d2f62d5f8dd4492cfc3e91a9ea4a9f9549ba6697a2e4f62a92a95233b21a4651bb1afe21a9723286d34a54fe8e52495aa89ea1b475c5553a9371f450aab19435064a541264a956852ad2a6a5e9fafe912423550b48d1c1e62a90a1692ab676af)))))
(br 85
(br 87 (k 7 17 0x109374cd0dd2959a658975a8cb4fc90ab2dd4c50911198a7e1f4812fb34bd33d1c4a5193682610b7e6aa129e85e5fd3d3a8dd454ce109529628c9a64b19d0e20499294b54bc7417a47a3aee2a50e9ba0c97a1669a3234d19b39514850b464d5a3a6e2944da3297233375aa1291) (br 132 (k 8 18 0x474dd2b498a6e4851949537c89744c51f494bba70a798a528fa4a5dd634ec9b9b85729c0a4dc377b27688a8a9690b29e624ed0b5464a51e6f4f02e92936a44e2244ca539363a8913e902508831f43fa1c9b5691c0e2228eb256e9024952b65025ca738a347d4891250917529aa24481284ce235252963a51d373223cc5d5ab30ea8e93b4b5294c44394f251373756b3429e9b5dc87339312593f25ca38e83691ecd22ca312637a5d5a10e952b49b1f59244ac4a9aeeab894ddda761c56d5e3e55e164c51d4852d243578b83f92e54aa2a1d4e6ecb) (br 102 (br 67 (k 5 8 0x29434d199894abd2a49487f3c8794da16ad094a6c7156a1e1d4ad6e833a9ea4d1cf6b1) (br 83 (k 6 10 0x464ac8f24dd32a4d3c1be2c2648d2f8831bddc5696a9693f3768eac9262654a9b2aa8a86d62e3a4889356ced11) (k 8 17 0x13bb1aaa912666ea0c8ac3c25a76a793b53cae5ed6d5554f52485aa24dcc499a7f1908e2729ea49368c8dcbf4706d07d71b491a88d9c4c942499225183e4ec9b1332d9465f1382f96c4312217178cb5257f465252928c97c6e1d4ad1a691238931d4912349e16691294a32848d24cae27f43544a9123194790f2440dd98a65a63cab4ff170ad3f89e0f29b10f20d19544aa969fc6e4ed1151c8e21e7f2b859aa4c8906aba9f514643cdecbf372a69f9494465e03ed61ba445669b1664da966592c469324db665f2629f949598f66e8beb7d8c97a5b4fa38a9a7f8b125a1aa69fecc5f15398a4a5167e97ddc26446a4c692f6cac88622e9912faf7638b8888c246a6ca3a964b17cb1e0c26e62a6a7f5328b2f131a3902acddca3d3e6e67))) (br 142 (k 8 15 0x2cd31575290958ca869713ba1959a7a63212632d253151214552e324b33f81853dac9928cc5c64926a70de96a5d6a9b064b754d4c6424c4f2252d50f2bd4f41e49b64996ad2562a87053a7a599fc989969ea5ca38a864c5d670c2c0a5aa725d6aa5092d66a294a628c9191e4a54c702aea428a8538a52550ed293f535ab512a35d48499a4294a63156495a4f54727b455752113694c5566514d31e5214556a91) (k 8 14 0x22aad29a968fa568a96eb2448a8e45d4725d5ab30dd6495ab10fe4b92219256c5ca6a5b3715a87a9c971a62aa456a0909746d22c756495a916e9215859d0d4ad4957a12ead20cdd29a4c95a418c92f5ba913e8ad0834957a3a95a9143cc41fc8b25e2a15c971d494a22868cb98b24b35494517b2250da2b24ad2cd22193495054d10f69a7e96cc56a45c86a62c92b415a911b68a96af454a2acb14798a6e4c62e4bad6c654499a2294d1441cb44cd29a2a46b25054944454aa25aa2a96cc69e22a50d2f8ba1692b254722e8aa4a910c92cd453692e48ab676a5)))))
(br 106 (k 7 11 0x871195e9625ac7455d372b6763165e4fe2f131ba4990e4689321d5a2b5630926e2bf3715d264b82d52e93a38569625aa5e760dd44c838aa32bd4391585abc45d2f24e3a45d1d2b426e8e938481d68eafa3a934ed5eb3) (br 100 (br 101 (k 6 9 0x51a94a70ee37a8e53a6c4563a89a1d0923213144d6a6f4d8d34385495c874bc5c14f314d8a9262a353ca752a130b) (k 8 20 0x153092444ed1b8ba9487093568ad58885d5c2a44f1fc4b1be773710b2bd1c24c6f9dc5d4a16aa514b1751e3a0ee8ba94629ce26126858798baf49da168baa5224ec8b1ec369065090a56aa4aba2e7f4650ea3126548a55891b22c6b568568f67322a2d84ed4762a1a8f9c49520cf6a51529115c6f51816e763da8d0e28c6b56cbd96d1b8b96a97097224a5112b18b85f1cc891fc671dd264ed2f2143ba5eb5294f6295151e4854382c4b59d9ec5ac5c8bc2c8b92c424852a55a449628751a6c4894a8489fe3c5721c8dd1d6b498352ae9fe3d470fca1136529ec49736a5a8e69a1e762d49129445952899369da1c571527b97849ad4752b4952949115256c2616a7)) (br 88 (br 135 (k 6 13 0x1bd36cb28cb329c51d46479475392e870b52a54a1313daa631a6c8728cb3668989ed530f619acc97b19492663b171362d63abbac64869e28ea7b2cd329d9b0b) (k 8 20 0xc52225a662aeaa2bd86ecc64224c87a2abc44517466d24c51b4def64de8a26f4f4c642cd2529892e4fd3125c875796642d4f094cc22e3d10e4b518ce5254146529a2a665244ba631912d6a264a2924a498581368b53c8a296b491e52996975494a69677b514a3a8e122cd31262994252916698a2f4928e49a12a4d3e431d2bac0a8a84a42286a7a7a98a668f9968718c659bc6998aa1cbc0f6272954e65c2c5999717a38243434ce8e8718c6f42c51d6717c6859997172bd0bbf894a3284d1ee216a9b23c97216af22e3dacec675147238ce06a2ca9c8f0e66708d34d2129ce6974989b0676990a9328c4d88552a5c8f18e2e28c8f29cdd296161944b546a885b1bca14d88731146458da42a94334f2dd25d0ead)) (br 76 (k 7 15 0x1a63ab348513745d9aad244a90a95191e4b936c51224294745d0f54acc5783786f2a91643a8cad23c34d2643a16af126b3488af2ccf234c5543cad4ec9896656a451311921d0b48abc28ccb438a332e2e53c762a2bc8ac764211da89169fa8c8f24c87a9cd32bd9abd) (br 73 (k 7 14 0xd3122418a38b8ad9b8ee07b51c252ec526c3a936a921238a9c59c36a9d3728d9aaf22e24b1d5394657ad4244ae3b8ad4762e2354eb3020c6f33d1c41a1c41cdd5e22e8eb4d4a34d5a5091721c4662f1d2b54612f9ba2ea391a91474ad5988324b1d2b54ebd) (k 8 18 0x699668d9974719c2bca326cb39b89b3ba94599965393734ccb19ca75e91d23cd326c9729cbd9d9ec8e99a899a66585996a5498a7b20c51a3c1bd6656a6c1ccb54d8f641b4c4756a5e946cb25c43d8a5a9664191e6992e6595c6998d4b170a76692226244d1d5e0de47aaea31fc43d467722c6595a9b34c489062468eaf10f5a95a5e8f6a752c2c244b5518ee4b8976594e54848c5d0f1171de3a6f5995a14ecd15a69a45135ea34849462170952596119989198a9595a5196e94aa31132955a41a9cd35e8d3216459d4832b49112f358ad9d931454a585916bd5795287))))))))
(br 135
(br 75 (k 7 19 0x2a5112bca535488852a22575fc44caf5729d670b9a795e2a4c589e9c2bcbb44ece6f21ed659d5754c87cd8af26d31c78889aaa9317062a4d50af54b2eee152cb35496abaa2a4311a3aac28d4a1aaa95c9154852d8e9252b4cb3556a23a5ca1c31a6d771715f5a94a57896a9f13548b521cbb2bd134764a0b598b2d132eeae6a8af2ee22db) (br 83 (k 8 15 0x146549ec51a2cbb17669a97111a6a98a890713b586e96353294459065ddad0e324a51989b136872b8af26c8b44ccd2d46eac4a53188744c66a6c99544a913689aa2b1294f72f0b54daa25c88734c9b474b95889b244b9648d32d49152c5ccd8f63351d928579bc815894a1365ca8d92172c9294b13355a53cd3334c9b0aae2d4a9162acb3469a949886352abd96102454cd2d57a2d54a64cc65f0b04da16264bf312236915a5e97250c54a511e33acc3c8b1284a5a494342cd3295329fa526d6691611566ab52250d151314d88d52b2c2fa3d6a21c2f9ec9944d76ab) (br 87 (k 8 14 0x1465697b6b2ed4b354255963390a519375e845af50e26d51484bd2a5324dd2b25645a1d4a26ea3d14b944dab2f12f9fb5e32cd5bb865a224c947311771dce2a54fe8e28a8989928cbd98cbd479b92550c23ca33698a5ecc4264d532ece9bc54ce24a97a8e8f28cd543aac4c68e9b852a1d3792ac24795a1564cd1d3711f4f68e9ba95156582f4aba390e5466f311314f68f63979ab0b22aa89524c8a8cc502529aa21d3f0a398a3f3792896a2b371dca957e22db) (k 7 14 0x16b1742c51c6f5a9a648aac8d21c9916a5dac4db14542a2a314b132d524592242c8bcbd255a8ab51d0b21da6a5050d5f43ac6b10a343a965e55cabdac7728697aa6870cb17c83989669fd1d56262cb2426585f32e6292aac9914665a944464a98af62e1772532db6cd1495662e4bccba389b5d82cd62528cb495574357d9a1969795a6ad1c494cba4925ac9ab175a897d1da71d))))
(br 139
(br 91
(br 93 (k 7 13 0x37a44b491a244ada4a4b2b6378ed8c4fc8acbc97a7e8cc75233b0f20bc7f429195a91f1b47f5481ee7ecf86e4b9bc1de7e9793c3d9254b9fd23131374c437b18a69128adfd312636f4fe7612e3d9fca6c7d314fe270925ebd9122835156c3c992a4c552d25eb7c863a0ce4baaf1f29a98cbe260f6bac7c8f29a98dbe128713760c4b9073b0fe7e2373735e9f9bc98a2a2f978774dc4b18e3e4949732d1e9b) (br 105 (k 7 12 0x58d3b46d2517f65d139d913c7a361156163b3b496867f13b26363529154c572262911e4b58e96755d6b4eccb89cbc4754a50c85cc5222a52d4557289cfc84af665a375f09644cbebdb164c5254be1623aa19ed971f) (br 84 (k 7 16 0x55c3da82234ad2164aa1cfc8f31ea0cbd1f063e6e8ca7aaf9fc96a3cc5ac71fa68afcdd1f4b53d8a87b42c56922c79968f47e6226f631aa5f1cd1b4ee7f0922a8492550e7e1788520c4bab4fe2345d58c7d4b4ad8f93147e5eb912e2c47d164466c68f418b122475a393b42d414bc30a3522a507b36cab8f9313551f9f833aaccb978508fa9111f3dab4ff13) (br 75 (k 6 12 0x13b44d3733e4da26c9913af97c5fe8a9bb26af9bc41a6e649fcb5c7c8c93d8494a1ab094648948909312a0a44b2425594c6e223c7f4188ca12372129fcec84e251b293218e9091655a23f1d2c592b5) (k 8 17 0x1135bc9094521cb948509aaa0c5858947c892e5494c62a4fd5f1568aabf1f84a431d17a898bd254855ec894d8bd39844b5497af50ec913f8ca2a1158ea8e64937b19cc44a62535154c51e9fcec8a9129892c5527a8ca929ba625f8489fc64c92fe8f9cc64c26264fc37a5e8322a2fb24515133c9928d8d542c8d84ab44552f4c51f1b88fd3447d0d254bd1b9f86aa4b3f22b5f4bc9f1d4d90b5042f91e496c6834bca493d84a3292c754ab51661312fe7c2da6c92ced139fade078a547444cc462c4e5e57e3e2122a8ce6112a2fa9cde27b0946450c8ea8f3d849458ca833f0f689e4c84e1484a276923a89d6c70d5b1ed41ab9094b69aa1a5f3125e8f91e1e875268fa5ea244dd3d84a76a0a423256f47d2f98c54226929891d84a3242c8d4bd0a92a956a91)))))
(br 71 (k 6 12 0x468e24ed3f1cc87a19528cb34559b7091569107f8e90656922a50ab518a35896665851a948d2b4d52c56a11984cec9126d7697) (br 67 (k 7 13 0xa32149134ca914642922698d3b79bc558cd4dca3a79a67f15a6490a41922474c934cab5d91d2c4c9519532f166588589669b235434654616255966a33782ad9259a8cfe324ad2ccb15487f5d83f91aab16c7b26c205aa55ab249592bb2a63e97) (br 63 (k 7 14 0x66922599725aa948d1ec6693726d76bd19a5a976cdb6c143be92250ed652b34c92f55a5d89b20c8d5a8bb88aac84ab28c9322b4835c94e5a95215a2ed471d54c4d9322d9765718c46e3a518ae598b69364851ad4bb6d85a8f65daaead4449295a64976a3558ab28c9d936bb15691156232b56d98a409665dc74648bb20e2254ae5aa97) (br 75 (k 8 16 0x932ccdb18cd309b65a36afa8662943122c5083529aa648be6da6c17d36a191a3f5184da8c6dc6c67156cb54896a431b3252532c32d565f69d3c58e86629090a536d364698aad073589566713662b24915188ea2692a8c5ab2cb3af85687e3390a2b4913d8b12ce3632485224a72048d264a565d3da64f52544d766f26696a6e1ccad073568f7314dc2b957331366da6685a193215ab554462a92afcb64a2c46dcdd254ee364dd2d4ec8c9771d0f6b96acfc56926528ad559322e4a54764a1a71d0a56991a5a952ad264bb0a934e264d89e262a3a5a59644bebba3a1987e34cb52ecdec9658b3172a30b34daec64aa5ab1f) (k 7 16 0x52a351934c7304c9666f24ce62368889f4724b1d0f2ad668ad34d0a4896f13d6a1cc64a6d6f244369128a93c13d368999a5c8fd4654d3c324b35496a559a616a59aa655b4cde5f069cc5559294207b5693251a6c73a193723b254ee373f1463690a5a95226cab5d85aa6e3a89856976ab23a88ac59a264c928c85488912d54b2f))))))
(br 143
(br 75
(br 91 (br 181 (k 7 14 0x8955a3628cf62b54b1467b399970907b52cab46c8932e136324a65cc41227b52d1b568c951c4c8aa5b1d06597c489ce122454a246268ead431977504d5112bd8da4c96b1d558e6474ad1d5964256344e36af03eaea56a1c6a97e125788ad5484e263abb) (br 175 (k 7 13 0x62d6351e9a1a65dd8c871638bb48c8b55895962a46d8b32d2bbbc2448a562c5415d926536c6acabcc593657966bbac6acae4ab9632ee58b24ad8db16a587b28d362b4c96586f1ed77130bba19152cec265a9a929774556b1d) (br 193 (k 5 10 0x14d5753f29b2b065c6d9b2ad4b69896c6d2b25b9132f2e2e5318c9574c6f747) (br 199 (k 5 10 0x17d777711d5d946871092e636a59967326c4d98c84972528a32ed0e4daac93) (br 205 (k 6 10 0x5149ba570944d1d614b313da6cc498869c25134c69a4c5254cd4d46889e352556a1a16b2b4ce3b77) (k 8 20 0x5edab46d2b12ab5256a31229ba2643aecbdb565da36d323ccbaaebfa56bda864ad7bd18cb2aea6cad8b4cca31528718b67c872f8de2335658d4795b16376438ec23a1b4699abc5a9669b31713bbaac535a395a26a1a66c5b5650d334ac528e64da266f3df5ca18cb44cabded8b267abbb898a277b2ecbdb271b6ac89a626f23cf7bf0875d89bddc87519636992b52d8b1092e513bb9964395e929aba31765aa26a195f331575ed8b50eefbf558cca1af61bc5f21c19abc9b44eee294bbc74b9266bdc4c8726cf7cb2f6a192b6ac98a26ad2275d43499a8e69c748eabab9bb98c95a363da4cd1a8695a36476f646cbb16cb328c294b92f8bb438b95793689aac1992a54b56bf972519764fda67b26ebfb562b55d5c98eefb3)))))) (k 5 9 0xcb0d5a3862b563645962930439263799c3790e4985daa51d25478a39d52b19d96ab))
(br 71 (k 8 15 0x36c33086ab0cb23a5e1964743a1616aa52ccddaf8ddb990b131a8a172f1ba5284f431bad5558a51965d8ce3baada7472bea992f4fcd5558ee32c7746db6156a9464ad32d0f670a55690e0da3e8fe508e61c5252545f5ac252213d4b52b85a8f09699150bf3f5d8a3c24bb4d9474acbb2570b354b111215665cbcb15292f57e2a9fd14a6a7f6314b595794d4fd15109a69435ad259f93357cd34be2aaf29a8aaeca396734d47a696b4be2ab58e8b8ac6aa8ea5da3b250ea5db2e62b7) (br 67 (k 8 17 0x8495f8ac74a49732b10a368e28697ac90a3992389ec8955d2b4561225eb99887f8987552aa4239463385b14a5ca2684b3eaba8cbe1b88d2acc9434fe37a442452da683dd361257d574262a4563a55d6b4bd4926e97aaea0c944db2e62bb2325b8ad1ac7d32c4a9223b919424ca55d34da36c4c8bb32cf2b71323ccbc5c8de2710c6da5e5b9446da5e2556e65284508955ba5e51996ab8a9250ab5b8a237a547d3349928d121d451a4a3a95a489bc56cdc358ad658cc28c994563a9590b569443a922a109792d474ac1c4962f1d4775b88cc74b71d596ab5297754d3751c28ccb559b658d51a394547551979c432ca32ae866aa4b7b0e2552875f0cb559b6b39fc2edaa4c95aa9067245462ed97196e92525685976d515a92a9566af) (br 91 (br 93 (k 7 15 0x97a832508d549152a53264941ac99b63d4736e629487f57c3fcdc2f11cab28c6988e7727eaf8fe6f48c4c5a9968a8b5a8692cfd31455231d0d5899964a8370fe37a267b1aa2e8de8948849489558de3ba443547ac7a5448a8cbf0907f9b88e28463af8631dda61aa7755836d6b9fa2a98a448523ab2a825895689131979628ea64deaf2be9b93766d4757c964c4c69b) (br 105 (k 7 15 0x91534afc553f122568af11aa09fc73958af2ac7b2568ea511296a422656652a2ab9147528a1a96ee2aeafaab3d5154351d77a69668ac24526ee0bab997ac2a68a56590b92cc42565aa2a9fddd47a1a165dc5ad1e9a929152d65f1d1630f6578e74757d572afbb6596319f56c59574fc3d8ef473263655d1bbd84b2ae9713) (br 90 (k 7 16 0x912b4244371545f1cc9b3d83d9aaad4acc93681c8ea6a87a3ea45121ab5f36d775962b090c94fc96a26135925642484942372bd22a51579b8ad3259613657ab4c992cc41cc9b252af5687f2b4811366da9637489931327e9894a0ff4d25f154c4bba4aa3cfc6e4542b49157a134d29ab5a4b3fd18a1a4b3f232a0d34a1992a0a5f154c6df1d) (br 84 (k 7 12 0x12f11a5699255c94519124695a0fe4b62c6497c374883a922958b356a3465a84e7090431fcab0dd222b54739c4c3e8db2553d1669151c98a7b2b468914ae5a127314555ab9079498ee224e6508a12547d55abc558ab489092d8a24683daae56a5) (k 8 15 0x255362f8e7092e5130ab52d5f8a8508de2d956af9ecafc56131d1315ca3a26e26254c51b612c92625dd724252d528e72b14542a428481cc25153a8988d584aac4766ca3d2c296135f959152148aa84794255a1e498a92308f25cc549f8ab1e4a18a915ccc263aaf1138aa623696652864c2464cc52f4748db166d956a5d149be4c4fd094b55639cac296ae96adf5f2f82d97d2b07b2faac1e26e2dab2959774dd47a2a633f44c9b8b6a2e7c0722a98a263699c98a8b6f37824c4aaaca184a5a2cb7751d0da283faac873f02e8923e9bca14d9265597a89089a2a12264b929b098ec54bba526dcc438942104493791d15cc6298ee51a955e91))))) (k 8 19 0x37cbc04f6b4bdaa65aac65a36db29a9f8659730b989ba198b3375aa5e9312f4dd3192f46cd51aab14982270e4707c335cd5f6d92f32c6eb553f19731225562f50b32c6eb5432c8edb1baa199644aac4e5292f18cdd0ce42a4c3765ebd0472d52697b5498b6ca51bd1c65aa646db628a42d472f25e8536c2ad739f8a96e966d523a2a5453a8ce6db2c24d0b69abe6dc6e8e571564882952345335139790bbf88d9972f2aec646ca3354cb01e8e24ca50a9a2a62db42d5a36cab5d8aa976db51c534b34c68ea9a4d0b17628d5685cbcce2cc859d563216559b6912bcdc6a9464c8a3529622c65e23a990ce9ba8d5677)))))
(br 151
(br 83 (k 7 14 0x7645977430de7f0893796a9b10656c2c32cde498832b616a52a48588f418a1a164d9066f2a4873a89b34e3ab11462248d2b4b52a2a2a2a448ea4355a5acc5222a4436364b57624d56918985dc5498a2a448ea4aa448526289a3a8dad53624485454ad11a3f8ba44aa4a35c9454b515089a4ad54ab7) (br 71 (k 8 17 0x52c8334c4c63a8888917e42ab0a53752144556570a55598c5d848aaca117ad314c6320c4b2ec8647515c9966872630b156859dc222dd2953f55883121445baab338ee1a6958962a4992c5764364cb343d9c4295251489435224ed495a8a2a2492a173f29642962a52569ec549ea8692d8d5e1228aa8e56abcbb29536112a91fd0d24ab524aa4a4494a86af24a659769b98857a7a98c547914b59c43579fc265564193626d76911298aa5ad31454b4b0c553194a423c92d53531a4ad63ab7) (br 91 (br 142 (k 8 17 0x3d96659d254f69a2654a515135114da8b0b6128650d3d34e8a52b0a59ca4deb63312564ca9232499524cb2e66259c842974344d3d5868a1424c8f25cabd31909434f666322b28ee89a624c512af1e4992e4c9489434ad3d584c8c85312a289a628928689a63655185c8fa89a7a9524ca569c541774394aceb0a424fd4d2ce932d092d74aed25752872d60492a93719f862a4b5da694344d4b8aac25243c99315908c95e5216054945662b5) (br 137 (k 8 14 0x276af34c4c4fabb1924a4992e55e1f4a14c50d4881ed9686a15761233129498d353f69d1415f45989e45d992b194a59e9a9fcb41291e53b3e98abba88bba092955d779885d99351505315187d4c5a7150be2a3314554d10651a953f428a310f464953b4fd495342f94a56d4515bb850a1a8529a96aa25910cfe12665a155e21a99abd62a91472db63b4985c4952276a294b695dca28c52f6c664aff15948450bc46a7b633259b15ec0aea69d1d4d988af29692b5) (br 152 (k 7 16 0x294b91635d8a5965a6afa5e95a86ddd43579732102cb1f650da3e97a89436429119608d5ea9a895964295a522d264db44d32e1b45037aee4224a9dd94894895e24a44a449b8594a244ad4954594d44a185ee8d434dd6db289b294bd6589121c9b1f4a512264976bd448cb9ec54b4a428a96351c8ae6cb1925dba7f4324d364dc9b3e925528a195b795a525525291255eb5) (k 8 15 0x1579ba8686b244f62a86a7ebb1414f62aa6a7edba92cdad48a886d557151c3fcad5228a44aa50d48844a1b5551d2b518a1a4b632522a6772b51d495aa94a6a2a9f94a2d52127b159589ba869ea831526e9ed46aa5352b29aa1a5a9ed4438a7b295249ec44aa97a56a9aa4c8490c368a2a444a8b6964d8512986a4a85cfc90a934d28abfaaab88a2ca54b4456195a7b15b692d494659212d44c953459b9455851195a7b152d2a296aa514349642a8a8b4d4fec6af10a4b53d256569133b54945225154888a91345518aa8355851195a7b154fd5eb9)))) (br 155 (k 7 14 0x37494a639f14f8a9ba98c84a8a8298a8e88d14b509137546334bb2453220d96ab1212d6f24ca9294972485115268a899496ea9ad5085d1d712ee621d52b6eac441a22569964acad518a950e8a50d6aa5) (k 8 18 0x4a489146b12225195a9312137aa2549435ea64a598a54aa21be86d52944c8836593f375aa08ec50e34351890a65111bad528c6eab11ba7ac629265c84ad98c2c4d9625193266c5884e4da362fb4c699bc588de259378752d262a26f6a8dd17cd54948a8be98c44a3559318599c124c53a8bb58932529470528c777a193662c74436ee8319688d9cbb559312453b859dc12ccb10cb964cb3a1a16548cb2ada65147520c6aa4452ab488dc4a1abe69c76ee1a71dd383334cab1562acba2b51d52859946cd4550234e2377cb8ab544d332c2ce430ba391542cb332c38966448a1b74791fd0b5694734e3a41af46a996ab1122a50634e3a3aac48e23a4897743132a942cee2877320d5f15241cec1b037e1e86afcac23ae64ad8b37a2c54906bb2765db4c4194d545aaab286294bb48495698fe455aa55b2ece87)))))
(br 87 (k 8 16 0x1433153112b84ac616a52db68a3154d294b54fe626d1194c52ba69749593f4c576489194c69a7d236a6a4b5d12546d22959315daf450d119885daaa56d0d118aa7e2f3454c69a4c4230889f4c55d95c676514528d338a8212b4455a8a290d5290d046584b46d411950626347338a2d353f9593f4c576b10b93e8b95155aae909213254669a2ed2b15a5c9227d1774328484b162a424b2d148dd7cdb9fb54544992a5254652d4ae9a449554ae2a9f9722953fac8a8a9aad22b5551e630b) (br 84 (k 7 16 0x974b51514d2cc36ddcf66a94d0e644acd1b092125ca83311223a906a52ef131152ab4d8497298c2c0fa56ddd9f58c8714b89234d52369597e120d58a8adbbc26761fc8aa86264247f5f28a2be7317d6384a625dd3117e2610b39abf09515312947f3f) (k 8 16 0x27f094844550955ebe516de5de7f2b27eb799c2f5314fd728990955d3f4d858d7d0ec9109af8cf4703e9ecd542c234e664a8eafd36122ef5f67d632be6dc4e7e4253f2f9139892b51d4a13d5719241a373f4dad414a6f5bd57af8cfc25454c4849365ca637744e7e454a51639894b6f0fead91252d7c18b77848c589a633f2625f5aa442d62632d1b849722b46aa7a46c24a519241a8cfe9881665fbbb3eb1937092e4518b3ac28dcac9bafc4d3136e7e9714d2775f2636f089bb8f62469ab7a625f848263772fac7099f8afc5411b4acfb5f4ecff4d29a5e5091bc918a97c959b6bb8bf3f4c626115afc25134384f25d572ee98cfd36bb)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, true), (108, false), (104, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 0 := hmem (105, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3.main
