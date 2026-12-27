import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H3` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3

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
    ClosedState 114 238 (0x8200030000000000000000000000000000, 0x1f07c0000000000000000000000000000) ∧
    ClosedState 114 238 (0x80200030000000000000000000000000000, 0x81f07c0000000000000000000000000000) ∧
    ClosedState 114 238 (0xa00030000000000000000000000000000, 0x8881f07c0000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 136
(br 149
(br 133 (k 7 18 0x13968ac25654f98a74609f48d1a298df58d29f5d18e60d344857260b7460ab4344dd4c62aa6af450d3753e2aa4915a6acac50a7cc5578aa3294a6e31aaecc537a6b34ae89cd54a968a9e9b9bad514315aada6eacb35215394353539ae94356d594e5a32d) (br 151 (k 7 15 0x2ae41a7c8f0aad762a5695d668cd5760a31c9f10ecba86b3a6ec3abcc52b4c16ea644a91a23d3a10f155295a5e96b628acce54b6a9579aa2c2bcb94e91a4c4b95b55d2bd7a15daac552a56a9230ea5abaabacb31254ad5259a30f8f15ca54d4d9b3e57ac75d6e94b524a4a86a5cc58182a9c2729d307216e98a6687d2a54b2eeb1d5c9caaf3730ecbace63a43438a8a93348a99ab2aab3155d375260ad1) (k 8 15 0x17713231666c7093bb9dcaeab2b5ac645a975714d9390eab93e29a468eeaf9aaaf53c4793e87135a793268d5c8a87bb2b36468cd4853ea7b5aac1aeaf274d32ced38d51ed0e59eae1edae4fdac62de516638ad334c5455350c58a95a66de532292262af0dd6321cd7b28f76b0af5d27d4e15e6728645b66af9468715e5198266a96b3ddc3db1c4fb362fa9d2735e664855915e5c9656e98a55e2a5665b392b2a1cc4aca0aadccc82aba55dab4b525a2cf)))
(br 131
(br 153 (k 7 14 0x11aaf29c5456bb2b125657552ccd6ab3c52d295154d4d455dbed68718728d569ba9ea5a7c658b6668f77726a2f68aa68cd52d8a28dbb6455952d3f530cd8c866c666a6ea9a334c198d1c544669bab0abb439aa2aaca529c86a99a62d84ad151a1db68a2c345376ce15e5c982dd516932f) (br 104 (k 7 16 0x31c1925ca74c51f463d7457af65e1a663cbebe52cc5555575153948529679376dc544c5292523d9974597abe2ae8e6db340d6af4e8af2f4da3c8cf36c5e98b2f2aaa7cc62a6998e4c52f36d9b1d035a1e5e3da4e14322d5e5cc559e6db742b25c9532f22b294dd5ed5) (br 167 (k 7 17 0x153296515b65259a59c47dd54b116db9ca871d09f594d52aa54dde6a554316eaa6abab2ada4e6ab35a994d2aa65cd68ea2a92374ab5ed6b5bd5151e872103e94eab56c9aaca4c99aa2b6d4790cdc5d5695159aac9554d5456d863e0d79596ee334a35668f310c1adf535ed566588725cc73038357db727) (k 8 15 0x2e4ad196c392169af4c925cd9262569bacd15e6b92e4e9b26999614a6eabc5793aab678569455c8afb08c1274d962a932f0c19793a699b31d4645c8d962a922a454d566b21292ac96f5e69652686aba8f31062d155d536ce4c5155265f29b5a2c8e8c16e8698f7355359a2bcc52acb98a8ad294b9172dd2aa90a6315ae92f24f314df0e5489aa8aa4cbc2bcab97c75194842bb35214a55159a629552e54355e2b31b5a6426c8b27c4597f4d98b6598ccd996b18cc7b296aeafeab978a5ac68eabaa88f655cbf062869b22d5b13ecb2ae8e0874d916931172f27c7b17a60aaea632cabc39474bc9f33c2853157ac64f99ecb25e438a2cbec6adaaea99ec334c151d4bcf931334d3c5aaed6a7))))
(br 140
(k 8 18 0x13f4b36c5e88b97a6892a9da28a5a876b61e9ac5564c58a6aaa60ca48927479b393e55545ac9b60d751c5d330852f546d162cb42f6ceba935514516669d2635d3448da59b60cf56e669a9829d4a89536c60ccd79264d162c745d9a617a4cde5653c9222669cd7495314a5cd53a5ac51ed6a71ed3336d0b45d822ca62d9d7529b590d1a9a9adb96b74b3aeaac929a5855d9c2acbd4e9826cd2d59998bacd51d2669d366f252d294cc9d365593e85c9e48516d5797a9d2eda21825c97aa359e2ed5137528beaef172acdb42e626789899e3da9d1726543b589d19eaf9988bcc4cf304695dd539a8a533d434c53309f67a6335ae9176a9310af4f933a9aef356e862d1d3118b374d43454a1a3479899f452663e9a262d0e5a51d274d55352d455255d26698a64d18e8b5abac69874e935bc9b2a731498a6a9ba669acd)
(br 155
(br 139 (k 8 18 0x45551ddddc6b8561ae7b19a69a1f7783097a70a725f577f4bda32b2a9a92dde4c54f7697f2d434cc6b95151d4318e25d8d3309f8a9826eaceb1d4d379b17f64d436389b414c76b9615459369d7f26343335777b1ae136970f62d936d727d4627c2e146d727c560f65ea8c9f1f8a61769f25a8aa8aa722aa2b5d63c98a2f1ca758c6a9828ab5e875b0cd4bcbdb26d9ab74f4f896419460f641a7c6715c6f4d8a33984b3b856d4575305593674f0f637b667326d2e2b69b6ccb9b26d996568499c1d3d4ecb1725494253c735cd9b4cd465ed63419262b46eb052e5d8ee2aa51b1c638fc5319d0e0f6bb28daedb) (br 153 (k 7 20 0x9cc552d15e4f84bddc6f2a6139dc5721c98942af35ca795ed9a7d460de2b8e6638ee6ba8c561476515d5327c7e10e4f9aea32989f5bd672cf53dd8c7182973d8971dc9f22a96abda765929bfb6cbf8c11eca35fea6ab20a6e8cb28c51aae5a5ed4b43a5347) (k 8 14 0x25e9ca62dd33498c1498d346eafa604bb4859aa6c546595620b314a589bc8cb2ac52d9b6e8792ed81668558c74b8aa0b7997897ab32d1426eb35155161667caf35c6ec9d631214bd294d95e6bac6aca4f79a9a9c4c5214b44b9f6ca567120faab2ff7b18351afedb15e4fd6c55a9ea656cbf837a8dcf1f5a798b6eee4c5212c6adb06cb2637ba38cd374d5146a5c56174f0c1b2d5e538b65d84b18d3629cbb3d8cfa9d4b176af43852d5353d5f1515f3125d56274a917aa995397abc5d95e8715e54b5db66ed9b26d4b2968714a4b6624baae8e2752d1f44b55e6b93a69af4ad15e6bb145665acd3549693a6999add52616d1)))
(br 164
(k 8 17 0x55926acd1cacb3c6e99b170acd5585177275951d6e927545695298a2bb1d3159a4768a485512a34582cbc8ea42aaa8aa5a0b3918a49eb666905565baa69833313a60a5ea2a728ecd4b6a0aae8569d43931462de52926a8e8afa2aba610a131493c91425d4af34d574c98a2ca62a647264da59a5b4b59a399333054d4469ba4d51d51492175cc9247264b34664616eacaaaa8a8ed753a1bada8dabe8dd2b4551b6cac2c155515753e0b4d20ac518aaed151d9c84bd6551dbb354e46ed342b4c59ab34b499ac6c7582195a2ab5995f4bea74cd133bece555534c14d55331)
(br 167 (k 8 16 0x25b9721d672d625b6749d56316a725d874fd4c9aa5a396ab2ed4b99d7c2e556638b95b5595d91d13555ded9615590ace82cb482ce6d74728e2d6b8c8505305475966aa88dd544cd5954593c5d0b0d74398e22c7d267060cbc1d9cd749cde26b1d59589d38379369d1529755c871fc21ca6519964babcd7bb9713326ce0d7d56c6962b590c1b489d2a4c1ac8c1bc9b262d941ec8d56565969595c565aae244e8a3ba98228d054b83d8a651b1d0e3f9af778b8cc8cb7755c2f57b2ec9b1accb6685eb744eb36b25d56382c5d3e19aa5a0a5e589596ce29f2e536af6b558cd5650560d170dd0c655b2eeac891dc1945b3a0b6b23aaca0b5b13566ab282dee8e554a52966daf4ad53545097519b6c522a514acae2d1c554d538a74fb341465c9965ec554d60ad24faba66b761731) (br 170 (k 8 20 0xa7375455bd35096a526cd9d05b5af74758c5c505b5d6c26a6edae5f571529aa6459d975796717d3565eeeb1d2d270c72a62a22ab296b55f6a62cbe7225f154168a96a4e4b4a9a3b4493a6a6c91549e529cd745eace62aaeb1ab69385150543acb6b55d279c82f4c596e24dd41565a395d9ac5c51e42a58732bc4c9a2634dd2b4bd475055390b338c1474d5314ef876dc6895d344bd3151d2ef0ec728aaeac6b2aa3172d685d1e5e15b5e6a685aaf219ca9a156629ab4724ccf45c60a3a575bb2f5664e171c3b2ab5915aeda4a9153a918b53abb894e65b43) (br 173 (k 7 17 0x16720aa2adb211ba23aa2a436b1f5055c98ab08ddca8dd2e561ae95342d21414cd68cb5170d767a2f33159a3b3667a2f272b26696735d598597755e9628b0b5de4e1ba59e3abb945315655dd9a82dacb2de48ea16d1a3868abb4b5adb663c3136735d9f6b0a6a8c536d8f65159612edb18e9777077bbb0e53a7e662d7155744f9ae6657558eee58e52b2d1482d1e2f31) (br 176 (k 8 17 0x18a6684e9aa4a9a26299b458acbcb6a66dd5654d097d762aa599aa892e6ea9b1d062c5466ad2dd9794554e0b35167b5a0a6696b18ab2cbd05335a25a4cd32482ae6ba22a679bb2f59e672d2ca9695da2ad2a6926a9a8e8bc9cba9753142668ea1c1565574aea4eabcd54d669995a4791694cd32c4992cda29635ec8bda44e91ab499b45169a1d746daeb3356557167579966698aab9995a58f4b8a885d0d5d535599684cd9a2ad14854d4acb5266c555226a3e98a99b354b455b331) (br 179 (k 8 16 0x90a731541490a3a6091d485391f467a5ea3ccd175cdb54d1325ad474be668bb149699aa28a2c74c518b2d4159e33f4231a62cb5455e6d22d345136a9c852d2bea9a2f398ab44545655665e4e63aa682bed68b15ed115ea7475639692f26d179997b93b745acaf115b5acb43aea0a595799c84a6cb459985959a96d14dd9391757497ae28bd0d27b18bbaca979174bd0ba1c54cd4152dac885b3466d1a334c5b2a172d3745eeca97887bbc14376ea6299ab2ad31da3915414b5acb4549d43ab96b3444a5a253a664748d42c6ea3a46a1777b5c545b62a669bb5d2ee85d14b591aa3846dad47bbc1696272549b266a8a96dac5593685a96a758d4355d2761ca5a8a6dd769b31) (br 182 (k 8 16 0x14e2af15475a231d7755ebb4b11541697592c62ca68cbca7ab92f55ebb450b2afa96dad6f5756365e8ab9ab31706ddce2acb97aa28b599777a5ccc5ae8a8ea6a344d1a9d7345ec645c45a2ea5cd4dd416ae416ca4b6b34728ebca674d19ea392eab9ae254ad1bcdd5e433d694c65eacd1c9735d574595316faecbd4728e6bdac97e1c98a8ec3edc18c3397aa632d4b679262b4b985abc5e95735d47ae94d51f0e5726a5ad8797a971d538575455965e85a8f315651d2f2a2ab32119e18b475965e66a432d4e5a20de4f90e57cbccf2d6a6aa297abf8725a8ea5eacd1cd799882b76c8b5a6acd5654ccaf99999b1662ec6a9acb2f0c597ad298a66664c5b2d1455e2a82d6497ab3514e49aa8aaca72a8c862f43) (br 152 (k 8 17 0x595455754d4ccaea674b0aecbd33a2882a5f6526aa2d5e8e4152d25ab2d1eb24cc9b2df9f2b2ae9837758e964ce9b730a2d968e93a669cabaac9335ad6f5655d58d27a68b1dcd5d2d2acac6aedde979d0b49b3354768e9c975b2aba52d47ab947ac8bbd2d3955d5d4cd27a6de420a97d9557a38cd36d1755e8aaeab214f475769b8516b5ee8eae9475beb210b66ab347b1947aba661795f545b5adeb1ab2aea64d10976d9573315e4da9d57a5e5c516ae2aeb4d156397ab25166655c65ddc9a9634755968cbe978b16f55f6a14e63dad472bb0b45f225a58922ac96e94745d961ba65d8d5753466a5a9cd1e0a22a9ada40afc3ae6cbdae2ab896f5ae6ac2d7545169aea8b652ca8ed1e5e17a5a6ba5ad635e57bc6afb1515e99aaecd19b85057d75bb652ae8ba8f05536b214ecf31cc7c2ccb98f2f55e9743) (k 7 19 0x117414cd23aa8a0aa69510f232b232152d05564c15cde4485594e59e3354545d3349d5948539b492f475214b5398aaf2d10c9de5159aad2b2aa2a6a5a4b54d4e63a1799aa72a6c854bc08aec54a5355654cd39536b2ab9172ba96cbe4e575654e5595352de0867a168bc848ecbc9ca9b594176a4754d2d2dcb325ccb559c88aca3a4bccf93a9c82a2c9cb449ac5f0add)))))))))))))
(br 130
(br 106
(k 8 20 0x58d4151559175692b53723a9ba5ac525a8ea8aaca6ed11178eab29f91797a664bd3345e6edd1b253537a0ad2acdb46e8b3dad8f51e5e9f8cb96ab2176859971751ca6a8f2f9bd84475599ca7e5853996a2e9988ba16875dccb58cd79bd6c1baabc866e9ca9a9fa664dd3997a3b5508ec555522edd9ca9a9f9179b93796a674f10bbbabe2ef6b63e5e1bcb5504810d320c6b2824096a775783155ecfaef6b08d5649d9d9e4f84cd9e8a9baaf23c9f61d0e1a2cf27eae4bd415666e0d6458c52c54649b3c872edaf2b19aa685ad47558b6a5977419f9455065642e6e3465a17753d56cba5c8727d3799c7c24d1fa38abd4d2f273474f896ae4933450e1a2770dc5724c9f28c65a9a9ca668fd1c87679af1318166aba19ea6d052f90ac2a88448d36915b90a5ea996951485b22bcbbac9af0d)
(br 101
(br 103
(k 8 14 0x11703ca548139a9c7f147999a2ab28289aae2b87317d4e67d778ba8c0fa86ddd8b21a7358c46ac446ae5528b2262e4ad31256a9a9cddd8b1a363135a8ac696a731354a5c0a7334b89f1fc97558731dc5f45a2e0e6c5ab456c4d4e4cc8b45ca751a74a1819a1743287334b8a199c3765c5f28268c7c379a247a3898ccc22ece0e5411b68f433b84e54315ecf3322cd165db795851e8721474b0cb53523b4b1432f4cc4e9534928699c3418c4322ecee3b6e85cad4eaf)
(br 139 (br 155 (k 6 10 0x1729f1394bd8e37a6c6eac34f1cc259467707351d4f26d932eea3cce72a1a5c9693a18c434b49d266b9a5a4ea6f3ed9a9ea7) (k 8 20 0x55d2f4cc99a5e9b67c51535ab86dd5e82aca678b1762638b0dc699769b4f81e46722c9d2a4c6378f69b17d4e2ecb10dc7317d1f4312e0e7b367d8b53d9ca1a8e4bd2dcfd84295154f8ad5391e55c7359c9b67d470b73398d544c51d22fb6141ab98f314771699a5b5b0b9937574face19b57ada5e63ddc9a82755a96aa4c52e4b11bca723c2d29ccb6d65aea229cb1baac2c70adbaa5acd13e63972d398d3c14e69d3ed60e6a7dae8e36eb7a174f66577ad8975454728aa8d6eae5a56742d655465e13e4ba6c3b8be4785f5392f8b14e4be7e8749)) (br 109 (br 99 (k 4 8 0x6ea6250aa4b9283395846f) (k 6 20 0x4dc4dd5da699d610aba0abaa7d5c5694758d5f5fd574e54f4d5154852d29a96a7337549b2971bc5c9dc4b9fc3b941a3a9e29b154866e2d66e94aa6d1d378fa1aaf0a355952161a3c7d5e8f)) (br 133 (k 8 17 0x316bbb0f6b505672cea704cabc9729db35dcbbd9ed62bcc75b49f0b6b3a9c9b5dee74718eb392f5d54d5ad73a3d8c5adc7539a2a0ac35b22aa6a722db470af5393f875bd67988b3d045495ea715ed196898a8aa759e5f431471214554f875dc53d9c9798d3c15e4fa65413458ea7aceab8a4a8a97a86b3e7d4f0de518aea7abd4f2b0a7574d150543978af9585755ea4a9cd196cdca0825d5f41b592ba78af31da31f) (br 85 (k 7 14 0xaf5347b096d9d33d3b1e37a5c7761d570d325cde1b8bec7a9c4e4ae3382717cee17c4310a894794e226a33652e53d6b5753329e9a5054b4713158d4f55c549b31f4b862a3aaf55cee25d1d12f1f16b8fa669cabe8f770d120e6e50d773b84ccdc579dca3d05334f8a1d1c774785f1fc9d3654f2f) (br 163 (k 7 17 0x44c9b139c28b1dae8696abcd90a322d626c9a65da3c4e54a989bac70ad94b41272b0d3d5d29ca0aba53aec98a9e8fa268b29ea3c18aba648b226a713952ab601d07360b12ecad224a73799252da4379925287c1e54a649844d95e899dc5694a8d319371ba98aae990cab2d3c17657b352d2a66252d04a0a9f5b258a0a624b29e669f) (k 8 20 0x4cd391396256195a3a2834d8fb1c2c32b476eea19dd5709baae63a648b504a74ce6a2bb3522ca7c1983c78351dcc614f8363c4e1735be6eabcd48ad05332593731c8b29d3352853a6e2715f7717c23caf528a79a8cc59d4353a96bb89ca5aaf3666e62d4b6398c50d2d579b25d9336391e31c5715e5dcdc862f92cde0c726d4e47a944f98e5389c538a5638e44792c639725d18e569bc3baae26d5d63a663f9162ed1e44d4f353d88b4cc2ecf637a9d932f18e3f92d57aae286c2a5aaf44c57b1c55ce6899ed4f6b)))))))
(br 151
(br 71 (k 8 15 0x6eb1c85abc43aecab1a633e4daeda229d5e3456a45d8a272a6cc5136393154498ce766811170a1a1f176b5d8cd578a71dd175a9176298e1ecb5a1f665d05d8f66eb1c5da9c5da165271639a2767b58c5aed6326e2e6f08baa4a76395e5595a52cad26cab2bd15669494e4a934c7d344d95a91762a945d95e2d4a722b415756b638b5dbb2e19a6cd055dab84db34d931d638bcd41b4a5225562d916337732ac66e2657e0d531bab982fabd56a9d0d76173262b69ba35d0d0ebb18c8b11252a7eabb5853b1cdd344c550cd98586698b31137975569747) (br 86 (k 7 14 0x34c6996a5c8a65d8392e55734cbb4d89fc5854b34bb2e43d8de4fb24d18984fb34b128cb52e4d339a9c68a1c19c993791a5293e334b943abc1ec95c4c62e161d8b6a59ccaf53aeeab857a9cd14cd0e21c9f16ca72ae8e3162da9c9f58e2ecf) (br 66 (k 7 13 0xbb3745c94a5096234d36419764fb1cab09b44d8e688c7669565c962a70cd2e4c733a8654abc5385cc546d1eca5638c727cb92bdba4ac52ac496abcab14e2ba2eb567857a5b495a5790e4591a48966895a62c727d92a3) (br 61 (k 6 12 0x2acd934c28d925296a5c85c94a875d8c9274b92edba32481295a26ca9c59d0e4ace6b190b4db1c29d175a98e58956cf) (br 56 (k 6 11 0x29c6eb1c1b48166972295a221a6763abc19cb9335562e50e11c5721d175fd9e2f252a668bb14dd33d3e334c92e54e4c53716b578e72b21d1326d8ea3) (br 51 (k 6 10 0xb126c4fa2ec52e48b9625cb1c68a66af19e8b8dea714e14e4eaad926297243885956cd34cb95785398a57972dd09c86a621dd52589b58e99) (br 46 (k 6 13 0x21c324cd42caf2e50e8b86637a9c43a2e55b3c4ad0e85a2e67b1c21d175da16559721426eb34b934ca9578dd22695c558e99) (k 8 18 0x5ad1c67cd46f16ac910b538a74596a66d4b99a834d1ba374c5b0aaa4b52b37692534dd988dd9bce41dd565ca2e26e5745d7669868936bb0dd132a4732c4b9538869a2bb2c4b94386d14e62972dd1368b94ea563826d125094ecd2ecb52e4a1b4cc72a55e9925a6696a234a5192cd17264ad6ea324b92a76216b754b4afce8b4a926f324a5c49872d55d4cd41a694d1f4dd4752d9c8c545cb92ec23b4c2357658972a7053b34a55d972871ba8a94ac704d95743669765a9726998e54abd32350da2191616a99b3517519766993721c26d9a5492a5c9a699578a54e54d09b3ba658e45cc7678fc314a15a976295726e8a3649b26993721c6995299578d114b414cc9f45c6e92b34e2a52a658e31d17679248b98e3f8b56794e4388b57817d765a9529f18e8710e89a9c54abd3253))))))))
(br 156
(br 86 (k 7 14 0x9f9ba67c748ea6690d14184b92c5a66e9b627e52a8d692e5924851d28f174cd9e35d762af491ae5dd6d8b31292ceb0a629ba61d6b9895353e5a9a8bb314dd55667130a722ea36496222ec95a95e10e57b6cdd2ad475d8b52ecaf4858b37058a6aa74cd416793e314cf5354185abf2b) (br 71 (k 5 12 0xd725c6f45d466c95ec505f25c99629b2b504858329d325ad1d4f45e6295b1cd3) (br 66 (k 7 13 0x3e93a8eae44ad245093a1f573552924e86d3e943311134753163a5664b748eaba3e86a4b89a8b238e74a19347d256c26d44bae45ca5692674649764d164b912d5458e7d98850b1cdb33eaa27ccf36dbaa3) (br 61 (k 6 10 0x4c47d55431d314e92a3eae45ca84539a65c962dd0cf32542aa863a74755c8cf31cfa5547d528ab2a5552e4c74a8db33dbaa3) (br 56 (k 6 11 0x14ac558436a933118e57b745296a3e9922d4af31d2a48467cad1d2c2ada6ea4d0c56cda22a42a4cc467c4d8a2949d5c81e48b4ad3e439b6b92c5baa3) (br 51 (k 6 12 0x2a4b1265554c41b69fa8c974eaba9699eb91467d1b68b962679a6dd1ae4b99e1baa3588cf25d566c95ec5) (k 8 20 0x12b0da4e9bb5704fae4c54e8da6ed0c589925d8d75a834a7449d3425d6a45a2f2d2271d62820c994f94a5592ec529ccf35c5d96aa13e94d2751d284a6a3a4ed246292f7922e8ed85554a84e8fb3125a24cdb4ec54a525d7224c6f0d6459769f14ecf36dbaa323a3148335c974e8fa4a94a368c56e8592af490c54ede56113a54d545293331162639ae7d0c78aa625292eb909eaba56dd518fc27cc7628aea751d5c9426e8b50b25352d47692508a7cb51d536625751db0b155516a679ae509f43147d2fa2a5292eb90c94f9b667b75464908a94ab94e8bb2a4fa18a5acc63a368db2bcd32e4c56e84fd729d13a751b459294679f49515b2e54998a5633e26c513e6299e6d976dd5194caa8fa2958a29572988b96e85798e955547d28689a3ac518a2c8fb3114a4bae48eb75465d)))))))
(br 86 (br 171 (k 5 8 0x1214d48fa9f314dc98a6ea7c4d2b26e8b82ee8ea0a6b179890b4865743) (br 176 (k 6 10 0x51581474a48a764cb496da55109aa9f2d334924ac9acb49b94e18b3732216a2a2f492652254d4745ed24b6a343) (br 181 (k 7 13 0x67d1c559a65a9768f0af24d9e64a1c5a8a3649769719a5d94764a9c488995ab5c859465d8f655947678b3b3ca32acbb4b86f51c14f3e9595ecf2ad8b2ed4e14e3d956cd2ecb9324b3a8ecf4386698a679a65dcc45d99f334d62e33c96a8aa8c2c98c5daf43) (br 186 (k 6 11 0x96d2599605795a496ad341544a0c8415f7b2ec8eac75ba3947c799e27467ad4cd858d32748ea82cd0cd4fd35a4932b58babf43) (k 8 19 0x52d05794cc649762d68e4b94e9b9aea316a6998a6ba3c486565589316aab22c98ac68ed6c3350ebba3866aab47293652934d506161a2a0cb53f4dd3547d4553c9fc76a65955310a48ac65a99b1d5153f4dc67cccbd977358b92d26695a9e8bda545afd0cc0af2b4979a894f2ee42294bba088ba1667d44b525acd14129d4f96a6a99a628bda48bb2e479416897721a1e9c2832d515215a4f622caf51895b34d72ecc5478a9d142db8734533a4cb4a9a9b2124296d0456cbba3aa68bda6879d099cb692d8945a6949274a9cc93f28b4d5a8a6d259ac686296349517022a749606f22668bd0d2bb48b2cb464d3451b341772da3da6622d2a7aab4754d35504a7a834d90e4c589766999a48531c98a7b34b135cd3314549a6c9338d729d4642cdb478a6c2d655051754d5fa1e24a8896d269a4752bbcad2536437f))))) (k 7 14 0x4b2a4852947d13e54956cd0972bda24fad4b90be4daec5db743d89637a8e4995622ea72ad0e1bab92553ec9117a78e6c599f62cee4d9471dc9745d1e57b1429d1751d4b17c4bcf8a725f164394757b3c17262963314dd358ba562569aad4af2c59ed7))))))
(br 134
(br 151
(br 83
(br 85 (k 7 17 0xcb0b69923c4f0812c57a204fa5295ac108a8aa992859a5692a671325295a7f0812b582509624a82965298b057a41ca5305963059e850ca42a2a5254a8b10a8a8a53051566a442b5924c8c911349265829d234a095a3055947a0e6591358ed695b4c1472fe7c43e2d1349d822f529334d1569270dd134caec2865f9f9122d73598848a648f2ec85234bd8a8a1a3b314a5332aa9d2b582d9) (br 103 (k 6 10 0xc914a4ab0445962568631cd5e51982cb07318d965b10260883aaf6317c83a1ccbc4ed67b06098e409eca34c8ae419834d54358d5f2b) (br 61 (k 7 17 0x3c9ba37b04a90ce3710eaba8c7331c505795b5556ec4caea8ed9c93dfec64759b89a92142a4dbd1566e866ae66cb1075493a60a2cb38b2d0d5754d8393868d4d9b72e26bb2ae1625486f0714383b1d57b18be59dbb6fdaf5bd6355d0743883525534d6276b0639467317c60a1c9ac4d3244d072b) (br 79 (k 5 9 0x89ac6cb17a5691a3b8bd2a4c7318d3a9a6c64a2ccba56898abb0e5fc59364387927532bb) (br 49 (k 6 19 0xa1a8e5f0be89b2cb3a269b15e2f9374b176838d939a26a5dac50d4b578e689b4f2b05288657e2c1b2cf6b0ec5b52d1322d2b608a63885b2bc6f2355a316c7a6e0e52d1e87) (k 8 20 0x62d1316d4b2ec59d361d886298e62d94362d6f5fd76a59bd2b19b27f8b3781b95a9645e0c31cd3364e6898be6085f30546959061da9628c430ed76146c1085376ce22c8359f160865187743cfaed4b30e45cad0f6b079375825e5b21b9523f832b051669946299061d85f62cb63446af0f4307721d9c529bb8b5d84328c83a2c3bb58a4c1e97530cfb0f534cd8355daf51d672669fa8e6f5d82189e378feb3b3e8765ed617a732bd136598759da721c43a0e563325645aae286cb26d2b52c83a1c3610ebb52c89b2c660c1234a526576430ec5b22d0752ea657))))))
(br 104
(k 8 20 0xa322cd317350c55d2d3632cab34d07b18bb1776d08ed0d76dd438dd4c4ab32e4e8f282a186ea6252b46a1b2cbb52e8e09651b2cd32961da0c6b50c8b838ce93832e6244d1d8f20e44a6359295561dd27176659bb472b85597fa5997074544e952a51964da56dd3185ddb495b750e163b3a674554d4b1ba3756d9894b4749db6af14a2652b578d7a8c41a3d0e23ca35dc9b10ebb3db1c6a9ba429625690e44d2716256a1d4608b20e8e52902cb2b252aac4caa651a8256b6c50d0f2b578a31ed4741d8ecf)
(br 153 (br 148 (k 6 11 0x62d6b19b52d67a38674b4de2ed4b439b6af08760a5a5499a51ccb36d5ecf32e3b8a4b34a32a4d983a7ca6a966588760a0ec7) (k 8 18 0x1153049126a40a8ea928a305459aa5aa698ac9066e8b992bb754e8cb41cc931d4d4889166845a7e57d15525bd435b4cd245824d4c796d244fa0ed928aaaa3a968334c5a2dacdb8a8bb9ec4f182549b36d25a6c98399a4e24325526c8aa98b895dd53313ad4d595182aed3693812d69a956238b641cde474f21e4a928b4a2bcbb2a4c16e945475922bb9b1836f1826caa693791aac48c128aae9e6f2649b21849161d81305753652da4dc451c8741d3e3059e3058e15b99244a5d1c96b6d5e18e2a55e910d2d1d732b55262d1324582968c76ce644d6ee3059d5872a41d9b51ea632d07a6db693691565190e1dc87197bba96b3a87475788728689d1d3e15e67b049d4555d17b4583915534cf1eccb0d6c4a8ec12d6aec1d8f41)) (br 160 (k 8 16 0x4c9462391328e6d9a7634795c239bc2c4a9559466a9a65e8a92c4d534cbd4f99c6a89d2a4ab26ca3609762c4c91aabb4f9dc338ee176774f9fc5d9a615f559364cb044daecd347a1c2c4ee12c6093a669dcc5ac75722747558a92b4d34f8b5d5d475190ecf12b3799e6d96726b2b26b8350cee2ce98b2cbb0dbb3d8cb1d0ccbd2e8e2b2a3d9c5d9dc8f43abc28ec18cfb1abcd365945588cb28cdb5e8d36485a50eab34c43a8ccb33c52a6aaf60c1c45535388ba294c9a68955549d4558223ca321c83abc5190e47b04bb37907304361c45d1934d31a4ea2ac117a578af609bcbb14865a946723cb12a4528dec12ec30af4cd1b865a0e7120e5d5854d1154aa26c12290723ca6325610a335a8e98b054d3e935254a92944aa26c11964aa92af2ed32c7) (br 76 (br 181 (k 6 15 0xa91fc60aeea3b3eb1a2651d571ba0eab0ce20c7f838d96446558942569529f2ce3fa8e3ba8c65a3c5698247a1c5894a549462c4c528d3e1ed4b43b1cbb) (br 195 (k 5 7 0xa6cc55948454ab2bad2450d962bd5627cc75d9496da575d) (br 202 (k 6 11 0x131484629534915a5da0c2a69265564a2a42a4ab3552aa8ea42456b2989e46098a3356215e672a692acb74669b28aae2b4aaa8ea629094755e935d) (k 8 18 0xb7a874535575565153329fda555474275961a9ba89907312eab1aab21122aba974927eaba8eaea965a55532454b768a4554549e9a8e81f4a93c992cb20c5968eaea9b1316251d4d52d5257b7662324dd354aab7acd364649bb8d57575ac8aa92b47908439777362d4b18a912a67b316a5d5e937913f54ef2a1ade5a55515359d4b6e992b4de4a5a8689cc4bcc862a5753145521c1889cc559328ac94a6489f2beee7721c64abac7958a1aa67ba4f344aef252d5749d4765d07989555e6420c5bca447b55e93bf13f50e2a564694c9b0aaab4de68a22b614ae6a8e8af0cab4906c88af6ede6622637990ec46c992c48a6d55a51b64da96dd3245353f678c251a4f31bc9554ad4b3254d90836cce54dcd8b52e93a3)))) (k 8 18 0x32c58b34ad364c90ee5190e5acdb47aec50d76c7156589a65d94752559306cb36d5e438af32cb1274d36789f64867ac689d5d7719e519774711c67c1c58d7733a0e5da7c87b5883a3d2733cafdf85d997595a496ca4d9324abaeea388e8388999d074f90f6bd88cb274c93644f86759d4628d9e43dacafd185693acb364d534c6c8f2c525a6993acf28e51ec6bb88e839074f90f6bca8d5364d3324bb32cdb4ac44e8eb3aee23a0e4f90f6bc386759d07574b58ce2ba0e9f21c305564f95258b3c56abef28b))))))
(br 142
(br 106 (k 6 13 0xd32be9a84aa5ed6ab0ad5d92e8386b2ed5e25293b054d4fc60c1c9f982af1964aa5d5619a6ca3c972bd2747044d1c8741d9a2c4cd6c94150e429f2865059a50582cf) (k 8 16 0xa3a8a98a832113264a929d2445d9ae6999262b64324cd2ba66ab6a3a395bc7927375354fea62baa3506be28d9f4313a489b15d5991e58124551516876128e98a7e4d53fa7831555a6b6ca6ddc6dd4d5f15e53aac28d8db0b12bab274799961625a561535a08a718e53d1d5f1ec5d92621d4628cb163b6c62d715352e4394eabb585d8bbb5ab74757c7b1195250a9a98aab282cfa1b0414f6b559a51b4a113125f62c28d93e87d71d85ba8cdb095ba1a7e8e2c23eccd4134427e8e63ab68f8509469731e676b6d86d9929d484a0b059ecb0cd9aa521b2699356498a93a9849a6b532bf9b60d772aa9a98a4a59a4c5294fda76b5588b28cbdabc4a53f66982ab19a9f182629926ca4e8e2ca62d3ca7cd5274a498d749aa8b41345b64a541287354c59f07))
(br 148 (br 106 (k 7 15 0xbb0cba3a96226b1d1c51cfd4b4aed61134fd1ccfd194744d2752d2b4b72a51c4fcff0e2971557521bca2c4fd2b52d5614a9f107b5916932da9fa27b3a992b335212a713679673355d226b1dad5741e8f412d6305152a454c4ccd678bfaaea62da8733d2744e8e51d9714766c1d3f330af564a55593f2b8c62ecde3d8c52bd9ed1) (k 8 15 0x283210d745a6653b646f5925e976a914d6d89731cf628d0e2bc8755a8e33cdb2ecab12e25d0e33dae47a2ed608b2aea61ec8b4ad3fb5b3c5895ba9d1d4e12652d4c45526be94acf296db14b892d28a92d5a6c36b2d2aad1e82c10d92a5794595516b678cf6b91e8b0ab33d790ed164508b679b653608678ab35ccfa0b04fa13fa994154e8e51d9ec119ea353abb573444b8eeab8d11776dcc5d9d573452e53dad5629c346ae972bc4b94d52a7e8e5746f157a5a8f41147a6ad733345b64542c52a4294a25b132552156aa459d2751e66a094ec128268abd9ecb121a0a6a689694842eec12a5176b574679b6d12ab41a3826d5753157472d64d956d5a4e7e525353464e16d5571e9fafec8962b3887b58cdbbaac5496215f535259acf0cb6694658ace314a598d1e6707)) (br 163 (k 7 19 0x8cd3454a8b6141ca68b4d2489ac7518fa8a22d458ca5b6b196a68d98ca4e96a9c162cb89913a69aa839458ca5aa1ccc93a5a98d3cb5829ec128ecac28cb2f51f53e8aaac1cb5b265aec6ca96ba7ab2d5163516b6aaa935715b6ab0aaaa9f43908608eac48c16ac86262c6356eea2c86322d2a8a9ea2c7d1350e6a44d615b54535459e8a60c1d4399883d14c11831350e62162b2a6a90d0cd55665b41) (br 166 (k 7 14 0x14b4fca9c9d2b25633eee36dae639198395315acf226db2986095b7731d0730dac5599e49db66f2d28a88fa2695a636ba89f433ed649ea6a72266dae69586793f1354c64a8a6ca2adbb08a9b04d9a4ccc565566daa74f296465695246097664d4ca1b3ca2919aaa2adb9088ab6cbb98e6b9b71399853aaca8a425453aa2abacf95a6341) (br 169 (k 7 14 0x6daf46db04cf3254b83913526ae454ad35555a1c842c54b8396d56dab330d76a8d5456872d15e25daa5ad754395a324d3355ae53d4e2666aa9f619389922b412b2a0a92a2d3ca752ca5ccc4c94e2c4cd99a8319267278388fd244670266ac34129d27ab94f55e8735) (br 109 (k 6 14 0x65977a8abea2aab3358d272ef4f52cb09618f89895a8fd8696a7d0429f1f9aa8a98a4f5714155e6a55535a79415252153e6253c8b93c1ca0ac290a9e4d54552e3e96a4f59) (k 8 17 0x15e589929755c65b1c9ac1c608ce6a8ee4394f52eae31643a9ecd2c54b83847a1c43d9c609769718265a9c90a96a7c1e8255d2720ea1d3c9390f3310e32cd550d2eaba0f41af883daca71ab4f0a75248357d9614a872bc976aa0f41ac88394f6b10e53a0e57d0706ab032cef6b04ccd5966c976972b45ad578996290b048714f9aa96988cd99a4f0726aaf55ddc4fd45b0a0e4fd2b18f4344ed627e89dad4e5248ca92b127ea1a92cd0bb94ecba8aaaa49ab139991526a29c89a7e97484a3b5b2c5ad77336568aa329aa424863e304af33666d50cb8fd5c29cc755d9a6053158d6bb38c95ad6d90d0c99c1e8219a32d076498f6b29c32d07b5b7f952c2286b0aa4af658b1334a1abdaa83d06b2cf))))))))
(br 138
(br 139
(br 152 (k 8 18 0x1b6dd474aaab25ad0ba7ace5554553e6e556662eccf90e6bdac6b9375b2d65cb274f2d773a196b4fd4f2b343b0943aba8c2e4bb4f8bb5398e31cdb1434386e4daed1e42c29ed6cd9b79f5dcbb21645a1c9b51cbc28d5942e9e9ba662fa5e9bb592b29ac8462972a314e67b36862ec972e4a32425199aa733eae2ae9bb6c9a9725a98aa317236dba87b0843b3e50d362e6c6a7286c733e5ec10db4d94f518bd284a514a230f6d9a6c6690b2354652d3c13adb26c6f1ed7a73478bb1ccee0db4317218b756b42b9079f64559518d62f4c9264c52a4b99099b4f16166d6b565461b8d30dd734dc239799b770f22659a9b4f89d054d3d374fc844fa8c5198adb4b89b1cc649324e89b46c856708da78e64daaecd057c596fcf9372f28d4e27ca728cc50be25b059ecb) (k 8 20 0x2e6a9cbc5ed73b6aa6a0a8b39146c48e29c9825e9aa31ccb356da4bd21505330d532ece90ce5a2183351969b8a96a983212b3396e92f55d350c1a99aebead6b1d453962d0c19f58e8b6b5445a6d6b2abeb1cd45ad6353e3d419791d5152f58ece25ea0cd6b217685982c1a8c58efac79276719685b1f2f28a65a5edb9bd8436ec22c6d14cca0ac2b2a8b37a1d6c6d9765186db04a9a8e724cd5b6598f54cdb58e5e2c6c0acb2f2cac48bfabf3f6045edd4afac34558e5f591634ceb36954497d042a2b1dad8f97a7ea099b1d2d6264b9ac8a7c7959a0c846bac6a2cdc21eb214753506429bce686abd54518a39c93956e42669671ba8eb2aaca83214fc335596e9213358ab0cd6874f))
(br 133
(br 152 (k 8 18 0x29edd334c5282595414dd59ba8c5b08a71bb4f2d51d16aa7d945ed05825acb3b2e9ba8d41183592e8a737537338bd48465d4e63a6ea338921334258be43a9ea33d8b514e3458e9ba8c51c7451ab36542853d69b3a8cb5a834b485594785aeceb7b12a347541595374cd0c9faa2baac24dd6731c872bc4094aa74c84c906af2e84cabcdd314bd338c729c53a6e5c9ba99388a718e5596a5ca64f631ca731a6ea650a19a4ca9c53b1caf608b51bac769d9718ea747cbca7a6e9089fdae966d94f4b6b229cd731d1e26ea323e5e16b1d4cce42a4af48437ad252b34a36dc52e9d4e15ea73b868abd4fbb94f504a74e5434b98b5dd6715f835cc2bcdf4356cbbcad8e50d392e72f53e6ecb) (k 8 18 0x16ad1b0ebc94f6d157486725957d54d214752d23a96933414e686d129a9f94555e722eb395352da1b1415d97d4686a9a9629d2b9fa5a8e8aeafa2d2ae96b2faca3b4354d4b90b74668cbacf6b63c5c9bb5997a3a9c8a2d9ca8aae9ca8aa6b1f2f334b5d6657612729fac26e8cd968b0d152d30539536575b0dd23c53b2f43979774fd5d2bd4d097cbaaf43518a16dc9ca5ac725d571a253aba6ccad9755029d5fb3aae6bd0e569f8accae7214690ce53f8ed3c558dd5394332cd56893225ea5ce5715a8991966a9aed10af97ad6ee25eb2de55da2929a0a9f370cd555454dd215058b56431d7a5dd3a4deda96ce56155ca1d35465354355c3394b6bdac486dac0ab2a72729ba6490a7ec0ac29ba7341609211b6ac9333f4b4539a32b141669b7376586bdac6b9bc7d68d371577961c9ca6e9925290b45ab19))
(br 151
(br 152 (br 83 (k 8 18 0xcf21c5b32cb48be4ad0e4faec51a0e2e6b3a6c5b52d2b2ecde32cbb1995716c3332d2b52c8b2b9074f8cb204a567e6cc3aae1466f65876a58732bd165d8cb2ed3e22d4b11e51b1e57b3eabaed0f6b0af658b6304b54d8c126c5f5d84dd76990c23bb048f438992953e6798c4c90655ca8c4cb3b7eb7b1ec3a0e8718e89e7ca1d8ed620e89b3f6b58f3621cc7d592b458cd364c131d9671c4ff0e63a6e1be7d135d8b1b2eb9e6dab50d367b0cd6091e2f4d92ecb533626cf8cd1b89fa6ea5dc4bb11e4c99627468b360f8b161abc4cbe58d4b1b25ae2c5ae9489d5d36356ca972c123d0eab) (br 104 (k 6 14 0x16d2e5563596b5194a429326593732db6af15e6e972274dd5496acf1764d8f683996c71a3418db6e9968f) (k 8 17 0x4dcc944c649825cb74c50a96ea751d10723d6755cc7658af31c8f11f6713e47e5d576e8cd89dac476a29fa96ab8cf4fd6755d0711da8a96c7b5e8c5e58f17260aae8716d376e83690254b751d4e94b952a2ac863b2cb944ed78710e678bb2e5a62958e6c93a20c9d23463b14639966498add4c8b92ac15edd554ab5c94a99308ab18e6caf4af37d742bc2f55e47dae0e2bc8f3b95d23c4727c57ab857c1cc14389f17aaf21f0e13e4391e9d10ebdbc847b14a54ca2c152648f2b9194a106d5c9c53a324ba31cbb6f44caa4fa4698250d5dc687d0fa1ab3a1848fd89c5890c2579743eb057a11e6798f130ee5798ecb1965195e639b73766d0457952519820996d9469f34c41aac9b15669a3c2ac9bcdabe0e1726e906af159b6a26419ba8fb38ab36ca330451b3eae2bcd315edb2eca33066e3058eb5))) (br 131 (br 104 (k 6 16 0x55abc8731c90a52a08bd314b531cde0b95590a4c90eaf0555cd5ecf14157b2c8f31c976b172a893794a72812a2c0ae2a0a72a514355a96659435398ec911edb) (k 8 19 0x14e4749d6583cb2daa69abccd2964db1ca5936b508136ece2f6862766e1325ac74d51026dab28d13e6dab29d0874ea3a6de74256d66de36c2b913329cb5a189cad5693edb44cd41577525055d23ec2c88c131c9cad4d6196af2a4d3364cd31ca0ababd296b550850af59d1b74d252ac92acd4755d2c88e9659123a4e99a5aa84ca282ae9642c997a916a60d845055d2957a5aa84fa2f4605695866645a82ae8d69544d54469b2b481d9aaaa8952e686af274c1365162ac812e4d93246167ea2ca5395a8c1294b516a52d55321795366b6199b145c831e38b2cd64dabcc931457b04b92a3a30aed4b3b9561c5655eaa98b5d4c8aaa6e4fb2cb59ec57587a18fa9b5387b26c0f761a2b2c5aec34b067abcbd306b355193399984ca6b4b26cdb624a9136b94e56add)) (br 155 (k 7 16 0xe689a8ccd9416da6c1835cd4bc7b44de2ad2b26d6a344b5528999aa822d54d283635555352db6af068abb8f3794a9a96aa09fc2ed322bda2a0a1c1aab99a9026d94a314b90db57992629729cb741bd43c7b6658db654d553250d392a4a33556a1b755a0a7ca1ae6a58c1265b34082d6c2a115db1b75419a8c126592283553454aa7) (br 161 (k 8 17 0x1ba529329f2bc2f1ba8f12a5e55d4cdba48541688cb14cb0932a1099acaba40992dd2c2a0b44b9c385adb52070e6ce2ca1eb83d866a9b74a8ac2a0b478ea716a5099229d72294c96898a7707723d5fb70e6c593657e5c2e55614aac972af1cd633b8f60d157b7413ae50e32c2db6b564a53babdb328c58cee730dd5798287679b32bd6322ccb2ac55a6c5c8dd2e55e4daec959765353d9c69a5ad992b2ed4b4385da1f165ad2b06337b2d5e21c630da439ed36c7) (k 8 15 0x5cca0857e3aaed9d73791514fecf8523c63951abb142d55756672aea669faa2dd0b56294e68db42d4a7b68a2ad29aa72a6aa27713e67d5cc762860a9cb5265ba0de6494b4514f3f0a2aaf6b326da5e8c96ece5a32b31e9a863ddd5129d6761cbb94f3fb596b5e6b231cab98e9f29c6396a31d76a12ba3796a99b74d189d84b795229f1e5756f5283edb4dd2f42e8de52d155158ed629c2f545b3daeb229acf21d771339ca9aa8aba1b76b60d77a0b1cbba7cae8ee3390f57102528bd5091263aae5ca9e2755)))))
(br 142 (br 109 (k 6 12 0x1675de96cb4fc5aa673927e65c4c9ca9a31d971f2829a82d5a331515390b598ac341a5ac6ad851956aaa7c60ad66c99a8f136d79f93f54e3f07) (k 8 19 0x28d1341c272b0d9e8626b4b3357b4a60e8989512e2bc97a1a3e89913afd9c2bd13b39dc2e5136a9828761c60a9c5b54b9aa3e2ab2147ccd44d4b98a7e94c1ed6145a1b66c5a268fabf6761ca5abf0728aa7cd88741d971353352983a275f146afa273f10ea2abf4bc185ae26971dc87554af4c49aa52afa3f07bbaaca596129c68ac2ab9ca9a6a95b5ad4b172b0aaab694eab156639ec172ab9aa5287839871ba62adaaa9572167c56c5c94eab9c9393265b67336868f8a2a8294a7e66a97073544860e6a94666d0d1f4fd4c47f064e449aa7432970747d162d86aa865c8b9255834b35af64c45155f4d696a9c1caf92e53ac7435585cb246f4d483a62a1dec8b3d8a363d9b60d96cf)) (br 148 (k 8 16 0x14262a26d541ca5aae354c132c9f23ca79593352eaa0ee438d1ab92ed51ab4d32e3214ecb98866d154d2cf3f57d5783a6eab2f247adab398a6a91328d56ad9414ceaa2e557314d59b9132ab4d9c96b13f4dd5e4794eab1ec59d3744d56878385e9726c99262917072264d66e62b553f53062caeda9692b344c56aa9a1532b6592d31582172a0b0499b2eaa4d4a0d355716a99a8268b5420582a332e3232e6250539145b5855997454e6ce59ea73358d5f55e0ecf18a6693f4dd9630513ab93711f13a69139c9353343152e28c9b6b8cd4fcfc28cc75a8b54b90e4c68268cde0edb) (br 166 (k 7 17 0xab33d530cf36d539cb22908dbb0b145797614b5ecbbbcac35326eab33c83b6d6a36f460fa9721c54d5f071826a97744e0eb569d5715e6db3634b5ed628644d45bcd4ccf538a9aeeacc1ccbaec6448457e3f394dc89cceaa14b89b46a2d9d8755d5f56d552ab214fd43153bbc7c36eeea2cde3341) (br 169 (k 8 19 0x16141d4336ca296760efa6d89f60cdb52d7b3913aac8da6db1a5e9755ac5a97aadce4bbb554b317438c8cf324db68833d2a68c1cbeb1a5ece6ab2126ea193f83c7c71d5b838a556daa3563e9bccc6a9832d13e67a6e558cf334c9314528b92bdba6697a62dd4374bdbaada491742e4bdacaa2852321ba791646297aa1224a92e90aa8a839d1194e98a669195a551675ba992ea8993f5b6b361838b5aa2a0c1eae364538db99a82b5a86abc6410adac68214ea5ab9132539615aa9e99b7582375b529d615cc2e6b4ddcc75fef22f28cac377b594e586831314e83d3cacd0e725cc8f8f77f53c439771315e6996d55c1caed5c574c553d562aea1a7cc52bd76a5cddab35) (br 109 (k 7 19 0x4649bd058d2a29ba96595614deae11e4b99e5ccc498d552119b612553746539a0b044fe7298a82173414e6ae9ba8c31ed6b0a268faae9ba660ee63cc5554fc9fc4c63a971f11a66abb3726290a3e9bd5c8997a96ce68255d4b56d5528263c7d19acb2c596961575bd6b32377a5cc51948555a0a722ef4bb3ac61418fcd555afa26ad860d6b98a3e9cd067e18f5d2eeb191a5eabaadd066f07) (br 103 (k 8 17 0xb9a7ca304fdde96ab8b7aff4b99c1c2ae0e51d0c53aae4ceeecb30428e7255c55d0e0e609967b04eb04b53ea5a29d5716a6495f0732dbaae866d0e636527e958a1a3e9721d0755ccd4c88fa5c46696a1c1d575a850e970757c97226d79996144ebad52aa68a321826aa5caa973894e828d968fa7eaba869d286b59889762531d684bb12a1a75ad36931c68aaac33314a4ecc521469430b598aaab0ccd354853f55ccb356ba585854c543969433559b41) (k 8 15 0x83aae9f0ee5b54f47d574ce0e51a7260ddc5760e4392eabb544c4c08ef4344eceab92128d1316765aae9c91e954b9433050e11a99b2cc15383ba758d262c4af4ae97ab923e90a356983d0450d4646ad25a4a35b451a55619ad944f8a34e4c1bb8a35a495b289755daa0a398af45e9f49d12a53b355d4b6835900e657b1c871de869f55d464b428d2e4395dabcd4d76a9350af9aae4c560822d464d8b6aaeb0a871917ab931557350cd9ac7e0f5f))))))))))
(br 140
(br 106
(br 139 (k 6 11 0x93a7493a8d630870dd769f176d30909738b2c5774fb2c35a1606bb388e9ba1d7665a5c58a424a99662972698a36099acf16b5199ed7) (br 133 (k 6 10 0xdd48451d5e296af2c5ae51d6735cdf6b0d7b59f4578fa6be1c578af4ba6e25c8f6bad49693a9096a6ea3ad1) (br 103 (k 7 15 0x9d4b46ea64cd28ed390e4ba0e6b9bc6093a669f41174720e2b92f4b55d2b419ae5b46bc4d425cad4304cd8394b5652e52e8e4adaf330c13e91a4e851edb359c85c96b55909555d55b5b5896682849557897588a156d6d5aa748d3368a624972956ba6d049aa9aa28b566a5a68ca41ed826689ab049d514a3b368232f0e274cdbc947297355a84ece52d2d5a31d) (br 163 (k 8 16 0x226119762953f579dd2729a671333449922d5e89c1c2f946a1996a58ce939769725a14ab59488996251a2e6a30669aaf354c841d37578e74b27f13566662c2a2aab3f56c579b307296829f336a986b2348322c339165da5c77107a09a28f28299a7d563f1a22c79b579762ce5a72290abc90d8d13b5857c1c67a59072aaad91e5c942b51075a9f49aa6489ab33320f414f92ca096a68855ad483d05334f94d57865a96ab4b95c9f94a60912296af44e0e2ec6749d2e11e2ad0650ad434e6a9926f332429ca8683d053e6f15e6c93e519a65d88eadab2aaac112f7756d07a08abcd5414c94364d7728b07998bd2acbb68a1c2825aaad1e2d5462e4bd1025cad49918a8b578a32ad2e16aaf66d7b56c8b34d3e93) (k 7 14 0x23c9716a4cab645abc94a82d709bcd6f28eb0e1769721d0717753a09074de6655c971295052f971163d9a77715f07b5a7c5545ed7d6d5968210725d2652afb412d559a6a5a1b24bd04b52bf339a843a4d5f282d196a99cd63a50483ad29fb3e4bd14366834d4b44b8ced391e438579a6439179f6d49783aaf352ce4bb2e4d52983c76d6ab)))))
(br 131
(br 160 (k 7 14 0xa2d1c974c5ad1b6a3a636d09f4e9b6b2d742d6c134ccb36e8e4e6ba98af4ae8add9e8aaa8329425ca4c93dbd435a8cf27cea0d13891e51982b5614ba94b9cabb35554fa1b2b51d4655151a182a2ca4b118256e7293a752a28a98d344eaf26d96339302c13657b1d) (br 142 (k 7 18 0x3644ea8a274d3366ba574afbc9ba8b13aa28afaeb0e60931b5a6433d562baa3abe9fa3ea5ce46da973523e2be7f294c49ca8b27498aecd49fca53149c6491f9aa8f393e8b3d4d6b51e862873551d1f28727b7ad489afe9fa5252c872acc3a7ea62d56b22c9f32c4fd9a6096aaba39534c54351c8b2accb52d9ea70d64c52728ebece5563d947678b5335b6d1) (br 154 (br 153 (k 5 8 0x4fc669822bea62beeeab0cd55a1c1f5435a98a66b3c5799a9f98244ccd6790f47) (k 8 20 0xc1334c517aa696f60ccd62b1a948c14e5215894736ccf27ea199ea39bc2c5652df53a5953cdae61f56fc5a868b29637a8ebd99e3d9b653bc8678ec4f9b6679f4a5a7eaba4d43ed979179badb54d2f58d33458acb212db45e68a5a4c5e583a5af63db3c24e96bdd1c47dba51cfac6acaaa99a5eb6f7e36c67e7c5799ebd9b7470c76e93a974c762162a2aef5f27f6155ca5a8b65d1ad45968e52d1328e4ba6cafa9a9c52d3f34c33cc93169a6edd56a52c1c48f5add53a0e39918aaf2af7534e42b48b534c4cb3ccb132af21c5599657a9d9a2d4a717a66ac46e915836b16a4c94e16a94a8f532b8559b643d4c8a13a1e48f50d6a66e642d716898e64dcfc26ea1ad4a7bca53752bd3e16a9cdd4d32bcbd272dd0715a97a9db28cd2acb950d572a7374fcf75d)) (k 4 6 0x2d46d8a2ac8ce19ea72d69acd))))
(br 101 (k 8 16 0x8ba7d331fcc729c27d331a5172ad0b4e91726b5d42cda468c75e8abcd499a6b1453a72a6a86136c5a4e58a43174cd8b2d2664c8bb2c4d98b98326ab118e53d2c67c4d3a19e85a2e60a752a51c6394eb152d1336d7b1d2ae53863aae9faf933344a71312953553a8226343565329fa395715e9931c47545a1aaa2384d5b55598942a725aabb4616127a6d0533344a3dadb662d7723ca709f23d21b5abe49e3a62e6b431a69a9354fd5e2ecd13245935535b64744c933264a79aa7e8e08f4d92e93aecc10954f94a6daf45a4774d93a2ed2747ac4cf8631ee4e33f3111d36a78b8a71231d45d9e28cc12f4cfac64c44755d36a734616dd) (br 96 (br 142 (k 8 19 0x117504a9ac6afa92ada7eaa9ec98a5a9aa92a5a824c4d731672507625051729cd7d38b5554c5334bdcea8c5a9b68ba828f14799a8245d67265335058344e7393266a086ece56a62aab892962d53345e737f2969a9412e42ca6ab511f4ea56726e99b7525298b1a96a822e48b8fab5254a3a7eafab6a9a82b4af464b74c59cdac2cb2d2cb3952541b389a91aa314eb119e85a54ddba8a745d335059a282b2c2ccfa5d0c629324a840a1495538ca8fb395d52d139584fa4a9b496f345599fbf6c451ad7a319eba92a6de1d6a2d4cd256834d) (k 8 14 0xf695b3d172acc087d9caaf6d1b22c57754ed62c7462a658dd4d9bcd3453aa689953a1943bf8a3d0ed6ab8b529e9abd058d575ad4c58dae9a54d3ac519e98a8ebba6e8b8a7506ae19f352bc859539aa9d41a6ada504a74cd17aab34b38a6c2d6b216b5d1c85d0d615a96b9494d0cf5ac2f0e05385ad4cd16a66cd54e4d4c550cbd51e6649d3118b5ad84cd8bcb429f0e29ed64c6f208ba9a4ca9a9d6b1ed3316ab58af99b6e6a0dbb284da9d62bbcd62edd)) (br 81 (br 166 (k 6 12 0x3354556496adb39175334a796a7e938b597689d1c6da173f49cb5d2e731d0d755cb6d1e733527290d0529) (br 171 (k 4 7 0x28e6653f9ccd46290e53af4cd26add) (br 176 (k 6 9 0xcf4c436cc98ead445d295a91b2d23a2744bad7324d70648a56c52a643935679b61b6a1cd68e85b74a9a8e85a82cd) (k 8 18 0x33cdd4c42f4cd9aaca4d5ba8ea5a712b2a9898c768e9a9358ba14b2aaa9ab0245e8ab4a429918b60cb18589d574ccb0695b152d27e53af66a13a5eb168a1a26bcfc52d6a3acc4649565ab3c8999ec50f29696a978e8b519ea752c6dcccd12ba1b6678ef4725d6a538db99cd5bb3928a66adaaa8a75665a12e6eb1452d2749a5ab551442ecea5d0e3a4cd5f4fd535554523b438b89c99aaac768294e2426acf2ac4ccb58eb6e7227edb56e2e56565555394761694dfc4756585ab257533afa6a474c54d62ea0845d9d5b47d5a8ea4292b1d23abeada98d155526b2d294969779ab149ab7673752161d88ec5f3e258cd3751d4394514f1d4d54157b166b91712d679766497b3526a85b146297b451a24c4a76492e4fc976b8af35c9762c7421ca757e3a2bc6792c876cc9addd13a3b76736b)))) (k 5 9 0x53442a8a9a89aac5135ac746798e3263aa6a54a52ba5da6a8eb149aabe4fa8e6da2edd))))))
(br 148
(br 142 (br 152 (k 6 12 0x12f155a3c1ccb07d3250aaa842a66a49028d2eb413255ac125e83982c52aa3290ab298acd1179793f5760e5d582b5) (br 143 (k 6 12 0x4a97ac1364b69425cac33932d070914a84ab052d354cdb0aaaa4d0466de4b68b13360eb09619c8b955549609aab5107489074b4d55a99ad1) (k 8 17 0x584314cdbc951688609b25ad9d793143556ad1b697b2426c99b5d18266da4b9d46aa1a75d605755a4c1546c3470d1314b5a3abe18b79346a62d487b0ce45694e5a8b5628adb0b47688b59b747aad145a46dad761a3aa2a68b5a2863996dadacdb16d29ccb586d64d9b747536ab2f08f3557935c5696a6ad9eda22cb5629a33f0b531cd9838b6aab07a39755a6c233d962e4c52ab61608b097b47a88aed1d79554aeaf2c5a6a5a18aa0a9b7919ea8b445a9aaa8d84c1ad667db4b09a21e6f234d87314c1a3d6e722c2b4d1c8918ac1555511795a961aed365e4e52f19a67b2c62b04d59985a99a48d845855d5d551a3d54d1a5c4ca6a966595197885364c12ce479426b8ad2e4a149ad4b296aaab360f49))) (k 7 13 0x6dab4d9a0d54a0aba5ad24c5107688b520f5d0db83b451762a928fd148b9a24acba8d9c6d55ad5955a0b583d54c15e99a1274be0e9ba5755ae897ad7412d445aaac8b169ad517749d4728eaba4f07aa913c28adb68b90b52b6a76d16b798f85560eb555c83a9e6e8bcd48f9aa9ba5f2d))
(br 150
(br 142 (br 152 (k 7 14 0x30a55d3d511472d74fa48c564d3442eba36c5aecea3a38b5b6aa49a347ad851ad2add1c2a36b51c5c628ca28cad5ab6e9f391462156543921334a35585acbb51d1d3ec78b14e46896a53b3aa33361628c68af6498d6a3956ad67d0c9c9721924491e5ddd5212c5133350a28f395a4c9b28bd2e5694e4b6d2417a8551b258a2936b536aacb) (k 8 16 0x36d5f0b296b61374d19c9ab5329a6accc54e733f2a2a9a9a9fa732f14f90a82304dd10297a6ab5d8428e6ac85ba9fe6490dc5891ba60ab7512b7415c9352d4c5091b0a1469b2cc1161a2ada62d45416483096add345611a30b5942d6dda395667d9c21c5b6e98ab19cd0c1a32f53ede4e6b69f9550c590ace9799b6b2425899a9794719eaad6f0eb52aad10c532c9666d7460b1a5899a9ad06874916a6297230ea7d25515069a0d1a394da785799f4735e7e47b6d139ca860af6d93e67d1d2731c9744c68b35962c339335ab1f)) (k 7 17 0x15aaaa8a628629aead5a94955569ae8dd2e72a5f547688d12b51f4316a10b6b1ba5ce54c5192b5a1b042aaa2d0d494ad4e50da2cb3542ba3255da7b7555a38cb3563e8994f9bcd4a1833d6aad32ccda49a26aa9b4118559555172c5a7ab66ac5c36dba6086e93556a9cc0d74b5504a0b46862daa2d0e932f))
(br 152
(br 142 (br 90 (k 8 16 0x51ca735c4d6426684c97264dd5996348599f5d33547430a3336876114ea38a75199e5798e524a3a6a3ba2ed9478c745d332f192d4af2a495552d43296aaadf479085c99321d29792f35d6844cb14b1cc8c9668c9192a6a924cd771a64c752c2aea9e5855d5cde42b47b4eb42c6af2c9ba81f4934fb6cd76cc1c089c87329d6e4c55c8dd316922e71a648a735db2c114e678f683827461b69baa308b4b9aead2baa7ac307337d51b3c525ecdd94a2146ab1eca3a9aa5cbc589470b33cfa15a5cb2651a0f47146db1b6a59470b33d2651d6d585655754914658acaa4a8f3f4cd2f8b91742cb11b55257d6568f2152e8739) (br 98 (k 7 16 0x5a4511e4dd0afa3ace6b93f4e54d56d4bae8cb1b2bc8d264d346ece46597307a790b24ccf4c85857711b2ca3ce52f8b9a38309d335464bd614e5435684f8df171dc7f33c9731d968398333c9cc5d822b454686c15846ed35391b6679a307cc93c2e549ae8a1184dd9c939665513cad25755b52cd145e4222c56c1d174cdb263533695836d1323355a3660e6518e579073c9514e53a41db2bd) (br 154 (k 7 15 0x6b97667ab425f79a8b52ccdd45565f61306bc8a726497c5ea2cb2cb4315197ac651e0eaeaaaa5a9e32687212aa5c95164a921438ba9ec95055ac11b68b853ab5179794ba1b6455642b49752b6a222ea0da543608b49732f6caf4aaa3ea4a7e29e9651ccfa1943ae9474fd43a0947a792f51d4f2ca65a93438bb34595935d57916361b4aa245d4f50e42dd) (br 170 (k 7 12 0x19323cbd334dd1b2751894e8f2429892bb495a59a15a6f51cdb6ccbc8b95619aa71ba66a64a8c5e5ec12a2ae99ab4d84525894e8659ae69ab4c76c97a668d95250b070bd215b2c4a934d1074e9b241c6c972ad5e8ad66a9a65) (br 66 (k 8 16 0x32cc9306d267ab4569328d2d25191abd0caae95a4cb3466b749088ab8902328519b269b248d2855a2e4a33248d27283a5f695e9712f4652b59a4e4c9595a117ab0de497a1667d44bcc8464b35bb752d26695a6e83c992bd192ad334b2b42a899a90b76ebd50518b6da324fa1a82d449025c907324ca32449ad230972d9192c1568ad26575668bd28499484c1335a1595bbc529e67aba9985c99ead37672325479794f83e94ae942a49021935d103ad5255a13956992652049d25eb95e8a8cbd4d2cac16ee54659ae69972679263659233c933264260921364c129f5d2434922eae982314e8b49933936446b057a51d0b0f22c9b22e926a745d9b85) (k 7 15 0x2729d37467ab569272a6ab6a7c845e9694cd074bd4356b6468a0e56b349c8f24fccb4bd39b49396e8d9574a11e43cafb39484508f246a829d0ca56b344c8990dab1608a7a8cc14be4266b76ea13a60dd521334486eadd147508c1485bab2ce76a4bc4e9b2609bb39d283647d196ea9d3042edb260ab490b772a2d21b29d508f3751824ea346c982bd1b2a4b370a75)))))) (br 110 (k 7 13 0x2b5553045ab2a1bc29ed65d36cc9a285250a60e5571aacbc97aae65a7213adab1b2f53d39aad645396a5255985d34a68d12d54d978b596a68ab32faad1c5692f4e6aa1926acd354b2c184b12ea8eada2c5c5aa2e5395751ccf658a587bb5abaa711e56952b50ad316aaa2af317978b4de55d5ad9715b1733c32f7ecda5f47a18a93269b35) (k 8 17 0x1976b0af2ecc7344b5b59b6648aa96b6b36cc966cbc3255d2fa5a94faac2d9b4d16a6890b3245ae1667d359b47272a1a5e6396a34ccb66c5cb6abaa68790d4d92ea214c15a4f22d552649f44d07d60969564a93260e650c25ad5db4a2465ae57a224b90d26c932648c15cad53a14e8babb692a4d92e46cb24a6a864f9795754d97acab55682660ea18993669a9f0b5bcb526cad21b25aa7d932f1b251ef2576d3652c58a2b26ca9e8babb552d6d1a2eaeda4b5a86a69b37d14eaea2ea7b2457ad59b35)))
(br 154
(br 149 (k 0 0 0x0) (br 144 (br 110 (k 8 17 0x89aec6aae4a1ac4aea4e51d6349d4b89ada32ccf8f88ed1e868b2d6aeb52354aedd4ad304a38f667d0c51e869bcbef21826aae4d244d4750d1f9c8cf36d2fac9791a6b154ad431d6fb5af64d97632c609536555916b83ba863dcd9f2b7562d48bd08c7b7aa30718e65c7c0fb5383997376d8519435ddac2d60ea6b6c36d4645a4ecba3d3c9382b6f2aecbd6b54c5563ab1d1e864bd6b33d83b68b593e5d99747a78a1d4c65a972f9ba9c58caaabaacb2658d5db4de68717) (k 8 19 0x569b2a8d5450d92d4ad25a479265b9666ab911b247f522b5691e539564d92a26cea42a307d499e4daa9691b2b4d55376a4ca554aeda4c9c89042d55aae9592a5a93659a8e964658cd6092e16da1a6ec119a6097a65adb07139aaa3ecf56de4d489dc8af2274ad15234d395449956c1d6925c5ad36aa7d1b2711825357a117b4d55416a4a9364c9644b4992c8af58525e839065ede55a182b49b35520f4f44e3a89286aaa261af0713ac133c1f583553656a15d579a654c1c5e68689a3ecf305aa47c8f9ae35c9f31ca33e94f075557ab918232546478b6c7cb6c4d43b5841d93615633056b431073056b134def21635a6f34344d37ae8aa94736cf25c993070c983a24558de2ae8e6db0427d4754d934da791d1f4cd5355d19e8e95aa6994aea5f574ca2ec5)) (k 8 17 0x66e726a8afce63e97de5916142d74b18ab4d7626afdb447e734106e99e60d1d2f9c8c199aba376a233d8f58d5f2eeb4af353a08b5335395a4a8a662e4c933569a0b063f612a2306c25de5f552aaa8afe51d5f36cbca7e6ec4e7227262b04ddb0d3c658b5a9ecb89a96bf83068ea9a96b499f1345e722d65f4928aa599a3258d36582a48b12a6afb3d4b9c8b9192cd5245ca92c11326398251d465aa97396ea7f43031e9e4cb74c518a5ea16720b9b6ce5451925ca8b610992be72c52f25698b51133550a7a8b1a9ca83494e95558549292aad045b56131672a4d3d8250cb2db4c50dbbcb745155d316f25157208b62de462a76723156564d8463ec3710b95e6dab0d055527234e8b495a8b531499324b0983492ba62da59b07)))
(br 156
(br 142 (br 131 (k 8 16 0x1a64b95e25936bd83594ed1a58cb5ed4b4fd1c7b0b510ea718ac90c5579a65189634cb747ad94153e96930c5bcaa2153b3b2f9b52d4f169b3aeaa5dee8e12a6296b47c194727eeeab0bc90f7d325562acd332e8e52d4324d3f5f15645a9616ad12b6bd997792b6bd9975d28a5ad068e14b578e643a2747378a9aac7b5eccb51f662d4a7d0895374b53159228f5b2b7132834b49b3c66d7362ccb52d9254c8b5cccb52e8f2f0629835351c930ddc18dd695452887660db3499be9e0f256d478989b9fa4c8998e4be6d6a0b96352b6d586822f495142c50ab28ad5a2db) (br 161 (k 8 19 0x60aca6ad1c6e9b3172accf13a638995a8dd2e58212e65d1cbdb3d172aece3053f0af31c7326e8e3da2e6795767dd93f304af992ddd68cf3744cad4c709345dba62a925cb073e9518a15e956a98279087a395667a2e2db3f33cc11263d93e67b76ea19f4745c33caba3a2f271263da2e5599f674ff76182b9524d113eddd68bab3c97292c14fc1ad263d99e31d3eddcfa8cba9679f98251ca716c2468e8757c7b10e49c5c43a7dba2f2dd93a43d1d9eb113ea3979315495b59e5256d60845ecf47524cf5c45ae8ea4d4d6d0d152585a3ae2b5d6dbb2127eadabe6e99f4b) (k 8 16 0x4cc6ee14628cb355a254c6dd9c3c8ce69cbd334fc5cd6a99d35516ede460a9aaea825455d9f8659b7835cc6e9836ba38b391eb9d1c4b9826edae976d1455c56957c6db76f21b6dd2cb3f6898a08fa3abe1af6b23e96b519e5accfa6a96afccc5a9aa5eae341b694b505792cad1c2c7c52d4732d9e52d6bc2ad212b412d4b9544c56086addc67e15935a45055a5a9aac11a25aa5e99a96a8b762761049a8d93a3ad63d84d9a7474f93f4cd4b51d9e2b48f6dd6c85a8e51f3e51c93b393f376964fcc10ec936d8c1534b5ab7530a36e982ad8b64d897305565d9974709f31cd1c2926db89d3c4999e5ad7b344b56d90b33d5fa58ae94ead0a14ea5468d944b99e60b146996b28c8f4fd26b589a2f49))) (k 5 12 0x45cad91f6798a2b2cf305174beaa25f5544e9ad52d616b5f6aaaed0e2eaca3ead92fa3a9add))
(br 160 (k 8 16 0x549326c9826697a2a4d9568ad304b23e89be04bb19e56d54bd5c8d9ae85697b790df9120e5759f5568b55491494ab2a5a99916556d24d9aa8a9365aaa2d34304d55c8cd68907aa8d532d4d0db68ac2aa997079391fa497d32465e3d1751e863562614f59d4383dac56d436a9e4bb0b95adb441ef22f2baa6772d49b25cd542aaab1eccf36e0e6582e55f072aa5cb3daad11b3aab2a3070a28eb56155536e0ec4955b595565a9b4915556caad3d4b839aa5469b13908a2b2c89b5436d13aad34adad6a6d0e671d) (br 142 (br 153 (k 7 11 0xdb5acc9b0b0467b2c4f99ed50aed1eaaa68554fae3b372f183611834da8c4c57d5351ec34f16bb08add54a6ab7615b712584c53746096b6d648b5305726c95d51467afaa3a9aadd46f2515755f46ed46e343) (br 159 (k 6 10 0x2975545cc5a96b5a2f492a25397962d5158ed6d9b1e64d0c65a0ea1a8a1b76b2d6bb9b66bd3cd1a8ad31f) (br 151 (k 8 19 0x68c1da15dd4d3042d6993252260b741b343839ba60aeea6db426ccb36d5352c5c99d316f34518a5ad79a29ab518385c99307224cdc28b5d1551bb8516f24c99291334c4972b56e8a745d822f29936c5db269b6115133d4dbc85e60ec9aee60dadb3297474c9726cd545e6a2c3adab3abb6916ba38d15e5510d1a8b74c1a1a9a2a2a6d0eda0cdbcb72dd534cf1125e5b94c94b536d26cc1eab211b65e4d9aee63dbcbce16d651d6fb9955326963054d18aa8acac918759d73cdb9665d1c19a60abcc76ce0ec2853933516edae874929a2f2b095daad1ea229cc15455d314316decda64d119e60ad69313) (k 7 14 0x14d304d51516dabe36cb95a549a9ae7070ae9a2c9adaf6358cbc78963794916aae9935b499515857b292c29837d12cd3a0460b2556292ba975a28bda8ac0df575aad6d715856517d5c6b7518b869d7599604d9304adaa6aaae6b7979baaba53d5da6c84ad95665d8465d468f43)))) (k 8 18 0x1ba60943a2aca5569a376932b16b5747d2d45ab44c5839821728535415e85c285e9728510e5e925b12b6aa4ad376ab444293710a60d64c5a0f27aaa9c4def2ccb125492baca92b50a9d6527a18acae343aaa9258cb1d75779bdd450d37ba9954a8baa04ad1b6acb44bad76aa575713e98a2866da6f79565491a4a95adb5ba50c649b6a3b14aa91a5a8b52f2992e58b072d62ab07a3ab2d51595aa920d55aaa359326869582bd0731d6753d0d5514f4914e6acaed6172b5ae95952cdb2b26dcdcc96254906a97b79ac96b37ade64d0d2b68b768a37507524aaa9295ad450cb54adbaa4d769b2f1270c3c9ea6c15b68624eb6d0e5e056992dd54686bbcbe8a28b375945158fa1cbdab17)))))))))))))
  · exact (br 140
(br 106
(br 107 (k 7 15 0xbd9e49b4252117741cb34da7e2cc83c585b20e834de7627c41adcb3166a34eed62ce16b513f51a168513e859664d96b20c5b51a2c6293b26d6e44d214142c53d9a905408da909f43e904908e24d16651936d1166a15aa744e49d4b51f5287f0fd1f5991f2275f147379faeca488b898e29b97213c9b9ed412f506264ca2c52121cde1031d4f52d2f4f22f46d4b51ac1) (br 103 (k 8 17 0x4fac52112ab3276adadc4682da4285a8d068e91d598a35b87b1ad734fad4418de1ec6b42ee67f0dd1d51d5a93e23ca341a2c16d6e4ec831169f49d6a9709f5999620c9f5896e16e41ce49d9174716f1d0f64b9169f5aa745894a4585092a7519d474749f59841ac4a127ca54b85094a4bced8b16d6ed30a325676458a32d4a54b4b222cb9338aaa269d4f52d9c89dcd57d2de3a2768996c8ba3b044784a9d4a120f1d5993e529472949f58982cd) (br 131 (k 6 13 0x4392e4fdac4f9738b31f3b23a4fd4544c3dac5215a827f1d94a6689a429e9ed3b6cadc8e8b12959acb1964396ed3) (br 91 (k 8 16 0x4763e47b049d14a59b0aa322671cbaac25ec9c54eeb138e91db1a8e57d6f1fd0644c21a6d3f5b136529821064fad52e6c9a78b14a59ab625d1e146a525c4e9464bacd5b26d3e55c8e85f3393e9705927d6282a26d39fcec9f90620c9629437a3ed7b0452676b1abeabaa6a1da59327643d6c34e7657ec73f3ddac28c9b9f85190e4190269cb50936512274c520d2e25c892f6d22753d23f2d528b14fc8928c8f34c9d1029760aec5d92e56d052853a2273f0db69485a6cb) (k 8 17 0x1ec6704f3daec5ac5328d6626d76339bc830519a6659d4de5f1720ea33c2c5b26d66659771f09da4f3f485762f98c588b12959a51d112424d86eb1a266f1436ead29fab73706e4dd7c444a556d3f9da5d7619a5ede4ada5a9fcdc5896a9d12f2151889b2c514d99f92e1f6d26eaec1b4d99fa226eaf441942b56997758d5b1575bd3f69a6e4bcecbbac625e76c59aca1aae4dc4bb186e34c974de76bb1a6338e65d87b5aa6d669f0a326d76699663a906294af95b9b92ebb0e69d8d64daccbc966a34f9fc2f81f8f6bb32e3e2e4d33f86b3649728c0f737374d325d4a25d324eaec28566449babd25a51ae46e8cd1f53d274dd4b4a352ac53e870ea519061c511136b59bc835d99616293aecf6319472051109b44d765299651d7c51dcc0dc9b44d76484d9659466f20d3e8f)))))
(br 136
(k 8 17 0x9d15f9c9b38717f3f93ed32a646b04abb1a9c851d469d13abacf68a4e5824f4c1aab14609134ea7a4f49f5ecd4af91e23d5fa985198f454693d274d328d134fa6a33cb3262ad966bb3045b92e6b8fe478b356d3e67a8c4799edb62cb4a9a8e629631535e98a59d1c47abea993ebb262a3a84c934ccfa28ccabe4e9a6b1a8698a6745ae8c533d5b14534d3e34aa74763462dc45298abb9e84dd2a3793d508b333da662a7cc6993ad0cfa269f5e98a60dde6acd2b2b3a7a4a82ee7a9f57ccf34e7217659d76eab489ea766a1229cabaaca7a9f29cdb0c59e95d899b6c734e5a2ccc52ea27d4a62a6abb668539365e9668f60b742553a2669dae922b485c94e4dd5f5d9469f2be6f276af9fc8f34c2e4a76eaeeb4dfc5198e6d996cf9c89ecccadb0a576ef3516647ce5696c899a6a9891ebb2cc9aa92c533d9b05)
(br 131
(br 110 (k 6 14 0x13b4793ecf214bd29c2b64da7c832c71d5a94323d4e50d1f5c89dd8d7ac721c5a96223c7d53992cd09d2e51f6390e6588f53b049b8dea1a7e8f99ed3) (br 142 (br 102 (k 5 12 0x15d15b54d47a2aba5bec79b70c9fa86a4a3e9adcc9da7a9fe1ca1a7a9fd7cd3) (br 98 (k 6 11 0x304d92e6b0864b3ea6afa7ea1ce56f2126cd8ca3b22a186091a5c9473f56d476dacf5d2ce2f67a25db745) (k 8 19 0x9ed14ba9629ea8b352266d96259479364b1264a1ce8c934cd12e6da594d1aa860942699733f4e49fabe69d167ab51b22731305927cc73d8d64dac4db5a9944e55d9aa8a44cdb1b230b1a58e746d9949fa72a2cf434cc9389a25cdb4b6d756a6d1665c982688aeb3cb9364d3344aa972c15a9d4344ea4e55d9aaaa5556154d632875d182d1a26ad94e5c89edd53538b8b3f16289a7b395a9f464b065c982b39623652936d6728c38ac56a8528aae8b1a8b3b47d294f56a8d15f54d679cadeb1a12a291359eba2bab48d3a2ca4b293a58cd4459b739139609b66999f3d27e4f99f3b5aa5427aaab067e4e9474fd354c42d67ea3b6d67ae95351d4347c8f4fd5f9c95d6d494abad2a14aed95b231269b3a9ccf56736e8abd))) (br 102 (k 6 12 0x4caea608d2a9d54b12769b8469226f34d5faad144794e678b334aa65142468b6d58d1cba9af57d37a293726f4552a7cc928e2d45393a9916ac6dd53e1a59335) (k 8 15 0x3652116a6ca425d11ecfabe8fa7e234b1c68b7bf9aec11a69f93e712a6afce46998e505771aeb1608d72e6cf324d31ae5d2524e6cb5d146b49b61a76590962bd0b11a541a39412c5ae31cb922cbd33d3f4fcf56a4855d3049ca8e4edae56c6b22cbd33d3e64ad53a2eec105711582326ea44cdb9c962b527b0952cd451c714e5a635e7e34d5d27434e426dab2bd9ad144853e2f49da389d2f6726b84db3e9dd1c2d5321aae25c58dbaa7c4c5454cd434daf66d8cbc595351d5789ce4af95f4ee2616d5fc8972d79e95f25cb524289aea35c752ea7260939264c14a8c73059648529adcf6aa16a458bb5d2eb3d2f458a5c2d53e226d1972b56b9929d13e6bb1ca39ae58b066ac5))))
(br 101
(br 103 (k 5 9 0x3149d08d2758a96a94a726a9692e5c94e49d2d4d54ac12dcdd) (br 91 (k 6 9 0x2c498ab7052549ca124ea952d25a2752d9892d49eb62ee7ec52729090a2952233a7e2953f29cc94e89521d13485a6bd) (k 8 18 0x7b20c518f66f0c1295371f0f242916488952f5a62aebb2c4bd6685d9bcc720cd31052f24c93acd485764853d3357a5c92f1609bb34dd47562519925e97237bb9090a5326a699a8e9f9a7392a76b0bd69abf578986993a20d4666af49907929546b92fa7c20aa5304dd8f91fb787b0f24593a5bda666af4a128c2f56f9b906a511f9a8893755ba394ab114ab94f8de870bb438be1be260debb295360de89287314e43353e4a9a227d3a4cb746eb04a563a3c22693aecc1628b94a82ea4f3d048ce67a2e9b48d275350a39ccb54a27443936bb23e4fae60a13e9f841a7491294d11bd0e1ba4e47936bb305ba972d699a6ead8cd1b6dd0bb37a6ebd9f8d3262528f69fc4c5f17a874f95b55cabad76f24f7f4fc6f25d1ea7)))
(br 96
(br 171 (k 7 15 0x175564952c4a3d74c904dac541a3cf4ae87b2ed3a588a3abeb7a3ec72cca3b3cb7067aff3b44cf646d54bb9eb1428e52b1cbb4d420d5f15e7b552351e272bf92b3d5563e9f8834fd4ebd0d33259ecd0c747a3e42e7e5bc934fd4edd) (br 176 (k 7 14 0xb14a4faceaaa62d757d336ac9095653b5558bc495b4fca31e6a6b298b1b5622a62b9268591aa32ca85b6c6bac58b2d2ca595b55a889aa88fddd655066abd083235462544d588cf57e262cac0ad2952e4ba88b58a266de2c23d2a274b13eb3a6d13b095a92d49c9ddfcbfebca0ab69ddbd5f47d7a21659a8c50cb6b1a16db2bab162c74bf8a723edeafa7edd) (br 181 (k 6 9 0x11362d634ecaeac6a9cfc5e67e99d7ca3a669faab1f25a9ab3c58aee648a75e86bcf58a668b53244a93a9734c69b5c9fa9e3a34dbb43) (br 186 (k 6 12 0x715aab65383d9a653a82b54ac74a5334aa99ac523a63992dd15357d3b313555265a5252d9a93f33d1f57e3a47d3f29dbb39) (k 8 15 0xb9c75554d53d25a9a8952cec58eb3c9d9639fa3cb1aab1f23a4b90e6b8c52f5354756e4d51de794947d7c53b745c8aea7ab59a93f47c9fa3e6b94f555e89f99e8fb6cc6a733d19eafd9e3a26a69b3c876688f47d3f29dbb43167a3a66a092d2f51d37535af93d57d539f89faa6c52172d4d59e374cd2ba4295d4c5394f58a4f56a33ecb1d0c7afa3e9f99f35a1e4caf8caacaaa90b5f33d1f18a9d9691f5e96958d3f5055d57e3a57d3f29dba2e4aaace6dc74aaaf4cd11e8fa7e53b76878924e67a3e9fabe24f3d59ca4ac51396889cf57a51d5f9a9474ed3328e99acf694fd63574b3aba9fd4d5f8e88f29dba2425f12e952e4b2962bbcd44785a9a67b1156e53af42f5b649d3f9eacf1d13534d9ecd11e2e68f53b76877f)))))
(br 91 (br 171 (k 6 12 0x90ab36d6355d262ad99e2b69f62565be965365094845db689baec14414da4a94abe8d357d3b4519e554bb4e60b3d04fc153a4d6ba2768a0bb552b6b5d1d392ee7ac5069c85599a8d34fe7abd) (br 176 (k 5 9 0x5b4bd162574bda2b144e4db67a62b4ab71d1365dab64e6faae93147e3ab6c148fa7f2d) (k 8 17 0xc933e0a9d20aa51f4c4acb7d33a9495d82cf45757d4f712245324c50ac50a9cfcd39e9655066abd0c734e8a2635d5a8afd6cdb4ed9d6ca131d11f5295349cb158cb1c4d059f84fb26afa3ebb4c4b3cd93f25cc94c4c7169528b14167e5b56720d1f98aecb3c599e23e58a82a52be82a8e58a8258e3b3f4c44b56a51d2d49d4363b3db65a44d52d4154b7f04256b6736e3aaaa5a9ab3cb1aa73f9dce45753da18aed0cb12733d62aaa2864eb156da298b36d3b968ada74a0974ae9f4c4acb7d5b60a06dcfd3129d5ba1ad41935b136a7a1a749d9b62beb5516b6958edd4a186c9bcd320c963149aaf458e7e98c744fd6a4fd134c4b3629725e93f6892d4159e2773f6c8cf69ce4f6ad8a54c48294f3f23aa494f4356d7611daeabebcac73f20a96b3cb29628ed0db76b))) (br 81 (br 171 (k 5 11 0x12eb9a7d3f33d5f24e57c8f5a49dcfd31216b5b3e0a57d99a289d575215b66a4fd7b39) (br 176 (k 6 11 0x169212b4d7c8f20a9a97b3f2d2a2b3cb6882cc5775a49723a96a0a62b3f3e26a96a0acf5a4bdbfabe2bb054b67f39) (br 181 (k 6 10 0x12e9f0a7cfaee6bcfc51d9b37ae64bb3c4ff3e6bd7c5dd695fd3e5391e4153d26ac6a7ac54b59e08ee0ee66baef5d54e7e19f4fa864796d6bcfebf39) (k 8 17 0x1532f7435cc9d917772e654d739c95b4e54e2e6a1b6d3b6bcfc5ce7eb39fc9ca3c37ae64b88eaaa9aa5b3b22c62b6d0b9cb3c4f8b4a152e6b8bb35c915053225c9f5a4b31b64f99f5dc8f85cfe735f139a9b06b9aee28a9aad5053154367859b3cfe478d727d69224b3616bf9d0972ce726bab656cbb35e7e57cfe478a1b6d0b56d9f93166bb8974e6be3f91e2ed5b1835de162d37364d436da77399f8a2a0a9f9bd7325c2131d5a93a639629691362ce59f895bc56d774f8b4a5d1e56d0b9f89d9bc976784f97aa2a6a8289fbba956915d51d436da169daaaa9cfc4d52d9d8a56d91685b3e737f17612e9f4fc8e93e6bb3cf60ec6b992639665f1c51dcc8b9cfcb992e6bb3d4e33e821b664ad5452149fcd45a98e9527aa2a94554294e8fb0525a27ea525adb4d4f62ff5f118afdfda3524bbcdf0633d314fd5f27b167375)))) (k 7 17 0x7b42e7a2cc9d16d7b1ed3b6e9219a9351ed0b8eb3c9b3246794a4d966d736c8290e588790c46742536c59054f51d85889a42cf9d8dd2133d6db1c27a89b3c9f4fd1f6e89aa8eb5ac4874f5138e85a9fc9f82b4c4e93d4756a26e6dcfcb36293f47d4abb))))))))
(br 130
(br 155
(br 91 (k 8 19 0x1764893a5a9ae6ca7ccb50c565ad4fce42b6369cd04b125a9c96b2f09f3545198f815b4bfa5f3b58ea24f4b93468a444c0ce53358d3b4bd65aa93b594b0a735f47c9da8ab6cbe862e4d14f683151ae898d744d7610f152591522b7b2d96335e364b997931365b57665ade3fb1e8f858d769d9976d2b65f310d71993ec98d73d9264bc28c963da7d319d936b306ba7c9da82d52c71b32ede222a1b5ebf5b286ad8a3364b1d0d416d85a8b36cb5cad1aebb314c94e6373f) (br 107 (k 8 17 0x27c28cf6989b60fe439b6a35da17392724893a4fd395aab4529921326dae4c92c5464890e2d536344b92456616a589926da8c8726cb34e8b36c85ac555b2cd8e2949906f59ab76f0bcada2a4f17760da356cfe6dcfd771b18e6498a5c95a428c52b5226c8a52cc21ca713ca33da3652a636f079604f6438de0813fa94b3bfa8617d7d77111155c840b1ea3ad49d5989d23eb30f68da875b5d95b204bb63e7ed5) (br 99 (k 8 19 0x27c5da8c6d89d45485976b351d7c2ee5ca62a373d7f3d9b74f27212c5cd4f57d4a4c4a7a3903394f82c69eafce4de8fb2c2cd76518b19bc631ba852c67b9d93b57d73858bba7cbb4e57354d972f0c52853a4684e4bb3d9325199697b155511aa16845d99793528b93442e53e5da72c51429eaa69dada46d562a4e434996429424daec50a9c428aa8aae5ba1369da7c4d9b65f1fd8f356c9ac74f2732f988b1a8f3b2ed67112b614a8a9f572a49a2126b926cbb6e88aa7a7d524d13748e2e53d17315152dd3585dc555b1964cb7542272bbb365d899b1a8ea5176dd2731556d8a1ec339925d9bc9cac6648fc37cbc42c939c976649fd671b) (br 83 (k 6 12 0x7b9d9377f3f8b92ce9e1ec90b2cd94fc442c4b32e4b53669f392766487f73c674da166c9972f33e3384d99d9f9792f430a8ab5b65d8d99cab73f) (br 67 (k 6 9 0xdb32cbb11b1ed767f0cb15b435d96654c7c32546354d912f494c53d3757628c9888d5ca7a6eaec27546ad2c5969f) (br 63 (k 7 11 0x9d8669fc6c9d98c7b15a549725d9a26c8d93258f889aaa311b62844d464cb15761edba16a5d992a36c91128d9a112bb6cc4a93a549425699b116aa7c4e7068592632462992a32b456b344da2237b553eb3) (br 59 (k 6 13 0x2868d9bc8d9773f32d1f1b28899a3d83dc4411c6f2849788b14c93644091225cdd88a8ed55d91b09d6499a6acec20ccd3d97c7344d461b55d33431b751312c33a6d969f) (k 8 18 0x5697258a8c9d2d451932599768d9ab3f23615e76356169f936318a32d4d16d97d1f03d8c92354ac50ad64acc4bd8ab52c54616a64a8d725484cb1442c9d51ae5b26e864a8d9a66d8318d3b5ed5b1ec8d92d4726daa3351b18a6c88966a649c85092ec588a367b17f4be76cfa26a313625e2258c5cced1326c4bbe8514cea1b749756e8ed55d933364cd28c51552315b208d474f0bba0c631becc18c831ec6f9f1466c92c5499a999471309e4cd769b65a7c314d5325466c9b626d134ed762b4bb65a3e28c29264ab546cd374d909ca870b4ed5b51b14d52229c862c45393d9113650a44c9b6a9494f63644d46bb1465d8462589728e2619c794db2d3e6f))))))))
(br 143
(br 106 (k 6 12 0x141bba7eb1936bb162d32cc226bb26ccb4098b32c96a3a7c4d976b1a7e59adc4853d2e4a92cccdb5b162ce162ee9723c9f65b3c8a99ebba7ed7) (k 8 20 0x27cc5af65db4cdb27e52b5c859b6cf0b1ab8cf8ce4b913abdecaba7f613d88344d435d95711326eae7b475b62caa1ac26b9ec4b906bb15ab0a5ab1476d6b715256976286bb2c458a646e8f69892e52ab471136bba277f193892262955a62963751b28a963614f943294bb334d95acde02651640ae48913a52b74d14baec688de44ab4b13350e2c51e1a644d9f549b3692664fc5434cbb44eaeb5a67315b91d51c43aecbf9335ac6720eaa4c4a53768e1068726d135dd5c98a2b6163851ce689a5c5b67b2c5d8bb1bd354f841902648d352a7c6f18e87658dd1a6a52cd5a2ec599762d4b340915374bac7a6a52b1d1e2d68f32d9e3642b4954749f20da6cb16d8b08343ac689aec5da6d6f2f))
(br 137
(br 106 (k 6 13 0x12d56d7717357d6e69cfc5c952dd0aaa824fccd534fcf62db164f541476b62dd96cf15333d3f96a72d7) (k 8 18 0x19f2d4c467abe8eccca993b54d6313dbfd1d3e4797736ccb59c5056e65ad74758cb5b1665d4d9e14656ddc65b3cdd19eb49bb1d30ab0a7ab4cb69e10b7f09f5db17931369d9ec8f1636d9a6c5a76b72eec9ae6a39fce46589d544544974fb1ecb989319d862cdb9f91f3153e73572aa3591e34c852b4a723c5196ab4add4a2fe5391ebb5af26296ee2d469946418de52a6a9f1fc53a1c8f13a5aade620b769cedab16f8b9f88f6bca71762ed3b3789ca624fb2cb769a958e31c8f2835d335ba1067b11f871555bb4c518b6cb67cbc576925a6aa679ba31454569b8992a3d24dd998ae9b3339e8c2ad26e99f2f9c849a7656cddcdb5a9f2aaadac6af95da7ddcc2ad2679bb2f9a93d344b92caa9a9f5b33c9a9a2b0da65a2b44f5555265e51d9f3928ea9b3427b6fa9cb66311))
(br 152
(br 136 (k 7 13 0x6357d2b42a47946afa56a7b4505694244e25522a7325c5a55f6929d15751569aaac6274dd649ae14ecba7ca1cbd77150cb5cc8e3792e314dd29c53a7ac7979673f91e0d758cf635dad7b36ccb6786edd563a7ce451d3b56d3e2e76f3f8c75a54547b1e51d9e272b1a5c9d192b1aa69f2d0cb6bd5b4fa5e678ad326e6324bb31d872d947292a3e1daf3789f33da6cd) (br 101 (k 8 15 0x19c4f2c42b4a76998a54a5c20c9734cbec709edcd8bab977a197399853d0e8e18e8315a63962d318e69a5e9e9f0908d34290e53ab4c53349c98a52b1e9e6f1626289cb1cde2d854b1d064ba3ca385493a63a5c5b20d736ae9f8f16e316bba7d4f0a52ed3ed3ab9154b6c36f0b6b98deb78c92ec6f043698dea516153ee6a1cd53e53d575bd8730f8b10690a737354d8e274b9acea190ed313ac75bcbc2755a22c9f5893328c4794e5191c568dd2b6725b04ea5aad4e5473992da7a5d52cf) (br 151 (k 7 20 0x2eca515a589665d9a22ecb12b59a27d6a2d4e23da9c851763254ea30bb53a3c68daf29d4f14f7320d1e298b994e41a3daf53cce3886f29cb59374f295353d840a6a52a3d0a20d875cd46c714e5191e2d858d0669dad353d91616c8bc5b3cc1b46b1a86b3b86d78561996359cde63d6f59d9358d0628c7667d61b987bdd8d32d4a32c6835cc3bcd9432d8c7c58c95243b29cc5a0d635d8a331d36b7) (k 8 14 0x34cbe334d353ab466972628c551a7c9f8ded730eb99af8f10b1acdb238a33792e69b3c2d54e6e9725ccb951d3c2ed4e6b93e28d9ea7a3c29c5f1de7e6b8a34f91e9913e58cd35ce7e36d9e5bc8f1926dae669cfc58e3c3db3eae4fcb1ae68f63ccf064a773a2771a28b47566db57ba8cf9ae35e7eb79ec5dac51db58c95149d54433e87154b6c2b70bb37573238d731d064b85bdcc5bb4c9f1a69716aab93251a9cdd9f94714e6ecfcde32eb9cfd673f8d747829cb327d5242946c91495195ac509dcb55151b1c59962265725a8f62e4b12d50a63b4e9e29c85d24db172a93743e8be399ae66d0ba4a8c3dadd9f39))))
(br 164
(k 8 16 0x4cd4a31976971335070e6f5cc54642a09479ab4c4e52e70cdeb9a6a8f272b9a6a0cbbfa5d3fbf0b52a4d39c8c38ce6f25e6634e6acf15d5456569ae65a51d64d6e4786999d9f538d342d9f2f216c395575d875ce668da5f3f1094e55751435e8b5b9a8dd8ea7e97d7c4bed6b3abea391b57c8ba792f264ad444a7a13391714769ea399b9dabeb3c288dd3d332aecfabf854b8c714f4ba3c470b7b095a2b6726aaced223c9f2af8b4ed6f0e1c75738d9aaaba234f2235fad8a2a746ab029caa499c25ba1a71b17669ce427d476acb5334bc62d7f56c9b5991e26d5b62d8ab729e7e314a3acc4fd3342d664cecead9cc5a92e5155d4e8be639a78b16a4bd355c51d51ee6418ad13ed569d3d9e2be69cfd530c9ace9e53d9e5cd875bccfad8ad264b98b73934e7e51d6753e771b4d45b583505664e922d5445af3d)
(br 167 (k 8 17 0x4e455d0965ad66dcd53f4bc51966679ae539224e93f13d6a6f14e6785cd54d1b991c4d53f53a5e5b15d2e4b5275393663a9f9515745cd0539274b53664251e6a970b9236dd55672242ad07b4b93f1b356769fa6a33e5ed31ba9aa3a979af5f2d2a8ace3557331ed6cab1242cb1d28859ab6b59efa35eb15acd542e8e1a70b2d389ac8a895b1b2d633d465391e2e4c56595b393549c8c7bf9af1196aaa0dd56a8e2cdaf1b9d8c4c6d430dd4fd73b5a8ab8ace34d3f6257151ed24550937569afce435562568569970931da3511695bcdb51e36659ab418e9156156937446da6cf08357cd39c95aa563c6295a5c9526cc454197911565432c5414be6b3d) (br 170 (k 8 19 0x9dd5cd519eafce4a297354d366050e5fd73cf8c7c59519dcbca0ac2a2972b492284c74ac91184cd42a2afa7ea38a8e64fc51b369f57c73848d12945b99e47b14c929ccb2e499a6a9ca42bb3c868adca732cb911e4faed0a2ecd716ca733d1624243adcad2ccc90dd4f9ae53aed22177334ed3921242cd52133d2e15a9519f5b29ccb27e50ae49aa4297aed3a29c326669f23d2114f2f2669a9774d5634bb3d524755f1765b94f2f17b474f645b3d3f6993f15148541569355098a9f13e871466594e8f17334d5a519aa62b3d9b43) (br 173 (k 7 13 0xcf06fbf98b5dcd7af99f355449ab0ea8cfc4fd2eafc6d1d2824f89767c84c38de2b29761efe5b57f5875e9a93f3b2be3f93e23a9aa3c63d7c53cfc9f4d867a7f3346c56cd4b091b4cd4384a7f1dc58364de2d8b9366e64195996c6d434445663688cd5ae2669ac4484b0f5750e773d) (br 176 (k 7 14 0x455695c9975f1bcdd23c4e9725394669b3c29ccfa2aa2a0cbd3f2fab6aba6e95fbc95f6b57d2b4ddcba8f3513e97ceca1ace2ed712b53927381979512f6a8d0d411c1599ba679a3470b98a99f538e9394fcaca7e67d4e5a3651528f815666a34daf1a65b95aa19bc6aa5a3fb3e4fa5c84b76773d) (br 179 (k 6 9 0x11d505390459ce66cf57c545455b97353cbc9d96e6b9471fcd7af957b78b4c75394b51e2a31564d692ccdd9790925ea967cd335d9f3d) (br 182 (k 7 19 0x11b55d2f2125cab4366a2d530a2a4afb1643aed7135e2a51cd7679bb110376bf095e569a2abaacaa2a08ad4f462d7b32c6323c69aedad4f95733eef112ef595066a66cb15dd41566368e8a8ab2aeccd4123e4261daf33669a7e764cd65575874f4a9c8434d874755a9e98b515065f43) (br 158 (k 8 16 0x19dac9f446e12b895388973acb144bcadb5a8e45a36b350cafae6b7ae2b4939a9c74a392d4cd43a2b02506b23655f51e3a5749cd1463c749cae2a3d673e544a8d1465c2485a8359e39cc374b34f8bb3751e2a68f294b36392f2b51d6797113f8da5f392b416f3fafa86a0aa71d2f8afa5f392169f2b51d39e2ca98d32a6a3a0d3e1769f4ccde2ff533f90951cb4ab3334b45a6731daf96923c7fc79532ccabd14dd4765e0994ab14dd2e4d52a4bb27cd329e7e9b0b4a2a6e9665f1debe31cde3f91e55c8f1ff1e62ede54cd1d14dd2a31d97a1c679593567e2733faf8b9514b2c7535a193f33cd5446a6d72d62b4d78da6a8e965505594455d4f8ab9aa88dfcfe0d335efe8ec5569236b3376de575655a4dd5065f3b) (k 7 16 0x8e95a975cc99a3b5f4bc69b3c334bb8aaee679574a9872ec51dcd9b16c38a5d5f2725764297a6a8ea570a4557733d962be9f99f39445215c9214d51156722c50cf57e669d8a896ab8c75413365ec2b44196975d99ab9935475a64d51b47539af85ddfc5f6bd5f37b1e97a7e27c6f63d2f438cb2a426d7697478999229f4bd3f53858d2eb9aa48db4d9edd)))))))))))))
(br 136
(br 110
(br 96 (k 7 14 0x12d484b7a45332639f242325224f49d579785566f2126eb99069155e9e13ccd16cb9d5d8d20f211329147a9c478f626491659362774f2364d9232f10e98a3d6626d7a53c53cbd72c704d95abb31cb91024c9263da9cb324259ad23fa7863abe99accad29cde29cad2cd1e97) (br 102 (k 7 14 0x1369f51c9b88da38ad94f56d3b9ea6e989ed3eb313ea3b2c5990ac927ab2a625a5219aa5aad2124c942c518a488fe1fc91599424d8a11e44d4f234a9284b2c4699c854f92d25b872275f1365b4795a66cd34b44295a99cdd4ebb) (br 105 (k 7 17 0x5093924d475c86726566c71dc18c9921e5e3fa9c4c53746d8f3fa5c42a262147b22c8326c895e848af5961dd492253a4b5092749132d4a4c8796394e26e794856656a7c4994e4895a4f897a8e9dcf5494c566cf) (br 99 (br 150 (k 6 12 0x13b97a426d997551b6c52cc2eca72ce12348d1284bd3c8a1314bdc4915ac9553146898a715ccf42669d3c9399e9b73112f0fc6732c8f5d8912149329464a6d7a3457313) (br 132 (k 5 7 0x13713a50992bb242c51594cd1b9eabaa51559ea6eb3) (br 138 (k 5 9 0xbb4f49da7a2cd615966e2e4bb2cf0ecc99cc78e24dc68cc5764ec5f26d4e59a74a1a7b1b) (k 8 20 0x4d44cae4a51b6bea9cb32544d44d596baaaa7a2be57efb3d55535596ea132a51c4695d465254c50453aa926292a34d55354e84eaccb92f47a55535594aaa923298a9aa749213aa7192bb2f4c33906899262ce5764e4c55c97a6d15f13a62b6a1e742cbb1a29ecb5546e72852260ce3c93b39aab024e51b9ea449ada4ba94949d431835d9b665cdc9bdbd47aa8aaa74c52f4b99e8794e45d9669d314c92ba2aae66b21)))) (k 7 16 0x11317b55e7a4dd4950e421bcc98f6aba1e261bdb61fd3c909b6899fc4ec9b2764da12799e9374d50e12299cb5390fe99c26262752d61cb49224ea5b379793d0a1d553b4f553525593590250e8f3718a4897264a5e429f102469aa25b5f61d3e8f1b64549d9788325d9b5f67a25f9b25e8648490cbc9f2447f4ce6ea7)))))
(br 100 (k 8 17 0x16d3129e4852f4f96e6bcdc28d679b9b697d7c50ebeadad215d9dcbd2904ea54b9344c597862cbccf90a7343aa8b9ad32f4ed1ba78c5095122a1aa89f41cd935d8a54cbb68af45edf4515555c91212ab8d56f250897629a29d12a5c8d762a366e13e67ad2a309d6355d172bd316aa28abd234a9db66e2f55d5b477b4cbc5a4c59799edb98c5433ce226f3157e8aae8facd15f5e99a26ec52725ead31315562c8462a43150b3256924de62cd4f8c515acd348a12e4aacc42b6924de62cd14f98c54aaa0e67b165f350b4a4256e6ead456aa454ad44d7245513688d710a44a7d2159d2f36c244d75299f132758a1a6ad274adb16c2624314cdc4d3c5733cb399a89d4c66a7e632d) (br 105 (k 8 15 0x18f2f27d7548483a623059b54d35af8de2369dadcc7979372726c95b854c53f3d30ab498218267cf55a2d26099ead89a632d0b49b27d1b65eaca5a1772f177530e29f9e850926b731ca1b5c98a862867a90a7d7a26ea1a0f2f25b59428d727c4faf51a14597a5a41a435525e5eebe67ce4bb2623ea429f4ec545c95a4f54344d42524ad48459cf49ec553e2ccb783837cf52127d2e3169dcf50744d9ed50bb2b65e3f85395232cc4b35249694a2747f4dc7d59ab53e83856ad29f22c9329d2d3059ecd) (br 80 (k 8 16 0xd53349da675b64c66da43c9728499a13ea91a4792e431e5ed6b366aaa739273098a92f27d6613ea95646f2b3094a6b61733b19b1335d9f3d0a2e259b54c9f5e94a569396299b313124b8f64f6a66a8bb2e46baf4518d64aa0e4b9224eb14c716e51b54cd3f915274a3334afadf9b12d6297a66e248a99b772de669aed53788aaec9d2a41bcb78a8db5eb1c6db346399b0719a83a1c5d98e659b666a9e5e35c9ea5a1ac872562ac717a6295a4ed5b46d6653b349eab28984890b2f44d8a1023e9227b2648566aed3f37) (br 150 (br 65 (k 6 11 0x146d727cb4b1cc118263ad31317a5298a5693f3113e53c8f1fccf27d5a4e84fb154a27a4fa9427d466db162a4f5aa97) (k 8 20 0x8ab0aad94a60dcc2e5ae63d7c28cfe2f891274a93353e36d4e314b93456963cdcb4983130cd4f88f1fc66a7ee61b666d3c66a7e6f3119e5d8ea4d90a4cd829a840aec2bebb89a7cb713eb90a3a791ec114635acc5cb3c5ccc58a27c3f93ead4e85da1231d224e9821c58f4c5372e546c55285ca94d114f4c546c536e2a13ea348456cf5aa971a256889a3d4f176499667f6b8a73458e17c7f23c62cc4cf2744a5091ad8aa50c53467a98c54d54b96c4b82467a9ba629760836c8d2cf0a8aa62c52f58e66994425395658a272acb16aa316c23151218e9735da231ccd33cc111a4fa2a66b5b09624469a3594e67a5a462ad2146c5529a26793a63a5e264e489989bc46982688b93457a0975ccf5136a99a79)) (k 7 11 0x1b74f15c56e42aca7ca2955276ea57ece27d8f53e42d50c13793eb093946c4d9b69dc1c5dacca7d6c594d5a7b058b3d2fa58eaa5d5212373d6acd46c97628d6736c8d27456e12b6cf6be2349d4849caaa4e5ab426a73da788d274639b256d5f21d7665cf53f15))))))
(br 132
(br 110 (br 83 (k 7 11 0x11e99a545d4fd572aecb2668ece4938cb90a72283212f66dc9d3b4e69e6bd739f99b4fd0c6095a27d4f4fe72a1cdc205799e90e6d99a4f4cd9995523d431b665d05339085a9ec4fa7e39b2c3fa6cae93f3b2429ca2a7d0cd63992a150e6f07) (br 103 (k 6 15 0xa98993b4853312141a7e0e27739569136a813249c753951d1e1b71d51d3950cf636b532c41d52c91394ed338394a4f636c704fae70746d6a66b144e6368f9aab3) (k 8 20 0x2ecc12d4197212547936e9e29f3da48b39ba266f1665f0d55d9964f5673f1826296a599211e5135dc7c8fa6e9c966629925d83ca2666a42bb19a4592e4e952ad14548576c5658c519662c84956aa7c8f88992ad514aa4a7a62b2d3e770b5c85136a8db8d9fc569420fa35aecb334cde236b336ccb2f8fe22cbb14a50b2e3e09d245215db2d3e870db5d9965985d94acb20d3e8f0db5a91f5496628eabcf53b49d3908ea8faf5067a69ae74f1399eae6a7b3f491fd5f4de3613a449229f0814e9424e53d3351352aec339065d93ea96589320c24d2a89a3c9b0aa328838a992a929e5bc8753d1e8facd82c71634e49f27226d322489b2e93d4ed394789f204e2b5152a5638c76484792624d3e4e44fcf54ac76288f913479364f552c721d825684fab44fb1c64aa4c1658c721da707))) (br 150 (k 8 15 0x226baa7aaa90aad15a892ba9ba3ec527e0be39dfc62e355534e7a0dead34cc933626155899459eab515192c5b0b2c568aea95550db35d465b982b51853e9a91c4a16b54a42da31514f346feae985576da65b167a1a16156aba90b27cb1183532d58b3da4854d3e8fa9f85304b1a1665cfca78b732e7ab3c566e314d14f433d5a688a3274bb2d4c962e149da6fbd30aa48d4e154962e84a7a6f930a15d89da92b723d6a51cfc54d89504b1569892c46520d8ac189ce44fcb5c4e929ba7211269983131e45692ea3b084ded2ada7eadaa89747c5ac4da21ae5ba424e9829ccdcb144d8ad5) (br 100 (k 7 15 0x90a26ad099ab69fd7cb735e86be8ad4e4cb2dcd79b851ab290a26beaaa9f0b34f9a66ac514234c4a60eb598269d55615689fa0ead688d1554d95a93f20e5995a5b9965dd558a8fc74574a1a3f1d13260a352a13f4356d4f2735547cbaacf376291d26e9d68c54ba8ba28532428fa23b0755d5a29ccf60a36cd) (br 105 (k 8 17 0x4c87560cf54919e4fab45099e469a22ccd132cc116e4994e29e0e59ad52a2cc9333c9732cc72ecd60954d67a509a30733cf216a9acf456d24d15890e28f1b0ad3469e67c1c17ca75693f4390c74a516620eabd3c7f538a52651b07346d5ab34f91b67b3423a8fa73554aab2668b7264c116a5396e659826c952950c14aa349b9764f9956b4a99ca94cd9e89ead4a5335a315226a291a668b127cb74a89f294fa13eb329489c1c27d96598b4d564258a5ccf5855ad5) (br 155 (k 8 17 0x51ab56d274555695046556d1490a8b5d2aa5f55562cd45da8e9c8bb4ed0b56eab3d0a3629a24e8bb2bf399ec544e95a16739336a3a369dab7079e89ccf6aa276c531c9ec6c28ec5b6a9256d0e6a20e9ccf567236a1a0ed127a9aa562a13d4553f0731c8ac6d9a55413529aaa8aad6aad41454d4da3e93a97629156889ca3685962c52d67a669e413d4bc6ccb0c127e7b39628ae94f90962b3a3e976a88395f9ccf4b7a3f678aa0c56947b696d52567be8113455192a90a5cd76a945ae89dc6c63c1e7a66825d46b3b14cd20f3d8aa3441d4756cd79e93db68ad87b83cf6ba27b0750eaa3150732c9fd0e6a2aa9c9af3d23f67139a79ae9f93941cfea38a8cb2b48ac6d9aa1) (k 8 18 0x1614e44e8c7364cf35e7a5dc548aa34ad29427cada193d5b636cd1611b3355155a236a1c845a58295236abcd44d63a5dc548daaecd9e8a1a3f1d59483a6b3d286cd3569222b3d5243452e17c8f6b93e4549acfd695b8c5284b733532314cd56d0d132429e8a3ad3294ec132956398a679033d4fe3a242afcf59a264850cd4acf46690b3327a9fadb1f4a62a19a4ea64484a162a146798aad9ac1c9093f58ca0c849ea43431079ea53755ad4927b618e87067a8e92a569648e95b915266a4a51f11d4ab0b3d8ab043467a50d3d8a850a756d12aad9ace42752909f67c4c33d3f89a8ccd56b56aab5))))))
(br 138
(br 155
(br 107 (k 6 10 0xbdad493324db50c27d41bd9b636d67a1adc4853b6989ed856aa1992c10a3ba935505399e96fb39b71b0a35089ccf5675aa42d5) (br 79 (k 8 15 0x5b94ac73646a8cb1c507262853554a1b2cb41c6ea6592355070bda2a831b32e6a1ab6113a5ecc4b916ac52556f2f052ae55522494a72c52aa95645922369db14bd364d55a8659ab3f46c8d2372d4b8c52345dd3b628e2c9256eaa30bd2d6623248d2d4bd5c84e97ac9234b56289ab2dba1729cb74c56ac846cd364395357d6955521cf92fa2846d0b9ca428110b32d1b18f535c67255682a524d35a7869d4555486773d06edd60e519964d4811bac94c9aacd) (br 91 (k 7 13 0x554afa7e972766713625f3e9ddfd6311f2c75fbd93f8d9966dce44da761b24dcbca34ed42bb0fe8f865c7d2e832a656eaa5ed1b9c97b27adb56d1b4888fa6d761232f5be76b5176b192f5be76d31464aa4212c8726c626a225772b8cec98c6ccb97813c5f97a7e8fa6d7b56ccb25f3ba9955344952d57d17298d7682c9) (k 8 16 0x2e4d136d92a30fe49a5ed30a151972cb2cc51a7a6d8a321d3d26d762ea5b52d9c87ea304d9bb539ccf483a7321a7864aaa42c64a6e72bfa8cd336cbe2cca30a31ed7641922d50d93454669c1cfe11a96aea5da8c4e54665976db2733d9f8bb2cebba66a9b2c354c132e43438fa5cad87b2ed0b9c93965ac236ccd4f67e1366d8f707192cbb78a9ac6c999cb1aa79f2e665dbe5e216419332f276318f7073fa9c3050e5385d8892e6aa46d2f18d9227b7b4bd1b9cd3c9e326de42cdb236add3ebe0c9bbd0d1b64d835cc4bd764bd924ecc132d615eeaa2ed835ee734f1823050e118963995ba7d7c5a52faa88741d936f378aaaa72f57d391f94346c9ece468b24aa93d486734f1936f2f85dcbc3da76adc1c4e4c92665e9ec6cfe4bd3132cc0b063ec7))))
(br 150
(k 8 17 0x43b2cc110e378b593665b1d1e6099e545535056f2f16edb3345465e66b54546d2c49415c8b90aeae71381b08389725196f8905ccbeaa5db04306e25d93e5196e554bb5c597612e31b15b53e36d7ac856595bf9552873e43b5f5317397e2d67159b5b071f18734eb2aacfc62db559d7397a7f5f1679795f9faa36d15fd68afa8ccba99a12e669abf59978b3275ab4f9ccf4ac9525c8b3a14c12b2b89b68ed8464e744fe4ca0aa29fe244769e9eab69f99375658439b6cb5b93f47c59d596585eee75351a3b4f9c84e6b29e99b4f2b2a7d9d6327a4f4cda78cd4f987b7d6e3731)
(br 110
(br 131 (k 7 20 0x64a745390a4f827f0ecdae66713e9d46d8e689875cd9e6a86793ec965aa446d8eb931420cc95393e658c909fc3ae66746d8ebd11b5c9526597ad3090b255262b342729da6b4f4fcb5a772f23d4e4cc4990f3958cc95491d5cb044d533b4b12a09525c8852a4b990849a373d485354bc53b6e72b5) (br 143 (k 6 11 0x4faecdb17225cc7b58b6c58d3459b6990875d8a96498a11ea95eb2c6596b66c5493a5ab6ccb63b0490ae6afa82d5) (br 152 (k 7 14 0x4f4a7a1cdb0b5324b94f8d327d6643820d52c92e54e638ba9394ea7faf1b629f554e58f730672758e2a59f87479875cc63a64c942cbc4e44b93ec95489e91a9093a66a7cc921d766284faa4d31529c8a969b1d7acb14f638cd3259f1b063b22a0a9e5e484b555c9789ec7a7a7e1b6659768318f7361d1e0f290d3c6dcfd2ec1) (k 8 19 0x304a9abf392aeb4a8aaec85411b69e89a8de9f32c8f3052f90969ac865b3c9f4be821b64f91d9ece52f25e99a7359afd0ca0ab2565219ca3a25e4bd53b892f9cd644fe72a9ad31d9edcc31cc52ed964f6366adb49ca8646c99d7c7f4b899354cb67d9ca0a369aa3a1b6cf4fc9f59d599c89799660dc443aecac982565455a65f3946cc0ab2b8cd462686a2aa71d9ed84b7a7e2868ea3d5f4fd824f4876a93d8dd6c33cd31bc7720c7f36c9b21ca730e6993ac723abaa765cd5fa1a3c639b65391e7b11e90a165e31c69af4c510ebbaed9626c9313d3265e49a7ea71dc8723a8f25d835513b4e6aabea821826ac84accd51b4fcb492264b1a8ea82b1cbee60b960a6ac8a7630682b49ab2146d2e4bebe5a45497249a6b412e61977d57d698e9739796d5a5714be3627d273925e9fd667b4f))))
(br 100 (br 152 (k 7 14 0x56463cbd21334ba98a2e8b94c90a2659d62499dd59616b2f5b98217acb13aaea64b7304cdab8cb5b45eb4453a84c583862972bd1756d9cd54509125c838ad51a344a12e53a8e92f1c4a1344b95e8c166d042dab54684cad6ba8e8284d11add45ca14ba8a336ef61e4db219c57a0e24cc1ca8a8d9b69) (k 8 20 0x991214c9216090448952565216090b9117a66a76aea3aa8ad294de42eb3b56c9b83975658955b90a11a9533532a11964c90a234cd4755128aa0b53214a52a590c14a93a10a65a563a6699450d415c5695665e9fa434f0a168d7b3904cd053b4fc2de5e4fa7f434a921a7a24474bda1ab64bd59a78a32dc994e6aab90cdbab1242a7250c5a94a4eaab396257238975624850e2c4ae51227355335436d16a27f435e9434e9692755fb693b50eb620e6baf56d1075e96b1daa857e731d4bc5ec869ed11592b339a1aa2ada9e565214a5392eeaac50db978d767d45476669fa7232d072dd915c8e22dccbb696d33542274bd688bb3658b1f)) (br 105 (br 152 (k 7 12 0x15d1766b93f3d20e659ac35d39a793e871764fcbc6b93e638b741d6d13ecb1965bae6aaa0a7441cc12dc999e8cfb38d62dcbb14e9f9789990ad413e712872207190a7cb72aa8eb1d962728758d552dcd75caf4182bb5399e2653ecd) (k 8 17 0x4bc9c8dcd4e3a6b84fd0c2eeb29ccbed250d674bd53a084e63b4354d2fafcf4afa86d12b268ace978a1943476e6a0cbd5f54c6bcfe7b610a52a4cd20cbb2d5a32e65e4bc8ed0cbb25e9cced6e429394a5212e48960813f9f5de872f59d6f4fd97551419789529cb9a184be72266b235e833d58636428bb27ab09a2bd2e59623a4be82afcf433e5e8ed55616082e4a14b8b31c53f3d585ab4f053daccb97a86a0a7e9485aa5f615558d5b4439a2aaaf53d25e679c8aaabea1a7f3d155a7a8667c845b93263916358b7659372f3363a06b97a529adaccb5ec4853558ed74f46d0626a5ee434f4fdaf07139638de6b93e41c5667253d539eace4f4d1909ec4d96ef641cd5358d735497c5860e2d2f458b95d85d8de972dc2569e4da7d971f)) (br 175 (k 5 8 0x2e59923ea1a7b395c497a9e5de3f591392e6c660ca423aa1b095b41eaa688a18f91d53e7b41) (br 90 (k 8 16 0x13d3453913d9ca5355159988b7aaf1b9ea3e16e45a0f9912a8fa624758a5cb0563aaa0c3051b58d079127a4e49d58c8b12a5cb06aa4f555c8a5c4bccd98aceada868f91b9e8994e42660e5ba736313251a2c51a7a4c9729d12aada7294972c1aae6cb09719ea3e23ab8cf45ccbccd988c53449ca3ebf8c1c8a0caca7290a3a25e86267294e60e8fa549cdb494a635b12eb9aae1cb0a9e8f967564cd9896155d599e9594ed1d0c39bc976793e9fd0d4f16f1f16d9ccc429cdb5fd6d4f67258cc194c1eab7d12f5651fb0b0a2c69f474d7988d74767a18b5acc726d1f2f143cc9169fa8c2b29529e865c9899ea62c116b4a90653939b6c1d5baadcc4b92f2ab072dcd5c38d117355cc8b09325ba7355b18ad99e24e9ea1aaf3d564db4be3769) (k 6 15 0x12a2754ec7095679a2b318eb936435c834ea7aa92ec2e52a8d03796ecb1525cec59daa89eb1e3ab191b9c8bb6b8a32dc9368af46598e32c994e4b96ca9454946d52e2b19a24beaacd))))))))
(br 148
(br 142 (k 8 20 0x5146a91aa2b64cd121a1a4e5b42ce86add84a9c4d494f4ccaba66cc59e3f93e355399fa3e2e61dd0c254d1ba94344d41b194997c853328697a92d2c9c97a9298d7422c79286eacc91f25ec745aa88393f612e53f47c8dcc53d266a2d56d22c3494f42b6a4d14c15760ebbd56beb50c1568adaa8caa28c147c60ab4c74a9412be56a8b552ab492aab92c2aab4489a5eaacc56a12f67ad259a0f553053166913122a296b5562b24a2aaa608ad2365dadcc15a86c982ad3a827db2489825aab51a1ac5d2c47921c9cc4d0a12339484c10cf83a5e8d98246d6eb54a88f8fe2de5f074fd311554a95ac15e8ad1968d9833d285313459a19f4712e4fdac65a365daddaad30cf56e92a0a72304cf273694fe3f2d) (k 6 15 0x4f49ea5e2729e9aa8b0c5752ea5517279306aab5049e7aaead5aa66a8b410cf9e8b724f3d2e42e6ab456a85ca7a9bc7ccf9ab4c15a9f2e4c59ab2444d3747daa4dd4997a372d))
(br 150
(br 144 (k 8 16 0x1b34bae74f29f6f33c9aa8e6bc97a7c7c5ccf4a9ae6a7c4c98813f31a28cb4fa3a6ad323aa09554f467b74d21bb49c48c5304dd2c8d13c8cf25d5528ec79495c5555a513b5a6add345521bab4a933d47d72d505691254ab25c99765a78a7d94c5a894fada8a0d5dcae453eea53eca35dab690c6d3d5d6e98b899e94f504a7d1e9228e56992b18fe43d3c64b5cb71666490e469bb6f18a5e99a6a95a9f9bc6c66d3b598c56089f31dba0cb2ed3edd2ccc12dc69b3e3f2f) (k 8 14 0xd52746aa724e6eab1166609ba67cbc609ba9fb6c6aa82cd0cf97ab653d5d4cd3b1935b277531aac2d26c21615955b6956ea20dd6a99761a0867d3d3b1ba64d4c69abaa4ae2b4ac6a9cfc5a69e9f8b0d3e831f59460d4673132ca62965162c52aacfa7e3258ab2dad9653d7d32464b2eea2d45ad73a7a8c5aaca8fd9ca7a1c2dd6ab2b6c9faceb1ac2a4aa28fc4c28d6958e9e51eceb2ac253d65aedd6721a634eca596a34f2a2a4d6e3731))
(br 142
(br 110
(br 102 (k 6 11 0x5153d20e6590a2d4a74c869abf45569834925e32642c1d9d23f2f30692bada4325494865e60a868dcc42d533568a7b3d5f8d98341) (br 96 (k 7 13 0xd32d4cb0d35893226cbb1255a5c96610e8f91eb32b522998b4a82aad3e4223d6a971394a88f25d324d8b4a733d525214bd3147d665e95f47d2f5cb1c50efe2872149c9ece69e41ede2c67e31eb5a6a64da49f996b5dce5ea7) (k 8 18 0x2ec5894e5c97a428d52851b214a75057739085095bcb1ab2a2626a7b691846d61d5f50672c71491756b24d625989f5e8a3993391b689a5ca75d883a7c9929cb363a4450555a7a5eb793e1ab49164679665d97b39097234dab91136aa0e79698a72e4b363c84184c52c555a2892c6b0220e692148d976ad23cd5b493d0a2c6d073567a58d851f4c4f22ab49664b150446d2f679a663da581236979ab754c8979b76913e9e98b215c890dd54922d1b2369fad259a42b18a9dd5994fd6346f4a971b65d4f2d594f60d4750e369febc4fa0e215076394ed30b322d1b36d9e28ecf47a3e97e6c58d21bee1c60e9eb2935b0a92a98a7b5a8e26db77312f4fa0e63d7c47d62c6d0672b5)))
(br 105
(br 175
(k 6 14 0x2c53f50c34555bab231f166166976a96e65a8616b3949d8262ccb2a2a1a8f6b5560ec2865ce55142e7f3d0b1dacbb46d6e46d8e4fcbc27e9e8fa5e9fc4c4f9a2cd)
(br 160 (k 6 15 0x53e72a8a7ea9c7d55524a893e4e63f434c498a1c67ad2839399fa8e9dc4c49d3bb49b2a985eb55554d6a33d26aa3955678aaa9268d3cde3f955068c6e9f0744c7fc793f21236cd) (br 170 (k 6 10 0x1835128a4fea3796648997b516a2c92e4bc8cda8da4514b531e86c18b59372f4fe0e4bd6b89d2441e9e5cac6a19699ea4e1a30733e5f212f64ee5e18e5acbed64f6c24859731) (br 190 (k 5 11 0x16d59672a4ac2a88a4ac2b52b6d33d29e5467662d3b9fc4c67c8449e92b4a42989a2cd) (br 195 (k 6 13 0x12e459366bcfc46d6e4dcbd1f27e2d6629f33c30521335952d4d5a4ac619f474bec25d565356a24c6ba19a5acc6a769) (br 200 (k 6 14 0x58d5d27a9ad4571107a793e97c84aeaa29aa42668b14f56b315845265e9aadab093518266d2435e9ea4aa293a7653f17215867a52551586268f84bc6b44d5a854d458a7a53e36b53366369) (br 205 (k 5 8 0xcf4bc7f47c97a8e2e72f51e7a51cd78992f51ccf989475bd533363f69) (br 210 (k 6 12 0x1ae46e0e8fd244ee268fae483851d85b4d3e72a284d55a4699b69a4aa60c13366b69a8cf4a8b444e91a2c49d4291b9a99a46d6b31) (k 8 18 0x17b67c6ab64b589fdad7b22d4742d3e4d90b5396eb52d6a3a3489a5e9099a0e4d95ab249f85c97151e734f5156f28b51272a8a5f619e85e65e9a9af6b26d1b16a285aa66cf6922a2a4e757962cd78993d44ccd4be3e1b29cab42eab156a1460a433516290a7ab5196cd98da4a38d95ed425256f575615a951648a799e0b3b5a5ea3d3e72a2891a8cf4a7d842f265dad1b839af4933abcb166bc4c9fa5f1f226908b14f56a5e99b31b4f0c4bd4f8d8a8b24a165af6a3a162725cdb483d2489af36110ba3a773d11342a6a2c53d5a99b31b4ee44e69ea98b5aa73150eba324b535c9f4be4227b35594d5a89474bec25b51f13962d65a7adea2975516a33d0baa6b475452f9ed842b50a5855d9a8b944d6a66cc6d3af)))))))))
(br 100 (br 175 (k 5 9 0x1394fd2f16a28e72b38519825bb2e5f070b33065f1f18ecd18283ac69fa5f13) (br 180 (k 6 14 0x1354bdb2a8a42292309b33560ab44c66a89942b0dd456a34043a1582ada8922bcd55450c15e55a950ad5b4651f5b24aad441e62a48a733d82cd) (br 185 (k 6 11 0x121304d9194cd1314e9b2b51074e89796e4227442ab490a92a8a558241d2f6686296da51856a4849105eb2caac12c2b513890a746099a8931482336f355) (k 8 17 0x1312d5452a2cc943c4943c0943b0a82bca3e486266244198d545e60e60a928fa6212f98a928fb04cb2b69096abc96b56ea2b1c1eaa8328a0c2ad334b51225aa7ec55e6aa314b520eb0d0507911b29092a4685ba74d95aa8a1121c8c2c1215455e4255829d31441c992dd3a62ad6aa10a30b0545364b5317229704ead59e8fa8a4bccb4844cd3b4bd9f4347c0b75197997311414c6ba66aea4be423098abcc1eab9b182668a4a628fa74d95a9274cd3150498c85752de9fa5eb0a868f96c5699a5a98a271214e890a54cd4498a4112f41ea266de6ab87060a75515e52a4699a2629d15ad95aa8a5d4b74844853a336a262af30720e48d8451922a2a42cb040a7443d455a27e5b4ab06ab7d)))) (br 160 (br 75 (k 6 11 0x274d955491514951b2d516957521a491b584b2354b72ecc744cc14c9726c889a0e8f92ac6d84b92868fb4672b5) (k 8 18 0xb49b233d7289a72b516ed513a6c91b669611b7072b693a9e9ec6d432c3395adcc838b55d6369c853e36a1a72b5336e6651b2668955a451d3f53e366aac2a1d2453b6468ce56a4c4b523683dbca9c7c484ad5b9b6cfcd96c9c94516ed56c99a2c4cd2c3134f56a364d53349e99a89ad48e2ce9ed1c66a273518f8f2885ab1d072dcb646d3932d7c20f395253a355b250d9a2549099a609aa47e86b0d245869234da417e36d91b2166a1b094347c5968ce56a6f15d4e8954d672a29aa5d9b266846cd5b4cf490a7ab92c29f97339131b49a29cac450972d95a9e4a2a724e5b215d60d84ad9b68fa770720e2e5496093d56e62afc6c839a3395aa0c246aa41e8a4a88f1624e9b29ec1c66a426da8e2e74f5855b9ec6ca49726cd0d6a8d)) (k 6 11 0x12f49ebaa2a434912f67692bab133158479242b0a62b92924a972182c3d85a542d219e87d2e6cb69)))))
(br 110
(br 162 (k 8 16 0x14ea9664bb46c324bbbe89edf4b36a8bb1924faa5964d60e8da5c4f53141ed649a8eb8ab220ecf47c6a95a9fbeb4c4e57933395b5a8e64867a3f3911fa38ba9aaa4b9326fbaf0b1cc883cf4b169a37a513125c6fb59956d9924c507a3ae21b664a5c9f55c6498e5d97acb179a1a925d5ab9eb549ea92b3a623fc6c51e729ac1efb9b292b89aaca812ecf309a6bcd0d1f41c5ca933dbee44658c1b2e5e56d438392f8d89f4d5076acdc6aa362ab5b83833eaecb23d533552f41e3f41) (br 158 (k 8 15 0x16b7546c8b26aaab04d5196838ba2f44faec599a2b56a853d1d552ec4d609e4be97518256ad468b56d3890793568eaa8d54f8e49a9aaaa924590ad838928d856d55954d6f24d456ad555126d25d57f0d36955ab5c484f92ecb33c56accbb6a8d5134156aa329aabd12c5928f1f2b4bb60aa45555a25ccf27daa31d1f60ae4354c14ed27a39752d4d55684fb54b531577490b1b593e29ea4dd4c4b72b5b485a6d6c1d3ccf6aa6eaa955d6957556fa33c5ced6a3a6f4fa98b4a6f4f575532d375314d55f6e339) (br 154 (k 7 15 0x30666ada5e69d55472e65fcd34fb1e0cb5498e9734d9e5655d4cd9797d0cbca8ec598a479835ed6b5bd47aa955c894756e820b9656f3736bd9128ed5d0597a1d3c4ceaa1b6b5dde86a0b1623ccb5ad69c0941556b235669d55a564573a7969a38aaa8f9b28f7d5cec71f1966089f6a8a0d3d5b4ce0f13196b8ac6a1ad23068ebeaab3114f1fcada7e0e32cdb97a3653d691729f41dab37) (br 182 (k 6 11 0x137325915d9a77532a952d49bb1498a72152c734ccd13e5491669af4c518ab5838bd2ecc56597d19a752f689922852d55b55) (br 186 (k 7 15 0x58d392a63d97a2d54e51da73764464a7341342c8df4166b2648935a5994e4c93526896b24cdb4c672ac99275d085d895549aa61c68569765996a60df49cab23c99275176599828d2929cb553a49d395ac54a4f2f1b7411023a93b59bc85d2344f95a5512f5eae285097a9d8275448bb304b52f58b55) (br 190 (k 6 8 0x15a5ca144e559da93ab5654bcb1a3093ad515a2d44fab6722b45d30e856593349d134dd076a98355) (k 8 18 0x1739d165a964417a5ac1d0a17631c615ea159608a2e97ba11d422ee37927441d2fbcd055a20e7526697e844bcba5dd2f5e92f3a933d6ae233683790b93ab5a46a7582169c1a66ccb03a1274b5de44ed6673551794e4608c13ae86aa5549a58e945e8912f66e272978ee47a0ec1aab142e6aa25c5ca7e6e5e49d54971342bcd56d249d37a48aed55475c672133aadaf5a29337c4947a0b5423d2f644c560937429492e5aa9886658742b2c2f4b542b6307133a1937bf9414ce0eb58b5996a797b0450ccf41d0ba3ad6d5aae5410acb286bfa5ec133a60a83070a7d0d2fa0ab46093aaca8339aa8c7a8ea0d55aa1765997260d558b8d13b4bd599bae62d68246941ca8a0d1d6b6a95950cd52c6accbc83af26ad0527282acce6ab85)))))))
(br 100 (k 6 12 0x4dd1b12f5690a608adb6844d557a30460af4ad989721724c9824be629d5acd4d125e46d2f9a89cae33147d374d44b96ebbaa8aaa7d2fb9b0ec5) (br 105 (k 7 15 0xad2755d2faaecc45ca72b2db45d4c1b4b526ccf427d5a35c9f2b6625c8d71fc98b1cb72629f9eaf44c66b4512f538ee3fa3e29c8b236936788da5ead2369932d3ecd27a549b20b7266aa95bc84fa57220a942eaa95208cf2684dd3e83cf4c12aacf2c84f99f3d27b3532899254d9388972dd0710baab3d5a2dc4f99e8fcf545a485998283c7d2f12ecf23e43add72d5) (k 8 15 0xb8ac69caab4f16e204b35569ed51756aa36a1cd44f48d5c9552358a56a7c6ac7c838a9aa9555a4aad24710c1aaae4276aad16a90716b9cd558a668ad2a4b9575596a5915b53d1995cb522fa592e672548cea74bd336b3552aab28a1d567a58da66a2da5691ac52f4cd4f5715644ed1b50d6646d439897b64d1b50e0eadcdc524b9555aa9899a9adf68ab511b9e84e4c1105729d4f6aa47d5d155568e24f5724f6924f54568ad5aa27aaa9bc4b1751a2d26ccf4d15e99b41))))))))))))
  · exact (br 151
(br 134
(br 105 (k 8 14 0x2450e3f99eb310e67a3cb729ca09a2539b767cdbaff7714160e428ad3ed6ddaac4388ea1cad5599e21d4153a2c33d16258d5a1db714f8711653e7d272bd579b14131caf22ca7cda6c2bcb731d314fda2243552b4c95ac57d8e820de5590ec3a836b4fc438febfb0f5307321c3fb5aa62bd8d4e21d16cb09b2ad4e459a2182a6d5453eab652aa832b4b59553554588ab2a1d8c446ca3a92ac99084da9c64d3c8b5bcd18e9552dcab18e5bb262b4b) (br 110 (k 7 14 0x2e9b6408bcad652e9f55ac97953d931529ea2a2b355344ceab490993468a2be925d5831d0ab2bc64dd56914ec1a48b5da49d9ac44555452d35dd78a9274cd14e99b04af645560ab57b4533cd8c5b074f5254d2aaa6ccf0e1b655a86a4a9c5655dbcb1ac1d3ca39b6d14ce9607f559b62acdb4f98e57d3c6594b5798ed14cee7212aac2a8a6a89d4fca7b04af15f7158e2b41) (br 100 (br 160 (k 6 8 0xaead2c12d24fd4628d3a29ea363533608a72ccbd3049d63c54156aa2a4ca3a8c128ca9d2b0a644a732e2b21) (br 175 (k 4 7 0x6cad2aea2a992b2a4d3cd1) (br 165 (k 7 17 0x5d5815a4d94c4d12aa55575a4a6262860e04a7dd46094663da4a99ac441336b6c533344b6d3d5daa88a5978a58cea29c9950d3353dc54a84ab0479d28b2d5475c298b21132b484cd56ca275635769a53cd19895329b795ad5d53eb315) (k 8 15 0x13b1069f996c58a720cc128db61b66f4d9119d89da0da323837952cb4ec1bd4e6098edb2d96b4ec63828d55b26fc8ebc58d3249cc72768353b4632ed66893b99858e764da9c4eac699345a34ccb79b17566a2a9f922484a34e87d264d15484fd4e5199e5bd558257460da46093a51e7c99c9f3655515132c112aa9c8aacb5a9e68acac294d53e2a628c6cec304ad37a6c8315c2755adb1224eaac3c9564893a549469f0a94e9462a52a56adc90a6651ac2cf15d4cd639d9b64db1eab8713f305664198e5b9876ac7f2453f274c128dbb55810f6933a4eab31f362556dc58a9364c16594f345b773)))) (k 6 15 0x99aaae3152b430642a2946998334d1356ab215154d488bd354c52a53e26d21a389d224c1568652caa7da4b2d263a2b3558a8c12ba569775154fa3ae3210cb29eaa4fc5682ab))))
(br 136
(br 105 (k 7 16 0x16989a4e43a96ab1ac7b26c244a55b936cb05bc9c9b2bd561bb5da5831902af2a4c72dd96991132dc6f2bd5665e1c1accb2ad336b113559362cc9b32c52e3a9cae50e2ccc12ad9e8b0639bc87659161fcc922c8749d13558ab4da9c2bd7a324ab4e9456689cd14c78e92131dbad1) (br 100 (k 7 15 0x2a4c114e4c93a2d64eaba4ca56aa274a94cc995084395663a74a96889d5cc54ad132689b2c529298829ed2a12662acd0793070aa198e2b4c54c8a6314c25844e91a5e9b29894256d5450a924a95b695384298ad93e915314c768c745383ca149ca6aaaaa23cc554648850a9c9b1ac5598e5c95a2854ea34e89aaea4ea26ab2949aab59a0fa2ca8655a9cdb31d82dd) (br 110 (k 8 20 0x2f4c501546b3eaf4959c91262aa25c93317b392e49957c545462a4e537579b44ce2a2f55e6a91d6899ea8a425c9e45caa23c8a72f4d5344b93155e850ad2649ba955e6a8af1f4996297a910a71bd5e6a867abcad689722bc9962a745783513a8f16448a94b91966da854e13aa72e4af4c9714e6662bca52e5a2c72ba9e95db4b122b49babcc7a48aea8f515253dac93d26eaf294f2cd14f5593209ecb26c66aad4e26e6f4cca7578cb12c5b1ad8e04ca8cfa1f54ecb13253d2c369963e94eab14f6b4382651f4f13a4c9f5b6c1) (k 7 14 0x4f4cd1ed3b36c51d9aa719a6a9f49934453a8a689472b4a4cd4c54e42655e6099b1d0998e9229cc56962431d4f70e5148e8a93073e5151d4e57fa78a7c7539c5d2ee626f355751529f1db49392449d2a4c129e1bade68cdebe32d491a33704ec54d5475a245932af18a9bb0468aa6aaab))))
(br 142
(br 110 (k 8 17 0x19a47982ab34caf1ecc71aacb36c6395f3b336c5985355969da963270e991825798e0d632d3b379791bc7155abc8f0cb66a7cc74cdac1b6a8902a3d3d46638c7608c7b59f450d8bb594253cfa3161dd3cb69f6d2264a8da4c930a1f5932128b49aa8aaa93214e77e1228162573173214e7625ad8b29e7dd18a7da4b4a64b95272a099326ab512a369169aac84aa982a1943494e70e31d9166ccd2d251903872bcd319aab27e669a657dcef2a7136af97252d2726b454c83ed84b92645795667b56d227f69514c14869252cdb61e72b5179264b9a2856d556d53642b8a92334d32bcc7a885ab6e722e52128b494e4cf36c9ca4347146c9a5abed1) (br 105 (k 8 18 0xb4b0eaaabc6323cc70b53456e639ec9a8a7649435b95d16b454fc1f47ad4aeb5528aaaa7fafb596bd293514ec92dcaea7eb0aab6bc88b75af0e53c899724a9494c4e22d6eb6b0872bed7bbb48b72ff6bafaac286a79a8de2cd9f16769166b1d7d5511355a3c2e90ea7b5a2caa927516de5855da18a4c9ea6c39136555361ed24d6be51438b52bada587326cfdcd5f05f58cd144d6e439325998e7b1665798e4bb584aaacd157d5523c9390ea733d179b037a648b29c378f6b568c21e8ed9e5587cdabe9b0d14f4fa264d11f542455654d6620d6952f53d4c45b95ead284649b2bc8ea7d356aa5ac689aab731ebecb04395e81558ae2d668a1c96151b596b49293559a868a6287a3868a1d926385ad3532692951f457ab4d4951a4a72d0992d13794f574c951d9e2bc8713a569aa2556a6892c4194e398ec6ab2d6f4b) (br 100 (k 8 19 0x11332c379a213a6098e6f3e93b5acce5ad79c296ba1ebc1155399e5bcecdb32eba5775ac9949bc8cbb5e6c34546609753053f5aaac5a93a4398e151aa96a62d852130aba96d616ef3150d49ae95d52539df8c1a9b3134549d195d292c4b336d307613066dd8d8d2dab1997152c2a4d969e54caaa62a4ac241b5d2c316625969e316c2a48cb0de9b15c299427b2ac29c99a184ac28b5304fa2d5a2b71b21f5435a9469f0c5215465ab3c1ec9b539825b96a68b1eab8714229cab29e9f285b65e54fc58c165ad62baa6aead4cc4baacaa6e45996258118b614e4a799749a5dccc2a862a26092349585394c8c13e9614e5495a8b54555121c9d31da35f0ab6695a19660ec460e169e0ae9fc7366946489b2a1234b9254ad538c13e844e626292a5c9f4ba9839b52460dbd6b69) (k 8 17 0xb7c846729e5b1b4912922dda24ca9ea318a3168a2651eaf05d205354c96b36d35a4b344aa865e6266a86ca9d1315d94a54b5a6268d24b59829d95e33cd9492383568b2926549558d52527d41890ae49893153972d902dd5ebba7f6bb7d24a7a9339a5949364b72936b36c48575576524c5324c5136c86cdbd433569355c38d54d54762c949b2a4b6ca2b0ebadac5c8a72e5b2a494f526734bb98b5abb315254f2929496f4aa7a9889544d8a4a4654c76355262b09610e4492f279366aa7d15a38972d5b4ad45259a4e891578b93653934461edf49051356d2c48679a2aea2a7d35543949326ca624a4d95a693555aa84a1a92b5ae2b0a6a2a36b292a8cd6975f))))
(br 148
(k 7 17 0xcbaaa6e127a096b552e5a6d51aa69b2262a834529a1d483458f220d5e6085ed554d0ba52a368229ab55b6721aaceafe66cec9b1825797f9dad4c79968d9b8469823056b55286af96d9ccdd560bd6756d5355d2d52b5533aaea9a99a845a8a35eb444aada4696ab91a25353f5ab1460a62bc9425ab35922ab6b14ecb2ac5393665b245eadb3969c553d)
(br 147
(k 7 13 0x34d69102aca725566add26b412aab296a628b9aa7554c66ac90cdd65634e4ad4d5ba14f5353d63698b9a6add3156364b2c63d563766a15735a08c54d531335938b16a699968b26aa29555242ad4e63d0d636ea82db)
(br 137
(k 7 16 0x52a6acb4ec55539639466cd04a093e9caac366c62726ca5531284c5aa95528363b49615fd69af963304ab4ee6eb50b5478a326d8e43887cd8ea5455d265414cc6f66cb54f89fc689faa29fbf8cbb19634cd4f1a2db14fb9ad2cfcd672dd0b765916558ceb596b22d06d313e6698e6097a5456d104546aa891c4a0b3aa89652a1bc5599aa7265425045b98f516896728572364b56296b2d4d150662c9)
(br 152
(k 7 14 0x3242b4cd2aab5a58b59b8b5b34c52d592324bd2d5a73516a2d58a4de6aaa93569d141f4a92daa094e419729f5a8b5aa963143559b8a92d5412d2c4ab2345522c8cf55558bd5549b972b56356d4f6722961d8d62d9166593632e728319da61825aaab5d0b92a56a8d16ac50aa9835d518d19098e5a8b5b6a7413585389425c98a2149d6896abd07130489539325ab359315)
(br 138
(br 100 (k 8 16 0x14d304992b2b4a829c904111ac6086f2d4d79129a4dd5d2f682534cdacaa259139528639ad5d4a8ab2d4c70871aa9d3a29d7ad104c89d2f6826885b64c7590959b4aa3552b2c0ad2a89a36d4aa24711464e9b266aba9bafe658c8997594e66632c7b2ad9d5a55117a55ce54e1474d234cd4c854a74a5146bd68a845457527487559364f817481aa887a1942a953855b12a7545216686da76c5a8650a9c9b638509462ea72a729e4dad6c75e89910e55a86a731d82dd1ba4292a0a57a468a14e9a65596ab905453f4f16e9fcccd15196ac5) (br 105 (k 6 9 0x3746b1ec5b22c53eb2a0b2c9b16e2de961bcc72dd96539161bc7b4da0c374d1a58b71659619d5739) (br 85 (k 8 18 0x3453d564224a95655e60b743f95e2a5691ba4ae259f1ba5511681db842932af307361461f2a2608dcbb9376f1fc688893796aaf15e8b41868942629bb796658916b695645e142629ba44de5695647a1ba6296b695049918262a25592585799ecb29cb52b24cb74529b7372cd542a57a67982334b330522671ba9e8a91ba5919eab8d09fde5ba47966448cd509372d58a0de6d902cd2ccb515e5ab1437af6aa27aaadac37d0466952a0d64db4d71a9f1612db55a5a7a2dcdb9b94da086f29c4f94edb060a3dada7cd5bb39) (br 110 (k 8 18 0xa7d85895045e95f5919e43867a9caf338a721c5e159b9a6ea599eaf2d49615f871b74b4df6e2763d936b59bc52d375792c5494edbd4837a764dabf36912b230437abc57cfd238d0db1ed4e678a74d8659369d9bd5f7f182578cf32ca10db6390ea90f260af4b52beaa2ee9d95f55cd87b0a744ab24c9bc60b6f1a15daa9429b33cafbfa0c3054e6599e08365a764d9bccf57d8c3e8b93153217231d374cabccd28c7d2d49618e6b15e6694653b2c9b3786296b3b52c6b26d021325a9ac7b26ccb66e6a29ca313a9f98eb532cc52e5b69f1675ce665ce9e538992f46f2d42d6aa47a9cd16d8a58f64dd3e6b39) (k 7 13 0x5b9b7454e4629a2284d15389c9f4a9419392a4d9273694ab22b6d544e58a2a53968973210a69ac55574d9509122d5554e5a20d6ae9b2a19e8b52f5395c8364de2e94aa12e51b410c52e5362d8d63d89b28c9f31cc16d8d12e67616e9ab2c5b94a9ad2c34742a695558e833b508c52e4a510252a851b37)))))
(br 110 (br 162 (k 7 15 0x16752d375545548f539375556a27244d554ba08d5655a37931456596c5aa655687b52826db1e9aeac52ef2d282ea6b79cdb2250e6fa10db5a8db6894353e5c286c8aab7953a838d3562b547ba96bb1dbcb5adaaaa6f51) (br 154 (k 6 15 0x169325392ba326baa67ab62cdbb9ad6554c94e696556834f0d3aad643044e53a5ae65bd34eab6d15a64955b7a8f431795b54ed1b2a5aa82ac95151e9f37) (br 166 (k 6 9 0x2c76916a99a04aa9a262b242aaab2e6cb99d644d96aaeac665d1c556b2c6b0664a8f4b0b5526dedb2db51) (k 8 20 0x18351cdb52d6bd08872f29ce9453bb8ad6c539cf9395a71621c5350d8b3176f546c61431f4a9a7a14b4ad6e24ccc151c9d183794e6b355159aa9553e9595de665ab141825e9e4a9aaa92a09550b13ca74c12a6b2d52d25ca9230444892ce9ab691124eaf2a9085305125494ba3af3592b349aae54272ccd3d412838b58cd8e546090ad8a7359aa8349bdaa1f4566ab3362e34caa9eb196b2e6a3ad6b7dddad5c59f65464ad78b31f63566ab852c6a1ae6b5a820c9c1a66a1aa7a151c5a742ccaa76b14763742a8b6ca8dc454d966dad759179635975beb38b16f50549566d6c58ab51d8bc1ddc566f2c6b0763aadd4ba92a4e4c96296a149e2992b898d5e6b2852b264ec45e8ea6296aa0dd45388a3a98a5ab045591a504ea2a52a5aae2ad4e6ab6d)))) (k 7 13 0xad292b56a98b5518a6aa8e5e5552f34f19b49a5d149c96a152b5568a7ad5721123ad54ad2e6d20955a913552e507350cd2f56a0b7566aaab6a8b92b4b5089aa972839acdc16b554d54d6ad04aa96a5b5555268a16e36722956d53716e43b2c479f42dd59aa96ba3d24b96a96d2d2b6ab2954e48915a9cae66ad3059133aad359a6457a03dab66acd448b35ca9227551629a2c9))))))))))
(br 157
(br 110
(br 142 (br 96 (k 6 10 0x8f0a32da9c9b06f57d4ba787e47b1c61ec63892eaf22a5e909504e253866d3ca72d992ab1431f69e2ae12b5915a08c7d3d6b31e4dc251e136649734f638eedb) (br 102 (k 6 12 0x29c56c24d10d1435858499244a325115e9f8ec28cc72bd32b5855a2aaf31e1231cb151caf292ad5399c2a2b8d55494670e2d94f2bd56afd0c58d1b2d5096795f9b) (k 8 19 0x2728daf4cf314b9179255619ca32689aa27ec624d492f4b9314d59f826b395a499478a08dd26cf36c8326e36b5051a7a6db3d6a6a98b091395e9724fa8a3144a90649b3cdb26c9f1a2a75a85c53d6798a6aad4c9849e45a9722f4674f8b52b4bd478bd2e54e850bd31509518f628d9e3b8b54f94e910a32ac7b23d6a2c4b5629721bc4f27d926aa5c6d84b90adb509a220ca724c49a64812964ca7cdb2142e29ad0e7a7b5a8d125c8123d4633c9f5c85d53946e2b4129d452d57ac70b14985069a4250d314e293a5884a4d41091455a253a1216293a0a368326f3644423a9693c392e18a63d2c973181ad1b51b3cc7314bd5d46798a5ecf4b1378b520c5ad049718a639bc9926d3e3153d17aa32542456aa8ac556af))) (k 8 17 0x56cf415f9b54d65aa854d3fbad56b2aea8a4fccfa0867b246f56673151414886f2bcbeb3da136e721bd3f33d922823da8c2793947b1c6498a638c52b51ecf27252d9b67abe131b2aa56822a8c7b254db2b35f9c8d5304c936e8223c62b3caf5fc66982ad9ec9c326a256d4353e733516351ccf19ec98daaa555414d6662aa832449ab264f0d27228cc131ccf2baaca7b1599a6e23ccf5fcaf93c448a99a425155154127ab0a8286a92a2ccc57a8a2d56b5153a1559a67c81cdcd58d4f8579b62bd9f1b0b4cfef24e9822d4a7a2cd4a2acea4ab333a388f282af36c57cdd27b195f15eaf99f6767c998d1b2a834b2bedb06da8e8dad59e578b52bd8e2bc855e8952f58b4d304baa26a595b60d13378bd25cc7305b71519e5e9826384cd2d5e31d4e2be67359c89fa36a32448514e9d18b0913545556cd3059319))
(br 140
(br 103
(br 102 (k 6 13 0x552aea5ad3311825785b6bd871bd4b2ac9153de40dc9153dac2a95e5ae36244c9474d5c3ad44fae2648a5ac4d5a3a3a554aab264e8dc246489f182c91f95521a9ab24aa43545a3a6333) (k 8 17 0xc19caeab4a365353d84838a7c7bb588151e667d1024c92a3b24d430af4e9722758e60860a74fa3049d46830666a6d54b6a9b3929ac94a85b51ace8954ea7a46e9a3b14d276724fa4c6bb3a60a7210910c9540ce5871ad1ba69f5435ac54469594ea8a13e9d9a85c70eb55e46bccd099e8adb0eb5514d15ae9ac513da2a4ebaa72608a7264910b23b94e599422bda25ca4c9ca8b435a85d6f2c3a8339304a5c256949cfa2d4c12826dd15694693909350d6b8728b414a857ce54b3054513aa295ed12b70962c74599565894a628a34f48e9aeb125446d469e92b815d53a5053346d5e274af8a92746c4e9926b962a3ccd830d02add5870f220d62af28f1b4256a2be2a504994243c88f5891384ad5154e894a3699d1cd747582d5))
(br 87
(k 8 18 0x596eed38b54268e9f87117cb95248e29d1b4b28f3718f2e49531d6a2c4956883b3454e84a0c58884d1cd6970d531e12a082848135b54a350d6a4c8284b96a946a1ad541158615046a926b5265369f13e69c4ca13472345085cb556a9fa58a397fa5b0ed55654142460939455a2a0a12934184cab6a0a7c4fd8c68d1e6e4b0539e69629d0941a6e3152e4cd092653e630994cd9a5996a5e9ae1ad8a30468af4d726ebfb1cc5499bc0e217af20b3c8a59e4b128c8e2885ad2cca5085e9455950cde2466e13342697472045ae7c2cf894c5474dc978f418d54b841c246aad541158974dcb692e4a9729bebc9be7d3f8d8971628325441a8c76b717f63c4e8c14cd6a379a284d1d06354b931468982bd5b5418e8848d528d6a4cb35412e45aa82bd2125ab153e474c53067234522ab)
(br 159 (k 8 19 0x35cc52829994e54cd768c556914a5ea6a23ad162ce4649666d96256d1362c242a73564972535a2455695e8bca2b4d628c535e8a1414a531baa12aaa8ad12e4bca5284b24a592a89972c52265cb5c689b65c884add8a6b8ee3a1af132964b9ae55ac5aab51928a96b2aa8aa9d335e972425336295fa2a1a162aaa26b712e9f6ab644b8ee4d9ae28c51ab25b23ac91aa8ea5d6e16b4b16e1fb249753897324d7234c616b1d23b55315154d4de122971bc89a928f29d562f56d2345ac75356db04245563d859c246aad428d56c3ccd3e61c7d5654b13e51d31424ce21aad4ecd) (br 71 (k 8 19 0x2d47d5ac9929c51d1cab13984b0e8d941608d751d1d16aa0a376d27293d6c9aa368ec4ef231c9f0bd639ecc3ad6379424badd3a4f58550ca0934a1aaa952834916a68db6c6474914e49f524b59569559d7c2d56e639b607c12a53abf635163a56d5f4f9ae46cd76ed13cdb1c3a9ae53c9c5399cde30f63515272446751c89b5cb60e22fa26c736c2dacc8e34458d26b50c73da9cdb35c29d7a29d8e9f18eb7418c73142d936b729c6294edb4b94724497305578f) (br 63 (k 7 13 0x2aaad9f4a5e1559354bb9abaf66c15d9a51aac97193370c76899a6c8669a2649565bde54e46c3c9266a8931f4d54eac68dde56a19a8aa7466d8c5ac6ed613a7d272669445ab545599e660b751b14629a2b53545396a62b3427c9b20f369bb1e137f2f2199bc9669b9e436d4bbcd8c9aa72b5a751b5a9452c26ab6539a096346c9d31ccd6884fa8cab21a5e63a9eadc5a8e21e4db5bb1e135f) (br 55 (k 8 17 0x10475446c684aea8da678751d3730e4bb3633a12b593231cdb26d4e36e46f0e4b94d51e6e7d6159b5adfcab06746efe46d335ff0ea392e25d9b24c67a5957cf0cebf97f56d772674b66d37638b12ccd731d2fbf0c92792e3398714e8499d9a31547af16a68884b651bc391d43545939354348ea1ac121adb3642756ac521a4eb452e61cb72f4c518a6d9b2974f8970dd276b8aa91dc3b46b512956d4b4f63a86d044e54a23a91504f24e549aac245a9665bb458f5f) (br 79 (br 175 (k 6 11 0x1b315474d55153914c8d8c7df941357464f4a5c770eb50551e49d4d51b5adac4e6f2a0ad69913d474cd31d6a335626a8c75b95709) (br 199 (k 6 11 0x589b66689d2d4219aacd5ed0787162669bb44c5393d0633e6c66ebc8496a2f2a72d6fe4d592a3cdc5a9b23c8d62ddb6972ae3392eab) (k 8 17 0x8d8a6474d5c38abaeec39f746b519a9ca8a6c9225a93a55a9c598ab6296e16eaca0c974dd8e28c8d649ab0910635559a592e55dac4d5154f4facd9aa51eb3332666a99a6396a5186a926b5274cd1093eb0aaca8c5ed0dc3b1d06212c7244a3126639aab51983d9e499a750946c9b15946d06a319f365ac424fa4ea363d9aab54cd2e2f26aad462c245a942a79b899a12a32d49755dfc52c6ae1cc3b479b12e9350cab5a87d66d43354cd8ce6adfcab8483ed2dc3063dfd064d89ba5e6cd52ac6799a83cf157848ab998ce5ed1316b4b16b376386aad4b92ad2e2d49d244d90c98496a3ea66a31463d9566da5c52c974dcfa28b1f3fbf26ea58e65592e1727d50d46274cd19c99a8c5b972972aeffaf))) (k 6 11 0x192a315cb9192a3a364256b505824e9b252cdb4f56d2f56ab71063d9b64992ed717a5a94b4f5595b941273096db1c2452eab))))))))
(br 155 (k 7 16 0x424c95b4b914758d5d324d56299a50468dc462b262a05ab14cd355494fa8eb8993099ac6cb8aaa52cbeb3b7113ecda795eb1cc44f58a669aa57c9c314c156aba2c6a394758d3e57b167a2a2aeaae60d54152ad4f95f3d669aa3145e99b55068a837555cae99b51306ab5f58c849a37f2be2b2909f2bd4e27a8aca527849456885562aa6a8f3144e9f11) (br 90 (br 132 (k 7 19 0x135535610cd36c7d284c519ab391eaf93a62a546d52aadcf63a6a96927b279aa72998cd12a66c7dbf895daab71d15a60a7335356521b666a7a51a7f1d4e49eacf338a94d524d51652ff9b356673589d545854f2cb554f5493563a2caa4a9f1d615795554d9c82d2badfd4f57e7aa4c766a5353d555358aa264d53d3542a6aa9ec56674b292ccae255549304db4a9920b2c8d54a18a9ab41) (br 148 (k 7 16 0xb3a626da275d364678fe4f95edf96d586be9fdd4a4e9468a631523ad55145eb5a8da933d0b6d7eea30575166931667d35489ec56b586ba576d20954f4f375304d95a64e145433568a4e49cabcbcb062b554d42c35d2f513254346dac8ac2a4a275f8e8cf57d3f69515a08c1456aa66a6ac9) (k 8 17 0x13d18f2bd4f5c67b1b296afa82274c12be6739296afcd444ef227ab9a58d50d1ae9ab5550e9227a4a98b552ab4957ed22e569314688d149a874964961524ba946b0b3ea4d7cc3b62b08c1b1b6da7a934b9c82e499aeaea1725edb5759ca8a9d292aa984b12aad90c968a938d0be9926dce54568a925acdb5c8cf2aca1b6d5b790dbbc8d9aac5456972228b92c92a5a4bcb657a606933da0c7424cc3a9e5c9f59b51d3d0c12729d58d9e4e4992e55e5ad715767e47577a7c569622a5aca96d99aa6a6b6d526aa5a55d2eb4b06ba5ace4fdb7155342e62b3da088ad541831551d9e9fd2c8aa9a9ed0626454c198767d9755c8f25d672bd3f53e2b4b1138aabab2a9a9ed063731))) (br 100 (br 134 (k 7 14 0x15916156e1268ca511212aea6b2746caeada88ac29ac744cd24576921465e59a6d52b095263a25527889279a8d93046088d27eaf0915f33e12bcc9c67abf5d3465219e5d53f29999095e56b3055d34466aceb8cce2b5526a585498ea228a94f98a674b286a4853c5662998db94a3b41) (k 8 20 0x1824c4cf53d5f6698a4a52715ac584cd429d822aaa384885195b210aa34244f9ae5396e0f6a74258f5512a56b04428cad90d1ba949a5a275f4e84ed3cc13646ca9cd15e89f50c9931c610adaaa6a29e5b4452a58531a5a9c256ab09668afa9739544a8b4452d433892aadc24a59b689b658a15a5544ca8a12608c7aa88295a0c746249968599605692bf510fe4b93a3cb6260923414a895334d93284fd65815a4aca8541998a19c88ea54afaf450982cd1965225453eb3334a51219a35a85b56445f19f1313252a8271989394a51d4c55fb684754daaadaa1adc67a66ab294752148daf49d2a5a21a2bd2548d25c51abe9d5c819d3f3795635c99a7e9627f1d4d51bafa8c4cd1b51a4429e849a2a38e95f3691a97084a7cb733e96afa758b15)) (k 8 18 0xcd2f4d54c50d26209f4e8b659cc53faa922304d114e68cc6725b5399ac545e95d2644a85b1fd4f095259a314912f4cd2dd3a4b833b3f4f25d875ac99424b72d248a9ccf6089913aa6b448ac255f1d068d548d5c666554aa9a3155142853a58a44d93063a0d12e56d4ec76725289d2a4ab98805d4e6aaa12e52a46c565256857d8f152449d2a4609152449d68aad7a4a51d6a827d3933cd98a94a56a86122ac426aa6aa8a60c75154cd3146e1b41))))))
(br 136
(br 155 (k 8 15 0x9a9ab6f63c9f2bc2bda22be12998bdac6a5ab70929d334f835577bdc853156e9f470b72ae125dd63539a229f0e5de6621c558dc84ab65361c28577bfa8f33156d129d5e2bc1ab2149d15aac2533242a8a67472f699dfcd1c793149d334e4578b2c85314d53ea3b2c27b554e43f43b1e5788ac85334c53e26b21a3dec9aa4f5ba7d4c18a3362a6aca455996adc9e1219a8aaad5b32da215727a7d7c1ed89bc853de53eaf935514555ba66a6aa2c8531a78cd2a5a2db) (br 105 (k 7 16 0xcf63c98acf6f5dcb705eda4dd1ab1957afe4c6de119cf9632795f5b5acab67d1c19a68d1e5228ea8cf5398ed7c26c90dad5ba38ff570a3a12c3aacb724d5e2f8bacd6debfabe3fd4c122aaabd6733ed65babe11956d0936aaea2cd49e9a3214e467cc68f4b26a98aee5b898dbd7f2dcb5ab6cfa3929afaaf131432275f11e57d4d5614ecf57c8b54cafad99727) (br 110 (k 8 15 0x335755445cf0a344af5a54b3068f392a652d5da3819f4784b529cd557d9ec84a9abeac94f54d5f9cc5490867a8ca7b0673130aed0c68d1e731928650d4b9c96f55d5d09f53977aed1cbc9929ca7a2d755a3a974f908aeaaf47275398c9398a81f54ba78df2146627352722df530c1d3ea7395585d556a3564c7af84769ea330454e9e1bcab67d0db62ab4f2bd5f0feaf89cd7e9edb19acf9ac9c6095e0d557ab24869e9f1eea652eee2bd6f53e8e2aca3aeea329cad2e44fa72a395aaf31d9f33) (br 140 (k 8 18 0xc1364a1b3429a855759598aaabd0b1a634766d14a2b14d528eae94537860a6347539333d27b1d0cd19a9ed1eba28ecd5d68b350d1a3a6a5298b390514c1556d668d1e622d7472743368f5d2bb459a8d19cd2c5393251d4d98a523356931caf99ec19a8cf9cc4c36e8698a8a0955153a629b71d9cc9c54ca3aeb45669453358a19ecd365130af33559a2d1d7135daa4d6ca15366cd6ba35d6b0cd5793f47146cf8682db5333efeaba7cd74e67b33) (k 8 16 0x2125cc74aaaf2b9ada86cd42a54951cb7d4e43134e42eaa2daca73468ea7cc5150b94d531b5abf431574f8c156931a397f5bea7332c6b3a9ead9965596e26b4f63ea60de55b3d6f53c1bede1b6adad66f2ad9f55a191d899775ad5399898c344d546c52d298a731d336b5ab6cda389ab3d6f53d55135a799e4fd1ca3aaea7c4c67aa7271474c59a8698a8accee619e68abb3153d15263432aa62973210d153d318ea2b390c6b5a8ea9cce9619a6c939a1c751328f291095766a9cc9ebec9)))))
(br 142
(br 163
(br 110 (k 8 17 0x44a925cabc33d5544a925ca2d0919e6597a64a445c9929712a6aaaac12aad32d2da97284ad48ca924c94e2aa53c86f20c5556d32157e9e242bab0555a08669676098b2118a3399fc12045aacb4984cf466aea849556242d572a4a1264d06434308f2855eaf857ebdbf67d7f27cb195f192426593e67b7f7357ef22d2ab3451b32c5ab6d5b167bdab66ddccbdb46b3926a1d7e9e18a60992951b436cab5a992d12cb4984823d5edfa9eb518385167d7b7ea7d155fa0ce453af2a4a121566dde50930b419ccfc4b9a6173411f4a70a35ca728b25ca79e4d3908af3147718aab28c9729c6a97262a7ca5a82a7b3c8da7e5e95adb5a855b466dad4a8a42b4d04a198aa8a434f608a72a29913eb553d9b35) (br 105 (k 8 19 0xa735c2f49b35a36af1915b5495a97a106b52f63656d212f4b64da3c27f1303708ef74f47832d2152d026b25c2724c8f19a5a93a7757aac1ac6899677136a5a36935792c14ec6d3c9e3b9ae5e95e1ad4b2bd1e17aaf29c57a3d566311e5595c60c4f4d9163588ba586bb58978d93f06789a9e8f2269712aaf559bca2b46c7ad22d8964da36bdaaa525313442f67a989a36f2df8f378a49a26faf890a8acd17250b5468af55e2ac99284a72bc19d56b347a1c2aede6ccd72b7139f95b16c9e28543142aaa634b2accb57856aac5b47adca795e5d498d04a72430957696574cf95eab5ec486265bcd89321caf16e5aa3cb38d8bbd2d16116a5a379f14e4996345a364f2beb6cf) (br 100 (k 8 16 0x18b2111a62c24254996793633d4f27f3e1e4a5c249e237354c6de24cab26c49a7c7729cd79fad44fc55b3cd709e9f5aa145e8534856a912123c922909218688d9569f2374f1b6379135596e1b50949cfd6a9712a1acdb25437a0c81568ba2993216a90a133533e33ce53114f3f51a745d5219aa624c48488aad234852d4956785ae8286c85495a5314e69e0725ecd44f33d4f2df4150d39af8d726d6b46c4c55fa5a26b5a36b72acdb9fb04a0a9e27d4f98a524c5434e54190b644399ea7abe19d3e4c68626335436422d55f94a7ecd) (br 140 (k 8 20 0x37abec12a6b5e642d4a3334dbb4c2466abaaf05adb55b55612c6862c26d266955b595556ebb4b16aa5999669b74531aa6ac6a29812c76936545b58afd8ef229286b3c5ab34c516d2db699aa936f58d4584cf4d11b69ed0cc0ab62d6baa28c0b04a49b3632c7099ed04ae97fa5996b58c16d8b536d9aa28ab1821d8ba38a9a6aad4b59f432a64a71966dde436cab6098a66c267b3f1352453a578ca6c8af0d7b3a753d364dba295d2650942865a74d14252a15ed126509304d9628bb94b258d6458bd3653655b366da4c4f84f678b72ae7e7d50d6b39153a2af659caeb353d5795d2ce9eabed233caf608d7abd9f57ec626cab32c55b6ccd9fca44fdb215eb19639fdad79b489fad4cf3467331) (br 90 (br 170 (k 7 16 0x569a23230926453a27792d6adda67b212124c8569326ac24c1b4a82b0a933519e578bcc86d3290bae7c97304cd956af94a869ad7466c6da4cd5949212f5619ed1464612484bdb48b5c25699ab12b0d2ca48d1a5cc41ab353461298a933f) (k 8 16 0xdb1b6c7a5ccf16d44cb920e364d9b7af1454fed6ab09ae067aa09a25dd5b17be097b3d59e72594b9908c0999c1aeabfce6c25b44cd356198d2c1569e982af33e7290a6a33e6246d8f2acdb14b5794b27b3c98dbe839b05b575c0a43099e972989a2b08a4b04bd292b6ab4a19666bae49ea8494b4531a0e4433b3559d5b6267a2e53d9c93d90a624c567576c20b990a6b3d26b615b4b7a7e4ba9f492929ca7e94b4531a0df457a2633c9f6dab6b596d14331586977312198ac24fd1365d7f5cd61b5835e6a126ad1f4c590cf56184aba2ad4f25c5b97a609266aabc3567a90a636f262a4cfe83690d1af63ccf56734672666c21a26ba5d3f5be835f)) (k 7 13 0x2441a339519224e489a2a75091aad92ba848cb4268210653c255d022b6290ab66a468b96ad05824e54127ea34e8d1234bd0d52349590ae4cf3049c98290b2c4f535a28c547d2d5e4c4d106529e7a9fae6b0c259aab))))))
(br 109
(br 140 (k 8 19 0xaee3ccf27a98dbc688b54b84d8be6f67d4e6b8b53353e1cc3713e1b96f9f16f6335ed659d4956d6f5ac3794eb7ad62dd8f4e286b516b3d17a62cc4c13371f3f2de28c9f1fcb716e971569b1836312ed79fd4c6793e5bc3749f23f1653ac6cf9af835ae7f4b286a2b36adb4ec18a0a875d72c29da760eb6a1e246b678ab1f95350cb1b4ea1b5e6f27853d6d8330e35d4cbe1075b50d83cf8116609be86cfc795327baf56d6367cfe4b8cd96e4bd6d7b5bd63bf85a94e6b84f8316e6be3e7f2713e4d5874a541aea722deb5334c11a3a763e7f13) (br 110 (k 7 13 0x33d4f9ca7a53d1b9ad0ca79a22451ba0a13270bd4793ec7cfc2ac55c9d4b26a68b2f1b44d9e4d93eb5162628c55aa5ca1a264f67e1625a55aa71568793b342133d4e535a1a2608537906a72e4b529e9793b1c63c55a1c3f1bc519724db1e9e4258f478b569c8f54c9ea838f5ae7ec1) (br 100 (k 8 14 0x3050d146ad0adb6ac2a49296895d98ad4849825256a20a55151531fe82bfa6a2ad6b4d4379569ab3c9fa1863e869ac9e9e9897f5bd4f899314d49aa63539fd54b7941679154d5095567e8994f8ddccad8cf63ea64fa9e126b542491364cd141569311f4935aa5c2556a5c97a669fc3ea1250a9c5bd6a84982d79f94f172a4cfe376926a1515969f7767c9f282cf66e860633794e614a11f4a7d384e6b85acc53f835ae7f4b) (k 8 20 0x28cc1c1ad73f252b7aee16f37b0e4bd6d6758c4259f5363c8492ec3af6b1b1f7f9386cafea2c9d35a7a6253e26425499f96f53c9f2eecdd0c2e662a4a724f5314e6a73fa58b7a874bb992727d4f4fc98a8a9ea72292a6dad539fd2ed2b50c791e9fa8ab72c4b94e91a4e57a569b246c60ec6a9a87272eec1a86a9a968ddbc3f28650edea593cb7a968da4e5f13d556c6a1ad650d73a9ab6899435ae378f066edec1d8d539396fa5ab6899fc5cd4b53955518fe4d9ae44c9b52d8f4f0c7e1d4f5cd4ba1a269f0b95396e4fcfd6a16ec793eb54b867d4d4f16f19d9f4344c5b93e5c996b5cfca791e8aa269fb055741))))
(br 103
(br 141 (k 7 14 0x27b8fc3b744d5396edcc63cc9a7977b786fb184871eb5614d5ad8485934f56cb65d46344ee741141bb85ebf8dbddf4e27b8fa7a4e2ee7b2ee93a1b4c3756d9ca6a2d4d398d2c2c6aed0573a1adea5e6c16ad99bab1335132bb4b9a8cd44e52375795b49aa92cdd2e735f0d7a5af6b994bbbb1e4f6fe4c4d1b7864d2ec6506be504adcf64f83) (br 137 (k 7 12 0x1352dc6fcfeb3afe3770eb7aaccb0b5a98b52a33968aba45682505a35766a9ed2c5aaba68a8294d7c4e55dc3ae6af95fa5d6c5ed5b32ca0d2d499a95b1accb2ad4b9e97b56ccb52c65ecda7196add4e734f) (k 8 17 0x16716e6484a9baa492c8366ebeab32c4d4b7324cbaf94532f1f7b2829ea6abde0ca491665d8c34e8aa8a9a6e9929c9559a97916b8732c8b12309346be4d49acf7075b15bcd8c6698dd34d269a8554d573576be121c7b3e56abb8730ea0aba17b4cbaade66d7cf635866d19374de699eef62738b0d1339394c521cd93e61ef77755d0c1924996f8765d5f0dd675bc9aabd5645ab62dc28ccd648a35b9265566aab2425b1566b1a650f0eaf945b9d6c2ae6a2ad6749a2c6496ecb93d4ca98c5d4c33b5783558f61569ab74c91aef61a75f326b6658504ce4faeeafaac7b31ebbdee874f14f49898a4d35459394d53127d5656c8b4d4ab5749acf6be4f7374b)))
(br 91 (br 187 (k 6 10 0x13156edf4b57ca596b28cab90817922ab26d5e2c54b59ebe0f72152c9b2bd3f4328657cafb39672bd465881beb7552acaf504d390c9cbfabf13) (br 181 (k 7 16 0x58d5516a1bda68c8a4ad4a79fcf44fd2a57aac1ab3d55a1c9fd9c314d75a98e69ac455c8415ed9dbd6762d564fa7f5327e6b90f5b162cb073b796f378b7aad1eb393e2ac7612ebe4f4ab9f9974b02d67b4b4a6fe4f865cf6beadc4c3254dc789ed057532521131699615256a64d2edeb3abe2c4c952d674f67f1b) (k 8 20 0x2b6659622b739536269e997a5cfc36f5b1eccb2c67f2759cad936bda976f0559971913d9cd2d559fdfca99262833d2d9452824dcfcf633e4d9419eacf4355af6659431268c88aa4e873916aa0cf42b27e3b0b531d269b32cc389b3789b9faad53a597b2c459c7928cb15e56a68d6ccb938b5505354a62652d13113a0913648b169a4ccface899ee375f13daface54d3d50d2118ba9c4d56dd8f61932734ef6658d344e37b3044d3d3eadea1f2c9650c89c6c9b32d7b3d93f1fd275596f57c58a9662db32bd6357e7b3f0d59fafe4fc4c90c9ea7a70a75eedecbb0ea5a26bf8b956d272c5672b6a9cf4a497231e6a47a7b4b296b3a4f1b26a8dc4ebf9b15eaf93d9f8afa6d7559f16bd99627d5f4fccb34e2657c57b2e4e50d454fd274d6378f))) (br 85 (br 181 (k 8 19 0x44eac2585e6f6dca70de8f145265092d46f57ebc2424792db7b7e9d97119b7ecc8ce2c1bd2957e1c4c5295794f77087233a757b162f891bbb0f9f14b55642b08bcadf21244b5a08a5a83092e67a98d3c2834f5792e53f3ecb9292bf0e9f27ac3ade94d7c304d325f160b3276973d4d47fa789719c69a82a59bd5e17d9f0dd4e33419cdeaf0978b29c4e5a448abc57dfc4c55e4b67c25e2f4e12ccd19a2311650c5119cd56697cbca964d5baa0abd3e1179f1dc259fcd3296970debf3f1215869e53c4ba33a761e7acfafe1fc6725d3e48692b38a4d2ebe27d4fa9869e42a8ad34f27d53a08a590f6f98a5313) (br 187 (k 5 10 0x2bca727d7f13517c835f64e4fd7d4f52ca7afe4fabf13) (k 8 18 0x13f226a1a045792c5ff16a5a4c093c5ae62f9f89664a6abf95c316d5ae6bdade3fc9d13a797b44d4b478815ed3552d5e8728611653cfca0d3e6a44d929f2864d4835ed1e2262f5fd2e12f434f9430c13366a8f2869f25825f174352c8753d135ecc5c9cde52d135bc5a93e48d0d0212c9faa71349c25d0c9fead2652d134fca7a269f64d7c5ff16375195a502dd996bd88f5fcae4fca7c4d3e62c9b12f2713e3351f4344ebfb327ebfa4e22773a789aa7a9fb751952d021355793e89a7fab62c4d67e43d2c9611f4f1fd3f2e87f648c5a3c9727c19a68a3c973f317132f7270fe93b26bfa709ac9eded38aebf84f66a64c9ebe57e960979a9935fa1e6c0964fce589c58c95f426cd47f4fc9aafa8f93847d7caf064efca7c595e93cfea66ac47d7d7b1414fb4f3fa78af57d4fa595353e2783))) (k 8 17 0x5155d12c8b4e49b2735b1ae6687b1ad460faa365cfc4fd6aa09439a94950e734b282b0a734f1466599a28e9e94c4ca08b0a92a1cd4a4ce5931b0dd9f95f20c979a89faeeaf8b520c974ea4335a58459aab5375022973f56c9b146cb6495f44c25c7f31cd3ad96c6b0b6af9a68b2bf9b27a89dacb7935af94e14657efc53a7d5f9fd2d2626d7757c57d6c57e6c34c7731cd64baef6b0dd4592eafab6bd9369fa188f1fcaf89757d6389a7ccb1ae53ad6699973f3d889d3c7f23caf27cb79365393f4b438d30a3ada425b1abafaee7b1ae4f53))))))
(br 148
(br 134 (k 7 17 0x11515f28cafa3aac55ccd3f1578499e538cfa3858e8ecfa9866b3c9ebf8a1a6b09504a74f8cf51cb1a8f5f5fcde3f82a54e68a12cf57e4e3359f0f655996cf13c679bc7f5066628d67564cd5067ec913f49ca3993333459a337024cd6b346ea2ef4728ea4a62cd19b3f4ceba2868b29d336c9634fc4a94666cce2b190c9558ab378fe5785694f4322d9e2ae7ed3) (br 138 (k 8 15 0x13f1772bd8d58f1e4dd33bfa7e2d48b11b5a9530922741af9434fc89d7ed69f09f57e869fa664fd639b93734c9bd7ef64dd334fd59484b64dd3f57d7b4d93734caf4fd9657d6b4fe36b711367d3e32ca9b06cfcdd5e2ab4314666a2737afa7e0a35b66eb3a7eacd7e72ab0b56294e57da29882bf63a9cfd1b50e322633f46d43a08c7953afd0d6755d7faa8a096a9f0a7b1a633f9bb6c5ad7b1acab4685aa829534455a9e9a34eda554d33259a156c90cb649af192434199919139a9d056357cd38994334e36cf) (br 132 (k 8 18 0xcfaba434749c4f8eb434cc93a86a3b1466afa266aba8495a686694254a7c932dcd733d5a609839ccd54519a68b541969f15eab19655add770ab2dd5fbdab74762a9a14262a7a9f2a6ad58c2bca75590eafab747668304ad55d55352d5ab37113568a751ccf66a8a23caa9bc7f0abaaabccf585aad31134855a2be1a90b4d3042089f1eeaaad15b9166866d56f20c74f8fe67d354210aa1b08badb5392b4216da10a9f56a8d8a68b2434caf2ccc133eaa5aac341) (br 140 (k 8 16 0x36533122d109135e9ab52babc98d2bd5fa094e1754d153ae962c1628a7a28491aea39b25d2446bb054d09f389552e8ab36c7535d825a69abd5acf46b9691ae64dd455eeb3d2369fd344cd1b4fc99b5d475546db24fa19e9f3255549d756a27b5d4cd812a6bb962c15e94735e8b3516a53a66585b1304aea7f4d085174a259cce34d3facd1460a9b3da3819d5934d3fa2d1d3d4894710a2e9a745564a2d0c5767a3ac9c9acceaa57c57abe5353e9ed1ca29a25aaaa3067adbb1852a6a60a9c554fa27f4da1946b54cd92cd0b525caf51445b653eaa9452d2a6ada9aaaa4f68b6b26aaa9f44f5135a8b5668b525cfa5558379a396324f55514c1a091319f5528a9ad1e6616e4d962b525caf27b456b82f68aaaad5a2d5) (k 7 14 0x548f335514d528ea1a4f3d27a2c93349d47bf9f466a8a2ca546ad246aa6666b4424e8e5b98f5a547a98fe0adaab34d567b4c29c2d55f4736e7a27caf9acdc112cf5259a62b244f9a25c86ba8e6dad53734e7a1636568f3d5355e2d53d1a74d6795549e8b41)))))
(br 163
(br 134
(k 7 14 0x59cae93f4b2c6bb99e56cc2b3b4b5794618265abc9f33c5195f4f5592e313456155517ad51aac16e85549567ac6a7b04a964c853127e9885973ea313e67d5d6f4fcb5a9733848cca7ecd1aabb9aec1b48578ea9d4fd0936c9fb368b352de678bd32cdb33dba648334c184ad6a0c64b58eadd3266a5167e26ab1ab2a2c667b1b)
(br 132 (k 8 20 0x12115b29e4f95e6a9a66796add90a7e4866e56d3f8cd544cdbb450aab064267cf44dd412b4952849bd256a6a93d4dd8a64835c8f58b223c87d325464adb4c1e34db1ae4fcf4679a664d3428cb520d622bd3fa98b5124994fb3452cdb4f4cd2f95b2693d4a89f9bb1435cb3277221a62d4973e9126092a16ba94edb419eb15a56b4da58af27c55aaa8366b56322f2a4ad4d526e64b146692e4e9a613f9f6dc9709fcf92f1b14e6bdbca09ab3f2a7395a87d24ccd3154719898cd04f99f6d6a94a6295766d2c5be9627f37139994d57455632dab52388951c722cd16b792246a96aad095559a65347d1c4955a858aacb556cf4465552b5562ae6e3c8ad3356a64b164335) (br 152 (k 6 13 0x4fdad3f668b5d2cdba2945ca8a99a6a8a97790af2d6964b85888ac18c99269dae42554cecde9ea082a76f9093f4b0d390da5755453f5062735) (br 154 (br 141 (k 7 13 0xfaa1a6edd26ec51a66e96acfb2b3d18228add335954c86eda45eddd8d335390d5b48ddccb1a66ad76d127451a6cdb7ea28db15c9fbbe556a16a9f596ba2424f9f45beda36e8ab511e486f2a1b74a2b568319) (br 137 (k 7 12 0x18aa334c5049fa7ebab513e9fb345a9a61aeb516aa75767e4fd5d60da40f29f2a73f1a6cf5a8b553953ae8dda0ce412e54e7d8f192a0dd5514f88c9ba2ad6a8fb786b16ca0867b5aac55b6ccb56d9e3b6db035d076ea8aaacfadf6b56e9f212aa6e99ea789f2d4cf334c14fe3333) (br 140 (br 187 (k 7 16 0x1824593a69a1cb735c1cc87574c920d9a3358235d3a52d5b69b3c439ae6ae7d8f06599c6eab9af7f0c122a826a96f5fcde5f06628ccb314d214a4393aaa92a50a0cd76a8cb16543284c535d6222c9b2dc41aaf3e354c51162ca0cb5b5f2219ccf2ad9aaf1ba66855997574e8cd338162d55ad2c2f54d6a99e629bb213355e9f) (k 8 16 0xa5ab6aba673f15dbc97936e72ce96619a8766c6696ad527f0239f1caea725759a9e8331a49f182d515d266424e9839119e4fb3416a836a93e9fabaa0cf702af0b727cb15a827d6b6db494b9c86793e9fad5b6908c12c5216a98ad719ac1a722cb795056b90ecc9f9a6354b15793a5ad3f55d335759a3076d36e722d2b5b553990ea40b53069769296c1ce6f227e9f0d727d213356ad5c093948666199b6a7e57a86b2a7d6faee7c348ae4f9214e682574dd334c1a8339b6e546b83149929d3a42abc6297a284b3165aab509f2dd6ad70afb7afe6b91e67b4e9628d6f4ff76132d50ab5ad623c92ab54fcd319e4fa8f3e5755b14e5ae65bd1aed39082cde4a12ccc5669b745)) (k 8 16 0x5e4c537aba9a6505babe8d3b4cf5732f2ae8dba0d5429d5ea0adf371babcab618aaf15e9f9b9691ba5a9a779aaddcbc8bcddeaa5d67aad8af9be7caab0a9baf215f37628dd33d725e54d9ee542dfbf5dcd5322c7af6c0adf536e86dd9336d512f2a1b0b6f6edad8d069d72c89bb75b5aca1bb6bb7cf4cb0dd696f2c6d6e82374bde055b70e6e324cf2a65e5a92a5aabbdec54ccbbd8b5326df6b17bccaa2dbaad3c2b61b779b9b22d7d3d371adba4dd8b45)))) (k 8 17 0x159546ea6a8b91656a4dc6897b7919d6f53ac697b1915ea793e5bccf56c54d3d1e5e5373598f17557ac647b3d6f53ecedda289bab7195e6cb210cf15f6757cdba28b3a6e67d15bf53e43390d9a5ab2514c16ea429cccc47943130af23c5acdbbbdbc6a9aecf196dd9b7950b99966ddd533c78dd36edf59064b76d66dd3cada6e6ed164229f214cd3f89d541a65a95f8f2ea8ddbc579aecf17246d5b6ab1a5accb50cdb59d5bb496b4dcdb46edf4f0d5464b5c0e543556a6985ae3c23daab296b6f8cd8ca799f131494651e233792eb67c09b31b74359e9e53e26aab76433d)))))
(br 166
(br 154 (br 134 (k 4 9 0x13f8ab25334c52737464c6555) (k 8 17 0xad4e55d2aa38a62b495255672b52d2aab32aca72dd05bf32ded546edf53152d3a8daa2c92a29eb4c5d45e467ccd74bcda6965ad539f8a2de53d9ba4218a6693ab50a9dd56b7926454d3f4ed75216489faba9f5e6e216f89d2d4355c6dad73f05e4c5636267d50d6f5ad7545287216b91355c54ed33f27521aa9532b62b6b5afabb1b55c5a49da9adac6cfe7319121aaae29c91904acf6db4b6b893d552146c4e63719679a618d8cb52c0a74429464ede59226f194854913f552337112a50aa2c9668554cf66a7a58c9c699921a73d5ac851b56890d542d55b25caf4fc64465555256ad76ac2464a6e4fc36f36348bfa7469bbaa6c919f712969ba36479928317989aae9fa86d7236aba7f398c9372fe648b546d574fdae57d574fe7319b69195a55f35cd3b0836e6eac9374fe337f232d734e7b15)) (k 7 19 0x12157c6ccdb5f672b8992192aab3c325494e6aacad4c4536c9c992ca9944ead54590b7427c59949466d6cf1322ca324f9b26f0d78c9b2b790a6ed52325251990a7e99a6e2258d5446dc9d4b0b56dabf434651b4fc8dce53722667a4f336ea8a484ad24f559ec2444d718cac22be5799f199caaa9e89ed0d5753d4b909555853d99c5458d7122ac9a1a962bc9edbe669fc3531))
(br 169
(br 154 (br 138 (k 7 14 0x1735f4b9cfc2d6274b57c19baec4caf29b7e5aa1253a9f3711948697332ea2d50a274dd3350d4c97550f3a609695645acc4b93171a2275f5bc7fcdb2469a42a5889a84c957d4b27f193153a50533deb5a17379464c55eb1a4fcb997389a7ebeabf4f4cdbb39) (br 134 (k 4 7 0x2ea66ccd695154329e57d9b649aeaa9bb27) (br 147 (k 5 10 0x33a5bcfa4498a9cd54b90ea2aa99ab74f33e7231592dd26e3355daa8aa9b6b533693092ab31) (k 8 18 0x55ae657913324d7b7aae2eab55ed6f33cc9bf8b592f13179566aa6ad7b2e74356e72dd324bc9ab56e725e56fa1d069e2aab9d3d57698376f2a8dfc8f1566e9ae64dbe965fcd70dd326ff5556c62d6a4bd3e662bc7f1134f95ad994bbb8c557dfc5ed9d564bcd7565aad3c505094fa9ec99bc8434d6a2d4af2f58a668bd86a93284de5a165e962ad4b5ce7e27e5793a6aad4992bb0929e6e5759b19cd56d49799dfd3e179a5c4ca1226d9ade4790e44d9e5fd5e44f1ecbaeeafd54bcacb37418bfaee43ade67cccafcdcb7abf1304dde4c55aaae2ae6689cfd9215dbfabeb7ad43d9169d29450b54bd05bad569a5abe3552e69cfc5ca934304bdfd3f4f90e67ccdae1416e97a47c4d5f55c3757dbcb2aaea12adcfcabcce7319)))) (br 147 (k 5 10 0x2acc90cf5beaa32b6e4253d19a2b753106ddbeab09) (k 8 20 0xb1d7d8f2aa2ad4f8994303ade53dbaac62ad73b7d55ba2bcdd5beba2aab19ae57e3ccf5bc5ae86acd3d5d6a8b3b3cb1d3c2ea60b755baad0e2aa584553d576ab8f1b6add3e6ea2c848a9ab3f15936e9e554ad6783767eaf94b67c563284abaa2ce4a29926e84fccfac93fc5a8b5519ec98a9599c833dbac6a7b15848aa9938f5bccf90ccc3246795f335bd4f516421ae64ccd638ca969fc344f89fa6f6327e89a6f550b54693a3057ac98aa8a2c7158695b31)))
(br 175 (k 8 16 0xa1a969e8db93b7493b54555494f4ad5a99a6a939084dc53e9c89f2dd9236daf3f286bdd5c5adae42672212c90ddbca133935e874b27e4fee2bfcde33350304c984b74d59385590e5bab48335cc91926b89716ad705bb5d6b0930484b257113ecda5a6f199ac4c6e93726e569a76d2e29cd246698215b4fd2d375255720efe336e22da6dabab5374a0ababd9cc666b1b28612f4b5c4b7b2425d3e5bb5c5c98ab69ba504c9464d36b9794254114f426da8cd2d755667343136898d36b941595922f2b542565585419ccfe6a3749d0c75fe32a0836d6b792b6acd05099c866c64c537593358d8db425135c53d1b7634e444e8214f4fb34db1d4834f6e219bbda369f36eff355566f1502d3095062ac9554ad4fc8c860d04a1ab6bfc2592292c934d5b1b53c569ae53d926ec9e6b0d) (br 172 (k 7 14 0x15513f6494f20efe4ceab3527a8d91544d1b52e6286a7e1af3f5fe6a1aa62a12193338aa1b6f2128aa1b8f19286a7c93dfeeeb71696494343527485baaa93350e324cd3144d1b0dd2ad3eb29ab1519aaec2583a59274653515535e66a7a369aa7315145555bb212aab1b548da7a98c3682cf14b64aaa49d0d6e94356d134fe322429f4fd4f5566e24f0902aa7355575456ec8490a731543682db) (br 181 (br 144 (k 7 14 0x1077f25c67b74d31578d057d2d4556efea1c64b7a9ec78d5635775be86adaae06aa7efe57aaccf5be67551332b74346d3e53d1b3d943cdb2469d566d9772bcc3b3d67155558dd4d50d6dd3c1bdc36796e575576fa1ab64f50d1933529f152cf13a5aae0b55693eb1992cf2de365bc64aaacf99d0453d9b5fe6aadaae8da625545be6ac95fe6765) (k 8 15 0xb8aab194250d232a5a8236dae50565649194f61256a1b3f17120d574f0d74fe2aaaa8a20cd33249fd2d5753cad5566a86cc41b6b920e2a2969f23d6f05ab5cc92b509a5b3d5b1194fcfc648c9254b9526de1a686b5cad3267eadade6b1b08caa211b4fc6551bfadf4b4c435c5baa37f5be971553e6b1309fd9d4b8aa7a057d2d3d336fe335926baab199a82ad3e649af1919f411418aade1233c66a825486ebb90eab8689ea9715514b14366221255ac2a8dfc8cb3d8f5bc5be96b2ac2adc5431d9e3fd062733)) (br 109 (k 8 15 0x1652242f4c12d6aa32c842d4aab76433d24f4514360e4e8da8a9e86796b5551643094c44f99e988cf4c73655d438da728995558caaa7e6e1af314e67f1511b5164233eb6a5a9f0d1555a92e29f7727dba53d921634f2ff771515de9eaea7e6e2e5554f49cb745a91ebda084faaaa0cfd5b236ada277727f378c93d44d550c9629132127ea1c6446d3e64b36122cb3f44d37232b79bab08d75be86ada269bdde2a50d2753e1a19f4344d274dd3f0a0c4d272af3790a1b4fd995d2134356d1349c8ccfd4f04fd3e428caef37d38aa9bb274654b236bf91b504cfc666e89a7c35e964566eabdbc89a3f3735) (br 103 (br 193 (k 6 13 0x34e6a13913e50b5e32a4cd4a0cc696b18a5a3269cd53d1219ab0e9ece6b71b139d5af6add3c4366b27) (k 8 16 0x1199e95daac85090c993a969995563cc99093963cc94f632dd16f59f16b9ac6ab99689a9e4858d2355d376964e53d8dc544ce428aa7a98a9e0adab5a7214f6370d09f35c838c837c8519435ba15d411969f6488b699332b669a9f1350ca1c6ccb3d8d32593929e556ef214c5094342721b99333bbc64a8a924c4b2c645467315a5b1eb78c9b472163e9f132e6a7a1b275594b10d569aed5236ada1a331eca5a7d262862ad434ce97212b7272971b4c45069eb7a36a5939a19af152370d2b689a961af778daff19e5889dccaba9e89a4ed326656c9363e4e832662da2665a369891b848dd3249335465a7e2b4bdf97344cabccc45573c5d0d1bd98a8933a5ddd5b0aea134bbbc6c46d21436ef4322a50d3390a1b4f49f4f35)) (k 6 12 0x5551914b4cd5e2872160d4bb7c542976f99c349ba4e0f251a42c9266d72428ca1b55b79215d4a3c78a14550d14b6b95a93a869bc6ccb2ad5e2b657cdd434cd4b15e9b32d3f35))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, true), (135, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, true), (135, false), (139, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 0 := hmem (140, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, true), (135, false), (139, false), (143, false), (131, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3.main
