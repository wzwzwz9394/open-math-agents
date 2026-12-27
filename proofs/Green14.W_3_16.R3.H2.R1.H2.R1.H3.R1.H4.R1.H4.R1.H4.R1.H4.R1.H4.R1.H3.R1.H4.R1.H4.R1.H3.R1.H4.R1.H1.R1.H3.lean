import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H3` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3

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
lemma br {a b : Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor a (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 238 (a, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 238 (a, b) :=
  branch (s := (a, b)) p h1 h2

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
    (hsym : ∀ z : ℕ, 116 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 116 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 116 238 f := by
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
  have hn : ¬ Goal 116 238 f := by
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
    ClosedState 116 238 (0x1000080c0000000000000000000000000000, 0x24004700000100000000000000000000000) ∧
    ClosedState 116 238 (0x1080c0000000000000000000000000000, 0x124024700000000000000000000000000000) ∧
    ClosedState 116 238 (0x80c0000000000000000000000000000, 0x124124700000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 101
(br 97
(br 125
(br 141 (k 6 11 0x988ea7f2dc670898fa5e5f89c52aee98a2a44992608ec1bd828a98c2b4ab60a2a4bd2750d2e4f05f21ebe3352760d3157e5e77) (br 143 (k 5 10 0x13f27ea093b5b13a9fe2d8320b631933f69e98ac7531469cac6a9d149faa6c1a5f29) (k 7 15 0xb9aa7291cc608864b8f64f0c95389d25d4a5483b926a51faabaa69e5f2b6516862aea6bf23ad0b0a9fab29897b0fe9092e5990ca321d561465990eab328b9aac55e2d43398b4922909cd5715666a9f7ba994f19248c753a53d314fe532f1525e95a5285bcbc7f2fd3a4fd2f0eebfa7e7f2fd562f67f53c9fb2ebba9e4f2fc3f97e5bd0cb9af72f948bb93c7f2fe8b27)))
(br 141
(br 152
(k 6 12 0x1375052925e998b8c7d2f61d7fa9a6ea1c4458e5e9985f31f7faba870f18a88a52fd19a448b23352a26a9b9d4ab528a933489629434dd5a2a6accb592f9)
(br 143 (k 5 11 0x243354bd5d2ef334f6a62bb3556d2f4f53918f1f631fb2713d5298345) (br 98 (k 5 8 0x6fc450f2b2a2b3c2b299246829a9931512e33eb266a8af9) (br 161 (k 5 9 0x515271456daa75f1bc49cee27afcac95393b3c7c97e5e92e4d93adf28b0f) (br 44 (br 197 (k 3 6 0x145266abaeeb1a8b55) (br 155 (k 2 2 0x21521) (br 206 (k 3 4 0x4a5274bd57) (k 6 15 0xa2a735f5dd2755d2f272939395152755eab7f2ae53a5e5153949d2fbff4c93927adf1cb1963c0963bba8a93eec97aae2abb75ed8fadf0497aeeb695b93e8c9ca4e51527aae5cb1a5eab957adb2faf)))) (k 6 11 0xcf0eedf4bcad92f5dec6c1945a9dfc97a8eaba67af30699aa66d88c97a4e5dd2fadaae4bd5756ec7a32c6a295b93e5c2f699d1d5faca8ab194558d5f3b9b78b))))))
(br 109
(k 7 14 0x48ef4609ad5523e565459fa8e93a5e5ed45a1ac61be3922e5e8eba52637121d4599a0453c7ca22a2c7d474bd2740893a04af53182448d61bd1f7c86f82a2a0def9408af3724ea29fa4c52d514bdc9e86b99274dd0fb18471aca7accb9cc4b9af649f4e29ca31dd0c2a4b3a795d3799ca421e8a94a6e53d45262a7cbd274cc37cdea64a5454dd53b9937514a7a4ea2d4ed64bd974dc2de52a2aa69bccec673)
(br 169
(br 161 (k 6 11 0x3f5694a52114648a43312ef45262a7cbd49242b5851e2d3da2c7c909cb16eaebdcdcbd8491d5fa90a8b27) (k 8 15 0x7ea233f2c6a2e7c4c6ee9fb3e67afc45d9e4719b2f1f24c4c588aea7ea5e2babd9531149c98ce4ce26262c4501152f94093f314b3cf99f4f040de44f554c50fd33acd2fa794f5557f9719a5e69e939275998aaa95949d02445399889cddd35a2d6c2daa9336c64bc88a069e444fd98a4e2cc8b28ca9335271d898d8ca949ccd248a0adb115acae654915b4cd49cca4ea8b1f1668f898cfccf47d4f585f253d3f4b62337))
(br 173
(br 153 (br 155 (k 5 8 0x50d5f53cdf33d1f286bd9668fc142a4df9f9166371f11) (br 162 (k 5 10 0xdf335391054d55a53946559668713a3f946608c26694f47d176fe2c8ba3b3d) (br 85 (br 176 (k 4 8 0x9fa2e54de44718254acc4e99ac522331) (k 6 15 0x4fd4f05fcfd4f4bd7745cd78b11c4298254acc2a6a288a8280b14b1a4f554c41acb358d774c45e49c853b94fa724e8ba6399)) (k 6 11 0xa8c5ca1dec4d6b2b1a9f3f08b59a7e8b97b45cb30f97b2cd172b8855851f67d7758d27d394fcc84cb4e6790f113f50545f169d)))) (k 5 8 0x98cbd1f09120afd4ec9c274c937ca38ba4f450ee5993557e7f37))
(br 177 (k 7 15 0x2ccab10f59a62aaca49faf7615145567e3e58a28a5f988a290e5f43d662cc6fc788e0ff3f4bcee5fe2cc5e5c98945275669fd3c9f888b7d665fcdc59a6e515359fc7c5e9692944f30ab32227ecfd3a2fd3f2f659a7f334bc66e7f1f9494f47d0f55e8a4857b4fc2bace6f43) (br 181 (k 6 13 0x27f8b55ac31d5dc0ee0ee7f3f4bf9faaf175919f2727a37cb3554cdc5d14475119f98a1dccf4fd673726f1f29e4fe4e4fd279b91124f054f68b43) (br 185 (br 153 (k 7 15 0x22d175ed3f09129d1d599125dd4a53d556359e0becf5dd694fec29d2daa7b1abb8855dd8dc589fded8bb0aac33caeacd3fa7891336ee235552caad57511304d132482aaacd98859a6267a2ebda2c37dd6b253e4f291be93a726ed0e4fd2951ccdc5a7b4528613acf53d3f8888b2ce0b37) (k 5 10 0x27e2c2cf615774fe4e9d2b253d3f93a5f2927ebdcdc93a1f45)) (br 189 (k 7 15 0x15951d295857727eb0db437e7eaed144fd3a44462d855614655ddd2f15293acd795565237ccd49e8b4f1f2156b3316eec7a5f970a949e2282cdcacb0213349521bed6491335814e83366692a7e9dbb85f4750ed9e5987f37eee9fa764e1335919e6f99b575a55105ed65be17ea8d655266ccd2f0a9324c12b6fa3053f248ea66c9e521214bb6e6faba66c5d27a2a6f43) (br 161 (k 7 15 0x45cafcfd7726a7e97acdd65272ae4fd69ac99a33662a88af97ab34fc7ea7e66cc49aa7f4f99a5e4fe3e5dcfd53d3393ca44fc9b27e97ca56166eb22c3592b297a233f5293f4a4df48894b0b174fcb347f025848be2d816159a5853922f3347eee5864e9d2cab0aeec38485335295b171dcb3c587c97ab294a64ab3172ce7a1be51c5cb3abd1459a66a2aae93a7f37) (k 7 15 0x871fcbf1112f9f29aadc4a5af17f779f956c785b97c5711d663bd1c59a8b8717e1664cca49d2fd5c3e53133e52a285c549c184999ccfbbca415abe93aacc5a5b45598ab5171e2ae5ee2dab0b34c652a2e0d8f9fd3c0674765255a8ab3156a2e3e9f9714553cb34e94f5867f1f2ae27e59d5d617ca2337)))))))))))
(br 102
(br 153
(br 80 (k 7 14 0x14543e2e9bac245c453536cbbb162aca72f4bfb1846a78ad438bf31cbf3f13282a2423d565757e5681ed7f791c85591c5e9c4392695d51428a86ad88bc2c14a2c5d0ba88bf2b487a16ab9e83923512a51564450e52855c2d0f2a69fc451d4c855b6c309132b1513091353828870868f5e8aad15538bb044454a4de3a4751a515532260b31) (br 84 (k 7 10 0x932dce75312da1a63291171b131314e6ab2624453ab093112ac5559279b943474446ba8ecc652371568d92946cab9891b4dd3da189e93b5346d378f8ab629441838b1ceb298898ca4ab2f6c625531a7a4f55) (br 96 (br 86 (k 4 5 0x3e48b92644c1420d56a5) (br 82 (k 5 15 0x42922439cc3708c8310c1d0ad0b17e3911eb0a6e4f636712369bb442fce61cd2695) (k 6 11 0x2151724c8f1ec498a2952244ac7745ce69491e9911a20d1e498fb3148f4c922ab11a4aafc5391a48932bd))) (br 104 (k 5 8 0xdd12a4cab422d6e49a949d14a46d6ea709329c832454a5b93abf) (k 7 15 0xad0daa72ac56cc43093a3a92a56a9438a5263a2e5697a2acbd3d93f36851244c72f423c835b98e499c49527aad5286b50cc514e568e31743c5595b056ea645ea240b2ab488914a98e6297a262aaa6a915682b54e498ea914f54a0856251155a4425522a5156c7314c208f48aacbd2b4d22b4e228a8d91e94a7a4aadc28a2ec510f53cd66291eab2f448ab53207f48ab4bd31512f9)))))
(br 161
(br 57 (k 6 14 0x1515752d2ba969249fb86a8a4a96a444dd63b49b45a6c6989fc27a92ca47f1b5619fa6eaea378d13f859f29ba364dd0b3b89d132a713a4caecbd8b95595d149fa565e98b0f0bb2f54a1f2992956ec7) (br 49 (k 6 12 0x1329397a5f9365b9528f17a5d96e4cca45b93254866338bd4da4f1b1765f89fa656ec727e6e9129d) (br 33 (k 6 10 0xf928a515274b49251477294dc95a8abda1e43c771b09e266565162e5ba3c4d8a2a64d13eec62f4991762f1c45b58e9ec7) (k 8 15 0x2ea64db252266364798eb711e4ea945b8ce5d90f0ce4d926362b4a12ecca2b4d11ba91284bf294bb4e83fb04b74798e93099888ba6d8c723d6e23d4a25233ad6491425497e529769d14e5496e8f1053e55a6531d26132f45d97e2a49923cc75b94a1769b28a8d9765f4c4638c7bd8565dd3c6da5663d8d274997a232ee63936a7a4e15a6098e932f4560f95691e60a4c9929452b1cbdbd85b98e1bddc9b49cbd8d8b633))))
(br 169
(br 57 (k 7 12 0x12d4553914134656859414d5f67f1f6b4a224adf26896cb4a7e9ca226d22a9a92f4c65a17b154d5694b551b0a229125e5d9f268a226297e5b8993e556c7139858a798f5595a3f452629aaea96882c7d5f2fe8b1b) (br 49 (k 6 9 0x1694e4aea2f575145595751437e7d4e47cc567d3268c6c8fa9ea3a7e97a2efb15b9f8deb7abe2ae9f0b) (br 41 (k 5 13 0x217294dc415113e48b569764997e24d6ec725e5faac25ec629cab43c6d27) (br 25 (k 5 7 0x11ea536c94a16b7176872ac2f91e2fc5fbb90bc592b42e9e5164e93) (k 7 15 0x1bc37b0e1ba4ea7a649ba3693a2c95a16d123e9f94f97a16fb13a5291e5398e559762ae63c6c8b5eeee3ecbfc2f16264a712ec6445394bd6ba794545e4e9313f4bd3723d4f4c9a22dd167d863a8aaba4f2b1171b0ff0b29efb4984c42d6e2754a438993ed562b4a731cab216159178b14f633264598e33d3d274997a23)))))
(br 73
(br 125 (k 4 8 0x13f42d1b07f5587f2dd1ea29578ddcda323783) (br 133 (k 4 6 0x4e98e8d9174ad1bb9a849fa9e6b) (k 7 15 0xb9d5c62e5f6357d1f49c93a7393306b1d1cb5a5ea3aae5f4988c747a3f295169e9390f10faba5ea3cc57911ca7a8e42a3cb5c7f661436131d2925263cc51fd193f4bd0fb988f91e50a3aa711e9916b82b46c72b08f5592594a8a6392f2c74731e36db)))
(br 177 (br 57 (k 6 12 0x18f28fa325ec29795ad4f37c997c9294d62a3460b2b09995a9e6f8dedb1354e5299f84cd853937e565ce8e8dc2c8fa36fb) (br 41 (k 4 9 0x31c37eb21d8b754b0ab5cac63a370b24efb) (br 33 (k 5 9 0x6f8df1b0969a9b72b23efb42c344df3eeb21dd3f31ede2dcbb25ca223d1b142915497e83) (br 17 (k 6 11 0x1113e446f46c4aaa7dd645d96e5594463dbc3faa4bf0df3446f8d91f7d93f51d1b4a61637c993465663) (br 9 (k 6 9 0x2dc47a654f156629525697edf34493a3e85bec5593aaa8a72f4b7ac8b721ca22dcc737ede16f551456f5497e63) (br 49 (k 5 10 0x47d323794e689456fc6c5e54eaea9e14532689bf2b0c7508ab62aab0b0914764e4763efb) (k 5 15 0xfb0c4de5875048f4c8de2adbe689f75915a5d94a5b8fb26556511be5d98f6f0fe2792ea90debf))))))) (k 6 14 0x4dca38be6fa5e9fa1f2b3ec87a8a95c6cc191d4a52f20a87dce5618cab36c3e68282a2294a5f831b626c875df07c32b6aba4fa32729be4e36256a12369bb15552577326fb3237a38591b42df683))))))
(br 142
(br 77
(k 5 7 0x23ee6c98a91bef913305b18dd49cac6291e28511c486f0b)
(br 82
(br 125 (k 6 13 0x14f5054726941c2a3d6d0c2289124092238a753d2542851eaf87e5faac9393999b32aea6a8bd145092260a8e85a2ec7) (br 133 (k 6 13 0x17c6f33c4dd473984629f3321ac6274ab31d26419468f13999906499466b0c131c9199873b18ab43cc7244972ed2626506a1266d18a1aead628a99a7887e7db353e822ed4eb3) (br 149 (k 6 12 0x4fd7f2fccf09131c8b99ac64194533cab49a84414f9c493358c8324d0a6bca28f2a29f98ea2c7c999265598f310a7325fa47df2b3) (k 7 15 0xb31ba4a8dba15274e428aaea94788136d173988711228527488e654982610ee5b91e9918248a9d56244bf2a42a4c3a10e44d0a3d0a24599565f95379223654f66e44481224c9244714e8ccaea4dce79313254542449835d4e58e5658545d392f24ed768b33))))
(br 57
(br 125 (k 4 9 0x973253114737d2f47d6652517609634ba6291) (k 8 15 0x15da7e0d774dd4729e9fa8eb318324cab49e9eaf9655856915255a4f4f4dcbba3e9b8b7a7cfca7a3f5f48ccc9fa5e45c6f90f8324c50522ab99dcc5991e4ea6ea28c14fcb315647ac29ba8a9199dac1f345c2ab249985564c2ab305958539befd1529398f1148a1f63043a5f33a7b0e0bd2aca995d3f069bb16bfa8e28aa790f33b98a2a6f33b594110f3337ec6db0b36097a4e93f1ec972ccc5509892046b266a3a6e9fe3c67a7f41193b0a226f9c454dd5230b))
(br 52 (k 6 13 0x2cd427caf4dd166c90a88c23a90aa92f49d558a090e93ccd2b42e6e49e8a0cf3e4ca4aaa49d9498e91) (br 47 (k 6 15 0x14e4b976811668f4a4599ba5e976c72744cd9360d7322c4316763145b198c5496e8347835615251348908547d47599f24b842acd4e25d6e65948b72fcbd0c5376c2a94085bb14bd4e98e91) (br 42 (k 7 12 0x9baa4971b68592e308ab6f89ba525168c8554d3c5f97a5188f598bf5592c184a937cbf55855b7c923715250967270a12fd0ac722e3043f922ab29ca31f2bd16694b266618e47accbd2eca70936092a5e942ab9585197659b0499139215826792e59a844caf616252a2b25f687) (br 37 (k 6 12 0xb32ec9325c99aaca327437e6695be429ca347893a3e8a9b83e56729514b7314ca28cbf2f462afa94aa5020b2a9254dd0d67daf5566393a91) (br 32 (k 7 12 0x37c4f184970672fdbe1455228d0b4f10a2ac65275be0feab548dc5c517998b325cc17d91795c9c598a70db60aac9d28c24566629024eb246fa4ebd9986098e4e95611ccc832ce563049908560a849d374bd858b34c498b25f687) (br 27 (k 6 14 0x832cc215665e9829498e4e8df2f557330ba9aa235b0a36097a38992db42cfb09526454a84bd558c92a4c5328df4e98e91) (k 7 15 0x37c28a62d1902a925c3066695a164b8b328cab6f8510a28f10737204ab68c40a15534f0a96157128317998ab20428ea93256660ca49d515f695c9cb18599bec129c37d823faaca327410b3723d295993ac90a38ba0a7caf66626649a9c9d1826293aab08599af4bb08f7e98e82ace5614e4a92e5197659b049915d4e48525d82a127428d82dd16650932bd858b34c45156698b25f687))))))))))
(br 147
(br 77
(k 6 14 0x93126a2d1da345c5493f4ac2f8b6179bf17569416296e27e9945d7b4327e95d8c4445f91e6fc5d47a1d6cb192b51d261de871b1455bd294de8637ec6db)
(br 82
(br 139 (k 6 10 0x15336c242995e95a20c7b5f977431561cd1e439173313a2b9434cc57a292b3ed5627ac12ac9d2a51e9311e2b7335585f97743a2ade43) (br 136 (k 4 7 0x1413f45593a276ba5049522dfa56ccc4c9a31b) (br 151 (k 4 7 0x275532ac4346c99a4361242dd) (k 7 15 0x4cd5b50c50d3347a9e1dd7e9f8a2db4a1af55d4f68246eb2fb13f215a337449966954f6821dcdb4fc176a930501286da9e92b417d94745bf48dc548a8bca62a1d05fb5327a6e855b049d9990280912548479dcb336df60be6791ea1224a9459435157b485324cd6f4854546da305))))
(br 57
(br 72 (br 136 (k 4 9 0x4c97e5b9565493b3313299a4a8bd0d1b) (br 148 (k 5 11 0x1f645a2e99aa4952644ab247ea3ec13445e9a29d) (k 6 15 0x2a48a6f916bd28a96a648d0a12657b7114155549515fa96a2ac9141305fa80d947da375f256b1a868d9434fd2ba0d6446d418a89fb248d2f5fb531f664a62b2a2b2f08f549324e95717))) (k 4 9 0x8d13350af44ca567d9424592eb3142ab13abb))
(br 52 (k 6 10 0x2f4b32651128459b2450b443751751532468b354d2f267175e87eaa4a1274b36489919e98aaa8aaa4d194929505315b45699345554274ab56c962291) (br 47 (k 7 14 0x25624e6641ab49d2ecbd25247acc12e60bf52d2f44c66626686ad948bf304a12b636264a92851e14358d5346e2233d3f9497aad23c971ba96aa50218ab32dc8893226566ad2f42055a5e9651f3753a91) (br 42 (k 5 10 0xad2f4bb2529791eb31825ea22ab17a54860c45564bd118d8934442b4d13050e99324ca4790291) (br 37 (k 6 11 0x8911e4a92e5e9665db04c915a4eb442ccb73449d19e5fab6522668aaa48fb04d12751a15a6096d54ccc8bd0d1b8886eaa4c111e98b124bacc9d6482756699a86a3bed2545d7a91) (br 32 (k 6 11 0x25247acc4baf49d2acbb0b354d7a2849d2cd2f648c9266bd8b87ea8a8aa4abd17a99206823f49d2f5454552d9489d5b52d2fcc12ae2291) (br 72 (k 7 12 0x45447a8afb1fac904b502a927593170b37da568da8699aa6157338baf46e93a40847a74ab304b72a5324ccb35ed04598bd102ad274b7a18a7a4d2f326bdd0ee62fac2acafdb188b9fb43a98cf2245eb05319994354cfd8dca422ea610255bf49d0ab276caad1564793b6d0d745183259994525aa2982995052515317a1a3711) (k 6 15 0x11136cbd324568c52349d224a15597a5d88f599bb59222648ab28485584ddace547e8b63fe0433d2659856b04cf11eb399d144692a4b9765988d50888ab4b36899331))))))))))
(br 146
(k 0 0 0x0)
(br 77
(k 7 12 0xaa91ef914324d8e519168f91e99049a658e20e2e4b916a1105a1a36d10c74de8611e548ad576c294d0e2e8f8fd24505284a3a6b4523c54aac6891248b1c5495d37d4368ca65668c319bf8f26aadaaf2b31c51a2e3731)
(br 67
(br 82 (br 167 (k 5 8 0x3ec88a7282cccaea5a7ecac9ba162ce565ad39446a64ad37b1ae64e5014b66745) (br 172 (k 5 8 0x4cc9997c4f2a6999bccf09daea3d6f1f64fe564fd5f33e6731) (k 8 15 0x326bfae6b791c50a2268992998ac50656504a38d9417d95f33e67b316f4fd5fc192b4fee62bf5d5bd39a98cf57d3f99d1420e369594145e6633ebe33c5d91e55a0cb7dcc7dae6a323eb323f33a2e7c8d91199899a6e8fd74975be8b8b09328c838da2e6889ea84c97d9414fe5633c3ed764795a55a0c8fa569fa4c7da8c7dacc95dce8b811fa9e95a63966304a34fd6f57d562be7327a4598e5193b5d116afa3e55ce455a5d6fa2ddc325f62ae569b8fb8d9414455d4e6664fc5dabab7d4c2ed6fa9a4c7da8c95a167dacc95a7f7311f584ab9ccce8b6d0db53a66689f627e47a3e93615015be8b63))) (k 5 10 0x3449331cc53049728ca11be42a2a4698e26a853f47f3150288ab41fd11569ba4a942ab))
(br 82 (br 167 (k 7 15 0xdd574fd4b44192e53941518fd4f57157d0545ccf39d4c9690533d17a9917cc971414cf45f168f2828b9f6ab22e82917504fb55b1ca1dbc5766737090aba9cd0e2e9b85de3f43a98bbac3394d537858fd76c829928b8dda09899ace45da5c50f12aaaaf812af5d9595345d7350d3f51d0b7d8dd4d53d2172b2ca3a93a9ed766745) (br 172 (k 7 12 0x87aad1b151ada56a18fb45f162ba9bccf3e4b0fd25b6199a5e54d615de867d8ab33e36959cc4fd2fa99534850245d8e8d97c29d333ed5682d8cbb98b4f52b284e64d52b58d2e1436555c612753dae89f9535f99e7317d635d9533eedf45) (br 177 (k 6 10 0x3f49994e689f77114e29e66689f75f139999f70514e2a539999f6ab1a27d98f4dc9bdfd5f47e72184755549d4f6ba4fcbf47d7650d4754cfb42edf45) (br 187 (k 7 14 0x1432848f99e25d4c8ba878b0e5c453945d434aea673266a1886518b7304e6815bc8b89343ebe82b1c23cbf0de665388f7daac1c58f16cc9288ea679571b088d4ce6219064fd5f42c9da1946b98fb258689165b9b435b12aa86ea1216a3cf5579c84adfa5697aa12cb3d55f02284c5d943f6cb79275571f33dae98350edf45) (br 197 (k 7 15 0x85a2e9aa368fa6e734cc9989d9aa6eaad744c9f650cfb8baec8b9f76f10f46d1f4dcc18f65ed74e65dade370b34798e8d8a9a8f3336cfb46ce73128aa9a167d94307308e8641d162e2a6a3cc6664b0e68d89e93b5d2ec975be8a28afb45c976d) (k 8 15 0x12b59ae74514541d4c8d8c12468b3323eaf91f9c95f47d764f6ba50c8bc2cfbb792f45d4115fa98ee45c6cdb25ea3becafb46c1b0e7da86a3ccca3cae622e72b3ed1b19eaea3f3313747e664cdf64f6365765731cf9012645eaba614957ea844aaaa4b49a6d0ba4465a445417e97922f651d5516ecc72a254aa92a6eaec7e97aa12e6a1cf4a194357ea66d92d3f5f651e5731c09cca9a6628ec3b46b9cccfb2aa9ec6c9fcac95a367d91b5ad11a995d99d14e76d)))))) (br 150 (k 4 6 0x54c5d4346c8b8a9324ad99c444a8a925d5af9) (k 7 15 0x5398e31d422c9a262a345d11536ccf234ab94a6e2ad2f8d98e1454d62f8d675022a6a1ca53746c99a2eab157355b4c77c899a2e9aaa49788ab445e6aa082acc7568b364d95f2b6947504f9a28c92362add0c2aa6a2ccd1b50e22446b2468a92b5457c8aca6ea0aa54530652fd))))))))))
(br 104
(br 133
(br 112 (br 141 (k 0 0 0x0) (k 7 15 0x5999a64a436f1f64dc6b6793723c6b4a49d5994ea326e9584cce566c716650b1450c9b28d9e5749993b395994e66ab49ca7e2ee53aa642a748199a5a25aafb7856ace522dab3638b6cb66f110af4d9266694653851cdd662ce5212250acd8f250cf136479f68aca55e09b4eabc9f6294edf)) (k 6 12 0x33cb329482a868bdbc5067288d4c4994626d6667a2b2927288cdc264a53154e2361ad4f94a6e32a9d821272922d3726d5e286a7823a4d4e50d4f4d9172921f1b5b85b95e9b24c7763882b1df6cd))
(br 125
(br 151 (k 6 12 0x13124c98b0c59a3e384cda98c9166855f4caa0b35579468f1c2a7a4e9d099accdf2de4e579c2b48b3a793d98ca414a56cc559385862de4e6f9471b) (br 111 (k 7 15 0x992349f5995e64b84cd133a3977afab26485f9668fb85653264625a56b848711b0557e6a4e44d49b599026497e9d5745bb36834514757d593268a0591bd1fa2b8571594c991e2c13ae14c4cd919238fdbc959234cd4321e4ea78b370a63290b766a62265312b49d7092e2624badca94d93f1b) (br 141 (br 97 (k 5 12 0x26c97274a928cb7131af98254d6e5f0fc4f1bc499364e9234553151afca0a522dcada9a4f1f) (br 99 (k 2 3 0x52cc4cd) (k 6 15 0x17cc58de7149c9552a4c8b274a90ad2549966883939c20be831acafa3e8b52adc8fa5c262bf17c8f57d1f5b93a17d1f12abf5298a569529b13698897324ad274c570a7c0e6bf3249d2b5c2a3))) (k 8 14 0xaeb8583a298f2353d034cc62a526392349d862ff3129494c0c94c9c94cccc9a4ea2b565fcb7235b8a2a9e98afca92b4b731c94a8a4bb0d4743186123b7d0d1e262a7d4d0220a91d0d652be91acaaba954147e8a50505638a1c1541ba8c349d3d94953516d6c116557e8a4e98ebeae25154fa99454c5273262e48ca3aca9d57c48d368facaafd1495d4c5fc5dc2514e118f6d2da9d28a93d74cda08ada474554e6b39))))
(br 129
(br 141
(k 6 10 0x9199e2b68aa526262a6c5f9264b8bf2a4ad3153667c9c4dede2fafe222a76fabe1a511234498d639936a55fb3437c8f50d2b5b99e9bb8459d7e146bf9b94ec3)
(br 169 (k 5 9 0x41546bf29cc310a5b94649e8650ca7bb8af49d396e8a74dd875b14e4457f9baae8b) (br 148 (k 7 12 0xb34dc57ac66099b431865f8b32feae2fdbe9296e9b0c32fcb74d96c2cece5f89b304cda1a4e6b2ae45dbe92848aaeb325e878b09be2e226fa4a8b28a15ab75748716667b845dd6e5fb36ae1becd2beea385313368617ecd2bcb360a4b2b) (br 155 (k 7 13 0x146c348c4c90228c992b4a75290e13b11495869b12351d5e3851e5394615eb34d99a2cc7726d862ccc5384a329ccd30ef67b193ad9419c911506eabf8adc46ae6f9419289894b1148d25c5a2ca3a0b2b) (br 183 (k 5 8 0x2fca72ccab9bea1a6c919664dd6c59a867b24ea7a8e8b24a50e4e9d) (br 197 (k 5 9 0x1253045dc91a9e8b1bca1aae9ba2c4499a4e95c144d98717) (br 162 (br 149 (k 4 5 0x12524b415645b966abd1d05) (k 7 15 0x6330ca337428d57494df1c29d5991e0cfadc8d335f8599ba82dae861665fc455749482d0ef66b11799a7e13a39ddd053752355d474fd66bf9310cd23ed637c457b45e867b11153e6682933a39772fe468b27ed5ac6a7ae6a3a4e57d59416862fe464953d4b54749d4337ef69b)) (k 4 9 0x1c2acccd4f4f54329f392732b29f25))))))))
(br 149 (k 6 15 0x17e5495a5399e63c1494c3c4d5c253e52324e14a6629389ba6a51eb2a9925a0a5297b849bc9e024be1e51529129989c32f82acc4e5258aa8a98c8d17) (br 141 (br 81 (k 6 12 0x21e9b0ee87acea9c7c5baceacafc8aa9d7717e53db426eba4ba734518633d4a33d37310cf1fd6743d361675f54a48943154457e2fc9b5b95ae1) (k 8 15 0x5327c3b5ec7731d0f16e6398fd1b2626f054a515c19051d52964d7325a0c0918aad69f5f8ee731435cd1f5b9526324e2b4b72a55588c8c538978f8dec7a5e3857e25d9e1367f4dca71bc5b94f1f4bc2448d2dc9b29eb6b4afccf8293729c5393663c7c4d94e4e96ebf8a88314a98a9c29531539371f87b0c4a46312d062de4615b372dc4d9525bc7c5493abf61a2c5b98e33ca74bcbf06f52a631f61870ac6c5a6293afd7347c8fb0e2a93)) (br 153 (k 8 15 0x13747c26edf2b5254bd437094a429524c4568e6e1223272dca7a4e8fcbd574e51604c8d7116f9234522282cc49ca6e3298e8289d4ddbee124697aa727ad81adbe92abc5de233912f458d7270a19cd35a2893a734554d3547d3a9bb86d6b3094d64578ff631dd45a19435397e9b8598acacd31a7ae655ca39ba3f110b749d665fc948fcbd169c91128d2528666a4e9ca4b4510228d3a9cd4c2ca92a151f8895782cdcc7ad8e12fd6323f531669c97ea1a6b45057c450a8f88547d1690cded6c3) (br 169 (k 5 13 0x17753b0cbb95e4385edab33d93419465397f4361d6c4dcc72228ac8eb6b326e8fa22aba728b) (br 89 (k 7 14 0x7719e6ea298f5b28b6b17e67a6c31c974d8e6a2c3c9495d1cc972b69b98f3970929938a2a7e93dec4fc9fb997eb3a3e9b927c5a6ca2dac19e9d0b28f9968a4966f5b8892913a4bd2563a6eca92fc5937b1a52e149e2b23) (k 7 15 0x45c4da6e2229ca6d6b24c6b22d7e5b95ae122ec5cc4565771dcc7516869b97e2fd1f28a31d3752a629182b152a36792f43123146cf25e877b4d9376ad8b4bd1f45891cded61074329cbf2f626e82a533f64d695dd3125e869b26ea2daec64952347d150cd8ba4e16f1f91d1457a5e8f89acfcaf4bd1f4150119e9ba1cdca1b1eb6c3)))))))))
(br 128
(br 112
(br 97 (k 7 14 0x25aa9a6691c452f13255c944084bdf53554d5d4553a2ae9da28b396adca18adace665db7c4deb619d294dd6629d1f7c95b26c4d97651be44d946cf2ce8629e06156a9d6cb37d93d4d58b4dd2949646ad18a14e9d5b946d90812ad5abd) (k 8 15 0xfb48c23d66a1936519174bd437da462b606bd22a9f89923d664d9252aeb4aec8b1375da6e4613a9cd15379989aa724965f2b2ed561439aaa68b9f291ab44ae6aa9a8e91adc2bcb7ad8ab23caf5992d9fa47118189192356a5b392b6b4a7e91d0c56cbc9913550556a2a47257db14938ad9592b2ce664d44d67e88a2f0316b9aa2e95d0c28aaea6a95a75673304ba7f354ea8297bec454b395a86bb62b7c0df47a448b4a494abd661279baa694ace4608749ab49b2fcb348c4d9669925e51a22a55d8c537d2b23c4795694ace06cf1425f96655a4a9785d9473912b2ed425e98b254452f918b31395997723a18aeace66c7))
(br 97
(br 162
(k 7 14 0xb329cbf15b88a822de6ab484c90f114d4ab5999e264c6c45f2c522282a6a52ad226a94b7cc768569598bd97651d0d9ead0fd2dca3528b72cd3562b64a19292ee3e0ad2ad3d6f95e9cccc6fc9d1f43d667d94ec1)
(br 147 (k 6 13 0x47d3a55a6eb316ebf1f28a911504bd3e53a247323ed335591fa994148e6ec54a4a19365fa06cf13756d66a7a3e5f98a2529bab4c131686df) (br 167 (k 5 13 0x54cc54cc176831dc9d56ad74340c62a07370ada1a069b1294ddb6a70a599afc97a06fb) (br 182 (k 4 7 0x81ab291aa69d2ac599b67d936c7) (br 187 (k 5 12 0x4ccb59367d9be9d54cab4a499a1ec70b356d432fcdf999f6a394781862abcbf91a1f59) (br 192 (k 6 11 0x137167430ada8d6d033ec91a067da6cbf29c9ba6a7cb141cc97966c74a686a988fad6b326cbf9195650d477d8af97f3745e0763) (br 197 (k 6 12 0x18b4348c4a5233d9b655acc91a6ca9c7cbf3ec568ad2bcab9b94a3e4bd29481d853522ac7599234d92f7d97e0fa5e91ab33ed8359) (br 202 (k 6 10 0x4cd2f111629bf3754c7daac3f4c16dca447c9b3ed5a59b1c505334d465a99562b55d9b8ad2bab3638a72b65359) (k 7 15 0x2b4b32a4bf364c50834866e4492a56cdb5acab59a3e48d034d9035391f50d477d87d92a53b0481be4bfa3e97c8d15e89f4235525f5826290537d034555a4e97a7ea44599b62cc736397ea504c99f5d37d15568ad40ca74e903166db0fb2451556b1d7a26c99d8490a669ad4cab1769aabb376289495663accfb29d8359)))))))))
(br 147
(br 125 (k 5 11 0xad16182a52c1091a8e92acc91afcad5ea0a60b6427545a08ea469152ac48a757ac5) (br 129 (k 6 13 0x4ac8f24ab32fca28da3f8515332fd03112f4a95784695a4eaaa96c44bd16b566225ec9522c53042fe225ea82d9182dd) (k 7 15 0x37e823e4bd2968e82acc9c9fb53282a9a2e82a0c6f99e8b14745d8a6c8c56f99e9b0c167a4c3f682a9a2e82aec26f6b1fb5d1119bd05666cc8c5da8aa985db3cb73045db14d991d0c0bd6cb05665b8b32957e1113e52948a56c121dbe27cdf2bc0a29d496225ea829162a460af2ad6691b14bf4592733)))
(br 145
(k 0 0 0x0)
(br 87 (br 172 (k 6 11 0x1572b137284a76dccc63ade94becb7a6f030df2cc8324cababb6395a86376067d82ccab3edbec1314c740e6745) (br 177 (k 6 11 0x37d566dcad4312b6d98a5fccc99beca1a569cc0c37c6eaecdb2cd2195a1e50df6314bf12b9c9f6c112b2acfb609ba5b98adf998c52fe0745) (br 182 (k 5 9 0xdd364db25681a3ccf1f6c75856f256a7a2e31cb730505182df99a0745) (br 187 (k 5 10 0xb32b695ccd4f50c6397adb14599a0a94bec2f5b699c5c4e8c52dcdb2fe8a94c0c959670f) (br 192 (k 5 8 0x2529acad1753c515b659d0c314a1a2c0ca1a5efb) (k 8 15 0x4cd434dcc75bd29256999157d8c52eccf819f46d9768195426651a3c9b29db6455f645ccf81a4429db65f9762fdf681a9451d2920ab39592ba19f618ab328c5994edb3ec252b32acfb608c128dba5b98adf99859b3cbf2dc6794256ccf40aca7cb1607452067da5620ca740cfb2dcbf316662568bc0cfb14a7c96e37d393ed8333a2e7c56c9b25cf9374a72dcc16d8c156d157d976267615bd378183f53959cad433ec60859906559f6c12dcc56fa733318a6d9bb03a2e54adae67da6645e061669a929a1cad5b253033ec4a566519f681cce8b8b)))))) (br 103 (k 3 4 0x59ab4c128703) (k 6 15 0x3f45055345d475953526639a0672a1947565fac74444ae72aba86b7a22d9126a1a66519f65d94ec118e99a06bf)))))))
(br 110
(br 102
(br 96 (k 7 14 0x7d1ad4e4f9527315c29ca98da6f0322e1ae0a4d52b45d4749c9aa8f3781812eae92aa6b0af29bc0e664163631424ece3e98aa709f99aa6b9adebb90ead9ad3785aac4ac4fc7c8f5b95a4ad5625e9b945326868f57b6c255052154e5b91a4993e4b87d5595abb) (br 100 (k 4 7 0x53adccf31c23d5e53a36db2370316ebb) (br 124 (k 6 11 0x286ad2bcc52562a686b716e6298e264ad1c4892a4914dc6c4891b244a54c92f6daac2bcab2fdbe262aeab4c58dc0c42912568e2a8a82bb) (br 72 (k 3 7 0x4157d295715698a99) (br 68 (k 3 5 0x62a65511c4bb) (k 7 15 0x11b4e4314c76d956256b74951b50cc785a069910350c3156750e82b894394a3a610d69b8fa62a86514cd8447cc506b1cd4331e168198431d065398aa1a3e514cd446fa7256cc48e836d5f415c51d4c97671063ca4a540d1d4c8e29897679))))))
(br 142
(br 129 (br 162 (k 4 7 0x18a990a75e9025f992df1b339) (br 156 (k 2 2 0x2c2ab) (br 146 (k 5 9 0x62d82629f24caac15e4891aab609f24cdf4a7a6aa4a8361) (k 6 15 0x2fc8f3eade27f4f4ad0eab0c58fa1f4e643b04af09160acc953e499316bd33d56df1560fa93976ab21caf6091749ce62ad3251d2747857ccd4761)))) (br 145 (k 4 5 0x176df4942664a609bf0b) (br 133 (k 6 15 0x9b2c6a793f4ad3743b2645d474fd2bc493753efe31c8f4deea2ccbb2f8e648ad6c12e64d922146c12f4bbab9456ca1e12347a8855e4e672506096e5e98b3353854aec1ac8760952ab95936df) (k 6 11 0x1390c96fa4a18292d5d2d2c7458b9574be0b2b1be928609536b4e52f1bef943d661bef943d4623e93cbd39495b733))))
(br 147
(br 129 (k 5 6 0xc9314a1ab44cd5e2ad6d48b0450e82ae9331b1f23068325) (br 109 (k 5 8 0x11f16655a4464a940ae30b04bb2f566af1565e96e9b) (br 153 (k 5 11 0xc529477256ad86f8a64cc145ebe4c9489053e54ab3052acdfa5696e92a2c54d5b4a5fb23) (k 6 15 0x60d5329454c65275fa8aa0aa3acc067cded65ad165db16adbf51559c8c3dab6958a55dd0c82a8e3f539919235da6c5497a5696e26ca55dc6c2832b418a0a0a8bcace64aea6182bf33cdf59976ab))))
(br 152
(br 77 (k 5 8 0x31ccf236c517e599766d88dbe53562aa446d526d98a63a44d9) (br 82 (k 5 8 0x16e3ca2ebf1175f99ea91f2913644cca78da5e9ca2ec9) (br 67 (k 5 9 0x7ca2f5b1f259cac2ae569baec6f95a6c99e9c977031829cb6d1b) (k 6 15 0x3a95962445d769994655ca51ac111ac517ef908f2dd1a62952c93640ea4acdb8aaf3351fa9ad64959b7052668d6099e6c88aafc49accdb365523052f20645a56df1531b648c136cfd46d8a91))))
(br 87
(br 172
(k 6 11 0x43d170df59b46a9cad43090a3d374aca76d94655ccc92a8703029ca299a8ac2908c73252248d0f4cd8254561485252ddf345)
(br 177 (k 6 12 0x10f45c62ace6d8bd59cac8ba1f430a76d9be95957332869cc0c414f937e56a1a8e2ecdb8b8fd45e462c33937e6681a1f45) (br 182 (k 5 10 0x4e52f45c31c9d54d66b38aed4e8b2b139a2ccc48983231be4ad8303) (br 187 (k 5 11 0x12b56d5351d4343c2ccbf4ac9b7ec8d171823989b63b6c95aac2f49d324f9a2aa66095703) (br 192 (k 6 11 0x15345c6d98a28eb5e4d5737d661beb31faab96f53a2cac87a6f431432fcbb314c9a2c0c6c982489f28b8c94e60723) (br 197 (k 5 12 0xdf599b655b46a9cad5b22e87d0c22d67331bf032a64dcf95d95d45e462ae664960745) (br 202 (k 5 13 0x59956d1aa72b50c12290a3d3729db6ad9be9595733287031b65d8fd45e4699a0745) (br 162 (k 6 15 0x19e95a53237ea0a4aea64168687acc182df4e56733139608d250d39649f248b6c54cc595aac3062e829f2bb09eaf53250d9303) (k 5 9 0x12114336d0360a824ce427d256a194649543818bd2acc76da4450d2b29db65da06a5)))))))))
(k 6 11 0x409226cc6c539569916f6397e5dab42ccf9638b36497e0fab336cbf2aede4b8a0aa2c95dbf46c96f25d32b70bd326822f4c9388f20c3416ca4339))))))
(br 125
(br 83
(br 142 (br 151 (k 5 9 0x1331cd35565492722ceae9aa669ea74ab11e4e8e6c1dbd29) (k 7 15 0x28d6fadce49ca5a98bf4df2a24e88f558b3abf3933460b7e8a305255165333060ab67b36d5ec797ec18bebbc0c2c2c16fa730b0b34e91e21d57570a2956c14c6ae0ab60d5cfdadc5c37e8a929fa16745aba5a99a6a4cd2537c99e1682a8a632b)) (br 112 (br 148 (k 5 9 0xa2a7e99d0cb727e5fa6695a3edf27e30667251259fcbd2d) (br 151 (k 6 11 0x13fc08a122cb7a9b3298a046695a5b97a6c9828f13f4cec29d15361aac6c946b5a861824299a8f2755f6f) (k 7 15 0x13928e7f3514a4d4b755935a281ecb39ab7d391be9fd0c9ca87454eccc59a625149d4ce7e4c66b2b1be5ba8a37cb7a091e60c7c95a7e99a3f530c7b04b32dcbb2fd3f3665654e668fc14a1ab6aba562b67e304bb2f4c94089f92ec52ccbb2f4c94e91e13e9f926118e6c12ccbd2ecc55594323ea70b14a5691e5185697a66d156f127532a6b09cc8f6084b8e74523e4b17))) (br 102 (k 7 14 0x2632f50c95a668f87321d3197a2e4bede8f2c6296da2bec9988c92a66a1875b25cc14c65e50535455495660b1b10b2ee61c14bd6092f052d665ec326d634caac3091214b416492250505325429d0c16482547d60a7e99126a11829fb25310ea4ea96820e64ea648d2f49cb26160c34891ec115a3ea660a4e45d23cb72b66b45) (k 7 15 0x13342d170c58b89395a66c11769726681a16b7aaea9acc415825987ed044793b0b4d5926d96ea526c9a8c14e473a295658e52a99634a5538fa062529ab24c52bf778d91bb6a5e12e2a566469232f123174d48da8a4f48d94a6ac924a94aa6a2b6eb2c314a304b728c8d2724f582af294911829cdb592325052b4c12ec9b6f86fb24b72adb731))))
(br 77
(br 108 (k 5 12 0x12393a62bf294db2b42b64698abc5eacc29662c705fc8d1f7ea724c4a58da4ac315a2f5fac5) (br 112 (br 97 (k 3 5 0x812752946cab) (k 6 15 0x23650d7f4ac5f57d4f47d6e6f8959171b5f9455849d5791b42ca525d56cd24abd12525502398b72144d254832b53a55a36c5)) (k 7 14 0x8eb144ab342ccab6285f454b35ed0441a942958e8e9414151d669be71176938c72ad866f98b2117a5b51d5285f9571b2468a92f252b59a335b66f9273351d62a846297a1c483528c523b2550a045299a1be5f20c8ea4f2550a246f8ad2cd8a22ab722a3daacbd6691d4c45eb3542911865984cbf4ad24f1b628bf6f8b7c6d9aa9)))
(br 98
(br 142
(k 7 11 0xb32ec972bca113e489426d891acca14cb0450932264a14b88babd821fb5b2244c952c1b0a0426459b7e8a6516e30c70abe5eadcf6494fd2651216c893f47f284a94b8144be92906992a5669d16e25cb32dd32282fd549422676342cb360aac9196e3d966488b32fd172acaf24582c7)
(br 102 (k 6 13 0xab0bf286362eca137caf1164badd3a3050b55b842744baadc37109d2adc28d1d455a7e608b7304a12ad321563da64d225c99304ba548eb410bf2ec569be22c975ba74732844baadc23a95335) (br 112 (br 85 (k 6 11 0x17a595dd3516e608ec1eeb6609344fe6631ab6c192e25d6646d872512fad9325b966608c1a0a168313295) (br 141 (k 6 10 0x4d4872fcc34bc5b97661a5c9aa5e8916e4392ea391261ddc5b8be3f9862b4c32ecb72557f2313e5f95ac1) (br 78 (k 6 11 0x2c221761248b72eb7c5bd0c56d6f394bc56c9525d6e851665ba6450d064d545c8883bf8619ec6d4fc9aad) (br 57 (k 4 7 0x16628e8d4f5824cd1553) (br 169 (k 4 8 0x1434e448d3f5690a4c8836092a81) (k 7 15 0x1be5b9825f27e6093460a7a46a0c2f646acabe9ad2427cbe58516618524e43dd84c1269234ccc35864a2474515d0616f4513e4d4945ba0cc3d389745d475a48930523cc96b55c41d8716305392b7610bb30e8b2521691a0efa2474518d0320ede4f52a81)))))) (k 7 13 0x28a815648d2f448cb3a2b24a097a9a854d1b5865eafa7e99326b23f4ad2dcaba785652e5da64914d4d9a2b0c5498228290b0c9695a4ea4532156b0d06e218699b2891264ea46881264a12445f28e91d24a095a4c943255e891a744e6469f9674546d9327))))
(br 89
(br 99 (k 6 10 0x23a3995e61b041b250a968a988992dc50912a50ab3eb063a1831f3658739095b24c148e3a1b24ec7d8610e94c8d4f57bf4619b325) (br 100 (k 7 14 0x3f45444b1ce5e9c8af42d4753eae10a52c745d25e5baf48eab2fdb0842cbc2f65f612dc93aa2a7ac2fdc591d3847099470a26fa4a8e125e5bab6b0a7331a9a3caea3a5bcbb40eae4d67254441ab68fc8cadd05fb4529217bc9a63275748eb0b334fe5e2e69eb6aaec9d4530a526e6aec74a4b0c5655d4f64e8ee8dfb29) (br 93 (k 3 7 0x4a5c28eb049d21ca5) (br 111 (k 6 15 0x2a40ea8d10c6127c9347e8ab088eac34923b2594841a4ae11cc448ea9155b041564ab063a244ca4eadc4a58211ac11d5c2244998e8912655e4a4ab4493abd04aa4531252af609425496edb) (k 7 14 0x2b40af2555e8ab091249895912a7a5f8d25690aaf7747c44d851e1068924cbb9855629256d849549652c11c2384a549c23dc24294193c94b5a4652bf57a1122e92ae148c70a4c708a35ea8a7d13eaf4c58212694a465e94afd12a49956c161b6449d45495b24c8999453ec7455c9c28e8a2650547a52af608911a4612956e47c5ed7397a4b2951586db)))))
(br 95
(br 146
(k 6 12 0x17a57b35274742b49f9f861ab6464a93f48d4246d3f2ad9ae1183255238e89527cbb2b4b70e657a8c3994657aadc26698ec1099b04894fd23709865064ed9)
(br 74
(k 6 14 0x4a49d31c66adcad07094ab2abe82d168619aaba4ea69498ec10a92b5865289314a509cc8b2aca330dc26384ed059b1b0ab70acaaf85b956e1206822be0a8eb7c30c8d6c9befd)
(br 164
(k 6 11 0xc153c32522609b3270c960ab69198f1d0a96f9562a4ab47a869c96e60b34ad85b91ea9a84af91a7e334ab13e519568d1f582e10bd385465b9fac3)
(br 56
(br 182 (k 5 13 0x64b7c669be6ca3d6f16e56d4c1765b95a51b8582548bd2a5be619b31b2745799ac7) (br 173 (k 5 10 0x11d384af2362b8864798e319ecbb1c28e95ea30a38d93ac3) (br 209 (k 4 7 0x2528db84cd0c39493a8dc9c276c294c74c7) (br 218 (k 6 15 0xe1244b728cad2f4a530ccd31c8ea7a6697a5d96e4f8fd52b249d19aa927e60a62d91c29894a22cbb2dc9d2a4ad668b761881cad23257275793148e3b7f) (k 7 15 0xbd2dc70a7cd9304a5334a92746496e4f91d3f5826694a4e9526c9345196e5493e5293a7d0856099a5e96e4f855d825bb854a4a5524ecf4236df305c25499a4e98e2f5b2ad19223d452751b669b23f58623a5eb24c325ad93349d3e8c9384d9304fdaa8a3a5a9fa72a8a1440a524eaa7771bf35ce8e130c939871b0d261952812755a63dfc364c331dfa4e5825bad615b45274bf9fb296f8c34c4aac9e37c7)))))
(br 47 (k 6 13 0x324a12ec9f27466aa461e8c5dab66198efd0e6c18c6998a5334892849f4984993f7f5db04205425e9764e952df186b70bb2a49f60a362f4c12a5be24d6f911be28461a949f8d8b74e98f6d) (br 38 (br 191 (k 6 11 0x6d474af19a8e95e708b752a8449e462dd4a8aa3cc3246c693a6ca2a7d182ad0ab93927578b73f5875b) (br 200 (k 6 10 0xd92a4c114a55e2c8f1826c9c27d1c25299a61a24549b2ad1823249d488d23c95237d1b709b20d2e11e4a93655b6d) (br 209 (k 5 12 0xcd2bc8db0c566364ec9c334df2bd1d45cd930d562952730e364e98f6d) (br 218 (k 6 10 0x9386e25b851d156cd146a50f65597645abcc315221479244a9608cd27ee1295422a4d91c291b055b6d) (k 7 15 0x96cd096bbb851d1465d9174f246a9a9e81a2ea1abca2a364e97655c9c384cd8d96e7eb0c1f5923c848aaca327c8d324bd18264a95c2549b22946f982cd4745ba36e150861b8561544792a4d919a70a46c156db4b7902a293a948c754e72618adb852730d218d91d30dfbc7))))) (k 5 9 0xcd62d4f12c91a0699c9d1d146a5266a9a0693abcc3)))))))
(br 74
(k 6 15 0xa98a563b04ab2a4df182d916ec92ecca94a8e992cd1926c956e114549d311549160932529b2668618752523ca325c9f2acdf3648b11e5292e55b3461addc2ad)
(br 71
(k 7 15 0x529325c48714660c5cb0a6592af27c52aac579224749364adc3055e5b88b52b1c21d256d98e52a4ebd045946af24c9f2dd92e10ab41443cbca5304994955e4992e63b3409219a0c57c949727ca3709b61c260aac99132df36d25669b22bca53352563820d2570952cd5b8af3852549d7aad)
(br 68
(k 7 12 0x2f4c7334c119a639837f1c237e9e28e3e37ca33045e3f4a330463d3f6a2aca359d1fd18fd306fe4d1024ea366397c669b65598e60a0c31c9d66a4e70c9455a3661976668d94e98e274c73345230cdb29499364bb334c74186fc6c4bd5161891154e160ca49d31ce21866cb84cd49e4aad)
(br 65
(br 80 (k 6 10 0x145585022de364553f2a53ac90a524582db1566f9b64b86fa74ad57b3414a49aad1b60b6448d5e132c18e8af2b59ac7) (br 108 (k 0 0 0x0) (br 99 (k 3 4 0xaf20ac326535) (br 102 (k 4 6 0x27a4c4c24eb8452b04a9) (k 6 15 0x7f07b40a4ca52ac57a7ca30852ac91608f698b0c9708d5792e4fb7c4b8aa3e94a48c9d618f2bb2a4992dc295824c96edb)))))
(br 80
(br 146
(k 5 10 0x17adb2ec56b1c5dc87455564b8995791d2f58ecd384d9)
(br 47
(k 6 11 0xcd3846f9fa608df5d93e5bd1416f456497a6ca042dcaf649b29d0cd5d81ec9370b24a55b9b31b17f398c65d90e46d16c7)
(br 38 (br 41 (k 5 8 0x11b31c608bd669b2648cd63db45d99a64a36408af63d6ca29568d98f49) (br 23 (k 4 6 0x2ec5d95651db43d956519775b15e669c349) (br 17 (br 164 (k 4 5 0x18f1d3345bb84609c34f) (br 173 (k 5 7 0x1ec6319c609b26698f7f15663d3c4cd5e2aec767) (k 7 15 0x2049d46cc724eb18db384bb334d9324c7bf9274bc4f95f7fd78e1476ce274c7a7db48d98e514ab54cc746edbc70c1364cd31efe22a63db69fb524e25e9fb16ab2755346cc7bf8c7e388baacc746f5e476cfa3))) (br 164 (k 2 3 0x11d334e1) (k 7 15 0x812751b31c6d976708ab25caf669b26498e1cd6321d278f8c721d272bf2e47491abece18ec123a9729515a78db2ece115ecd364c931c2f6d2eeb1a36938334d955db49d46cc7bf8cd21d63474e149e3e476cfa30bb91946818c62ac8b28d0318cc7a79278f899abd63b38519764f9164babc2f5b))))) (k 7 15 0x1947d649b266d148146c9d31c5b98e6d9762f2366389d4776a31d5a6b1028d98e15a81274c7358c73b8275925d98eaf18e870b764b84559824b9768d98ecd1d89d14a7099a31d0e40ca3578ec639567702851d3c66ddd271565d93e31d164babc2f5b0d955aa615ec93653a8d98e0609cd92669b34516f1b27466b1ce36d15e31e3a2bcab31d9a27ec9365c349))))
(br 146 (k 5 11 0xaca6460987294d4252af60893559465d96e5e8ab46d2961b84d9) (k 6 15 0x15b1564ea444fd31adb0cbd15e528a5668cd708af28c9125c9f19a0edc229ada52c12a42acaf5e93163b64990c11ed676193e305765e96e459be1224ca744e922609959a18329335b619a99639b271))))))))))))
(br 89
(br 98
(br 133
(br 112 (k 6 14 0x48cc919eb593e9193753d435654718e4dc8d1f25266539160ca63a44bb22c9d25d324dd7333a9e4b51f111322ae664588f2ae4aad10ea788d12d1151d4f2f91e234a75798d5853ec1) (k 7 15 0x514ad11ac12229a9935916b05dd5e6e918cf9b33756e7e87d04a71939bccd4f888a3a469128a87d04b4a0687a671122442aba51682d9928a298f11586721b28f05d64d0eab31c639b27311e63a443a94e4fabd831d))
(br 129
(k 8 14 0x1be5f0ec4895e83222a71474895e4da6a1231d4c495b84af26ec250ede8f2465acd63d99b48d36959cc26a91b7ca74cdc260e9e2871148e4e326621be4da22574e47361cdc12529d86992a4d98895e4d81ec8b67c44bd15b22c7b4ae3a61a65224e5474fc88a8f434ac56a862474528b65556222d5bd3717651555226228e9f36127227e2256c8b4ad6f3517a61a6dc29d22260a6226f112b5392ddc24d82799e5fc44ad0d988c9586ab)
(br 109
(k 7 12 0xb5cdc4c66e24e24c450fa28ae9112d2b51f88a6a8f2ac37cca3995698a6c4ad0eb897a1d443df567494f99bade11e4fb04c936429cea43a44bda2899aa4d926d571d1061d8be4a84194e4ba6479324f93668a0a9254e62b90f113e66ec3)
(br 149
(k 6 14 0x2c325a3a6ea9a7291a6ae14c5270af608e126cbf33c60abe4aa1a5ef9055b0464d463a48d224d95e98bf50f)
(br 153
(br 135 (k 4 7 0x12f16e64aa6889535b2b6ab) (br 126 (k 6 12 0x244af53d3151553045a42992a4d96187b1ac8b2f52257a749b857cdd532a260ac345b59cc21d312bcf645a3c5b8cf3166ccbcbf6191d5153130d0eab) (br 136 (k 7 15 0x24e9c9bf1d5d448939709594e63a30caf272e1ba92737e4a37d8b2a5399aa75530993e4d91614d51f3d932df4eb6e45a7345262b595e439168f10a2928f8c39b9eed64e4b628a93dacd67331c22c7d8ea8a9889c90a9923a9aa5a3eaa48ea5ad9619274e5c2ab) (k 5 10 0xc3156568e1abb0460b2257ae2619c290c948e87331dc28fcbc31dc343))))
(br 145 (br 138 (k 3 4 0x1372a62f6b2e125f27) (br 124 (k 5 8 0x1c34117a70a2ca29c299182b8936a09372ec4797a5b9334570c9457a3ec3) (br 136 (br 99 (k 1 1 0xbb) (br 169 (k 1 1 0x141) (br 162 (k 5 11 0x2fca0845a64c16f8e64b9778d2b6a1ddc5da6d1f) (k 6 15 0xb28f9371d1b48d5d4ad262fd494245254c9c29d054a4e6fcde3abaaaa65176732a38b08b9ba4a8f)))) (k 5 9 0x505395463a54d86991375163a7512290af4a2986c9)))) (k 5 7 0x1274dd4528a58cf99bdac8fa5e2f6c9945b1c466f5b26e9b)))))))
(br 129 (k 6 13 0x1564a9524e97b1d2bc9b09b4964e275454a4ab8eb64a51525e9112ddb2c324e28e3a52986cf252c9) (br 153 (k 7 13 0xa9384b5a5739272c1257432524798e18670a4f8b4dd1f4588f2746bb589d15e8fad89149c1f527608ba4a9b256b84a51527095a52b0d57110a94891d64a620fa94b255e5289d4a4ab6193130ca5678a92f5befd) (br 97 (k 5 9 0x2949526c37d363592691a74a1ac6a9ca422d53b59ccab) (br 161 (k 4 6 0x1415ac53494df1257ca0b2b) (br 169 (k 4 5 0x8b1faab96e3f4e12dd172b) (br 149 (k 6 15 0x25291b7d250a1274ad15aab0e2c495a21a4ab0a3ebd6f99e64be5391422f5b26098e6494afd15a6798305) (k 5 9 0x3d93631d767d14d6b146ab96eb5a2c2f4e19bab6df15e31eb631e8b25))))))))
(br 95
(br 129
(br 82 (k 5 10 0x30aac9d5151b1823391ea18ab5696e136a78db34444ad6696e9cb0ca28a38d93ac9) (br 97 (k 7 14 0x4c54f1f2c515acf0a746c44522ad2ddf244b3446cab6f95abd0b7c589dad87f2157b245572dca728e3613a8db7ca34d89fb7ca355aa426d525395623635b3c894c495236bd519315bb6428cb7458b724ca329e3629cd6c9) (br 102 (k 7 14 0x16e2b93a4a59267cac24ac195a4c0976349d2624ca735c6c37cbd95893516367317753dbe4291e5696e39a4a24e912a6afacf4555e368b0b727df25e9121270518c9f2f54254a6c216229282bca51b6095abb11122291122ad7c83a8728ba4a9123582475111a4bd5091533cc146d52ab) (br 87 (k 5 10 0x18adf28cad09ba62df5597651b0454a86bd11760a464ea4cad91695976c9) (k 7 15 0x26eab4cdbe6798aad0ad6f9936d4b455ab69592b948bbcac9645c62c0f55ab7331832ba782f5be9c860b7d6e6caacbbb189322cbb2f85149d324c59fdac37e7f6316eb5ccc8b48c2adbf2b39c744796e608931254795a5b9928b19eab48c9c88a365b92962d2b2472753c5b91e51d15316c9be9b)))))
(br 149
(br 93 (k 6 13 0x254a129e8aa9a6e2a65254c9355b041cd9a988a170a4e4d8e23390b1b0af2a50638493b3d2691ab42ad5e284c12b4ab70936df0af4a592989366298efd) (br 145 (k 0 0 0x0) (k 7 15 0x1f28aa62529cc53a4c54a0c4151baca8294a3ac594153ca70ad7c9fadf0ad26dbf17364c71829c9176f9fa631be9c9fa2366fcd4aeaae6fa2f592950643b193f5dc53a9e17af93f5be8bd8ce65054f29d1715e7e98ea60fac12b4fd24e4dc6c6cadc679b292a2e22a3d2614ec146c2bc7349dbf1749452bf666ab)))
(br 153 (k 7 15 0x1ecaf22c40a8a9b8a526e409eed6081274cf889fb8b5ed160d71116c28c91224df33cd92a4a588a046c992548ad2dd169dadb0c1cdc24880ed5ae12c6a29b270c1464bf5871b0e61cd06d18d6ad81ac833d87e8db34df12aa495b9b8fd1d844c448146cfd29506a922292a367eb6456d3125451b3c893644499ec588b8586ab) (br 145 (k 8 14 0x19f5d5e4364cf2f5291bd3e4dd1663d052522e1ec57896c5a2d1b1cc5e9b29b709175294145cdf9888b504b5c94df8ea8c6c9368894a649f224a5ebe470c466e22281a988b62d7d146bd14645c5ccf1465ba6d3a09d35dac45a2e7b398a9a4eb3a6e2a4af2b4f77b0a92f5fa9296e9b949292f4a3384949c3110a9679b27c992fd24e9b9c3158db0c39860a7c93274ad66839a84ad24dc21f56b45d4a474c537ce13364e1f56b45d5b37ec62b639aff451c337274b3917a18d72957863c44fd19c33dc254a8d36bb) (br 93 (k 6 10 0xab28ce6156dfb18ad2f936e10c931cfa20cde5066253a94b1b164d945214e6cd28650e8aa99fb27) (br 85 (k 7 15 0xc31cd4713eb7ad6a3c9c57c6cd63c7af75761861dec9f58d5393d6c6b18e61a6c28a9ea4e98b0c9badebc51ca9ac77f61e8c30d9fbfade39a4f971453e4ad92b312958624cdf1ccc34d8a728edfb1d9c3b9be504df494a094e6fd8cb1e4da341946146772b641a2d8737) (br 169 (k 6 11 0x2967e5b2be4e9bd6c076a294c9898b5751c9e93dd18a71f129515f252a63671524e8ce5b8ad2dd1622c675194f5b2be5163e67d0d871b) (k 8 15 0x1631cc33cfaa52ba929beb589328c76d1b1e26293d046f494a70f68319a6ca4c5059a6c94f634f8419267d4958e14639e0d6b12d169b11160d479b93f0af1747c6fcdc9ba2f8b4d8384a72f58d60e7f3747ed61469293f88a0b3711140d149ba3e20c6b5153793a76b656d8b4dc4731428b11ad84eb34a32a43b7c94a4a55f98d9ca3e3c1fd523d97a0f691498d95394a2b4d929546770a5419265385693a54be494a6b31296ce14a2956e4ed6d1fc793c1fa42d64cd49d52275675b8cd3147cb855a5153151a2e36c3))))))))
(br 97
(br 143 (k 7 11 0x9f8bb8ba74734dd4523a9ba62274ad2de8b230875d94eb5917530772f49ba8aa73d96e2dd16b5ccc4deb62ba8691aa62b68a39b6ca18bd484e14c5459a8b72ed274c545a0854a1c9915a5db86224c65f1b) (br 83 (br 141 (k 5 12 0x26290923352b69bd0443c44a1a23bf223af2ce4f22b9f17b54eb698cbc7ca630f) (br 109 (k 4 5 0x13340d2f25ea1d4c1fa9e37a5f37) (br 129 (k 5 11 0xa29571104e67f5b2be227b2729927f2529f330579ee229ccdc2c35b5157354e7eb7) (k 6 15 0x15b3e53b1743c2dd437ca6218fad88e8b75b9fa75673d87bb5ccc5d9cc7e95a4e66687d1419b577c8f6ab0514bb9fa5f5ba191127eafd0df2446633717655a624bd4d15)))) (br 77 (k 7 15 0x159b0cfd5f37d4f51d2713a5e9765b867a764f431bea7a8e939172dd0fa1d14888de6f8bb37e87371271feb6a1a6edb09da187f50c6f9b99f23043932ad2a4fea1911455436f89baa41ba86aaab59e87c6c67a7ea7a1eab) (k 7 13 0x91264951fcbd2ec67a5e8daac5696e2d9532469d515764bc549764fd7fc5a745796f453d9456d8ad1d42b5f35f43cdf8d91b131978db9f9be678df5d88b578cf46d57111b7159b86fccd1512f5dd0e9e83))))
(br 85
(br 77 (k 5 9 0x7ea23632567311e4dd2b398a0a4a53a7d0f41c6cdb1379287ccdc8f4c89f53a2e23e9f03) (br 83 (k 6 11 0x99206c1039b06166da1c2495a3e44bc453246d0b40c428ea1ccba1ca22990a2228baad6083d91f110f646a228a9b69950b3425e92be44de5e9ac565626639b053f454978582307eab91f4f1ce06e1) (br 155 (br 71 (k 5 9 0xdb42c57ccd5340c579c26316b5665685a0643262418c68191685116b5a4b35) (k 6 15 0x13354c6340c39933b1a9e9890336d1b1ce4e26692a169f15cc719d4f33d2f7084f9847d53d2f4388b57a0c4191b53cbb1f6c64bdb68596b46e661c26da676353d313192546c7b49e0677)) (k 8 15 0x2552512540d335790e70c2c43b6c1f49925553398af0ed49256662be060996095250b352712587a9e9799ee121e8708d285822848b5b9faaf41857ccc6312b5327e21e1e4947b4e52f2dcfd5799e832988587d22d0699a924a93392a06af15b52495a9ae6b1a06e10d612c5e49c8a264b6b1aaa304a142b344a8409b61849ec10faaf2a50687478256c6304e6e14c470c9c33e3697a72cd29e1ed0639a1cef2b))))
(br 109 (k 7 12 0x26aad11788a8f2d3f4439165d9524b8bb4f96e21c8340c4ba454f1d2225696e40d174dd4e4dc3a9f2b724abd26ea78ea6c0a947d06ada7d0e4b922256911ad6e28b4358c53d030348c7304cbf4df57cd95490e5ecdd372712e26c9988888a65f226423d32afadd822849f5d8993045d4d488be55a26d52244a12a44ba2a7ca3c818997c92e8ac6d4ecd) (br 93 (br 129 (k 6 10 0x3717d4e1bc9f4d95e8113629d2b26e8a26cb636a742865f2bd4f530a7a7a4e928992b5365155f370928da9b29d3f1b) (k 8 15 0x7ed8c4d8ee7e8fd45d069d09d419cc93a2b371173e6c639d14c71378aac61cca6515374198f731be9286f9431d2bdfa8a93731e56384ee475454c4cd8f84c95b5723eb74dc8c2bc6f26266cbd1f3f657530cd7c98e7e8a2a6d3122eaf09d45d372791d0c6f92b47c8fbe48fa87117087cd14fd9384f9375731d4528a96c459b1b041e2d9f53e6e38656444a123427d828a92ee153888a648a92e91b84a94d92317c9b5792b53d3712f7348e3b0b)) (k 8 15 0x15e6396f2b15f370f6a7137418a737d1f16e4c8adaddc28349e3651d3714f1b3985b99e889bee1514539bf3149c384995398e5e9525b91757c2e8615e4c952df2b4b70c737ccfa08bd33e6aa3c6e5633d432b4a908f92a22af132a199ab70ad2f59e5bc6d1791a6c244cd0dc386167346c66a2d4e2870b27cc913950dc32b2564291e8b578549c28f27caf15a12292a230b3052b57a0d9e1bf1b42c46d072b2168d9162fa9d6e08f41ccd1b4fc2bd068dcac5848f5796e539634c57b49ede8dd0c143999234adbe92a0d5e15e8353cdcf61430df4f4c502b78e64d50b9b81fc916f8de56b84632f53a8da9c14e7b14c8f2628a8f6df7086fa4b371cd3e5eabc49e4a45847d6d322751b42c991c285933436f92511d70b7c9946e5613b354750b4ad1b53add3703))))))))))))
  · exact (br 129
(br 139
(br 95 (k 6 13 0x5152927644a6a99a4694a62af16b56d1ebfc9c9da46948a398a4e9b1459aa469394598a9449daa609526ca6226c632a5beb90531735b62d73116a9dfdbe11a4e956c5568ab29e9b4ed46c3) (br 83 (k 6 14 0x19362d4b1cd53263972629791faf55c9f2973f0c19aa2a1572fa0a7a9f92f9d8e1315359c8b9364c3928c15a54198d3c70a622e5254c498da69f7f1532ae9e60dcc5c93b2ae6294a6767) (k 7 15 0x34e7b56d5ecf2c4c52e46a8ad275c26e98a5caecdf17662b6c519b622c831aa5697262aaca317262b6e9e1b74fbf857a6270d3ece26293d3eb68f30c286c52e4d52f55e518c52bcbd6d97617298b7d5f6189f36cbb1bec3bf8c3b995618a29abca32ec4c53947aac4cb0e9e9b)))
(br 138
(br 152 (k 5 7 0x2e6a3a5e95aac9791ea3d4c889795766aa89c337) (br 112 (k 6 15 0x4ad639bacc26adf4bd115396657956c513653a5e4b49d2ae56b71325baecbd13b2dd4e37cb759b0c95b3cd5) (k 6 11 0x256a3a5e9111e559ab6928c1fe565197e5389d4dc6fafca7529252dc2fcb792b545898adf62492a46958a99bd5c6ace5373b17e5393524b3b58e6e4de8e4de464de5e2ad66c3)))
(br 136 (br 97 (k 6 12 0xdf1566f894c8cabb386fd2d9b0f77b2ae6e1be9d33eb6b353ca79314a5599ba4e91afca8a6aa78db96a6294a4e91a6c4d459b85519b8a53049d2ce5ea7) (br 112 (k 6 15 0xaf0469ec8b26d7321e525cd479bacc26c8b5794e4dc9d5996753d56c511e45894b45234d94e55adc4e956bb14f988ab93a46d916ed51292ad5b5992347a9ecf) (br 147 (k 6 10 0xbf558992ad4f4d875144275669948b14a516e4fcc12957ed518ab98ab5997ecf05fa2d5e43847e0d6d50536d1) (br 152 (k 5 10 0xbf364db2ec318eaa68ad9b89b558faa98a2d3522c517ecf) (br 87 (k 6 15 0x2963e5355268b374e5471a2609b66accca794ea19672f2865fca46aa52a3ddc97db497d8c9ba5e94d6523) (k 2 2 0x14f1772d)))))) (br 149 (k 6 15 0x2dcd91fc5db14354834fd2f5b92d5c8b74bd665e976629b23559ee11375f8fe316d54a67e67ced31) (k 7 14 0x272a6abd8f27d6f13624a9ca6d5e978af519b61fd8625ebb30cef371163853149d364f931519b667a3c4ed5e3b97661d9c619372e529988cf11ead2dd2f70a4eb31365b8af2de9b2e52962d379d95709b629b33754d292e6624956d4c4cf2b49dadd862ec49dac99ce64ebf)))))
(br 145
(br 109
(k 7 15 0x2cc97afe57cdc4a5669b8fe4d98a13fa1a57170aecad6e55d370f5cd644a5666aa564cd4125325355392832f8f856c7c9b314b388a420d54db175b4acbfd0e2f310972ecaf95ace1465696ed3ae58b5bd2930492b544954b5bd8b5c9ab4d8f96f1fc9f2a294c7e861aa92c55213f66f3b)
(br 97
(k 8 13 0x12931467ced5b0af56a2e90972bb0c75352518a63c555a9088322d3b689733704cdcdc25b91256d6b52d3126aa5a86ff14b949394e9532f5729bb855a3f44726e7fab453172776293b11670a767716e439c26b68c7c7fa2e88863b3c9d2e56f17b28c76b796f52d8f0f3fe862c6a5a86c718f8f147172b6a5a2e3e27263c554308b31ede8fc45219ba6cb599e459362b6ff1cc4dae670b1d3718e60abccf8a92931c63cbc9b0e6ada6ecf8887f9ed5716f2a497bda97432c645dce1e3fc25cb699d6c6b1fe98a2c5aec658d37e19169b2c698d2e3eb3276ad8b59471f5691792953116d1966a9c7c9cc856e15a96ca498a4e56cdc9d8889d23f292e5fabf)
(br 89
(br 112 (k 7 14 0x4e43fd162fe4a68a66b70a5b1e4a689b29912d689765e97e6cab4265252d53158d8e5ebf429a6d1325abf45acb58e344b72ecd931d3a535554966e30ed12eccf94c443465e31537929378888f5189b47c7354d3d4ac9d5b9765e97e264acd055d0a14c8f72525aa0a3c4da56b74458e28c4ad3963a6f254459f15) (br 127 (br 110 (k 4 6 0x68d0d4d4bc97a864ae731f2725065f15) (br 104 (k 5 7 0x1414f5292a24ce7294c7c1227924a9cd053258c542574d55d6e9798321) (br 96 (k 4 6 0x1ee56b70eab8a9a58932c5) (br 95 (k 0 0 0x0) (k 6 15 0x9921c4e68299a94b12d45252d24a97d0571485594ca6a265f254962c52561d8c62dd3651895ae68fa424da64b162ae44d98abb0b93e559929214ca66bd))))) (k 6 12 0x26d292f4c13f4d926721099a94b13e58e5c8c79493717663a6ca52e5298f85db1d534a62290cc47ea5ea1976141b2aaa68cdd534a6224be2b27)))
(br 93 (k 7 15 0x33cb74d9aa5fb84af137355364948b5fbfd271272638f54d7e24e5c98abfbf86acec94abcb9b38938e69db3d3f0ad26f5edfabe864ec70a765c936bf17e4d906af95c5c2dcd54bd6a137795ad3215f4359e2f210c531d36314e1294af49d7f110832555126cc57f97e529722e67628498a6c3b8b74db14bf708a54c456b84a19c24e5317eae5aa609bb1f) (k 7 13 0x21e8bcec8f1dc33d1743dc298a7631dfe10f639b267b8463cc53bada6c4ecff8aa2337276c99394c5166896a2b656ec6e12b6a9cc459d976a925be93a2a6b73b8b9370da5e92a68952e11aa6ea6e70abc68a94ff8a89122c9b93a9b1cc4ddc2af88afc45863d6d374d88b26dfe3449b0532d5aa16e9b295a26eafe771f)))))
(br 109
(br 92
(br 135 (k 7 14 0x2b6cb4ac3989e4adf2218735291f60895ddc734c499d8cc359adc277294bd314b596ad896b2d534185317c39a0e56534c15fd6b8f8ff59aa43fd6636a627c982c50cbb1926296cb47c99619665855756d465b861d2d6b4ae4a9b) (br 139 (k 7 15 0x1873b58d5b4ac609aa5190a6f945046a78ae6ca255b1bf314fc6a986c13192137c3e8da9ea426f86d1369a632ad0c28e7e1473fa1ac64fe964fc86959254aeb628c731aa6594643988a191c8f1ad1f4fd5b20b31448a1ce437e87210d53f98f312872b52a6c44a9a94a82988cb53c8f4c54a4152960aa4368b198982c5) (br 130 (k 5 7 0x5dade9bd0c9b13995adc2b4d54d92d5156e4b52954852d525bd36631f) (br 146 (k 6 10 0xdf131cbaa2bba1cbcff16653939a7a869bccc53c9ba18b35b8f962aa32b1337fa962c4c116e60b5462a86f92f676276a2d0d51314b79793b4e54b50e8252e531f) (br 148 (k 5 10 0xa6a7e9cd0d2b54d3b1829fd153114f4ed454b53da193b58cff4ad364ad334ed6f21) (br 144 (k 7 15 0x11f4cc8f29d2b0c36f90a9c898d349ecec9ed1cc60ca3cad34d4b53d0e92d4f498d355315e4fcec563e4bd3554d564724bd334dc8e1aadf5bc854e4ab4311e6596653e6651e5653d458f895a953130676b70ba3aa5a4b5624097ac506fced479580cb7d5a69aa2cee3e4adfe9b) (k 7 15 0x151a6cec2a6aaac29bd34a6df67629f4d5dd7d1f6ca545392569f9f2a7d3555b6abb411aa575679cbfc16e62d349d1f45dcfd5d136b3a0d147ca9a978a34e4ad7f92fa2cb45bd5d52d455469aba94d9c94153c7d2b65f31)))))))
(br 97
(br 101 (k 7 13 0x242a52455958c978fe8795f22a52c7d0f9d897a7915b1890cbd0f276a1a971fc5a748f853cbc9da96a194e97c7d3b6f14a56983450819792152d2d205315163e28b1f8291f4b5434be225653147d3b8ad4c4894629e9dc3d1f45d524c8a94e844926a9244992cc518ca48ab582534c12cd7b29) (br 89 (k 6 12 0x304af2f4a90adc55454865e9b93359e1e8fa7425eb795f4b58ee6224779994b9b9458f9cc17e6e26d29137458f95c24d4343d5e4193625e8fa4448ccd433b93350c7b4954e4bd2eff) (br 83 (k 7 13 0x102b7d0c4bd0282a2b3b28b1f28b332428ad4c09ba6a8a52d0e2e29f17b3a2a0fa489073b295458fa745b95a4c93a47d525351f5eca42b4a34e63e928518b6a5c7e8647d2d4bd294952199bfc7ca629d9324bd31889119491182911928a324b3b8aa4337) (k 7 15 0x28b2f4a52d06fab62f254ed05484ff0ca588ee4bc54c555a92a5282a433716e5d97a5493a37d2f1bc21eb6b99dc31eb6c59ec3ba4d4315b9aa8c49946532dc9a91aa196e6b0b7458c75d8b664ee62dc9d9d863aec5ba1a0d5b1f1fe4c8f67e93a5e96e2966fae6b5a871f4a48fc94a3ab2b1c542963e23e2fcde2b3b115295bf1729eb1c3d5a9b))))
(br 127
(br 99 (k 5 11 0x17a4e9ba4a95a54cbb62c7c5698a6b25683106499469b09ca52994cd418f9392be4b43) (br 93 (k 6 12 0x24d5b1251471f56942831ac4bd1f14ea631ad61f546b1a96a725a90a5e4952fad88729e3eb323e1beb329c3eb16432b) (br 106 (k 4 6 0x28d2b1f4af5f447d15539154d95abd) (k 8 15 0x13590a528aa1f2f26e28e3e82a2b391665193943d1f99c94122b38fd0c29d37978a1a972d16655cbc96cce222147337c970e71592a5653459937111337cad3250b353cbe3e45511267251672f8794f4cc2c4bd29ee65989fa9a7ca166725075a6b7e42c502154e549364b957114bd2b43d216295ed9092a5e82a1f5b13990a5e9496d5453592911ada1f335995b52c90a533343c92a53674788f28e9e11e628ad5cd6711a18579670f03ea35662c4a162c865616c431cd2507357539999353154392895a353254acc152b399a4a4ca4d4f07d479324cc7d2a49959a8e3ec1))))
(br 87 (br 89 (k 3 5 0x1214451543cbd) (k 7 15 0x2ecad2546350c930c6514c74de66a194620a46a4ca331d5a1fac12b5aa588a7a8ab3ccd5b50cad5b97a8f1432f62ead933908d68aa6edd0ad639625ea6c355294dd2544686b9866298431ba5318d0528d254557aa7)) (br 82 (br 162 (k 6 11 0x13b176a79bf2b4dc3055f4d5439c9391fd324e6d26cc7c639622b5824ac953746b47ca75dc5ca592eb7917306d2305f30f) (br 167 (k 5 9 0x4ec9b4dc998819dc7d2d1439dcac6098f051aab794328e771713317c776597a5898255e630f) (k 7 15 0x8fa0adf22d335044d5bea0c550f13363adf1717630495a2a87ace8fa6e73b98a737d0fa988fb2c953749b4dd464844ec5e8616ecb17c7729e673b14198a424c61e8bd8c14ea1cee2e45e56829312ce1e11a5bb2c8f26ca72ce2b59))) (br 152 (br 93 (k 0 0 0x0) (k 7 15 0x3555acb364b12cc6fb04514ca2c5171d51e40b14a5a2ac715a5496350cb3629aa45c8b63a6c408b39ba524a5962c4c16a98e2dcc724cb34d97c609b26a9625b92d6398a598a9156c5354c74d9a45b98e4a9626e88fadccb2849f2a58a1fadf59895b14d531d367309b54891568548f291628916c98e2dcc7255aa35529609f42458a6a8a3638298df3337d8287)) (k 6 10 0x2749493a9baf4d908f9fd7ad52acb121e8fadc4f88fa1e73b990fc98a2a6b0f45d214dec645e86c5)))))))
(br 149
(br 101
(br 92 (k 8 14 0xb4cec5468a5153f9dd05313e4a2ad72d2766a97aac862a633ba685aa6cb7315f2274bd97c8453d6e4d9fa16660d153b4c63f2913f4c682595592f6432706393b215b8fe285312631f4d9524c52193c144e863938419bf435cd36244b54cd524f54d2f4a2ca5fa25cf93053162c5c7cab2a69aa5cc931bf438bc942a54ba0a2e94882e052950462d2c50d2e59d768a4bc2d5fb29989632f4ab5dcbf86e23ce6a7adc98a869bac8c526cb718a5bdcc53d2e5bd0e770f) (br 147 (k 7 12 0x9aa74d55145f59b5e945a0d4d3b26a54d3326a8313a93528df5fd4f43898d0d37172b7251615290e25a98a8aa1de589224a98fc1451ec24e96ba99ab1517a6a9534cd635ceb24eca2a8e9da94a2a6e0b21) (k 8 15 0x139264a19bda98df99c5c504994d559a5b030f1f26aab282a9aa3c8420c996a95658ec209920ec6a0c7d1743e8a43ee64847ec5ca2ad2a0c7ea60cf415215d9828329c41932b7a193f33cab2fca2ac2b494587a5243cbf8295733d3f908d58ad8c3987d419425158b731be3fac237ccfa2a526ad0d373b20a3e54d565414d50515152c5d15a987ea868922a916a8a5b026fa2e914868a3f487cd54345e52354ab485150d546a6a7ea95294390522e90b548ba3e90d145aa2ea1ca53731)))
(br 89
(br 138 (k 5 10 0x15731c37c63ade8e2365e82e246f96e928dc5b98e6b1592b3356fa4b271beae98f31) (br 146 (k 6 14 0x1f24a61eb91592e569a69625658a265692c53526ad12e4bd3061e26a58c3d8e6fbfc4deb2a8c9ce1) (k 8 15 0x364506a64be8a6251e1325bd058e26ad12ecbd31e52e11be5165e7ca52b1ae44bd6e5292954e6b311335a45ecb5455b85ecb551516862d244b44b92ecbd13256912c79c8a0d165e4d5295cd82ff0a526caf0c56fb03474a68a1a24b9825d8b763d345ad4e5a897215a263cbc5b937392b2949626097662b7dfe534f956663211535166a17edfa096551d3d3f643271453856e989316094b978989feb726e42304ad4e64f050c13456e16e7e98268ae4cf2968a29aa1a5ec714a7cb64c533e625145b9726397a60a7f4304badd8a22d8e60d344a5a2344b5c384cb14c7a0cbdff0f)))
(br 77
(br 93 (br 161 (k 5 9 0xc531d7f15a6ab3cdf13f6a98f1f1bf2511f53e76a6a532119f05) (k 6 15 0x3f43e4dd315a733e2e4de2adf2dc485254542fe768ba2b636f8a65b8f91b58a6e98e2e698c850545f06732ee7fb4e5b88fa4363d9b262427ee4cb755cdd2fccf9d90569d17c1a0c6a97e679ba93)) (k 6 13 0x5f90667b7c5396a05bafcdd39af77333dbf2114db98838a9272529b0505fb7ce619edf4ed4f19d0649c5c7ea4b0f))
(br 73
(k 6 14 0x538e1415215c95e5a96ed93741c2b92de1e9392790a2a57b545296a7092a6e95ecf0eec711747afc0952950717455216791f495aa63820e3e92b54c75c9ba4c4a147c579ed7ebb)
(br 69
(k 6 12 0xcf2fcc73144ee2e98a0a90a4e529febb24a485155790e5286fa0ca715ebf18d57730cf4550547cb717e94a4eab7088318c5323ca7488833454a7fd4c3fe4287a2f33)
(br 85
(br 153 (k 6 12 0x3f4628b96a98e60a145ddc27fa8bb714e47d2c62d74a90ff37d39a6aa67ca5321414294b9a28df938df3566317) (br 169 (k 6 10 0x17ee125f311fa3f5722dcfd52c846f9aa272f94ee42a0c9c90c15290d531572988832fca723d4b170c733dc29d94b0f) (br 177 (k 7 14 0x911379aa9a9da0c37d725785c95f2f24e5c97edf0fe57a3d061beb5ae48719c5c8bc14629aa538ee14eb71aa8f4bd070f031e1d4e53529a7ad65ac845c9be238ad3f4d5282538fca7cbcdf41841c5d215f90c5c9425049953c5797223c5c67c9c48a4f154850612e633b85bae5153fc873854e530fe48ad24bc238a6df8ba0a264bf1aa629faa7908bd1fac531c6a9de1e73) (br 185 (br 139 (k 3 3 0x49c62a4f31) (br 138 (k 3 5 0x6fb84a51be41c9d31) (k 6 15 0x639ab2524a4492a4725e832fc3756ea714e589ba3e57edf398c510657adcfd49d7649ef6494474bc5fb7ca720c8649c6294e4198eff2bcdf2986ac94a737c37d4e3b9ccc721))) (k 5 11 0x9daee4c852a454dec7316e3198a7ec852716e7095293c149da5ea6aba929bf15)))))
(br 161 (br 143 (k 4 7 0x56b54dd31ce149c31ad6b9) (k 6 15 0x5cde9a87629ad6af057b555aa50a54192eb9172399dc314e1a7afea714e5098a31573210cf1de2f27142628b15c9c32519f05)) (br 169 (k 6 12 0x384a52e44bd0631a1c5c9fa6094a6ea5c0fac52fdfe5cc852949c97a43050c55c8831ccbf5aca77085f9ba67a4e8325ca752c5c2fdaa6798e29cbf70a4f15) (k 7 15 0x17759c97a4f4f18a98c85051aa63c54a09fe978df2de760d8a61cd772dcff31ad60b79db7c3148d2fdfe5cdac6f98cb5909219394d92921828e14c527294c78adcc1ba730dfd996e318a71f0b76a98b2115e9887370c554e172633b8504f66f9cd7e29e4c98f2f3663db7ca2889709359da62264b1205595c92f06cdf1ed4b17415270af384bf6aa6f154850763)))))))))
(br 153
(br 101
(br 92 (k 7 15 0xf917e98d049d87ed65315b496cef269c9bf21243272c69da4f2929a7c9aa94c9454a4e94c14949315b5415653bc99311663f93ab7314fdae93b2528f94a9ed3d31548fd316970f31660a860ab3dada621599ea95454e54d2f5297e93917e56cc5275488f4c58b17) (br 97 (br 148 (k 5 9 0xc14c69e5fa5f110a7598a9b3c3c939f298c5c6fa4f21) (br 162 (k 6 13 0x4f4bf57c4ca929cc7c8fcbd2d23f274944e5692de3e52cbe378fe5a65e314a56f97e47cdf2fc6f110a71be970f) (br 85 (k 5 8 0x24e98a9e5fc44b3a9ec5c84cbace2a5274c57e29e5f170fe33a9f0f) (k 7 15 0x2d2a523f5b27af91775297b45e9a22fc310e5f96e3faf61fad95948527598c2a9493acf6a294b75652758f4e2235b24288a9490a4eb3cc90f223174f487c95212cf169d4c41467313140d74c5aa54b8f85f9a31f829059391f8b86f9cd3949e4216e59946732b88fa5a88a4e81328a0c7d5949d174853b53)))) (k 8 14 0x354c518a6aa1492adaa8a866293b8fd2cdf252a90931dd822b4ab9891f5994150d294c4a095b53e6a2ce8b111129ac9498c84479024ca765ea826ac7d221fc8b274988a7cd498d162292a423563e9134847d22b34c44cb74e6305314849da831f1be978ee47c5c60966873ec9c272835fa7e4f64297a0a968b0cd54d275414e4d58f93547d2d879172722b54f536228f9518bd4c9cb545bb1e624d53b264ada86c5aa66ac5c4854f55aa70514f5066a82c44bc89d549aa4ca731f938506731f4b41fb391b8fd2873935c449aabe7ec3c469fa969593e49988b7c9c9594e6228fc9e8aa5)))
(br 85
(br 89 (br 135 (k 2 2 0x364c3) (k 7 15 0x6f8a4ac258952ff4c4e16298e37d861c262c9ca53fcc35f87f9c2c514abf06797a6e6f97ec3b0eb631ce11f4a558c5fb0ecf110b997ec537d397f98651d515ed494f494cddaf93a623fd31d19274dcdfc5acf21)) (k 5 11 0x7b224a58889895a3595b0ec831acf6df262b3a8e2e37cc590afca7))
(br 81
(k 6 11 0x2a5a2276b59ad731f1129895b9c8a51edbe3991154afc47d672a5739db16bda9c18ee13fd3188a428fa1e21eb9386b63fd16b3)
(br 73
(k 6 13 0x538ee5fdac13d535387b3b97f4b07b5fa2c90a4e8f87f9c293c7cc718e47a8b6b2fca292970a63673d893aceb597eb9c4521c58afa86b9c450f24f1fa585fa74c73fd16b3)
(br 89
(br 144 (k 5 9 0xa9a6f2724e4f5be9cb169bbfc47e4e62dfe7b4c462e4e7fa628b) (br 135 (k 5 6 0x59d1f22c7faa6ae9535b2a6948c32968a5ca634b) (br 130 (k 6 13 0x50c345fe47d6c21445adaa97f8bdbfcb9bb87f98e9b9eec6a2a971f2233128a7fcb43644695ac126ed1889732718f29) (br 146 (k 6 12 0xa6af6ff1ff354bd4b15db58b5bfd0a2a29ba3ea1dae4e49c7f95e85bd8a8c9d5dad8579c261d6dbe4c49babf2718ee1a5c453d) (br 148 (k 3 6 0xd12fcc137cc718e8b) (br 147 (k 6 15 0x1173554c9aa876b1174152c1dc9d584d12ff1a2dd512855a5cc62ab4d930cbfbe94356eba27468d76ea149c6d16da314e1364c3305fa2bea591f5b9ac453d) (br 150 (k 4 6 0xb94dc4798e5ccc48fbfd45) (k 7 15 0xfd5cc3e5a1a5a734513a638b5abe7b2bec3ad68b2d79f66dfe54c446bab5b36ffbb8aeaaaffbd972161a6a929a9c27b5eec61419cd6c7337e8a0c6c454161d16971f29a6f9faa5a8226e63d2d5b88a7b31))))))))
(br 83 (k 6 14 0x2ba6b16745d538f917cb90fc597eb9a9ec99533b15292a437b0f6aba5e26ec15348ba4a7fddd31a1825a1f2f4ed6b55ee74b) (br 95 (k 6 10 0xaf2b441517ad9ec2543d91691ad9529d91137e97310af20ca96f8a92f4f637d5a8905b0ac7b52dbea5) (k 6 15 0x49d0f22e96a4e92d6c3462290cdc529821dc7b31c31d2f49eb623ae6b58d68b5687b1dc17cf6b5a2d8a63c6f5ad724ec7b22d6e0df5696254d6ca54ec529fea196e9dae5071f))))))))
(br 157
(br 101
(br 135 (k 7 12 0x4ea8a58557949569b2e6b188b519175ee86a525a50d794c54f316429487ea8e7e2429b2ae2e20cb72aef6b911f9493a5585f65d1f53d8323e4ee8d1612f29274b92ac949566325e96a528bbd9433145e4c5a7a7aaaa86a2cd425ca728e872f4c62ec3) (br 139 (br 154 (k 5 10 0x20aaaa949b13929acf37d1fbe8cf0fcdf47ede5f555b0a8ac313a6f99e4e5aa33e8b43) (br 181 (k 4 8 0x5c9b49909b2e4da26cae4cb6ea330edba4f43) (k 8 15 0x97a4e5ca634118af95c5050ab2e57ab2893a66822a60a469aa0faa2a6c912b64ca8a44b0c4bcdf4b8dfadae5037d172938679bf434d92c0a35e8ea8293250e9a60df572989bc56ca350d3637c4f5bccf2fd86186c52868d978b9988909beb797e67dcc6fd0e4f590a6cc51f29b7b4d890a829cc7d4f33d314be8650ce69b4b6b4eceb26a6aaebda86830e6a1e2d1a204ab2e49d5494d23ea7c85454f5417e95556d8b19e6fd0e4ea5))) (br 143 (br 97 (br 69 (k 4 10 0x1531414d4ba4094ab596e9d51529) (k 6 15 0xc3a8bc31fb6352c398739a94a25d6e3787352d4e4387314a2aa5c370acbcd8d0635935295475336ee1ac65188712ea3a98eca5b064d4a5a993cb1a962b72f50ea7a30de54d459a96e63)) (k 6 10 0x6316e22d4ab1a0c282a5555359f8c645a8c183619397d262b75c94d584fd29ea0a0d4b530c6278a549ea743)) (k 6 11 0xa18fa62943314b75ca621aa534e3432dd4a2fb610dd316c292a7b7350e4eb3c845cce641ac6a985596ec349c2dd56a515c6514a9d3565f15))))
(br 85
(k 6 12 0x3fd0545cc3062dbe51b0e2e7fafc3166a3fe5eb58c390a529392122ac3929214a52782cdc8ba6d0f)
(br 81
(br 97 (br 135 (k 1 1 0x11f) (k 6 15 0x6fc8492c546f99ea794e26b254c57f1722a8bcbc1dd5345d63568a617317275290ec6322d365f96754c4966aa196fb7689172e4bf22c9b6c89b0984d9727759d53179771f)) (k 6 13 0x295491362254e26d7e23e90a528ba6c8ba52fd5cb54bd3043562e9797a96a0a94b842fe2e909174db3cdd))
(br 77
(k 7 11 0xbf20c41cdcb9ab7274146a97e15ad65b9bf1f45c4fe3e9b8ee37d5b20d978bd8c3549f1aacf37e2e828c58fd0c4de420a56fcde2a50c992b48b878df1ec22aad2fca56f931455295ba2e3e4d47e8f66fade811356f9fa52a746f95a7e9020ee33932df52ae62ec3)
(br 69
(k 6 15 0x17e8fdcc709ba528a76a99e5fd4c4d4408de9a94a5f5355aca52dc515bf9b43cd6ad20e3e1614955a97cdc734a4ee25e771acb720da22a44ea52ad2dd7ec3)
(br 97 (br 95 (k 5 8 0x45d0547c224a53f8ad2e4af358763db7c8faf6b7) (br 83 (k 6 12 0x90d4c2ee437b4a4774951528a87997204a5978a52b4713f4c1a7c5c50e2e5ddcc1ec6f2b6fa52a6a183535bad71f08150d5ea78a54d41daa6b75ae3f672b25293d23ed96091f4555b37) (br 155 (k 4 8 0x97a4a609bf151bf210d1304ee1d8c6b39bf1f) (br 59 (k 4 7 0xa7c5d3528a399a21337d2956b5ca531f) (br 143 (k 6 15 0x13b530b716e60ae476449a29713cbb26a871ec6898c1d8f71707b18d6e439ac0c6972456e4c9126084cadd356295a83) (k 5 9 0x4c45696e9acb52949d2559c17c7f5c90252a6b17)))))) (br 161 (k 6 11 0x14e3b98a5ca4f211ba628de9793e14a57a6ad51aa62d3c56942cf41c5c29c89534c570a4e6f98211256b54bd529bb1f) (k 7 15 0x29f173fd052fc90a0b3712f539065f84ca7ca737d2f2dc7f96e97a0c531be6e98e3e20e0a1ab215a497a0e2b730b74bcb597fa314c5b9fe838f867ade6fc5d2947ece68d7320d7b59e6e45cbfadd8c25e7eb14d5374df8f92f4b5054a4978536fc7d17538672b55737d7f53))))))))
(br 101
(br 169
(k 7 13 0xc34c529262c9a2b2724f3f2e44a5055064e5e55d2fd4198a8b1f24f1718698861c869e9492927ea7c464e53c29f934c643278294553d394a57713d2a54a5ccc4244b9498b63990653d2e5dc9c2fabebfa5e679462c2c59652e53b0e2e28a94a82b91a21f3ab64e9ec322248a52a0c9e3f43)
(br 173 (k 7 13 0x1272e42228aaad459391f5cacc1255ec635593b2f88a2a5c8a6a6b450c533a6ab3d053d28a9ec9c17a9f2f8b8a0a4e9d514b98fb0c19e9f967278886fc9c939872f4d45c98f318b8619734549e3e515634c61f43) (br 177 (k 7 13 0x50c56cc4c326261c8490ca47e93f62d4f488b0afa911ab415a96d5555da192f90c9c2ed4f90a962f6aed0e4f050a6cc6225ca0a5165e30cb926e529f85ccc505938b90892b566c325327a1c7c98ad3151414bd4d18ea6a6c4dd0cc3a96624c51f4a572172b359c24c4e89e49a5c5f33d661fb2947ecf4b5ed870f) (br 181 (k 6 15 0x12104fd4d3069f254153d4e52fa1c5c5353fa1b2651c7c1cd4fa1a4a50e1e1214bd4b438bd1450d859790f92a428aa3ec313f88a2a8ba3e17f8bddc774fe8727) (br 185 (k 7 14 0x1524c5935de4f1117b9398f150a3d858b4a64e5ca9f3f0c3bd98ea5a7e167116dc88cfe4e6dd6782d0c3164cca69e97820e9ebfabe97ca5612fa4bd41acae686529b706d33b6e9329e732525c9864d9ab43938a6a954169cc73552998c5c5147e932b965d7b94a5e4f51728ebac9461cbe870f) (br 189 (k 7 15 0x14f2cc2429798b1725b0f47e9e4bcb751d595b71647d2dbbd0c1ab1727a96a96860b9a7d0e5e59d14a2a5e0dfa284cabf4f286aad6697174165296853e96979436f97f179294f4bd6f90a2a4f4a7ca52f2b25cade40d0e1ec3122608d552972445254151f2e56618b4f6188fa8eb30e26faf25992f90a8ecf0b367a4a8f8df8bddc2962e8fb7496cfe8727) (br 193 (k 7 11 0x45525172a2cbd3f0c798a8a18d815b54f68d871f1fa5158162d775b58652939acc5c9293197a7e8facc399391f2a6a7eb9a7aee27eb94d890a531743ca7cbd864953f4a6b229e2b521d4c5c5169e3b9722e55a61c3e6343) (br 161 (k 8 15 0xc7a7b164dcc498ab292ae428b2d4c6ce59b0c5e66a9e94f48545272a5d8420e9ea2afe53d45af8c12a5bf29619212fe47a1e9329e6f9bca2a0492a52a0d64a55c8ad4f456b1cd54a44f4ad52ab2b998c5c4d5598b9214f5114c52d5288bd65733f1724f6624c4b9a78bfaa253d87a5c5da30e6a5acd872f13fb49329c8c7294b72cd3f5c8a5977a2c5cb361c7c90a3e1bb7f61ca7a5f4b366beab2bc955585b3565be566ff778b91f57521599935bcee23f4b4b67f27) (k 7 14 0x29e5063f3156517111415175a8da53d174951f7ec9c92a2a26aafb276718c31e8e5226abcaaa62d3c92a7a9ca6aaad149a94594d9e2e68d9318e8e4c40d74f8be2d7f9799b43d315b4b6b67458f898aef1145d150c71f93b0c8792914a1cd870f98925a29729f894956cba8a61c45159385854514e8294c9e3eb3)))))))))
(br 93 (k 7 14 0xa2aa64d6524e98e0eedf5c92b170c741c4521132609464b81bea65f2dcc7568c74ac7c4455a2948925c638f8b91dc3bb3d1f25e2e9b0af37c9b8ba6e0de39d4d178fb144d4af8ba6297a6e26b17445c2a7) (k 8 14 0x2de87a4e6798a8303bc9d5d88a4287acc4d62e90a1e7fa6ea72229094f6ac63d8d878f86f953699787793839aba3da9e1f6b0679fe3fcb62765e832fe9799eb3888b6aee7fb0e54e4e5b336a6aee97d8ca38f854d455695f68a0cc71dcb98bd6c879351832f43c815462e12931e5f112630f59817c31597345613dabc5685625b3d662cd4f119b858d8eb307749b7c6f17259a5c3f4adb498245e9aa78fd2c0c659bfcc71bc939fe63dbc31ca39bb3d4f88927908bd96663cb4a5af64bc9521878a6d8dab64ca33fd4b16e3fd2eb315b309253f69652e72c78f9392a49718e5392f1f0bf5f28c6298eaf9fc98c3c549464b8a36398acf18a33cf94c440ae4a524ac5c5b7e2e9b)))))))))
  · exact (br 110
(br 146
(br 104
(br 129
(br 70 (k 4 7 0x2ccb10b32fdfe938cda4a634d) (br 64 (k 4 7 0x858b12b536a72fccf0b92b54e99) (k 7 15 0x2c4859312175958e549ca6224699ac91485df40f232a669242ea298d3426c85a864da8a93acca32bccf4cd043fd4d336162be4e51085accd9ac885a2f5958afa1665195e992d6825d29a26682ac9b2989a449d665c885bfd3b49d315356275)))
(br 101 (k 4 9 0x33527094ab4c72dd9a93c2c4a53566c3d15) (br 81 (k 4 5 0x45453d3253cdf58a770b) (br 89 (br 138 (k 3 5 0xaf49d294c52b) (br 133 (k 6 15 0x14113a4cca42152927533592c417299a882156f576a2991349d1a6b29a84e95b59155952e6522b28b5883aa7a4ea52851ce82ff2b24e9b258a8246a6b27) (k 5 9 0xb15052909b2dc8daca6a52e523fcb92c53595c3d21))) (br 77 (k 6 15 0x508e77315f0a76fabe67cecacb354f85a4e18f575743198f1b4fdfe19b0b87d0c989fe8a8cd53e169fa4c505357f99a9383fa1e4e98e679ff4320c9385cac3fd0f5b99e16a4ad8eff334cf8595f23) (k 5 8 0x1270a7668b3a66a398eff95866a9c8724453ae69e93))))))
(br 108
(br 87 (k 3 5 0x95c3d174dca3) (br 135 (k 4 6 0xacacc59af42ce662ce471d46c50d3731) (br 139 (k 4 6 0x9317e6794ea1c0c1568fa7a870b) (br 126 (k 4 8 0x26a94cc54542c4d61727095ac46985ae51f) (k 7 15 0x93a869dd054d4d531087558b528ccf2fe8a8d95f31442d45311c4c128d731d2a262a6a67c8c1634f90aa240859936559474f9484d95651a06a5d3e8208f5596e8116e568deb1ac8a88bb99f73a5a4699acc24c5cadc9b33e96a3d3c608a31cd45a0a53370de67cae3a19e2154b4fa0637a6d2b9d881aac95a0d3323a9a9474d57a5a98a21c7d6088f30572b31724dade4f0b1318ea46f9)))))
(br 124
(k 7 14 0x32c8d9977327665a37432869348c938c59897211e8d932c533cbf0debd8e8cf04f6b655c9d1e56afc6297ea71265dd0e2e11e8d932c54d64703176919962529b2e44dced278dbf449cc52fd6649936558c52fe56266ab0915596abf2f42b7230a7434da66c718e8b17e9317ea38d8c746db615ec536c3154e6f9466dc6c9348c9ba9ea19435195abf818bf266a1acc2d58e58b6e3eff)
(br 144
(k 6 13 0x4cc2cc59a56b185a3e5062b27216a189a97a58c2d17456764d6629b21e99abc8b88da669da5ebdb890b4ceb214f4ed275ec2d1b47d17a68a7a7693a8abe8a35e9273a8bb58c2d1f46e82b9)
(br 96
(br 156 (k 5 13 0x15b4ed231466dc6c91c74afa8693c5c29ebccd55150dfe43a625797293c0c565fe62a769899b15) (br 152 (k 7 13 0x2e430aa3350ff21e366695e87a2e8aca417e6962a52a8c7417162d255f5463a5469a525519a84296691bfcaf16ea8a868bae6527529a2b551b4971456923fd0f54515ac8564d23cb158d5463a46ccb94a348ba6a36cbb5345fa9eb0b3b353c91543eb217f1b3fcab51692334872be52b1) (br 164 (k 7 15 0x14b51d2b8e9fe9da3616ab332d2b93c2d1f23693a864f5792c66b03133152f4fd14b4cd515153b859fa8fa3629f0b1fd4348d1f46cea36d2b16695abea0c2d232df0f45491c7dfe668fd578a5a7695c2c859468dc3e3b29) (br 148 (br 142 (k 5 7 0x4aca336d1b0d64acfa4dd1e4dd3d4ad670b19652e168dc3d17) (k 7 15 0x28c9bd469ebb859d3e9637e670b1470f47d1b01ea834385a468fa2a8da1ecd2168784c9144ae167ea1e4cdf54d5cd144accb85a468fa2b3b17e95a866d94f4dd2b2ba5695753cada195d95a66b38585994644a570b9192346e2a4cd2346cdb28e1e46d3b48cb38fbfc28e1ea19fa2ae2eaf)) (k 7 15 0x28a8d9c5d915e9e9645163a5ea842f457ac4b250ac3591592fd3d3497b790b0a9e246a2a2a4f0b0ea3e98b1546d1f7f895a7b0b46d17217038e86596e6d1f59a57a6418a531953d4ac9588a606fa8185a3e2acbb8b98d4f485d4606184c5264d20d6a3902a5a7693c2c93c6d1f45cea1469e8a695c2d1b45c4ae1693c0e3ab9)))))
(br 148
(br 76 (br 101 (k 0 0 0x0) (k 6 15 0x2b2ff1b685956cd14eaf15e59b3c0ff46e8647b1d364194e5790b5190b47d0f3f5662368793685bfd172174510258d653b6d9560b2bc8fa5052ba1c2d1b47c85a8691c5c4dc3d9ab9)) (br 68 (k 5 10 0x18140c2c40a968da3e8bd0cfd0bd85abe7ed84879fb512762fdfe23d9ab1) (br 92 (br 126 (k 1 1 0xc7) (br 139 (k 4 5 0x2569b42c506168dd0d23) (k 6 15 0x55c7f4ccdf27c8ea76a2a66a325d7a2cd2b6384dadc8537d9b0b2fc2c4ab5fa5685c6ca1a4659aa31f25626cb35e99b0f))) (k 5 12 0x42d151b73143c53a3e4cd311654347d5a6f91ecd21c1fc7126e8a34ab26696e47d7eff21eaf))))
(br 152 (br 88 (br 166 (k 4 6 0x8dd25592b31747c6d966679470f) (br 154 (k 4 9 0x2ec46d232cd7e66976795648fa1f49) (k 6 15 0x40cab46c48d4745d7248d47c0922d48b9c48fd9ceb422e9b8d9668198a6d976679d4819b65d99f952348a9fa8ba1f592062dca35c8b2aca9341))) (k 5 7 0x1b71740c6d91b87a068bc7443d178ed64c4abea8a2f4d)) (k 5 9 0xc52fe071d11d49db6499671f143505fe93a3b1b103628bda194593c5cfd))))))))
(br 143
(br 101 (k 7 14 0x45d153f4a8ae25454d90a829c887a2ef9244a998992415174e52d68931a7a8aa50a52a60a4896b46e2b271177ca829ca6e64a8a94c741534152531153293e60a968a91a3493e6364c4c14a61e8e8d14e5414762acd) (br 109 (k 7 11 0x16663b04a32362d58e15aa727d9a62be45ba8690830d05214a42a68299609275c4f91fe4899a93b05218dc144c95b1711b7c992949828ea42b5c3c3fd6d49e36574ad2dcc145e62166ff475319ca4315) (br 89 (br 145 (k 5 9 0x56d2b64a625ac9ad0c5f97a95ce5f294bfc4bd397f9bf1d1ff15) (br 93 (k 0 0 0x0) (br 161 (k 4 8 0x256adae417ef941656416d6adbfd0f) (k 6 15 0xb9475319795a152b9608c77e9bf0523a68a0a2629aa52fd41449d8297c7656105476d6b9cccd60a74f1fa68dad164a6f6272f926afd416b63f6a6ff1728ec3d15)))) (k 7 14 0xbdad68ebfd0f454242a2c144ee0b294b494a42fd4e4f95c863bf6620c7608e258ca463cc44e57e63be42fc8b31e8222cc794c15fe324d18ac6c162a5334b982a3a919278d852c6d23276949293068b177ea2abb))))
(br 149
(br 138
(k 7 11 0xa4953355645998ec94144a4c7988949033146da290a6c649a29094f948c91bf214a6b21bf2922e459beab31e62af2ae32a6e8d8df988df22ec12648baa65246cdf64882932cb48c94c2d0368b345096146cc73266242d1b0c7a79be8bb0455e9e3fa2ea99484dd4ec1286431d08e992df34642b5a3727)
(br 126
(br 139 (k 5 10 0x3244b5765598a24596f9364177454ed2732d926c8ab48d73390b2558d65857329) (k 7 15 0x2be527c9b2304c731662b326c9498264b2c57533505292baa0a6e622ba99cc57228ebf31c304bf398b52652641a66ab14e63b6dff1b0ab22cdb325fe37841aa6a18df4122d6b2d57f274e45ca7698a372148c4f535649724d5056ca4229e9996a6c9be63ae4172b32acdb609b263bfe530b))
(br 144 (k 7 15 0x2e4a12049f89e5facc53956c113360b6cbb08eadd665dcbc2754260b2ca7b265d8b9a68a7a8ab94ee86c7afe4758f515273f8b91a267a6c4d906ab6f86f924851c44a63a4e94ac9345960ab6f98f1d24e63a445596653b1ecc87fbf9beb960c2c6d8a165be51b1264594a599b6515314a59697a362bd830f) (br 124 (k 8 15 0x2a42f5562cd724d68adf0bb979be6797f1b196a6a5e23aa72aaa1d05338dc146296a5e92657966166bd335be4d931284bf26250acc8b24c9b5b9b620cdf2fc2fce658d8359cdf41a66ab24c5aa822aed66f97f0336e36ff0df2fc9b2ee07230935f94e2a4ad1269b0a16f8f64c95b27315569184da86df21446a4ead5d8a91beb9a6ca2a3694d0cc565c5c266abadcb55996b45e5e1a76cd175ad4e67a6e3619b451957d1359899b1b4a5970f) (br 130 (k 7 14 0x29b1d0b3a86c12c5321fd332455250eb2286b39668e85867eb350e16c15c8aad354345caaa871b4bdb3411966d8cd8da8285a3b4919697867a5ecd136a19b6ff8d8cb30466d0d4514f5fe86b9859415863b291b665a6653468cbc94982cb36e1e50ccb9385bae4c73fd295852f32e3b31143609323054f6d996286ff16ea1ae4cd49e3739) (br 129 (k 5 9 0xc116160a9a8dd042acff6085299262b7d2f5c98737d418dcc40a7505565fbfd8250636d9) (br 133 (k 5 12 0xcb37c4fd7f1fd4f59c7faff6160961534cf658c16fd04ab8c1a69961adbf2929a6098e5999ed9) (br 139 (k 4 8 0x4cd8ab38b9d5d3398b04c93644c55329) (k 7 15 0x2a454acc538fab1993999412d493ccd660b3a6add7f19c7b49b04182b3d36826c9176b48c59ad72f05b8ea54acc874c5820a959b04b9334839491664b7c629266cb3ab393398a531b1314a636919666fa6c5ad1b60a5edb)))))))))
(br 155
(br 129 (k 6 12 0x609276ca731b4c464864b7e624d531a0ac2324d197864cc6364c673150c59ca5e2fcb5324c50c9234a550d7e62cc482ae4559b6cd8d8db48e4ef9) (br 133 (k 7 15 0x166c1a08c16cc147ecd4a184c9b258acc9b24e9dae41564f1a5825a9726cbfdfb290ff94c8c49e0b1b2532d16155e8213d29d0582a689e94d7219aa92ae99b0460d365231ca36c8c9366371d08e99a9da4ec1a096264851d5d1d53d3b49ccd32e5228e3715) (br 127 (br 145 (k 5 15 0x11db5a725c9b26b4d49c9a27b4ec8b4c49cca4f926cfd) (k 4 8 0x3053904e566c128cdf99a971d)) (k 7 12 0x4a4b93642851d30596598cb998cb24499b05b7210a95c8d9528c1584b1a67218e99a4cd6350e723664f1b192475276d92f19697dac26caf51d5cdb9d86fa5f1d4ed27918cd48ca324e66b24d1135398d126d473119b398dc544ed336594b4ce3a6da4e1b6731b74323aa34ce36f91966d8a52e457549a0a5e50e9a50e6b310dbb1a87274ce360c1549b25ccc4f948646fd))))
(br 161
(br 152 (k 7 15 0x2944dcd52336c6884dc852d3f5969992331d678dc3c2fd2918cc718e6f9a29b36e36ff0f9326362369b9183e6369b49a6632418f3d5156552ab264be59632c9b6da53170a2b2cdb8ba667fa4e94a1f050bf99e6fcd55d29a8bdcc22f75b2a9aaed054b8da5e36e0a9389b9696703) (br 144 (br 87 (k 2 3 0x10f4ccb3) (k 6 15 0x11742c26cdb8b94134529324c185a1f3b0c09766f9834f51616919f24a4f948dfa99a36534f987ae527)) (k 6 12 0x236c93642671b42e8297aa3050c182a47394d42ed3b48d729395e8b8b95145cc6caf8299b2923687cb448ccb8b8cb48e1ef9)))
(br 164
(br 152 (k 7 13 0x296a6c3d2f54c8a9ff3b2ed274cc7f83fcef6726cad22ad1538345465d937153e521122519764d972fd5f8688917452964c55213e494bf5971b13b23c6669eb7cbe3a5fc629376726b5b8da4f030f98da1e94a4323) (k 7 15 0x23681b64d111d414fd8da5e99a5a22a90a3a4d99b1b4fd0f4cecea70b93fd2785aa6a590b4be76999761831d4b5158193b40d374f1fe7ea0a3f4ad1618eb06164bd3549cd142d054b5158192199acc91a3a8a98268a42bf2167ca0a978d14d9212ccfd93aa666a66cb))
(br 167
(k 8 15 0x21f4b54c5c9fea99a21beb9515539085fd727fbf45c93651ac67f99b5724268d36530b25297946a9cec65a1690a5a87ccc4e4df0c59cb05418ea6a4d447b7cad7c9a21766db04ad9391d49e16969393462b0322e93857d967eaaf0f49e96a9887aa68bb2cbb9d8ff28cdf32c5c69b0f49d2199941325391be4793bcb91a4d94d4e4c937d8a3266b1d26b0509b4d5bef918aa695b2d0c56095a4da6b1749e0731)
(br 170
(br 152 (br 101 (k 5 8 0xc98bc6c4dc85291358ba5293a430523687bf4236914a59315) (br 89 (k 3 5 0x999b70f45503) (br 95 (k 5 13 0x24e2f1b51d3f52d232ba46bf5330ab8ba672113932637154149a98a96aa291a4e5062b03) (br 83 (k 4 9 0x364c97cc6d29414819b71543d21) (k 4 15 0x679fe689be81c6cdb51d3f4ed0f49d1741515))))) (k 5 8 0x11b455212428aacc829f28aa42bf15182a72969398a9f35b2423252d3e54a4d99acb))
(br 173
(k 8 14 0x8ba067fc74314b98db644ccc93063b394b446d1740d3b6c88dd05830504cd666dbfd038e92f4b523879238b9173fe82f90cd608cd306731520aaca5a9cb4499aa629aa5c6d234be1e9385fb7c5197667c6d278189b32d331bf0348e2e4cd674fc4fd2f599b6ff141608bb2fccf8dc0c4f6369da666da5e65c5e3a1d51d2068dac5392066d96665b249d96665b462a197174bd27206a59966dc546dc3e0a0ff57d2f4d50651aa699c6c9985a9729b2ed338dc8d27415fb31)
(br 101
(br 152 (br 191 (k 5 11 0xae9a30f49c282a29b77358ca3ab8fda5a4f1b1f25062a94a42a3a7e82a2f53) (br 179 (k 4 6 0x7ec6d3f0d1a5a670f266af98a4da6b17) (br 209 (k 5 9 0xc58c79d9b70f49d1721e7eccd530c4adb15252fd49ee71b) (br 215 (k 5 6 0x2e7174a4a2a4e28b734eeaf1b15f49e2e879fb33) (br 221 (k 5 11 0x14b4ec93ccd531534ce2e45cab8e9172de5290a4e45d278291b49d05484c17e8c549e2b73) (br 227 (k 5 9 0x43d3b49d3346d532a717115b68fe4558a5baa246d057ea4f73) (k 7 15 0x1274b24e8bccc28f0699cec93a528a9fb5304dc5e36a8a429488f4a499a7e9dc5e3a9392154d1749e0a03aa949b7cc6d2741521305fa4a5213448ea52c98adcc54a5245d920e91b4552956a7a6893610255a4487334a5344ad26c45d02a9a8a45d5336e366397c8ea5290982648bee622f3352ca2a971b3b9153e4fd4157fd3))))))) (k 6 12 0x42c45df2326422a33b5652d68a94242a550afe4798a48529c590b5990599c9c1a28f9483ca72a1909f29b13962d298e9f2cd))
(br 95 (br 191 (k 6 11 0x26296a2a60c5c9fc75272c6b9a7a51a064c54558cffa995f93a8f1b0c1a4d7354c98c0e3693d2c3f6628ea4226e2e262f981a2b23) (k 8 15 0x484c522ec7a9663cc446ea6a3a7ea31318dced331829ca42629153fe62ab20abb2cc98a4e3e499a7f318ea0a8ac0c304d1484c18fd3fea63f4ffaf8a6d8d5328e76a5cc6363f4a308b34662ff4751591a6659898a4717131515bf1d0a5aa49b31662bdabf1b15a8dc1498a5aa5a7e919318dc5607670aba7693dcd533145cd531ac535592631c934d94628f17318d96620b3149d354b4afa7693c749fc56061ff1b40e6761)) (br 89 (k 6 13 0x8b3461e8ac8d4b25e989fe90a52919fa87ccc3063a1ff1d98a0a93897cc5398ac0ca29fe56a4e7ec2c3f61e23a94c150f99860c75158191d3fe176726625f1d49e062b4a2b061761) (k 6 15 0x304ff8ea2e82a5a7e9a224ca354e525149b90c2c85aec52d5394a6690c6c3063a85a5a8aa37030ff19268a8cdb26e365d91522e8aa0aa91fc8d182c55460731)))))))))))))
(br 104
(br 146
(br 129
(br 89 (br 138 (k 3 5 0xff2bc4a5fe915b531) (k 7 15 0x2626ca934d5f42c69a1f90e67d6426cb92beb23fd49a6a645bd046555d155452e6a2546b254663291274d95e61893b0c9b4e821ed66b16e7b16e8b26e9fa869b7f8c5916ff30d3194c441a62216daba726d0853049d2beb22aadb332da492d446ab2a889da0a45fe3fd6f16233cde4e4b4b14a5730b)) (br 97 (k 6 10 0x7f15a93a7eff0afadafeb9a9c17cff4dd3c4d97249e625455fb3899136ad2f98a5794f37088a8cb723929444d650529444672bca398888add8abf) (br 81 (k 6 12 0x42c23ca785d0c9b5144a6865396e5f84492e91ac4b72fd364890f3b0b12fcb74d90e48cc45b9234b57d23c5d574ad275622fcb76a932b9) (br 103 (k 3 3 0x911cc20e86af) (br 95 (k 7 13 0xaf04d1b49d58902428a68e323445155b9234c4a123c5aa251a9b050adcb11424e91258a35367313616a53a6d1a6b0a14c49d49cff5888aa6c7349c94a44cd5b93146a2c4da96b5a36af96b9fa669389b5ac4c5fe4da4f1ba1a9e505234565693) (k 8 15 0x18a6b07123d6234eadc2d0e8308523cad588c14c91aa70992359a4595e7b11a57a5c1ec8311f0ba1ace2530b456560718da23430917f91b669730b2354e930995896a5c8949728ab542849d25d1eb108f2859a5ca655e9b2160c64388f57ac5366a91a3d8af31516286a753d26df16f37e769fa661ec5f14d2650b4ed277f9494e4b92655e29b2342d27479be9fa6eb62653b1fea2a374d276d509fd9e468d942aad044ec8e4fcb2538ff4bd1f2995860a0c419ec6fcac6fab6af92e37a6c8f0f653a96252974dc44418f64787f99b4d4dc2e86b7))))))
(br 133
(br 101
(k 5 11 0x13ab32dc28d4d4555a5a8e65ba4e9b16929b2d16660d0532949aab918e5c96ecd)
(br 81 (k 7 13 0x11e8b5ec2745d43132b313aa785896e4cacc49a250a48cb39c9236f836a5a56ac4d5b6ae463a2e31d1727e863b9062e4b5b3915a78c727c831de6e5384797294ce46795e4f9cd1559b8459d36a78ee2247b305155392d4566f3b) (br 89 (br 112 (k 6 13 0x123175116795e2355d1e43291a8b2bc917f92db08919b87320d729911124cda1323d99e58d6c692e8c71a47346a3c7fac29ba525a922ad) (br 92 (k 5 9 0x14d5649d4f45129a4f451276b3694b43698e23d3ab129e9e93b29) (br 147 (k 6 11 0x5cc265352c6b2a095988a733711e60a429995e48d8415f734de665a9222e7335bbfc39936339229d) (br 127 (br 72 (k 4 9 0x4869b6f60446a149d2b43a98515) (k 7 15 0x39a2aaeda5891374e4b89827310a8710a45a6cc8942af4ca829aa5224285604a1d762213b716755b58d64184999cd1a568da16262a7b5922436ca50a234a145832a64c52b4a15796a690baca91abe8ea9a85a8da56d653d94a8255)) (k 4 6 0x44448a4ccf15950e224994299))))) (k 8 14 0x33c5793e5b99e830831ed5e6798e5a98c6796fa364c53e9a3d99f330c726eb398eff9599b231128a99e0f6af0f6b722a3da9c6f8f6cf418c75452d52c6396a4ed6e7b16a62842ae4a16381ed32c727d5e8918e4dd3b2574f57b3e863fc4fae4b503193f7f31d37a18f61625088e5ab84ff47abc958754e499273292732b7f92b4a59ab733e469b0ad27448d363b8b953b3457b4663bfc2bca12e49f23d8e53b868612357a2a53b8450d5ecd1aba1b1ebdb0e16f51576cea3bfe56938a1d3457a6c93adc0da56abd1e53517958b93354ec14569e93))))
(br 89
(br 138 (k 4 6 0xca385fe1c3395a6db2312970a4f2b) (k 8 15 0x5ac5353da8aba9cc8c70af658a6b3313618648adc9b099a655f7fa628dac8a29fe9930ccba0895bfcaf197319a97b52d1f296b38f73309d61972cb1fe5ca8a33cae530f2d64b8974d9454deb637c57a143855f4d4b7ae9314289d3fd3793a2c7faba42a4f6b135ae9c24dd6b30e4e2bdbf5b99893a6aaf252e112958537328e6264e126d8e5140cd653ac3a584d96e62945b6b0c31d294dd36ad90e3155f3118e9b88d2b48994b86460c6c32dd9711))
(br 101 (k 7 15 0x9ab0c9a9ab4356c544b7949aa9accc97a6b2b18630d2628246d64d54d44ea8a5cdf6862e6d6ad93537c93a6a6ac853124f419d8b995c5c6a95f2de529a8a18e7315142f99e5f95ac33346aae5278bc6c546526ac5433526938b76184e91294b0d2713acda18c126a5ba4ec32524eb366711) (br 97 (br 157 (k 5 9 0x31d371c25bca4519c2a696226cbfac8bf9189d31e6b1726e94851afd8b5be2f1b) (br 153 (k 5 9 0xee3587b28d7e56c8b418893044299b5b52d4f110c75ed57a197ea3a3f1b29e45a3f0f) (k 8 15 0x4551f13f88a2b3712e5193f31c562d90f49f5619ead2fcb12e494a8a4ba8d278b9fe45d2f4dd27484ff13f4dc3ef614e33d371113f4da3f0fb5d0c516869388fd153f49c2b2cda1a4f37586222f69bb26a6c45237fa2b5b14f4fca29732f26cbf8ba4e9b8bf9194f4c5278f85ca8a4ea3f4387a2b4b13127682a6a469489912e4e9824c46d26d5a26c975ed6229d0c56972609dc4d876238a614d2debe62a6b672fc7c5893a3dafca1ad62df435ad7757ef62634356ecea77f8c7a8667ace2fa6c28b4356cfecfadea718a455463dafe2e22f9726a3893aacdfc70d9c5191c5194c60a62a747e1f1b))) (br 81 (k 6 10 0x1152b688a2abf4dd1f22e8ac6c70a621c49d87a3e12270c5e3688d0ca1a3e2da9b3862a2fccf5bc4d9c3158dced33) (br 135 (k 4 8 0x12e98d0ccf1a56ec475cd6e4e99f23) (k 7 15 0xb695a1bec99d453a34d52669a6d2e75b17e63a2416a63d3471276867b0afa3f435ba5c4c93a2655a5096a25d396ed435b94d18f4318f3b10b575fc8caf9064accf4985f98e67d64989c29dcd57da18b4a529cafd6f33e471718341893afc536bea5c7d2b498b6afcad4de4715))))))))
(br 149
(br 144 (br 141 (k 3 4 0x10538531326b5a8eff) (br 101 (k 5 9 0x3053b53cb09ab272769885d1f5724dcb9355615364f05276a2a630f14a93a6315) (br 77 (k 5 10 0x1872552785a2b4d029e1e163fa2aa2ce442d6f4319e8aa7233e4ed509fae52920e167fa3edf) (k 7 15 0x29f15255274e5aaaf314c72d4a714edf22a3da46b714d829fe87a2aab84cc2d454567243d054565e14d1f5329ec2d0f455052358247dbeb325e3052f829278a8af29e8aa4ec122a9398ed524e10ac0a4f4d4e4d57fade1693)))) (br 138 (k 8 13 0x5796e639cc4794e6313b24edf2b55e5396e830af669c2938cd49d6e63a4c418d52dec63186aa4eb731d2628ee15252949d318da6c4a4df70c8ca8a724a6764ed1b52885a772966851ec28da52b70feaf33dc241466aa270abb2946e630312928e9aa3694cc5361365bcc54a1d45bc1494a649aa0a98a959a26a64d2448d464ecb252648c94152998863a52b713adf06fcf5395471235a65c2192829c24ea45315ee4eb3) (k 8 15 0xb95169ab728b2f304172b72b68615b3197c3c2dc8d97a87292764d52d988cd25e2dc9b2a47fa0ae45c99f49879315142dd724dc3e52cb05993d60b2e822c2cb35663272869a9522a5272b3434d663170a799a9db2c65d34a698eb750e824ee92292d5505c215ab927ecd94c2ca299a94a922fcc72e4cf15956d7e6399ee114358e9a2946db4ab629d2e67d043fe9a4bab667d25294dc6c4ecaf5356e27659ca58233daa25245aceff4bca0a92bfa5ea728252afc7097ecf8d85f99f1b93a6303)))
(br 133
(k 0 0 0x0)
(br 155
(br 143
(br 127 (k 4 9 0x15b5ad2199acc28ab388a428b26c9cc8d3b) (br 138 (k 5 11 0x34663b1e9fb0c4ed2761a2d5327698a8c2c7519da96bda4ecb2cc7099a45a7723) (k 7 15 0x17b061d1622a08cd9c8e19aa5a30c912e4cd3865230d2d90d0ca0a8aa4861c9e226693dc592762dc256ec61866699651c466296a43330dba9d866390e4593e4d92151cec618c34d94645c8c939c2a48cd49ce128e22186b99474d634cd98a5a305694c6431b)))
(br 144
(k 4 8 0xcb08db6ced2d12765cccff48d1b)
(br 130 (k 6 13 0x40c66a8a515635b52733743818ac95303adaa656d16514c7a5818ce15994661d6c53d6661d2e6628b4b286afccd9711) (br 141 (br 129 (k 4 9 0x5b52750cdfa68c63a9c311) (k 6 15 0xa5a9266cd4c91932f5045294d384cf1cc631c23199f234d822e9abf14e3f17c7f5fd2f18ce133d8613670abf6726a61a2ca151c4433567a1a662fccf6196722d464ee2b2d)) (br 145 (k 5 8 0x30ccd24ea2943adb169b0619375bb6b56c5a4e8b) (br 101 (k 5 12 0x4d40f2a7cd4c9ab9be97ced2724e2ce63a6d2730ccd4a579506862daa92a72757e6711) (br 136 (br 153 (k 5 7 0x2cc57d667b16693abe8b0f645a8c1fe7b22eb6c314331ea9d34a3d156631e67aa74d515874b) (k 7 15 0x24ace66a6c518e14a47521db312c63146c308d29edacba4ea1d6d3703193336b615f8319a23d6f37d41b6b2f5b14dcdd0e06c59ec5b7169394d565475c4df5e54149eb68b08b8196753092b399ad18bc91b6d65ce150e074b)) (k 4 6 0x4bd351616f95a9c98303))))))))
(br 158
(k 7 14 0x13b4cd4b286a9a6626e071749c5ad7b22ca3998b9514a4b1e762d34518693d04a9a6731525963025ca9a70a4e49d83411c2a2d26371f0b498e70a731b619464ed6349c66d45396596630d774eca3918192d531e76cb4e42c7699a9273fdaa30cff648c347dc31b2cc9da36386830398c54a1a761fe972e4c18da0729276938cb8fad6b1aa6999669194531ebba4629aaacd4e18bcc63626d2353cb37fa2b21)
(br 161
(br 144 (k 6 11 0x445365acf6c3145619225ca4ecb4ec9d97270a5aa2a231b1829f9670f2764ed97170b7db66a32e9a968b6a9a96b2d3b4ce0b31) (br 136 (br 143 (br 145 (k 3 5 0xadb0c2ce8aa6b84cd) (k 7 15 0x14a9f5ecc714b46d4e092a73d93f18d174d84db352e5b8a5cfc635061e63b0ca694a52d1b1fd4531d869316e63ccc56d6b61a9ea3127adad6a58a29374b1337f93b5b5ad86b312946d5316f456193318f6329a9493b45668a526ca6d064ecb)) (br 101 (k 5 9 0x1651d4612257919e33e1e9fa2e9b0b55054b2714d224618d902a2a52c3152b1a9a2b4a5bca52cd) (k 8 15 0x4a4ff49c44ae69697f68f37032cc59c8c575fea28a72cc599aca2ade7b819465148f4d9aa2a6a3918813fd875b14e3b96e6797e14d7fa8a40a9cc7618535fe4091e94c0d0f49d36918ad94f4531d2959d2c4b89ac5cc7878de7f9573650fb78ee67852add7e2bead334225c23a99eb1d74679c2b3cb54512357d4145eb6a4d35363fcbf33c6356fb692a538c7a4a6d2629aa2bfd7f2fccf8184dadccf2fc5f8eec329d471b))) (k 6 12 0xb952953ac9869ac5d2d15965a07274a44f8ee2a71b2b4c127eb761851696b5a36c349917998b1a9ea2b0d46252b7304ad4cd6624e9dd05454d54918259ca5971f)))
(br 143
(br 145
(k 6 13 0x3fc9795a60a929cb0c2b74531d53455c2384c71c34561c442767688972a31473518651cc52d29630d36bd94729)
(br 89
(k 6 14 0x1271871143c93c5430c4793a52c9c4d53a9ca8a63b86225c8a9a8b4d0cb584e64798f119894537d6b969059092f15d2a6b6cdc44526229cdad217f861c461f33)
(br 101 (br 138 (k 5 8 0x4c52712fa99473b276c31495ed359da621365295b8d105a9a779f5ee4f1b) (k 7 15 0x13b262a2a4e618b5b0e7649c26a7328d8ebdacf3bb1ab649cbea6b3ba98a28c193d05215242de9a6fcc6664ed49225214a5770c194a436349e370526656cc1296362752d90c3ca28c657e62938c4add2761852d1531152c349e66335310ba9ab0cccc9ea626c9ab0c2c69b336bec4cc43289ea0c9e3711)) (br 153 (k 6 12 0x16e51a5e60ad650636153c5dac97d2c6b117731719a96e6292f46cb770d6d278891b9693b46d3949e42c3) (br 81 (k 5 12 0x12f4e4a6a5a94a1e90cc4b920b4508a9aca797a7213652c55354e5314a5218da1e4d62f3b) (br 73 (k 5 9 0x5fd4c7731c5497e5394c8aa22a2a978b098ae75f8892d4c62a5160a4a521416c630e4e9b) (br 97 (br 141 (k 7 15 0x9ad24aed045354b516b6a9a82514e197a4f1120b0f29a70cc4608a6d2d2f2c35388ca47092993cb429ca52b71a56cbf277a313256d4c5f96f8fb48bf29c9b4c4e14889b63c545f51a16e709634914f912e511a69354ea5b21) (k 4 10 0x9aa634d5ad2f4e4a691a4ec852945d0f)) (k 4 5 0x63c4505454539635b9635f97273))))))))
(br 144 (k 5 9 0x4d62e87a2acb12724e6fc15967fccc30c9bb3ae68792d535971b2cc26e2e6196723) (br 130 (k 6 12 0x87c45294554d4b5270b31666ad6ca32b67b1675254f56d674b19a52986cb88854a4ecb8bccc26acb8ba5e32e528acec978b75153f4be22948a2d6e4e26c7b4ee2f03) (br 136 (k 8 13 0xa7312b6a4e16eab9beff23eb6b30a2acca3356b67b14e59d4f5255b59d2c99a5e12d9fa4f8b4d8f6364b3a9f3351c59cbe961372714ea7a976f24f534fc26d4bcba4e812ae66d7393a9ea5a8e9fbfeb7030a9acee6b38b34d851553bf98ea492abfa58479176aa6cc3058a3c4d95e8ab3adc8cab9369988186e45903539035cdb36f99e9bad9463fc7f8fe0fe94d9ccdbfa1e97a9d86334932ae5354b9194bafa4e60d2340eb69b13354885529622c4ce534e14a56ec311759d5f4d83b29d86a35fc6c618b330e1e43e7e2d64e2dcada6d2727294952cd2a697ab6c4a4ec38d8a90a5468fe6190e5bdb4528d54a589548fe43d7c30d9927adaa0c9e66cb) (k 6 11 0x1874b97a2e93b2c93acc5f84d59aaea5abf4d8a354eb626cadada36a5a66afd862da6695b3535529325971b236505172728dced2f538ff4a45bae7415f8e1a796703)))))))))))
(br 101
(br 146
(br 124
(br 138 (k 3 6 0x568bd50a6cc52dcc1) (k 8 15 0x1712456a6297a245395095d5654b60ccc9bcec499572845f37d6699cac62856b0c95284c598a8a12dbc91262d65295c82fae75f13661afc5a98a60b3e3a17c8733e771b1726193598c849dada5ad37060ca56b499874b26f338ec7c24cac926c3a58acbf4c35ae763f65628c93126c312663b694b5aebe4ed314693b46c5669616a819db0d8a172515875913d18b4561a9f7d09924d736ba1c5c315864d84d66e97d2c9a96e30ca762cce3b11))
(br 92
(br 126 (k 6 12 0x28d825bca450d2b16a8eb04c1a56abda4bea3a8926695a873f94a04b496a4ec28d02b52863b311515a42456b318e8a1a5c8923b31409752123a28e164496606140a5c892cd51246524fe42bd) (k 8 15 0x9b2de3aa18b76acc499aa295823e9695acd6e52cdb4ad37290a6d3d85a1a8a988a7d0e82409aa979b6504d595c844a532619026a93f1434ba9a9fca45e9aaa6a3721276a1cc5363554d137292a850e82c1485319394130d214c54d2731d2f58b171694b94f5bd5f598a78feaf9bf1d0cd1f53d1271d4c8932ac873a93d1f48f3154340d0582544b0922a8ab2c794f57d1b50d3bb4a5c4bd3428c752aefaa6969504b58e8996695ac10913069e50d33a297325eb2b39482eaccc10b5a7857aca7693d3453d3b49e9ab4af4a097a8113da6b56430b))
(br 96
(br 102 (k 6 14 0x4cc9a9f48891a6532a22a9243d498ea6a46a624dc5319622a12fcbd2ec1bc85c44934ca6a5ea9c4cd0b5590b94902ad) (br 97 (k 6 14 0x94a831b47d21276a5a86398df8d89929ca31bf1b9491b55c5c15a4992afd18c55a369614f29b9ad6a1a670f13549e9649d3599a865468a4d653112a315) (br 142 (br 72 (k 4 6 0x1590ea62d248918a9911329) (br 57 (k 5 7 0x7d505594a49c87d94c2c9ca5298c5c4ceb2a4a1711) (br 52 (k 5 10 0x8943aac2855741204889fb3746c9da369bcc485ce4559321f5462696729) (br 47 (k 3 4 0x24ca120cb3) (k 7 15 0x5194485063967394a616147294cdfa52d3342e228718a7e899314bd1325e874a11fa629446b4388ca49129cc9c99a168bcecae89e5da4e33e1628e2e878ab31e22371114e529998c62ed395190423692448148a3249f6529c92c224995262220445264952340a499858b5144297e9f65242e7255))))) (k 5 10 0x4cd3b46d17454fd14d8a8932cd43a0941456a2a4a6252d354dd6f292acd16224d51f46e7327))))
(br 148 (k 4 6 0x14b36d332674512e42e2acd2669aa8731) (br 76 (k 7 13 0x45676a2a6c2cc4eab5225082cc5356a456a4d945274890812ac9da589d4de865152799b1422c9da594b19f279985ba7537a1ab5862b4c9aea7b1435be8a93af33f216a1a5c1565bb0c93a5a17156689312333159a597b59c7d99b14cd8ec4539) (br 136 (br 68 (k 5 7 0xad938ad62a44a19b685a6c1224dad5422458b1d18a2e95ac3) (k 8 15 0x28b8d1237d5751d30c8a8bacd19a10b55a6e6393aad284d518ec548964569156a9315745947450d1acd2b6926109d234d53344e9566a99aad13a47b1692314b29885697f271f4a5a8685a6c4e90b6aab262c748ab354223b7d5bc8f35537bc8911dcbf15a3b97ecd26c8ecc455b0ed2690ad115426a89d4548aa859a2b5151d4a198832ab456d0cb5619e4669368ea6225ccf4c6b20a12d6637926230d64f281)) (k 4 9 0x1aa7eda5854fd1522b2751531)))))))
(br 152
(br 149
(br 138 (k 5 9 0x87b233547505117575532923ab0a852124e49e36294876aa52c9) (br 139 (k 6 12 0x584c713354933a193393ae45c8ab58545a88a9aa6da469364e51b51533a18a0d64c962be44da8729151b99514997721e660a9498c6b9326da468b9284f94d85598f3362a6b1d) (br 130 (k 7 15 0x14a5699b0f12d3353353d6e267534ed477e9412d533a1ae429a97a770f1f4a1adb4153d722e4cd4bea6a91fa54a6a2e61e4399ac10fd4f5729a99aa1ca42d5732702cd6a99bf5725084cdfa97ca4d5548a0a66fd60899ae4f9b6c742d46147565509126a893acab510a6a98f335c98321) (k 7 15 0x8d11a7d26c252932cd6a2d55d37ed237d332ce5ab9284b085ad3d3315d4ecfa2692b4194b0452ec21334a8fab52a652f9266a0aae23a52b04b9bf899d9d7f1b49c354c78eaa69a94b2ceb4c76529dc7c5353b8ec84306520c7a4cb35aca4a55c8a7b14ad22cb52662b5411524bad652a2a445b543a089350cc95a85aa974d5052999ae4505354bd569da945b53550e82a79435652999b35f229f4d4be430f))))
(br 141 (k 7 14 0x6496e569374d504b3cd4a68fa668a6d85a94492730d7e22c3b59cc74d862a4e8760c99d7c63d355b1131257e23294b53d14d4eebf21183529365cada2a4ad314c12e5862e4a53464bace45a447c9ab6d5a83058651d9c9322d4e3e4d544666fd171656224f59315) (br 153 (k 7 14 0x57d7264d842e73257d51b0be4585f260dd43063a9daa6fd039afd4f22706d38a2bf55d2b4b0c74c3b89273f50e2db53584c74dd45af8b09cc9ba3d4531e9b114841529396eb91b65998ec12a25bbe69a515be2a61d8b7b3966b9305fa88c145c9aa54ea22a6be2be61952bf2b51a514c72e58b17) (br 157 (br 138 (k 0 0 0x0) (br 139 (k 3 3 0x3e52117305) (k 6 15 0x30fa14d4b70a998f5158df2509825c8c1354b990c14c9030db652992f94752122cc760d63b085c9ab3f31c8b7e8d531c8b58e9b0f))) (k 8 14 0x15a4da9ec1b46a322ac3172b3127b0848abab6a832751622484c98ad4c354b9498a7398b75998653c8749da32c24d95fa795b6314fb19cc49ec2a795ab3127aeb46a0d4c40a8a9ba9a3f52794b0e221365698666be47e91a93b047e8a099b2954d37c692954ed2a927a56936c1a9ea0ae60a3074f26d4d306c7abea6d8c52972a6acc2dcae445021532939a8a1fb3d224ad26d72c3879614dcc143cd531e2b4b)))))
(br 155
(k 8 14 0x26cb95245491a93859953491f2b9266c12769fa8e2ccc1a4c84a499290d04304b35cca5fb1d1529aa4e29262c74b949dfb1b1915847cb0462937214a63a528244e641be52966a4f1514f1fd7f33d4982a6a315494f63a96a2a3353b9489dc75354b5394a51564c2c1674b4ce3a2e446d4b9d93d4cec64ce3af9155509727ca932119a8ea4e59ca60a2c62c76b5352f9da3af94e44d4c561a3a93b25218a9612b4bf292b098a568ad2a4b39397ec324e9b2942d699db55a52542b089b5858ac096fb1b3452555ca9615355f1ae66a0d1462a96a4c76231f)
(br 158
(k 8 15 0x29b3b51563145a1986a9a671729ebba769989aa5b4387be4a29414d666b58f99d852f32b09aa64cce1f1d46c948c354c5bd5331df33b8ba8a27721515298da4efd0a91fe7693a3a30454e825eae652a8a9231cb697aa0a76b92769b0c150572b0a52c32a299c75f305276618cda9a37152523e4879f32110b3f50f909457cced4a4e5294b5513e52121e908df858f98bcec17f39524f94a60b595c861d3337e42a0979506530b3e51b0a3a84c99086faacb37cc549985498b33515f294c5e3a3f52d4e48dac263c8bafccf9cc1515185534b333d3f85a2b219388ba3e8ebe42ad537cc559b2b)
(br 161
(br 143 (k 8 15 0x24294ced4549c5c986a293b90a6aa0939335f22c2a8a9ab29b6a2ae555336531729aaf8c95266a484cda094f5165a7ec3c33458cbbb49825556da6c8572286925684b966b9172c19484b69eb9172a8a944cd3b5c95aa4ac6c30c15c95acd7cc142d5411f45aca42055a99488a2d2494a92a9304948892a53a8d91740ab41333f2cd2753d3a49ea68d8814e4c9a2a2ec5618a2a854a29a9aa8a9ca52ad0f93055a50d2493a729a94da2b159b11) (br 147 (k 4 7 0x7f2fcc133e430520a64aa317) (br 102 (k 4 7 0x20a9498a9ac5c96c3d0b) (k 7 15 0xa784ba8e40d3d3b29a5998305909f2129a7c2d3b7e8a7981a096b213f61e43cdf8d9394a62eb91453046a9030f3f5722e5f28da2e911053e542448c14bd0f2762734f5152f82a366dd8187c84fd21e8da2ef95c9053e55aa5))))
(br 164
(br 149 (k 7 15 0x1213e46aa8a9da9e58cb35ce1e4a52d485fa8f83f5664e8c2a6c8450567292260a25b0f7ca36b91fa5149d3546f97a9dae44ea8a6a8a15cbf5925855753cdf17260bf6421fab32f373644ae9bf4b297419494530655df45a97a60ca5f28d8c12a4c94a62a0b35cc84f92a60b1d1555ce429a87ea9ac929b218ea5a8fa363262b2726a96855a36f92a46fca4a18aa3a2860acd) (br 92 (k 5 10 0x11b94bf52d504f94bd3929a3e5693045bced5b7e9b71d141285f22ce4305) (k 8 15 0x2a4090ced418a9fac9266b69b7114e888a0b4b4ee524a5214cd3927294a4260cec6495a54983815b6360996295b11305214168ac314b4cc43e66a9d3ca9ddd635162294a5a3e539284a94462a4a60acd0a0d4c60ab669cd55067f4b182a6ccca6ab71b88a5a58e4246d632234b4ecc14862b2714559a0a6198357d2f0e62f89336d0e4564eb3252a2b0e9613b4b296c7356d6515271fa82ca6c632529455053e6771d)))
(br 149
(br 86
(k 5 7 0x45445d1b66be4a8860c1672b9161544c166a8a1f48ba175520aaac7d7329)
(br 98
(k 6 14 0x1611836b5351746cfd43c45d1f53573394546491d21ca6afe37a7e264a16fae49b85a3e3262a8da1f2116126c8146d4545e3a1568dc55176688bc750f50572f9)
(br 92
(br 182 (k 6 12 0x55d1b2371d2a296a8afd23ab4ac2aca5a44c149986fa5caa95573859f28f85ed944d25e8982a366dc856061f212768fa9a5e64296a3739) (br 170 (k 6 11 0xbe97a37d475ce9b0b47d1b0a6c2e72306522747d90c152d25a4b5524851b5baa2f925a45d654ed4d4151f9c90546e42fd) (br 194 (br 188 (k 6 15 0x12149d39544a0aa290c2ca9c5c4e54d5660a949f28ea42242fd42cb7544df8f24e7f23a49e2ebf1213052985a2e8db7c0fd90a531d85cfc276f996a430f) (k 6 11 0x49c87ccc8310ea3e0d6311242d2637cb5b191743e66a9d9c485054a539859457e952939f482a3627642a09f2a11be82aa2252a0d3d8f4fe164861eb3)) (br 200 (k 6 11 0xf91941d2664d1fa549f4a29aa3575e3e52a8f2427ca8482890d3d3f8592d87acc4a5418ea4f1f10b46e72aca3a1670b46d0594a5a7e96946d0f304fd908a8d3ca6a8f1d565f379) (br 212 (k 6 10 0x3052946c8eac6a2a76fd4b454a5305089304b382ce47ea9a8fa36829455361f21152133055b945276a2ca5214b5faf9) (br 218 (k 7 13 0x5a5773e53f252909f2294974aa3c96a729092782a1f1f0a5c754549d2d485534e5fa2434f4cd3f85a1eb30c18284b67f0b46d0525aa8da4c19097b2dd517c91d4b4a3aa687d44a7b02b1c85274e5fb79) (k 8 15 0x13324c37e3a2baa63e6664d1f24b890b04f925d2a8f09d90a829ca84b1aa699905505454b5214ac7c85a1e82acc94a723f582a890b545273f64241440cb496d0493abac11f2c914125cc18f8b259ca42cd1b3e63a7e93b214a87ec85512823e6a21aabaa367cc74fd27642951ade45e5512f2fd7c8a23698245d1b4850f24f058f9213047ebe54223e87bf44cc14df59994294892cc59913298291f2c260ca5fa16360d339f98259c2d1f46cb4c150f90882adc4a6caa2a5afd7c9f4b98b26cd77335452ee9ddcece8fac6998df59887a0b1f20a6facc7ca84ca474cd5dd4549d73183331fb6316a6facc3f5f23698224d3358e3e24d3358c46305421fb0f37d666536260aa2545213047ca84879beb3328d6f213bb0a8afd4152d0b382ce4a2a5a7ea3682a1f21039c156e5152d7ebe4fbc1)))))))
(k 6 13 0x295272528a98285b3482a3a274fd4153b514a3a5e99a8aacc7493ad3559091524e9da367ea2b219c95221f214d43089a4ea42a8c751564845ec34513b5154b7ea2e8ac75f2a1))))
(br 92 (k 7 14 0x5e4316664d863cee1e97d85f31d46c2a2a6d848999a7696bf4267414b5f30504ec15799d853cc59dc5d2d7e9458d853e9b3b87c845052f6460a505455363628b4b2c2a7cee1e29ea0c16aa54e2f2918aa5a66534b0aab3b7ea5a9493b90a3739) (br 98 (br 144 (k 3 4 0x236a2b0d27) (br 124 (k 5 7 0x45ea6b1a66cd236c309aa7361408336c3334d51f1d) (k 6 15 0x4e51523afd04d6c29d2051b61a8a27f2750545488c34d84cd859a267618e8c711264d4ca2c6f0a2732753c93d16ab11056b36228e9fac1))) (k 7 13 0x90c9d45252a29fb3b12d4cdf2cd105484416c33b5284cc445c49921e228ab25214e64e272c95442a6666dc449da6af98e91d1531166a8424f334bc99ad254a37354e4b4b129cd144e64ea2d56224d52d4e44e6c62c3351619ad35399dc6c8a9364cd9ac77c888aaa66d2d1b5148d9fb2720a7ecee52ad))))))))))
(br 98
(br 149
(br 143
(br 109
(k 4 7 0x9b4852d47498abb1522a8dc3d17)
(br 141 (k 4 10 0x29a9c8390936ff4b48b3f46393715) (br 77 (k 4 6 0x11545cff48d431fe87a2ab3) (br 135 (k 2 2 0x242b9) (br 139 (k 1 1 0xfd) (br 127 (br 145 (k 1 1 0xfd) (br 89 (k 6 15 0x12d2fc5364298aba293414c63ac11452d49953541909529ea6aaea3b2f2b5431f2489825883ecbe422c662fd) (k 4 5 0x1531fa831c220d7390d8cbf))) (k 4 7 0xf936531242384cda998e4c51d274c759a4715)))))))
(br 129 (k 6 14 0x4d5fe5c99e2d25a942bed8455d3f4d53b408b726543810b33e8e65794956572c18ea2a2c4c191be55104d922a8d151b8e972d9) (br 89 (br 135 (k 3 3 0x2bc7fc84d9) (br 138 (k 4 7 0x994e58e9b88f30556e11f327) (k 6 15 0x534bf123708b755d3307d43a78e1266a1d3c5e16a91b86fe53d1d1f8bd13970a428d578aea4e998bbb0927a0b845897a305c3217f891b848567c2ca28e2b4a66f90d92e4608e2f98ea42fd))) (k 8 15 0x2dcbf12e289128a9830b0731b29ba2e16830cf7ca726ca421ec7fa5d7733e174304790a45abcdf0f6c7709b260c8c38521408de45499ac96e385fe1824bc2c59dff1b454709f4bfb987fb84b93e6462e4f93f51ba1aec5b9763648da428abe50645d1b3f4f93fe86304d93e646db11b544b12b2e17fa4219d2f46c998a870bfe1619f0b25f153fd0f46c859fe90a364ed2746e2a4ee2f732168aa368791546c93a7717b9a6bc314f33e16909fe8aa1e49d3b8ba6bb322a8da1e8ba6ba323a7fa425352f8a9278ba1f9341aac182a6aaccf859fa242b49f2a4bfccf8d885b861e3fcc72dd0b43db733))))
(br 146
(br 129
(br 124 (k 8 15 0x11b0ce3bbfc7f27c8f22e9dabc535174d67e59e6626a9cd6e36157155551746e7697a9c2bcff2e5564e9b667897a7e9aa767d277595bc61c5d4e4dd3c6094f8893128b1159d4f9994fa585a9b31d2bcb997875264bd91a2ab3145579b6618539664dbfc4d967271121ec854d95aaf136ab94ec38889b30e363fcc32be2b371822ac832d4bb7f847a34bd2ad5e2b453add863fd152f44596ab74dafc1ecdb24e9b7fa6226e368b97343) (br 108 (k 6 12 0x13113549e22a8902508a19d91d5651198a6c5f96616e5e9e4a18ea764766291111525395853a4088526556133119b9614c636c30a4b05315463ab9) (br 156 (k 5 8 0x4ec48cb35e92d588a18eae53505cd5e3a9a962c1) (br 92 (k 3 6 0x1dc9b53a9e2ad671d) (br 96 (k 6 11 0x26b6952466d64468eb4d0bb5f94e2ad661a559a4c740894696e588894caccdb7f897bfd27334af55898ab248af26915a3ea4eac922892666f11) (br 136 (k 8 15 0x4ea2e50a34ab174811fe33d1e9b93a2c88d634cd4749d2b54213e50bfc9d4dcabbc88f3886345ccf2ad026901b65a5699b6915aa12d4d2b10cd19d1a3a91e5082851f451429d29e5f942ff2acd23343aa44e2284ab2c88d2b54d58d24468ba5689d474ad508ad0a250a7522891665b8bb564691045513a732d27d06b16d663d89716c7b4f96e917f87d4b50b50c3d913274d8bb1565d9ec53e6f1548ccf6682995ab32d246a5aa71fe3fa6d860512d4eeb0912b3142a727e91a6e3a99) (k 5 6 0x5e446e6b6952466a5a4291b5856f592f2aca934d)))))))
(br 133
(br 89
(br 112 (k 7 15 0x29f594851a25cfaff159524977fc8c26da9c9a861f6b225caf24eb57f8894f6468f0972d5fe2f99e4843ed04515548d2d51e5d14f50c5d4799c2251e7fa4619ca67109b7fa462bb3d5851e7b112348b696b590f4674747d5852d4c889389613dc4450d332edfe52cb1a791db09239e890a347944b04445395851e2d49723ccf5589930e41adb5926749585fead) (br 108 (k 6 11 0x56d3713c5f57d4f13e9b08f2acc7298913b89144b52245371d1125697a4fabca0a729088f2dc9b3063ab9) (br 136 (k 6 15 0x244ab4dc5854f2b5324cd43a487753cd2265493887d2451250d4f29a892b58226f5950d414b562ff0ff4c91258a6c567025d94993d145659b1f49b4c89b348e2449595248960c745693630512af) (k 6 11 0xa7d25591238e9faa6a64265598ed85352c457cf44ccc78e95e5f55923ac1505722e53558ce4468ff58a8a4da86578b4a5abd2c4a1d042ed657321))))
(br 161 (k 6 12 0x22e831dc52d572ce4f98f4919e8bd0539708992247fa9b494d62225aa2d35935a4cf909b29b136445fedb) (br 145 (k 4 7 0x176db0cf116af2edc251549889b29b) (br 153 (k 4 8 0x224df2dcc133c558f6419823859f3736ca7) (br 201 (k 2 2 0x18337) (k 7 15 0x1166da6c8bb06459b64ed1722f4f59db34da0c8a99e608a2ad244ab3112e455976e136456ee33941cdc4b98225c7b304608f7b341a9c4ed065388b46eb65326e2e29a94f2bef73745d1b4ed0646eb66329eb3a768d85db051533e6fa3))))))
(br 109
(br 92 (k 5 8 0x11b8e963314849fab62ec8f9898226e471723a90a36f90a0c74bd6c89b534b198a430f) (br 108 (k 5 9 0x21e228da1e8bc7429e228d8a2a3698a9cb58ba1ec326ea1a42919438fa7630e1e9b) (br 96 (k 6 12 0x2cc1f66e445668fa3687a2f1d50c9ba3e25ea3a3a9aa827d15b9b2428ad65662229f46c9731e86ff1434f91e4b96e4dd56cd) (k 7 15 0x2864d896c3d151871798a72b1292166938b325c9d61d6c7fa6e4d91e63d0c3d89d2d5673319b234c84cdfe3991e63a64e21765a9699f92e8aa46991a502286ff08d144b54cc9d314751222f5b0a7acccc7fd0c66a3b2350c4493839cdd456189fb32b4a8b4349c93ccc50cbb93abab4c7d217f850a144489b50c463a1864495b438d861a4f4321d372622d502389431d485fa0b3adbfd232b33b49e2af9))))
(br 89
(br 153 (br 135 (k 4 8 0x8e972a2a9298d2c2ae22a4e4d5d) (br 126 (k 4 9 0x3e4bd0c15c5457caa26c8799cc7521) (k 7 15 0x38b2253d8298be5511272fc7b386b71f0ffb58991ed5629eb9ac25fc74a7aeee113a6793eaf0894ea6e4bcbf55b0e962648eb64d2df450c534ca344ccb50a13b732fc226b2bca92b0df5cd11ba50851b582579164ee442bc9d36722511222653a558ac9ecab7fad64e1ec4e986589c34b6fc4539))) (k 7 15 0x1274bd8b4ea6e1ec9392f5b26cb17fc44fd43c989827c82868fafcada59766fd145697eb9976c71bf37888bb4c4b13e4a2b85fe0ff5897331444d98786388fb1ce631f169bb84565c258ad2a49417cbfe2b23))
(br 85 (k 7 14 0x10a6796e45afe769bc6d4b4449895a7c8bf5f5358ba3a7e87c9b2909c2bf0e15fa1f670bf3feb6a74de36c31fe8b8618f92e4e17fa1f5b23c7f8e1618e6bf1732757e47c9c3fd175f9873b22a61a6b378da0c1ed5725aa7162bf889fa1217fafd4759d378da1f33) (br 93 (br 161 (k 5 10 0x70a427c97a136bf37e366393a30c5aa65731713766917578539369d4dd8711) (k 7 15 0x5155d49c4dd8b90ad2be98f151fe93a6f1b4748dbf4384f93062a384c12dcb398eff4d6368e9fa56d1b2fe2e8311b7c87cc6e6290a6e45dc2c322f4b4442cf1b475fe4f972888ad22a7726e3e27f113f51b4566e15e56b041ed424195e4db857f23)) (br 145 (k 6 13 0x3fd0f0e13e5fe4c4d987add371c2589b2bf1c2cf19eb79fe0fe679be57c5cff1b30f446861cc9d21eb93fe3e15a5a95f1146cff9b88b9fa7c9b31b1cc88a37371b29d3fd7ec3) (br 153 (k 5 12 0x29ec22fc492bcb129e6e49cdfa28a739c448fc6c988a72fcf690a3e8dbfd0f) (br 161 (k 7 15 0xa0a62f92c468d6e2157e63b8437ccf5dd4d56d3dacafb17262fd14e67c3c13f4ec7d2f162275065395f371ccadaf64dbfe225c9fa1414c5f2ff8d87fa6d1b20c8dc7e1e3e4646b2bed142b53dacafb1b1594db2629e968dae62ec30b9515351bf1b31e2e385ff3b) (br 65 (k 6 14 0x9ac5d374547fa1e9d87f8ff37f075b4ed3647870a4e9db0c384d961dfd7e505358fa6e5fc8f47d37d188f94e385175f9494e6ce384d92e51f93a769bb0f2614e5fcecb721c3312c6f98ee71b) (k 6 15 0x3fd1543c6c9f21f26ce849d17e8fd14ab8ce1f8fe979be8fae42e5c37d4d62e9b9375f62a14d5889b7ca720be3f99f17709b35b26a28aa0d7d5b7fc7c275f24494d48a7290917709b2bf4de36c3)))))))))))
(br 109
(br 136 (br 142 (k 6 11 0x4dcff536826facc732e2a6852c73bfb267b37d0ec31876b18e514c7c28c7988a932489b0cccc293723) (br 102 (br 152 (k 3 7 0x4793e4daa5174e4f9) (br 176 (k 4 7 0x282a88ad194b1a6a6af924f15) (k 6 15 0x2829abe4491a5390df2f94e2682a68246ad34d29e5b37c53a911a548a232b4a29f6db496423532549c4919829aa84b48c1a2a9a3e51a32e7454b12b4a2a2da93d36724e68a9ae44569363069f49))) (k 7 11 0x9d2045b5323d8991494f324b1a4ac256d14399062b49d599165b97620c5b93ab36189d1cc8130d434dc9c5d88d53cad0756c912648ad54d352214f4d1f454db4ad619234dcc44bc41c9e86398afd054fa994161d4f24f6b50d660f646d3463265860aa4dd4948a634d29293cd493d1666ff))) (k 7 14 0x60c853d24335183314b5431be6c93190983172dcad26260c6c2cd6b6099290a3656c3c6092f4844bd5b317f8618ad23e62ff0c34cdfe98c863609f2ecb37fb04b78ea72f911d30493c6c9da3a919672f7c8c19c8b15051d98893a631b37d39648ff4c64315))
(br 89
(k 7 13 0x1373fc7fead93ad82b25d3666537516971143c60a62a285aac6c754c6fa834528aa9a6ec32a663cc6223e51150e1e262a2a5afd7f99f21c9b58c5ae6ea9b0cff8ac8c9ca6238463c75271c2b1a3aa287b1c3614e86fa448747d6c439c37b0ad5ccb0aa731939375149d61945a7d2e2229e2dc2f13c5f21d861dd2c8b8795d16cc70aa9ccc7c9a4e3e552a4abb6b1539b2627e85b10ea988d6dff33)
(br 93
(k 8 14 0xafa6e6304c8fac759dff3b1f2908637fa2a1feb55756b37e376322a13e63dcda37f911485453f636419cc37e2a8b8909928bcbdf24c5fa2d7214b42fc87a0ad7110da5ad5d63c54ae916b5bf6375322a262fd39a2211137cbe53c6ea74b0a94c5fa9a9f2909378a844937211524cc44889f298bf4708f936c5636c30b737e2a6095a7c91d7ea2e385312b6222d6a0c451545cc32e4ee5f9112dd37230e109d4dd459f8a7506a68bb0ca2c8e224851b187117ea5b43)
(br 145
(k 5 8 0x98bf44c51d7ea72f91f256c54aa88b63c4e95b174fe8a2d68b26e6e1125fa2d4b5aea711)
(br 153
(br 124 (k 4 6 0x832dc54d8f8da1c3d90e459dc1eeb69da36a7) (k 6 15 0x8b63d1759cade1456ddd693d94d475122dcdf2a6b3c6e6223a98a8a7b9fc452d0a5c44f69f91d98bf446dff21))
(br 161 (br 157 (k 3 4 0x45cff16b5f586fd) (br 97 (br 144 (k 3 4 0x2228ba6d1b) (k 6 15 0x419365c66e9aa5ea0b46296a7d35352b639d167ea994b8bc453d14588ce44fd2f8895b57d6b9cbf52d)) (k 2 2 0x444fd))) (br 97 (br 141 (k 7 15 0x14d5a5535254b1fe4cd05274ed371325b949515414f52f7fc8444a6297a6f2d4e4a294b26f670b13b89f8f18c8b2829aad753a68ad4d427e3c87a2c44d4d0e26c9d2fc892b5c2272f925c894cc4490a22446620b7a6aa69dcc5217cbf4a98992dcbf274bd29cad262a9b4911324e1488a726cbd2b71b15) (k 5 10 0x1515853113d7ea63174d5212b47e95af922e9fafa4bea69bc54475155bad70f)) (k 5 9 0x31a9cb737c7fafaafa6aa08fd4e6ba6fa0c5aa22b59bf63))))))))))
(br 89 (k 7 13 0x9b107113fc988b59cc9b13a94b0e22286c7324c37f8c38ac8c61a4e7f831c9c63bfc7f876c3ad9055141224f648e651bfcc73d8b591ec931d1611f27294445216498effbd8c3ad6a9abf1115327622c313a63d3e97330dfa4a62304b528656b1dfe82a2b2b) (br 93 (br 145 (k 5 12 0x3dc95412d74ec98b522c9bb58c951bfc26e4a2949b7ec5c70983150ad7094a6693711) (k 7 15 0x1150ad37632c68354c931be669061937f93693d7d2b0d53e56a6fd8d26ad8cd1ac6f24ca714e6fa0d631be669cea6354c951c6c3d9be22c6b1bd6329cb1936931ce374b20a1cd6326cd1a572724f538dd0c2e46fc845b1be66a4b69514c73986a98282a3773418d5172c9518d52b4a30e651c6c52972dfa99211ab0546e873b)) (br 97 (k 8 15 0x3d9064588b5bd6d3f11651a6c7fa236b0774fd172d946b19fe45d1118cff4dad7430a345ad613f6acb729ca32dd6e875312988a2e7f925444ffa1a2b4b1051b56e448f60d6df0c6b728c3b26e7f9ec1ed6e51a2eb61fe6b1ec8b58ed645c2dcdf98a93114942fa5ccc4c4b97c95a66870a24709ed41173214a466a4e5cbe4a582a4a4c494a62909ec2b4a926dc2f9324a57e8890cda4be4a50b12269a2a49326dc254e5331131225c2ad88888b7ce127ac928e2b1b09b22dbe3d94348546246f94d55a28a4ea52df82870a4294a24f929636192709f31b2374d4e5252b62b3b) (br 81 (k 6 15 0x495310f64d8a64596b26d7b4edb24edaa64bfd17182549931523a98c44354c9287390fa44982a921515245fe1ece650d634d94a3fcf94155b5c87f972d9324c718254993159da8b1b) (k 5 10 0x1fe93dadaf2d7b34ec6fa4a9db96258f6831be5ad8c8a98e7099a6fa4c6c94a6698ebda5743)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, false), (134, false), (140, true), (92, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 124 = 0 := hmem (124, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 0 := hmem (141, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, false), (134, false), (140, false), (125, false), (128, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 124 = 0 := hmem (124, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, false), (134, false), (140, false), (125, false), (128, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 124 = 0 := hmem (124, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3.main
