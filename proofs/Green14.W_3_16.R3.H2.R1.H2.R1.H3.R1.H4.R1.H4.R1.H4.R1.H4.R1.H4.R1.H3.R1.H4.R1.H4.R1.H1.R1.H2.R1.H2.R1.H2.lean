import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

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
    ClosedState 114 238 (0x48020020000000000000000000000000000, 0x2107c8000000000000000000000000000) ∧
    ClosedState 114 238 (0x10200024000000000000000000000000000, 0x5f07d0000000000000000000000000000) ∧
    ClosedState 114 238 (0x1200020400000000000000000000000000, 0x5f07d5000000000000000000000000000) ∧
    ClosedState 114 238 (0x200020400000000000000000000000000, 0x15f07d5000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 106
(br 102
(br 134 (k 6 10 0x1394b49cc6450e6293a4a968a1b65574b6731726696a968ba3341262a08bd14eb3509124c97134761205394c5b25c48164428575b694e69cc5395059335) (br 109 (k 6 13 0x5ea7ea324cc30ff4d6ae4d4ff438ad3ff0e8e93d56d392a52b5b46f4d62e8f0c388a9a8ec1c146ad549863e8b5294ad15aab6c8711f48960a3280a5c9aa3a219114b5462d52ed7) (br 139 (k 7 12 0x1574b426b575ad2550e62d91359885995331508d2153316cb24264a998898a85925cb04699252e4b250cd337b1a14296a82b99ace44d4d3c58609a7312e4a1c96be4d4bd34cae0fa929736361cd3368bdbac449892b46a6e2f5a65164e2068701) (k 8 20 0x7eaacc33fd1942d1d0c36c5918cae2a095a649b219ead4f43c91ab98884edecd3988465fe85a1c4dea6858a7276beab53488972cf59931464893643253a699114665aa931834d523ec4469cc4da2628caccee0d7568e2a9272a0a624e54d349aeb9264c936503350b95162280a32a0a168e9313653d2e2c8a8298c666abd07729e4a9ba66968d95e8839726c931284b93657b193266a25cc30b98c95acf4e42e33556632649b2ff083cd5c18cae2649829cd4c2e5312b66a92d0552304c91fe5fb64969b236553191826caf6173f2d6af9394450167911a993913134d5311368ab33cee30ccf4089a9a7531875f33d66a6853d5311304c922296cc45098298c64d92226caf6172b))))
(br 108 (k 8 19 0x1112fcdb17f1742c10ea08874a4bd9ad4eb2af883a6e9f2fdb6858bf8bae49ea965fa161660b5d9d379a896ab2ceafacd174fa1d0710e4b93534e2e85afd4b5cd3c19f8bcf48712e60b6e6210eb952d3da7a949893f4ac9a93f374c5a96d93526aa6d8e7a21ca755e964dd4352d3dcf9172972942f2a12edb1e4872fd4bc595326e8fb6d3dc086d8f29721d4b2feee4d55f26b5353498c5c98c2c9ba72a6ca6da4d4b697280afcabd2e9e297295354150c19d3fbbaae53cd50bacb0c0bf52ec696cd58618735a084bca5076d880a833d29c305925366abf282db8b93185c9c52cbbb392ecb94e9b869a1c53a6aa9afc8c9e57a2b33552d520bb3d17662a1c60927246022f94b53afc96a66798685d9a73d1ac699e450e6214d2755d719aa72bf8b822eab8ef5f2f4bb3d0f2b5d2e7e25c8f1bc4055a5cafc438ee9ba7db6ff) (br 105 (k 7 15 0x1354ad1722e4dd39495338085faf4934c93d28d59549374cd8211788acb37495928cbfc838ff23ca75197e26eff43cc45361aa0a2e9aa5285c9c2f62260c741feb34ad1741d0e2ccfe5d94e3588b97a8729d462231747c5692651af57eb9) (br 126 (k 7 15 0x93986ab9722e57b012845c94339262a92625ca029cb44b0aa2489722f582c08a3508ddb2ca45d9522f56594d04a793a2ee53b0d53a58d4aa5399eab25f86baad461825597a5fb5cc36dc442a4c13157ab2aae9c8bd54cdb888cf28da30b0b94e4999a8870bd55a16a36889cb45b71d) (br 93 (k 8 15 0x2f5a280b5ca513e42ae4acc4423ed1b3ab25ec7417335505529f9a25ea528e8a51a25ec7488ae53f5f09f5c937a78b32f63b5325aab9572ea95cb4bd4448e92e4f9af8351896cc429d925297a96c9c44552b4a7296b5d1d9e8939825cd5c5c9af114b57f17182649a24f5315654b2fca3ab96b24f57b985493f3517e9ac5c9eb46224d531444c14665a2028c9a21fa1c88952aca32609e44895288982a35ebfc2a4d72f49f564f2232bd445535654d1a296a1b4111e83ca51d45d0e17b115342a6225ea5b17097abbfc8bc767ac3) (br 84 (k 7 13 0x68cf4689e42e55685a8cdb187531351ae939e4a317adb8c9921575992f3d36c9f68bfc688a764c5c30ca53c8d751861a4f2d214bd6dca4518976d92942ccf29ca36b90b0c57fa8cab33d4a2f4d14f46b1ae4bb6d8622ea32346bb6cdd5cb0487) (k 8 15 0x1273fc6b98635a844acf28b88fa7c94c5d7e35c9f55d1f6dae429d268fb241ff3926b199e8b323cd72acf225cff0972f5feb327db6d10559873554cf224ca19e84faa661cd57e5e957284bd8bc04688a15e94a8696645d535054d27264c451d9e8792f494caeb218655b450d3581670a4b511b8903170c57fa4e6ba530d1177facd7e23ca511911eff49d668e87d4e92252a5cab1324e9564895747d4a5cafc619264e9728897ad76db0445cfe8583ba175724d1f648b9948b3508948f65593e7f42da236c9f142649325ebfd0b8c91a17aff1425ec5e0225acca223150b2c903171ae47b32376e24650b23cb2db13f7f972b3093c5cdb4b9aed12724b4a18ba9aa0a530d2f582a3)))))))
(br 126
(br 133 (br 103 (k 6 10 0xb9a5a6e6eca457b02b9acaab97ac114b4f662b6a3ad1193298f6b596b19e96b1abeab8abcd49aa7b675768711) (k 8 15 0x15259b349599ad72d44ae228eb14c123a265114755e47b449aaba9f888a6a954a4819594f55d2b4d4abcfd6627e95a54874f4cd63866cd4990c766a971124f1d68b0c5a97e6289598e9729d869f17e5a99a6084ab64b53345489563b0586a513e36450b1d4d0a9639224e9a66c9a3674396326aa0d3d27474525826c97268a9b4b253830d963956699664f94f674a8b9284a9244c1172c509b2e51d52e6e93aced15189494ab91269ab64a495a62aaa52e6295c457e17331262c115ed11a31166af42bd534fd3747449ae64955f2928256af5821e4b507122692b98af23d7ac1334dd98a725054d52d374d5290bd639666097f311275fd643e9554a98ac313157b35b215f274d44c55e47af493c75a263d7f21d77296a4af73759d5b58d5f55d530b1aa5ae5253d98cae22db)) (br 109 (k 8 16 0x2c34130ca4a7e55e6f312929c8af49c4c55ecd24ec34c8b4b225a8a349544cdd057ad108d5e963565866e9a215ed12968a15268af5af010a2d2485549310afabaa4cc545a08832ad225aaa57a6e8c5374a294556527b28ad25682a9986af07ba4949a0ae6b2aa6771ae83a6e93a4c5056554ce2131c4abd124a95abd608a0a97270bfa093e61cc5b3290cf2fe665ea5226ec13744fa669babcbda9699a6e622f6ada973109b94ca35787b4b89747cccb2a9a9c8a6abca32cec666e632b6696b5ec304cd3491a3dacb2b19b3556d2914d57ccf6097e3277769d5f5e98b336b895d8cd75155926a25cc7a5cc52961c4414b94a8b492b55554d374cd1129299cc58252452d6ba4cdca4a973522257ce49ba735317aaaa629cccc15f6352d5ba4c9da31d) (br 142 (k 7 12 0x62aad29266292adaa298a3f6b55b44c1066cdd33889825254b335a35317a5c98a94898b346bd2ca4c9da226294d255360b0c2aabd3162214b4cd72bd98a5254d226084e686525399b9114e667672929cd2da2cf) (br 136 (k 8 20 0x515594c4a08afb5cbf2251a4faac4fab2558d15568a66d4c55e9e6b99a26acdd3d6329ec8d5c95d4e922a7495f8525519ad3d63a58a5d8e86a296152682ac95318e6bcd67a3353d52d5335d45566725ac59d5d2b182cb94e5ecb34aeaf4b09d30563a5e3c31cc1a5ac6ab89e97f715ae57779892b2fca9ad611e5fcad8f27eeed3b0e8709fbbb2e972a6c78f8bf18e53d2e52c305059a32972609bb314f5394a4989931eeee6ecce9235cc3297316885fa7a68a9731172699bb334a6ba15298abca530cd72e4255525cb3466b766acf) (k 5 11 0xbbabe9a9659fd645c9af67172872fc5f987532ca3747e304935955333d2d37)))))
(br 128
(br 136 (br 100 (k 7 14 0x9eb4c9eded5150ca2a9e336869b966a59376387fd2d752fe9257c3b90e63d2c2cd53376dcc4619ae35d455458e4c53a31d52518b94c4c35d9a7352a6a694535e7a988d331d539b9315155da5953a1c9452cc398a9e439726988d2a54334d9b2b0b935db655aa6524bbd4cdb345ff33) (br 103 (k 6 10 0x92a5a95152ad28650e2e92a5a18f4334e56cd22e958ad254c360a6ab907b6093ebd0bd579a666b74514d79aa5a9598ed1) (k 8 17 0x669365297219a4aa7b37495356b93f1719b5319a5998292a5a4953922f314b53625c7f27cbf35d632965c9b24c9836d65ca597f895485e8da4c69257b34a4d6495d2e8624a96b06a223c7b35c5e9726cd2c2bdb33d2fe6ac31363195246b065047baf8d94faa6364a1952cd2bc53ab2c161aac4cd2527aa797ea5a67535e8c11a6cda48dd335451a7414f466ce466c962e17a30cd32f67a30e962f4d3b38955fb666a4f45d9a73519aa5ccda2ff05ecd66e96a562a55f0ab4b97e9d15268ab4bd6089b6385f9825ecc45f9a26097aff30caca55b215eafaa2c12f4c313598b1dba1e4d92e4b1a629694b54d332ad17b694959499db74acbaa4aba6ea9a2e9b0c7549374cd174ddec23c7b99aaea9a2e95d7d9adb))) (br 154 (k 6 11 0x13ec93fc186ff0af34cbd7fb468614a50a5a294bd2d686ff55db236592ad36c16a52986d91b2b97f8c76d99e33cdb6e94739) (br 160 (k 6 13 0x45d8655b34d9324bd0d95e88f15ad96488b91a64b35ff251925c97a68a64a4acab0aaea69a224ac92e5fea30a330d9b39117669a2cf055d9a6cc5d4b92a72db) (br 109 (k 6 16 0x92d6457d519f959a4a8a9e8214d9b2ae33f5653d5164a95a6f1754cacd84232b3a5b3f4cc99cdd825b55f3355a494d95853d56d495152b4de2f4d2a6ac8528eac1274ad2e4813369b39) (k 8 17 0x90b04a52048d494ad092d6583711825696a6c9a2304ddac852b06e2ff0ad14ac17f917484c366d348babea998668898a564c430c8d6b6b321a183664e90d0d3f4dd2a55e7b1754d820c73449f8bd0d4627aac946cd1826cafa19b4355d534ad514c6b31792899a5a90bfd2530c2433f50d37495594cd4b7fb04a30a76088cb05fe51b369abd061c5d33ac9314cd45afaa6b28a1d6450f1214e4a9535761aef1754d822a3175947b24c257895649f8bacb4351959594851514f553263595e9b218759ab89fd5ee317928434b36095b3315aa2c844dd7aabc94619722b54f5166e50d45908bd55cd992c5e9ac9182304ad45cb93454a2624f52b4de2ec1183255e8a1c5c42ab22b2bd55e2f25648d335c4853d2fe2ec122e56b369acf)))))
(br 108
(br 127 (br 136 (k 8 18 0x5e9753056b24294d8e2e28247ad685aac9b2a49e2aebfded8b58d1626a3787b1bd164d4feab2fece19c7b23d6b4fd3ca0a1669a6294a735b0d353e7a9ca6b531866995e334559866995e3fb589aa545ec84a9ab73d186cd2aaa6a8245d53a7dac36d3d1a721aa935a690ba7e9c5794f7f3385fe9ea6861e4ea73542c9eb4ca65b4d5cd4578fe2aca54b9ae61d8c6d97b2d121bdd3d31abcdc2433750535bf8989533759ed626a98abd75306ae4d52914a4fabe7721d1e53d2c688bda99376d8d765e6b3307722cbd27e6a17e3149934d4d2fd3e5ecd6ce09f5791669cd53168937566a62fccd4c4abcf53927266cde2f43) (k 8 18 0x594c909f66d0b988d799a4f5913e549a264d04566c2565422f4c9132c48d26497a69cf5274a42e54b4f9b65ecd64236c9557521a0d344f8d32ed4a485315059229c29a8699abc8b9171dc97ab8a6a1cfd871a28b13e439925fb4d3217f29262a0b245f9a261935669ba9933855ca4c90b53753e3261699388a52666eb2430eea25c5b9f91669a64f6324a50d14a94a6ea650a0a790a6698a8269b24a52ae43866cfc672bd4e4fd6b54e2ec39a69947ce411a8ca5642869a207790b14ad27e9ca4e9897f0d345562c256a9b291334de9a8d16a55a65b6254154914ac348d0d2ad375921563b917478952b55edb15ad1529314dc436928c8accfd2790d345a94a3cb5ca72b298d0d7ac1)) (br 109 (k 8 20 0x26aad0f660d5a5ec4426c712358e338fe8b97ec141c9488ba969bd8c7b5de8252d294dc294bd2351e63c5d824d48d0992a52d4bb16229c827ed647abe1296291a5c97a8727d419bd8d1f83b0c2cb259b925a0a2eaba6a2f69b2f55f1fc95c2c4de829ecd45c98e649824dd7a8d889119c860ab42955d2f4ad9fca60f310af45c8f505319c8972bc8f92811a3c9c6aebf89b25c991f8a6535314e53d5055956d5347cce2eabc4d89524c9b57ab47b14bab84dabcc3bbb0e8ba3c2349923d5e96a62c78889e91f631e52d83b3490a8215e5fe4c7b26f7f0ce3dd05176090b4d6ae52d3745c2e95a299175dd37338f7419296360d3757cc756e0f27) (br 133 (k 8 18 0x5f87b5c91a53d8a3153142c445985c96ad7245163f97e9485ca2cb53151aad23c5c9225797ec113115f6313659a162235d3149d1e2569ba534f58c5f926b94c52756898c849560af498a4e494c76689719a4696a60abc9126d5699262ac856903431ec88a9a92af5729f0ad458fe429325791e60893d2d673357aa5092a554b6b860a22d790850d4f52d5a54942d75f8bf26cb331d9a2969bc964ec90fa66ab298963242a491eaf4b495a4e9b99c52ec685928a50bf95a6a90a64ba95933ac6858886ba9e253494fd4153d3950d25acb069527f4b07d1752a469ba5ec8582c3) (br 139 (k 8 14 0x13149d4d55c669634c5414b64e4853d2fccd549a662c942d5ae52b0428654b34a0c9cd71c485928a091ad729490a8298b355a35ca560b2429cbf2adae5d563668bf564ac95653952d72949e97f3126a46952cd5ec442874f9f8ceacb0e2a6622aea1d8c4c6873f28662dd52d242baa7a6699c18e8658d2d939527b052d0cfe14b634f52d93a3e4a1414de42cfb2219f06acd8c4de6a19d8b751634dd436666a7926a62cb6222424a9439ec9c9e8d1a19fca1a341fd272352a3cd7d82c3) (k 8 14 0xc7346625cc44282c48f64c53ebd88aac17e50d5f5795652d3d633245eb3623530a0a6e93c8432a1a6ea635983a965f8dd928dd9c979584b94c490aba4dd5952c94a5b6d626a631eee9b0b6334ce57a5aa915935d4f58e42564c735d839594f566a7430a935e42669a258d322eb4f1539ea96a1d8d0ac588b0c07b27d895eaac2e49baaca53357b53888b1a5a1baaf0cd33952a1d8d314c8a7a3edd18e6bcf5314785519c7942c458735)))))
(br 110
(br 136 (br 93 (k 6 11 0x5cb243263a4d95e5ca2e9f0d15794352d3d11a3f973594c51d428a1a160e2e29b1fc8d47929344bd45d82c3) (br 105 (k 5 9 0xb309f42e3a4f4a37f95324c895792128d72bd3348ea426692133572cf) (br 102 (k 7 15 0x43ae2cbb128ba6c8398f5f03791a9957946639662a6af31d73353144c8ad2cca74d8692348145c999a8638fead29cafa198ac31465c94f0b22e689662e4c326aafabdb6ff0a726ca34a90b3fd6623cff6d8a9a9e9d63b242555a5385d145422b46728549408b364863a2f4352d495c975274a72bc6d9e532cf) (k 8 14 0x1438ba6e37b0d0723a22eb32e586970b345d865e9fea70a9d3d1d4c44aab23150e9ebfd7a2f4af95f63c9fa1a671d1336897a59bfc4d824d3e8ed2e6b31678bd13e7f13e4a53559a3421522c5618b90e3511519baaea9a669b19e98a3a448695ccd443acf5f6dabc4d899acedb2f5fe5c8c136d5ea31824697a26e96c2ca5a3e99b3ca5a3ea9a66db8e8db5789ad2d5350d1f2162be87595dd860af6197a67ae260d2c50d7147d4b43cf44dd3652d3d4ae169ab6c4d5b660a8e62262bd45c2bd2d9a89ba88a598e86484872554346b0e9ec7)))) (br 131 (k 6 12 0x19b21324d1043ae3213458629721264524b99aafa4d56ad13259e324c16d959524b9324991b6c13457b1d2a618a93c84d1126c96191d2a5274fdb64cd9f29) (k 8 18 0x3348eb1233e6a859532111d9097ab2b44638c78e9fec91218ed445c929224a13a88fae430dfe6db463a11d67b444749f30d5e69972acbfc15e8bb466adb4a4a94c8d136ca94787fab42854947e3a38a2e94b1c9d1fe94aa4bb64ce407326d92c7336167f84ce3adb3fe72a30a4c844dce63a0ea8bc75b63449955e1611d595b7310db8ece5fe097619720fe991d527474c35791edb1871724223db70b0a31ec9b8f651a5c8f5fd6b6dbfe52153174a4ff216142a72ecc78b9ff430a72cc9561a166d88bcc5394ddff57648c314e13646c85864c58f1736cab98f0b051a2f57989a2ff4a57ac11172bc4c6b2b8c857a2f5395c8b2b1ccd10a214c1a49263057b1764822f5960cc45194e2e34966b25fe12e6395edb2629ba1c2be62a2d2c5c95e7fa8e5325)))
(br 104
(br 136 (br 93 (k 7 13 0xa991d7f89b4c5173fd3ebd13e8e8c662829cdd337faac968f24e97a17a3f98b7510e63a744b8fe54abd325d4cd8389d2bd5a136d72bca96088b8fea195e96cd49b47b0c11ec32e4ff4e8c33fe3a30cff6297ac9) (br 105 (k 5 10 0x31c4dd7a52a2e98a7c59e6e66aa70b26e9ca52139c9cdd3323cb3d0e7a4dd5b9099aff) (br 99 (k 6 10 0x6bc2d1709d252af4b66a4853d254a5106cd5488ba752d4d93152ccd85b0c8fa66a58d650e429e89ed0d5f52d1f4ce3a61a62cf) (br 102 (k 8 15 0xee51abc838a9519414755621c8f254548fe60a5cd2314c11f4558d2a92e89b23c34a3aab3a89b15f0b3150235c973db6c0e25061654abc8325c8f26cab6da6426647a1d5f5791d216a78f647cd49ac5c8ed0c6bccd5623a3da16ab4cbfc182ab266a9abcb37fa94a7aa68f98aa19352cc3d932a926cc54b8fe13260a5c6f7f9351fcc550c42d3260a872b1324bb6cb3578558c623cd47f0be9b47b0c1e459264b935e6a3186bd24af164b94da16bd) (br 84 (k 6 11 0xcf4eb0cab294c5186ad09ea5a6928a6ba634142d9e28acf4f8954855627441ab4a52558630c4c93e61ab48528a988a647a75b6af) (br 81 (k 4 8 0x4ab6c4c93ac129414f9baaf0b216db57af4c9) (k 8 20 0x33c6735d366dab426d42bd136a519e8b23c3fc8b6291e5e94aab2cc2d6cda169f2849b1835ae6a27c8ba187938a16286159dc9f4da559e42c8511c6b9c47f0fa42a6db60c33526d0b2e50723d5650c21d079aa16956193d112164b9264aa52459224c227cc34288f23cd455cd79ad7c4192a1e5324f9570b242a5a7a4d50b6da6d7a19e7fd9ca1d2ca4cf54a19e7fd9c5e9874b23a5697b214f58aaf19e6191e26acf54cdb5694a4d8ab2958a19e6dab4a514ac560a5c2acbd2253652972839865986b36cc54b91e0891fe6e418be4a9722641e0e8b32f4b91c8b923cd43c9736d156678b923d576dada7157c1dd5733806a191f0b112c526d5e9d))))))) (k 4 7 0x25b29505571fe64a533919267adaadd0d07))
(k 6 11 0x9950d332e32da097a4cd3964939494c549e42133392725ea5a93b0632ff2cab88529325ec953d4c543a0a720a19a692506ae5ec949895734d434e682c114349539a0a8c50ab59317)))))))
  · exact (br 103
(br 102
(br 88
(br 82 (k 5 11 0xb21aa448b284c52cc1cd8a8c8aa8f11e7110e509064f91ead18a8c89264a92a3) (br 98 (k 6 12 0x6f8fa9120c5251948a3c992842451947a2c1cc6f8c27b1f5224791638acc53d6349d16ab1322665687a8c49d16af) (br 178 (k 6 13 0x23c4893a518811a479479164cc9c23cca150c64515e44c8f18e4e7508b23cc735181125693a89d23e4a329c45683da9655a7c8b244ea58d594753144c45928a70793da7ccad3) (br 58 (k 7 14 0x1b549434d31c4408da86c2c47c9c4394e60479458a1b4c714c94655d2128d1f3513d2c90236a1a116b95a4698e2b4a64c9227194366bc51194f4b24095743ca34b439da66a86a43b52628390236a924b44795e3521e9d13c96a0e6ba529234e1a4084eed6c0a2686b4c4093a479544591e639ae5438a329391e22ca323c999ae1491) (k 8 18 0x55d3343c2c8428cd755148443cc99a95a4852d205314d559524ba274712047d2b69a2446d2b63b2517264a928c9352b45d4764a151323e9164091e4646995f69127879461f4c92b6d399256b1993512332d4866a4850d0b6ab9469093187cd76a2b56343cc90b21eb5256ac68799335d29142287b37c8f318b95a499435496990d4f6168c87d624912e69d11ead2064a2e4c942c4cc643e922b995a40c942b950da40864a328b1e464a32872048f9a954a092b324adb4a1e96a421c48f264ad2ba9111e488164a07945cd48f2ae14ae899a32879f43b2ae8799c8ca1f179a8509724e90247cd4ab75102166ad28d220d3271c5194794d525954353a65)))))
(br 92 (br 137 (k 5 9 0xd641d062390751ebe51d4fa5a7c4c922ab28e8ba4cbf) (br 60 (k 6 15 0x2744d13e4595e4e92249a0e569d4b98e285914135511753e5692650954652aea8a96a7a9295a862be0e3395a38c5429cf6545be568939a93355e2a3889f24c7122d941d4694e94285) (br 181 (k 7 14 0x242c55d49ea928da6698a5687c5495a7b6509143f3218b5ac2ae290cb41d6eaa88d3546cb5d2a2a7822d8d774253b69c96d3f2a169516344cb14ba55d3341d17b2c944c862efd892bb7759499d048795d0b13a31c08458936d18eabd3c85d8c4e8e38113a31cc925909574853b4cdbb0dea335) (k 8 17 0x2931507f5ec7134c45b2d742480290cd49a8a0a1f254b5154d4fa27c9328ea1aa377166539ccaf49f3622a62a64a127c69a44924d6322931521575594b8a432d04ea127f57c3eb4c71b2aeb5d0313e89d24a43354649a5d49d0e36531440c553512d34d223710e5c1f53e5587d49917508c724d4e1427d13a8db7ca7489510d33d4c5d570462a4a3adc4999141a67a929b462a4b210ad0b47511485b2aea1164b5d0fa56cd44590e50a07862636533ec6c94c5454a8cd5210712145d1a48111475b28c94752b929771cd8a1a4818a9519af0fb259455495154d4aea6a51114489746915a81d698c4888b21c9340a0e3882ec94c54d53253d0751d5a282af9a7151a685a2b651320d4554ecd424e6aaca5ac52688b24c124719aae218a42349929d2444f956812b44229c870f69d1c4930f6389922ea44a7a8ead204c781)))) (br 100 (k 8 16 0x50c7f1173fa7d0b49c8c9351fc9da6319b588b9fd0b4646e1069f1b4772688ba174f12cc612a4598c489424d93836c9c4ecd51989aac5092744d2a32e89c9d0b1fc9f2555aa30ad255565193ea510b545196f86726690a74a13d9194c893063a1a63355444ca6a9294a4ac9c4ac2d5aa70ee4fa9eafaae50d0b879198b87918c8b93afc84a4a4c8359fd0b4f887254852272742d461424ccd4910c7271224ac2d19538a752b1c5452728c8ea2a9ad0d314944a9430d3891749c528f36d08b1e52da1a4e6913cfe4c4ab94f4f2632743e1629632b3) (br 80 (k 7 12 0x6312f27d352e88b4c8d20946143d4aaf12a2aa6a8a94aab14a4549509f9e8c2a53c8429e4a5b48a5176920e315294d245612b31323ca922c9022e93e2925d4762a10279504999a8a542ab44883da5f4713258d169f474a1a5f2b5594622c42c255ec5) (br 132 (k 4 7 0x929fd3115b2715a5fb4c5f98f0b1495594ac5) (k 8 20 0x3144fabaa51746f90a3dad6318d349d0b3154a18c7214ab32fc3fd24ba590ea1cda42cc9d62a4a2e94b1922ea7a4e4a91607fb0afa6d36ca50fe9556919093a9cf6488a7398ee4a90f0b1fca32958e06e4e9fd1949c4a95b132955e0b624a6620cfe27d134eaad1b1164e95749d135fa8c4750b4588a2c92a63a958a990d342d1959869a16b3528428a5471ad5627c952958a5f8b498c7f0dad342d5a15a57af62be4e7f15b0b34d19095164c75288ea6693dcd471ad56c54c9a42951b274ad34a321168992aab294db1b4c712b43d2a3babc114daad4c9c44aa2a5297e56886c2d1913ebf2944a94eaf0c736c6d1c5694ce6a36c718a92a52ab532790d342d66494726389d2958a568b327425566ab10aa511530ab4d2294f207f228833a92aad0715f8fe45a94a309556aacc708342d5652b153281))))))
(br 105
(br 132 (k 7 15 0x9ca9a63c4cbf4853b0d531642a59219ea9249d2189a63470509665694e6795a4f6723689a4f5f24f5712b46d5e25d725584855e43cad31a38b32ad21494c5abb7c27d3951e7a9393b59d6349e271709eabc8796a269ca4aaba4e63a2f07) (br 138 (k 5 8 0x43cdf0ab9793959656a594318f2f25e63c5e62b912f5ccec539bea092f83a1f1d) (br 144 (k 6 11 0x53895a76a1ab7254895f2724a22cdf29c79276b229d259dae493a4a6f9278bc4c1734749e8251d2f4edbf1d) (br 150 (k 7 16 0xfa850bd98e590b3850421c8635d2f50ab94640c585155811257269172248d24ead28ca045ca244298424b2f4f5135c9b42e456c4d1d36ac4355855947da092731d07928a12b50723d4e49d1617f3b46d2751e2e91) (br 156 (k 8 15 0xdf5ad1713b49eae8798e3d0ad0ea9952aaa9a9571fd0f6ad744761e3fad263dd43fa4eab887638af87a7486a6a6aaea4d50d4e9242c4f24490f1fd7b26a9d5c95449d624493257a2698a3a6105f97aa54ca7624e9929d5e898a78e852a6512264a198e24a1f1729c8b2273d4757285095cbd4127d4a58893c4d2b525aa4bd274ad4341d31226a1a0e98d7549aa8bd11952aaa589ab5db694917e9797989ac6ac8a52c6635db2842b4aaaaf458931b2d745fd269a15daa98b3144e7a2148ca2683a92df10aa75063a91) (k 8 18 0x21c89972bf13c354a548a1eb124a4f5551bec535525c6892aaa592f44971b491291923b2b1bc8b49ca70ad5eae2a4c974a24e9da9493c955524e9db56ba1228798f274ec48af65058f134e93d24abd2041963a9dd249aa1a9d2482252327132c4a3313474c3510b3d44a8cbe4e23351899253563a6d2caaa88b6a84c88b5d173351d555294d510d93a639926aaa94a3a9ab814e9e44ae3a89a762fd1393951184691c45c9e489204a14ea14509724aca4a0f4727d0fa8dd45063aa691350e4b69))))))
(br 111
(br 140 (k 6 14 0x1130b9a3c7456562409124a9329893d4e6262bca75c9e498d75511724d4c59892d5745c95f0745e269d095a8f1d257134eea2b496508b8eb167291) (br 133 (k 6 11 0x12d2769aa369294950492cec8da4b4f8a9354f64243e5ab90ab43e2a96cc463aeeb394f46e2a90a5a87c7431d725194e5582e4c595a9e90cf54b506af09) (k 8 16 0x109454a3ced1d29e4ae76264b18ea133d56d0714a42aea8eacb13091215725293a40ad25891264a132523b0d08731c9795a0e25c9d92895a7ca32ccab8e8b3274854754a12e559672b41d17848b3a0e97ae51720ec789a627f064a4473224998e8368e64b9510e68ad8d0948a7c8a90a992744f9324ea2d7224a98a4490c24811094885d4c93ab959883c84a344ca39338392e9108322d3e349773aa8441c8b4f8d25eae55e2bc8b46c556725514645e344ab1b81227691469d4b45191789c254a17a4093d494aa1293d5b5651ead25b54d4f50f90a452d0a39692d486266d58b145c8b918e4be728bc4d1d20e63972959075252b9ccecf2276b9146b1abc25cc75c9465895f134e8af2769289789ae6424762a106b93249944caf17257c54615a66335)))
(br 99
(br 132 (k 6 13 0x11b12b4ce9e9dd446351d170635ed3ba3aa2ba8ca2ceca4ad3b5292144cdb92c9c4b94a519272770746d5e4846f59b1495a630b) (br 138 (k 6 10 0xd126453a162752d5b4a742e62912664c94e8b92f41e764bd5745e628e83f8e29aa1e9eb90711fcc52ca923492529d726895f3447f4d532af) (br 144 (k 6 10 0x8ea6aa0a4aad2cc53a162747993a449398b1330e55535a08db9994e929a2af0b33d89f0f55a38897284a74288513e859d4694e922b9) (br 150 (k 6 12 0x428a33ca948eacaa0a4a689668711d574dea094e49d1968abc99a2e215a25389a94a838ce42a9d17344f22e32545d313453ab904ee9f1d5047b42cde18d1942d4e91) (br 78 (k 8 17 0x1c4f2b944c5ca1ca093eaf0eacaaaa528af294de27d4e9115e43984a195d2b35593a32628a549e6b390b9495312953ba1a6a8c98a85ec421e5e4f8b93da161ec6f488246baaac9c7129495464c5173359ce948c98a24ca32ce5649cb624ab9244871a5b621cf685e6446572898b99291352aaa29d2230857ebb6522755464c59ce349c8d229d3e21cf685e043493e26441344795c84ca4a68ae4a389862cbc6927d4a43a177524a52a264389f114a157925294439669929d7351) (k 8 14 0x1d48e8d29509f388c6a515e4ccd145cfe1c86f45cc6344e22e4af62a144a94aae83fa94713150a611721fc2b0e4631c50a629b4629632bc8bc6c611e9174cca742919314da494a70de928a54c90b53a149292a629b462a4a5690b538c255a88c5534850bd9298a4a861494a7428c91e4b92ad473222f1b18aaf0c2aaad6a094e92d471a58c4c8c23d1b58d24a5e92a314da2971a29c612ad470255462b0ab2aaa5651392d46d223657c9d1915a3da16214394c897aab13494c24650b53d46ba91))))))
(br 139
(k 0 0 0x0)
(br 78
(br 87 (k 8 18 0x2e4999a871a1935294d58c891284b962898cd5193144e46535314ef4726a52e8e46506c3a1c287211b57d389219aa3262a5ca714728e63a18659b655d0cfe0ee4bb558a314d58cd9ca187fb3b0e4b5096359f18a8cdec8ca4533a39333b92f5f2a262a869a98752d31a38a5996b39fd0e53cbc20cab9595a21238b44b31724c9126d099a8b32848971a0b195ac78d248355469790e6de34fe1bcab20c5398cb336c95488db5d4991624ca8c010f26a8948c924419567f0de3e932910b12269e226825c8d52b5a32d2b2899b709bd84b32ca392eab4ecdb426661aa92a6b410cba08ab6aa5f5590c9ca386893284d2c518c7af25b362333b418b137851d2c8ca0d961a29513ea32c5570704392e53cae6250c1b938b114a31c9d9649db70f) (k 7 14 0x464c551c43d2d85a9c568c922499316aa10255194c5268d53c91f2718a3e955325390f23e8bf2b93abe1cc4c58a7daba8e838aba8eb3154c9102bf53c2493a326282a3191c68e4e64e0eb394960eb1314bf3e8e7130e22a8fe62a0ea503c9256891e8587245c9c8ca4f13588914250b5394a87))
(br 75 (k 8 15 0x12710237a4a4c94e9118b092123f98aa51565f94e7d0da4f9a21e52124562872123e94a43d5c3149929d228490e3ed1c49d314894a43c3c4a95a6a8bbd0d87212a5d1ce21aaa12442eae448ac58a14f588ad5cc84449732d4566a2452d8c933256b8ac6a3d0c4897258b1496c66ce21a92915a19c448962c54d519af858cb42650b7b0995a5b11867242aa279226ac9b7091b63190665a369128665a77330ab1cc8ba18a665c864e26692c7431a3262a6b31196a1c9e1eaf) (br 72 (br 87 (k 8 18 0x20ea0a4b1d187379574f4c41bd4b20d0e50e8e3b8b4c74a1c85258387d156999791d4c61e7121ea3aee50d0f4bece2b8ef5f25e2268d9bd0f438ee4bc56ccc35d0e0e7f1395a6823e91618c4753932556ca99889ce549a69599292f594aad04b1354504b15290ab2aaa6ace6ba35436e9e6f494b2a4a7d16641a9c65a2e5a56436c4cdb8486aa4a6365c50d4dc7a8e97d54aa9e492c4e43270659bc8ba792751d31999074c52792833a363baef472963793390c1d2784b144a8555298a929271323ea4b134c6ba14e43966a318a4fb2e5b19) (k 8 18 0x17a851926517ad512b5ea12539566497e5883ea1279295aa1ecb13562698a4a5524e26509529512b6ca4864a8a9c4429aa3c845a248e9e5392a92f36e5a8d925595154c4a538d0c98a2644d251acc1dcd1b4c64eafa5e49e1e4250f49eae1f48b26509a38999bc7d4949922d0983b1442433b3eb7d9e9e53d4eaba1e14184cac92a3639ceca7a772f4b4506133193c2c99a4a9e93d89a76494a796925b48a8c9d31ae8a53167319)) (br 69 (k 7 14 0xbd5094e6493224ea11c53158a1d0904cb161242a946a97214683c9d1932c990da3f92a689aa631c4f22e450972631c4c542855a1f4322444cd47f31458c9c2ae4e49ce23fb44509065590ab99088dd3c7729ca7a67078a8a741d4749c2ba4e5cb1612af) (br 66 (k 7 14 0x20e2b94e3ec243ea8f13109508ad64932538995ea1c3fa1696a9427c776294e5289c82498d333c9126f1127d12741e3a51c7f41d3f0929d4224c8929d720a3cad1b36e9e4b6629dd0c878d29691b978756a92b36ecb276894341c29d2b2ae72424732745532af) (br 63 (k 7 13 0x22a7d0b33ec24689421e902368791f4a1264264f290c9c8aa5a93cc5135e96687212a506f43d0e3453353c83938ee838a146434533509e48941cb9968448d34124f3315687ab22ae4ed12e642264c5023cad1b32e9e4ad1b37a1e871dc2ae9e5cc1e2a2268714a5c933271dc93c1e12af) (br 60 (k 7 20 0x12d2ccbf4549c868b54650812254e588fa555a2550c92c4aa328ea3993834439545631d224998ca1613553c9cd1908e2324998aa1c1d50eaaa6a4d62b3124e8c8e249c712fcfa90c4c648fa5fc244ca1684a942950e4f92629450d4687a0e998ef151a32142421e2a84d7ce20b151ad25ca2a879f483ccc5c90687a9c999a86aa846a8ea5e95aa32943894a890c638912950479ca664e2544fac4b926632af) (k 7 15 0x42d423890244a1c568a198b391a4895084a907391a562af0ad0d158a24c944c994389cac495284c53e84a98c7112b1910e518c5448872542f8c8552d31d5246990ac4ad24e3e92a20c7d3198a38a84338874f956508fab92655e6d10e25421e1e946871f46da1a6a62a84474da99578c55cc5429499284ad38872224a1368bf2a8b32acbf55cc98598a51c57c39439072718c27c611dd1250b155f09)))))))))))))
(br 109
(br 139
(k 8 17 0x790994d9434964e26d2723626ad15abf136a733246c9a98a9d9c8a709b1feaa99acb393c82ba833948939c09274944ea37353164220e9b14ca129e5a4ee2ab907f2bf4f5c97f0918a2868ca447d9387f2fcc721e263144698a93a74638faa124ea78484eafd0f2c421cab5f8cead10e3fb1ca103f97a323f8854657ea75caec53e6a439768c813caba789b4651f13424b983884a2655c9120c48ab5361fd3c569354655f89a6284a3c2ae9eaf97c2c4a14d8fa439770f4b91323c7318b0911a62a329124c9525c991164e92243d268c932b91722362648ab448ac57e21e9b24c9d097c4906a0a5e2451e49cde49e1ea12fc4d92289972ad24e8caf58ec1065cbc5f0c955ae69bd3c7f5384eaec9b11924576a7136ad32d1e192a72848f3145c942bb10e5391e4dab58e0994da32b12b4c72ec589767726e871fe1ecd)
(br 131
(br 99 (k 7 15 0x14c992eca71329284c8d50d53a6c2b45090256a9d222468292c75131369293e519cc50c4890b0d23d4e5190229d4215b2f46527284a34ca4a6288691e50a9c815db348c98a9aa2a22a9ad0ca15384cb164ab918770e7626d3b53e5a92a422bf4f1be4e2ee2709) (br 96 (k 7 14 0x4251312251c9c50565545839389b32cbb27d3cc1a9657cbf6f29e3f1af31eab939279ba7614727af9bc1564e8c91a53d254d9261494ec9c95244ad2e51d5dc3c21c7d2ac92a6e3a524591e51928c9b2659a4649326e261068ea72ab274a32ee128f127c19435c537c7abe9d8c61d4992ac489475f09155aecad2f95fbf9571f89b42493a1226d35496774f5fcde4251d44d1e14650a1c9924493a6e1e97) (k 8 18 0x21cd1464b126d7a21c9f6499662c7424b4f4753b4393eb909c94196af4ad2e4cb43c9c2734f27d72629970913e53a7693868a54ad2250e14f2d26a22a4a27daa62c84855c853ae62a4b5214944fabf3b14f2784aec315554f94e0794663abd2b55d29d094790921e55a129f11630a1c3f93e47a9d76910c9244d15694e6296215a8724496a4a90a262fea19fe4f095da5c27d72559965898a4784f90eb92430907d43a5f275da7432cab2ecbe32cde2ee1e50ca12764cac44c94284b14a32d689aac9291684aecad4f8285729f13e68a8ccb17251b144faecfe23ab1ac450922bb2b51e07f235924889f1ec8550aeccb135465273e96545535a1942b90aab9ac49393647ab54ecd)))
(br 135
(k 8 16 0x4cc97a67254dc31e5a2f25c933379aa92998c711ec5aaaaf92d3d191154b58a3fa168c8608ea971fc4cb1c9f4d8e62fcbb3e94b53d1918e5ea6d0e2168cb049f25e52e4a9ba9e99b1d7225e68db41a56d6095d8acd51957cc4c194262aaa859354c8971cc7d2fcaf999a21768731cbf14632aaa5eabe4a53d815554d15ec6a749118aaaa5f392aaa6cb6622b2a4c952d536332712d4e69e53666978c74ccd19e899a4e96b463221cb92be4b1d162499154c92f29a1e5333724a1e533574f8bb0d151ad6af43843a9f6714656976a7d5d1e324af2e44dcce3c95e991724cc958ecd)
(br 147 (br 95 (k 7 15 0x2663fa4339095156aa911631d242b4922ad0c91c53a5395e40922274a75c98a58848aac972bcb12e5aa244b156aec2455a5395e29d7284842abc20d3ab9245094cb1c4e50e84a66488874cc915697218e48a428d27263922875783ec4caf24562184aba2c43a74424aa46916915595532532c1) (br 99 (k 7 12 0x488e6a3282aea12870de99a5a2f4c92b4bb92a3286d7c538a72ecde239064babe7f0831fd0e1387b50d1b37b4e28f062ff8354e6e4b5594950dafd3c1bd7a29c9b4ca76137252eebf2f13229cc6358e629f555fd63245399b9392b6beaf) (br 75 (k 6 12 0xa7aecb132c2d2a7d0c5899c2c5231b5d85475edfe9dcf09948a4253e674310926456ccc9133dfcbfa42568fd1b6093919d1d2b4910d73348596af) (k 8 17 0x4bc3789f4f2147f06fb7953a7a5e56aec5d8fe8b0855da442455a5da74465765897a54d8342ca1e1c4f2a6d9b1e83272aacde9e66cb93f841cec992f65ea304c90e7910f8112251a43556093947513588912aac16a851b04b16894d4ecb1354bd21d762ecad2659a2ed1d08ed0d13cddfc2f56fbface50d6fc7a7697d57861e53946448a4255547891634899a5dd74344bb554d5a1a4aad0ee439ac53d2f9c955b186b8e8872f45ca34995255a50d764716f69d7f4bc11cc6673794e5182c48533a1afe2f499979961fc39254b57f2435512156d8c96a4415ca721e8633a6253e36bb17fa6a5aa7ce66e26ea4a3339132589725e90e9123697aec9294648a66adaf96d2f4da909c4aba988cf3916948673632260ce519bc8b266aa19c87b1a4405c5717c274c6863387797aec49519da94346525c4c7556af)))) (br 99 (br 132 (k 0 0 0x0) (br 167 (k 7 17 0x26c4d49b90a5a8da845552d59525a89649aa5b310dec50c54d489324c13794e4d5434c95531499143315724d95e8ec94c9ac69db0f13524b1a7737a893557c5fb0e554c592a929bd475613e448f6609926f29c62a86992be9d93351d084cd455758d5d4e45ca4b2d9e85cafd2d18aa1e1d5f52c89dce665c437d7c50c935659a60a66cb2f) (k 8 17 0x272c1cc5132e2aae3c49499c793b53a7dbf09fbc8519969f92e7c538af92a677f0b99d98a63ccb46d3998a26bf0455c99a648aaa6caf5384da9cc65651d44e66a093329d7a07923d6b314b9b1b34af136628b4d8e869ccc4a08ca5e92262c4d3229c31972bb8b69b8b92457f4326c26d4f6d17a92b14a8cce772f1435256d6694326e7626d338e941575a35ce628984da32455337922aaad0498a27339bdbc505335797e1365797a9da9c9dd04a8a169997d9c9284ca6d334965e264c52bd9a2762ab2f466b2992b2535cd7c14c4da7629a9d3e4ccbfaf9372c6cd5dd6d26e92cec62cc4a8adac4c4e5f57))) (k 7 12 0x2acad099cde26bb21c53935465434c66e0fa999564ccdd82b9475091314b51948955235439093150e664c4266ab4d91da1abf6708a4e85ed0c5ecd55123a48e5e961fd355f85da965fd0c2ad470ea71724ca724b5154e6d226b4f908a727b4f4889da63553453951cde5eaf))))))
(br 106
(br 87
(br 79 (k 7 12 0x6f9e41393eaf4cb3cc8465a74a390e838799b8c522e924ce72315be1974f3161e91122a4a2a3c966a1048cbd0e4b94b4b48cb7e8e4944f53590a7296a2adf9b85da2662937488f3214b49d95715838afc95332e2a3abea5a574f26692c761eb9090a4513629a6599474ecab21ccb226b91e60f09) (br 85 (k 8 17 0xaa93d8ea6b430a1c75554387f4b226a7ccd8304dcb69e898c58ea3244e669aa7b470c1275153ea1268cecb78566868cdec9694248b2c4e90e90cae8e51d7fcd82e4beb1a3347c7896d1f0623c2b64c84b2c51d0ea3af9414950924251b45339dc9c28cbbafa7621c3f1a28ca67472aaa3d4e0f372425892128cb1274da465164a846ae4c14e5195e9a2df2424eb064ce761225dd7d3b9b8874cd376fafc609be688852449d1a69ac8515348cfa8f4f0c189a569bd053337cd19c92534692454631dc6d12290946df4cd25345732f) (br 73 (k 6 12 0x13b27615548cedbf37242849a251923471a20b18d95b4f15b3b44e6e15a2a8d7434d4d31fd0e53d132c4b93468f2f14f9b9215a443a468e1ac9b978d129e2ea1a919dc1c5ae9e2d74fa3a5f0f) (k 8 16 0x69abe8989b46e4e750bb489064a91a4daf46588d91f2726a710c24ea3459b4ca790789a4f2fc1890a5a9aa330729e9ca330f23a57e9e34e272fb58a7c3cad97665c9cdf0b934576a594665cbea6871621a65ca12609a3831823597665a5f53438fc49cea2b7070de199a7272970f2869a9a6495433463a46e4f2f1398794f97a32aca136b29e84a4e6f94b97d4d0e4b079164ea244952349b5e8878bb32cb30ce5f8321e3465e4b21e8991d53d1397a136b4395c4ad1d3c91da4843a6b4f9c8870fc485332aabb4fac9393062610e9caeccb46e4e28572631a2849825c8c142515b492f1a64ba6f2751cdf90861424df4889bc9d2f235473b))))
(br 111
(br 137 (k 6 11 0x18ab13441472d48462947092be914fae43f9464292223a9ccd642bd3044ecc5294b18ba5e37890a5abd2953ed30915893a5c946bf) (br 132 (k 6 12 0x11a3790ea33049dafc34eaac5aac62a7c4facc5464234e568da5a4ad1b45eda8acdc55d5f5de76968629a73b27cab5455f9bc945c98a2ad8307) (br 142 (k 7 12 0x21ed342d1924a8cddc21d465c94a4d956598cf6715649aa685a3642d1bc3aee3145c86322d82ab146bf2cece87a5c60951244c19584492a5c9e55121426d5659972c18c9754e67b4725a9aa7a2a28a922ab9d94a69896a7e1f07) (br 82 (k 4 7 0x914e497a168ba764490ab9) (k 8 20 0x27cd155946c934cc527264b044facc4bd0b4d92b438e624b21112509665f936c12be99cb53909f9bf2c59a6e5fa168b93f5b13759e56689929cc55079d85593e85d5c55d9d1741f1651c8742c90aa248a2a60a733bc093b277254e51941eee4653741cc14e49127283c54aba8e4b66e4ac9f51e7a8ca0f3bb6896a2a9f4bd0b2ac5593e27cab48ceec6b9156629465984952baa8fa2c942ab15697acc18c7f2349b3c897cb5151374966acbaf64dc84da234c526d229f1564bafc5196250a8e4b9365fc2d734f)))))
(br 81 (k 6 12 0x7744d5714f5c8512aca49872758b3b84a27370b92449b93a64d7d2f558ab0fa3ac2cdf2714f4f88b14d19438874cd2e688438fe5f92f43267194963a5290b1972f93c3c9b) (br 96 (k 7 16 0x57d092e416d0e849223788ba4e8b11687474915588ba2c915c9264a92e2568715649c4c97c75622550947566bf22e53c48cbc4da4e6f0832450e344d6475628f55847aacb92852e2768b890a6e5e4a9225c88f58a1c2f98c24e84a1c6b2c51eab0be47a5d770712f41d1d4384ba1d666997e489730f) (br 78 (k 6 11 0x2c64ebf2b4ab224c52cca117f3b091a7a5e45d2f4791723d2e2ba9092313243094f9574cd210ab93a44aea4313156b59218bc257e233174be1ebb) (k 8 16 0x49427e1289cdc4850e44d3b4266e44eaebb26e4b57e06d969a69f2149692d6290e9118a27da7218983c85c936bb368e642a7c34d3e43a46762fc62abb2113ed3524998a0d5642b3d0e1244d093451f17166109529164792a5995a8714a599bc57d1784a425c96222d22ab5dc9c21c369234f4f94a5689f46497a8e875de3a47517698bf93c3c5c9425299658a1e4795f51ca3936246765f1232f01faf92122b099b956db848ae4a54270eaba7c27cad2968e97a4f0f1214253e6725e4253e879dc50d3d44d27afb06bb88ea269f114613465e13e5c9a31328699c262e7f0ab27c9b489a258a3d7707090a13474cc2f93e47ced761212c57252aed098b817665a5b2159d158bc254f1175dcee6e4ed5348469c5e4e26f0922e24296c5e12bb4740c6bb45d0e85c9d7e10eb92952725abac5e1e97))))))
(br 100
(br 139
(br 102 (k 8 16 0x5349f1275256998a3249d19ca89d6d6daa514d526668ca6e978a4a6e8590e1446662838bca6f1957c89c9e9b750a6cdd134c5362c5538ca4f2d2f22f2a3a67435250744d315685fa0f79364b138887a9c4e91abf608a4a0e89de4ba8daa4cc5be377793644fa753335262a196626b6926b7525e9aa775d4b6f244d4f2e2a4cc74250ca4a82a9de72e50d1957d134c463c9f1a20e6f9f46b1755a66a93cc6de2aeb5a5ebf43d0737f0725098d3e6a33631a6735a4949af8176a1a7ada35cd5674b60e928b1d05254c56d276b1d268715) (k 8 20 0x315252c42c662a50a5929319ac9c486869ba628ac25131132c4e23f84d8ce5ccbc4ea13132c5214f8a79214fc4ca1c252765a1e55c8ab328493a90d0c4ecbc2bc6c5c8fcaaa4aa69318a9246ca128a8912e50a5324a96a2a5d24e84b2d7e2c42672d426265890990a7d2f24252a5e7f83893a12cb53aec29e8757c48cbd0f10f43b0699afe4e53d5f4bd0f41c43d6297cc53657c93afe122ec774bc4c66a46a32bf89b04182ab4d9315289f4844fd8d7216c8b2a6af90e97a66cb2669b26a5a65a90a7e262e4c12fcab84b7c9893526d1949d4324f2f9d84b2cc50a8659a6f3629e4fc4cbfbd9351fd4357ed62752d5d4954851342489a125324e5ca26849750713720d314d9728499d764c52150e36c7))
(br 135
(k 8 17 0xbf14743b2a51f06a6a9c50b7d3304dcbd5342d4e2b4a50eaa6a9d8e29d6763099132cd16266d7d3e56c5ae5a9bab6cd4ce8e48495a8e9ba42cd85d3ca9a3292a5a4b4bc9a292d4e869991956d3553d4950c50e6b210a7346861176b32e9e50d4fad98a3349f8ccb533a3868d0c60ac2a8a87255265e287354852d85c7459ecaba94b29ecd27466da466b066a628c125a60a8c524bd4897252afc9aab695a6e14f715dd37a7971a3b72c1b34c1ac6162f268ad6b6ae34b59d6558414b87a1d7430697574e44cae3490c12d7759ad1e5f311655d6b663af6132a397aa728ec72a6bf85841d435da1c5d9eccb42e5f27)
(br 111
(br 85 (k 8 16 0x2aa6327cd110b464da22d0a5448b4892d456c6b909128676a5055e1b3525692c2e9e2587f4650e53c952949998d364650bc592b4cd4741d194df0226a368b2c09356b296c628e632856b29676cd21a979a22ae4e9832f4dd3b2d260d1e6a4bd4b1622449d3065ea715c9aacaaaa5b4725e164de333125699aa69db0eb390e6949dac638a326d21e8e0da9715d8b30e87af9514d65e26ca8cee0f1d0fe495314d8abcad474c61709) (br 79 (k 8 17 0x1134bc3165a3e8a7a632f28c8ab344d6bf1328866a26a5d7d0bcaa423349998f13217213192f48466a438719a4de5e89d7c48a0e63a164d9474b226a5946979d812c944c64a9a9951513aa54389d5746d4251533532b91314353695a164bd212973b21c995ca9c4aa2a97946398d94b48552879455722e5314890b20f1d4ee422a29121463cb52189af43e8d6c598a1ac7d0d99aa5b31284c59d8488da7d2266b62d31122c53189b3169a26250cd51926d0eb1) (br 133 (k 7 14 0x5ecc54f4b4ad3b262928979587b12c9319e778726290a4a29cbf19e77770a725e629089795d9ca7ac651a7629d263792e4d92b63997471479592b9d8a5b1e4b5f125669b917e5cdc4512f66259d4f4ae772f19a495199d93b5061357) (k 8 17 0x29c8525ca383c752b335094c4af84731c9b8a284a5a7721d4608751ae43bac4c14b84b84bb1d0e12ea321da2b92c4c14d89bcd55146423a6c87538675f811c3316d4b438bea331421d8e9b2fc962e4c126e43a9cafafcc60a121d7a58a8c9b2fcdf3b26e4392e2d8f68398e4d94e2c4bd0ee4b90ebf0bf519315294260b1c9b11a8c84a9f4874da9e761312453646a32a728e8e930774688d5199611a23a1ca35f88d27751538af8ea5ea35262c451ae458afccb38837afccb0f6a73f93b13b304a5639ec9517258b4443962659824b14e52962afa4c589bd361134ecf637a8c9b32d8b2f))))
(br 95 (br 147 (k 7 18 0x28c6f1b2ab996315475f0a337b4e05abe1396642486aae6711d92aab4317b1b43cec274a743abe495439d8a7c35138d9963142961a2966289a76772ccbd55cbc4d51d5f5415df2ac1b4e9790d1825cd26be146259dcc72cc979d8459d44192f3b1387f0cd519063a9bc665e87e254912f48b334d93055657ca4dfc6732cc70b) (k 8 15 0x4b66266a2633f0933513afa7c8994fa9aac4b8ee146669acbb4f88999c772585d8dca719cde318cd2ed0e504692ccb155cec8d93a96982a492550498d3d9a3352d5c92d528c2d55252772d84c2c3b93e46cc55e9312754a21c19d664fd3c42e1aa1e2c42cbb5ae9e4fddc3051b9aa16a1cc44951a296173b668cd274bb5c84ca1d254cc99d9c468fea78e88d4d4c589cbc0d6a330485264a1aee871a4539329f9d86b2eea62765e9bc9f21c991824cb3699cd43351b5f06b2ed1b431132e4a74693e4729e4967698a267110e4c899499fe5e29d25504506f64fc24988a59dcbe16c7)) (br 131 (br 79 (k 7 12 0x12114e6d17252a8c518a3849fc475095da1489a125386f265469103e88a29c4cb148576970a35c87d1bc9989a129d0a7265754d8a1264a35ca422662684b1c4963a4883ccec9d52a12d90fe8c86f14c51a644d976a5956a7a18559bc53264d6424a726542494a32661a2ec3faac19e6b755946509b55a54531749928650a14facd) (k 8 19 0x15b26ca75accba78afa965f0fc5187e9b29e7653d6f32ea68707d4950929c953450eab0a353a4c284a5274d924c9b32cfa928a64c8a5334439268d0bd32cf6419572717a24c9e9b53893a1c8d68cbc6686d0ce2797a4b56c5b1829b5193b0bd4dcbc368ce4893aab5392f57cd944d09659bc2ee5e4d893cbd964992f558de24e4686f2ad372f539dc5d89b9ed4e37825a33b448e94a6f425464893a66a1d564255b365267f176344639daa6539964980d6a3274c1558c75f5aca7a8e3ea87531473b5fc1dd46bf94e932f85590e1dd26a3378ab3fa5c1bc3f17c29e762be3f1fd764dcbcf631826d434d513cd85f2f2266f1fd26c7)) (br 147 (k 7 15 0x11b57c5fd4337cec7f0bd5da764d93b46d0f2f25e378fe59c2cb989e46cde51c9097d5628c5d94a7b286ab9d891274d8a8e1621d5732c51c2cfe4e4a3d54a5595352f286aaa6895754d334ef1655d5d54d33b9aff2518b42d1b86d3c86d2446d0bc190e244bb166c15597b311822957a2af725bd519dd0e5ea710ba7abe97) (br 151 (k 8 15 0x5caf58317a455339a9350bc5ea4c9fd9a344ecbd2651a2b099cec9921d1b510a52e4cd46d7c438a715c9321c9d8ae5e93752d0e2f27d1b430b93351327d1a472725c89b9bc56c95332659a4d6265b662712664c94e1ecbb668ad0b4bd60c992ce878e88acd543989fc44c4fcd8fe1789bcec225399b8fe8ee6d7320cf6106afb45252650e17aa721c3ca653e9b0b93344ca9452b467615a95acecd2e6c60bc9b9a3673069d926630b) (k 7 14 0x28e6f753354b084dfca350e7652e1626441c249ba9641a9e8e14e4d5333b42c53a1347ab8bacdd4bafa7c2fac668e769ba265ed3b277435ad5342ede242bbd1d13bf90b54ece19b3b4256319b37af9bc4fa16989fc2351b1a44c546cf99a909ec6324c4b6a2afa6a6f27e764eea64b496cec9d8c64ddbd430bc3882d9768d176631c50e6f13b44c2d2f51a318e24da4c5d8f64da7e8f4f))))))))
(br 94
(br 87
(br 79 (k 7 16 0x22c15671144da7d0c43d1248d12a529331f48b37d8a6246b576aa8aa621bcdf0d6c52cc5da0e7d2c86b21e7d07183a2c1173741d8adf5c90f54489ce63291166458fa1f46fa0e8b5c9e456a2a0d623a1a629c492a147d22c2266b22d8a55a3269b7d228926a51d3743e5a51c9aa4a7983844cd49ca7ac549422cdf9aa4a799086292adf28d22b1162988839ac798a9154c50a2cd2510735c552299) (br 85 (k 7 14 0xdf48559125a8a2a136a1a54590d32ca94a0a635545672911be2c892c11624a94aacb442baa54948b23d228a8751949b235820ae8ea450a6fa242952548912429a2495831909b1168596885908df147552632522d2219d3741e2ab9) (br 73 (k 8 17 0x29e839be8b62d7b20e9b1ac8d8996388d3149b52e1e0d1506964dc751353e0f471be23a45d1d3744e0e4c61f9b20e878a7b1ca5c1d0fa3e0c53e6e87856e0e63a1f1d53d2b4c68f7714f14f4c5170fa39be51d13121a3a266b83dac264b943e8e9b97e899bf5f1468d869a1cb0ab6aaa9e90a6347121488eb3729dbe4ad476388ce359f0b1585236910ea38d69b8dea331e0f3b286469a6629154853930443d0e9ba42631a2b1958d324260a732b2c4469a61b3177650d3934cc50798aa42609a29ccaf56071a191a6998b3bcd88358c4398e53a8e59caed6c59512628ea9f2ba58d324a95c753144ca1cec245be5cb14d6244d12c49ba26891a2b91a69aa6490a6e2b1ac9895f3169f930fe62ace36224b1344569132c5229912258ae5372f) (br 157 (k 7 15 0x24449d23390bb4891a429e413337cd629b14d326cbb48a243cac4d108d57c9b34cd18aa4e609279ca646fa4e9b97e5983e9bc532cc8314690906a70ce488a6219665712a48a4ab1106891d8a1cbcdf49d379582b5463391e8dc9cc72eea3b7c9bc1c96232928c26fa445fa3c4552299294d629d4f51d3741d7687) (k 8 19 0x8ecac9ad3d312b2baa2690c9c23696379a7074dca791a4c6d623cad5da970f0de5c932c71274c451e0c89dae36224994e5592629ca279b95976336c586c53a0f532653634c6f2fd5f50d3511c551fcc1a9e34d5fb5c6c2fd5f4de363b2624c4d6a7d2c43cbf20ed608e5fdacd64d4d30dcac0ec6bc1aec4e4795da0ea5d4d0e28c431cd1b2cc3b2d66b12252aec4ca6c5d8875323634d271c4472cc3335aa65da1cae0959bc9b488e26896339122689824911a1bc8348962689e48da962b527359369909135ae4c72f)))))
(br 92
(br 108 (k 8 18 0x12f4ec9da5e55815d465895b3785a4ebf17f17117568b5a974710f2f232adb171753c3c45859539a70709b28e4a1062ca4d4e29e2ec70314891615d3741c45a1d465296212245aaca35f8a528d6628c892347f20d8e23498967354654edf09baee4595c22d4b4bc631ad3b9b91c489174727645a8e672629ea32876f83f9ecab26c6fa2d4e19c128a24c6b251ccedf0aa218ce5329d8e2448b28d7e26a52a2ca39e56308b55d3c62a6b3b8b8c518a8b26e0e9f) (br 105 (k 5 8 0x26c3f8be24556df13d474914553252afc26ca52b62e2993924532c7) (br 111 (k 8 19 0x449424909f62a7a589138126abda162cd3b628c551c8418e9f2cca362ce45398e5f88722d21369374b44fa765551c542aa7b20d0b1ad3e4490b1151c4fa35a629f4591a5897e598328ea419129f21c8d6388b21c41d3e439fd191578aa430b518439d551154712630b5089e9c50b216752254a79156638f25994629e9da630b53855a16a321644a94a79684393b85a9e428511b62844cab5527ac5a8842d464a2aa92d46ba22c67276a0a4a9bd448595659d8d1b8a84dea3151d40f53e63946c54667291) (k 7 16 0x41c9f08d53a2ec707f439268389349d7e41d3e1213da0e51a9c454cd1722f39639e443c7f3da761f90e9ca2a839561f53341c532653e237150a353a2e43cb58e6d13b42c439270f41d4e2ad7e49444d362994b170f621e3f9ee1626d1949a9c21e729963a1449e1649a0e41c5661f21263154f8ab49d7e8b0ce8ca1687a8e9388989ac54560e43819d3e56c944da768d94256c5c62a2a8da658e91))))
(br 137 (k 8 17 0x28c93b64d331a6ccbc24d3322d461769128c8b5585594a7d14c8b699328f146909b26f11e244875da42519176c9fc23d4a4a9424c906518822a8e6182acade96cbcac876b7d1d0e46c9913341495260c525522a12944dab62ec7242428698e72d2735d0f246c85224c853d3737a4a4b47934e2e912658e2c61fdb728e5a914841bd224d932c783a7c56a2e4f96296a4249d172adb24bd171268ba5aa527d8e2664ccdc4731d2751afc4dca8a5a87519a65f848a728ea8c439424ca3652b1d2612242a5a6ca1d3710e96a8c51a4c24d4a21d2d51b1e5e2fcb18b863cd4d3264892c469a322728c956a2aea446d2143c87958913211512c4f28c91242cb53edf) (br 142 (br 131 (br 82 (k 5 11 0xd30999c9e449d396c9024492292aaa851b250dd428d22458faa094e6f9a32d) (k 8 20 0x28cbb32cd3a38a32ed3e54c42d1d561962394655b04d934e5e870f26f90a6c8ab29cdf6098f3b0c1558a79d98f270cb12f53aecd3438a310e6fb04bb31e7608b19d0ed92c52d2853e1648946556230a332cd351d0e2ecc79d8a334cc7498c1558b421d76659563f8ab32ca36f8df365191fd4e638dc22d466f9965d9564648d538d94f98e4109da8cd332d0e499562acfe28ccb2adbe18ad94f98e4b1beac879509a234ca13464260829e6a62a8ca122d4134cdf2826fb044ee2a4ab4672304d18c93b4bcd331c53aec3e8a2468f29f2b4b16c9544ed0e182a39792a0faa334d264c8cb2655a464895585d94ed931d3e5f04fa8cc1156bb31c6113e3f9b2609f69e456824c9414edbe92a441763fac6d927cc72669e458a322d2d3054e10e53d1d2729f3b27caba09815d64a9b)) (br 147 (k 6 11 0x1434652b176b7aff3b0d9868d992cbc10a87608fe45976ab42c69a76555434b65e85b1c1974397a170f12532e5e3652d85956bf) (br 135 (k 7 14 0x296c75dc09f43d0d33c385d9369f52d8ebbacf53096a634f37d332653e4d95b5554f1594fd0cfa28d4a344639a6689be5ddeca1a336b262dad6d4b43d1c3642fdb34f0a329e9e9ac56624568690aa21a343555319693550e4a0a7a7a8f79625199ec2ca3a722c665a965ddaca8cccd1a18d12eccb9e94b26c2edb2c7136a73064b2f) (k 8 18 0xa12b4a5a79bc3149ba791e994cc55966276958ea7d21696a0c96a168f27695aac85a36cb34d0e5dc5194a28d0f472b836491a3aac992ccce4b44aa958edf052ea23cd7d224c82634f34f0f3b43aee0c54d48da7a826f2646c9324e52252b7e8e9f1351fcbc9330b46485a325521649956178ce5f1cca56fa9c2f86caac992a296a8d0e33837c9348a8cbb0fe53c56543a7a34a79fcde6fa4a1b26f179a6872669b6389926d3318325478c3aee8709548892a4512509322850e4db1d3e14b352344db1d4f2f125122449624c94adf34d0e1fc7322ca32954e24a6f93253cbc96a958ebf)))) (br 147 (k 8 19 0x5ec65cbc59916699470b0c1a1d7628d5358d8d65845a3c6f0874494f4ce732f15560d4d560879c95aa336447aee77071533660e7f0ad2847d26d76659b31714628c55978e626536276979bc97a6497c950e294a1262a7a72a1b1a99cbd835d5218b89985b1c8784499c832b42185511465494da3a90f1d4c24ace6876090b2ac9595a3a93287428fe0f28ca6e872ac8f4595b32d2b23665cbc9791f3b09943c2d460490e4752b495608d930892a6ad93c94f434cb4091287044cbd0e9da2e55b44a15d98e11b97ab2d952a9c8b95627287b648b34d0e25e5195685a454abf) (k 8 14 0x27c4662e3094e4cb1c0be47a1d7623292932875198e538d9244a73793f071b240942214c128d325dc9f25e58b650b87a324e5198b86f94f2ab652d4e460a5a9c9d421ed326f0b26db296c946389794743878c75f9be146df27cbbc3c2657e60cdcc785c544f9324d9465350d9c9555f56d496d22848b46d638a91996b15233127a4483cb1ca70a33ca7c2aa1662b7c5d89f41d4642d193c88f2eda73b6c826c8f6394e839be1a68cc5d0f37e62a7b650a15ac737c2d4e426481639be8390d9ccec98d3d22244d911e99505332569aa668da72df0df6c942a70a7cdcdf43522bfa893b04e65e8cb1d3741c629a71718676913465aa5))))))
(br 88
(br 139
(br 98 (k 5 8 0x29a96a4a915d4939732112e5fa4e2fe26c109b58dbe26690a5a912928c9b53e32cb327e1ecd) (br 74 (k 5 11 0x2ec9f1b260b2a2fcc19a8c63891a27d371330ab6aca36632a78a1b06924d8bf89c9c6ca5aa5) (br 82 (k 7 14 0x55c5b38aec8d32caba1ed31a66591e6fa746997e469be9124e34d632b51b22c9d2ec69a4e46a46922d33549c53b4c713487721c4fab5071c43a922df3c9071c448a3e32cd08b2454e34d3e34d2e25cb3479bed9) (br 146 (k 8 13 0x9b44c89b4cbf2d253d13909312e6ba96ab4bf90e5c93526cd31c4cb4f8636f2cec4d312e57e23d4f83921d482e6764da269f49c5ca5c9393e89972bfcdaec334d92e4d134d4e53d5f226d12e4d34b84da32cd19a89b4d3e334d9226989726ca45bf6318248a5a6c847b029b5dd63136499674f09f5d9a68723269936a72b665b7d9a15cbb26cb30634d99626c73364f645a9c3454e69a1c9710ebf9389eb6453976cd4b5730f) (br 186 (k 7 14 0xd33444e9966508321e5dcc66a4c4aac104d9d5beafa9e4794e0f29b262d34653e28e9b89ba7cd4197319ad24196bdd3e6aaf9a73d4661e1369f5d94f26a69a329f6343653f6326a6989f6593534d4f0f0a11f51934c9b4faecaa0794da329f32b349897643d9a176c13366b27) (k 8 18 0x6044d8cb5d6b4aed24d113158eba96ae54f0a19a7314ceba4c54f9e89b96b346fad234e726c8df66c4cae8da2fc8f4e8bb2e54d6c86254e5fd758243d136694d21e5fb5a369a3315855b53d1396c9c669b24e67a335856b4d1968144c58156441938e63e936a78bf89931505136696d57c7149c60c665a44c9cab52f5267a1524e98a2649cd32e469c4c93a66cdae93149d1996894aea4e5c95d368cb2e4bf2ed22576d2262912e5b2262a78fa4dd75823515d1825da9f2d9389d36626364a4a635d4f493cb59a33572450ad608d323c9737cbf1bec1366264ec6cd3d7215a5d90689da443c87d7572d998898b7ccc93a55d21699334665a9f1be226afb3e97da557365214fd8c4b46cd8d3e479434c48f53ab40aa7b266cb1564da3d3ebb2ba2eccb29cc14b69ebb97b62c53daec70f6683654e4b97f315264f35))))))
(br 135 (br 133 (k 7 15 0xc1344c50c553d4750e6a1b2c1cd4c598a7a90a5b1d0d95752d9898a4aa4436662a50b332d82629a26c869a1ca52448b5f8bf4b81ec8f43a3ac12449728d4f271224eaa230725295356cabe4cae44d867658a7d1ca3ebc7765c37ec6a7d5c4ccdd3e11d43c954d2645d5274397549d32c1a9b3523248a954ecd) (k 8 17 0x4755953c314cda68c617335314954c9270a7b04cd3455fad976b5a976529e44a9414ecd1aed657576a5cd45792e4893a6f9365997652a4e6ca550f471765f9a6334bf3153247563a68656c61c4c5a787d54d36579d4669363169e5798c26ca7669a65da1c13b31474b99a869a7331ba8ca6292a99a389aae450e5a92a6658d779aa56abb34a3a9e83b2c66a3ac534ebe9f2be4c8c5256876e58357c5ae6a62a64439324b575afd65776684cabf4352441d965dcf44cd5952ed24f6ea50db2a8c963a2f2aecd495a1cd30d36c9222af3560e55b913d51e6b83272c59886324a98a86aea66bb66c7b32e4f2f)) (br 111 (br 142 (k 7 14 0x18aa9e1c9da1777276a993185a9c6989dc96ee2cc9acc54f2f2a625616a898a544c597d9cbc8fa478a8c956d5854f52499c6539bb8a4cbc9342c5292a8711ece12643ced0b2ac9f4bd7c4aa6a5998a344a5654d3594c519a365833598890b15414c6921b266cd4c50da68a563233575365214e5599ed1cb294a3e8ceb34d14789529493b389124d8a49535334d92e4c5346764ee2707) (k 8 17 0x5656b0ab9ac816692d6987d23cb36cced0b12daf8d39d9331316920f7b13d36d5d9aa886e4ed3142c52cbccb6c883a9e6b66f2544d3112a62cbd1b4896996d8cacab643aee4bd2db1827e5a8dcdd5b9d84f9572d53490ac697aba96cf69ea48a31b5218393b2f2bbac64b58acd8c919364296cd1a487294368aeb96c89db36d252d9f36582abcd4ba9b33d3322c9a32d98d1c3392e11acd344c15395753c4eece3594298d1d0e25c6998b5729c24521628d35994d26543371425998b474f8b2a352524ad327ac519a609b3359781f4b392a6acd2444b6ca92a6ab91579acc5560a73ea8eb394a50a6a62b349a98ab929e9a98a96a8f3185cac31535a789aa5b1941e761a662a6b2f18a9acee2629a8cd94a53166339)) (br 95 (k 7 13 0x4764a870d943a734112257a65331226095ea70af2967698a2699cdc5297256a3b67087489b299ace9bd7c18b2f8993b4bc995c94b5715e4f84696698cdd769c8912ecaf29e3b4f0a5a0a6a4c92b4764a5391d1394750ebb11d92cec9cb2c5d99663978c14b48b2744aa44b908b60a5a90922af1224e972d9558a54743399652cae1727) (br 131 (k 8 18 0x3baeca705d972699a31d33468c4c9bd3d5eaf96b57d4f196adc4cde1a2bb2bca74789c9725d9a2af2969ba6a92d3c28c9b478df5f9da1c23d46305212455e5c98a69a4ca38a1a76cfc749db12cfce4998b9a09a3475789c939645494ed3724e8eafa786093a48abd2eaf89125cd353857a3a4d90ec1344cba3a4957656b349147aac1a31d4e54751926698d15592534576304c53446898aa31564daed1e26c93b2c7b0da489a6ab5389aa874b2ec83176d32822ec9199a4a4c9a2ab0d19ca3a5ac6b26e8e6f182629a29357cbc172a48f24ccd4b29219aa4a52a6c9294a9ac659a156a9abe50a6c275394b55e33cd433a1b19658458e65791ecd28c97146912658a9f) (br 79 (k 4 7 0x197371574719648a1c6718aa30916599a99) (k 8 20 0x122ab11b32e8e3d86f26aa385d3c9288ec9495e1828cb63f304ab20cd3cb8d928c956894b2f031b352245843aac21cb355a372f4ed825188692ac1346168f13150ed257ef634d2251a422869aab296ce51d11ebb0bd9b4a324533b29751a8aa4b66a274912ed2a62d1c478953168f8319699922478d151d7d5650c48a3ca346c3168647946ab9d8c39a7831473b306698fd5f13a6892a9908e2ee4ea18714d50628c91af8831acb92a6cba592a49d4b689a68704aed25da1d9a264f29c843da5824e896a72699725da1c9d3152221e422ee66630874ee42519229313513365314951a6d1a38ee18cbb345311a39393868d9495316ce2541853938a421bd1c48a42570c64a9a32705aae5eaf0c10c5a186f244993391eab57a5c57c5dcec539a24c64a4852b28e6a9ecbd5f37)))))))
(k 8 18 0x4ecce3fa9c5c848e05972959a13e568c595d3d9f64d464ac4d18d83372568c8975666228eab9acb38914754717259c0916475314ed1e8728eb7aceab91f2132e31a772f6083aa8e48ae51d295a64247d26c28d0e3f94eb96892f10a8ca6b4757cbaaca8a8df67081c0916455a2870a1959222ba8f572ae45485b388cd5d4e594854d68eb92959a24295a9e98d1c4dac77f28f6f25690a5b6725a98d4c53d6395d7c58d476694b2f6589da569791687040916911fd9f4869ea75fb7c908ad9794f4bd9a28f2f6997f09121f023194b2b18118ca595a1aa4c748492f4897221cb96c917555f92f27)))))))
  · exact (br 133
(br 155
(br 107 (k 7 14 0x13248afd590c52e52eb12dc2455e5c844a9f695ec3716d57c0925949a2c10f257d4f43962a915e8daae2dcaf454f2304912dd7e2dcbf1f48914d5152d44d2444b4562b50995f9362bed25fd431ecfe2d8b3ab8812c56acd) (br 95 (k 8 19 0x34c992b2a2a2222a796b52992889536922d32d4957216e4990e4c95ec9a5c9d18a44a94aed6d3f534b5aaa443387e5b9664592610e912e55e2452e4e8448273692a4ba44812e546224994459a132812456aad12d575295374223f5f536fa45d6e4a52d88943554c5acce4bd8ab29455a4444a044092299145b393faaae44bb0546147594d7264a53f27e94956a31663fbf89fca53b21d6e24a4a95a7d27e4bd556765cac3f85ca324ad45112041b58a4092a5ca454649582c9) (k 8 15 0x5a97266d5448ab251b1451acc559925a89dd2ca321cfe13924555518c95549e9b257270c95552b26d275197e7e534ad1726895a7d1225884e50649ac52ec50d12a54a9f843a44a94bd543a8b548a2a56d0d5eb71255364e2d4434d85493a60d64272ab234c955706baa8cbe245472b45899a2fd348c96aa2cfc5ab0469acd5e1465f166af3f857aad19439550915493a60a1c5aa6c4a90e193835197c5ba862473e65b1a5aabd2f1f23631471204b53051fba97571db34ed6e2dd0e2dc87b389fa5d4f4ec875899b17)))
(br 140 (br 139 (k 7 14 0x292a2b1234cc1b08b733547a6c74554cf152d7a9a8a64ab656d55326762d259dad5b0cdccb5e69d368f2d23b432aa8ea8619adfa3859d0daf3525ac191f6d84f58d835b5550beadac627a76835f99b3f12e16b1d5156d4b562a69535ad6357d1f50d6dba8b1a9b3b1463f96b3f23ab2aaaa2d0d7e50db739) (br 143 (k 7 17 0x5ab04b13469aa8c74c929a53696b18b6ac74d9faaf391b6536960ae52a8ca6ad5579fd1ca8d945857155d519fa8f550c696b1d9ca9ab2d0c3434d4fd6238aa345484aaa8e2aaa8c76869c943b289d5f51d242c4d9547a2cac1d4ab609491475b95f7f35ed732e9a52d5f4ad676782bccf2acae5297ea312ea3ad47f5167f2d) (k 8 15 0x37d1b1774ec5f5fa5c4babc25d7e16a9757e1c4b4bbced7f672d251a8a2373b23b4d2ad7eb71be2762fafd2e37f0e0a36fcec7327e37a6ece4385aa8a3aa5c8757d7c95a3652c475a3a59565fa36b716f872763995e97257679fb3c95a6a9c8a28b234c972b22a60a7ec927ea6a968314dc1a97396fd5c958b699aa6aff35292a299b2b4e543abace26acf50d7f8db5c535392652b5789cd351e5b5394aebe159336d253546a2cb51b17f5365aa1c8456d2e21cab4ed82a6cd44499a4b535608afadcaca6ce5be315593354b59e7f47))) (br 146 (br 147 (k 7 15 0x13b159336775554d5153d4d16b3509135cad2b3555fce458c4895b5f5faac2ba66a3b6955676a9aa2a7a9a474ad9a95755672d316e9db24b1aaa6babe6d95535da1ac89119ad72b69a33d631b6c1d6cb39c8aada45f95f5b536772d) (k 8 17 0x324cf0afaaabf272d34b5be2aabf28ccfbba1caa95669b0e4e52bd3858e9624515a1a575f16928d7e5592b1b5a696a9690e1c52d2162b16bc91fa76f94b14f50d7e0bc5f55b7eee971920c697305155fa5629b4326aa1a8b4b286a6a9295da4a6d54afad2aab269ed72dc9c8876996a2c4cd52c52cab28d2e3bb25be324d35b820c8b2cd9e4d9b61fd6f4b5a5434ad5f0b3a5abec96bd5ca1a8a9c84a56b8528aabd369652d5721cd7af8486eea6d0c30672a1a8aa6d2c50eeeb18c13350e21cee6bd7d7e0bfbba5d392955f52d9216f392af45698d7296d0a92a2ac6a9b3cc3e4cd38b525cbf6bd345bace5b1f)) (br 149 (k 8 14 0x1a25ca8ca1c84cd17758d6f53e4eb39b735dbe28ca4b3ca52cd858fa7ebf19ab6ac214adf6296f4fc66a4e9fafc9f94aadb7cd7aa9a2c914953d354e64e33d45ab8aad5d676f8af0b9524c5b4b7e8e51d398fb4ca4a721ae6fafeb5d253f50cc2ab69fd557e5556a12edf55d4749d1f35d921ae679679fafcb3b4e2b5f30e556ce2fcaf1465893b5fadc5bacecf9f9ae5d55f155aca9339292aaa233559cadaab3b292aa8cd5a6c2c4aff3f93949554cd15531549b4b26ada7edf15f172874b96e59b5e8e342d7b04acace6697f3f27ea2b3e3f2d) (br 143 (k 8 18 0x14b554a3aae33c52afcc9306be149a2e14bee8565a58d1a6959302b09a267d7d5752d4daace4139bbafcb5616aaa5a9b4314b5368b210d329eabd5672a69552fe932716e3f946535655556aa28af2728e8ad60d1ba2d557e2b258551a2a3b5564cfc93868d0d47286b69a3a12be34cd1b884d156c5254d1d0d258252d53272ad15e51b1ac53454959c5c98ab3e24b5a2f7f5545b9295f9568bd85450ab2fd6ec3d0c2c546a2b7e7e16d62aaa688df5cd2c1af4b49d5fd0d2457a4f3f5159e32c28c9144d2465a9379089304b148692bca544a9135509532d56524cb5ab469b2d) (k 7 12 0x25d4f51d5f04bca51d2b7213051564b7c2428aa5cab6f8df5796f2d1398e8ad554b9949678d88acd53ba7afca5a6a8aaaa8da5a6dd630bcc92b44b8ad596729aad2aaddc96abea7d9c5aa5ab4aaab75fcfc68abab08df2dcd713f489026d93a9099abf1a2b5aa85565263e3abf2aa5a55b455391cdbe6bb245f99a6d8bfcfcfebf17))))))
(br 139
(br 140
(br 166
(br 109 (k 6 12 0x106558fe28ca5224812c56a5d96d50552b70b732cbb47943af97950d519fa5c4788fa7eb5324b1334a94d93f28f735ed4351b5ccc8995aadabf) (br 102 (k 6 13 0x35cbf5e4a932433c9f5a956648fab1705a108e1891f39912c131a4e93b4d4c958c849ba7eb9a8eb3a43512fa6494b41) (br 144 (k 6 10 0x19f47083a38a94f8bf5d8c12cd933b31e306fa2ed1332d6e554bb44d934114758d5b4ecf651d8f5f5af32851ccab1327324eda72d083276b6d5b4256f1a4eedf35) (k 8 18 0x5fc7157d4332f3269adaabde45c6f38d2c2b8d944d557324ca56d1fe69570e84d3451dc2935476da67d733e95528751332b6aaf795951f518c90a5324ca9aac49e19351504b58bb2cd4a64a6ab1359695155758d491be8fa8d0e50499324712a2811525dac45db446fb052a58cabb05b12b771504adb0ab682fa052b515fdd4526725255b96a4e9b939505495b55b2b6a4cb52747c8fcdd462d49bb04c92fea4ada9bac49e27683163495b5373589dd257b5b55b4dd0e25c8f37c9dad6b2add2a4dd515251f594abd6d7f671a6679966496e5495728d4925a49d373e92ba1588d70f52d27495d88d72f64593a5d8feb4aaf71388abde467d1d5b608b71acdf272cf35da234c64983995b6c249d3b56e8313))))
(br 142 (k 8 20 0xb735c9f2fc9f9925993e27d0e478b36b8b12cd9e2057ea313e324b321d467f1ae4f97e13eb1204bf51a145f8cf2fd468b17e514794cd626d859ae4c919341192813443cac546970a3b385fa8f069d0b31e4a3448e2688aaada388fabf4e94350539282b6d25452b7750d732ada3eda562b516b2ae5aa0a721469716cc92acbf9dabe8f8a0a6b7764d07a18a2946b12fe7edf2e22d571a4aaa307ad5c549a8a82cd0b9aaa72162b399b4716b6f2788f37ccf146972d4ab334f60b321d2e64a8c4baab695ec4e99e5f962b5c1841e8c5196b912e55b52682c114527693da45b2d56233d9a4ed4347d7ed3) (br 150 (br 156 (k 4 5 0xa9e84a399ea9e4caa95fbca3e54e8f3f) (k 8 20 0x4fc4f97f5b2a62ab4758d5f5253b51553b496357d6d54d45d084197e2aced6d5254554d7351eb657d453175b54e7f6b09ddad6dad8adace6dd1eca4fea7a716b5567e5ad7db48a2daf439d16558d6d57d5b54cb1cfca3a4345b5e4ca3a669aa6e9daa62c68aaae2456e925a55b33d21a2864b6b5b9daab751655c4b9ad37f2d3794d436d6a2dad36d12ab6d555ba38b3d1d5b9985d9b7474cd5ba4a6e3075f56c68d567e56d3f18268d5676135596da6273a4a98ab1176aa9aed1a2c1c9dabe9ba8aa994954d5bb897152545d099d27ea4b156dbe955516cb61)) (br 162 (k 7 11 0x1b9325895955733290d05352669c921c49219a92144d67a0a749a89da09f461549a883aa648d32642294bb689521e4c51c551344a94edf462471585515f6664ce825057d9b8b333e7235ca3aaec89f49d5066b6d) (br 178 (k 7 11 0xf2688b9c68d142d545a55b99a9221d6337e76a0a86505910ca3e98b712aab9c84c0eb460b2290e766a8d2cec199d89a42282b1c4d834866a484c0cd75a2ccada92c1314712a490b46fa9d272a08a0ccd6355e6b6d) (k 8 17 0x41d615ac7b60c89b0650d6f90d04c1eb45066693e24898e24096960a42243555a57130844d557162cd4908a39123ee74df50d614e6824875a59f125e49c9414e5464ae0cb120ea0a7313177aaab6abc8460d71486aab7921abab7bd121aaeb66a9d171afab6ab9211439aa4381133bde2571aa835d6260cd69231355a09475bd73506a2cd1375271a5253a62af254475183792425c98a4ce34544c5de95bbd8c5545214fa34325466f9bd2b77b2933960952305516292168a742fccbaba0e5ccc1b5b12cdaadf49a941266a0a937d04dc698b35468ab971a49824aa833566dd44cd6fa89a241d89a0a4e5de721399fd7d5b0b7e44cd58aeb5716958b434960555306555475255b89b4256d5758aea812aa9995557e72bad066b6d))))))
(br 104
(k 8 17 0x4fc36e92659734341ca2a92a1a4f210bb36cab6296736d83454d7af8cf456f60feab33ccb15248556608b15aadc9711a4a9b65893f5bdb4234b52c57651d3f5b996176db2c5575f16658956c58389dadc56902bb26c67ad45baae272d0bb4ec3162690aad6e2adbe11a910debb2b42ec832b54652dd4234ad4b5467923ea7a1c1fd368f9be3cac69d8cb4ed0f6715ac6a5a4e94fa6ac496c852e1bc8120ca52dd211e5130fa8fa5a41ac5075a89544c2048dadd4690a26b56bcdcaa9ae16394a3aa6a5d154e4d7af858aab294e5216f8db9f8afa7ea3097afadf6705751956df35c2eebe6ba1cb14866e4e53f57c4b96290cde9e0a34b92a6fd9cc8ac52136e3e2529096d96a2aa92744852e5b962b5156df8393f41ca516edf35e26c9)
(br 98
(br 150 (k 7 11 0x16b163395d4a2a7f615544ed82aa88d2fc9dac755586b654e2a9fcdcb899e9f8bf36f42bea6e9aa43490bf2a5a167933307265b4bf326b64e67f131b62e4d79089716290aad524e9be485135e4b12ad8233da707) (k 8 18 0x9aa7391162792351313f489764c9822684a6bac4b06275504ce92b6ab69f91b0b89b43aaaca8ae1c292b6d56866fdcc4d53960df45f5766dc7c4e55d4746dcfd15a1ac2ada9e222a528654acc27ccb4b9675b4feaa242bb5f57337cb1838aaa950789b246f97e8a8c1456be2feaa33cc1898bf4863e26a9733e0ed312167591a292154622b8a921e4c9226a4a43552a4aadd55a1824f1ec914e88d584a2afd675d513be888afaa3ae22acb144c9d548bbc45474ad153952529b68adc849fce4bed2432256e256251d67b094757f424fee2bed16ba2b4c92757d10756e43551791c4992255a3253b8522238983490bf44e236d192444a3568c1aeac66a3248d09f2dd2223465449324a53960afc6493254982bedd49d9ae35d3b5fd9c54546489e62b37))
(br 92
(br 137 (k 7 17 0x5841ad1f38a88b5adaa2483a7329b0cb47d3345847596df44fe5aceafaa48fa66d945865b5d2c3850b72a4d396de44b49cb4cc9bccd49a911184815a54a146bf47cdf60893ce4df55e7e2feb61525ba4eab32cbf27d9f55) (br 131 (k 7 12 0x1bf6d324b525ad36146b8faa2aca8e85baccd796ac49ba3a5ed33969354b5516496acd25ab2c8434e5aafa6e4dcada932d909214df0657d2114f96b4ece15a67952d36684d51d4b53ecd64de425cd3968bb34d925a92d90d846b96edb) (br 143 (k 6 11 0x1654cd294fec250edb413064094a608db8aa675f27e2fccd8acdc33cb3c9840b5adcd24b0d062a5b5495867f2d242668a1a72bb32d6b36eee36e7f55) (br 164 (k 6 13 0x60a22909355751d4fd5bafafc5f9beafb4c6f93eafd0488b1a5aaaa2fd2146afa2d355b699aae8b75b55d234cd8a86bafc6b966b116acd9aa5b37) (br 167 (k 5 9 0x1555a54157c5f99a90a7c5fabed712e5aa425899a4e51b16465a37555f91b6bcdccf) (k 8 20 0x163355c551485455842aeb1ad2d6db66a5b6ca5e4c9ae82c4db94acac4e45115c51ba2a3a5b5679988ab26724a51db0d7c36ccdafad46f8912b5695f967afb4c59edb412fa9c99a2c7432cd4756c37cd35893f56d7e37ecf45b6856d3f244c150551c8a42b3c6c6866a90aa2a09334361539ae8b5222a8b066b95d2b6f2bf2da6fd9ccd8a9114e65a56cb34fc9fcb57d25a5fdb490a5b5d17eb3c56c337097568fa9696a4c8a5305694fd5b5f8df35cb721c60ad2adafece304b32375b9091b668b6ddcc14fd69111b6d6c52982ada7fbb2d29f94a60a23ad33ecd15b5a52e59983210b55f96edba199f55))))))
(br 164
(br 74
(k 7 15 0x3047526a9389f274a3294ad23eb12cca930454b2e6e9704793e915d9be20eb754932589965999aab2ae4cd1da0abe26a592cc8db5e6e968d716eb6a3e26684ab5acb732cdb8fafc46d662c8c1485651936fabf47546862cc51e5aa2a376750e0e165aaaf259898df358cb1bcab17665adc9cd1e3ed3)
(br 56
(k 7 13 0x15134c5d89b1a5a666ac48aa446992ea9088d0e6a9f89aa22bf57d13a0a0e8f8aea9a9aa22bf29a5aac51317ecd9b8b5a8f5f107456e2a3a3b6d19a5fa273549e5a4dd1f28b3b49da616e5f92e55d05b689)
(br 50
(k 6 13 0x16a812c45fa4469a825a8b12ad415c55b96a3b472aa969a76b25ab68b1a6a3b3515f2357edb11aaec4454b22bcaa226642889152d52213ed32fd62ad)
(br 44 (k 6 15 0x8148433d3a8aa44a923a9aa8e6d89d2345511acd20c5face899b6ba99ab50b566b4d0236c622d5155351d4b55d17e5a9a681288a0ad2bf4b4d3146899b6b5608b536c32e8693afcd34889d5762289) (br 38 (k 7 12 0x26da6b11414dd2d58a5c8d12ea9282b5162608d715737e82afd0c8d9162ce77371765bc7d7e1828d334adafe5a166aacdc5899b4344d1f6987526a6d904504d3a6a8a20cd79699ab15846d89641b056a89) (br 32 (k 7 15 0x23b414b449d359696a8e8831ae74698b9a0511469355751da08badad474d65b6d0cd5aa5a2657e2d5a651c5f99adb4d68256ea2488bf4b4b534c9960a2355089cd4b74489aa249d454f226eaaa5a41a24d31468d40aa288a422246d4884492290ad5524d55d47493cb562ad) (br 26 (k 5 9 0x11148513334a099655ac44b4b534ece2acd30ad40982b589962669b689) (br 20 (k 7 15 0x5d5d4cd19ab4d048eac5510da9144428d13334db60872288cd408d3a0aa22355d88d54ba99a58a2244cdb33511aaed44ea3a5a57e6696a69e145499a2fca9152898f2d32d502908a32d4cf2fc69c4d21275222fc9ba26c589f506868fb4d62ad) (br 14 (k 7 14 0x244491a4812645368225e5ab1162244c14444d666d8d05915a57e2fd4155941335a62751d34ca22accd2fd27316aaa3ea2b4e5a37c99468b1c752d234ad162cd1821915a4519b3712260891d6a756a89) (br 8 (k 5 10 0x9d0ba48935a08cda88a22a582574d388d54294cdaae745486d5a8b5698b12d59b6d) (k 8 20 0x26aaea3b415a42e91b371021b45d589232d036ac65a5aa9a46b4c5a97ea8b345f89d5aa3a549a63689d1b4756683689381ba8ba55d4d50d75a088d47722306bf2acd3a88a92d5221b55d4b51d334249228ead49d214751a454974456088d17e55a755d88d544756196aa22c68248a225c4450ea3488ac15055124511aaed42a4d32d4cd4091d26c5d33562a8a222d55d11a124dab88a2228ba815443690a2e88ac1446ab9d0daa6a3a3053a5a99a69e1423d9a8996e44da604ad08ba895f82e8d289468bf34ec22fca30a944c4d2211a81a8848afd132acd3334a98884eaa57924551908cf49c5bb4cbf25d62ad)))))))))))
(br 170
(br 68 (k 7 15 0x294814d5119bafc9a95293a8c204914459f32d7f4341c276b732cbb698bb559412456b13052d057e96869d0551408815ab342ee224099a28d8226f752a293d9cdb4b93328c5f24682097276866f9467f49c308de6f9b68d196b711a5bc4c6dc7d7e37c2793ebb2ccbf5584f97f294e4991855a6529ad4483b0aa6af6a2d041c8da56a9a96a44c12eaaea5a5059a60a05a695) (br 62 (k 6 13 0xd31a6bf0a09238d4fc3f90ab329576205a65059ac90b3295922dd1f2357e1d5a6c109f69956990cd30859c85412087540a222fca344d110c5220e5291d532ad) (br 50 (k 7 13 0x81182750e4614a55104144592324bf488414c98391052182a6d0cd723c8289ea41871a32479444912a652b29642fd22609537927e838ccc859fa1891444649327554529d48614441924194a22a915234a23b5264296529115264d472224541444610e4752c897244c9446f2ad) (br 44 (k 6 12 0x308ea4e88d22cb3648f321062308f341205111925a9a6a9083cb511948bf32cc24ea442a4cb2cccd265566082e996b737c4ea7d9223eb4adc7f075c6af2df27da618cb734c9116e69b057e95) (br 38 (k 7 14 0x12e4e99a2a52ac94b4d31e46fa9e47b04b512e5496a5042cf53211412a69ade8da28a4295445924b4994a5394452160904106413691a4845d184695455208228a22c94a8a90a5653c85455a414c9839113f192969a695548c9308a92d4d22a5653c89540834ab5321a66fa6d8361) (br 32 (k 7 13 0xd32d408336ca475276421847927431a0883a750288b24908734d65235c2330862275023a9351bcd29906f4b96e6797e5aa4447c48a6f4d2a52e334f620499598d34b4a6cdd821834d8991f193434de7e5042eaf64fcdd13ad866aac4eb24a8a528fb4e0e95) (k 8 19 0x33ca548ab51125218682288a990a238d30417f5d2b522334ad649535159465a7e5353f9b8cf4fe26a18246864091e8fa5c7b4fd072cc69a645b946569965d9ae59aee9faa460c9196a824a5925f9a6c14ad844cb1a32456a4581a8aca17e90d34b333c8988f35e0eb4a56c3a91a6484bf488a3334815851164848b24a6b4c2a4d66bcdc4890260a431f192559a7134ade4698d35496a4099a585915e5514a43920e4ba75922ed2d34c2eccd289024893ac9282909228891ea912ea089d4a59269b052a2925a8899266839aca9cb7d6f0de6bd3c8f4a89fa54608f613a94d35775a53f56c4c64a826995689c1ccd956bd9519dcdcb2a426dd0ec2484cd15144521489524b4cd60a56f235)))))))
(br 188 (k 6 14 0x12d5cc28b7546d395356240922536a2888a3484892a4c9b0cdcb4952648bf69448aacd3162a8a2269b2488aa369b6d0c34d9ac18b1baacf07) (br 194 (k 6 11 0x2d25366eb13223cb73411274e52957515c8c44445a634ccd6496a711132d4e24e51d45722911354468226b3734d13c8913b496a8922234c88d0522535215a9215ad32485114759361) (k 8 14 0xa0aa31f53d5b13567c4d430c9a0aa22a441206220634d5752d4552212ec914347da65597e41d922958ea48999a5a88399ed31a697274bb335625055154913489c42fd7555888a4e9ada5a62225bafca6b4caba085da5cdf2a4d346847ace6bc4c89ad6cca734f4dc9ca831f96844ce66b99b4119a712456a892ceba8cb4fd7e908b4d153f17f1513bb3d35219b93f4de9e486b622b5f5a48ea2b751976748686534bf2aca6a7f3734d5d093a269a67a7ead8bb32ccf34d532d3262761135266d2455615751d0b16496a69cd6bea09712c44899b151649519aa94855d4b4336224fe822cd4f35d63359b8b14fc324b59aaa2cd19aada7f2d4de0e1532d484b6d7447cd62791)))))))))
(br 136
(br 95
(k 8 15 0x2ce38cad130c146d13679b65bb5c10e89326d260828e575f15f95e6d13678699975f4956e1472b32c5bd834ce56b7496ee18a5cd8496c94496b694d54546beaaa83499d821eaa8ea829696f3b2ae86172c124a896dc9c55d0eb3828c9795d7d4b46d135dd6e2dd56df2524695a25cad15b1baf9960ad92e8da4d9b145464e91318d7666d7d3e28aaa96460a2b355249555925514aad6c609677d1465997657ab44b9495296660a745cb3444ab6315252e54a314af599832d18a3369292c567737)
(br 100
(k 8 15 0x34c9b32c971b64989736ccb2fd3c609b66f1562ed7f9d9b67f07d5c92a2ad5a49555242c524a955d87120cad54a7c28cb159d07454c1af907454b33f907454b34faae27e8eb70c10fe37c1ebe1b707b7953a7c9c36d474b96e4fa2a598972dcdb11b36d2e9f13c7f13f4f454b35189f26cb117307454b36694f60b5c9592d9ba2656cc144d07aa95b5a5153050744eda41ec22dcab2951544d07688baa3689a975f1134f9473b2529dd1c6f1628da26932dd8a514a9cdd2b26e4b90e16307294974553e69cec9b9159daacbb9828aade4adf)
(br 105
(k 7 12 0x52a1cab2cc58a269088aabc8a9667f9baaea3adc90a269f15f21c8f2bd6b55858d7ca5ddd6e18ab0aaaa495aaf57c8fa3c1c2e513a3ac22e44ad732157eaa484a3c4d8a2be5568f2ba4955ab9354b53b92894a3aa08c55565aa4d1d5749e0ecf14755c455565bcdc579164dc4c59c7da3a27075c890cdca3c1d136284bb0e5596e9ad7c556af3b16f130cd55676c1abf3741e4adf)
(br 85
(k 8 16 0x2aa314a996a82a4d1d5709ddfd3e56a3aa394f60cdb1a33b31ea792acda77430c55e53ba7d1e5a28ea1cb6be0c13467625483a3a872daa949554ada0c1c2b626a493b5bc90d1d4316faaa8e8ea2a56d2c56d060eabadca48b756ac2254adaa85195f692cccf1839da870796c9c28eabcad7216eabcada251e9230eabd2d3b92b7c27c4387e3793f5f2aa56d4c5ee9e5554928ad15793f4783867db349d3b51969ac95789d7cb68979687d4693aaf2d28aa767f2cd6e1648aa8ab09f4892554934555145a393e9cacdbf37)
(br 160
(k 5 7 0x243552ea90cd51519e2db074ad135c9074ad072d)
(br 150
(br 65
(k 5 8 0x974544ec47a5d6e6dc1c4566e83a26d70c5a396edf0c52de56cf)
(br 103 (k 4 5 0x90b1490ae4cb1ae5ba4f25) (br 60 (k 6 11 0x2cca9a2a454b35bcdc6dd3c15f695bc9c59976429164886daed2e4e868d1d5e66c1c485726696edf) (br 55 (k 5 11 0x12e59a2a6b9be8386ba4f5550d07a3adc41cdfa3a4c449629f24e89a0edb) (br 50 (k 6 10 0xdf45457a9e47a4e21dbe3dd1c10e4da5d5f3b0b34b9ae37c62da68e2a4cd83a7c1526593e973360edb) (br 45 (k 4 8 0x3fa5c8f37cd754c35d2e478b941dbf4720edb) (br 40 (k 6 10 0x23caf49cdf24f3b0b34566e6ba4e57e0e37c57a86a352d21a3adc6f9ae484d74ba7c2ecb983a4edb) (br 35 (k 5 11 0x4542eccd9d8aa90e68abe8e25d6e6dc1c9b897a38dba7b5c2cccd4f92544d6edf0b357a0f27) (k 8 20 0x1072dcaf49c51b7c1b6911b47f485454d54f4ce0e15e871ec9f2de8e10f47958b4922af276a7a87079384f96f2b13f076fa5c37e8e0972e687074cdb7731be4e57b4accb5b85a656df2dd3e15fadb7cc1923074567627c43abc4fadcada5634676dfa3cdc13f4757cdb8395b2ddbf4b0579968727c9312e65d7cb736e0e27d532dcdb6b86dabcb4a8e59add079384ba4c6321c315552a46b2cd2e9f2ddbe3312ec3ae6a5a262973b9993b27c8ad4e6e23aaacecdba7856973553468e18259adc9d9b7079395f4dc6da5dae16e9db143fa8b5f4d5be3d)))))))))
(k 6 11 0xbb32c28cbe6584eb2c8ace55e28cfe237776f8af17d3eb717632cb6d2d6e27e6a8a87b16d4b49d4c8a8af1fc9f5b8af938468f69f275bf3b2aa297555693a4d6da485354ce8b47)))))))
(br 142
(br 95
(br 111 (k 6 11 0x50d19bba9ed3943466ce871259d8a1ced6b12e4e883489472b10eb1a771baf9254349fd0d6bbba3eb72ee4a89328d4b4ec454da31d7c51c7d6eab) (k 8 18 0x95a777761d671774f8deb58cb19651ddd9e50d562d6ab33c97338a18d41f6d8b589f33cdb4bb144f8de679b7190ab2bebe6dd0f0e23d1b33d4336ece13e6da448129286ac42ccabb48b12756a4365299a2ac12d294a5a64b42c698299a2a326a25557746549a0902a35bcfc56d2b4cc9fb371b6796b46d6e2e2a6a533f6db5c51a36a1943bb91b50d0e287770fc876fd3311e244c14a54665d7d5622cab0913394657d418de0c86972590ce519977711e6598cb324a518ce8dced9e4eccb276af8b68d95669dbc48a4251d45295b8a1a929aa7656eef5516b194b5416dc9c359766597728d2755850ebf2b52c51aac28c7f5596a65dad6e63d832ac20d472b32d9e1828ae546096ab92ce772eec1c9db71f))
(br 105
(k 8 16 0x264b15790e9daeb2b0c14547733e56a98971fc77516869d94b2c56e50eee087b48874ed9ec9cac6097fbba9b43a3b7c55926c7b06a9a3654f0e4ad3b61d9e29643caca1a92dfbb91b339931555c98acf50e8f4f30e678cfbb97560d5919e4aa9b4ba38bba56a3975306be9512b4b16667922cfa8a5aac56e2969696b471fd9b1f0a6aac934b94a598b1564b524521678cf8f8912d4305694a879479665ad645355e67c856f272b266a4296832d5b63d5e43d4d779395f66d7748551a5894897afaad778fa3623c338ee478951dd5ebba9eab0af558ee4b15c5a8ee12295525566f1563b91e7b0a7abf432cd723ea3287a38a1a4e8da8e9523eb123e92d2c52d2757aff215b98b56cadd1cb0d2c59c6ca5c7d9f07)
(br 100
(br 111 (k 7 16 0x12528e8712c571bc9309fd2ca3335215c8a2d2ccd28d215696d28f2b20f251471958a7ca9a7e8f85c92b434650d2be5719d3f47eee1c46726f0e162a5ced1f4fd2183836922a2ad2711545893a869a24fa6e8eab1726089b28cc14987f484c528ca692b50c9bafac5534fb5c9d8f695a3e4ed4d4ae8e496d24ec94a9a9dd9c949562fd64b4d2e7e2c5216095947e2ab7) (k 8 18 0x90aeccb2ccc124c5a976db19a6586d2469e2ccde8fa1c6d855932bb2750e499fc5a94612a94b04b316b07378b528cfe254c12d42d60e37ac4a352e7e57c2672754d2e4da2a534b3455464e9825ad64252b6d5519ace7c5ce5231a9a6dc519febf67316b196b4b8fadc57c67bb94d2c73fa3851eb2bb4b8b1125211622c49b4888fd7cdb2acfe90aec6696290ad60e48458aea90aeca35ba7c51862962a3146c12cd2618aa3146629667f2148b0d68da5c62a744656290ad53e1364ead49492aa331451b046321cb96d89529a9490ea32744ead56ed7))
(br 140
(br 90 (k 7 14 0x25c2c672b0d1c4e94652d39344b15ed4d4fd9e2c4b94f93f4cc636db5c678fe33d1e2c4b94f8a34b8cf13edb6b86d997b70cf58e747f5bc7c28f6ad08972bdb63471a668a6a86711af2532d620d75959cb14ec9c4eb421c4c1205122dcab24ccf16e4999e4f08525ce21c506928fa9f22c3aa04a6a9292a8ad15889b112609629713f4bb5c26d629f6d836a1a9aac5815859b07) (br 85 (k 7 10 0xaf5354714da3b3ca392e67cfc34427546c18fadc1b458da54528e8e1d49f4b8d1274c15bb7c668a88ea589c54d2755e344b9304a0b6d6f2719a50d254ed5149ef6264b118a58b06d22ecdb334fe5068b07) (br 65 (k 7 11 0x16ea31e4cd17252e72a6d1c4fd4d4f8c14fd4d0875195e4b1fd6e32d9f1f09b1274b2eca6b6e7e4e47f515410cf518fea2cfd338fb5c36a8aa085b1fd459f8a28ff991ed419d9455063f07172608c53056edf) (k 8 18 0x33c6b36c314b76f93a33d3f57844a72b727d762c59b5f23e8386d16e5990e67a8c7f6f99b4b0a3aee3e6b86d9fe0e6793a19e59ccd690c558d14491991b52ba2a6659b44438c699578a3ac49513238aa226ab9a09a3450db69172491aea31fdbe254db19f3319ea360a5c1b54519ea35890233da22ecb72bc9328d72628b3315321beb10da525256fd1436da44919f331fcbb3046fa4e67a8c57b6d2e4704795f47182df438c62bca52e45894652a5ccd6785998adf06b32d2eaf2ec58b353e2bc976d9442c4b7678b90feb76f93a668b75d8136b15b966df28cd716e6baecdb4b96c6b99e33cc5578b933cc56f836a66b1668af27d7647d2741ccf13e6899e62966df0da33e66af4b9946693e51976629354346d5890214acd2ed12688a5a56b597665adc7b27c9315e51996cf36d2e6f))))
(br 90
(br 150 (k 6 12 0x344455a39d06568de427466a24591c465a48d468db422471ceadb6104da748923f2968d5466a4248ab427c9783a4e6b99eb9) (k 8 18 0x9f4db5c6333c37851f6adb4852e41d56089b68f648b6d214e85cd1d3b19f3358e53270a4a4499a3ebca52d16d894b44815192790add350db6b895adb1f27e9da43073124aedb475b8c11c52127ea3ac5159a89fa9ed741e874b20e14b6db5d3624ab3b3d075b8911b666a2490a74adada5cca64f871ae4343447d3a9824ed54ad5b8a4ac5155566a93df4838a5c7d6e149a5addae4d59e33c9d28e99ca64f73092ac5155566a554ad4956e93da4b090249d434d49b2dc815199a29ab399f1f51d3f23e9dc1c5bb5e975f0678746d3373a328a1ac441d43535622c71a7116529292daab6898681b4e2b10e32919e6ba26da5b483a530db085bd7ba4a2529aa833ce2b1224fa22481174938e2cd28d212455a5256d5557341))
(br 150
(br 65 (k 5 10 0x16f471555ba6b3b0ad15acd99ea3a5d6e3f84aa5d8b1f1be3156167a6b2b) (br 60 (k 6 8 0x16e59a8f1f49ccf162908c55793a6f99b071be5ba4e678a9cfd1533e3e2dd3b122a2a42bb37e0e97) (br 55 (k 5 9 0x51976d115e569769118ac11825da244fdbe67860a54ad16e93b4451a2ac533e3e2dd5f36e0e97) (br 50 (k 6 12 0x41c3160eaf49ccf28ccd147a19369ab7c5a52109ba3a76af83a566b8c52ee3e6784f9b6d733d462d290ae4b3242c533dbe97) (br 45 (k 6 10 0x18251c7c6099b0728e5bb7c9d996cf28ea48a3aa6b78fa4e59d5952d21839ae20e6bcfdb64ad9e97) (br 40 (k 5 10 0x4795e66c1d2b0fe47c7c44a7ccf37c24f474385d52ca34855618ab14853e6d99e97) (br 35 (k 6 11 0x52e92892c4592b4c51125698a71066d0cb33160e3051533cdf8fae48399acb1275b5a2aa89117d2147d2b6286093a891c490ab4c5a4ab66592722a67c7d21145244bb58a9690c1d7297) (k 8 16 0x51c9f8db02e3eb733c5a54d5799f2733a4492a5698a306ab071b631460d0dbe314b35ba4e678b727cc3a4eab60ca6a2b5f29ac68daa2d1ccf8f8278f6a0d1457926aca96315629115e6d2b2a59fca396f211216093edb83a5c5b9212bc3698a90b04cd839434d4b76f99e1fe4e12a909215d946b91a45d9468923e49e56b124251b052e1f10e9f9266d93e578914846d5b89f2ddbe938b749e5667891515338f8a42eca38f8cd838b95793e6787f2ddbe35c18a911b67f4857615e9148583072765b9563db7ccf18a6b96e67a4f2b153174b128d6e62a4ec18c117707af8a6a8d45a399f1f4b8cc1aae213435454a2a6a952ae9224e55ae6c22acc12e6aa30457a3e67a446fac58a1fcb733cdf12a51533589b690a5da23d))))))))
(k 7 12 0x27ea1a56df19f4f257471431fc9b4ba8e2452b454a33056f1f149535619d9694ed1f9288aced479aa42a2a870716eb6893d0cb6c7d2b5c893d0c41e4e8aa969fc7e9230507182b737ccf86d049f8b78f843c7e8e1956d2460e122952da790ea668c2c0c354913f5ba0e6796665a24c1256a4ae68355)))))))
(br 148
(br 95
(br 155 (k 7 14 0x22ca1aec6b32c5c8379294355d8a56aac55a1c27f5737d5628e56ada4c1f4ad576564ac96304912b42c966afb7d562d596b724a05d27d41309235535b2556ab62362a554aaab2a5c94556ee59ad2add86ba555614951566860ac3554565b3b) (k 8 18 0x115534a5b06b5a36b71455a4cdd2e568da1acf226a1b6c5b9566d8abaac65adc55996cf2cebfcee1aad8c516d32ebea0a970d5165636cbbaae6b8de35d5b678cb5b9566692b2adaf65d5bc194d6dd7c32d6e6d99f732c29d95d535825794d5a99b4b92cfcab88d95695b0495997772d495ae6d35b86597655ddc658cb5b9574d0975bb06be2dc86a425bad45b8e262b04cd226bbb4d9e5353f6dc7c4ac63afa3e9f8ce2ab2b2b4972ad1b09728c639595550c598d9575f286a5a4a8fa27775b892aaaade1c9292e8a91560966506b7570972cd5a6695f92a27772aaad9276724aadcfe76df09caa29aa7f5f34d2d86ab636cb733c5bddeaa256762ee67d54db2834d4b53f8f856eaac2a1b3b36e8727))
(br 105
(br 103 (k 6 13 0x51d1b44c4b6daa6b0b1f28e8fcac96a0e8aa57610b92254da385ca26a6d1ece486ae46e4e44d6d11b9099aa594ab98f8cd83d54b692d8f94749e262ab474b53583b1493a770d2ae8fa0f25) (k 8 15 0x1431649f0b7af847d7d562ba6695b579d94ba9913bb886adc9328753b389f2c4b32dc59c9444d6eb91265993ec59bb7c2955b535155dd676f966af096a8ab95849b91f5509f9bb144d57262cadbf47090d56aeb3a8643722b98cb5366e0cb4bddc2c6952c56f4d16ec1a982c52e57ddc4dd3e585594950d52cb15bd34c1af829427e42aca5eef554b42deaa62b04aad368f1f21a9b91e21aafa6e9718a5aa94b3578486aa5c92d86ade3f271366fa3e9bab62aabbc7d372bc10e952e68693a6e23e275f55855aeeb3abf4355d1bb58af5e44a956c5584579beb91615ca1e8e15a58e444d2baa6891324b1569044a8f2649647111e895e4a1a6ea3d848fae5252829a976b595fa1c356f07))
(br 100
(br 111 (k 8 17 0x15d4b4cd0eeb383aab4b12e68e8712c571bc21d370dd5a358ee930972e5591eeaa5194a54812e83db4913352da1ae47d58896ac448a8d2144d8a23689d7d4b4fc4dcdd072c33b9284daa4a0a42ad86a7c0b95899aacd0d2b47c7db6ac20c64d94ab92a6aa47d554554d4b5a2296715b4838684da0e43d7d3b92aac22c9b12e5196260a1cb9a38ae318de3d89b1ec359363dd7cb0aaa54a1a56dacaa95241d5a86d1d3ed71464ad3747d0d3689b1884dd5b694b50d3193e5483bb450d2b69a172a32c54b9f896b14d1494a0c34ad8a982b7) (br 107 (k 8 15 0x5193659c7c4f1bc28e93a6ea32ccbe4ac9b8f8de3fa4c12a4cb148d5196a3155209318cd72b66d5b0628b146669ec4895246a6ebe28c7f22c97244a1a6a58ad4afaa6d628c8b2449715ab51165a92ca962c6b11f4ba7f4b0fe4891654a6ea69f04d93e8fc344fd2e58b456a5192a28d8244d1f5549f4955225aa91755d1f50d6288aa8c911223a932b55cb6c4f95a46c41a568d9ec9b12ab311b155192b46d5207b4ae3e278df0d2973f2ba8dc9582b7) (k 8 19 0x2868db6c9312a4de2651adc2dc93b386093eb22f9b66682fade6f3f0db235215a8c125d3f41d6e6f0ab9d9262ed3f28d6e7f18236c93226b73346f839432cc4a9b69096a66c1cfe0b15bc355b50d379fc9c49d563224fc291bcc127ea386a4a9512a38b44c50951e4b54b966495827d17630507a98c1afa6c9f96626a5ab95b9b71f1465498255c5d99a7f13c6f83837c1e8e304608df079394d15a41aa4536be41aec5852a38a4ac134260acc11a66aa2951f4d12b56d32eaaaea4aa694d96a83078fa1c254c526d155d95a5a95218328b21505374bddd2d21a56a4ab6aa34d151a0a969bcfc26e8e5bace3e2432d2347d5344ad546da2658c949d956c3c3458871244b14861a5997256ad456aa4a890d2a562434b990b360e9f)))
(br 90
(k 8 18 0xa1d356d0db4860e32e3e89cb46b8a32c69a41cd7b684b9aea3aa8d78acdc9b8b76b99e46d2c6b95950d613367e50e3e28eaddb561838a9089a392e912426db0447d46359b6d1aa95b54d59584609134892156c8368d570e41c1e6aa9fadcaab3c8f95edbb98aa8e24dd1c67a5b2741c93adb4d4d483d0d3fb4851d3f83a3f7913f8f227632b6898c8b6d134890747cd720ca368d56be19f47166536ae90a5b1f14d5899b3f16355f2257d1f6da4307a095f50d7b16e9a8de6db5e970d035ccfbcb6ad49944d58467d565a3e8968faaaa3edb33eda0cfaaaca9aa0ebcc859ab921a5856d8992b50471264aaae64225a9b9552ec848aa0e4b59e6bc4c679aea368835c8f549a286c4c791ae5795549d9f2148ab441ccf6892229ad747c36daf0d3369629ab15654b3366f25)
(br 85
(k 8 20 0x4cd4d0cf939614ce0e6fc340cdbf92b4761d5f12260ced27839bf5515e29a9de1caad1d5f4fe0e2c45f335216fd0c51e7e5153f6782556d20eaaaed1d5f49ca3adab2abf454fe0e243555869b1f30e9da4e8fc4caaa725da76346df8dea31767f14689b043faa45289ad748d4b5254e5823452532e9a8aabcb34fd6e57ca332c323530af51d7d21d5996167554b6f6b78f8971fc6f28e51c91bd8cdc8996af4fe0e41c41d62cd2a4a320eaf4f88326ab92b42e66ab156431a51ae4adaaa5b210aacd572cd6fcdc4554d4b55e9f94d614b312251cfe3e4f868b0aa6cdd6126e2ef3741d545ca6f434ac556bacea9a66c949f90647e4b0d6f93f51ca3aaf1f0cda3c4d9f4b11396b0aa28b72a4991764fa24cb2cccd23e6f8c12ef214b8df52966b299ec2ae6aa17666d5466d855a19ea6c7d574fc909b70737e1b41)
(br 160
(k 6 11 0x5d567575215351512e47c54ab6afc1cdf4e4839bf438691320f0db09673349720e6dd855b2964ba434344d732d)
(br 150 (br 65 (k 6 12 0xaf93e608b7578b1564db9fa670733cdf16e9dcdc1ed6e4d8ff1f0cf57c66cee0e6f8af28ccd9fa262dc579bf4727d3b9b8b5abe3fadc9f33e3e8d) (br 60 (k 6 11 0xad2e45c9be549c447d075cac286c84679722b4b933d2e2e42dd2a3b93ec19b6974857691137628aeae6da56a1ab1) (br 55 (k 5 11 0x3163dad65d996b724c5d96244a7c83b6c65922cf0752eccf608c526cad488b32b4a32eda28d) (br 50 (k 6 10 0x35d0e579be3dd1d3b0af6b95a48b3c435229f0df296931ee8e2c49128f214f84fc1caa9a2df9d8d71af3f41db62435b32d1f5359e97) (br 45 (k 6 11 0x35c8737ca594bc595fbd996b711f37d6f530b73f82452a66a270747a7e6fcec5692247d2ecf0a52a54783a4e35e7edb) (br 40 (k 6 9 0xe25cb048916f61153211729117652b4451d352950e1eccb24258aed6e163214f99e554d1435b697) (k 8 19 0xc1176d11276d92699a764f8b35356e1b6d72de7e50dbe67887048982955dadc9327c28eb71ec9f4ad642deda68a1ab10b7a3c8468a1a2452160b6e0e17665adcb58d64dd1c9333e3e9714d8f9439f95556e8f4b08d4f85692ebb52ccb5b94b2dc60922629a28da38af27cdf9dcdc1ac9d93ebbaf85dadcaf56c6b33ee628e4b1ae961473b18c9f1ae4fa767b13ebb0dfb5b16a5adccb33c27e0e41e7edb4b8cc2e4d1254cdaf8cfa58ad314d19b883de4344b983943939bf610839ae914aa422458a689825cd54628a5a4521306aa68cdc2ed6e2ed3e4999f1f1354ed3383a7e36cb1938c18f99e6fc352e3d0c15b572448e24858a44e1a2e49b2ccad2eda21be4f8f7471163da4c6fcec4d8f65d996b7196cf36d2e47))))))) (k 6 12 0x52c52ea6659769f1223c9621ec5d27d4659d591e49f2a5216585997caf21e5626d5d6754da5adc5a55db686fcac9b56d4baa9695569b4711a28cbaaceace36aa92a2a112df27cbaabd2741ebb3b))))))))
(br 154
(br 103
(br 144 (k 6 11 0x17260d547125ac506bd2d1b839bea7a4e49d7e49da725083838c518a5cd5579a385fc6d3351daf19) (br 168 (k 5 11 0x4ad4721a928a249d255893b51f06baab251e96d3504645735a54b92a9286840c954649da6bf) (br 96 (k 8 14 0x17cb944d270fa44d49495124652d25cd362973392ae16a69c4d7555d1ba38d32d52d5064e6f9555251915e52b147a55c2ac6fa3c644396ed31414ed83938eebf25cac4650d4b51544e7e1a7254552d44e9e13b5369666c645a9a63bc4e8e434668fa44a1b5583a0c869722a49927ea32bc2d8f645a0e32378a34b8a317c4cc4cb6d243ed5458c9489c34b95a89728c8b16d8f31ea5cac60e968dad6adcfd332569fa275f24a96a2a99d3cafc9d7ed7) (br 160 (k 7 10 0x62eeb2b5649597f1b11e6bc4c8995f8daae35e0f4914f89a4eaca0f552265f99d5252b2265fab3554e8b12fd135d6fa4fc5be964e627471aeaac1eda4fcdf51d2b66c645190e6994f4aeb25f9576693f54d4741d2d4ad15c893f5ad4f51e270d) (br 56 (k 7 14 0x1152378106ba56b52b562c8c945a91a5592e1b1b6d2d133368e2c8226f266a1b4741857ac45aa5c2d5629d16243a26a9335ae29666d1e5652c971628999b471644368e8316251e268d8a5ac5139fb5c515693351352e8f2bc88d719b47c0c642e2815aa5616a5c902d78c86ba572546562bf) (k 8 17 0x2249d56493e04c0d2c2d483449732d25c2d4b3448975494b5cc64838fa44d5a869078cb4c29f1344af249d57a492b4b4998687727e93a264a27e4cb5cd38c8bca2ab52148b25cd35cafc22c9d3357e24ebfb98cdb4a964b9a62b289ad4a534e3244c7921d7516abf24acd5c89734d392dc9d54f445a9a644c5199b2d17e89b4c5f96719448bf25acd5cf044497e96af249d07aa8fa16b554b61a2264bb10b95f949435a64344e96a892a4b98c91996e8458d399285bc4d5753d0749c93a0f2520f0d69816d3386a5e5a1a67d06ba265b0d5a85ac1c89a92629665cd1c5fe0e1a64388e5b9f48f434c5a3a0c44cb920e8eab8b555e7f3916b46c23d0e9da9757a3cac3e9122e52e3786b16c7b41b5e3227ea7a4eb52757eb1))))))
(br 107 (br 109 (k 7 13 0xaa972c107d92912b12aa5cc843052154431ac64a868a9628a35cb2429f494356b4124a90a2a868a8a9289d7d415555b9390d22527a79255554f50e7ebf143afaaaa492a2c61a4fcc64350ea6cb4a5a365042c4c54ba7c375bc4f1064ba3cafa3863304990e34d2be0f4bfa68c64cac4b699aaad067f19) (k 8 16 0x51b248d25c90a3248513c18974388cb0296ac4abc8551a68bf1194548745a563d936810bf3363296a2695d044657b3d8972265615eb54dac49ba9eaaa9283a9699a56a097e86d46be9f25693a2649d21a686fb24834c8465065d5214ba969bdc4a592e2b71b5d66f831074fe3289a575f02263f50e32b53252d58b0290aa34d4f85c982599625d91f1913e4b9be5dc6c64c851343d1c51d0ea695f0b46321c58a434d2bea690e8d1be3210ea327437e3695aa426cfa38a1a2752ac1648b157c8dc4c4ad1386aaa929442d09f5898c56c856a60c6096a5191259cac4b5ac43c6d7eb7)) (br 111 (k 8 17 0x12b040aa2ad649625788aad7431715459296de5555c88c93269ac48ad458a1ab92a2b4313ea1aaa56a5a8acdc305512c6af2b55d7c49686aaa82a592524a4cb15559b8559333790a5a326275313e1465588ec92b42e4b3408ab58aa290a7e6e15a2753f374b92124a90cde9e4395553d139f864a96596bf254546495b45481306569cc6555ab881192b1544c183cec588c91eed2c9aee5062aa686d5a5822ab25485152768aa43432772bab8a6ced514545a4c930515535559de0c4555a648529ed7b52d3f7722b539b8a297f1b09ea0d2d6b55caaa273b9fadc96881504c10c54f8b9314ce50d92b10c22693a51a8258b36322fecd0b721d72bfac54b09f1ac87a58c946563691418cd163650ca18cdbcc64ad3145585ca64ab9ba86a6d564347) (br 95 (k 8 13 0x15f18b46ebf571195a55fabcec2aeae3799cdb0cb4f97750d576da5c49676a8a825046755caba2a834cc4ccfa2ca1a4ab25822aa8327cad5aadc5054a58a9a325829f8326bf2b46cab257835b95b2e54913360aa3552aaa4c352d9d8c154541282bb21ac96dc9c28cfa358d3aa91b56e8662895a82a355ccb50d563049d24ea315aaaa86b55b88da9b792f26b2b4adaf32529a89a57491925da4a4c95e5694da4accab8c16462b43256648af5593e5bb14a697960ab6a8d567737) (br 131 (br 100 (k 7 14 0x1b6909265f1566d9bc172b1559266dcfc8989726c9d304de5a533162b59fadc505516d92a9096e7f0dab4aae1364ab047921497274cd2b4de13b415452167cfe2542c9f4b31c5435e493a4a8ac34ad2e69e87282a896299a4245541145132052123292ac56a2d53a17256ac459c84bca2b51669191c50d314ad235529f) (k 8 15 0x8f10d55abc8d2428da5ca791ed305b90e4b9327d1ac5a55334ca9bca3e3219aaf36ca0add1b868b525cd332c90982b7182afaa87d5ca0cbbafea7a7e1fc8f25ebe53c89a428f4fc554c590a66a2abe8e0c12c6335f25d3719a4a962a8aacb59d89d31440a54c12826098b1348457abe47ac56e2d2a2a423fafe5167f191732d16290972b56daec1623f1a6635ba76438b5335212e4b155ab49da8e4950d48515559152aebe24244aaeaaa09411331261ab14865a2e49917262aa49d13751d33a09025893790aec368de418a92e642cd8c88a93a811b7414844793b15e92aac513e8772bf7f54c2ad064d89ac7cb52586ac56a9f)) (k 8 18 0xc15c4ad2e5211752acc9bcaae15f9fa96a3e757f16260d35578c95a2c54b0b63fd6521929f549182a8a8249541aca569691b5fe2690d5469ade8ca5aa3a428ad0c2c6be324c64855613ea31fcaf30676c50974fa7eb31492e50d315821775f2b54a5550da69662d464c95379f89ba82ab2d4d32cd5e2d539324fe14dafd5496c34b31fc69abd0e16ed34b541478c5434ad292869fcaa9b73f23cbaab26d95a90a665aabd2f27))))))
(k 7 16 0x92d7c2aefeb3cfc9684e53355abe6513e32a0abc5a841956b7314d7956abd7cb1d2caf95262b264a2ab2d32626182c92b6a1cb62a4368228abb2a4b51622c4d15dd34cd0979f854a5cb73f84f4551e2c53f2d8c86688350d6a9f19c771fc9321c6087f27d6ab78d8274cd3faa2add7c5547d3152f3f93c1c2cf1b5252e27c915ba26065a18a68db06a0aec8699c52a7e6093ac912d86a464eaba9ebf)))))))
  · exact (br 134
(br 136
(br 131 (k 8 17 0x13b565212b31d17ba399e25f29224b0ab652aa52515e56976d126e763464e344974ec5b99f3349dae244c12a4df29e999bea166cb44b5259d9ae4863b41093a766bd3c5bcbd8249cd15492f2663eaac9b06755a7cdb2ecd7668a3aaca3b5d1d6fb2427a96b34a5a3ab28e8cd0549823adb59b475c466aecc916227c6f3259a9eb5c64c9e6615957a66a5a8693cb4a5a3ac1688b6ac658d8347324a3b5d1d6f935476831912f33d165255592a8219f494b497a5b25939bed3) (br 107 (k 7 13 0x2ec5eaa4911134495294922c11256796653d25609764964e6fa5c4ee8e4ee9e67a0c2c4a52ce5a488b39087f2dc9f5489b14aa32c44facd9a0b737d7c37d3d8208715e8e49a16a930496a425488da6d82b76fb244d4b7a0aaa4ee5a1b645b05393354faf939495354ed33939bebf2562b3474f5a22cf6d1c57f152cf992b3d1e66a0941a49334adbe4ce4f19) (br 111 (k 7 16 0x12f1574111ba392eb3cb4bf0a092b8cb3c515087b69956528671dd665f86753c595dd631514a50e3b8ceb1a9f2b6092228c4cd0eab0a155b04bf64b343046094a892ce9625c5b98a85b057e28f338c92f699695dccd48426d1230b059268c744f8b4a36baaba0ff5b4cd935a65b5f5b85ba957715e5bb065e34c99a5f2d53d9f13) (k 8 16 0x69a5aa50c9b49a6bb9521a67d345831319269c7410ca397c5be4d8516f4b5594114760cb54269966af1254cd82548db4ed5114a4b9764e51329582d1152304b3508914b8c125d56af96899b04a9065a92871c66659abe3225e58a2690c9492abc8b69c9cab8ee9696e29e8e92299a42872768ed9c69a6a66d5c9dadd820fe8755cb75982dd8252a5b131825dc751223a66b04972cd430cb9caa29d9f4325829099a96c9421d2142d8242d4a4b8ab59d3c4a5825199a304b3af95fb9859b04cd8ccce4ebf051d2f90abd13295424d4a3add82668cd19aab29552334a52ac772dc9d99b4729e294ab44da292c9e5a4742b4a593cb52e2aa8ea26495214ce4ec109544d4950a82cd5f8d11f5510875de66a0b35594749c982292a3b04a933667278c8669f4abc948b0fa2a4b192c9da6cf))))
(br 140
(br 147 (k 7 13 0x2bd5f2ac57d5f872fc5d4389972d588d7162c96090f5086d962b54b46ba1f5114ab6b05a3292b61496094381634296a6a3da4a3d4464a8ea92d2a8b3653330b75fd6d32c715086dd6d6d253490976d9c58236ccd64975655494e5622c4992ecc9169a9a8e5d4bad9d7fa8a869c93b9eb046dace5f9629ead4bfab665b366627a9cb4ac6b02b55444a6da38b05a31d) (br 142 (br 102 (k 6 12 0x9f2bcbf59ccf19c504ef3f19e87ad74709fad260dad06c4ac22c471bfa92d716954532324a4ac56b070a48e2ab2cd8244992df) (br 90 (k 7 16 0xfa89282a4ac38d4a456e82a4cf4589b637eeec395bb381f67ecf37d6e50d3f8390737d3627e8317d3343daf7517e43cafac6b3cfc346f2a0ac34728fb528eb1ac3a341858ac65fcfca5304cf2f28f8ff4d64c5fb689b2bd4733c58b5cdfa48b7ad8b726d973913d37c5fcfd076094369) (k 8 16 0x2f49e8953c8c33906dc3c491a2a327b3329bbd60826c7d4494ac1cc9546f8a39f887ce49ca8d83a5083525624494a4a86fa66892daa4ca437d334493358ce5826d0d19c95b58e8294afa282adce6c24e67a4e4a3a4e34a5a3e6ba7e6f88f99e879af33265071294cb44bda6687b7d837510f4ac2fe7e95a1edf27ebf9554e6daadccd820c187a7f3341d43690aab6b4a6f489ba850e82d1b0e4fca535ed66fc3c47da21348356c9550d4da0a8c95a7b69346636fe59eda5b4aa1ec391af2bbaab733608a5254893446349ca530f5ee82525321e4ab265a235d3f51e66c136d442fc972bd325091f286662da2aefeadccc558da51e6687b7d8285))) (br 157 (k 8 19 0x135097678cfbb96d5786da5d9b2af4bbf85192e3fa2b7f27d7733caf62d0652c9a9b683b792951ece2ee9a97f85d5ebea4b5c31a96d1d9a528a5335339a96760ca8a2b5952ca48b1605415a992cd1c36bd5f162c0d2ccd5aa67356b89ca94cd85cfc8aaa22c452a8e64b36660d23e94ab1142cd5aa8225aa8ac559688b14f54b1824527a588bcac4c92859ab514b668b1142cd5adacb0b024cd828a9f48aa666a0a196aea4b5154dad4c109f5ab35b70722a9a8bcad4aaccc2edae5799b2916a66c2e7ebf) (br 133 (k 6 12 0x95559365796d51b7c43afccf27a9693d4b54b8fade4d52d54521346a6b39394f535ab95759e36346b3a0d490b19c96996db437e73775668e4e656d7) (k 8 16 0x10755d0f4acabcfd4b26b5f0ab5ccb550aa2588abd84af96aa12c66b590df55a4cc0ae25567ea4aa24fc5096335acb3cbca6ab693541d6a16264c1e675316d9aacf4114bb0a5a58aa24b4b0ad4b8ac2df2c2b8acea5a5ad2ccc6096a55d0f50da4305876fd4541b6d1c9f95721d07af887ad4af41c9aa3e9ea5aa8b7e8e28e9fa650720eb5a993f2fe83631478795e2d60edb1a24fd2b2db3307b26e7e99d4d3e0c6b128cbbcccdf0bbb5a966fa66958d1c4ca56e159b5cfcb5ccd2b2b25492b4ca673567858db49ed8c21da23cac2608c15c4b15259a5b54b2dacd58d59a88b5db49b52d5996ca68e0cdc8cd48aac690d24c09814e66b6d22b59a09355052114754e6b1f16da5c3c8fc6c9a977a3a82a4ccdb6d7)))))
(br 104
(br 133 (k 6 13 0x4753b033d9692c9d4f37cd79c94f4ec92a3e94ab2d7a59252768ed2e42b502b56a4fd57392d3519382aca59c95b27679be14747e7290ad5af2d1522a4912ddae35dbec9) (br 142 (k 8 17 0x16e3fa42cf41c26522aea52246824e44ca7b4128329609074bd27908c15d521aaaac4fd4d4e52141c9ca43412f3a55b84a67e83adf1216e97ce529b68a7a0f41a1929575815c5611af5941c112a32c67260a7b41afa4e04a4bd4b23edb182a3baca456c83948f2bcc86aab518a5d9be25caf28cdf48833e8e9ea5f271969cab743122c5908b6ab692c9cc51c5824bc51d3394a732750d6b0f043adcdf0a6a24b15bad4bb9c851cfd6322c319482b6a32ed6e2ddbf39488d737e42c9) (k 8 16 0x4565a1fd92d741c2be824696a9699e648872be1e25a8fadcaf33d0f6f90752d3f47d1311a44cb154913297595dd6e6dad42cca3498aca8ca95b9b6c92d6ac8c56dc3dae32c6ddb55b2dac10cba3a7a33c6d996972ae724fec2bfa0e36d0733e872d0a92dd07afa3e28e7ec915b32e8e24452abc872a299b5d076d855d1d3d4cd9f0f9386795b93a2a16ab136e0e12f6d584b54ccaf95641a8e7f2d20e60e7f41107af8a314648d7ca924d2741e7ec952e77292825a8574ad94952ac8b528672b741c67d56156b72a4c541942af1252536d50d6e9b9d823a8454a5b6d0b4aaf415ba3e67aac1599c95a95d056eaba8eb51154b56ec943c579beb195a95a1e47d0f64d7c64b162612256abcb733c245132ed82449669f9438399f2d266678b34fccf96ce4a3aaeaaaa6998db9cc3c87c84153294856e87b264f2f)))
(br 100
(br 148
(br 147 (k 6 10 0x26c972b70eb743c4b9369d96e85b5c96a0e5253f51d3b42dae4fd3b5354932d7e16251ad56f5d0fe292c128ccd5f9ae4be0e51e1f33) (br 157 (k 7 13 0x9b28ebe27b5c8aab62eaaed7c5aab32d5060e69a7c41d3f47056546b38c64fd7ca09272d52daf3f20ea3813cad6b946b59fadc1235f23543314a92ed3e1469b44cad5bcbc334c197a5a5052d2eccd2b67ebf) (k 8 19 0x1774fc9996d17654d8d3f070d34fc3c294b52b5260f23a8caa95646d22c591f4a12b5562a489294b52b53e4fd46df15f3fa6a1de16bf10f34e8243d6224a99adc31a16bf16edf43d82266b737cbf43c5fa1e0ee83495bf3948897946b725c1e69697946df1b658c1d0f5a92f2fd0743e421a660b7d0f2fd0b66c7441e7e07b22cff5f15aa927ea5a3e9b16290b141c6c258cd53e304ad2d44f926a5a6cac893b6aa458ac735152c5a384891f37d36c11fc4d8da4693e56a42b516a29a8c95aa56e1fc87a3eacac735315b647d6755d3511f9ccae16d712d2a4c14542d58292a5b1f5b94b504ad1dc8751e1e09f36eaec396f5f1bd1f43dae314b72b57e13e52d5f4b51f5ba5e5516ead15f52d3e609adbf13)))
(br 144 (k 6 10 0x9ca5ad728f2724e488614cf1a1c96235d8b1d1a65bd045fa163163a2eccb16ab743c60afe4f2f25ea39a696a4f3b) (br 160 (k 8 16 0x13f4554d1f4c197adc5ba1d0f095ade5ea9b7c304bb4b4a39aafc5fb6c54d5f9fa8e28f0f978ab51c439526091555cbdbe57cab91511c6343cd57ecd13e6d96e44cb1113a396e6db04cd2bf154389f54cdb16866a2a87c18c1334b5b889f5c4b736cc62d4c14e532d705acb515494c18397e0915a8a6438fab710e5bc1e5f3b16e838b1089185be9116ebb34c35cdfc0ad672162b516a3896279186ba4ecab2646b936a1913254a32fc4aa26add9d6e892bbb5112c192a69b23a116e4ca766d8e499a769c8d72febab120e6b9be616094737c9ab5c2ae6aa1afd9b1d) (br 172 (k 6 10 0x2d51527e83cbd4d51c56d77455356bc2d3b0b166c7418a30e452231591c088ea45122d4a927e97a46c22d459d845aa25622a54339) (br 176 (k 7 11 0x27eadd2cc0d7c97a3a62a6b690b19aa172d0a96b84dac4c55e66aa38b15e6261669fa1f2797848da45baecd32d4879af5b1765aacc615a1448b742cd31871a21cab58b063a25a9fb5d271829f97696afe7739) (br 180 (k 7 15 0x6f8fa5aa4ab714d57d6e9f43cbf1255ba1e3057f2758d4f17ecd2f2c0ae25288130692508a166859582cccccb593cd4254db2fdae66c2c3147d184245be9996b819c99a5088938292e859105a92a66e85129ad25831d) (br 184 (k 6 9 0x4e52d51c9692d4e65ea3c9cc0982b692d30672d724e6b9b6a9a8ecd2ea8a86b97e97d7cd34b6733b058ad4df6b99b0b) (k 8 16 0x32a9a85fa5f5f8ea245d66a8ea9a6113ba6c5450ec45d6969689a92fa6a3a890aff06ba9caea96ac49dababad949aa171560d2457c996b99a49d1324f399794b3355529250ce63ba1066ac6baba98a47e2a026db426c4d3b609238d0d743c975a9165b55d43e4ab112f4ed2250b15159ce446b99a2da8a92d55692c16466a5552d9d84e461646be87aaac18ee242de6a939ae85a7614d44b0444ad63a1131d4888b12e87ad5620d64092eb16d58d23adf557221533353cdf50913294cd2aaa696b351356bc2c2dc9f35d6ac69396f89a62c7444d2f4556b3ba4e04a6aca1bf3911f9cade6a6da8e4b52b182216a9e06724b563356b858cd59a122a4cfd5751c6badd2f41e7621e1469134cb510f5a9a6b1afce63b79))))))))
(br 144
(br 84 (k 6 12 0x41c5ad644f95e6f8acc3d9e5b8c5a3c4c87b5c2dd335ac9c2b283b4d636690f93cbc97a8e6ba4f3b0d74eccd5a86fabd3b69a5b0b) (br 88 (k 6 12 0x97c2d290b751d82ad9664b81c50b6092eb56ba0f4b069c1cbf35e3a9d8cd97d04a1a4e2871d44d27a3894c9db61e4a1628c597c3c6ba9e89a772d) (br 76 (k 6 9 0x89b04b332cc52aa8e94b42d2750ad493a168e9273165e9dafc1be5fc753ba193b35ea34118a60927546526d860c76823165f0f) (br 72 (k 6 14 0x10f37c6fa76974bc10f94ad63a66a4f074544cd41256a2d0a92c6a72628df21f1d58ccd35c69a1f27948a198b1d33443e5262c9e5e3346bd2d2d8592d49e76c1) (br 64 (k 5 7 0x24f2f42c9eaa262c744f672bc8927d3345799a4d90f41e3a634c54565e49e76a1) (br 60 (k 7 12 0x20e5fa5e504bf34cb51a59f1d21f2724f3b0c51a59e8ac4c879ae46893ca4d74bd3b34889ca5414bd3b3e989524a0a1f290945090f388e469934226a1254411c652a4ed451d33506d264732c4a93513163ac1) (k 8 16 0x24ca45910f42849164da5ec74552d42c8927d13b3ea928d22a16b1d42d3ba494720e87c744559b5922a67a1ea3c4d3b0b5879a7272821b65babccd1f56a44dbe090fa999166f9242bd6a254569ed9a8a966526d515214c10656089b1f4515a90f42ca45aa2a60964499ca8442d9a4395936d4757a7693a262faa399a498af28d0ecf2271519a439ecb249d3b475139c9844d89b2c99a43d3b134b55e5151795aa1f293e9134ec41d251a4753b3351318493a169dcf5151498e8754565e9dd3c66a7689dac97a7696ccc89b7d42690b7c6a2a628b521e89a7715348b5214cda49414b4d337e524a45928249e1e698d32d4d2248b2506931d08534b358271)))))))
(br 148
(br 84 (k 8 19 0x87867cfd2b4bd1f43ec757126aba6a6719e87a3e8706b5295b8714a9ac1c6fac62dadf4ce1e4c89f33d6b470df33d1fa0925264df2824cdbf6d8784193e48a1e56b7c8b69848a8edf41d6b7716aa38b558922a8857b7cb550d6452ab233d5f2b51f10e56b7eee16a99b3cdf4bece13ea9a5eb995b0f15adfab8b537d6e09f282cfb49414d54b9c9846099a9922c5bad575a3c4c4b95e2b65e5ba8e1479996b2d83cec25d0b44d16999be05922431529130c68f411c44fac4912829e9462256248add0b5a88b56c495332d6562d6b62d93d45b3e1ed70e22dd2219638ac32d34d620cda3aa30f2de6727) (br 80 (k 7 17 0x12b2454741d0f11f41cb536ccd60d3da091fa59a65fd494bd7e5acc534e1f1d26a629a64d95e5f88fad56e17a2aadc8b6fc4c396bf2de5e17b2f67a8e4b60f3b0af2fd134895b1c61e4b4d319eba0b3559b6adc3cbf99c9c26caf5188b6994741c5f99e97a8e83a1f1d21f2716e96c4d6a43caf41d9ab1) (br 76 (k 6 13 0x33487ad4bf5044fd7355d2f49c93da48d24e46d557e22641a6c8da08552948d3151d2b72787841936692949147449d0b4d5ae4da256ac1) (br 72 (k 8 15 0x35ea287b1b254cc5b936b1a266bd04a8a835d28e34d4d358654b8879ae8921669a94b1a5eba34c7d506dab521ecd01da26891656a4ed5949e0f2d0a237e82aa82156e1c55f4b5556a315a612e4aadcd33157e2ac79314d3554b587847ad52d34d0f16e629a687afc4d8d6df899130db5ba16bf0b15b91a85ad50f6b85f8ab3f0aeadd6a969a65fcbc96c1c96d1e762fcd743d47668d30bf2c513575123e90f38ad4214cd2d61e5fcce4ec1) (br 68 (k 7 14 0xd310f20cbb528d25d4fa4b93626c9728daeb50b5528fa8533416e7d1cc9b37e262d2bf16b555043037559eda8983220cb4679b70f6b867d04bb2aaa0afc859ae41ad50f8e86bc3d2d34c28c6f2c49b4b5ae87ad64e2cca326d9ac1) (br 96 (k 8 16 0x418e2b525e95976bf16a5fabc9c92b97b3c5aa974728e16b479a9a662c3c2fd0f52936df2aa37ed2a09695f97b5a5a64cd47694b6d04d33161e0b7a59a6879c56b1d1b614631a167923485ad4aba7f695f8b70fa26ccab5aa8b70a32356eb5a08859679fa3f6d44e5a56c2d51a62a6acf26a62b6e1ed7282a591d4b4d32cf4152e7e18ae5afc5756ab79788ead45acb60e296b50715acb68f3b19e8397e33cbf37da634e1ecd25a698328e2d72c2328e30f5a85454d51ce236f52b0c3d4929259afe6727) (k 7 19 0x10f34c5c53f282c4d3467a6a3da8e87d64b228269a94c0874750d48596e7dbc8cfb092e09224c8f3c99e4b9943d184a489b2c86a6d1d44d92e25c8f529c442e96a0a4e879f6bab510f2b66b92f4b5add41a687c752744ca55aa660ca3ead6ba8554441cbf26c4da6a858a51a4e2d75a89fa0eadcee668991622665aba38ad64f2d041ca54da16b596a8233d6721d272bd0769849b4e1ecd)))))))
(br 164 (k 7 16 0x12f47cb744d3b16e9aa76d725ebba7e8a93b09121e169da6b2726ad70c52dd225349f1d55ebe27b2744c9ec7535b4afc5aa6a2d63a4d6269db4c49e5e9aaa355226938df9a85a97d92c9e172d08d26495225aeb68d76689e976a3c4c5da8f4f97a7613b9f9be8f97b28c9a9ee049aa7b69276a1d763b41) (br 168 (k 6 13 0x12729e51cc0a5ad758d3b0d392a67279ccd44c8bf16b50afb0f1675b9374134e721a650a6b4b2fccd60d674f499b4c7428d275fa5a69aaf0b) (br 156 (k 8 15 0x3152728e21cdf2dc8796ea5d1e2619e47db65bafc67c3c6daa6a39365bad5ae0bf5bcfd57256a5aaa96b5d479d94756d570872ce1eaa9a6adc94992d451d5387913aacce4f35037e8296add0f0dfb6aa46fa9e5b8cf2de8f35314ab8b55bb4e262fc1144189a5b5356a99ade764b4d32d50f51c879565a9673393cbc31495979ae509434d499a3e2567b5f24e9eda57e3421c963352b6b692a92c9c2da9a6f966c58786fadc9b1354496e35d364ce34448724ab23a116eb106d9566a61a08b513d43a4f0f69c742adbe5ba5e4555747c4cc95ae25cab9d91f21c97cecb7048d2e9e57e3ed716a53e4b275f85aa4b2724b3b9691d49da70b) (k 7 13 0x1ae9a93666c745b47d3346ba0e41c955b8a14dc751226b1d9eaca0bb4cd4744c4c26d12cd97da425ab713652b4c5296ea3cd6264d49b668cd6b85b95669cbe777904f63b694566a35ca14d91a990e64bd81454732a93609b4d4b7b4a2b1352851e1f2f25f1f0a3cbd5650abc87b3d9a6ba76a9))))))))))
(br 140
(br 138
(br 133 (k 7 13 0x2bf2b4e4c95c87719c874ad9a4e55edf13f5c94a66b3c37c9ea5b595c86721da761d5e494b537d9b0f0b5a29a29dcdc649729584b9726499b251f44b96e4d91eb5152d116e95b7eae4d5391354e6d64f64a68d2c9a99aa5d5c6f8b93264a68d0e1e4ed8168c50ae3955142f582b894b4ed45549932527a43b029db466ed7) (br 148 (k 8 16 0x2a56d16a6fcb4b6b827d21ea8af4bbace43aae5b8b3a9aabc3d9e2e5be8393652d145f846b249f6faae2fe7e678bb27cc936e0e41d3f37d362ecc94b54b3b05796a9f2ecc98397e26eaba7cb76f85c60e95a7d9e15f5791e5faad732ae9ba829f14b438eecbb0e83b3c83a6edb87c4c2855195b36a59365c4d11b4a08a960aa250a34a1aa32d17eacaf6762f45998aa917ab913e5aa8451a26d16782f58268e249f97eb39be83c6d6e2a26d0a56887a3ed34378c15a90f68cb4a09a25caf5b6d71123e9355c8c91bc7d264dfa888d99ea9264a49b6648a2b91f682197074dc41a0e9b97e6789f24cab33caa37e1e37d924edafb526e2acaa1acd767aa65c6779f17b67aa655dcc4f92667c6d422acdb33c67a8245932a96643e912bd0890dbcfae67d999794cd324eccf6fcd582cd) (br 154 (br 111 (k 7 15 0x5e966a1504791c481021b09024f59da098127b4164481c6a72b918ac912b46dae35d3657a8a26e99a566bd7d3f89adc193595c88719d074dd9aab0c5649435c90755d372b2abae2b18ce64a73815086ba564ba84c9d885ca07222665ab5c6758cc94e58290cec5ca8a43d2b668b74ae26cf) (br 160 (k 7 13 0x6da968d07d5b99e9d2f53d0a92d57265a92ad97a4e8a4b5e7b591539fabe9e97d5853d8785b9ae83d7d535866f132b6b0850df4face89bc3cbb4e4a1224a93253a284d708d1b5164cae41d2266b9727d5ed148f9578784f6e75f6b844d8254b5cc4c3d9ecd) (br 153 (k 6 11 0xa5b3cb74ec5d8cf2ff3b6bcfc36ccf6b95735d9aa2c7c5da8a6b971097b89ae64a84c19d8d767aa7072265154b5dd5383b2e4b94b36daf0f) (k 8 17 0x21eb92bc43c832ed7307335130c12a4a1679b6d70bb3260e5f89eb3487878cb21e3e05fb35a9296a64fcafafc4d450cd2957e57cee6e4b84ae1f7755c66961a28c989a770719b1fb5a641c5ae4d99a90ac22dc89996cf20e90ced4241c50d9e6db5c41dae9ca573b6093d19532204cd6482dcdb28dae5ca26c127a66a26a119a89d84285ae5799b71064c4d5b50e0e4b96eaba768fc86d62da5b4cb50e843ea5a5ee456127b211321ae5ce45136094290daf9a284c920591604838db6b9079db049cc84146d72e5136093d44ccd5086db5ccdb891f90daf7e2e27126489a766bc845c63635c9b4ba8466a42c914b4dcc4dad3b2ddae95992c1d88ab2368fb6ccf182b8b0290cec19ea33351336dae35d13838d7878cd8fdaf46b5)))) (k 6 14 0x4395e5c992bf14d5a8fa2bcb9304c9928af689251f44b54d51b445b91a5f95e5192e4f936b5515339fb5c4c9a2295764289b4b84d9924cdc49f8f3413456a6698307))))
(br 102
(br 96 (k 7 16 0x6fa2f35474aca93254b41726b27b9f5ce4a095d2cfa5cdb5139a8a343d334d65a2e4a18e8a0cd52d5e43e9732527b171b733de91c9dac62a2acb5d7f51d0f58e7a4cc35dbea0cd6da49d0737e3a4dd0749c4693bb52d2aca7aa4e7c85dce4a51d3745d259686bcd53337d174752524a8bcb4637b19e6d86fa8299946af33e8e36e0e58e2e732da049c6a5b6d0c38510f1271a94b027d1648bae66a2e63a5d) (br 100 (k 6 8 0x37cbb49c4957e0ca50a7cbf6ba9457dae87a4e19d5146d7eb310f968d32adbe5252d2675192a3b07) (br 92 (k 7 11 0x11735d3e43d2757887c5c1fcf21fd1a9f0fe4faadbeb322e6b8df4950e1ae9f2fcab41850b7d274cd2545d2a1cd274592549b3c21eb326aa135dbe26ab9b7cfa2c54527629cb42acf66625a9f1d5632ecd78b8b308d4fb5e4b07) (br 80 (k 7 13 0x67a0e6b2f243d9e839551b10f8b86b2f26bac7476f8af99da455d0f6796b5991383e3441d8b4ed139984facc87b3dbe2d2b6d1d5154e2f2d21e28e87b3ca5266a3a1f072cd3e33d072cc8e41ce641d973d06794a59a7e8e19e3d94a59a7cd627e361066bb7d3328e6b97f17bd90765d141af3387a4e45a0f1d) (k 8 19 0x5593f0733c35c7126e0e67af4cb1be5793350517879453a941496561c5aeb30933891320c33c8e20ce6659c67a196479667913649b4c67aac33cd6b9a0c43926418164a1d4bb20c3cb5eda26c1b8da879e45b1be45aac830889d1b42e8e6659c43a2669b27c26cf2478e2a51ae8793eb30e2cf148611a46d27a9aaa4479665299745664294754f9976909bbd8a910745544ba659c46a20d51184419648217669906659ae4fc1ca511e41b3c9a4cc54549476d2106a9c6c957d2a2d2b1b6d5d4598836790f8390f52cf45990f6660e67847aa54b2d32841b3c28aa8a6cda1ba1f071695166e38acc839673d2a2b499e2eee62a879cfc94fab1)))))
(br 96
(br 142 (k 7 14 0x1414cc22c972ae664cda2cf2bc156cf9993368adc4d9564ed4b44c4acacb61634736862adcd72ce58ab34799b7c92a829e96bb384bb3cab99967a189caa341272a0ab2aaa5ad1172df10f33a39af0f15154eea21cb3b496d2e6b22ea4eaf6878da95644b9a0a921d4c5275a25a55192c9c96a86a4aa2276b1b7d25bda4e4f547224a5cd5434b4a0a5b278793b4952d49ed307) (k 8 18 0x4f5555d42161e4ce0f2d26a92a5a998cf369461cd07256cf1753952851cce64a4a9eb7d364b49b88d555bea0a4a6d1694d68f3328d5f3b16d3e82aeaaaca94db57e6d9627d9a92917e5051751cd51a5e86fd5d0f2a68da8f6d1335d551c29635460e5d4633b31aa8d667a634c6ab28d1b66d2aeaccf436af49e97b51928b905a368db2c57a9a9736d016a56a9b4b5a5a57b43d7a4cd0f83d665ad72562a7179c8df45d1b28d332da52da445e8f399a89bd5ca31af334e67a2dc8f33cbf37c52973179696352cb6afb691aea9a2f2d92c4c5f4bd8bad22736d2f5a22346d694bd274b697b5192852a4a6d28f0f0de58936a32e4a3a2ca3c5e5b27))
(br 84
(br 150 (k 8 13 0x51962d744d270df43d27579366ba5c7b0d726dbe35ed257927d0acc43d2713e899af17b4a9413eb921caf6f84f9bf3b1b6b98b8b92be1e2e7172be2643c8b45e4f5b21ea294a9da2e2e517495ae27d17899a345d2593b3caca262b6c1ced4b4de4a162a2a969bdb462962879947b68841a1eb926eaf13e41993130879da1e89b5dbe2b73b2aa5dd14d7163478b94728e5d9933b1764d95e5ed1451eb2baa7ad71ae64c4e6707) (br 180 (k 7 15 0x899a5592524ee2e459be9c8ab1ec4a62e14a348b162d137cd3a284d9af1722cdf9a894aaa3ab1a44aa26d928369ae52adc235ae4d94abb2c49b6d0af46df41be45d152533dae4d95e45d3337d351688bd14aabd) (br 156 (k 5 10 0x15516251571b2aa223ca12cd3a37d17aadb44edf433d6b1aedf4cd17a2ac689cf42859ebd) (br 186 (br 162 (k 6 20 0x3444d55418475154df448df5c9426882a92f175adb1504df0a4950296fa82b9252d1368a5a343a37c952845a35d552b6bb268c92edb457df45295e9399e9d26e68a2e35e673d) (k 3 4 0x1179dcf565)) (k 8 18 0x36d4b1b6aca97250cf6bac61766bccd1b9dcf452c5d36d726ba265788552c598b92555e0c38359ea237e3637cb9699b4b39b6a58741be89899b65896752cb11e4e24a9422d15146d6e559a668996295765899e4d1726491a5db68b15444d5726b95e8dbe83f93e6f99f132cc9b10733cb3a09a6af0ab8396e8b99ea54e85999edf1a69ba771709d2bd663d94a67b446fc6c33d3e5cd76879af251763dcce7a172df45d0f49c9b2bc578aa2bcd7359174dd414cd35a38dfb9c1c16eb944cd750b3d7b45)))))
(br 78 (br 168 (k 5 9 0x1431d0b35c54950abc50a6ccc88aa4a94891368394ac9) (br 150 (k 6 12 0x8ed6d2744caf294898df8ea4e276d12855f07041c97418ee59abc5792e87295a24491d37d3b44d2745d42cf) (k 8 17 0x228beadb353e867966af2eda279059a8c59abcf2a1224c912a3c8b25297d6456d9a912648a52bda2611274b912528a52bd6612a7d2fab29139eaaad120493a3aa12259f39113b6afa9e9478e8529647d15e4df225b5555f67265b4457a268ea848914ac9a2ec42848932492164a12245799ed13c83155557b3cb32953547673a523a3e9a252adaadaca9e812c1c4ab3c972ccb6a9458d0f2eedac891741efa29527b2b468a2950764819e59db57d57a27454f543990df8ea4e476260cf2ce6a7d1649ab5a26d7aa4a868a14557956cf15eb319e970bd33d5f076891d4489b44d0764e349392737e3a1c599166595249513b2ad5e5db449c90687a3aa12248994ac9a2dd44b94a838a525c4e533a38ab93a6eaf15f072eda24091381))) (br 150 (br 60 (k 7 12 0x19e8735c9b294adae43289bcccb341d4241d729293b1464992a2e50e85b3cb368abc6b91a4a94a5c8951b4b9494329724292a36b455e970d744d1d589124692a41c89a0e9b2bcd75088399eadccc6bc3c1673b44ca1ada8d72df06d1ed5b164b35891a4a94a4495b34572bb) (k 8 19 0x27c2e4d1189bda8a72b315b6f9a65790c6497c50944589a3a115bcc88bef6a29c8a2474d7d0a5c5c9ae35ea29ca249caa2a50ab6f86bb7d2e6995e25481a8c1c15eb19a8b24094ab897a2ecdf2f495448b72ec9b44c59abc4ba8ca568da444d1d49eb637cd38399e254752f452a348110e899164a97651a24839be69b270215e69d9cdb52ea221e6bb44cf45cdf9c869604952f4a5085529642568ab6a3a52ac45892a46b0252a3a7123a811ae8ea26d26d172648c91d48d2f481224b9518d12b683966df4296927cbf33c5cab25a63a6bb7d2e19e6d10ad120452a0ea157864b7c6f45d25699243460e10ab92352e5086d4d51217258aa29c9b54a0dab12fcc523457946bd224a1b48a8ac4b9679548988941cbb6b8bb34d4a0bad1578a516d578b333dad6b94a69ac481224699ae6fb24da61)) (k 8 20 0x1351625797669d14529565c8cf2e55e5b97e51dae4ccd1939766996357dbf1d0b92c4fa49e3b7d0a2b3cb347562aa91d556f237cbb44af48b94558d1d59ab6474d744d9f3d15e5f9ae9e8c92246492450abd1b23a9ea52509939919244985be324d31a6df28e2e2bc5195f371af1b49da22ecdf166529626897aaf99887acc5ea3a8dddc87d6c6894aaf13d2f62ed39c899a2e689295ad5e69861665be0e8df168bb34c30b7c9a3246d2ed1555172664616f95e8d26ac4b4236a737d094d170a30a2c92b45d088bd16b683cf42c2acc9cd799a0e6fc76ea85057ac4a5b691a5e9338e8a29bf6d634bd2666fc742c4c52968ac697ad19c83ea3ac6a14bd44842afb456b5556758d234bd057ce66669c75436906d524bd2be6617b334f51b4a5376f86d2353d2f45ed1e2e2f433d472ee66a09bf1d594b1cf67351)))))))
(br 142
(br 136
(br 100 (k 8 17 0x226db2570b10735d3e5f844d3e5fb7d0f41d27319071be9324e6b98d6e495438592741e5e0df5ba4c5b98c6fc2d2f168df17e9f4bca35f1b65b8df49d0fa390f20f539786f97e9f49c95a26a19ae83adc878d3b590f37d2693d1c8da5652ea6b5cbebe41c87a0e9f2dc4550722b53afcbcdbdc89b34d4749ca3adc87b6f2a4bd270d1a3a4e3465e6dc1d134af068724a454c144c60c95be182dfa38df59c4cd668aade5e19b254acd7938d133460b7e0f3b0c12ec7d18266c94d1839074f87f1a32f5b859c9cb743d7e2e4d10faaa8714aa1e68c1c83c95beab) (br 135 (br 146 (k 6 10 0x34a36ae57928aa5a66a0da55d0b49e432a835958972cd344646d21e47d635125cb04589a2449829d) (br 158 (k 6 12 0x284b1344a89222ee2a6099a34c91304cda090b52d474bdbe35e6668ae430666c0915a8a8a68d6459cd3438ee4b856d5e519766dd3cdf4cdae2eaaf25d79314df34e8f39) (br 161 (k 7 20 0xb10e24ab449aa4e312b6b22c2aab5d6fd952a2aa98a96a4f8725aaeaaa9ade4c145945334c14b527a782accfbcc85673354ba09273166612aaf25cbb305a2b91822ef124bca8a8ef28928a2ba576f2b0cbca8983335c89d514c168aab5910b49cd34cd725e47d4cd8a42c5cde56d52da339) (k 6 15 0x1470cd3069f5334d725698ab6aaaa5cd455b066d8c5554d1a3cb45b561556829ac9c44ab2584c561d795c9a32f)))) (br 105 (k 7 11 0x2d38724ab75dca18a1a7a7d186824593d6fd1c2aa56547a19f6ba6f860ad38792cbc5c85c87f50a1c9733d161734754d43a081f68eb9315536f855522609732f92c1c5c9395268228a668ba65a44b93064b27) (br 95 (k 7 11 0x92a1cc128c51a5c999454ce86a49555067a92b5c52e1630e879d90b559135b849b5cb7b7913bb8c522a9ccf549b3b7c4cd21a1951296b9d0cc555467bb8a4a875f4b6ce15560a8a4ec9495a269ca7adf5bcbca7a5a9da863e8b74ed43a0a662bc99b049d3364b27) (k 8 15 0x1568638b0e87256d709ca8c60b5caf5b8af2dce24dd1c32da25cac22e6aa334b7d0e93272d2524b957c1c5b8cf4f68ea78b321cb72ba68a4aaf274ae8c292b360e51ca3c1d696f8544e3471fc2c582585494959f271a21f8f69a9494964eb70aeae642a2a2a48569608af2253a28679224b95dc1c95a66dfa096959d4f149609a26fc1c51d9e599be83d06aaab0714d49b5796e5264e839414cd3b2cedf196609466faaaa3d3c2e4d19da87070b95796e83c9d569719e60a2a182d12f293a8e629a2b983907899272de562e5076f947182d72dca09a3274bc3055b26ece5b9af132b23ca825c98268c1c83ab22268b5cb35420a3aad16224de68c1cdf0b73168e6fcad06315351fd47216a1afe53ece566bed72dc6896736e87273428aad2df1a251d274ed5e608d16fc1d2f2d)))))
(br 104 (br 135 (k 6 11 0x33d2f0cb8fd456d27245d2f33d72ad9974327a8b9b64bd3da89435acb936d2f909c49e91f44d4356e7262499b0a42c52272911753d4b2725cb5d674867a22f3d2be7e96a530b) (k 8 18 0x4a443857f13395b97ba8c7d4f2ee5ba9e9ca3f2f2430717ba489b899962e436ca34f5731f53d0714f45d075cd0c90af74915ecb0afc7d075b937135591341d060a32256e52d242256e52ae4cb36c6095a5790665a852f4108bc84db4f483a5f4ba19294852f20e6f9139fa3e9ed049c8d37d5bada2dd7d4a58f08fadc9b89a86a5a7b41afa16b515f8f881a1883d9cb5a16a9d2c67aa7130c58faa6dba495f0b98fadc5ac1c57e966dd0e821b65ca73b1141b3907a589735db77ba893f4bc979b70725f1394cb494aa227294d0d5147d461733954507baa5e5250747cd78985ca92df36ca4c7d0711f5bc4e8250d135446da27411676f9b689a9e97a2e36d138fce447d07b3a266dd265a146b736d1f53d2f41e96c9)) (br 100 (br 98 (k 5 8 0x185091545be6b8db8bd2457522a8ca4a1a0e95a9321) (k 8 20 0x1390353694a16b3532b822470b41242289692d445a4428d454116ac1448c0982892086d485510b742d225a5022899d609455a6a2891a8645222458289c28bd88b9be4ce05395a50289144bdad351484c126837c9dc093451614c12e4b220e8fa96b9ad2916c441e868fa6b412d351484ca11fc286a910b5c69223cb86bdad3410915a68240ae4a2d44c138d2466851a8a90ad3172648ba4a843691f61507a0a52958a35a4bd87f26d46b4d04a29475120f2104c9fd9a4592e5193aa1a4ab428cb544ebe28d82c3ae6e8ad2a5aa2525691a75156949508b557551285736d)) (br 96 (k 8 14 0x4ad43142d2e14c2ae489a863825ab5a812db3544d7244f0a285431a78556c5bc4d8a2fc85c3cd3172b50ab34cb240b1434cb2d6a8469af67b39045e5a4cce5465b496ca53d5a91f41e9669d248ba0e89a5e584ab4ed6b41d2fa592f52efa0b956e876144c28672c4cf61f212729495d0b528cfa66cd57229f212445ba8c2e46ab501d1d49d5aa26924d5852f7490ea5a94a9aae416499ac8ce8b226e6585485a95c9f67b41) (k 8 18 0x26a6290269a96795a437e86a7a5ea4a3eaca2f2d2da36a929a9a64dad41a6b540932412fa9a9b6512965aa1e96a4487a5a53d17265a65e53d5856d1f444f22d0cd56aa10969a71737c998fadaa48bd5267b512ce6d85e9b61d0fa568da5acd6c2ad89b35d672de2645d3fc2d04b48a9dce2e54d438392b10e2e69f73978a1c1cb9c5d3dbe90735c574b517343b0a9e95cbe960cfa1a266b8b756cdb1779a8d32d6875352e0e50d5b53d3d4e62eb922ea7d2682067d0d539aa9641d6797943a0ae422f411a493584db5cab42e686811435ca16911729cb142ee869782d572add0ec22e55a62a6426a7936c8b9b6bb5ccf41075c95a62a7b5358d4b35e6a69c4e1f210a0a5aa5d0d722e58ab692d34d414854ba4883a1e97ae62657c97d2e5729)))))
(br 136
(br 95
(br 137 (k 8 17 0x56a448533415a92a25221e89a468c5429253148596a4266da41224ece4cd52ddc0d324e764aebeb76f95713a898ba9e2dcdb93d6c6b8b2628fa0fa5ea4448cb49d4497caaaf21424a913554e955506da4d6925c99a24e285a64693b5524e4693b6d526ba24e8bb14b99688552c9ba5e1cebeb75b4aaabea5b1490cd422e5e8bb4e7a2252967469de49aa9755252c51b68ba4ed792b0457d734cd6e5253950533939ae34c9796cab32e2e49d7721e9ecf) (br 158 (k 8 16 0x1851be9bd64691beadd252912e59962214a49438d25d351428ba76b70f296a82b12cd8225c46a44c1518ad36cb15db5c94a72a48df509494a4792edae1be96a94b333d63450aaab29c9633759e9e26e43d3d33978db87897454b32c68a21e9bc2d3b36daeaf0a16062a9d99e5984cd42cf56c1c4cb50a4b1521e4faceb2348d323435d2b528d74ac9f598d367a869233c6face5210ac6d644ad24acca582cd2aa6b9be87a2e68d352149710ca29aea792e9aa76acf0c929a68b9be26eb453d4556497879ae4fa73811579792e4ee2e5b5459b9aebb8a8519a66fc552d0c640a144e50b855293711a9a96785d3c8590f9a90ba7b5c22d33428952190b34cb22ceaacbf475926655e5e8b8912555b6fced822ad1722c53d425593ecd25c565454ee5e8bb4d9eb9) (br 146 (k 8 15 0x1e5492742b4f213bbcab2a49e62a1025692a795299e28ccd12aa525cd2910a533523290b13ea5a1f58a2c4f208279ac84ab343cceef22fac5a495d2922692acd94b044e9822cc0a4fa59b064e28c294fa96b05ae126711f43ca5a8d1491acd75e6a22aa5aa52743e92ac104538c559ac909d4b58213a776b5855249513abd488a4a6a9d15a9134cb152a244ba5a10e8bd44392c64231b430bd5052dacde45b93e51b5e2a1a7155299e2975d0b4a58f58d4b58214ba19ae3ec544fd6c4fb3d9ab9) (br 149 (k 7 12 0xb9133879be9bb346099ad716e85c9d3b12e5998218267d3d722dccf484c16b8abace97b7d372a34f2a3419d8b49f4b9524a8a774153e4f551be9b8cfa79412dd0b9386297290b7e772d18aa489ba5a8799f4f4cc8596edf5c86fa6f0b1beb733dae0fab952533216df6689695f4de9262b7e7715) (br 164 (k 7 14 0x4ec66894a364ea7297d7cd31a64ed568a555419dc5ca2d5c15b4e91aaec5eaaa0a67272422468a9a8af2e48915ec58a86995f154845054f4ee2aaaa455a2bc448e2a54e85092aa522a5f22ab33059b37) (br 167 (k 7 15 0x245152744559248b343c8d2af057a5b352154b8aaee3359e4b5151213066a3065b799b89bcd5755b5655749bd170a6fae4578ac992a12c566678d744937225598a93710b87aff1533d73610a32ecdf6b8b33055e08d5292e67a449d3255a304cf5cd5428cbb37dae274ad52897a77392ac599a55ec5) (k 8 17 0x11522aad27694a6acd5d5655752d21e9bd6413949e6a5ea84f24b5154de5220491348d74496222acd25c9d64852d152d26b15067cce8ab5851a76669a7151a6a533e2ea0a5b435c97924f394a469224b11156692e4eb244de66b5a824d52d3362e6fae6b76d1ae57857a84b15999e515598a8d744845e5a9713355d416b95d5068aacc54cf5cd849b89da29beac88bcdcc12ec9d896359168db7dae126df579354b64ec509d99e97c9c6fae86d98b27182b91733b35e2e4ed59a08bd274c14d52116e5792d9da5e55b7c6b8a525d72608c1294b99dc5e6f55)))))))
(br 105
(br 147 (k 7 18 0x4d489d5456972324aeae6aa44d375566a7d315490b6aaaa4d04c95698a6f0878392e286b941d493159e8b0aad7d132c5215b816532d565dc1cc1aaa8659ade5e2ac5dcbc2b4a5488912b552b74792e2c4a541cb357866ab28f2be1e15aa92c4c10fa528a61f52e45ae4979624ad5b89a259f2512f50c4ec95568d9161ecb35b8ee4bc6f5bd0e8792f17) (br 137 (k 8 15 0x90d552d4f43056e4d53d2374567a6e4be0e7d067d1d5e28ecf4faae1f60f6b107a08a0c1e5e649bc5156e23c9b21cb7149aea82a2ae6b59454f6c72f56e0e4ad07abc942ad6b97aaea3841cbd6e3b8b7378286d283adcfe15a50da4c55dd3e13eab4ec83276b9add630c54f9065ba774767c5c1772f51d37528a11568f83a2c8d95d235251f53d15252ae422e772a58245d9e52a856e294bd56d161393db369dc5d2f1bc9f4d9674dd0726d5e55d072bd1edf) (br 102 (k 7 17 0x609e48a84a4e62393edf13e45b3c4bdbe3ec3e7a4bc8ba189eb7c872be6e26edf83a2ea108acac23cddbe8389ea8a9f32e2f490fe298fa41d1767a1e2929b887a1c5f4de0eab20e43a6dbe24c4db7d5eb928eaba1e9ba0e4585483fd0e929ea7e2ead1579da1619f57978a0cbd3554d450b943d0d9787859a2a549229f1224f916cf8b84d96641b7e6e5786793d525455991f2f4dc56c5e0f25) (br 157 (k 7 13 0xb950d454553d979f4162a52e56e5a6af250929423ea94b95bcdc4d65625b37b0843d9d2f4deaa25aa2ac45d52d2f5558a4de92129a2a43851574870ac8b7ac113e3e9735b4567a2dcad921b4d5c3ca2a90cdd2f92b7ca495a5898a1632f929499e83066f8525b155dd72495154853d16243a7adf1be1f89e2f8ae43a5d3717) (k 8 18 0xbb51c7d12b9ea5a4555546cfacf19f2525caaa4ab714252962112c133d072f463558cf41d15458b7294ab5989119d2edf22e8da96224ad324a124a5b92e25dbeb91420fb1824d9e4b9be1b49eaa54b631b88799f251bc25ec71712fb1b7cd24dc8bd0eee0df4bae48914ac92f86fae42e62e379bf3d5248bd0ca1a9725398a149492b248aa426f921369074dd0ab93e864963251f53d0f2a125e51e0e8783aa2d414959e41dbeb94390743c3ea4acf1074dd56df2ee9ba0e2f8fe97092a752d44a7a23c8b5694262a95234512e25c8f13746e5ebaa7a9f10e163174bc875cb7e8a9b22a9baaa929394845f4dd7741cb3455be4f50725e1ac9b2ad7b56e6e83b7c6f26eaad0417258cbe0e4b859cbd0b9bc968aaf)))))
(br 135
(br 102
(k 8 19 0x20ec92452922ea91a12c65a569452b62a94a6a19ea138959325294dcdeae9154dd594acc9a09376f87563491325594a44a543153ed849a88a3690248864cd4a0cb6c37919e4a4c92a55a9504fc54b19a93549e8aac8a1cd5594b496d16661f54f4aeba286b6a5b7953c9acae822acb34aca325f376f9438bae49a8e2b18a13fa1623432e5e95d0d0bac91722a598f2626666fa2ea10cf99a2ead5487953c6bccc2910b3e8dc4512a2a48d4f96651b7d173024d0b3304fa8baed7241d5b20e608ca304fadf45e533d2d205e9e64e85a6b6958859a4ea1ac6b22c65220e8f35c6d9266593e7916620ce24aaac4b4b24aa35520ca590b2792a52910485de49560855d052d115dcaf296935949627927a27a7d3c8721f46b35e522ccd76fa35722cc57cfe469632766a54a7cdf35d9325)
(br 107
(k 8 20 0x15f5b1ad7b2b64b54599a2a45411aa94b8bd60a5a8aa8b255e48accc51d066e1a2bca8337aa8162a992a5c4b4bd92b0489a79255054f25b331ec9bc567a2c4ad24293aee0edb0929a24591eb5a86c12cca1a955e0b92ccb192ad6c15752e22ca50b192a5c92acc57e1d6b345522b2a7a6b2b54dbf0b0b59468b96a42928f6504d1494b11414d453b5967a1abca0a6a9e8972cda292aa462ab2a395935515434964e41d255d53d99b3c2d8c122cae3048d2b4b13d8b698a9acdd2722b256d943b59454d446cdc8a9833d0f3430775186d2255a5891c1ecc19ea865126eafa4ea196c8a94a9ea669ba0c2b522529bd763049eaed1e28d8b304a90debb5999f17)
(br 147
(k 8 18 0x266aecbcadc5d532d29c8b997ab35515d97acea0cb490ab2498b3306166d9415153354d5b50cb35785cb04b328697438a2a83832172114b2f141c181f59b5da1665da4b32965e892175947850cbeab1bd9f2519357706c8aa6b8ad254cdba0a6a99947a1d3ca2857aad9b14357d834395ebb32e5e2ac99a4aa90ab57a74c16785cabc1ad56a925d9b5ec931ed5ba9860d555155b5da1ccb6dc1c1768732cb90a160abdb621d634cd9b282a7a6683d4c771fc969b6af55859aaa62c9492997873461737166aa935c292524b5f4cd350b9a0aa292a6b8367935bb82bf5568aaea7ce4aecd6172b)
(br 92
(br 172 (k 7 13 0x41c456da928fa609a22beab27dbe8d27a9292546d4461d51469074dc8aa355e51983431221e4ab4f92e4852d085a88bd496871557879484852448d6f9c48aa4a2528ae34689bea7a148ab03619e91549555b693310799d856b5042cac2df5549ba0ed14965a4957aa924aa79a26792b33dbf0b) (br 177 (k 6 10 0x15665a5c6d95629a2e9f24acf27a9b90750d3792a822cf152cd07a78ab25d0b68abca5a7a9ba0e54d6b51d0b2ce9edf28e3da168b9b62bd0742d0e2adbec1) (br 182 (k 6 14 0x27aa5a7c83aaaa1a6e2eab3c1d55b5a8241d37929a2af2ea49575a5a5c4b53d5d53e2cd5e4baec9a8b357a8c83a6edf13d57e6a4f4db9690b54d3d36e4a2cf5f5dd0b9589acf56736e2f4f) (k 8 20 0x26a27a92e64674b551549434d50b5193d555256fa1c99a6ea0a4a12f4368abc4b60e928bab22972576725a92c1ebe2ce83d7f0625c5ae6a629524998257c1d67a9843956afa5c95b7e16305b62b73d2aabd5746fab72d4ce8e4f49116231546972a4c18bd3c4d50e24b995483ce65466f90756ca3969335ad253455e37cd15aeea42cc1a4a85a5c42d2e6fd9ca9a17372be6dc1caea5a99d1c60c5e9f9f15e9b917a788bd3cafa18af24b992532d54442a96b0d3d5237c9ba574f858af27b4f2f58b950bb25eaf37e0e41f2eb3a2e09f83a56cbacf5f02faae0f5320e57b6d0b45e9f8b10e33d994b551549754ddbe07d43a7c975d9335ad41494d15789eabb0756c51d3d839a26fcb533135a9a16afc54b5abf2527a4b9225498317a7e04b09a2129aaab64aae8ad166bd5769e2bca937cc183a5777))))
(br 87 (br 172 (k 5 8 0x12d5744ba6e59a0f2525b3d454b0952aa94250da345) (br 177 (k 6 11 0xd15052520eb3a6ea3d3c4dd354ae9e21d0754d434dc3052e9ba0f4f9294736d0b4f492a4256a5a9ed15a2a907f42cf37920e4be4b29) (br 148 (k 3 4 0x575334f525) (k 8 20 0x6dcb4689634509e91b1560c8aa6e58c95412f68a3146510a7119ea14885d1b49d2354a266c53444592d6892aab19456a5aa1ca85591aa7c1d67c58715845065a5690632b448dc0892a668aa5697194a1234bdbb821d3792a574b4f4b3974951432f36edaa9069244a520e8a91a509674512a168ba368ca5e95a46e04469437754964c08d14968a5287d1c5612b4a128636d4554a16d13428aaa36db4827ccf54ab4a124295b4712790689c47f42d353cde451e9e9b851e5a99d3e7a4de5739)))) (k 5 8 0xab2c4c93444965a554799e91aa91929d1464f9665596264b7c2c4c94f92ebb))))))
(br 100
(br 111 (k 8 16 0xb4cb4c145460a2b255242855707090cdd4f96a4a5052d4962a4b5154856383ae42a450aae76095cb48d27676c551a94ada2a12ac52a4ab25a314ab2c64aa35292d494a545573450de2a50e4f89f51889454c158d6e28c59d722b6795b9528a9832d04a6dad15865a60ac5219b895db55da483eac52d4864a2e49f09b4ce5ab14860ed706b162d792ac22acb1388fa22aaea8b495082453e2455651c54519b44dc1d72cd062ac4b92a53e12a4b49d62972a52254660896ad35f24a5a65a893056f13) (br 107 (k 8 14 0x9327d4913626d164984a9fd3ead07f27d66a10254fe9f24c9b5682dacc9b22c9192a9424536498a14fac426b152cd074f926b926e4188d314b32dc4ee6e929fc1fe5aa88febe279334949da371718a41a2d3e3148d11b9ba867f22a59a564fa7a8c0f67f9d9b6498be4fa5c5b92e21cdb25cb310e6da162b9267f2dc4b64a0ff2d155a28ba663faf8a32950726ede12c6324d0b36e9e1c4a131446a5c6d1b64dc1c62a953ea924a4986f5243ec969e496be0fa44d7cbec1) (k 8 14 0x1214545293689aa4308a691274185566d87d4d87d185495db34278bec104ab355649826e5e8ba8ec7abecd59996899bc4dd435182944f2462f4f57e762bf2529e6089e37c1e4e2c45890e55a8d729709690a4ed224e9532f25a4e9537552851c844962a48cbd7211ab92b4a112d3faccbc8ee599b456942a5668b789eaba9626485131725d5519aa5a26d510feb307959a353592b3466a74970918994a66aa60e9f07d3465e12560891519bc439fc609660febb2b4a983cbe4e4f8496beb7a5f27a28852455b2a507306265748acb572b7)))
(br 150
(br 85
(k 8 17 0x27d2b5cb7c6fa4ecd28e5b91e4b92525c91938978b92158ccd4edbec111737d7253ca3ac72b4955e668d145d259394f49e265152549c93c4ccdd0b3c345822452e304b0936d15e55d287414cd475b8a930434582af2ce5e4f8a5097a7a4e92abc93c4ccd6784fcbcdb48467983130c189cdccd8b8a518252caccd6fda45d92e608bb668a799eb925c9d304a3a86a7abc5d95a1736d4f68ecd15257c4c56c9d160cd2bd3ea3a85550b35496260c946094a8906957912c52b4c22852531427d424a95aa3b34aca74972c4c1224de0b7579722bc87234cf471622755e89972bb2b5a24ed4f26c872bcb6a7a68d1d556fc1c45cdf41d2ba785d90757936d1107579226137e76244b92ed2b2b59b15)
(br 75
(k 8 15 0xff1741cdf18a60a729595a5da945b8bb2a54a9113ea2a66515be37d2b50e8ea793b16154a6b4f08b32e9f4329f256798324c629764dcec459965da7c5d93665ade0eaf2664960e24d162ed3b454a33062e3448b49517679394952b41c1ec8bad96683a2a9f6fae495aa69993b42c566be68593d399ecaa772ba388a9373b28eca93567890b7e772ba794127a90aa69dd3d3336c4569f672669dac64ee9e6dd7e860bb3b2b20bab126d525cd3e4a08b16eb695a4c59a7c6f8df3da2a4393f3b15e28e9e4fb6d0b9b8a78fe305be871bc3d94f1fcaf9da86931163da7c60976db83b5c57a0e679474e54f15e6bcdd4341da2286d141eba19f45458d150cb92576141e821478316e6795e83d645d90e5b8c157b6e4a36e2f27)
(br 65
(k 7 13 0x3444793e5785c97ad16fd6c1aeb732d52152b72b4cb519764ea241bdae479be2e55ec10d79295a2e456aa67a95c5454902488e24495a688df35d730716eb38c19799ea78c18b867c5dae53d174bca509d628df4e4cb5ba16cf1be5b9ae4ee2f159e86fa24af19aa516e578b72bdbec10d7a7a77159b8df2b245ccfa896eafaf73d1524e93b578af6fd846095e6fd54d18385196e85b7ca7b3e56a1)
(br 60
(k 8 17 0x94946ad10e528cd35d2a35c6956aa4c8912c124e0db45a1d258393e4f42cd17610b4856b8af244c15b8d727cb78b8d7256a3ccc83c85beb9060aa4ad6b8ad898b4b049d2b53635c9bcc8df41d72d124e6ba269b9162a62e0fe51b7c6697a8b147170fe95129304a54566e22e876d12bb6e457233c678a983a2c97d044f95aa79ae9ba57330a9599966796e4893a519829cc5c4ae6651a42df9e8485be45ae4af1073f86ecd0df334af28c522a8a3336bad7244679128aab461e9e9ba4f2bb08c12f49d28c33cb95797a6094f54a2c5c9824893a51c5c296d233cb951a42dfaa8a95a53312735d9e44a0e552da410d7bc87acc8ce56969549a42673d6091237caf598d767ad283d64acd15a2a1)
(br 55 (k 6 14 0x1a4ad3446899a4aca4c109d6094a891226f98266891067abd226f93a60a2a4dd9a59ac8cf2cd1527ab0b3466b7c59a2aa31ae93b0652091609bed72869bc9d139c912a1) (br 50 (k 8 16 0xaf26e4e2e60e19a519225926daf25152448af334c15c95a6292f41e7b330b72f4b95499a60c5c08783abd724094615a9f5485cb22af60a2caa9124cc7f4857219c7560b7c164856b95ad112753d134dd076448999e83c5c2966e89a0edf5c89bccc19e458c333579837920f6b45c52b7c8be458a19a512964286acf12928acca511767b04598af37d826794b931225c94a94ab3070b9297325aef29c907acc567a19f4f5749bad283c5c5c94adfaa85b49aa1a0e9b92ad744c40962af295a2a1) (br 45 (k 7 13 0x2dc6116e4893a669fc8f166224d14789e2665ca4a68aa485244cd3fb5c8b0b942dae4f68e19ab395b7c28ccb47832e2e999a243927131a299a972b679174ccd1334fe20e89a16d727a83d1c6796e9ba272b27689ce5bea1) (br 40 (k 8 18 0x26d828392a52a52d12b491204a0a4a2455a68aa422d2583a4e50459c95ae5b84faa491334c12de2e19ab329507305156f87f2ecc168ae4294d7092b95493a892568991349f1a2748ba44cd2c927b08913350a305152e5c96257922f294e46794a60c4ca79336fa4f2b28e5b8b797d0c3f9692492307af93349d17344df26641e2e4f51341dbe68d7c6604789a0f174cc4f99e8b34435d3989ac6a7a0edf11341e2e999a21ed1b42dbe33b983353f17226a7ccc57a0ed11469795e4cd3e44d6edf9b85ad3bb3a8ecf29e9bb7d2f282629726faaa68af244c1e96a1) (br 35 (k 7 14 0x2ec9f599472ecdf2b60e44a2ab90c52b60e2f8da308f69117244b045497a49d6660a0ed104fc1cad53cd74ad4720f37998d70cd83a2a44a7c8f16683abd1619f131ae5cc1c9d27acd11e67a4ec18b8b926e89a0ed71ae5cd545566e2e4c19ed1cb4ce43895f89a6f2b6f83f99ed71828aa6c83abc9ca0f1332da2a1) (br 165 (k 6 14 0x11556c19b61554d1508cdcc88b4971234af215e8b494d15c91307095d1d0bad89f57e0edf0b1acf4f438ee5b8d12e48b839079793d4ae8ecf) (br 155 (k 8 13 0x59b5c7f2dd2f0771fc8168a66af0d75496e57a7c44a9e2a45d334bd4553e9ca56df0c2838dbb087f27caf35e4a1ae4dc969e1729f0a55499a488b75c9fe2e1dcd727d074a5330fe9793f174589da36d71729ed1c5c9529f4adbe1fd2f41c26dae95b7da28d0590b4439286bc969e2e62e20eb9305be35da21664e94660c5c1fd5ed11ae5b95e51a56df508cc948ad5498220eacc95331ae5bc5c5bb7d7235d0737da22dc9f2bc2a53e2ea72df28a9eccc57b45423d) (k 8 14 0x584ad1765b95e6fae437d52891ae4e8a926c9d5d95ad106d28dae95976c125e8ba6656cd733ca51aec18986ba8d3349e5651cb736d2fa18cd274df3060ea124a568b341d155c9a2608a52e4ad28a99cf456b44a2d548ad85423d2662de3fd7cb716f272bcd7928a9224c12e62e20e57ae4c16f88f37c168b2d768883c5c6bccc8994ad121683b7c97a2e2948930626146df49e562dd2fa1917344c137e0f5f27a294af68a6644d078b91341dbf9b50841ebf254cd171aed1146df27a41e66689138b8a36fa870e33))))))))))))
(br 155
(br 85
(k 8 14 0x27a92b043376a1427d3473f1528a4f545556428a859b35452bd3b929552b547a095951e662bca544da30715a5d8a526ac141d5f2716f2f86e3f8de0a928c8b5c937151165d93acfb0f072cd3e14660ae53b4bc5c938fa1f525578fe44c7f9984f1fe2e1525dcbc7f27a5eabda226a99a4b2744cdeb71454e4a7a76c112f516c62de731528f075c860a2ab951522125a78a19db0545276a2c549dc1d5e4ac832454a4a458e6aa2a7aa125660a0ea289b244834ae2ab916652a544a8fa59c959adf)
(br 70 (k 7 15 0x2b40d645a7cd76f89f13eaf8ff175dae48918a25469a48bb5c8df44b049d0d792b0ea7a668b9162cc95225bea90a55493a37d8290b4427d52448318eb491a4894a4de33569225293e8a793c7f226319b6af41c669ae52a7d294595553c579ae5ba5315c3837b5c9f8b8c141ca519aa8a433d166838428994b4522494c55be14b454a515998c1275a2a1) (br 65 (k 7 15 0x182589466fabe37cb1378fe49b5d07115294896f8a3378fe56adccb15237d9a9f0c6688f2948631a87d2b4cd5293b2de0e2dccd60abc5d9b6514239133b27c7f5b82f9b74f1773b1fc9f8b857d1449d3dbe2bc9f115a795e3f93e6fcf459cdbb69b5ae97) (br 60 (k 8 17 0x172bd15944e72858c1a8857b04b341e433d2b49d0c15e84a428bab62c15467a4edb43fa66a8b345794a1f4bd5c82067685cf4ad2f5ae13649a7685b5d2f41cdf32caf66c543f93e22e99b5d2f49d076693a518b341ca557d1456a564f96e2dcc128e2e07f6695290a7d2b6fcd45c9426092213b4f976b927691294af1be5bd8c9cd642a62f4506f4da16d79e9251726b93457976529159a92a688a3609227db6891165a28a9a89459c8b98adb4da16e489665cabc489125c962bb13e93a8d5a2bd1737d272953a97) (br 55 (k 6 11 0x48a2e24902589833910e8b9a49eca44ea243e922454915697a2bd3a5181f5295667a4d57ad749d82124a544c9eca59aa1) (br 50 (k 6 14 0x16d2db152db3514b2509a9486329555a7b0235ec620ea4d4460dd460c845c953159d939aca273d1514d4852966dc5493ce6da6d12213ea94b84fa4e9751ab460af4a488bca483c4e7acd) (br 45 (k 5 10 0x5994611d392f56edf0a35b926859b6838bb3fa2e2e4a512631b5dbe97) (br 40 (k 7 16 0xb91b6b3a976d1722e4a79be57b0722516aa526833d0be518912e55e4fab49d1825697a659664e99a35cfe93a0e5b8b742cdb578438aeaf18cdb45c65ade5e35cb70fa56abc94952cd4f8334f6b328c4b4bcaf0a966a7c58d139e97a4eaddbea1) (k 8 15 0x32e68aa442e7a2e8da56ae435ca55490244856a7aa91beb6a157249452c5cdf488a7cf56d2758355172608d10c16fa2e68d567a2e4da28aa8aa4a2b1a54a7291306da2aaa924515568a49ea0e8b8d7a78d73f88b96eb935d3e2b4d116eb95e559525395789d6fd0416e5d8bb488a47d13541b68a922aaaa8a9c952d1224b156da43342cca33369eb793dae93a0e32d6e1a2b79787d0ad97a2cd149d330fa26d5a4ea66b71a30b36d5e36cd72dc3e95a59abc8994a94952cd4f84d4a47d1269796e2d107305159e9d44ed139ec5c68a263edf49d0710d85a1529f28e2ecd22a4496644d6e51af5bea1)))))))))
(br 160 (br 75 (k 5 10 0x13515b0726b2b13b90a2eb6a6a99ab295cf44ae9e83a2e45d079da8a55459c954341e4eab) (br 70 (k 6 11 0x5a521335150f683922246aa2ce8a8aaa4a29668a94a5920e5994a2dcd72bd8266a2ab91824ea2a8912256976478fe19c7f2eca31847d5b9072cd3e284b924ac114a7d4555e4ed5551ca3cadbeab) (br 65 (k 7 11 0x28ecf1454ecad97add1717aa799aa2b7c4d54925f3da38a94f921aa95b0709d2a4c1224a59a88929569a293345d2f15197a6690b3c66a944d5ae56c567a5458957d3b4cca7a8b358386796eb1cd4df53e56a1) (br 60 (k 7 11 0x1512a2a328e8ba4f7b25f572b23e972bcaa32112f9592b9994f4ed1390cf41831353eda5c94a27c93ab52b66cd48b9be8393346dae9cc54274b167ad24494a2e4af83d144f58259a2a3049d27a4eaa495b359e454b34f89ea4ac109d1f6aa9eb3d1557899cf53545d152ab256f88f50c5255d90a8b552b45568a2d72151569a7d1e0eab) (br 55 (k 5 9 0x2429aaaa8aa8525122529828a9455753d456b259176892265565739) (k 8 18 0xd751d2b2424853954aa233cb341e4f5508b46dae9cc544ce561525cb3551574c12766a2925cd76aa1525cb3ca55a507a296335e2a9cd7ca4975aaabaa2a2a51ccf2955b53d6d58d599e84eaa499b7e0e4f52713a669831341c677312ba793da3a5e58e0f4b2763056989a8aa3892b04b393891294a90919eaba3e95ab928e9595acd6785cb3c8bc54b34f9251a21dd163eb3c92da4489769ca95155795526b2b257256f852a24aeae434552c4af244a92aed5448555a29455a69f472b60eab28a93856b359e14a5caecad51e0e51d396f835cfe478b967aa49d1136791ec119ecd16d44e7a66b7d425b182488ad5481549b5cb046104dd7583592eaa99e9392b62a33cb3304a54555d6689591249cea48b04519bf210c19e97aa94e5152b4a395a33cc15c8b9566ba8ab355665)))))) (k 6 11 0x5cd5c4952b5794a97a792ba3b3c4ed2b97adc565453353b6792bb4b7c56a8e26a68c4cc1d3d59908a395b4527755978489a256dc62a244892a49da8b552b64b07))))))))
(br 104
(br 137 (k 7 12 0x1073241bd6e142b73155f578b5325ae25a4ae6eb72bdbe2ad4b678c52a61e1374b4c95bb7c7f16e6dabd372914d9b99299a76aba8a8796d37d2d16e54ad4c943e7257ec22ec64adc2c75f5b95e9b2a6832f) (br 107 (k 8 15 0x4b457cdc4fe4a83a6ec90cf43d0e3252d52c2bca19b99296adc9321ecf51864ac73741ccf43e422da5784ddb6be379069dcdd0715f4ee6e83cb44d95251b24a5a669bc3db72915216e56a056b518b7908a6a933d5049bd9c5189ba0b6c518d72926e6093b215a8a309b47db69ead65a13b9ba4a8fa8d2111f51b6d92274a926ea198aa333c5dace1f1724a90a522d66e2969da52b596890a52af2ce1e4b5514a52136d930b) (k 8 15 0x3253709c942af41e6e0b357cdd6a64a432f534b196a5c9769ca8664d0447ca959d3d4852e67c5c56a360db2dee3372650f9c9922a2ab594b5286549b662acb0f326420de6d94aada570f21ec9948285399bcbcc9a689ba4a576be4dd1f46ea32fa08b715ac92da4e8fa56a7aa50ad529929b8bd14b195a5da7258cad1b697282be9d425d5e4daed2b1364b9e41f56e4ba2e83a0e6e4e45b856a56b72055e52cdd42147294844bec62bee22e5769cd056a5ed430832ed3642d452b4e437e6e36e0f29968579514865f3741e9653cdb4fc26cc542d4650d2b4de5e26d3790b7c9695a37d3f15b2f22f434dadc529be5bc1d933b)))
(br 100
(br 98 (k 7 15 0x35c89a6ca52e445a2f91171b6917a6a5a54a4585494146d71375c59148943452e62e143955c6162066b4916d5266a35e1697d6414951b5d634ed45276bf8b89d91a5ca5b499aa5f511132a54a6b8d74eea2146552a5424ed13176899468d2bb4d2a48bcb5232926ea586d2b4a92754d495ae8986f9a68d1357321) (br 146 (k 7 14 0x1415fd21304a0c1c2bed725e829ccfd372fca2a763235f5cd2d48982166a195f50daecd16ea1afc9da8adba094553ca2d26a215ad7514b99c86f97ecd11f2cd9aad0cd1e54556b5c66afaae95ab990c5c2fcb745d2da490f35e430b2b2516e2c2907699525b94f5668615ab9908b9486a32f2b26ba26152a52e545674a2d34cda08d72e4cda885ca34a495244b352253459d74893358329) (br 182 (k 7 16 0xa120f292dcd726adb1514d5696fa673b05aae281245512859a0a92d59a51a6d6b2fcdb6b9715a57554677171af0b22652833503350e31742da127685a86920d32e2cd9aa9254a86522aea2c5d2b5953b1532927739a8ab445d3b045caa56b35025a9b7356846691aae92329c0ab233422cda91c893b22eae9bf29a88544da810bb36a44a12b672b9) (br 164 (br 92 (k 7 13 0x216df2ec4d2d45a682908d320521d6ab4243415a5be699215ae74282df2fcd7949535a48fd04a0a3f5f121b1a8b2926e9da678927694d44d38b84096b8130b410e240d466acd26eb4abe94a82276ac994b546890c5d5a6dd742848d1aa528589ad3e2e4a4db42ca7c5cb52694156aa32d) (k 8 18 0x1825a85d5085ad7244a52a2908db4506d8ba52cd44c20c2929690a85aea293519d9aa862611234a859a351ae6fa3e142d72951322e94b343354345ce964a694a5093a2973a1be36d834d2a4b51746d22e9aa752d0df1bcaa5296a36a5b9d6b85f966812766fd44c135ad0ae22a66a94a859a142c5b3b3536e264d1454e922898afa82b8a841a48d50cd450a425936d9a0912748d50b5c59aee14668cdce94d44d9d4b42862e3d926559b6cd2682e2d0a83174ed426db348be755dc29c45069a17f291746d676261692d66e9fa3e9089f2fd419da9f1736d9a652a210b6f96ad7c090b29b3b348a8a42d7a284dee2c8aa238c5c8baa2ab48445daf4116a6f9378bcecdb15190ca59a1a666d44669164b9a651d04669164b9a6a1528508692dd0233683352be5fca626ad)) (k 6 17 0xca814d529028cd32d69ea2cd4cd70413b9bdd507ce99b8520682ad1c11a6cd5f6826d26abed44d6ce45099a5a9416c73aa89415452956cb55d)))))
(br 144
(br 92 (k 8 19 0x11347d39216b4a52ad08797a768baec2de5f2b1aeab856569bba0e56d0d572dcc525656d453597a768592f94d2c5a8b736e2e16f4516ab2cecd09274f979172dc204b210b92b488d68752c6a7c5a4b516b63bca3ea19792371aad2764ee2ea796abb13e4b9175096ad79a85bb5d130aeadef33b5245aa4c5f96adb94cdc25f3545e9ea2a2645d5b53d0744c50d7bc0b2eb5a272519aada9e83a27915253db18bf53caf41d1f16a69a6b2f5d8b7146abcd4a11438ba529aad4976b86995a92af673410cf9a85eabb35aca8217352e0e12707a792ea1a6eabcd6a626eaba9735253516d8a8a6a6dd14b0a5759978d753e2e2b34353e162f5852c294a265ea358a564a295150eb32f5046dc5e4a44d4f35cdb45d4542e7b0f) (k 8 18 0xa2a76439372f1a70b1af1715e439366b96a22ed32d59aad15e4d9aeacb14a6a6a859352a5374a50b6693914347e1e9c937354dd17a291717d4a62f376b8d32dd4b135a9cde264dc5e53b9a9ae8b9e4999ae85a76a0b2a8ba8aa94e67a4dd1742e924a46ba26550af26cd7459a66fa6e8bd155962a848795622d6a628c798a6b99a9dcdd0f16eb5c5c5799b2f21ea4c2d429105ab355a329355f54d4f52942c9ba1642d175167a94b355919aaca6c9bcec85a2f4915333d3b9ac4d4262a64669ae33cb78989da26992a5894e67a42e9225e85abc8ba769ba82cd09ec3e16d744e4a4ec9ac4cd721e9114da5d658ac1))
(br 96 (br 148 (k 8 14 0x26b2d1149590f4b5399a88b6d2dacd2daa9137576da89e1495a0e1a6bd16eb69a75d1153506b99916a98989badb352a59a5048d45d356144d62695d75736119e959765759d5b4a0d3442d128bcb5ae9d895a859a3359d0ca59d756d1342d5176b9772d5cd241a69bd745cd7ea0a97492a51a1159d5345a8f29bd74fa2d4d31a71335c6fa257a2fcd366c946b94b43da53e89a226bf27689cdcd343d1aa68df45e5ac5) (k 8 14 0x645355645496335e6acd10f244ca3a96a669021ecb43352d5757219abea5a46ae66a8bd842ae9bc3d7126e8396ebb0a796acf36d7254b5e6a0b95aaaf631325caed0f978b94ee2f3d20e1a6a1d8cbb2270f9793b35e2f2525a6b96d8990f4cd3535d3b0d34b65e9ac4d8a0bd6ba770b5051744e4a256a5a3696a6ed74bcdb44cafaceb5c5e7a2965aa3f3510b4ed4145cb7c29022eb4f4ed139adf426b1254b5a2d4b745e6b2d12fd6b0a54a2f3d5cce44f52d535356b9536252d4d57289a760bb9d8b533557b1a9f1719d4f5aeb88b95dcd68349)) (br 92 (br 160 (k 7 17 0x50d074dd756751326e6db352d2342b47d4990f929b65baf4a199a5e937568fb911b64996e6b86ba4cb7bbd84899ae5d91a2b5135dd91c6e155d06da471a368d7aea5a36d9b4928a9689696b35ac92f21e8fcd626ad8afa5f1f45e9e276ad2532da185eab57d9b9611b7370f26d634adc286dc5d5992ce53d) (br 164 (k 6 12 0x12d27a5f9b6c4c5c9e8dac4e857725b53594a89433516dafa96a89433b0a96bab216f3726eaea668bcb522695912d57311748cb4d3c08d352d2da889bb355d1ae45f22a8cb54329) (br 168 (k 6 13 0x21e69a976b22edb0bec5c93a7ac75f59496d65532b2aba1f2f25ab1ab3354ec576da26e95a0ed7b08ae985a55a64b29) (k 8 15 0x15925a5651397a0428b2f57ec2c48bdace44a1a7a2ce9797e9eb42812969ea2c5c4be9eaca26145695f4b534cad2f45ba2f2db0cd45f96a899a73b16e6285fa5a559bebd2a61653e2e52e769126a5d537565023429ade48ba6b615e8812f53522f619687d11f144813e87da187d14783351439aa6ed6e06da46d4f16e6295953d61afadb2f25f5314a5b9aeb6c5e7aa115992a2624c8d25e6e5a96d878bd9685a9be3e97b790b743cda96ad65a9536dc88bf1b6b5ad49cc3c83cb54b096cd6a6a5c4c44cbd6d9264de6acd19a2fd7334d7a41e5b59b08604fb5d0f26992251af49ab345aaa43e91ace8a334d7a2d5175492e2a6a59a713aed84268ca3359d2f5c13e8bc88abd1348d62e444dd915857a4dc8d586bb851379a952ae8ae9f4cd95db54329)))) (k 7 13 0x15121e9b844d128d29244882cd2f682a88910d7a0aa34d1743caf4e32510f35e4a5799b6108234d9a48ae233545a49456f4e2a8891546da35c69b36c2ad1615a9379982b522b9c4ccda09074dd33506928ba840d7b5a849145a4a8b932c5))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, true), (138, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, false), (110, true), (136, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, false), (110, false), (108, false), (132, true), (106, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, false), (110, false), (108, false), (132, false), (106, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2.main
