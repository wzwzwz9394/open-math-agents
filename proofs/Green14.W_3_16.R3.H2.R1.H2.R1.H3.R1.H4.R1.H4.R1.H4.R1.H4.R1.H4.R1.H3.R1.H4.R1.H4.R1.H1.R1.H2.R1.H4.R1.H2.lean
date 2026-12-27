import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H4.R1.H2` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2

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
    ClosedState 114 238 (0x600021000000000000000000000000000, 0x1f07d0000000000000000000000000000) ∧
    ClosedState 114 238 (0x600020000000000000000000000000000, 0x1f07d1100000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 107
(br 91
(br 89
(br 94 (k 6 14 0x428aa3391737c12d0b2b88e9f3ca4c8717e45cdf4fa444490a22522a502510c893991b42d0e49a643d8761fcb6a709644a321967a5ca749b) (br 82 (k 6 10 0x431546d27443a443f90ed3122429365b10a44881525192253a6f0de438ee3d8fa1f4fe214da48a842164d9f4a12e53e284912e8b94451279) (br 62 (k 7 16 0x9f28c9305d566ba0e2b1144da90a848924450922d126e2f94e9923292b2458ae44864a26e8fa7f25bf886a42489032529f2a11d92afc795191250851cdca78c84e562a0a4240c945048192934ee56c4ca9d3715fc2aba40c967a27c515ca7529) (k 8 18 0x5396c6716542929722e5624cc742e43a0de3394e89464b9aa853a84b92667a1e46f1c4b992a744ec34509a2aaa4a284b127e7a5c89fa369ca8499224b98e89986825a84712733d1bf0d09b244e3252e53a4d16527ca19e8a8a7290a84898e87f24c772444fe4a71142892e53a274d13261a5511d4f542285a248992285720a6539326f9e48b96c86afc6fa846f4e9745c4594863a1031d9e89186848a425d24c6f0ba390deb12be5127a44a653a6513e4493614d58c249e94e4113f53c749150869c75094c86f26592224588ba4c9dc4c9124b14286cf53a6d2222e84d494509136d369258ea1a10555194aaa850d0a684ae53a75))))
(br 138
(k 8 19 0x276b5d0d5b44c2d67328c9ba593b44cdf418959e4192a395c26be424b54ed1b5fd5c5ca56bf8a6aba9ac651d4a559b696b4ad4b57ec2ad86fce51daa94d46d294e51da48df2956363d8357e2628561344afe3d6ba189f4767b3f01b1fe36a5a564d9762d4df425413444daf49646d2bd98889731b4acbfa6cbb318a1245294851134421937419d8bd27d65345411364f89f51ddf061379b5ed2956c3ccec849a237caebe42541344b52949b85cdc27337629375c9a2277371b49ba355d4769229ac490b1d4d5392365da76a0a73379ec5ca1a6e37e6a536828e8345355046f43212b1d5ebe1bc3d97648d7d4b2bea5a8ed6286bb5ac9f37e2f1f)
(br 82
(br 159 (k 7 14 0x7b52d2b2ec9b14eaf8bb12d1b26d3b4188fa0c9ba58d1225a74d0a324a83112d3a6e3c26d06a594b19b7c3d9369d24a37c42b449129b412e93d1f4a6a871917747529505a23ec956a60c95ab33b51ca0c5e725b136a5a56af91b2ee2f37) (br 143 (k 7 16 0x1a258dd4a8e24a0a3a992a248a9268c9434eaea1abe37e6e50d5f55e4a95ddc8dad66fa4bcb2eac49322a259524d1929192e5291bf372865066f25bba57bd0aac6e82bfaae9aa7a5de4a9598594a33af129c2ad68d9be46cd32e8dfc490a4c95134e4ba123685a529ea579308da876f1fcdfbd96a4f913692a29ea829291b5449d9ba574d) (k 8 15 0x287470de11e43976d313e85a2683abe3c4f676a1a2289a524e53d4d51144d29a3dfc20cd34f8df7727a8893d4ec51d2d43928a5b4e5628688cd51d05b8da8688cae8f6f2feb792b2576fa3d9c95a2649419a972b44eaf5f1494d6de22292a928cdbc4653963cb641a3c69a7e762233d4e513a383da7e86afc5c1fcbb18ca3b783315cb1af83f96b1b4ac46d4b42cfe830f25a906a326d3f3714e4d8ba24451c458a2a288c955513b3d3e9174749bc6c18d45a242d1326d424dd12df)))
(br 159 (br 61 (k 7 15 0x5dd4511e2f93aa494f6b56cbb2b6b1a8ed9b064d976958a693cab9765f146df9d8518569f2eeee471466f8dfad84e9fe565d8495bf5b0f32b17cbb23d7c4955b6ec5f37e7624a8dced5942706465438b81dcbd4ed3a5397eee1092f53a5f1fcbb4ecdfaf8df45ddb72d4757d5bb996cb58bb47a3e2f95b1473b4fa0c9d96b6ed3b56d3a0b94e91a4f58976d3) (br 68 (k 6 12 0x47c9c8a3258a612da6498372b56c14c9328e569acec15a6e4ed06698862848f2593a13e3a92d471b2824dd1a5363abb07d8ca8684a1a8e88352e3e9b) (k 8 19 0x4ed063388329c8f5da64931223889340a741d8b65d8852e4b568a8c28c2b13c969f1362649b276ca284c92649b24cbd1029d8e8bd2d49d264c50ba23936a14684e46737d263ba14792ec9b2d4339369d5889314286ced5b1272b02b12cc71b09e9b4f9b42eca74c91a4982651a5c90a5ab45460969328d3a09e4b4f83f8ee991629304b4994e9d2369f13e27a6cda191063b9be539264e8932d4775188324d3e264a71223ca4c6f89e9b23c9f3689c24cbb4c96a2d4775193e162469364cad45450992ac2b6aaa9ea9262d94235625a992629330d092ced5b4ac968d84f4da7cda3509b2ec960be53b1e4797aa3c6c9b2ecc645c6756676430575048d4c926235415193a09e3092d3e136bb95c24d0a4eac420c9612c778d8794da7c17499488d12aa34da51))) (br 166 (br 54 (k 7 16 0x539a238926b127c8f2249b0fa338824891b8e93548612a10d32fcfa8ea12992aa4cb244097f1dd3d5088327d6246d095383d906b113d364cad42ed5548b02224aa5463a09b68cdd3584a34245425d9811047d5a8912d44f4db14258ee21b819e8730169d9a67b24ed64e521aa93d2351e9d) (br 47 (k 5 8 0x11b28c4f93a4b13b0b2ec0de771129f23c714e86f16d4e7b) (br 40 (k 6 14 0x52519434d11d47d244c921ab53144f91e9d044a4a68a149a868aa2e8ea3e8b53453b4ad1a154b56286f27c4f23d3a7b) (k 8 19 0x285111c48d344539f49132428e36b1a1269ad43890648b149d11b42542284a720d622a9926991f4f52555c3f8b651c6c4dd8c3121a9e954d35a91f4d53b4ad1a16c832445519d8a23e339bcdf1fc6f93c37aaa9f0ee8f4e9ec276816f82d8ce81378fe4788d274621071f228df55c7f26c8f279494948326c8f2c827a3eaf9bc75174594f885284c5444c629288926811144093c4796447a7c5a98d120b08534cf63b8a71ecc6284b12245d0f67d1a6b50f6c56888d474a70de27a4a518fe539ed76317025ad3a190df28c5b13d6a339a65d9226287b23d3a270bb23c855887327c9da568d5099207727d42888e28d3447d244c94492523e6fc6c31154d326e895a883244671542e8822aa3a48a258a3508524471508a10b4c920512224ba1364f922893a89b24499628479ed3a43)))) (k 8 19 0x9ac645ece50d47450edeaf90babcac28e571f2769aa269589f2748d46d0b9babe1639bc6d35525138b9478e816e2e419a68f1bc8ba7d9f22edf0831befe6fd1d5f3d9572fd174dc4e2368d1f45caf46fc351d11e379174fb3e6f8dfa3abe7b1a91b5251d43451d57bf9beaf9ed372189aaa29ca931b4351144cb6c84a4c5c27d0637b3e6f8dfa3abe7b2891d4ac31c6c49c2cbb0d34f8decf9bea3abe7b2f97f1bc7f37d675bd2b2429aa251d57c9ea9289a8e9aa86af913174dcdb5b))))))
(br 100
(br 136 (k 6 14 0x43c588df286a8d3cf73b13995a9e6f9191ad7b4ae6e0715e97f25264a737c92cdca8d3e7624a8ca1b5753c92a4244a3337a9a7c37e32868a528d0962d1c4f9468c89da964b17) (k 8 15 0x4f9425a94ac523a4ed255525687a268ea430d11922c8c917434f88b2b8bf2c4a74990e50e2ea32aa1c43d90e4d5b46555495285468513e5a94e27c4eac4a74b94345d3b2776b0fa8ca1a2c94c5d10a9f92643a7667162a188527c6a27cb1258ee71598612c54a27e9f21d6b256a9a868fc2c4869eafa7f3b3d89592b3d9169f21d6b09db096290cec52c5d47250a7a7e7b9d94f4fc9fa6e41514a78c20f90db48613891942947474f8b32951514f51d3e8f91663892a874f47d667b85885a3b493145994b258bc6c5897a2268ea4353498a99629312c6326e6f17a48962908bd8c8a3899ee7656d434dc29e32a18972964b3b21a8cd1c92a428ea1b534f84bac4bf2f48929515858bd14263a94b113e2f94a44ad62edf))
(br 94 (br 111 (k 7 12 0x11ea52c5151063e98a18a1fe7b5b3d90d4488cced1742e2a2548952a7c2973b4987b4ed3e4ec3ba9a9c4996243a2abf05729c67155351fcaf9ec57e4a8c9be7650d3513b198b89d8f68dc65434d47f2d53eb3) (br 136 (k 7 13 0x4ac46d3e4d841a7d172ecf651d0f45c8634cbf26cbb2e4a2276afa2e9ba7ca72f94f4ad354f4d1224c536d6c2253e1fc41a7c32907571374f43cf624d171069f4788786468a1d37126334ca94af926a095f3d8bb879172fcd34fa8eb313d4de76b59354e5214de2f15) (k 8 15 0x17652b14ad9664d67f0d23a94a573d10e37926b5943af8994dd5f9d8854f91742d2b4ec4ae9eaf9178790fabd6cf64eca8a32464f6a0c5c9a9269f9f8276829345c5998e4dc2c42974a7a725a8b91f50a7b27d4b250c52953dad8da3449103f9ee2e87aaf5b1171b5abade848ba17939288b89122d5143d1752c96d21c429d268b8a54fc967e44a3d150b35dd15a7aae9f94f2fd372b659d1d0e294b345452cfd3716a2cca5a7975266834714fa38e24950b774f8895dc4d93ea5132439723dacd15858d12a2b0a82316733d0d34d47f2fc9f59a7e34d4b2514a8acde2f1b))) (br 79 (k 7 18 0x2229927a50a14df07918d298d9320fa9d0e269906956394256ca1669727b2364c8a14359a5f9733f04a8e31b6984ab4d32889be2859a5c946b316a97049543408c246d4248b7c28e9dc6d256fc4420d164893a8f11b22e22309224ba8d8a09192ae22ea22c569841911378df50b159a12a4b942c734ca3588225a6851e4a1444df28d661bea149492b4ca35a84096262a8d1123572a5) (br 76 (k 7 17 0xa72fcbb17642c2ee4a89c5cde42e1e8f8cd6f89cc5d0bc989c9bd1f37f0a7b2761ee2e85ddc32892d35a21f509083639a65d96a7b4ada43d9273f1a6858e65d88ba8ed324c68c2d0a4950d4eacc42cca389426891a5aa5c4d91d1f49d0fa4ea3a9314717142489a30b628c56690e26c68c2c4acde8fa1e85b4d660de9fcec4452a62a9250913175d96aa5) (br 73 (k 7 15 0x8f37c21729495174749b6f91e24ad14e51124546c509b6fa22b307b888d151ae48ba6e56d2b4dca553e221c6be9c91d44c8bc461e25e7e2224ba157e12a68a94974fc9b1a24dacca6a7e4656652b3459afdbe18e9d0cd32a3242a94bf4789723d46b1) (k 8 17 0x46d434957f4456f57c8f05b8c9369aabe4bb7c51d1e13b57af9254ae9e46e7e57d8726c3e9a25896a976fa94296362c54f8889731cc56fa34276df43d1f3d8df51d2e2fd5f51d6622251d3ca78853463f4723c58b7d4a2aea553c33562df2fc6fd1ea687052c6e9eaf94f57d1a2cdbe10a52c6c8f51c5fb7d0e6f0a72850a6f8912eca728cd33d8539a67b9f89513b351464ec6446d2a4893a88b4d663444fc69d3cc529f433dc6c5d9a2669626298e1ed1959c4446d8e8f08f8c8563d8652d4831ecfe23a8316c7b1e58aa318e5a93550d66df52837e3a8f9ed3f1444285d94642cf5378d93546451cde222d5bea546c5c46c46d2937a548728491599065f87b1bd2e4d88531c42a6c97528d118eb1284b52fd1e11eb112258a5c3454a4e98a4bad4bf6f89731cb92fd1b0b)))))))
(br 135
(br 137 (k 7 11 0x17e932ac8ab6c5e9622f4b13751e5f8dd4558f2f17e6dabe21ca7558c7978a73d8ab21c9729c97b1d1f250c7529924bd775584baae8eaf85a9569718e3b91ea5455b6cb17ed51626397a5397e296b5a5ec726cbf49abedf) (br 102 (br 159 (k 4 7 0x8f474a0a924a50b2550d5913e5d97ed5) (br 78 (k 7 12 0x21c99a3e9b29a45d666e94152d8c9aa5e4bcd5909374ae239f1ba5292b4ceb79511742d666e90d4ceb78b0a9234c54f90e559364cd174bd116f97f7714e29a6e94b25356a646972374a588d3ca0a6697a431d) (br 60 (k 7 15 0xa0acd5b374a4c54a0a6b692d28ab036126b1116652a2b2908d4d53e63ddc42d66448a1195254454a6e8dd8ad64a0a866aa5f1d25694a5e9b9439992f4ce2a1aa97a22437028726c26d3f7722a8fa6695d3c97c76ebab1352350b6a595439254bd3626b5944529cf91547d2f4a52bc58b318aa537515c0846a7cc7bb92f8ee64599b627ca56588bacc52a1aab32dbe2cd8f63) (br 51 (k 7 15 0x21d95604a3a5297a6d8b15751d2bb6ddc94a5f1d286bba92a3a6e95d3c23cd5599b61b69f658a3a5eb332dbe36cbd63859aad7f6316d4750ebb936a789ba2f155355b374b3b1eac9ba5236eda1ec5e962df2571132cd5b1a3b992c64554da0941cab66c592f49561c0941bb9174dd2ba7a3a32eb26a92b888b34565375) (k 8 16 0x344b1444ac9aa88a1c4950d43e54506b288a6cb0b2258a239f2c2a0962c8a238b222a090bace04a08cb536b26aa237724ab4ac2a09aa88d3ca0ad286a5297c74558d5599961cd7e32cb31965f9cdbe13e4d99655b7cbf1588ba3cb618aa5374b36382f5be9f0b94fb2cab0d54fa2e5590eb310eb3a2e8f2fc529ba48966c72186591e5f9fcb51baa91565991e5f8c22156a4890c5f96ca0a229092142886c7068b332c2b2fc92a2a8ea8e97a5286a3e9bb7c45d1e5b166c71965596645d1e5f98e430f9414445f9cc5b29a6e966c7252a0a228aaa459ad4559665f98e2fcab308b6488bf5a90c6363))))) (br 142 (k 8 19 0x5053f030a2c675449932dbb390a3b7579a8cbc51d434593a9f94d51da64bd5f5344ce5ea5da53f45ca6b6ea2354df346b2948dfa0cf432e8628e8bcf5ab5b29aa088725d47a1d5437672a8a7e9995128e6db2c6da8ed5282a8b7e7b4f14736e72344ab6f8a554cab978455326fce46ea9b2f4fe87491513168e4fabe558b128699978bd2adbe1569751c69a1daa1566d8e74d5a497375970d1335053d6a9415269aa18ab42dbf1f0cb4fa164bd5342cbf6f869b1e9f5ac94cbcab36d0b25eb6abe85ddd0e2acdb1b685ddd2e574a1a5ea7aee9fd45815e4a8a1769162d0aa2c0ce55929e9fa8669d062e47d2f13e979b69b117184932965da454a689b6c514b56e828ba730b6392f65ca89c4399fc65b4c6f8a9d452997a6d4f25) (k 7 15 0x5846dc84b1296aaa8e4f541455474cd21a78675fd579ba57110c3d3d6388d0c50caca87374ac958f77788ce48a88593a9f216975289ea5cbf55962cb08b559665d890a34a91669fb153e1529f3b8973f98723f7558c6734d0e42cd35fb552f))))
(br 111
(br 137
(br 91 (k 8 17 0xc9556beb3a2f332d68bd5d2f4fc19e2a9f84705e339bc18d8a68a5cf657cbf4dc573b155af864d7d399da2e57ca59fd6c57d3f45eb6cd81dd7c2f17c57d17ada7e4727ebf4de764b05aa72a547d3756cbba773f25d2c4747b26e83528afa77374bd1f8a89dabe2f94a7b29c1debeb38ce2fa4c259263d8be52b4ec7a0e7e26a64d7eb71b23e5449d55d3f6ed1f46cf646f6657c8faaf7b12e52d2cc652d37498aaccd354dd6747f364fca5c793755d5b1935fc1823e1c9752c3163a64d7c64d5d379d96764d632775f22abbe6ca508f732766f4de5e9b) (k 7 16 0x8eb3633a9c09c5fa6ebfcef4e067d3aab3bcd9a7c189b8ce8ececae4dd673789db1d6f59d57c7957b5852a5c9bafa4c31cd5344bd2fca7273575bd679d85fcec9b32ebe8fa1c0a943aae9ba6c9331c2da6ea726f9352864996a914649ac4bf1263d93b21c7b51af5ba4e5418a83da9e7f2f09bced4a4ba7ead828d928ecec9f92eada2d7e1933b1ad8e26a8ea949914643b259717))
(br 132
(k 8 19 0x48a3a45d0b519362529291311184912853e22e9f42d96c522e494c54facc528a16688342c85a7d1722f1d658b59329121ca13348b94f1d5faac3a919668bab44a0a7f1914a3ac963a534a54fc972cc8ca4acd4f8bf48ac4495662649120d7e13eb362b54284711432863e90a6edd1424da7690a6e9ac6452a17255591724aab29ca15f84fa2e888c248942a56294d23e7b25ca528562c903dddd8942d6508ea3e50a526d2527b1369748a35a25f87d1d49127d624c8a6a2aa14959214ea08b348afc50b253a0fa4fcb392a742cc7b3ea92b16a84953d48942448dca4a324fcb392a6e2acec4de2a5992c4485b4b9324e891265665f12524a895949f9f9692252e3249f4750b8a87b27d669b05a6aeb3ced0b51d1f4dd2e2764dcdd1f8a9667362891184a1444a494e92a6e3a906d126e92b1d4ab7)
(br 102
(br 82 (k 7 12 0x28429e3a48b448ba168db74c50ee639668b917345571f0c54fa76284d13162e99a5e8fa2a94cdc2ae2e6389b23c894394e2ccab29d2210ba8c75492c8b32c45897a639bc792d53e2829f2ad0b418b164c945e49116591628378f29f18a55a0cc9929a311) (br 100 (k 7 16 0x53c347d49499a769f8ee538e23e8ab5093f929ec1422a57e53c6429e32aeabea1d267e6d1614967f690f6a487b50d342227d588b242d17358b13b90650843a0d464648caa54e21c31a6d1713290962a7242a15589f26e9b20ca7284a363822d5691214932229927455a16a329d7edd1324d98e4f946538a71d6325e96b151214f922499324e8a329d7e4d96a89) (k 8 15 0xdd4590222cda9110e2fa6e831434350b6ea4a8cc745551d6e8da50d3448a3250c5488925444b4a231906a889fc51d1133a6e9b488b1c5d3722c40d1d552aa869d552067a393e53e557f50acc5093a1424c93a9f1d499a4a83475ba554994762acb13f2ce8e6750d4963a4fad44dd254355662d465393e28d5b29c651c47d156d1494f626e9f2644fa74b529d122331d156a18fe910fe3e8aa9f4d5664662abd0891ed154f96a4c93a5489f50936454a1558b52ac6d454a15f846569444cf470fe1dd254da7c92c7566d5049c6492c749f59919a6819567191c6920ceb34fc26d671d6884facc515084651f33d1d63222909d429b354ce3285a5e9093753e222236392a7c54686a48718c89329e4b1d6e81f4b32853e267473ac649127694a4b1d1228ea4b4953cf6b1)))
(br 142
(br 82 (k 8 16 0xbd2c4b3324c713f4cefe6e8a7374cba1b4450d6da8a829cd3c9da82b4ab294d548fad297a7694a72c51625a9665b98e2e3436289fc7d4113247c49c4ca4834eda349050d6a639665b9759d0252d69a3512499688ca2a2d13e8a497a208b291184a4a52d162cf46394e5596a648bd2ccb1324cb1568614e4bb2cb52ccc7162c94d94117ab7d0d1b4ed4b47d4f858a0a24a493fa884bd0e52acb447d31d6e22c4e503811849796e8ba7b5118e4bb458b25) (br 67 (k 7 16 0x4655653af48d2645197e58a5c2dc9f112ab4e84bafdaa468893553258853ac5a34d08f20ca39929f5e9264d88caf54e4b82ca427920c912648b29c976888b6598e5f83383ebd162bf32c3fa324db244291a5f9a24b962431a28b55b7447dba9e9a315) (br 62 (k 7 18 0x575253755526697c351f27a99a4a4f6722f6b6cf51fc093d27b39b48c54f65214ec91464faf632910995b8a713d4650d3889fb6a4a53acc7b2244f899638ce59ace53b757a29cbd64d4421a7133aa6db49ea1a8329d6e16ec52ccb52f5ab710971664ba2a7111538aeaa6db4835bb44689ba4bd3359eaa2f4d5a7c844fece8fa9ea192529d66166bd1b67a2cda24e51953d2547dbab1) (br 57 (k 6 14 0x12e4fadc5ba8c8b274bf16e3d93eb329cb117f5cd674ed4346cd1aff4747c8acbd6e5384ba2ab72d59225cb3375629b) (br 52 (k 5 11 0xbf13a5593eb393921499a398ebd0bd5193e5594ea8b2462b54b116a6a966235a26298e9b) (br 47 (k 7 15 0x132929e4a36296a4293a63adc62b544e9465396ac914633966638d12fc1bade264751e90d2a33914c9a46b149f96644af45f9669d2156e5384eafc9ca2ea3af55605340adc9d1b48537444af44eaaca764851b24bf13ac52f5aa91) (br 42 (k 7 14 0x85cfc5e98a6ad451b0bd344b75598e4f93a598dd58d8ca4a4a6e8ab2cca32c6da1b4533553de389c9b4d54f76625e94e44d1166b6ddf3e1671722a59adcc7c592c6e98a68853ce485536324567a505294e64b3b0b3b398e539634f166338ee1a2891b44e90ab31a3155b8d15398e9b) (k 8 19 0xab2c4b3156b716251c8d55a174f18a688b13442dca79fca541928d1505299e93f17a6498a671e49d8ccec0792652240a42c5214a094e9d2d4711024c91a3a8da33b3f1e51b5ab456e16e90b14992ac38a4292ad5aa2744eadca329cb5648c932c4b966d112664b75629b17a3a9aa2cc9f6289dadd431565893f0b314ce27667cc8c517a6a98a67a88bd1945d1d4d516e59b14f227ca72c636324c70b7589124cb548521a449962c5a2b509913d6e0eab75196ac54d8dc599625b8b30cea88f2ab2c46e538c524aa98c3430c23c93b1922b3d9d8b331ca72c69e044c958ab718ad516ac916ab14d90422d464e94731c44add3e0676ea2a44af499354d12a2c911241a2ab751d560f6b727c5baad6637562125cbb5ebfa3eb71fc6716e599dc2cd155bb1d364b))))))))
(k 8 19 0x14922e85850962c920e3edd0bd48906d109142b124c8a1c6c9d9ccf468c442756e549564a45b98b1953d4318a6399e8e16a62b54dd31d3e534dd31e726045598a53b7428e3297a2292a759216325097629525b9625996a1bb115457a9f1ba555a2a193a7516288a4ac95284f8ea9c9a2b71a2b116a29c6f6e92e1bd4f3db2411b88aa2c5222bd4fa8e495929ca94fa111654a38ca4ac9344c708f639a29ea950e16e50b24a329ca9192b12cc24bad1145966585574175244f64a8a9327928d6e54b144554b5b92ec713d1f48d5bb448da8297a168aa7299a5237489889432dc4b8f288b149fb44c992a95233b)))))
(br 99
(br 151 (k 8 16 0x9bb14d113989a16889a28ed5489d3c28cb789d2489a3a85cac289528b8d63e87d1e58b2510b2a59a8e91b44437a8c8f5288726d2611dbba953207151a1a8da22cd1a686c759210e4dae43f8df775bacc2e51d5892a4c98a474b95b8d1162489a229262c74cda8a83252a248a82244cd68a6468a149298a68c449ece54b690c9236a8a72a59d93d29c68c95494e5218e8a1282a53259b4d09b27d3b58d455c93b2652b26cbb899514863a11e275464cd04488ea8eb4427cbba0a3a68de48d8b98bac666a268edc426682c88cb68da414f895352548a8e1ed764f8914cd4495a2e5263b391514e6762e4bb8985966c454a2ec47ea290a22cd27288a94549371304d9472544ea29ca42b6c7592dd25629e69ae57aa291f8e8d34d44e66e379a6b78999a27a629a2b692b88a531b222d3528d347d9315) (br 143 (k 7 14 0x9944eae42adcc922658d4b21289d5d9626485b4a94848db659a7153748ad84b31525da125f8cd425622568ba8aa0a671d292389218c93732da3095bd341e4c934d4a4b8b9cd8b932c9bc79378b909282b1c761615f45e7a29b4ba0a671d27aa4966a6a529ba17092d7135b8a8a9a64a95b72514727c94c2e1251c9f42e8a42c8aa7d9a4258b6d89f1ed6b36e9e36e271b) (br 139 (k 8 16 0x4d5092a6a3a371d2369aa8e29b515063b3b18a29515376362ce22334b92fc8751c7365a733716684d8462c738ea6a9d8bbc6cb74ee6eb1d6c8ea9aaba22546729a91b36c8dd34cb4e66f4f236a6ac2ab94f4ee6a9991b545339c8a69bb1b28ecb4e66f4905293b8ed356117f9dce56e668cd2e509475961673b2eccb18a59b34b988c645d9929c89729452b74b35c859aec9ab259a5054f29f392829ca324e58a68cee3b25032d3b3789f4f1fc2da3d4a0fec591ea5b4925ad865976a5325bb13) (k 8 16 0x46d1123b3d14b1323a8499a46d11233399d93689dfc476729aa52426322733b556669e8849cd3b95d7c2962259888ced33a69976f2368ea82336ba99a1221299dfd6f65ca712a5c9ba4797c88b3e734ee5646d39a491b4ae7a2666e99653a371d3361a9f19692a2621c6336c8491b46adc85a2a2dd5342c938482de36a59d91b32d9a6faf8a50a6a34cb42e122967642c8d5ca26b73f91546d1122a929ba52cec4453b28d4a29e2a6eae43144da16cb52850936a518a5299688c5426d4a4ed356e58c248a8a152853a94a16eb353e54c92a730b44cb12f4db5fcdc46cc1b2d534f9255344fc6c92d5caaa1e7646d216d92110e23d6252992178ae2f8de2c4b326ea5324699666f49869d6d3717ca54f9b71b1378da6a9086f27e57110c1aa69f1ed4a6db2e8f4f))))
(br 95
(br 102
(k 8 17 0x912745456148453a264a991424e97f655331b097a4b0b24c9f9b854a7eae539258ba8d110cb508e29298a2772544d1132d0b1414ccc23793253cbc55d37929962654197c7c9293288997176e82868ba1a88a665e45d9651b746ecdcbe26484a8c8bb2c5cc462a2650d21497a2e9ba8c286dd31532389375191e23c862fc967e44566ab232a4a4aaaa1a0e349292b0a045926e4962f3f10b9f927852b242e7f7722e9bd6c8bda512217615b464d24be9928fc662a27c912acda22e9593ea10ee9b93e8ba74b559b546a9172652f49497a267e226b61379fab7253693759c3249f92c5d0d5991945e2abd)
(br 132
(br 139 (k 7 13 0xd54451b1bb331566a96e464b9314ddb88d52c4b7cd93746c9bc845c98a6edc71a9f26e4ca3648d8c11a975a53f535152cdaa55962bb0b93154947c9dcf56e22b3d3759616319282b9315aa16e4f9626ecf5218dc7413ad5166b70becb8c959485354558a445bac9) (k 8 19 0x324b112e59897455968dadc95e0c4ba9a59a376b29a598b95bb06ab09f32529a1a8aa084b95c2c4cd254f69a4ce2adb1296aa4aaf93e276ab27c92b6d5f1deae4ec48b6d0b23c85a8d2e46c8cceece46ca35388e8da9e8ba42d1b3e862a44852c5aa5a8dc8c98aaaa9292cec1aa92b069328c6395a366d9571307d4e9aa5a92c9da4a99a2658892aaa62a7a6d66481164fa5508924a7d4f53a648418b66da16916296a5f058a4b1d428aa25cb1214fa9e8974685f25c5b18cdb4eae56f3f2ceab9566d8db14eab0976aa370b9fd3c4951195996574aea7ab3224beaba9ec54bea7a58d6c64915aad3492a36dd9d888a36519969f0cb4555b5342fac73f4fb54b112b12c5b50d1b8aa9a55d1b9fadebe4ac65b2464a564acc9bb97caa99295cec92a574f21e1737))
(br 92
(k 8 18 0x22ebd2351d1471f04ea244e9f4752356e1f45e91a3ea25aa5844112655a44814289bace23a2e33b543ea3a46adc851a942588d546c899432fadc861123a8fa46adc4fb54a12c4a33f1333eace1f4371cc8758d3b53e6e214432c4510b29a90b5511d2fac74359e7e50d6c408a222e5ab5420d4e8ba3eb74688512249946d526e8ba3edb3e913276b1a6689cdc4d66f4f29e99a833f47cb1c5d7a3552f4e45ba85411a7218ec5445d0b23440a7c3944469a4daa16ccb42c27d961da4a85c7d175ba5c4ad625585711c6729c19cc245aad4624a88aad0add)
(br 137 (br 159 (br 52 (k 3 4 0x45cdb2326aaac97) (br 47 (k 5 8 0x1b68dc6525374559b658cc95ba6f550932dcdb48b1455aa30d) (br 42 (k 5 11 0x1f42c47d5ba36478b1465aa6d1b65b90c4e4fa4494499a9f15236dd) (k 8 20 0x5dc5cb736c62c8b56e2e355261472b46d6e0da44add195591b6da442de5e54541929156a9378ddb46aa37591aa8dd143762e8d8ce28d4e2acdb46d1510d6e4bc746d96e4b83c2dcd50e299368a221933465126e92e46c49b54a32366d92eb73e8648b9b614d6e5588c5191b36d6e2acdb1568d9b6b7488b46d8ce5392e25e8dc75a96357f4e52b3883b22cab36d1b6492b2aec64ae6e3711e6da366a91b36cab5b845c5cdb0c6299b6b73e904264a33e84696ab74bd2546cd53688f2dc86354892887d8a9ba4b)))) (k 6 11 0x11525cdd1b65191fb485bccd254d6b62648515711156cb6ec5c5b8cb2771b4e62a32d1b6ecdc2c72b46ccb5b99255847ac4bb1fc9328c51af423d0eab6e89ace4aa9a662ca62b2f)) (br 159 (br 52 (k 6 11 0x89c88b294a3291122711255550dbb8494998bddc96494c54369e9dd44314916aa5e8ddc48b94e6e92eb10db92a3741) (k 8 18 0x5242dd22a0c94dd12f8b9695fc1f4f56e4bece42c2d6162dadc9f16eab36eee372a29ca922dcd58c8d54be56252a4b42912c5419295128492a1a35232a4da55320cec4f469c94929baacd0c418b8dbc391750ca3bb8ceb394f4f1162d8d655a166d8b745e7614258c5da15046724a3eab2a0add67b181f6a2a0c5ca7a7954122d54bd1b0fa50a64a38b8ce234bd0fa44a74a32d4430672f52269946b34556e4b0b2314dd494e213a4c9c4625dc6f264dd4081f53292a66b716e6da5c6e90aa71ba92c5c9ca4a42c64495198b8c9355254b8c953f444353d496a2c4864d46d225e9246eb2494858cf042dc86dc90dc6862adca745cde428bd6e93949633b113a5e8b762e845b4c558e7a2f64a869ba8ce048c9ba4297b7148869c942352319376825f)) (k 8 19 0x4f6a29c92511287a48b729c872fd342ac7dbbb4ecb90eb3acc10e53c947da8a7290b74629ba9ca7b15132244dd8c942628bb9ba58ae2a8d0d414852fa49435052f18b3b12e5991e8792859a2a46dba872a33b9e89d25cb323210a6edae86912f8c511e6288f2cd0f2518a369bb3d3493d19648c6525374e60b1a1a82aca724bc9458b74a127228e7699c641fd668a92f3d3ec5c34c8d4394e5042cd2f50ea2a0c94c5285491a6b4a82a2969a8cf62f4f16e8b88b8ae32c774fa16339b77759cb49669e946b71b897a8aa0b3ec5a7b171668aadc9645e9e2dc7d53d2e2ccdd59c9734820d2f32cfab727cdb398b345465932dd1969724a65a2c4ba750f1f))))))
(br 143
(br 91
(br 137 (k 7 14 0x49535504bb88e992cbb5937b0857d85a8aab334f5575054b92a5c97a6e51d33ab89ea4b57c2b3e13b254b91b26f5725f26112852aa4ce3b2523a99b4a9412eabd066e9aa5f1504deab414d458e4b1dbb8c9c191ba398b36c7b2ee2f3f) (br 132 (br 77 (k 6 16 0x4a51d53521494b9cdd412e6b1f2ca5a865da36bdd1c5cc3785e9c535854566e1ba7a92e6cb6922a0e3c4f9924fd4da3e0d3313fa59474fd0619d5637b6c52c948dca34ceae18c7b60d2f5f) (br 67 (k 5 9 0x454b324a9b97265976a51a236a345c992d529a5c94a9d) (br 57 (k 6 13 0x46d574948ea8eb1d34b32c695a6f1527a95a4b690aed251d14359e3b455044bd1e564ae662db43515419485a93f4323b339294d19c9732e6f7716f55d4a2ee92c2d4b32d2e4ce9a4ae2b8b) (br 47 (k 7 13 0x5ad572af5f22bb727f474dd1718a4489ba66c527f253e8ab68891184811224bb45415284b94abe9f450ee2a09a292c748d275737711db4a2aa6966344b318a68a943e9258e91a4eae6efc71324e88ae44b32257b488a32cc9d5c88eb4444a454b9f24aa4a7a244894558a68889314d152868a8c9f275738b) (k 8 14 0x42d0d4d1b475174d50e214906929967d125284d13e9545350b4494259a9436ccbae8cb4cd258eae444877344fa5987517489354309661aad29e9f46e2427d3445a8dcaa2ccbb20cb5a7acb27a9f93f92a6e6588d4a196972749f0cb2cd3e375cd8c5192e28c9f5297232c832acb9b1e2c92a6e2ccbb4f94b0d868a94b9188b9238b92e8a514b152cf2265828e6f4d1573f18a68c54b31128a966b90631dcba1dcb318d1234d3e65a96ee1a655e0c529664f9723326e2ae7e1f4d18a9662cd724dc8332d4b77d98529745c91c9ba4292a66890ab2ed4a8a937449676332f3e4fc51c544790665a948aae7164b))))) (br 142 (k 8 19 0x972951515d4cf0a32ad15e4a4dad515045b6a2afcceee22eb5d8c525a25aa67772d6565498baa25f26e7e284d15062b4309d9996a45d410beb1871a19f4a0ae49b9f894a827d4cd17599415d62ad528e8b868e455546468b02b897d69232b4a956d1a28bd4469ad2aad24aea6e7ea293fa09772945f29673145bbd8e5634457cf648adb51506674d0bdadf432874d5253da8ad229258aa3432a34d5a53db18a0da4892cd4da58d3dac558b65d9b6c5a877722f63036ea294ddd97b9ac6d3a969b9f825eee6dabe5dcdb57e9a2d3775ae7f5199c942df6919c4db1665a66a5d34b3a88b394a2b2f) (k 7 12 0x2665ac647d4f4a6a84488ead109b67c52e2d81b49554ae2a62c9b9f85e88cd16bab59f53311a3eafa2957ad1496ee5a53d13fa0b2a7d5e56b1555c6b29fccc8aa7f17496da28e97ac22f55d4f6b2d11a36b10baca429ba5f171a2b0c96c6b9))))
(br 79 (k 8 17 0xa329f1b14d58b2ca49ba224dd0bb8ba3e4a2ce3627e62c94ab36d1b4c8598c92cd12a28db1b8e777112871771ccee3390f8b28e8bd3d464345348d5d9528928457d363facc8cc55aa294a922aab1636e88ca84dd4954ab165b344e9065e8ab37436ca52acdd25eb245e8a25d174ad47a7d0c20e824596b1b2b221c6725e9f255188d1b6a3a2f3f28e9fa2eb31b7156a8972d292a951565ae46294a2adb6588dd2cc873359209d438be66936ab2e48bac2bb2c5962e48b9b73f224aca83151218caaa44d3464d3f5368eb36a9374a45994aa6a7f4742c43b6e3625d3726f5363d832ac62abf7708769d57a1a6f0b27edb92c244b90b8ba8e25cb3287156a94712e4f68e8bb569a14a8ad0c4baeea3a574d658db29437ae66dabf7715685a5c536a2a0a7a9fc5e4a21d17297474a65f1d) (k 5 7 0xc92ec558bb52973251258e9325d992cb2663e90e399224756b51d72d5)))
(br 151
(br 91 (br 137 (k 7 12 0xbb1cf0e69aae1d4bb3f9f40f8ff9b2a43e9726898a18a3edb4a2a92b89a30d2e433b335d2a31d44da46894e628fe4795113b413e87d34551504be2a25de1d731925dac75f2ad361fd721729d52cfca2a720bbafb13554e68315) (br 142 (k 8 16 0x524aaa1a92a7a27a92b3224baa8ad0aba5745f2e4a551692284b3a66d1c490d5153d21a4da8e9e94b49c093d526e33f28e4ed2bae9818dd3434571aac546464a9e9726061a6054ba4ae2524b958da429d7932da235a68a2f4d179cca2f692862af16d99373f92ace18b2ed3392a773f64d69aa93f125346ee26e7f43a482670eb3d3462a2eb3da53f9ed442cf0da689b6294daa972a483eddd4d959791a7558ac84515475467a27ea6cf69339) (k 8 15 0x1433d5248da2e88b446493f5da724a51544462aec751763ad545098a9f4e54a27cc94e4a53988aa7ebb24a50a6e86b2539142689419289faa8ea3152995a72a53e963325394394d17f1ab495064a85a373f27f15111545129e85d225a26292950a72a548cec85b164da5646d17496d224a9ccee7e2772b8a85153fae93ac6cac539a3375244f95725bb892d54526eec593f9dcac2f4f246a7d47b68ae9f53d4dc95a6e9eb45172d29fc96c6b9))) (k 7 12 0x11b34c5d89f2ecc9a1852d0d839bd145cd8c4fa72325390a39ba7d4a13ea59ecec5da9e648dd285513153e27cbb1bac9a48c918a9daeca89528598b6392b346993fa89514f8dd2a349a189f93f5158ca8da64b1d14a50a7f1314327d258e84458aa789ad0e929f66a268f))
(br 139
(br 91
(br 137 (k 5 8 0xff6914a8f11d52e3c4cefeafd6c2731d234d56289dce557508a52751f3f) (k 8 15 0x1769cc6450cf4d127e314bd4fb1a1bc9f2c53f5da824fe733b26e3153e3a922c6a4a2825893e9fced9f21d76b8db49b8fa509a25bc8f2169bdfd8f4fe77632775908d93a9f4ff3e27d47b689fce7162735f4391b48455a7ead9b737496c626e4192e9f24aa4cfe76b927e27ea2ac74d4e6761cc8762d1b17fa8aca8da833b1595155fc5cfe7a4ed3d57d33b394d29a9fcf4cb46eb64ecafce4adc6c9c9aa5c8429725f9ecfe922149ccf429487c690a8f121cfa7c9ca8268d7c4fac4215512f99fc6ac658cfe865bca4ac6aeced3957c2c6fecf93eafd0c6058d489a23e97258ad25967256e82a8cfe4b1d1579994d4d686a09359fa42534629724fd0d3f9d8a0d0d5f4ceceb08a1cd51d4fca1ccd21a482945fa6ac68a9676f1159d8e6b1a7ca697665d7d3f9b8a6abe546868dc7425ca59d90ebb2d2c9d1c2fcfe7b09))
(br 83 (k 7 17 0x46c2ec8b1ed3ec7adf11264cb23c92d6446d3c17a5dcf5218d99652672132649f4d132da60bb344fe9fd0c7110a65b4e4a2ec8f28ccb8cc74689ba474bb658d1888c92eca1a7e9dc764a27c92a3ca332c9dcfe32cd1a250dba27f43a48b532c52956bb9e8cb8cc242c525428a3d3c3da7e224fc9325cb151ae45a525a7ade496b623ca128e7f13) (br 71 (k 6 11 0xb10633164a15637cee32cd1cc234a12ad9a8719a91222464c56a9630919a4399659a94488e636cfa898b52c54a97) (br 67 (br 79 (k 8 20 0xa50cb9ba7a99d143264a9ba66cd15350e4a9ea671d0b19ba669e9430932e9b8cb2547114c2f0c65297c8aa9a529de8614b4519258c251d3373a17743238a5c593d4645894b4362cfa146bb1ec69c6d0b25c3daad6632d439f286d188eb3509af8294c90f9a655d0d5768d5b3b8ab20cd34972fcf2e6b6a92ada4a2e4d32f4b32acbe2cc5e2646b19cb3116a3146ab28e55b2e6e1979f55cefbf0cfc66664266a9ca76b0ab617266e7d3b9b93b4251d9e91d92ebcadae628cab32e6e5e72e4f525d789e9f48e35b1646d6632d436f0a332d724959a1e63a32d4b4f) (k 5 9 0x32cc90ab5c9922aca35997cbb069abe8c94685c75666f1667f)) (br 63 (k 7 12 0x1568514c36e227b14a5a95255a645c97641a7264a8c849222ec9120d72d505dc74fa3985095659c75222acbe91b22d0988b557218aa32645c98b111115c91250b559a2844dd4f1dcb3889110c68230902a3095698a14b9ed4a9f) (br 59 (k 6 16 0x17c4f212899bc4899a5c956528c51736d254a156cdd11b84d846aa3a9cd24659aa88c64669418ec943551d49576bd8d65588eee32ca53245c99aab2f89111d6aae45db345da96c642cb334ce69f) (k 8 16 0xa92e4d32cc314d32354a3e8ab5c9222aca51a69336cbe11aa5354b136cd32cc7f4f1255dd3b44d463d85f4c85da8eb9245096acfc929ba50a7a28e322f4ab0f2174814455658a8cbe91a4fe8e2ecab2ce22d514f475aa58b2d722e463399193744e97a6aa24c528488946234716aae5222349ab1462a3761284dd17239d24658cb58cf4324736a85f65c661211958ebe234c59baec62a8ccb18a32d4259aad9a0598fad325c833dc4434cb5284833dc6c2a9526291a2f47d315064ba8c06320c6f3734c97bb88e99ac524ab92c69e2e4becb52a7c5d96259832d1128d4ac52d4b12ce9e494d59f83c9974f4640b39d9ed4f88a363154631596a5166509cc2251b8e9429113d889aa8cc246a8b388a3632cc592b353e6f)))))))
(br 137 (k 5 8 0x971fd57af962a51571bd6117b1bafc542a3414cd65bba6a4ac9b16a68c6ebf3f) (k 8 16 0x14746d354cd2b273151a31142c4ea360e64b9679f45428aa5b78ce59a2a4bddc9b4f852d657f27ca09a28a92c87196d1d7cfe5753323694a67599f87f4fc3fa7ed12beadc96c6b90a0a1658dbd4a11b50aecc5282ae8a52ce4a4bae53e2cd5b454929bebe15dcf9bc9755c53aba35525535af5ff0e454b1d6d4dab8b3454ce9f4dcec2c7152cc649774d9d888d3563a38a6966671779f17639a5eee42cae977773569ea2299a4b4d3565ca7ab31355045bbba7715b78a6a6c4492e27e2aa6ceca6d1c32cce4bddefe0bb46a94b33545348dbb9ab7f166173152254d2584b2764bd8d7665a7c5beaa959924fc2cfe274b12ba32d2f772379316d468face87dbe9431beba9ec54495335daf6658929a35551cc98dd36be2865990b2acbb4acbe529737702f9be3695d7c8decc8d89f3255585a6cafd8e7f09))))))))))
  · exact (br 110
(br 132
(br 103
(br 84 (k 8 19 0x2822be7f1f0612753d98a829fc5d33266539022af1f45d13465314f898c5c2ea698ba1689c551913328e628ca8b1f64b2c18e62a454128aabcfcad041275b731662c98f8596aea98c5a3a7f3127f492634144d3d8b8a6aeb314f632df26685a2e8aa32d50569a66d9ab4789abeaba7e6f8569b662597313562e2a73f21d13226df3545062ecb8cce4ab95abf992a393f554a3d3d4945e7251d399ec6c634bab1b478f94d53d47998db565195ae8a51c9d5448bb7c6fd5ca313e57b2e6321081606caaf89eab68231459a3271205211655c967416a8a7a8c8559cad355579c8aface5295e972d65952e52abf5729c7765cac4e5515353d4c4a8cce9e266a4a5643a7b4f55ebe54ca89a75752ca892eaf98f3315b3d8f83291b48a5d9719d2b2ca8cabea9d5ca9a9e7f25) (br 92 (k 5 9 0xd31a64e95e854e495a7e85a7a92a72ad052b1caf6292145da71116617443a4c4f917474455ed5) (k 8 20 0x12515b3915b6119a62944668a34115a62c8495a4b1108d42d665597e578c72fc59a355a6a86728c4f92646accbf62931314288ca268c23a9126293b4918a8ce1428c635d2168c911629654a910cd29682288ad276428898a216225a6ad3542ca945797e5245952b1522690af629463997e439aa6691f5683152834b14bf2ac3155e5fb542c8c72ce4236ab45471a4e88d894855149db8b5a4acb8c9511aea9522710ad5799a62846ab48895aa511b5794ac512b44d5ed5489e4519be06745d8ead2acbf1be8895a9d3552225692ab59a811338fa26988fe2a8cb318af2b48fb7d1a1be7f236be37ccb196af28cab6291f48465cc52b85a8424a989c6a22628eb7d1b4ad25858df4951b32cbf2cca58c85293a50a8d8ac9)))
(br 111 (br 106 (k 6 15 0x859528c8e29293641aaca31564fab49d92685845a1d375590b51afcd30ab9dabc0c68b93245d3e911a5522a6911254751544d229f57b1462952b3) (br 85 (k 8 20 0x9b51d0b545333147d1d485251318c8b88da454752775a54cc62e8893b8e83acc642322b297d6353c285528ca1731484b2d0e3e2af434ed1f4fe4a4651f27d112624ca2a8fd4c258be8c9371714b3b9bb2454abcb322485a764f53f4eeae139a1ac69fa773127b1d4849fac71f8b8ce4fca790f3b55d4e4ee6ebf18722b8f55d6f5dd6ba193150d254f63e4c51d4f5398b8a8c8490c5e6ecb09caa566578994959ad3) (k 8 15 0x3bb14ad31c2a513166699ed2243a624967256862cf63b3b0c7314cd8d8c78f8938e90f471965499a474ad57d8e106572351d5f9391cd67171635f98a2a4d332c8bb14a19e8c59d863aa662244a9205814c64b0b0a734a3a24b1d15a6393653d4d26087242c79daa4cb1199da9cf64648ca6290a3ea9314ad1bc8ca3e87a388cceca3a428acc45698e658a7a436b5f897a1c7ca1ade8daa2a7a3ea58c798c9616152c7294c515252a168eafe2ec921642d2144d1da8af2277314762a4e95126e9fa169dc9521465170771ee62109029d5491746448c9432a4b21628332233720d4e14e4c511204892466e9f931206764c6172527655e6263a6f131316295a59c5c494b331d2264c754a9f))) (br 99 (k 8 14 0xaaa565d95b3b2668e86f1ec8f8d9314ce2256d1c568e665a628ca56a3c2c26e98c951b8594f42cada3c7c5088f9c91d2eca9658c526f5f34e221524698a85cde371703daa74f24c6f2fe761be8e51e3e2b51146e2e17f374752147c4c66f2585b248ca568e82866f174c41c5476294269cae228f8152c547d22a323e4a56851204a16584c55a5cce4a347c5466f2524a95a631164a7ca7a2219c83475968d883474ab95f99a7b2546e3e45ca329eafa3e57c6e8edb) (br 139 (k 8 19 0xc96aaac52956ad04ce2290937484bf40ae488b14c96a8a1315969f242324a5659325689f504418ee6493e5d91639b2d1b2b57ea9057c64aac6fa18a1cdc6f2aefed50314959ba43112046f6a9ed764c84fa36d5156ad16527d4146d3256aa57e911961325293f3946d7e5689f36ca15da3c32c8f27d52a72862991a4d8f6338908811ba764ed2243a7c62acc9b6a91e2953d8d996122d52ad5a2fcab2ccc92e459b54454ab648a54fb2cad54a5c2be874ec8fa18cb23cbf62a324d8bf2ccc914e2953ecb46cad355529d0992855664ad6ab8c92954e15664a7c8f13264936a78893714254aacdb65a36cd0b32648732d1ba791db7abe8f90b32d1b4457e264912629cc453e4851347daad3) (br 143 (k 8 20 0xb9172931bdab470d532d0e32d2e9b8b9254315525c932d5a3aac929255d996db0c55191e22d2b2ccbb648c934d5a21c9b94643b2596176659a77761e9a52d2b01fd935328d3d5499a56b2cd3ab848ae4ad2bcc534c438eebb32c9b98a3b9a615f3757c8734c5c992975d8bbcd857a5f1621d96a5aaf536a84395f371dc92a9a5dccb66dcf6ae8697137a1b12bfe5c659a66695a5c90264d5d5615c49563648e6971dc874de1613dc3906870a36492550d8a2a4a521d9666d5db60c936d3d51d0cbdb364dd566da964854552e56bf92baba9a9fb568e9f26e3b8bb9aa3193eb1a5d378590b2ecd52bd0e498a3356d61aa4799687196a095a6ad5d375584f92264aa45dd0eb3aedb6bf) (k 7 11 0x324a71464c9aa2ec8b4b8afcacc59ac8bab94e9f24a6a96b15ccdab94ea1aac548d5b3aee10b254551bab94edb119476868d92b46dab0b06b555431464cb1423546549773b4f8628912e5469f1bcaf6a92b1ad430c951cecaf499434644cb14a92cd5635457c87a8adf2545464c6c92996529532b25664b361737))))))
(br 136
(br 102
(br 100 (k 7 13 0xce98b3cbf43c51d5f6797e8b9be2759987855b3ca531c539566397edf0ea36a8cab3519e97a6e8ba1e2aca331dbe5f8bf33d25a8897b3d3725e5f90f1743e86711794945d4f2c0ad3314366a58e86a89fc4f8b1aea9f8789929c4ea37176381e4a52848b2453e51ac4ab6fa6c2fe6e2acbf6f98d4cd815762f19) (br 88 (k 8 15 0x25690a674715a50458ed256eaf352c648b1b3113b332925cc853f17163b4922aba42998ab23ca367cbc8b89b56a56a71334853f3713a5181b53234a9369484a34cc95d9ca797a6eaf15f9da26a79174866e26b1744d2f0c536cdd19262a5a26a7a369ba5e91b19494cd210abcd5324d58d534b255d33a4cc4b4aa2aec668edf24a979499ba562d33528ea5dd589296a1b3abee642f292a7d179a89ad1d4b50cda992e4595ad5d5355f6d245d5726b472477ad28b5af6c4dd5bd6959d5f54dccd266251d5f14f174ae9f0f) (k 8 17 0x43471164a8931262a51a6ab36d2233cdb38818a5992a2aa0a4291434d3595e4528ba488c52948d114752c8592accf24c2cb6cc22b4af2accf24c72185212428aa44d34924a31b595a551665312ca92ae8da86c645795a3494a0e2b32b43895aa54891a262a16d9e44d9a64698a13a6d9fc8d34cc52c8cf2349336c721166998a59b49491a769348c54555d18a6fea490a6aa8964a4af2ccb1a23535909a542284a52ecdb3ca044ad0f6297e11769635515690f1dc8b5788bafd6337c4dd2b1dc8ba3abd5613a9b8c5b1923172bcdf4f90f28ca745cc52adb699003e7f4cd8c4ca2cad4f97e578ab2444590e1cc7f2447922d3e508a7a2d564654e7b22e9992253ab469a159e1773745c9ba664cd4f98c3db6b9)))
(br 144
(k 7 18 0x970914fb4cc737c24672122309256d1a6922f4678df51e76b13c96d1f46913729e5e6fa8e11ec5a7a451229f491a4796643c8d23ea93791223ece542af05449d2f489a198acf4ecbf37d3743d5f590494a767aa6af19f0f4bd172ee8663867d3d172ecc72758a2bd1550e6a699414ac43d5e45d8f4fb68c724a63d3ec6163a1936629a72f51d1731e76b9)
(br 138 (k 7 13 0x1425d9464eac6c550c4792eafa9e324db639be324db87a6c988a7a63394893137eb243e9226ebd2ec53d9e9d976a13c843e869acc55936cab4c8bd36d12af28662a6a69857cbc9d43ccf45c8b94ec7a7897a6b31b68af2eec631c639a7179d834ca7679b6a9c3c69c5eb2b9) (br 168 (k 7 16 0x4f450f622658eb4cbd354cc1e5224cc9433cc7648284bd99a4ac9488c9b48c737d3237d3d4963231ccf368c70c948b7ccf3c9374f52542857cbc2665e4993ea99b664b02c71334d69eb3a5ecf04da465e246a6df9cc4c33d474de269ca33590abcce262bd6f8c89c992912753d524244a757d0e5e37e8e282c737caf44d351bea0c666f3b) (br 180 (k 6 11 0x4d5626491748c4c1eaea2ad8c62a874f564595226496558cc45788ca46263147f46543989b42f532388f24499285) (br 72 (k 7 12 0xa4932ac9933b2e5134649586dc3c99cdc678cf2fda7170cf45d8a4d9a6df1a645f4a29f124dcbe621559894a8d90f57b1457d7d43a78df4be7611b6f91b6391731d7657b142fe2e679bf190bf4bd3b8ba8e86b4e2739) (br 66 (k 6 9 0x9ba7ab2b91a71346427caf43c9dd7d3643d3745d3ba19178c85cd5cc72b27f2242666244c3da739) (br 54 (k 5 8 0x11309957b0219f193144ce044cea626464c93166339) (br 48 (k 5 12 0x4ed1308c8c92c53aa513a551a626b191737e764ec4eb2702525711629eaaa792866339) (k 8 19 0x1474ac31d734f1bf3b112508aa33d72ccab237e331328634d1915e5d98e5cd76260eac79dab2162d3466624d5432bc4358a45e6a37e3231da7130b963aae2dd8c95d6415758b4d433169234d192c92f86cc48b8b6324db63ced3a22e979bf3b56434d192c8c5a4a1a5ecc48ba8e37e326285293e67b1da713128979bf3b564628e286a323c993310b98c8c63f98a31da7130ab4c91258abc621a6a1a322fcfe628a2a536c69ac47126c34cbd589e4890a19e66218e9d89b2463862a64ad1c53ab91e91326427626a51f48996252e048b8fa4d489a335d5253ab90fe63aaf6325e6fcec4ee57591a6a6a3214a5cb4d433169234f5a4be1b31248c52ec4d49b34e269da62b11765e88c9a652b03134ed31589e45da76ac93a8909d89b24518714eae4ab39))))))))))
(br 140
(br 111 (br 100 (k 7 14 0xa70859849d5493e629461f54f812ce5398a51cfc3b9625394622aa2aa39529c5593ea322e77083258be39b3d2226d0f311974fc7726d3e2c47126d56518b1539790f685d449f24a38ac49d5489d2164f93aa96386914f0b5fb342beb13153e678cf639794c4c55accf518cb33ca35e8a928d7f132c69f8bd0c54937a95a8951a28892c59a245753350b1d) (k 8 19 0x8e93ecd2ccd510a8aaf42423cadb3563c9328ace8b2a68e2b6d1d9a0dacd14766a7c669e49d57899276628984855d5068ecd2749093b3144cea13f3127513b885a55d9aafa49969a38c2cd0b4b353f450dec62bc4dcc56351449a6b139c866561a3a7e8baf4d333c368b699b3466d45458eac427f3b42c8711e62a7c8b9264facc4fabd7a58c7912e43a3e9bdf40e6bf2accd33e2e8f855a176721d5725dac49499668cd698b3224875e84e63a98a26995fa4c28a9ccc49ce743e91e995e9312bc0e53d9cc758a4759e0c4896454d67436a629966d1c19f4d496a290a05629109f2458a638c520cc713d3157a5899eb889f2accf19e9317672919885590eaca774710f6310e678cf98ce4af8c59da7c5e95683578a8a8a9f58c8326b398988990e5789924d6255a7c1269158d8c22471588a6ac4931245d4f99f4720d9aa9)) (br 139 (k 7 12 0x121242a92ba14abf13e0ec58dac8b5fb4d5f17eafb1e72991625998a6393a13b9cabaa515948976cd4764a8f13e17b39067aa49d58a83455282ed4a39aa4993262613eb113e992ed9a8eb2c3253e1e4852a5722a4cf89a3ad5) (k 8 16 0x2ad0b13e6d91b4ee1697146a719a98a264392635435643259d88daa4912edb62bac95c52b85cdc8d91e6ad9c27d0b4bace2726a99666d049cc95339bd7ca9b36c1aee2d695cfd560b0b164b3f46cd59d84ae7e4fa8cd3499534ed0f572be5fc9dd7c6f132afa389da651e1b689a175d28e85a76abd04a78d86db353b9290b272af9068eb6d96c72268e9135191e23aa32bd4e28298913a2a3b39287615346694a57a271b2268f152cb2268eb568e5153944d1db3895a6692b35312e6aecf08725d7257933a2a3a514af1566d89f58b351d65899d151d6a8c8b02908b6d1d2ba08c92eef345216b5d8e371f)))
(br 100
(br 144
(br 102 (k 7 14 0x42cb326c4ce8626c43aa70edeb3226f25a88b5a9a18c5ec613f1747d16ad166a193613aab16d2b1070b2a49b56cbc4cc8b56a8e9b8ad879ec15aa7534ceae8a92448592a6618b321fd0b26d3a33ca72fd3745a8c18f0b2a5463d90a4dc6c51d3b859365494f4d54747424d363dab79723e6315a4dec292d553b0a998a9251e876ba881b5623aa2b314d5374589ba9ccf2fe36df) (k 8 17 0x149274839291627d3333c9762952a3073628ea8a845a2a58c2c5fb14a9c38c53c83f90662d84acc94b5d36a2df0c526ea198a7914f1b605516f81771765a7c7b4bcad28c45d5a51b1c428a9216ea149a3a1699ac4c5454f2244a39e46314ba390e52e5f97556a221d1745b7e629b21e9790e4d84896745cfe398ab2549727cb13ed0c589569b032b3a24ac4ad98a8b0b09ccc4615897ac512f51e864da1662d2462c35be237175d90b4ad8f1d23662ada9a892a669f126a713e85afd4611b4e53a8acd451db58eb9))
(br 156
(br 84 (k 8 14 0x494c74352f54410e55b7d0f13f31ea667a769192a1a315691beb12462e45cc713f5456322d32918aa573112b5892213fa999e63ad687c9458c5d2b9884c487245be63c951b45e76a508ba769f28dbe27e9751d17678df2c57e45571604496ca49517628998acc44c51b6fa4a8bac46fa2ea1c480ad7f17131abace9b9338bb7ccf19ea9c3ef61575d67667a1edf19e6fccd15179de9c164555528df5ae632f1bf1b1794c61e2af5336e7ea7c96a213a62a851507152ab35128e8bac66b13) (k 8 18 0x45a446d2753ec557c4fd0c52cd47f21c9b09bd4d3b2672f2ad22bf29c4c4a74889752a26cf09b1465f9624d93ac512292d466210d4e936a8cc54552848891a896343114a1a8b490aa3157a22cc50d122610911fe866d2a298c563a2f4bf2c422d3e6593751a2a4e97ec526ca7a769fa5e8bcd626df26a4954557d5d51cdb87a5e53889a6a62b2c8ea7689b562ebb08799d4f55ca337f0ebaac62193a8d895a4ab94ed1daf84d95a5f97713236a4ced1d1fea2275514566ac7))
(br 168 (br 152 (br 111 (k 8 16 0x4951511347cacad325215221569b2462a19cab31c8eac4bf66892b3442a4692811575b4656688eab4cd8a91d19ac4c56921d0ab668cda48c442d1566a3a898fa4511566a26334a542e92590a54fca4b3479928cd8f87b89856ac6cd44e2b3509958525488f2143132462abd2d65553f26eb1d4ca59972f92a762ab252861615c7b42c512c4639425898a5fa44489f4870ae97a1658b363e27ccf5ac65cbc9790e5fcee26a9) (k 8 17 0x16b42d7f1f43c9f17e638fb4f33c4893626e1eb0a3aa71a55d552116a521ca726cb2a9226d025ea45462a4f22c4a72449919e711ed9a2a4858fe62936a34e89b27442d7e43a1e6399ea9114592a685937490bf20c9b5498e5daf50b2511d538cd2753226e63a92cd1755559b352f429d9a43936a992ab489a3a2a6e0b1ed6c7d37928549772529e5e25ea92c866c966b4d15792a9e9f8bb8e92f5ad472ee1e495154759f43052c944961e9799f1309752c7d528a8284faa92948729c9b4e976cb)) (k 5 8 0xa7a6656c7c4cd358f94f92a2acd1439793f4bccd31e4b1d26f3b)) (br 172 (k 6 9 0x312a46ae057110aa69aa92a456121e8fa7e50d256296909d1c6eb256693f43c4d5565f98a5eb7c4db2e2b31) (br 176 (k 5 10 0x2c6eac69434d50db4b0224ab159692cd2e236a924752b4c68a9119a86a4a22f4598a269d19b5d) (br 180 (k 7 17 0x269123a98a8aa457104dab59ab115a25e194bd12903652c4c54d889b143918a1cde442eeab13e8b1438c68aabab146f996b15285c84c8e55240d94979be569d43a8737904ce4a24b129f33ca308b92a3aa76f88794e9b56ac59a204a942965634b1036b7cc6a658a1b4c51c86fc9562a94882fcc74ccbc22d1d44c45a6d5a5f94e6297a48b7c4bcdfbaa8ccb8a8a52e471196a1d946595a48ac4b1c568b31) (k 8 14 0x2c49d52d1460676910912c68ab9172b8c5413a61575992a51522ba15084d63edf46f022750d45525488a2a3edf494929814dab562cd1655e5812c68a8ac74a190b50d4dd696d5f57986ae24fc8b0cac194e3d8a71dd329d1beb154833d5a6f9327926a869240caad2653a274ee519174352b58aa6ea1358ba1e86a3e52e168eb7f022c6a9152551e41970b9597b4cd6d89a3f656343c94a508a332cad9a8898fecbbd917435135ed3615b2f25f7514a50b2e16123174352ba1a741254d5d5be1f4832746d6595ab1a289fa1e29d9ecd19e9ba1ea30de14ee0aa6a931d325d93f51cbc5f8925e92214e9185a260923cb366a0a33c892ad24448aad3662b7c4bcdf4db2e2b31)))))))
(br 144
(br 92 (k 8 19 0x10b152cf152ab15e63af436c935f92e57a1e5edec5798e2165e93f314dcab2c54e1a64ea0d1d525378ba660ce3c93acf063339163cb72bd14e8ba6617f17b191721d474dcdb29cb145b346da664f916af0af29d9e5e956d30bf2bdb658aee8622a50ee2a91fc9b34d3525e9ae842a4afa7a769ba5e95d0469ac6722c463481684c227c934e963311025597a448793a8348eadb27c934e8d358d3c6395e9bcee4aad0c78f8f6163a3d0c3d9171f4959e2ecaf588bf29cc724aaf5e8cf112bd42c6c8790b1e48746e5e24d254be3e3f92e18a931d497926875797e4e50f1223ca4abd4f8c508b43926af25ca75888b147a189f1de5eaf26ebf25d56a307d58c6d985451474de8669cbd5e458af27c85a5f258789728cd342d7e1a6a2c7ca7d0c53d5287a8243d5e8b2b28ecccacc959e50cc52a48fa1e5fb4e2ed5) (br 84 (br 102 (k 7 13 0x8723e1edf21ea72bcaa9be29a38b7d17a392295aaca6b123da4a459466f8979be51d349ac95629f12f4f89895f71555be151a68e2dfa3a1e8da5614e6728e95a2ca3c6d46cf21e5793743d1765a8631d0f51a36db18e3494e578699123da3cbf28caf29d9e0af539becf43829cc2129178a9254e912cf4994743ca722e2254e6fb3d3ead) (k 8 18 0x31c9729c6295a63b7c4f94637ca7658df699764dc8bcbc8ba9c65a4a569470f5e90f45db637d561031734d5129c5454940afa2eab32518a51d622c51651d55a8b7c28edfa8a1451d55a88c52fd165da8c49aa28a9b6ad48cc44e89358a2a51d5323c22d9e55dacdb488a38ba48aac9f36cfa1b6a726e8b237411354e68e9bb7ca1dae8a37c97aa64ad1ba3ad66d9259ad3f2a19ea9a5e245458f98e935f53536f1653ca7daca2d4c92b6f0233cbd2c5532ac95a36a2d1d7d0cf56a373515a929aadbbb89314f56a5687b3c9f1be65aac9ba1edbb69372569bd046d9f463a6f25b195119e55b2c8f10f45a6e8fa4ad509ca8f43a79478fa6edfac82ae72aa9064fb7c55a3c27c4b6792555b2c22cb34993ead15a27d96db98851cad27d254dd7a6297edf31c2e93e49cbe76af)) (br 72 (k 8 15 0x314628ad31512cf27cab2f4d5098a8aa0b3cbd6f867a1e9babcbd26dab5921e5e9664d9766398b39056b3466c75025781aa04ad37866d3d1d4ed31a389295a6ab4c6995456db49893a66c2c9b34830b5142c8d56d2469a7662c94a4b54b20cfa4a7692abc2f64ab695b3151456c75993c837a164d9a4490de499e71228cdf1be519246f91e6f624930cd58d26b595f251a6ad448a3b7cd556cbb26257b4c8ea62c50bd2ee8e49a6e72b1) (br 68 (k 7 14 0x10e4199e6d97662a76514695b4490ce550eadf18aa323d3b58abc2bd9e07125cbb28cad524db4358a571d15a5398a534711a4ad2c65da77252c71f4ac18cd34dd5a11e31e74ad3896392de456e644594ed9947a69269288b34d5b491415153b4dcde2bd0f47d379a8832b52789589b6cd) (k 8 18 0x56b3c73314c72ec9c827cfa5999e5395ad33c92e2d2df33cd5315490bd33cc5a1ce5465d8d325cbb34833e9e97a2ed325c67a8ce6b11a62c53e2f54e28e9a8a322c36cd596b135451d395249f47562c56f98e9b0d54d62a479be19e9ba1e5dd0cc54d6720cfa19a74719e629a76b24d350de4d9269a8cb4e4d5369a49aa756219e6a93eac9b649069a1ccf2749723a9dd1c9249ac48a893589a6921be5666acf32c9f2ec388fe4db541d59ec50bb32d0e1bc4b4d59e32ccf4fa7618a2725d26b13cabc2fa59565410e69222b43564d21c4ad23c43cde1a74d5868e49472be8d249d2562cd05da7ca701aab49f1547d659aa62b7d6225615a6da48b234cc528cbb3c8fab18e8a8d246911e1be490e469a4ac59a81)))))
(br 92 (br 156 (k 8 18 0x14ac72c4971135491d63b3cb8853d595dd6592a3b71644e249475488751a654b3cab2f66250a5e8504b922cf21cba14ecfa3a6a14ea0aa49114ebd499312454115e5dd0c9dd7d3510f6395ea1a6db6262a0aa5151e53e558715054a13ad358ab462952699339785d22747282a96789727cdb8b8d35fb5410ebf29c5fcbc53c3d474893510f28f2f5ea9291578db1a64d98a6da453515e9f2958e504db0af69ac53a18ec4a4431d7a55cc4a142a644bc1b6914558a19e869a9529f15e878792e5386db149b21ea927c92a628da82a5638d52ad7ea3) (k 7 14 0x6394ebd0935ad4529da655a142f62aaf15e8aa9240a449d0b24f90263b34998d32ee8a334972eca9b48db2bcb1b3d9b13f5faee2a45e1651e1e95887c563a13258b347928a912744c8c74d57b1514e4fa2ea997ab451e1e47489a2b4115e9923a58a9e5ea30adc6aca628c72bc5f95eab157653149f2c4cf668cd3c81748130932cd1d50a162cd4885121439234992c53b25)) (br 102 (k 8 20 0x5466b252a227ca769ab54d24a8b935474d2c96d24cd434352545eea37e8a492ea21769a1ac226aa89969f29caf9285c535b4c942ce7453e1e22e67c3ec647e8e8edd5516f9ad4d4bc8966d568bab7cbca1acb124bcab732515510da45e6b69c4845d9613f1747dbf750f66fc94a89a628e48a8b1747430c3d36ada49e44bc3f0a7705a6c48e24768685b7c87a56af3691628e62d253e0969595a6d06d28e8e9f0e8beda525544a3aa349228d35448d2c97b27c8591a590b21d2fa4524f322bca742c2d3634fc5d2514e4795e2bc7712ca34fc3d2b9aa1a990a324533928e214adf2641250b44dbe4ca7ccbb19062cca732c6771ac1acb2f14f0b33e1e2654d1bea793e65c7d0b43467a9a65c5c4f95e67c4e8e32e56a9) (br 78 (k 6 10 0x12458e4b5110b45d9667976791a4312a6d159643c9f5d5be92aa42bc915f9472bd96990bba18a55f54724d524ad134950d6993739) (k 8 17 0x5f976c0ab5255341e55ab0a4b690cf2f55ab0a9a690df23caf5e8cc8ada4b4caf2357e62a641a71d495be286bd32cc5878629a71d4ad136786798b490a565964bd8b92f5d94531aa2af5710611f525265a65d946594352221f4326d1722e4fb14cb2fcbb36ce45292f50ca337c6fd44e2093b4d953512f37d7a4ad7e2bd966d66489a2fa522e86a578d4c887ac7691365792232dad5f6c65d9b4879a94f8b224d225def411b699a927a509121c9b5e5022ed0f5c54a49e364a1bf8918d6fa645ed5140a6a34d262178d5454b25c09255969a45cbb544a8a8e5da9420ed25da1aaf4aeea2f4a73128b9162bc9bba88b26c8da688ba946d24b2c5e89b29caf659355fa646797a5da8c26e2e8fa26dfa2843dbe1163c8fb17659462778d5d64aa521f7d0cf294cb8ba1a33d1789d1c5196669a4e72a9)))))))))
(br 106
(br 89
(br 132 (br 139 (k 7 15 0xa0a8ea6cdd1b53d1d4b45d99a42932548815c51144d542ecb59b8ad34d936113f4b96e234b74f99eb926690a2a8ea5a9c921aa84f97f3734e9ec51112dd3e3791e266892657e4e5be9f8bea04c50bfbba7711152b729b479bd2416b374b533cd8a2d0d734b521859335d8a32d5214ced71f0bb16e58c74c92e6769f8b5cfe3e56c4ed858950d4d9b95551541624a0d0e66255372e67319) (k 8 19 0xab2e63ea934cbf35cdf0df3d9573f0d32dc6996e55ddc873269723d4d4fe3e464932e4872a55e5bc2e4718c8b9468b52bd369f24c8fa7eb76b8ad2a4c513e8f9ecd32f68da9654adc66aadbf471ae6f8a58de4bc7cbf34c54b7d6e16edf55dac28c97274d3172af8f93f53c4ad02948e337484c92c57e089465252e6e290ad45cabdaf0b0b72c46696a5d99258cdd7ea795ea38aa95b372b634d4d56e869bd1c9cab692cfdbf3b0878f895a3a99a52711444fd334b63ebca0551445124fd294aec223e89aa86995349588fa2c4b7628d32bc21d2d4fe56aa91a9caa49f5c834d4b5ad61a3acf2b147b5ccd3937c204b1a48a9b6ab6475733f8c93f53e4acf)) (br 92 (k 8 16 0x439fd3f47d0b0ceab097bba8e55a5e24246a32cd23264ad62e9f16a51976234c54fc3c285214a61650d5f314468fe22d25549a6870479b8a9438ce932530b9792921649c863eaf07d47cf24288c9f48b4951766858d4fa3a228b255a608921e568ba1e22c893ab34668f45d24a8bcf48d5496b20490a7247633470ab24cef6713e5713f175ab3c8593e8a88b2650a3244f95e8142c8522c89234995a89f42c874b84d4a4458ce932c449abc3fa7d9a5d822cf67f0fe9f0fe8751b5c1fd2f223150a72d485464b88ba8c974cd0a45d52b7) (br 87 (k 6 12 0x10e2d61667a9a8ad249525e8acdc67a764393e9b92b1907f4659e5fc4445846b352622d2567a16a916a42d3b0969da7c878c88724d5299) (br 142 (k 7 12 0x9d214b50958c8a4ab692c659a5d4cd4e8c59688511792c6672b115b19a715b4958ca84a48fa43e1a6289533486ad54228532266572122e8796e2324cb5c3c90a9b5192126d762331722d331af256696ac9) (k 8 17 0x4dcd32d451c9f698a95ab7c859925090e971464b93a2756264adc4da1637ccf8c885c84469371125719508a4c84b1464e24349b09b88ac467c64f25245910f434fe790d3a48f2b14089f4ac679be8ba1eb144824c7b33d1cad0893a8b517e5656a4acf45d0f548909424962224ab12d4a18cc5c42d425193e4990221c9f428811c512bf43d92cd19a4b9761c5252729e825a7a519e4374fd299b8bb91a94cdeda1dccf234e2a18c89d28c972ec56692c08f29493b45cfe2934745d36858852756eaaa32a19081fd1967a1e5f879465bea1079285294d92d565214a4fe27ca32863246b34972ee221219b8be388b592c64b14c84956e4da331722c9911623f49555214662e1c48192b349708ba3271b8ac290ad592d7)))))
(br 103
(br 132
(br 140 (k 6 12 0xc2c509d2ace2b5139b5b1e4f9394cc99a7c9ca66629b462c868e2748f1dd6eb109d5a85f912459466d0f45a91e7d0fa9d58a042249d5887523d6e2c8ca5799662aa42a5214689366a3ab9) (br 146 (k 7 13 0x4e452d2eab843c6d2b55d139c97755e669694b18a5cce52d6bd3c46cb755d139ca5adf16e6b8659569755caaade6694c7c5788158f2eb58c5bb8c52d68d8e75fab8ab10258a3eb528c48902af15a57aa4b95b85796a912c5af3f) (br 137 (br 98 (k 5 7 0x34caf27ca9252969525cc449f9c46995e5591e4f952b1) (br 92 (k 4 4 0xbcaa446952b712d4891ad3) (k 7 20 0x16d12b4a51ea4b16504612463e6b962524b1ce9492c4d7c8ab428d915693a5aa225893424511569644ae92650ad99a5271133a0a2a94939a4e157925a95a729492938d844e99a10e8bab553550df5b91a699627d))) (br 164 (k 7 17 0x29a895845ad124ea2aa6a4448b14b916e54a16a888da4557628cd2d5733f27f45342a6973212eaa697290a7f4115a4faab330910d585162ad8f8972df16bc95751cd651d3faa90b6b8b72349a33456996a92c8ca5e4b119a8935ce212d5491a669a65ac7c85a3e2cde55535d7216e91274d713e45a3a53d391dc9f22d22af13357ae45caa58b2b) (k 8 16 0x57490963454e4102b92a68e2e67e1c55113eb112d36b3291302a0aa2a6a2a8127e999419585296996a90b5a374154aba2eb415751555d02b98fab62e42a68285a228aabaaccad1d4cc8fa22aecb69f6d09132e3e4a4e23c8b290ab64ad2d4869e4f92d5453948502242a2c7c8ea43474e53f45d5b12b4b5174e5a63fa174f5cd8495ab6102499162051aaf2ac48ab49f335724ac28299a7f1f5699ab91dc8f56ccb548b932d3315266cad135514752e528ea425852196a66134cb0e2445215c93f4e562af274a394755e9e9cb4c5caa656c5)))))
(br 92 (br 90 (k 7 17 0x408b67f34c56aa42b52d40c2c13e549c4511524fa44a12e8d7258a1a3489aa4d3a3897504a149ca496aca25a8e9af4342cd35273ac895a268ad958cd5748dc2856439bca2a94d0ec235e4b2109f24d9a114a9206da204fa285419ea3b19) (k 8 16 0x485194462e4754f45a4a445193eaac4890a3c916445564bac49ca4296a2a23f4f44cc23ea4aad0a7a3f2127250cbd5551f2de4341464c20fe85ce54125a62c4418c7f8e91d2697a46a17214651607f236ba99a2b29504588d342a2a48a1739464fa4fc34eba5691b214b64aaf0b64b9212529c9550d4551957a47d912434f44d5ac2d0447e836d464c210c96984459288fa5cab2dd191564fc4e2e1214e69f2d5156d28e1acce8baf48ca3516a90a91f48b49526998ba47d25ac8a91f53322e8e4ccaa91692a668bd0c45a4a8bb4d0b90887aae43daea3a2f4334c8ba4aa98892122c5323e7d4cd2545e32cd)) (br 84 (k 7 13 0xa0a546fa82a123e88a66485bead04b24cb143aee1572f47d6e15a86a72612d68e37d2551ca3c5e2227c6fabc6fa4a878cc4c102498a49434b5de22970ab6fa6645d1c8891a5095a8712e43a8f391114aa7265ac55f4f21a388718c8715248cad54251d5745c8710f2956925464b52b44f87240ac512cd) (br 140 (k 7 17 0xb50954868aaf23a8722e27cbf2aeee1c51d20cbf4388b27d5ecd16a6fa2f1306325c9f216835a95e5185aa834917b6d45a2ed71ae10e57a74b55b499ad25ac4c4e56a8bb5c95a668ea264ce8acd4868e4e51335ccd48525be82568f454e4a2adad708f2568e8bc4ed62d56d16b1335d215bac458850ad49d6b8bf28cb52c59a8909ca42b56b89d44d622851357a04899ae4ccd728f2b4959b11) (k 8 15 0x9735d3f0cd28daea2a276b1a635d8b470914b48544ca16f9465a8912555ea28af28daeb705bc34ad3163a28e8795921b8f51e9eaf508287555255ea1a28a322d170a3d24b720d4286ad5256b815931d2686948fe46a16a14959a1ae69272a49aea1142cd408951946bb1428cb56b955a2955525172d63a66a852548c8459d479ea921c47f12ec50e262ac69e13a92a2e6fadc4eb1497a8e8bb4e2611250b147f25645a3650e1eaf6b92b4a5250d31fd5b4943425f494a686a8a859b11)))))
(br 138
(br 158 (k 6 12 0xd2af0796f976d715ea916a8b8552865babcc52a54226d89c0949b090f4bcb735c34e76a79af1788ae4a79af410b95166e282b98f89f5c5396f8b5a169da85af19) (br 140 (k 7 15 0x284a92e45099a3990e64941184959c443a04c9848cd2f572bf1522e4a15fabc535616049ba8751506122f5724ad33504bf66c7c13a5ea164fa76a15a851adc4859a5b97ab9a084ea42b5648b53145c5395ab24b984b5c4e99a16e439262c97a45a16d72ac5e98a578af5b9569f17b395093927d322745ab3592df) (br 98 (k 8 16 0x64c84a9272b4adab0a5aacae49995329267112bab0aae8baa288953090b95b62e4a5216f96d57436ae254ebb51296a9cb496ce4a98497964509213515b54d9dcdc424b98b9ae35caf152b9272579be99a5a54c266f4f1394ce2eb795e9f89db24af425be048b7d9288976d72a4af12238a2254933092e66f4909dc251d5f884add6b42d3b6ba5e87cac4cc64543489932d09f45d5336d224cb0349362ab95355e6ea1d461250909548c9285595c8d790c7c2fc51976b735d9254850b22b92a65229296a7291684616061313) (br 92 (br 182 (k 6 15 0x145087c452b54abb895e5815a56147559111ae90f54ca436d6b42d3b6b96e26e99c462f49047502c4d8440a938184ab31f) (br 164 (k 6 11 0x11b3753d0b34c5de8646ad69da16d72dc48ac2243432a4d36691a5855f5053f8eaba96c5c57c968a3616448ed049184942576431f) (k 8 16 0x4ae1e8b8aed0e5e35e9e5163e28b432a4b79bc84ac9929ca8450e1e97a2e50e9e2dcbd1f66e6363f4122e97943a7a6f1110909b394084d2364226e8fa2e4d5eaba1179ca5e94a568fc748eb8288a137d0a7cbd3790a8288a535d3e84ad2d0751d4de724e537a0a228123b2108d1e55e69af55b6115d90b0211da1ab721a09925052d5762284911334d7475414fd2d4a509b09212f341444c9a7896a6e22a8aaed84a19525b9a7213263e58529326279d1416696a4287aae9212d63a5e88ec84811a6bd24284d74fa145a1c84c94a52b425115682bcd39ca22bd0bd9ca04b5c84444fb5db0e446368266a128eab24dd5f43d17ad9294e4cd5652127294c752fb0887a6697ac343a78b596f214448eab284a728896f61958474cda0de62785))) (br 164 (k 8 20 0xdbb8ad4cd0e46916e35d6a8113a5111d5a99a56e45510da24cbf0bf408c69dadd5a2c85b8d2ad388ca910e266ad24ed33c09374ec66a76651c6a2335510cb9148b244dec2a8922990898f9be8ba7e9da6629aaeadda19b933410b8ab522c0932b0aa3392a32915134d9a8ec8421248e753a424af35ccd3255b11226038adccb2eee2a0aa257c24c98f81c56f093362ea902b56eacb5ccd4764215ad747513094312268e956852446b8715fb34a964837caf2fd9b374ae22a1) (k 6 12 0x48a3b712a49bd349ba56816046ba12a7a57112d61718ba16a9cdd1d84d44488b743d53292d64991f27d6e16f3744d434ad024c83124cb72470a47c96c4c994e52bcc94347d3750929225094ae2361))))))
(br 159
(br 132
(br 111 (k 8 17 0x23256acf0b15b1722e33a6eab2ae51a4a4a88d9498fa3ab6ac29513a9dc95220da9493a25512915685691a9154adc8ca4a224711123e92b191ae9da3f252b56eb109bd5ca35163223651a96b72ad534ee4a2754512e89da4a32aa549b55ac9232b0aaaa4a4a496ae49529b4b3416ea9a77254dd0b44d1747d1d0ee46d25294888ea4a94917b0a44992a5811121488ba4a32b116254d444a51d48963b1519534a51f45d5b4ed6b2530bab826c7b5baa6605579dc9513466d2c5) (br 107 (k 8 15 0x126c1a2dab56d4b26c20d7345896136a32d6b6a5d4c669725a892d7d13c18c595a367b5ac5c99a26d6a2e48cad4f7472ec4f93651cafb06a3cad8b192c7a9b6b1134b26d461f4ad2249b18f2d4bf4499258a8d3a2441988e9b906895d86d2e55eb71765a91347519334bf2d5294498a58c5b1c5722e4c5544bf64862c7d134b52948b6c36d6b2fe3e36c8b8eab68da5a46e6e2dcad2c4b54653a6695f4b45bcdd7717) (br 139 (k 7 12 0x2acbb12a8c9721cd134ed8f5054620c7d2b56a12d3b1549b5dadc5d8bb2a56e8f15a5c8912049916e89518a89224b44d3b5d85693e89668326a244d22a0a8cb52fafc2e56e58992629b615ac9276b75189f5f93a122891f4ad2e56a245410c547cc6c1a6d774ed7697) (br 95 (k 7 13 0x2c6568fa530b256948c75f4ec9f0a32d67628d566dd5d670b3c2c7722d26319764f9b6970c61465f2bd4f85857b66a7c2d2655cdc8ea4a5692e49906488369f49158813a44d552aa485b4dd0b62a4448a04c92ba26a5a8eae546b7) (br 87 (k 7 16 0x4b52c4b896bb2ac2c5438dd7d0b0b5a3836ee68590655a44b95b90b2d66e15a912c451c935ae364d95646e169bae45b93ec516ebb15ab51564faa64dccd2e13a56a44711f52546427d22c520462ac49915acd2d4db1f) (k 7 20 0xaa92cc1c4c18b7767e3655a565f2e49b0be4dc2c5db16a5aae4ad4ba38a9a97476d95120412a5c98a46a44be399368995c48902588ab449738f122475375c8b958d044492a56a3223572a9125c7962464b1a09529d12b47512488fa9295ab522615a6dad6912a4be293775ae822b71e4daed6e1525dadd1e2ec7315a46972216cf97c735193a28d6a17d764dadd2f1f))))))
(br 100 (br 140 (k 6 13 0x264a34e5ae899365cad44e7028eab29d2c2c09434509d515365146d6bd442c4b56f892a2eb12e5ae2a238a246d5fb342847f45d9a8996ea9) (br 148 (k 6 12 0xa48a19c90a08986a45492b56a96c754525a5aae4495376f8fe8787f42d7ecd0919ca8a9689b13e51a4a56add435a856a6d9ad7) (k 8 20 0x28dae5ca672d10d3c922b52a4cd12a5c95b455d45a9722aa91164b92b68a38886a447166aea54e44928d74ec5ac76925257224b1d44c4890a5aa8ed7122b9c8ce466952ba949436722ab392a4cdc8a044e9226695237ca99ca848690daa97225c6fa66379165aac46692250a74969525cb16938117244e4a514b93345cce525a4dc4b8b025891d434c52866bac466a8b7118a58e06936912d89a1686a4a21e95a868bb5d1351e73612aa5cac296a3a2272d1431d13ab2d16935911f5a63a1226b99ab4c764a07d35c795264b1d9ca7751))) (br 140 (br 84 (k 5 7 0x1132bc2d4b166a261b5454cc9757b7c37d2557972b7) (br 92 (k 5 7 0xa090b39142205853e91a2867ab50c23891226e38b5cf6cd) (br 80 (k 6 13 0x1361f4bd4e5ae2dca2a72d73dad45b9391f5455aa145b87b24dae9d1ae9c93989b7c27c936b9be518a35895627d7ecd0b72fd3a2fd9a512bc4d8baad49d24cb1315ae57aa22568a97) (k 7 20 0x54569095186a3450c2cd504669562ac9f5f9c435caf4761a5a4e220ad4184da17e5785191eb763d6b6bda46be6438a1b8d10d8e847addaf755a836d153a4753b09b4ad16a232ad72bd1307d494351050d5ac76720dadf45c8f08349a2ed76689d1ae8ece46bb34a2514d74bac45890a2c53a1c49c9f56a810a0a1acd308e24089b336a235c6ba6c5a8f3135442eab8ad4858ece46bb356289)))) (k 8 16 0x2cea385d9a7631ec519a6735b92e16e49a8edf4d9492926d57c745f9bea3cec23c89112569226d2556e0f644adc4b4f8af49b5c34d0b1ed26b591f4ae8ecd14557886a86df4953743caf66aa435d6a35c5f1ed9a54a761af3d47d43675914ce8a49492a3a97a2f631ae5b96c5ba26a7cdc28f3d8e96e9dc2e7226e85b0250cf5555841879eadacadc4592a56a4c89bdb585aeca533ac8d717e6bad49949496a7aae8d78e92d215622a543394ce9247d6156d8523eb1d25374946355daace682b9))))
(br 166
(br 132 (br 146 (k 6 13 0x1552ee4b95fab852d57a9a7e6f1f12e9babc51aba2be916656d99ac6a595faba5a18c44b069daed812c3559badcaf8b8aab375b9376693744d2d4ed92df2be54cb742e6ea485da9e913265ad7) (k 8 20 0x89cb50b50c0e2893265aa0c7d1d2772102556f1b9b91f55d1315789cde668e8a0cdd339c93358643550c957d4156d5555d4f51c2ee8b3742c506671346d5a5554f51e3b6d05f96e6d5885bac492468d22bcb71a4a93aaf22dccb09d5b962349524c9b52a2c561484692049a244b22f26d328a913abc962ad388cb16e6d28856aa44e8ea912f86fc5cd757c99c7d374b92d22f334e48fa6eb10b73693a911579ba729991d2b49d48e84999336866f4111f53d3745e5a9dd8513491515062e2bcdf5468e42c6b8b732cbf162b0ad4af26eb41466555c7b2dfab58ac2a0c4c2f92e6b95e5faee6e8e82bc9bad2a6bb8f8326c2a0c5ca8d1ca8a83379d95558cbb37cd713e6f96e578bb5fcee4319)) (k 8 17 0x44d2b0d7489530d2266bd5418a96a45996057b5a448ad5398e85b9bf2d5d45bce4bf8992d2d5396b8b68e24d9a6891b59b495446fa2e44c619b8b1276a15044ed1358a83a90dfa3c767215745d6ab1b49371596b84cc5d4747e3a57a76a22c49d2844ad3958961648e2a89b48f858b7d41286264d95e95a2871165492569ba2e8fac436a9245d1f58a24588e2a8b249ba859a2dc9ba56cd2bd1f54c6435cc0c74cda486bc94c5b4887c36722c4cd1af452063235ccd648a7abc8cb3545548284a9a7abc4896264976d7514a4a571d4b8d726ccd19b19276a2949164714654566aa4be2dc23c50e056a60546aa976d718128d552edae879becd21e5ba2e6fc74f721))
(br 173
(br 61
(k 8 16 0x4f8feb91bc2e4fe55c6723c7f2f5361367f22c5f23c4dc9babe7118e8627b3757c831fc734da7c58afe9b8feb7abe64add6a0915c9622d56e9f12ebf896ca6be7f0c54fd3d464dd475db5c2a4d74793728cb726c8f3f91d4246f4b86f1af112dcb9b36419094bdfd3e515774748ca4b1335c26cd79ba3a96c26be2847d3143166f0923cdb0a39ba7ad7a7c5c5891964952495a63256a4ec27e668dd7d5353c96c5e260854b56f1121b2126425ab742d1b92a9289a1ac919290ad4628914b5215096a4e93258af5ae2841f4c94f9ae51ad41929b2a50b9294227d678c9a6b10a120d134f9466baf59a16d1f58ab112546562cd84b7c648a92c4c91431121adf668872ec5dd529f34d722d446a8cbb6b869ca469ce6270f)
(br 54 (k 7 14 0x37c2fcb54b62e3141cc9b62ac4bf6fc250f22f1d00eec54990edf27d624c8a336c9f5f93a2c56a5db5c1929f0c989a3ab78b84fc24912c4c90b584cdd7e2bea9a9e8bc4c2d5365197e64b3413ec5589175fc25be4a5510b564ce46696b09177116b951504a94461e89) (br 47 (k 6 11 0x5c96e4e96b1716a4e8bb5e5553166ebf43cdf1724f96a5db5c27c5aade2e424998b296b34b50bb8499a62cdd7e29f13335096f85ac248bae4314b7235466fc45ae0e240a82b95449caa2c94461e89) (br 40 (k 7 14 0x42cdb037aeccb889922873346c66cdd255fc5c5fa3d47226b714242cdb849920faa342622d71525a91746626445ae668bf84b7ca89454e55164a230f10e6d94f2331d19226d8a4e9625496b0913ea79962d57eb98b83793eb52edae2e4d7878d727dbe2e56e97) (br 33 (k 6 11 0x245575d89b2e56f1725a9b9a6bf16a4e976d717e26cd75bb7c5c8bb5459288c3c6b9965d91e35cb55fa1e5b9526989b35dbe97) (br 26 (k 7 13 0x22284c5c4b61264a222d4cd9bafc4b4b5325194e6262d4ad2fcc966a12df10b614c5525558494227d722d59288b5c5c92958aa2514b53355164a230f018e128f21247d7d4f2bea79bc9da7e2e14696a9f091465acdd7e4249f6f85dae61e37c912c4848c66d93ebf2e4459b69d93eb52edae97) (br 19 (k 7 13 0x18cdb53c8f1bc28e2ebf27cd70bb2a4b15c9af0f2dc27cbf8488b27daedf216a98b59d93b15c6f27ca7c2dbe4268e6d8df2e51d5b9371be5ab2451962669765ac24849771113eb96b93346d2d213374945f96e6bae4c90de5f9be9ba4b198b8b6a8a9baa4b0b1a58ae4a29139caa2c94461e89) (br 12 (k 7 14 0xafa6e379374753b4b53f170abc654950e668da4a9685196b0924450b366ebf11b9bafe4de2ea3abe1fa9e37848962a32753ed715753d17899192fcc966929505116b8bf84b7c5c961244815c5592855164a230f0849377f1374b6124db175f53c6f8b8b528c62a5b090fa62cdd7e0de4fad49d2edae2e4d78784fb5c5fc25be97) (k 8 14 0x4863a4cca493f3b4b53753e125fc43aee4dd7d4f5cc5c5a93b46ca4ccd2d8494f314879bafc2c49f2fe12df04fa8ca92ed730f08127d625190b18cdb27d7e4e97243cdb51c6d9bc9f5a976d714f2228f0b75192e4ea7dae10b848b55c8c966cdd7e2a4b50b727ebea9a9f1313e4d9465697e5889f64b348da6e46e22d71625697f096f8554c5526133346ca4cb4bc952122ad222a3b161251d4544488cb573372a32525a4ee4a9bb245a88ed456555541526669ba4b198b8a2aa44e6c23890258a82b928a4754535d139caa2c94461e89)))))))))
(br 180
(br 61 (k 7 11 0x444849729705b325464d96a45d7613c7f13e3f91e2e53d2c69eb52ed2ed714627c971bc8f2126bd7d6f8badc648c94f5198ea8a29f3b466122d5ae19a86b25412a4899ae5ec4466a2254c650944b7c5c9928892f0f) (br 54 (k 7 15 0xb5314bb15aa4a1a212489368cac58a5496adf1625a97612254b15beaf1294951984a8a8e892a3309abadc12709324b76faaebf13384a3292c5c6ba8a8ec3c9298a44cd72d4cd64932a8889b2499184819ca8216ea3c4ccd43d5244ca953c89d149725aa7992a297adf43cd7888b691766ac4612051119aa98c85565250d4f92b7c99a3a96c5e1289) (br 47 (k 7 14 0x5ad1c84d5c5ca7299a4a8e8a98ca7b171726497e5d96a6fb5c126af2ed72889530f0a9474b94256e4652e325111196696b175f848902a8b2539504994651115a4c98a66c25be0b643992a3334b537d176b8b9544c94461e89) (br 40 (k 7 13 0x444c91c44b4b513ea98997284adc4899a5a91d84afc94a72a09528ca222fe12df1096f976668b95ab5c21a91214cd5459288c3c24ac9505195ca122b4a92d5be22f092e56e2d55e474b92bd7e21d1151c5a90e5d9bc66d8318d578d9169f192db6b864ae61e97) (br 33 (k 6 11 0x26d1d222648b52e4a95bc5c5a99abf16a5489f2fd9adf19a2fd76d70cd5459288c3c27d6a5d8a3a1aabb243c952c56f87321d575b97e1f5254752d4f62e102b9444c937e1e97) (k 8 20 0x44466b242a44ec989b1c5634f9433791e44cb52a51d2e65eb711d4b612489a65a99a244a3474b53365ea7afc16a5197ecd292b8cb545565516493212240b2672a0952272b1184812a632153138891d4a44748dae99a96c9612df1398da3a968c5555194365228cb52ee56d716210a66afcd75c891214cd5459288c3c4f90e6d89f2166f36d6a5d909484911091e49b2458ab12aca92d5be424b52ec4993eb92125496adf57909212c918a23ac48490d31d9ca912984d5d6e27c8742c0ee939d967326165baaedf5f892a8a9ea32b919290c742a33b8eada46a424ed33a1a5b098b83147f9ca8294976b932511172a296264aa61e97))))))
(br 107 (k 7 15 0x37c4a9168718c6f11109d5a9ec1b9d94f47f56cdb16a587b234314f63c91aa32be562bc3151951ae4b58d8b537d169f139275924ca424890e4a5625097e2368498c6d22c8151c46cc63f292b6a4a9b9bd6a286b52fc588fcb957c2c465095a97e62976db) (br 135 (k 4 7 0x18a54adab958c95d14324b992a3ea0a431d) (br 111 (k 7 14 0x4e91a568d23eada2c511325233b5645a82855258adcbf57d142ad2a569431124ea3256c7c27d5a419cc4a9125693e7d5b89120c7d5796215d234a93695a9109f5b9327d2bd8a4ec8fc2c8b5fc245256d292c6aba4e96b2547d0d649452d63251c52673435052947c5ba3f2584949436431d) (k 8 19 0x24a4de530b28eb5996ab29e2ec49577538495d2a48d2b57228f294cd2b8e9592137d1225cb26be9f16254855a165f0319071b42cab48962af0fe8784820c76859b65d956af0fa629fe761194ce8aaf4d8298c6af27c7f2a5721434dd33bf9434ad45233414ccc22a51a255470926caeac618e8a18da6525334948d54ae42530959d5f5e68aa8abaa0a4a326665cc763e286a8a5299a830958c4a6125aa834526eae0832ae129996aaf1bc2ba5aeaf2b0f655ac6c1cdc5698b298493615f095149f2a5728ec7e8eb712b4a5454dcc9859094753b4f85ccdcb534d6e6dafc0a99ba43552c2baaba99db499a831f15b4926690a928fb1446c66124cd7931488ab58d5b44d98a69d7488a35725fd5f505671799c94f27e76c696a85d0c8cccc426a2a0abb1f272a8a828cc963b17)))))))))))
(br 102
(br 136
(br 138
(br 152 (k 8 17 0x23541265531332f2448b8b2a9097aed714ad7e264a766d8f60d2f2fe1e43d5e6faac1652f4a47950a1242552046eb58123ec65dae3172bcdf1be173634ce2ec7c3d569f21e958bb26abd9a70f4acfa43c1f61f17548a950d2225f0f4acd75c8879af432a43c972949524ecd542bd2b29498a2b52b27d5245e1229c83315221570f27d2b53cd713e97ab572cf08f1aecf8ba6e0a9a0a2f3752c62cce1edb21e6797e25f6d1354a2fdcd0a4a51357a14aa926d2217e351353233c4ca7c5f98e3dd4d2f5685faa4b1a44849524d9a697ab4ca213355b49b34d720c694aa49142542c9) (k 8 20 0x12d17635cf3434a5655641271720c8b5ad3364a12409294891726f3310fa19666ba9d095c8db37c64a7c64902a5ad854922c923464a7ccf2969e346a5a12b95c4cf36cfb6d28294ab213756b245cb3ca5b6a84879792e5099bab64dcab33e9e33cdb56d84535518ba5e4cd2d878db2957948436e6b295c5515366eb08dbad85ccde9ec50b48e25c98b35485338b9454cd218784d8b329d0f2ecf63889f58d0f20d96a14245faa49928248a124cab44fa7646cbb8b8e253d335cb245ee9ea1a1213479294cb8b976568bb4a4bf2bd8ac1a76ab2866b98adb9bd2418a568f74fbba1e14e99ab6ca0c6498f74f66d0f2ae9b9af5f4f95635e7653d572aea5d85654a65f2b))
(br 103
(br 92 (k 8 20 0x2c450d4f45956238e72f14f95a8a9aa5f1b0ab8b8a12761224cab3e87735d165ccc722c8c96d0f2ac83539ec21d4e53c348c516127170fe4ec2469a2c45a9cf6170911e6861928b16d2b2ae5e2449d8d89d22c8b8aeab31c43d0e45906a73d8842454e53d1735c9f45917848ac3a98a5889f1f491156908b669a2c7f13e22d4e732137b3d8d44997e579065594e29c5745d1622d3e3f09f1fc9d8b8399ecfa848524914f959928b9ae8786bd7c5b24aa1c3cd320cf65312b16d1b2ae5e2b8d2495170834fc247d2ac41a9cf65d24a5957927682588872b921514d2287652874f1168d9ce5e1571722f091f4a715669a2cf667079244c60c69d204939a89f274913f8912fc4e9e55229c9d69ab4499222849d1566324e6a1e5094844bc69909223cd0ce2274ab284913f92529d0922da685) (br 80 (k 8 15 0x129b0cd42b6c9b0a52acd0ca9286c513557d1699aba1ae63d3d4784884cd4d7538bba5e2ec8551514a2e442be66a094e9f5ee87491499a98d275522c6a39af49a8af246d2d4ad2f4a58a4d47fb0c4c6495744cc745d0f4bc96d0cc622f09325433889f4bca1d3cfe665095243da5e9d21e97e3497a13295498d4b4a49529ac252962cc464ab24d4a93168e15262d1ece28347af841a1d632574fab9351e44eaa4c54a65e1569f20c548e23fb25bf0d14150ca0c4d592bb294c53323698a67450af99a868dd468e4d54128e5595f3344dbe13f3350d475053135e2f19) (br 100 (k 7 14 0x1fcd32a45388b588bd48858acd522c469a44bd045a9cea5f962a9988b1b091315248cc69271143989224e8a75e84593e4893aa72fd527d2266ba6227c46cdb43a9cab24e8625e3ca1cc735d173f88729ca88f68da12933891729da6262a4a4a8707f98a929d24d52ad22698ac6aeaaea2853aa4a2a5b3526743a79ae1a6a76f82b66a6f98c9a9c4a9a3c344ad314ce8e8b9bf19) (br 84 (k 7 16 0x644711e46396d28f5b5990f2449f34d4e5f895a1ea58b65fcccdb2bd2f56cc4a3ac6a2a1e4885fa9c5fccd1713aa8c255b4914f51e2e87a5e25f1731c99a2f4789884a67474bc59d7f4f95899a42a4aa31753e86c514e8b88bab49129e69cac53c3cca15a651c4c5288ad43d2b57d5134cc52d853cad7e43c6297f5755c9427efeb1855d3e564cc8b29e8e6fc342b71757d3e46d17505434c533a3a5719) (k 8 18 0x1224eb150d18a0ad52b1531489649a9a66289224a99ab47d121a4a62c548ca4a498b59089a36a18561a87e4c4ce5151347ac68e51cd78b9475c5bf191a62a88f2c68b6292b35d458c82cd5ad31fc595842cb0aac93354692c509d99a8292a5719489a49889d22d621ae419a662ac4922b46349d92a447d29252522c5434d2283254c6b251ca3cac95a4632710b1b0a52bc8568ad9aa52a1ac66228a6bac438abea89a63fab69207158d1d17162df8c8959ae7134c4c68f19869e4318a8d24794a55a698fa0d294ab4a5629214944ad8a2ae869a9a6988c5434934908b62a5aa18aa69ca4698aa7958a044ac8b628629a66bcae9214b4922f3534e621af4f37e4b09)))))
(br 89
(br 85 (k 7 13 0x19211f431733b24aa8a774f4cd3f172576729e9d92f5fcdd4713e64a8ea722e12299cc5494650da3824662a4a3286d1ec6434ea14246a3337494a74fb7c23c4c4b1d254f33b7ca752e8e16359ecb434dcb1d3d474ce2f0f) (k 8 17 0x1291344edbe99a5e4594e22d0e464c58ba45090f643d2643aa414f2f0f649a3c568ea6288e46a325d9bd8e29297cc4c5494c729e1e27631ebe6f43dae18d49d1c7504753e768db5c6b926af8ea6f43c1e45924662a49ae508b5b234735e3292a1f1728e87cbdbeb118a86a32234a713542848a4a4b0f09e48b5c92a922124d0a542df22e3e91792a1ad329c45e4a539a71911732a1e69b15625ca7c1c56294a1a51d17634712746fac63243445dbe5f94e4fc654235c4d91a9f2bd72bd0d7a78639534fa394e57cd351d3e494499bca79792f35c9f5f8a494ea2a672f51e1e119a8b1a268ea6966c92a632f14e87ac469a3251a7e2ec9))
(br 82
(br 151 (k 8 16 0x15b855e549063c96f25959c54a3c514515679bb0aa1d4455ea2bade5292269aa8ba1a4a84c0aba2875d504992a70b0d137a8a4a4ca525454f4ec164912ed7f51ea37768692c50a4a7d8553d42928bba9f494a58a29caf51cc2b1e1b93143a48ad326f2106a7a3ccb38ace2f2a1996a7c94b213254e84a0e34b69a7794a61a1524cb1c489327762da443cbfaba96b18959175758c5798f4b39a8a29631ec7a75d5451887b284ad252c54f8994a4c52523ca84a96589917e57da4a9a838115e63d8ca0933458697951e9f31) (br 139 (k 8 15 0x50d414ed1b0bb32d85a8af2a6cdc2c499879ae48992079baa5a84992b150cc450e6a999455366e1e52d1923ccd44fa1e5f932d398949163691514f962c9b6ab499a5a988aba675116499a46921491b66e9f2450f34cbf2ad5251cbb13e56ac4a9849531ed32c5163589ae489922c4a924430962c938869b1a96ac49109a99568a92c5790f69962c945f8c92e8e614248952699ec489525fa3ca34f8589429f2645faed9719) (k 8 18 0xbf2b73752c6bd0c92a530f06bd7d0e31e9e07549b1d1e23d4e579376f82c49d38cc4ad3161f4715a314a14c58e538a95781997f432b7375bd4f2569ba9f5f6b86bd7d3353c948c59888d3164b3746dbe284c54c61e08491ac52b4a16394e2a55e5157f3755c99a62a78c535ca14c66e8db7c4dd8a50a630fbb8ad3145d49d4b666aea82324912349b53a12c71426b91684952af18a314d398a1adf1295254253d8b0fa3a7c23e4a5393211ea757d092668e57c41abe95b5d4ba795e0fec72ec505ae9f13163a9caf9b84f90f3753d7e1363249138cc415248cdd3e89b144f8916b8a72fd93256fcec28d4f0fccba9953524a12b4c52625698b478781349d38cc525435beab)))
(br 152
(br 40 (k 7 12 0x2c6a95086fd8c8b34c9a57e343912f86865bea6a96a4a9d1324e8c250de4a7a8637e8e37d4f256879ae6fd1d3e35d4753cdf2fe7631c4a5525eb7cbf9792f27c4d13e97a762ec91332bc6ba8b4f9b937ab89bd0496c956b2c75753c5793a62cce1e1934f2c6ada66abc3e2edb) (br 47 (k 7 11 0x1be6bd1c5f95f2f21e48ac66bc5c2644ca9e1e55d0f25e87cdd175f84ccbcbf578b69368cd1c54c3c916faac4c9525c8bf10e538a753e8f0f075629634c95a5c9231755a7c31cdf35e8e2126bd1d3e37d561a6a7136df2fe5e29f534bc9f8bb2453c57cde1e4ddae15ab1a6ec729cc935e2edb) (br 33 (k 8 16 0x56a1d3b08b2ed6317252bc8c72b4508f2379a6df35c2527d2b66a69a868b98b0f58a7c29d3e2b51663976c91962ed4e16265d1d711d483325be51d4f099979773721d5e1e4a12445e4fa5095a994a4c987aac3161edb13b63a6e4edae136d729c836f8bdc5cbb6ccb1e6c5ddad778784c98ac737c34d630f97945142328de69c5d4f28a99cdca9a76c712d514c74cd62df0c72ed17b1cbc9aada2ee863f9a62c65f0f4f89f1fc9dad6df4bd0f64823ec6a7a7c28e9b9ba76a78cb8bb7c58dbe53cbc9997ba3b3653d63b5a5f0f559170ad6393e5dc3db67b) (br 26 (k 8 16 0x48a7ca711a3aabcdf22e558afbd83e9429914c8c98a5099cad2153e312a4a1335234c4aa456b1543a7857cbcab37c4fc3d17658c735e1ab10614a5524c8714885550af4a793e878b134c27d62869325097a54a9dbe1c5196389f6bb24338f24595e84b6c1a7471a77736c4c88b2ecd35897b174f8bb13526eeac3a5b0f5388ba5a9f1fc8f26a62d3c589924f9b70f136162799a98b2f6388ba7c7f23ca1d3d0f6b84d98e18a4d117134fa9e27d174cd0f1d596b109a358ea26c8f53d6225e9b53c8765aac33916969a62c5694ce32bd14543e6a54a9dbe7b) (br 19 (k 8 18 0x2a4bb0dfa382a5193166e99b7caf35d0f4f8a70e24394eaf2c687992df26a5498ac79786fa5e9b32cbb31c45a9e2eb10269c5251f4654392f498194974724d3e37cd329cd72be761862ebd09da7c75325be21d4758cd387843c3d5eab22e2a4c58795edb14f6b93b2ac1bd8e53d3c7f9b8a723cab1fe2e45c875dc9f3246394e6b8a735d276b29e43aac31d5253e6adb8793531453c3d179784dc9bb5d6251a6cd323c87b2c4ed924dd3e6ba1ea731c4dc6f43e6a5a5454ce3269af44d8c99d96b4ee9eab25ec56f9ecbf) (br 12 (k 8 19 0x5485ac4af22642d3250dc2ef53522f7d0569e5192a562489936d04d6f2949e46131519125621f4611c4a14c992192df45d53752da62899326ebb1119314a9589b66491735d0fbae9455c54c3dab338c92656b4a4bbb186235d16162a94a49957e342a5623aa524a4f2188d737d1635d2969d1437cd710254c5d6237caf559b70908122653a64b1ac4b1af4b1cbd4f4f9975dd2f36c632ed292da4da9e1e27c7f0df4f11751d524da6b0f26a62cbd8e0b136e1253a828ba7c7f28662d3c2e5626dc3dae53c871466b942c929c50a3269952bd0a75eb1c44ccb29cfa38942b1315be7b) (br 61 (k 8 18 0x2ec69d8c2c7133b91ecbb5ed5a86ab13a47af54f1565d9a66d94153d331965cc5db30e79b1a77736d3f0f136548bbbb8fe2ad454b455d8c55c3cb1d3c4eaf62f372ae15695a7e1e64cbc27e8e5d92f27d1728e8ba1c9ad3c55a5e9b87a9c24cde3f91e17695cd458db4c59791724c9b4be1e2b4c518a4d9946f4f8b9104ad1c4a91fc9b4659229f3729e99c3db6c718e538a3a4ab7d0cb7cdd2b4ec2c4b9bdadf1736d3e27d6b45cdb3f91e45d35162c550e9e36e1ed70714d832a6d423e91e8c952136548ca8c832a6d42b14f821c7758a6c8b07d58a7c8323da627d0f1d59625f6b4ecb163850a7c911d433a5ad76292f30e4f9af3b32cc7538b1196ada773526b971477b0b1285536d22e9da671934d7a25e87a66871639baae87a2e97a6c5ee8eb5a5f4f28e29d3ea7ced56df) (k 8 16 0x54e343294550ca450de435cdfa3858d4554e6e99b7c4d8d628679524a9659770f35d3e13eb7ace4395ba3a9edf35e7629c58c7121eee4acbbc9abc18b634f9223a94b5accb87b7c284ad9a95262b1e5e2a42a519ba9e437d36639776314e6593e5db4c4f94e8b13e3a95a6bc262eb10a1232a76fa1e699ae4ad3b116df4bd0f45d3e4ed2b4658e5db2453caf9b97366d378b97514294abe1edb1374f937324b18fe43c3f5e6bc43c3d4e4dca72c687ebdbe51c4a49987ebd5e1a6ad284c529c9ba9e6989b53c3ca3a5e9ba668bb7c6fa9e29f2f54e6e43abf26ab))))))))
(br 166 (br 47 (k 5 12 0x4662e48a7c8cd1d3729caf2fcdf1ae87b6c8ca924de4ac9) (br 40 (k 5 8 0x232ac9533745d0f09ba267b5689baa4bb2fd2b8ca4ac9) (br 33 (k 6 14 0xb0a9237e334707d464c558c5c2ecf645caf31cdf53c9ba8e579ae63c4d0f1428f1a65698b812ed629f125315198ba8e2ee6e579376f97eab0c757d4f2be6e8ba1edb) (br 26 (k 7 14 0x5698a998b8a4a4b17549229f29caf2fcdf092c5d3ea791e538bb29e6e5794f2bc8f27dae26ea7b5c752456351dbe53cd32d647d8d4587ac490a564aec22b471a4889b7d172ad6b2ecbf8ca4ac926e8ba1edb) (k 8 18 0x1533745d0f1214ad33a389fab9132ee6e1a650a7d6351dbe878a4a84c526f198b8419f471195492b50eb123253e4a99963879515150f9b95e4ddbeab11743d5a2b6924d5374ae32c924a35d5a639760bb32e2e9f53c8723ca71ae5d90e53cdc5698a8cb1c899378c8d7245633264adf16392a9250c3d624dca945d0f6d8c54652d29f2532c8c942a724b0f1134f93643a9ec0a1f3726edf559ec6397e6f86d95664c94a3cad19b584f95e6fa2eb108ca4a62b7d627b15edb0ad4f8fe5faae2645d0f2ac9295ab1325761926e31519a3854c9549284c526aa0a6f198b8a12450f2bcdf2fd5628e63c4c87a3cbb2ad3e1ec8ca9256a4a5fc4cbb6059245c5db5caf43db627))))) (k 7 14 0x28c5c97645d5753d5f5895329eafd1d926db5c9daa6b3a8e16d4f8ba9c629811e492aaeafca4bb6b87f5bc6bd3d4f370a7d05434ce4a94853a6ca950e6e95c3c4f9965c56351d7959e32a4826d194f9a6b132ca329c47aa64a51e1a26ed758d47628afa8eb3c65491532543592df)))))))
(br 132
(br 101
(k 7 13 0x11f43ace3ba955729c2966ec71254c54adf18e3d94e8e9761163d90e5397ead2ed1d52c5c31e6eababe8f9351be2e2275711262da4a342c1ee6e37b1cbf15742cae26d0e63c7c19562224f24093355d4254c5d4a9f2aea5a6e4dd7eb593121d152941bf53504da52cde3e115295376f94ead2fa219353dab22862a9f4762eab0c7aa95e31e3a8bac6db)
(br 111 (br 100 (k 8 14 0x1214b489a3f1533c476a219f2950ae2909213ed55610cf5496229c589b5854849493aa95098526c81484a91f4b22c49a2c48527454a84ca24ccf1ae5fc5c54d47596aeb0c7c5597e52c54e2265b720c134a32a4da5299e9f1292a4cf4f91431d4667c2c34d0b3694ab156cc42a4b14ecab42e62a6a7e568be216afd4455a17312c54a67c949b84fa8485275561a51d5f90b0bb772629f27442e62909d5520ee51cc53f33d6319) (br 103 (k 6 11 0xa72ccad0d35693e8eac492aa290a5247d19a09a48c9122255a41a3a710da27d19475627915a4696644d4949562810c54668e928c54f913494d356aa42827115a63a0e3e8989fa7e32a1) (br 85 (k 6 15 0x4a52142c9f98a7e4de2a52ab5192bc11c9b42d5a538ad418419b4b329c7b4fa852513ea926229d3f2cd5a24a6d55ec63a86d29d3e4963a29d251c475474f6b1) (k 8 19 0xbf10e24c663494f47d2585ab4629d462a4b1d2d26393f2ccc78c838acd3f6282bcc729eeab5da54d988a71a653a9428ce623a9f314fc431a64091e51a240e66f8bacd5a126ad55cc711731d5ab3b193121643ab438c64ea50d1b1ec44ab63d8449029ba9a9f9669b56cabd2e8eb5a4ca3d7c4c54d1eef65989b1eeb6c595f4fc7bb5a371709b2bcc729e623d8af29d130b6b9490a6d2677194963ab108b90e85a855a5798e312ba95aa1628af54852b661f5f5472044094a629533711944e2e28e7e187a4a33434c68e116c50fa4493290a6e6e6f18a158c6548cc1942b18d0b568c5249323d11751cde4711214a659298a51085ab4993685994aad22492639e494a62a4a2653917466ae2cd4d9098ea111744d1b47489ca4afc94da44cabc949229d2590b4d629f)))) (br 146 (k 8 16 0x29d8357cc714e4ad8b63aaf332630b44d1b286998724c84a5468d90a47994a199e98a66bbb4ecbdb599438326a6bbad66dcc46495b3350c94a86bfab8a9a17314cd4963c7c2ac8357c77678cf4789f07755abe67ddd7e578aa96698b3d4f3f1534a5774fab2294c92eebe4ecbf9668fe6d8f2164fddc1ed5798a9a52d4c52d7d8e18a9f234931514c54b0b0a52ce16ab5fcdca896224d3f1ec4dd5744d3f3db26a6b588fcc54d2ce1610656cd46f071569624eb2418d0b569665a88d42d628110a56ae59e4fd2133d31262991464d98e53b25b6d7) (br 141 (k 8 14 0x648852b54a45529afa7c94b6c4fa3c2953e4985894b5b53464ace8e4dc9ba535f2be166d9298fb1c2cd624ca7e534b34fc4fd4da3b253e15550e6b3f475214a5b6d727e85862c2d4ab58a0942a54fe76bf0a1475211f4b9294dbaa8b136d8a0ad2e66ab1b685a96337484dba4c5c8f8a4d7d1d15f52e934f0d3a4a421ec712c633470a9518f634d5b419594755c5fcad1d9f85fc654918aaaa928cd1c8caaaa0d7c536333f45e6a51d5f0ad5ca971f4fc3168eafc4e52cf) (br 161 (k 8 15 0x27cad216afcdc2bd66a694b470af5697287256569c44f95a43a148aa7e52a645368eab8be38a3c14a8eab69e162ad9f852a24b96254d2628a8b1599122854aad1722c4a5569ec4485f29d5a854f94f15a6494258a7d3229cdb47c5c2b4994dca736886147175aca92f9661771753d1f55d3710b27ca18b91742ece45d32ab86d18c9f4750b4394ead528b91214c4b98ba6e8fab49d99c28e16b2a3a439c421d5a5ca1453e16b293e42d1d56a6592bf1318590e47e8e4c62e4fd6216287518a5a164d966ad11251ac4238de6993a3c97266d5f34d92519ec568a358a153e29a53662ad146b14c91e234a15e48f16a3291a579764766c8fa9f4b23e96d7c4796c4557250b25b6d7) (k 7 16 0x4d8cf538a9264c92f96b3897361cd3d19562ed55b6a931735c67a17474b445e6aa8a2aaaa829dac22aea9c5d4798a5b13058aab3151d414cedabf854cc5154cd2d89896b4d5f5aca9a4c7ca484da7c691ed9229d5647d6337))))))
(br 100
(br 111
(br 140 (k 8 17 0x4896a54984b0952250e5291d4b10a159d559dad685a8e1a6378cf3b5aca751d0b2c64da7651aae7e7b1611c4a2d467e5f09fa7c8735c9f916a326d625390b4757e03548a429f2fca75ea24474c2588ea4fd6b2ac9bd1cf613651ac4a72fd1251cbf4d04d957372fe768ba1645c934ed0b09d4fe764991655a167b2168b97c9f9166d2249f518539ec874751727c2d67e8fc2cef311561464f926559624b08c58a1d1350913116a324cb5449474cd1b4fd1353b3c26e6998e438e25194f3b5e96ab597e29d3b558bd2acb56789d26b3f57e1715) (br 152 (br 80 (k 7 15 0x5f98f2f4ec4f94997c5c41c2c27e6d1ee6a0f6458bb511fd0d38871a18c72c5365ad438589d4a46d54d4c4856242d7e549dc859360d65714f0b2c4a21fcb142c9b2a4f64fca936912a310a2268bd44e2a18ab2f4fe2b4394a49d54a16cf) (br 68 (k 7 18 0x27cbf0812f6a27107ba994e3b99e5196a5f9fc17a5a962714949928e9fd4c775386ba763ba9cad4f887a9d9e0dab151c2c92a260fa92da5514848733c8b245624c89f5293a27ccf5696a33c908dab12d54ed30593c9164888b909025196a9b) (br 86 (k 8 17 0x3694a655b497a17151438b9aea5a3ed30a744c8321c9ba651d4cca22ad0b35cd326ca70fe90a2ca931cbe4d5631fc4f94eadb4cb5ac30b2a4da34d3f4b48522c790c4458ff5152d4c97a3a58a16545352b6d32a50ba98d449a2e55892aacbf31ca724c558ce5e16553a4d172284d0d626d3b1ac9a5125f152953e129a3a2ed362434d0290d463a4cd350a7699b4a558da4042899c49b42ca9458d729e7e454819693aa30b6b58d645c6727ca75588329e16cf) (k 8 19 0xa95c4549a64890b65103792c46b6a6c7aee67a168b8cf42ecaaa9295a5b92f57961533b6a9b512522accf45ea3b11622c90a408bf216834cd538d14a2693a58862408a32f99f7517a42963210874dd4621ca942d566998e0da5e91354a4c7f1513da165495699156911568722d4e04a3aaa439ac4318deb5102ab4d8b12048322c85244991574d946b52f5ae0da910de8595699122a70a2846a2c684a8a8eaa504aa95f9c46995217525265210a4915381c9e46d152752446a31c8217525124ca358899d4e210b53aa4b53b8858949953ea9252b52ae5390e2594aab4d90b6b93505953ada92c2d7f0d1224c98e4e96a54889a65752269d9c497a772509990a5217e4a89d4c458f636eac9d9dc2464a87a1a89b3d4e24c9929c9d1457e2d49d266baac4a9906a92ad367d)))) (br 144 (k 6 12 0x286ad93b5a6161629f698b14da24a1889194a193654ac565a49423da4b4d05194f435694950854cbd4950d4715b294ce1a22477122a720d5992b3c1a645aa299db6869b95134e925254315) (br 168 (k 7 15 0x1714d4a92be97943b48f644ab69ba7f250522f4bf42cad44db49f93f56d849ba3eb0a841c4b12eea123e96e154a1fd3321838a96d2ad856a94439f93f2f8d344c7720ca722a53a368eac743679132ad153d88f9ae38922a515a53b3c29eaa6b9ee4a27ccf28c4f946ad12558a9c31afd1349) (k 8 17 0x10d1f453a268fa6e5b55d86899b42489fc9b4d425acf1ed4dd0a52a9a4a840c3a122543892ea5695250c9b4d4a9a4de40f248936890c2710a59a86d204cf308f2ad09b30a84a9a4ac4ada268693209f8aa7ead99e8105694a711566a2c47b2453633c6d54a840e2a1678719f94a48c369381226a19155353f152318e29a9a71323694a5b43129a1a26925749125a48d264a33d5b142529232986dc4595154d69222444a2b494882b50248d270249423ea533d5a34c5aa6d134958da4969255887b4e8ad26c92922b12fd12b283092243525b4a2451e1a92a3a89b3c14f6d869428d8a18fa929ba4a6ba773f94d8417e54a869222a3da16a1aa8fa47427e61124516345ee06c22a54248ca61a244715864b59)))))
(br 141
(k 8 15 0x13710ba7ac69dc94a122ea797e67966b905396acf5690692ab64cc34434a12b5524944958e9baf8a3a2e5fc75454ee8627c814bcb19a84394ecf47c4fa2ed769d2435da69aa864d4adc2c59ab69b23e14ead67b4e436109b2a4d34f99160561c4a3ab28a92149b9ec9990d6453d3792845a2e715d5612149fab69929e6791653ad68bab49fc96935119e9797e6ba7e19ea7292b559d5f2fd3fa18b52653f8f8d74fe4b2914d295154f8de22aa69464ca7c9d89f6dcfdae099ae96a9f21cc78f93f4ed6b42d7e24a89cfd5f0c38dea73da9a34913588e34747d9f19)
(br 86
(br 148 (k 7 13 0x11f5accf19e37aceb58fe9fa6e4fd215fa9c90a8e9ba3eb519e9bccc1a645953871a6bce8d4e29c8bb58a731d6a99cbcb48b6a1b69636c210f4fe6ab8da419c8b4fd023ea92a91e575988bf31ca735d374fc31d3685a6aa488154cc4639ae9b986a228d0f4bd1f146cf31d6325) (br 144 (br 146 (k 6 15 0x6356b556a6b497225102969a64d1355556ba99465ca74b126e879724321e9b90f4ddae7b2869a87f20ca785887549a6cf2a233cfe29d578588b69a24a4a66b3) (k 8 20 0x98a9c7d14e8b2628aa6463ad498a929bc5c63a1b331a64d9b6548c6aa8aaa62546da5399c554cf632aa9d1369d912d38b8fa0c71745898c5d3265c635a8b4d550d17331a789d4b667430a7c3d3b53a8e43869d0c34c8ba1a9c878ba3e43d1f26a54cbd7e63daca793168cb333e5e5a8cf47cbf31ed7610a934e628a99e27717555972d54f4ce87572c2aaad61558ba5f5333c5aa8e6234e561a7495fc99a0e3f4d)) (br 168 (k 7 13 0x18f175ad4f2168ba3aa733c2dad26e47b5199e54ca333f5a4bc2d962d6d952d0c70a0ff530fecf1636928e6a2f2b4a04391029d4b5532522e4ce2614ab59631f45d374be4a28e97eb4cf8ed346b89fa7c9f99f538b8cf97a169696b53c998a8818ed0c8ba7e9ba3e96a660ab31e63174b53717e6798f132965f98e67c7e5e136a36c4d89fc89a869fa5f5723e8997e53decc74ce4b49) (br 176 (k 6 11 0x3890a40c947d2d49919e92aa6969e469ada9aa876910b5b4d397e042d71d61e9aab91d47cb2ad6864b64b49) (k 8 20 0x2674323ba1342cca8b574bc4b54dd892d30b32117a1936abe868ac8ac442a969a96b55d25698cf496165952f5e5751a6519b4592045b5556e5a55e6c6abb629f8b14be8a8acd50d2490f45ca999e4fd472f0a333e5f5715528d3e3dd3427f65d489fd971219e9d206aab6af2baa5a1cc955227ea7b5d0f13e5594ecf19e5caa6de953d2a2b2f22e152cf97aa757172a9c94f3311134769a22c995088b588b553c22b795396a4369f2f4ce6231c22e62a71319aadaaf9a74db594d13534e5f31abe0496a2e97a1a45d2ba192d9296334d3f4cc89d152d4541d49d4b62e8992d9297944e2aa921a435134565e929e444e5f8198dc497965456e22ae97a4b3514e45b4c3da6d624d44fe6ac2db4338f6d32a4549179a8cf69cbc2c69fcbe6abd9a76b067b4d5634e26a3d5c9fa5ea3a1a4bd478789f11467ac52f8bd0e6369)))))
(br 146 (br 76 (k 7 14 0x585195446b97e2045e944fa05d1f4be390944d38894da49d48572135a1635215446a0513ea9d0d2e41f6a2bd34c873121e18f3197a7e1f47128cb527e98a42b96b9ec2eca342eae6997a0c68ca7c9342d7e2622f642bf34e2e4c61e18c988d390c5d0f53a2436a7117e89a88c69c522a5) (br 61 (k 6 11 0x1dc874dc42cb326cbd8790f26c835493a9ba9c5c9663794e1625193ab91f51942b1c5e96a2c94a5c9191c47f26d46d7) (br 56 (k 7 15 0x58a948968458e44311e4a9152812444497e459564d9220ce45a5a9fda5b136231136912a547310a3b49223ca93610895e6635914952936589564745387353d7e5ac4d44ca5639af3151d444dc6bcfd4719) (br 51 (k 6 11 0x4d97c4d9163eacc3e9345913a4dae5190b32ed3e5fa249899e1845f8b7210c5314488c93689588b90aa5ecd50b4089b488b316552a3) (k 8 18 0x35cc70bf1f59e1769f2fd1217e8952d5c2acbcabe9f8b93336e6e2fe3e45d378790e29298af3170ef5721d9e2e5af4319e55e1e8ba6e4390b5f8a563cbc488525524d93a91216b116226d224ecc44ec84ca1535113a42ac52113a45a444d8c9332c47f16a58c2c45ca75fa6f1926d124c44f94e43a2443acd72a3172268ca678308fe8790e6794e55194b54493133c894e931529521bc611f467ae5192949b8ee378fe45c7767a250a3f085988b334e4248632491314fa325a97227d622e5222e5194e84850f4dd7634d37589669f24d120918b99e87a24bf5288943422e42226a294c2c98aa2908a5309fc44c6424c7f14e8b32a5aa95194c639765c96a59889488b335cc74d8cf5594a484612a252a530b1214486a5526c48a431909b32aa5465d))))) (br 151 (k 8 16 0x524892e416b819fcc5295445086a5a6624c549a8dd41a8a75754f858fe4dd8498a52490a9a4949b0aa22254f2d6634d0bb448bb2f5425ca1a11251cc4a12e54e11250cc561485492430d8793548453ca55f0fe3ed44989314553f4a57286c2ca95f8af93685a8426ca942e627d2e58e9922e4c5135269e398539fd0b26d1219ea7869721b5150d329d3e5f97a890a717d1320e627d0a269ae498a7f0d4c99c42e1eb0931285615f9364c5612e50d559a6217316386745ca4b3c33afcbad844c4a12e5615fa268b0a72fe6286ac33f09b57d0b586eac74b546264614655fa3e53d8e45d1367cc498db5611f42fd4689a89c45e55d4c84d66250a650b2d44c532b0a276b575294854e526661c47d2e58e216a722cb5679ec3e8bf5083fa7c712854643972264b96399e85) (k 7 16 0x12912120571284fe4d9534909ba4aab610915390b26d1242c9b268a9224b22164da24cb3108b1633f293874b66226237296f24b6e24552db489fcc6b24cd2d27f1d47ea2b08bf2d4b1449c4449663da2a35cbf9887f42c9b90a52b917245cb5599152ccb12d5ae13a9fc5d6b574d72eec59ae8b4cd7e27e59c5cbf51d4e2ee399af174ccb506fa3a2ea767c6451d5721e45a9d9e4f8cf8f97f0d))))))
(br 140
(br 111 (br 88 (k 8 18 0x16698a7e9f63c8742cab45ccf1afa10ab2cca78eac66bdac26290a775b27690d24a732c4f957372b6486924c66e659bc32cce3aa3a71b09494dc33cce27ea93aa3a71ce84facca494f3f56c23b695e8c236a433142853cfca2d6c1977db4aa2a0a3aa2cc5320af90a374956d314fd37a6d1c9290a4c8992142351271a38891ed4d24ab34c63a094da491484da34d1329cc6598ee891669f8c4988f69f9cdae4dcada624d44cd0b1e59c945391e59a153e9327e679612658509f538969b9f428e623d99e4d1c4c52c2a68e259a393144ee231c3684d44ccb3d98e59a7ec618a4c8e242d1d7113f633a88bcfc2686ab698b312cdaf35) (k 8 19 0x2426b9f4235ae45d950ff7f234194f83da6506a119422e8594441a884188d4fe05991154c8bb5150964454b3b08ba1066b9ec6d10b4fc553269131277152cd427917f5a5ae419c45a6631d11a1a906108ba133a8cfd154c45794e4fda532891463e93e1899b907955fca323542910da32cf64847da6a2a2628a9669f22a3da0d422cc5fa6522ab0a89649d4c89d388934fd359290b0ea6d2164fcc451c4e32cba7b28eb355aa41c5255f49348a6a2bc2b253dc6ee8990e91508aba7e8bd64931422aaa13ccd53e1c44395ea114341a3a3acf)) (br 101 (k 7 14 0x49427e62a6a3747052a7e8e3fd5ca6d7c4c68f0b0a1264b94f91ba3b6c2c4ab262a0a7e8e58cbb9b84fd1cde27d0b2ac6f5acce3f8bd132999164fac4ab2e50e1414fd1d5747852a9b4757d0b36d5d2d53363c7caf94a8593755afc4c5250f250972ab1315366ab126e69925215621174d55d42a54f852a7c898be39afe8f53852a7c99972a6a4b1d2ed7f17) (k 8 16 0x112589729f0ab2962eab8ce538bb9bafcaf0b92c53e8ea2e479375fc7c28491265b64f94a5fb5cad94e16a8bd24aba2ea756d4245ca721d4754b3c9588a94a9fcf852a7f1ebf91eb394114a58de587576be27c8fab8b32bc529668aa7c8f55c4ed3e4ed292baa0cddb73f6b89f2c42953f770854fa4d6b2c64f9ae63c2c5d8854f90e28c9f94a9913e8aae5ae4798edb8f8c72950b5ad3b5f852cd3a3cd457541a3947a59a65fcac5dc5debaa5b02a894761a3ca444e5694d7ca3aaa2e5ae2fcd3958b363d0b94cfc4acd75fcb523d4235d625cc7d9f1b156538a755d9e2c4bd2764f9b73f33cb327e599e4910db33e7eb96b94148435e7e678932953e29576b109f2ed628918a29562911129f96667ae44d5592953e4caa62e28c52a9a9fa649f966b918e539ae9f95ec78d758d3b52ac66f25)))
(br 144
(br 88
(br 103 (k 7 17 0x1a7495a4b92a434d5a9590637e1e23ca346cad37d0f2590f1cdac2a52940e3ca4a52549737d106112c554444a34d3a485591aa89a6d8d24851c949234d3248c52b6d234cd2436525c94929c62cc50d54d1c21f6b1be8dd1d7d1a69218c3891a8f4491b43e526f14634d5a8d91e2b51b5c92554a5335) (br 89 (k 6 13 0x938bd255b495374a4b925e92c3c23e5e8da4ac71258ba1ea70b953d1f8d94692b5c4dd8a508895ec50a7cab4de922ae3e28e892a6626853523e4adf) (br 152 (br 92 (k 4 5 0x2bc9f35c639ae4f9ec43) (br 84 (k 5 10 0x14ed34b4af32e1e25ea1a92995368e3713e5368e4ca566325e8ba1e6f9128f) (k 8 16 0x24a3191e931bf6b4d4b53461274d29b7dc3857b2ca72af5bb59818b96329ac092553ec22b68b355f487976b1dac4195a48a4f1232ca720d3710fb5afa49e2772990aa1c89222c7d2ec852886a32ec0d4d6b2ecda6151d2b525434369c4c53088f3147d3b84f9ae371b4bb5193735cb591e8f95e5d9af5311e5d9dc22c9f1b91e5da8d1263ca9947474d43510c5d9b435ea63b946892cde487a2e1967d6faae28f7d616864accb1967120e5e9287113ed322d5a196929458a37c8eadb2f25eb195acb15e6fc9512122b29f4c549429d6d6fa5e58d9692a24524944976a4befa991c86fa664c8af92a24925f46d6d450efa9aaca7d14ead494a3ad69aa24b36915a448b19bc9da248798e4bb592f4ed6b1ec448f7b349844e152d2879d1a6a18d3b2d368e0f7435b5510f65e56b4cb4efb49))) (k 8 14 0xa1b14b91775b6874921e6bcac8ba3e8797143dbf252aea7a4a27cbfd0e2e35e6e45ccb51d376396332d25878ad53d49495be24ad74dd1743ca7a4adf28d6cb08bb2bca737e4a14e5d926d31c4835698a27c4fa9e92b5cb1c3ca4a4adfad9b43156118b6927645d3b47976b5c95124acc50e244c95325b443892348b2ad494c51ad49a8e51d1e51d76b5a2692292892d69ac9552176b5a2492a64a92d6bed2419697a26923e95b474ac8618a995a495db44c912b5c94a9288a4c3c2a66a49ad7254acf74d))))
(br 92 (k 7 14 0x4d52532c4499651a375b13322543ad88ba1f5bab8c72bd968db6c9a9a627c7b92a862fc50a7d96275431347b518658f7255acb1d5c6bd0db7310d34d65e4d59621e8bb2db71509f16d46b3027e5e4dd5e53a64319c442c635f93ead15b2532cbe29cf659aacc39a608da1a1635e6b25428a5a1e5f95669d0c8fdfc29e8643dac34d4f611a7572868fc6c24d024194e3890a4884a205124ec955acf) (br 76 (k 7 13 0x27498af2949f5150fa5fc34aaa9e95a1a5f426a6aa2b3a2261b8d25f1d1beacd56624a442eaa3ede59d1bf618aa8443d1b4191a35d1f262368f6cb5351b50b6c1d6623e843868bf6289f37cf68a8a74ad791be94a92418af6594f155346f9ed42ab) (br 72 (k 7 13 0xb34a411ab36f90e5f946a90890fe469a541a491f4ae5246cdfac8894c55508b6f91e5189338b14409174990e53ab4564ba31d2659549564c540c9552cf0c52fca72259e116df46d3750a7c26f2917449b09121466fd871238838cc50d1132554af42b4a9a1a36db) (br 68 (k 7 10 0x37ccb51d2b1256f996830df2e892a12141254629d1e6f8c493462d24835690a28e87a8cdf05995a3c6997e43942ad54b3c3295e4697e28f4920ca7508479be2e92725054b7cba24a84855ea7c4195a5a856d0c5390686a6f1b32d42db) (br 64 (k 7 14 0x4542a3496796433e937924c67a7c33cb2db29a4549f569b6692f40da4d20d496f59e8aca46f8f65199d1ed961ecb34ae4a17c959c47543c108af28cb53890b2d4212f87643ab42fc932748756c959e0cb255351518a5f92556942cf4f88b99e3da6f2550ca30abcc63e9ba2ecb19f1b6d838a5667c957aa9) (k 8 17 0x33cdb11a4993ebeab2a08cf24c7233d316dd24bd08fc6d2f13e87b7ca4906168ba2cab59e11acf2f566584492b62b290ad23ccb50e6227c834dc9295a5a9430f3d9438a89329c7f22c770ca7b05d145266d21c53a840769321d5a629d429c3b50a359e174df131c4842b4b2c50a9220c57b2d8b4d06d2e8423d99e59c95560cf455423685f3e9749899f255eaa43e83a8fe43b3d5a524b31666d92f37d9e11acf36e93610cf3fa169a9526dab4ac854c56934d509a45688a95a46d24d26246956462a34b21a5b65e8cf1b68703718c8f679069310f22906958af37cba3aaac4c4cf3093a8aaf55271)))))))
(br 92
(br 160 (k 8 16 0x4944961e5fd6cadddcab0d71ee4a97cfc9ba8654a93152cc928859a68123ea2a26a90ff4956b3c2f8f64ad0f21f815a43d0ba9f2457a4d489588a3c2d8926c26a2b3550c85936a1ac4578f6ab36d462048eaf4b4aea50c8d6da64265b62446a9f1354caac9aac4b590c5ea24b31324f93f6d9567b33e4a1464fcf6db2ac3d9b6cf2d24d4db8aa5b4319e4dd0fa1dd46793258956a1daca19a69ad848aa1e948a93021ca925893b3550cd392d5c42d9e17c7b33d572f568338fe4545f2acbd43c7c4c9565884ed5d474bd0b4fc3caba8697c5c14646aa56d4d5b64de1636d4755d3e8ba5e4d50b20562c722e55afd9731) (br 164 (k 6 14 0x14692996569355f8cb4955e53cc4989ec65c549890a4ca2e8f887aaea1cc5176583d913315864a8db6cb309918e6b9ec43988a346d66b1262af86994745e87315855a11798ab65e494852b636cf) (br 172 (k 6 11 0x67cc412d98c95b6494bd4f857cc494c547b55a8c1ecbd36cd7988249653145bb4cc55d6064a9905795710d8e8bb6e6243d173d9318a82bcbf311ed56cb0998fa4b1b) (br 152 (k 8 16 0x13522427f0b5f95e4684fa3a87afcafa19171eda6bd0af29cbe3daac3290631caf2fd1722e5fd0d7a20cb54f84f8fe5f21c2fabc7b559b6a303197d7e8793e218f613553cbca1d3d174cc97a2e99dac34d4f6155d9e26cd350d624553745db6ad08167885b6d26067d5d4354936db4f935588912c5562f44b5b68127491224b32c4ab518b12ac4096255ab4e220c5b2d4ab19e216db22d3e58956ad3d8288f653a0c61459ccad28d16c34d35b4b32234d3baaf49aac45397e57aad3212624cf2d892296af4072bd30e64326bcdd57a4c8c40c375084915e57a5d1644c9565899e469368115e16d7967932558d7555795ecd50b2529e92a6624ab7a2a8fb6d6b51d0b4bc85ac58e1569f34e2e26cb12ec4752f9293299a2e9f1fe1e4d481266a7a6e92a86db1472faad5e21d170679aa7c2faad7ecb) (k 6 13 0x17b154fc8f93f97a8ca192258ab415b476797e4565e9f95f2fd3fa18b52663f1b0b4d85a19f912598852b59e33ca24fcb333f02224ab15ac0b3d22224cf58c94878b144a2acb)))))
(br 88
(br 160
(br 152 (br 84 (k 6 10 0xc4a3e5e7123f7508f1f65f4d10f4d51e869353e847c3ce32508bdd46a24889928a73887d86b2c1aa8eba98f294914d64a145cea4b0f38b7c1b4fa595491f61a99) (k 8 17 0xc6b7c814345d49b356a4a1a4a658b69c5614950232cb5c957a24a4d2f66a0dad34d55b69146659bea695b9917acca1a9116d50d35494adb484ad25baa5b43286928c765a3423a71535256fa1a10644a7cd733d5ad32da6b56dbab326b6d33524d2445d6d4aed231d176587d435611c43094342d9e63ab65e25a89434a9ab64a087cbeeab2a5a92a3b431474ddb44b6f223a6b9c6d30b08bb488122d5a2f512d315a50cd5be2d24ae6a711123b9669b24a3ea351e7913aa2979604bd3e9351f5425a43b284c722d5a5a599055451433522869ab471a483eda41f6d37515a3e97b4552421cc756924da42d438684d2858d2d2bd5146d5250d0a34f8da86925129910d494a3ded362972f24adf32ca5858992b4cb14b25435a655d335a68729)) (k 7 12 0xda409246922479264b8b1242c35d03c15c6daad2ea5ad2db093234cada6d5b490ad2665e65c345999e4484795acf2cd5b4fed6d99691ed5b33d3f37887a3e9ba247b2cd5b4985c686811b4a8c354921e32aa54b25))
(br 164
(br 152 (k 8 19 0x1a71747d810922ccb443dbf1468f4fc51b1655916cf8ba56545178ea5286d0c43d17ba88bdd54f2488bd0c86cd55134d0a22f0f5c712a686798ea717644c5c8b5687121e8f98ead434c52d2a8a25332f28643863a9f2f54cf647ca753d334f83390f1f5585298a449429f21c8e95ab6a9c87b1e2ecb316b9ad65ae9621e6bdacb5a4ca52da332b6da571594cfba95baba9b47147b1ad2a2aa2abab7358b94733d892eac4a9b17969352a6522c6ad2450f35e3e27c9aac6ad35d0f89834cc5b5a86ad1a6a1e754d8eb7c5798e6b96b2b4892cd260d769af6a1aa36b378c712da8af6a1dad0218a54dd48eda5514b54d5285cda54a49d879aeded5c87ae76352d515a66a21ad3315355444ed269aaa3a54b74325) (k 6 9 0x24abaa8b432a49786bd0ca9bbacc469253396347545a191b9692554b3c599be37d47b1a6f3f2a650ccb43cdfa3a775b))
(br 168 (k 8 19 0x1331be50ed647ebb6115a19f1f50ec2c52e26b95f8eac64fd260b3711269fd74a95295735d3fb58d74fd139ac944fe4a65c345d9ae1b599614496a667af497a4b3543431d5751533476a60f51d3088f32cdf474ee679e42266accb0a22a1a291766b90d31e3a518e44ccc7a98c23b99e51966f2314710daad2ecd730a9ac951d0daccb82c291d5ea6a5ac812953592a249ab32c288a29113a39225d9ae4bccb4963a3915a92a3a44966d22bcd74fcdf17637dae4d53f171ae4fc2c6f92231d5a31d766b84494256a7caf35cdb1f0d7244ad49ad635cad9a93b251695e8b2ccc750d4c92f32c5ea6adf05292655c7d3fa999e858bd97c95339492537ccb2647120c435325d4e2a6d1d5331) (br 176 (k 8 16 0x49ad5254d4568df49492514659be77145d5984cf54cf37911d224c56f9465b4c5115355691f16a5ea6a89658c7e156b4d64a2b70fa18929029aa24522d525114d6ad7352490b6257b50d352cda4b5afa50e8e16b97c3c6fc4d1f4966a1a3496d3352291f4957a35d75868a2ad3352268ea1a85a874710f42d259aa1a6f2183baa651b13810ee51dd58d08b56a8a2eeea61772612446591f4bcfa9293556a8769368c297a51cb29ada49a8da86925129908d9966fd1c6fd5d3743eb655d5d43ca1aceee51d2f4b54b31a53d0d9e5749aa8e339874debb6d26e86e954326ea1e352d16b92a1b812c66baeaa1ddc6364a95a5b3b9f85ae7e5b66b2550c5b52d9ab5aa1ab6d24fc6fd2c9ad5cabad2a5c94b1aaea5b2c2d2df9aaca92f5424d35aba8fc931ebea8e9a925b4e943070b34e9632e8f7511a85e3486a3ab4d0e6329) (br 180 (br 152 (br 146 (k 7 13 0x38d4c8b1ae87882bc8af33da6bd94f64e166290f245536b14b54d4f85ada6289f43d538f04ce86594a6e236899a7ea5aaea196571c289f25b0f20d52a52ae8b943879766b856d129493444932856071a2ae8bd8cbb35edb35) (k 8 20 0x11f21e8f91f170fa216992a535e298a226d33155a16723d1f65d1d3f4ec8ed3d4b13b4d62f5b0d38ea9c2a529a3ab6a5db6ea2b689b4ca92b62954e65c2d6dce865acead94f474cd5353f2644d1f43d4fc4b7c878cb1a7174a50f44dbf5722e56a3a28b3528ea2c3d174750b65831d325ab2d4f418abb4cc54d62637ca744d872a717b6cbc5ad87538a72eacb1ae710f2ad1964915a38964569049ae2d332a4ad9474d596998b94733d0b9690b95a5343)) (k 5 10 0x25e998adb7d2f9d8c8ae363474a735e7e31b634ee872524a256b1c97226455b6d)) (br 152 (br 148 (k 6 11 0xad2149fa66a9b032528eb5b46c3a66928df4dd4351c929bf5756e6b7528eab95ac08a96064a51eea0a9c6ab6c0c967e99db4ba92654d43b5afb651be37d5a29596a1a6745) (k 8 16 0x96de48d1bd332d49ba2eaba5b2514640b0a2ca8adf133baa8ba9092428cb37f1214f7956e6436a441be77234cf28eada9eb6a66b2aae67de6ea5e65a4d54323421a7718553bcb2c436f2ada286f90d23cdf4295356de7327925e245be658518392945965e0465a2e28e3e6fdd46a087c4d376fd349210f47cbc5794ecb21edf3896332c21e8924492df1334d49325aa5879c71214a40a6a9f0a56f946d2a5a910afa6b7ad2af2b2a5b0f92aa4498bd435815f486daf12dc94d696f2303895e66a36a54d5a3ecd4bd43451d353ea1ac4aa68a26a49c5d0b4351f26aa5c948b90c8692581256a915b9a9454983e8b2509b4ee2a4372ed4779ba8c090b35114a909a468513e9531155a86d142c73524e2e5e95285a1a95a3b75cc865dd4df6149ad351299)) (k 6 10 0x5d4ad26499937646ea2269bb7c9ba26a74cd5b6d13f9795b65c345df22ad93f44ee2314612a444dc55bb695752f021273f0cf56e969da7f812ee67ec6ba6355d6046053b9fab6935aecb25)))))))
(k 8 17 0x11f1411f5332d4a714e639ecbb2f11398a928698a54443c9f4d59e55a8442d4a6793e89142a8b14555424498a21c4b7c6d956224c552844cc4c528712cb0cf36d423e98b1b23e51ca511e538b23a974a094e6797897b3cf64bd4714b1f658ab4d4a526e85a7c409d44c45d86d1dbe36c679b7493163637c679b7491b6c514297c34424ccb51ec9996acb46c937525e6798e297554fe3e1673f878db14b0f33cbf0b28731ca7478a74dc47b1cf68d8a518a3e8ca9f12232af4ab18d48a6a5919c21d4a49a162ae43a6ea59793755a0cb18f269c3dbe13731d4a9f11f4fa1f311ec2953f2f36c98a6eab65c9431d0f98aea4fea207b189562ac82489b7310ab3d8db0d3e8db0815f8a54561eab62a6421f3156d3f29e4a8da862366f97cc759d570fa670fa8706999eae63c9492c4c43a6248a9d9ead))))))))
(br 94
(br 100
(br 152
(br 90 (k 6 14 0x1c51d1f5566798e4f8388fe9aa95135389f6bb7c6b98e6fa641129135c96a6ed245d3744cd726c9609e89274a967adc3e845a9d4a47d0f1fd36cb038a0cb352936a3) (br 84 (k 8 14 0x1ec3d93f2f6ac4b444cf151454e21c50d5f89f16e7b569428711622aad4d50e6932a1b6a610aa2a5b532f99e4a6227d145496528a8b486ab71eccf4445148b5fca4fa869421be8ba3e9f1fccf2224c8868fafd8a9103f9c5be2528ba2a7143427506655f871444fa22ea323e9f035a8e2e3e9326fafc51a8ecf62822c7d4f9571743c4c8e63e93abf33d96a522297a168b9258f888a647d638a8a2a4ec5c9794688c3d4e9b) (br 93 (k 6 10 0x24a495134c89b65947170c68c936a714699a4b1f1368cb1c42a2220c4ea24a148851c74914383ea149127536b7) (br 111 (br 72 (k 8 17 0x9667946271a64496d110711f499475bd2a889134a14e87d35c33a250b5111d44c4e34c892da2220caa8ce4ea244d2aec5b14c4a72a110e5099e7f53c99a8e3434f1ab2850ce561264712c27da893b812b692885636a3692ca458ce1c73a18a149c712224a11bc4085a5b31e7247cc74c90a316231508920d56113374947d4f845b154654543210e28985594a41b4c2aca35a519d8ac250d46da13ed32c24cd4489c66aa264fb45) (k 8 14 0x7f154454f23690a712436d1464293ab734d1904d314e23486295b15515393692d314224c54965b514a44a55aaa98b153c8891128729cc74e87f151a2b1a94863ab5b58a9c48bacea3a6e1ba250aa50c596aa20fe699b6422aa8a1454544521429f413f294aa96a8cd322e2a16e69c54ba8aa55e2b514b4f216e62a8ccf445532953a32a88aa74545469cb47942c4c2948945496933695149698f390bad5463459a7213689f2b49918e5b92c1f24296d4d113c844a4a3895a9f112a52650a42cb74ec96a8a63d4d3ad7)) (k 8 16 0x54569388ba349510b9bae75554094aa31519ca5a2b49a98b1321e2dd0e6393eb913e37a4a63932a5519e48a911968871266390e4ca9546909b4529360c4794c821ce25ba33130cb8b87199a4a2ca324ca9496ae49b51a142fc855c94a4da2c4b536529422dc1c44da887962c5c9989ba79bc3ca7e134c5a8a645f825a0c5f1c59e43a2c4d8c52e65a1c50b2551a44465324289b1bd6e284c5142871454b53f134623c87922ca247cf6b9028afccf2dd8a22c7b21c835c8b750a445ba3e8798e9b13e3799e4398e4da95469d04db0f2f43c9f2dcd74fd1f4c84553e6399f1107944d3e6399ead12f51e16b704293a8fa951326d3ecb8b82e4c74cce45c99f2f01ba962e4d90ecba789fa14a8a4465aa288a75752ea48da448c845ba424ecb64ad3)))))
(br 144 (k 7 15 0x11515a5b87b4d92559a2a16f0d4956a2d53a1551e58a3dac2a7a1a92d6d156f9254ad1563b5c47d175ba1e6794753d0f33c8cc558e29eaca329dc5546b9067cbc6f9af29aa8cf64d5bb08912ed5b2cccf868c735e571d) (br 136 (k 7 12 0x13f152ccb731c9b93a4dd8e5399b5a68e26e92a329f8b935274a94b5256f8ad0c74ec348b99f19a2a945e5555162a2fd4a13b4f51515639a6b9122ba8c7548c796853e3665a572f6793924463aa44e69e8ba8e5ad8397b3c679ec5da26ee5154f59d5751c4952d33d3ea9c5eb71309f26d4a59a2a10d4954a912152d5a45089f2dc9162c55be2152d09b4acd3aac558ed7) (br 140 (k 8 17 0xb08d792e948d9338d13292a746fa36659545290214a59a6ebf31ccf35c679aedf48ce42748bac3258e9720df488e240942b0c75639cd742653946c899aedf48d14528c52dd1b37c99489b4639bea994628cbb31e724e4b9ae8a54e856dbe51aa7512728d9be91a2a14a2aa69cb0223aa2a448ed74a296641b0ae244d02b50cf11b496a2a293aa9cfe2628a9dd449152aa42e57e4e58e67a3e6b853cec48a7c6921ccf096538b7214b51ab5dbf15) (br 168 (k 7 16 0x50d378a8a5549235506fa66b590250cb4a9568a94deeb6d26e89d849a834ce2b7224c75863a6bc9445d3319e8ade6269dab644d1d35e9e2b71d14313b0852d9e53e2aada7f13aa8d7555795866e4fd5531487de52d09d67ab6598899fc7425a711448b34c85644912754a9f96667b5e4b39) (br 172 (k 7 14 0x89a3a958854cc9d928df2cd2586ce42767292adab55754518b1515248845626529af552e48aec454c3672a121a19f134dc8aa5755059a44e250c3673810b5455ae5ca8a1725dd536bc94a1226a2c3673711372266bb3c894fc5dace722ee9db36b2a3b390896ba3a20903755a9175968b61) (k 8 16 0x2dac50b39cadab2a5b0d1ae3ed549ca5ab921b692728aa5a089b147d2267391aa828cc79cd557228a44ce61ab6899d752992886973395541af292a4419298a8697391b4a445aa2a434ad07152b2abcc94bcac6b99c8314e22948948871bc97292a7f39040ce55562c5626179454e339a2dc428d5a1ae8ed54b98a92209d8a966a306b94b796f976c52b45d8b91bed79ba564d627551230d9c8272872459e9fa2b1354a846b9728ea2635d1d44d6a2a6288da44966678a7a571b4dd17494a1ca8b333f02d71176b99f450b36ba5e6794663ae4598489425cb3e86ada4b1d19e56e6a4d9359fc4e7361)))))))
(br 136 (br 107 (k 6 12 0x1776248bd4c94a329f27236d6cd2b1aada2436cc56933c9489137d12b4a625897267cb40992c66e92b7c8ba4abbad99f2113d565316f9165d89f235294897315) (br 137 (k 7 17 0xcf19e5556c0c3855f5221bdc2b3a9eafa912ace5b137aad99e2947b56ccf9ce642a4cf44a32ad899a2e98952a516e7b16e2be628933d5b9ce34c2b1ab69175493922ea967913a51855c4815f6722b751549b44bca9204b12e59e6346d5e663810b926ca58ba6e272a3d6d3133d6e4c4cf2358e9d18531d52ad99e33d3156e72272a936dd45497245d9e4f54b988b1c5eb72d) (k 8 16 0x13f1751d37122309025089d4cb1c45d2292932b712292a72df054b4c6758f1a13748ce4732a869aa4da3e939ba86122e63a6ea94a4892849bb46418a933ec6918a8b715b9ca3244a4a914e8a913754a729196cc42ec92b4d3e25b312958e2449d28d6e9b1196fa4a122df5e53349662ac84922a5f95667aa42a68e9ba269e15296cc4cf58abc4b58e43c8bb1caf34e2a31e4243c41942469a71749411b15484a56396e9922d3a1571722e52a4ac713ecf2bd52b9))) (br 140 (k 8 19 0x519971722c8985b93f3f6bb7c2b6529673914a59859ce4b750e6212ef423b515867e5454a59e944e537989678d1be6ba4b694883dab2b4966529ae91286ba1139f93950cb7989669135cc0a6235cb7a8a94529af5d4e8556629135e4226c6f98f138aa64578994e4a14853a8aae44ca361134895e5c9aecf4c457a24b315e559c9695764a08b2849f6f94665ce4da0cbb2a6b3190ac433d158991b4948ac4d4a5797217e4cce4cb1396c46d488ba57b7e62a9) (br 144 (k 7 14 0x8998a4422522368f21ed8e67b5c51a6c1e6629491247abc27c4f926274795bcc51533d8e4bd1f1fd0f07b9895648a7c27d06459224e8f3152cd462629298e5f2cc4de4ab757ae4bb0c74a4894d894912918e9726b89b4748ab5d761311e48344a2ad76fa84312ad26469a1b394944d55909c934f8998fb394958e9b9893118e8f33d155791722ac743ccf2bd72a9) (k 8 14 0xcb3c8c3390912be725513214912b4e341be9135c9b24a95abe726d5d42be7235caf3c9124e48948cb43eb1a968994893657aa432cb718e69a662a25e4fadc3c8c2509fd0f0911e4f65299e1f53316e2ac718e67996d31665babe7249425a9f244a15191565c5c92c7c49931244a14f8ff0f33caf54ae46b8994cc9baa32519e599135d488adc4c9b35c4595a99a465a2c481284999331515e69a444588b48a672d5c8999b4554549899e96a2b13132409225d51598a944de4a9998e9b0df45662af052a631342dbe99a4b3b2e55329)))))
(br 92
(br 100
(br 90 (br 101 (k 5 10 0x554b49d22c22caf1712a3f839a26771133e8628da5a84a052e25c9d29516cf) (br 76 (k 6 12 0x2462e8da5ca512e4485da5c89456422881ee4a9784321989229d09d2728da5cb32248fda52fb08244d331c9d9ca2b491666250d3190c7413a69cc58e31d2e2629f07b22d3e85a5daead) (k 8 20 0x4843890290d7463921255af2d2631d12e4859e6b89d09ba5e5dce53b21085d6c7d90974aedc4311444e89a4b8fa910ba8163456ec2b8cb4b094390c74f607d136e27b0f72d474e31b1259ca5ab686393f49a284e912d09846b88ba3b432289d5e66a4ace6c24d549254b6a8b7194826a5d3f33d351d5158486bcfc4ab3c4a5ae894550940840ac289ce70226a69b5c49b3c539268925247e169a93697069d0edb159082c8d2188a27b2f36b0db4fdae27ccfa3a6e33c7534e2e27e1f4326a698cf45d0fa1d5c10f3dad70b55c87d0cd3a4887a9cd731c9f40a433914e69a3e6798f2f98ab4a7a262ae56a4a9f46e2e45e5e4c471254814844b4aa978790b2cc93167175394313ea7a7f3b5ac56ac240d7c3153f4715c9a8951d48962a32db2728dc5daea3))) (br 93 (k 7 14 0x32d5725aafc944e8fa96c6c4e87f21e7227499928998d89f266220d28e9fd1f42862a324da7d9717055c5d8a3f9372f1362629d4b465a2251a26c51fc9b4fc3c27d3a4dd1747cc6968993f8872646327d368cb1c8ba7e8f89d5752d889964b51d19ccb3fada518309f432cc651a766a0a34f90e9d47632bf04fcc68c9a69d4c946a7) (br 105 (k 8 16 0x24a84a1414c8b4294f2d16e659321aead96667d8445ac496cc50b1d1622c5224c8b71e48ca14cb2652a7d0b1aeb1ab6a128a884c44cb96a3aa519667a1e6bb1425e8fc948aa631729d6e4587d22d1924b31117111394b459b0a326142852c5c7b4fd2f47d0f22d3265a7433d3f4b8be338fe1124993acf17c7f4fd4e45d6e2dc936b8d78f8a7a3e9729c9b638c7136851e50214c45424994a89d0f6a3b5c2ac374862e6ba5d16ad) (br 78 (k 8 17 0x9f22d812541e4834f922467420f241a7c59254a36102894290b147f465ae5389bc24a75ba5e8f9ec99a2e5fa1e629ae4667e8909910e8b29c6227c8b4888b514451642dcb309099584ada2cd4a219d4fe723cdc465a6749272a4dd53513e459232114e45cb51235ca74bd1f2dcf73109b42eaa62a3215a9c9466213684ce4994889f2dcbf43e221ed431522e8fa12494594d5196b96218a8cc5e225fa944dd193ea9eb39ae8791916f350b29aa4361144b12843d96f1116e5087d14533854ba5e17592cd443e730b4648fadc3dcbe6222250d7c97add0b4662a22256cd48badc53c2d1967851ac42cc454ac7) (br 81 (k 8 16 0x4bc243ca7e84a1427d5b84b14a524a4562e308b38491622b174950922d2a2631706ab49118a961c2a630922a612691710a98c24612e842c5d2516e63c248b184ea10938dc445a1292c4442e92b8937315289514a8aa123db5c6bc3c8ba1230a5c30a12b70790a62e35d1f848c24d6294f2d0b11e61243d2f47c5249a1ea42b74888cc5c99425212628c9342fe8663890c256e65db490a635521325428b094290a62852e89142498a428532850d3984a66929169110a8a922a128a8aa57214a8594c49552c744fac24a902888204c3090b26d89f25ca73f9e44ba168610a71212588c484a424910f4f94e639e66a2131747c8490abf1094fa5cc729e16212c70f66da9d36ad) (k 7 12 0x4249919e8522e92a1253cb48d9314264b1d16e3c93216667a4c9507b5ba5ca111d9094299429f48d93288a94588b745c5b9024192a53102294974da6aa72427d3ca2a12e6794b0916184d1467c85153084d85222c5c6125b251f50aad))))))
(br 91 (k 8 15 0x8933c2a92d51c5441abe678aa2d91533ca5508a13f8c24fc294fa9e8ba8e8c283285470903fa251517ca53b8b25992a26267c2492cb497ce58e79065134792f89e45d3e2229ca5f3123696a131523e3facc5892a50b3d8e9127e3f9212ce3e2121cd22309ed3e23685abe1eeae8ba7c7f33c0fa8bcf5474cd374c6128aa5b1f63a5c145229889990a22294f20a53cc7cb625e4a9ec7f5091d1fc89a2ecf2628ac7d2f0fe46a7d8e9d272908a1a72979866633cd74fca61121ada53726f152733126258531b4d1c8da6e9ccfc8da5685b5c8fb3cc784855cfc9ba7e97cc42169141956cf1339ba5e4aaf) (br 103 (k 7 13 0x27c97075488a23088cd85020814bce5094654225a4891a8ea5e42b513a90aa44b926d30a9126121e9228a92149431cf70922d3a0f515b68712748493b7515269c54fa0fa4eaa492b1e5b1110f4743d102834b816cb4389024cc7f43e227d09722612909755225ca527d3a13e9ca3a20506b3abe4761e974bc99a3aafab2849dc90a528ca229cd1d5ecb) (k 8 17 0x11b4c49b91b2532c5199688c3c285212733113a488fa891443493f1522a9cd5d46485312649d24c4caee4a0a19fa8c9d2ec51c563688b5cb593128c9992aae266989ee72426228d84f946cb23f1b4462ac71028884762e6d926c7a787b264a336cfe9f91197892a5e8db1e3e28d29265111fe1e10f45d528490f47d3a2048d63b2c4b866419424c511639ec4e9091549ca5e6598892a7297cc50f4189ec249d43c9731e22a34f84553598a8c99445aea523e54d1732c65c7d2f63a1e276a36b818612a3044a8c99446129722c25d463da453eb10772a425a4a8ba2a9f5181751512d3ea39c8518fe4ba7d9615259a7e222a4b52ce5e25ab534c8a9132c52ea308ea5d6a994461eab09f44a7e4b9150b54ba6e8aa12cb147252629fa2b2f44556af))))
(br 90
(br 100
(br 132
(k 8 17 0x1211b51d0dadc545204911749dd869a1712ca6a4d16e26cb4b16464a8e9c4678770d45f25ccf27e4b99f255b8b1685214659124385103795849d47636659f422a51adc9f8f98e36cb7286a5a5299c7c2c69b3756c35d1fb091f58cfcb392a540a1965652c535268db4d2860852c9364a65cb4e22de63a3eb499eb722e5ba6e8fb2cfb311ae122b0cfd694c498c556e6784c65ab72751d9c8d733c9d12d2767e9899eb74764a2451d2763609d3e8e6cf65932c50c5134da2f2a1d35292c92a4a54d24a2de8665a9b3512938914258be3e94d209b467882a6aa66233d4727d0b196a1d4ca1a9a27c7b22d79455299888bb5ccf47ccb2dd8a1653526a96da54d929c454ccf0754d09a6d38d86e2494c519e4f98e62925535af3160462216a9cc5255844e8ea7d2c28a9a5026d44c69aa2ac29d1ae5b99e18b14a3a3e67ca642ad)
(br 82
(k 8 18 0x23a7d07d9a91254ce4519970d10d9c912b6a8b7111d4b50d21b7138886916b1185134914686ada23e67c6c44a8ccb58c65810a21963489b6992863da532a6a721086a588b69a6df32cb12084d4e5450df32eda6d062c28a4b024d2c95236cb45a5591d57924b296f996514794cc3494a1a2e8da4e62b1d38a324b50d23a4e9e48687a8eda48683b394484b93a2a44ea9b354d92d1e4d30849d41912df09d538716792ecb3ecc407153b7c9986a3213a86b7d1291)
(br 107
(br 152 (k 8 14 0x43451d3785a2e27c8145d8a4d89f45d3f53d0f14e59b3e86ad087ab6875715345ccf56a874d0abb3d5351d3b27ca3c5e86162c526d199ca8c45e7e9b8b799f0d1749d13e3fade8f99eadab917276b5a2f3f33e7233e9ab713f4dcf62d93616e53936449ec6f9d84d83eb728e8ea994723a8ca4220ced3e16d244d3476d2a9d1d0f47e1627cc728c9b8bb7c4d585475494376228c773c9355c481525bd26ac2db50d476d2102ad6751d4367209a2995a59524a4b150d96828cf2ad29a594364325) (br 144 (k 7 17 0x1f486e556d09f36d2e214ad2dd9e225668a8a32648537d6d2b49b971374f8fe878b722c9b4485a6169d9b6adc6c56aa68b4b52e54d172de9a46c31636ad2dd9e43c4da248daa69d9b6972364f95a5bb3f2e8a98c4e4854491d37c696155a256da3e8b722c9b454cf6285bd6cdf33cb3868592ce4a7914d5b9324e55a4650d6fe048d87d175be4ca728695b29) (br 140 (k 7 11 0x4e43aa72515595b51d16ecf30d842751dcc8623147d224cf30a728aa041ec9b4e4cf4556e4c96127e81455bf8113f2b34d2cd5333ebaa289d8a8df4e499c0a444d89b4e9224289f45d4628d1227d2e28d9eb1) (br 148 (k 6 14 0x9508358912489164b9362c4b72249b245be51932c508ecfc33cfaacd5d6e4c89f42dbf0d2e25883da16df11b3d99eb73ea3b2505b4b56554d1d0b6c21f502ad) (k 8 20 0x12b45d5723a3ea2f390ad3150d5b4c0ada25aad0d50da29c69292dc45367286adac6a8a13b495b62a1f6d218a448fa86adc86b7c85b886fd247d43499c0a4411d44adca2a3a7b14e721aaea2448da6a974284e63aa6a5ac0a544d3894612ab720ca4b7c892449b25ca36294337d1d536da2444ec7425e3b399289f93f55d6f394944da8e1ab10855892d275124b45d3892d4d58a604a2a3a612055a4b61a4764a60c0c586d1d655252b53d37caa8b1b43c9a9a7134b43e95ba1a271d45c3ea5a8ba3a9ac967361115a492d23ab2ce6c24356149496b4a8aa8b49b89611be4d6ae86d270359)))))
(br 137 (k 8 17 0xcb3e92b392b56d25e3da3b494649691b4b66a6987d43443502d313f51d534bd2986a4b359c85ba6a94c344356f67a491d23b454e63361152314a74f92b16c629a6b0a9b3b32c8b978b7315198e844cbcdf43c97a7ecf3d8b7116d346422ce38512f5bc34c08f297aa64bd3fb4cd44b4f64fa5e4190a45882a93ecc48ea4a614a92d33598865d145b99651ce61a43420c45c2a1a9acc6c24e58d4750d4b5459490d32d2521a892545ba6ec5a485169a8eada7d8cac486a4aa49525256232c711543eaa465b4e624dc9896317629370fb1731e32691799a85d98565a495b94a322928698a7b22529465621967754ca398e8fa1fa52922b56d2284bab47d2c55231e1b5713ebb98a6c12a40b147d47ca490254cc44a53197a3f0d5b83ea9a98ab638a1b3911b868faa6da5156f8892547d4284eb153291) (br 142 (br 72 (k 7 15 0xcf31cd307d20d5b3da624ba2a449172933131d0d19e8acbc92a3298c7f16035a1a547d465254344da331f31c7229a98a2b2f22a8ca631f29adca198a4fd2992a1b1b1124ba2a4c490b3c314612c67e43636972363c8fa4ea2515c58830a6c529cae9c486a4289d29492732543581585194a52131c72df21a2ec6f84a3d2758a99) (k 8 17 0x9da8622f259cd8411767a7e44903259c8da86ac4389029289f99edfc0c6453e1a62a5721096a7845d6ea732e426e58186cc4c58b74bab618e9a3d9665d85b8f28934a7b2d329465624bc6fb14ad12e59c36421624495a62ce4316731518b8124a97da46fa1e63c3460672b49696061a2cf0425c9f31f16224b1d2c84bb98a6c3154324b39b09258c9694366213b314352b9086295a31e1b210b3c5a32711639cb02b4a1a2748990977314d97c1c6c25898a928c513a58c366234c86c2e42262df8c8b10f2868b3310b122663212ed366924a56a5686ab2c0887c34c54ae4232cb716d2b43495c86622c531215258c886a32b12524bcb32530f86c84b48ee5198bbc9691dca390cc53673)) (k 8 19 0x13a4bb144ea243e87d1911cd0d3ba758a2a50d1c54e1f43ba750d44adc968ba3ea144ea64a4a5216697af3254dc92ca6c286848d349d436324370216ec552497967254650d9083ea5a4eb7c44cbd17588df50d394bccb2dc6fa5ea7a1f0d11547d75caab49d5345b5be6596e22e87ce4a9a7f2550e5a23e8bda46fa2e63d4d9528d5a37cb71dca32c4914e894b7d2f53d0f8686f95a5b94781a6dc4165356f8976596d5b8df25cb731e1a2e92f45d0d43d1f2871504445c848a8967128d5a18f532dc5b9dca32c4914e83baa651e069ba514697a3e17c87a5e55a9c55a5dbe29d3e15c8ba3e7723e9f5b82fa2adf4bd8f8b28a90b0ab89524551754c3512c8aa2eb68439528d5a4fd875d4d322f1a0ee4bb7cb731e1a54ca34e886aa651e069b5722e639325b842adc994faee629b))))))
(br 132 (br 85 (k 5 8 0x4c471264b1132909629f24a90962cf2bc2b64238932b7) (br 109 (k 7 13 0x142d747c9f1363e93a8e89e93b5750adc0de4fb5c731a5433903ab5c6950a431b494a9090a768cd8636094a56c2b7a184689f3aadce22745248ab79ca444fd5b45522989424853a31b312452146a64cb) (k 8 19 0x27d3b13e45d1f4fcf71b0978b95e6ba8c4e5434c67a51a4a2691a9932ca1a66234a39baaea398e1b5711491d4510c4893b93d3193d1c49e944354aa441dd854892a996041cc9b3da162173d1dd3e8ea848d86bcf52dc49495ad3b929324b53d47672b19f91f0b18fa44bf0b14863e9915952e3e9d89155d61a3a24236a19c44fc95625693216445163850a21aa16228e29516b9295b7148889b0cfed24d4c4929baac265a4b6d174489f49d2d246ab4a3cb57d296cca6b3d9885104faef612891a9116126b39aca521c4bbd84a2a10629a92a998aadc388c493e692bd4258893488b11aea122ea3ce56e4e448a9234a84512528fa6a71095cd549474e2ba9359cac45789cd258548913612569ac863648422d464fac45694931d6e2dcb290a4447946484911a55aa992854942972dc7745d96cf))) (br 84 (k 6 8 0x494df2b49936c6392e1be9f25d6225d569b0cf07d4b52265ac6634f0a16795628ea6da54914798ce562244589f63313) (br 88 (br 140 (k 7 13 0x26a4486a7a691f433cfa48c953706b95e44d34fa4e521225233b1069b99731091a68988fa9ee1549675359c94dcc9314f43d2371a11a9124aca9959c9f6bb13099a6ac265867cfe4a2e33f56d3122e9733e72125c8b633f25ca39395bb3ebb1d) (br 144 (k 7 14 0x3da7c9714d4492e67abc448792254d0f52d2a92d488893eb5c35e8e87a2e4ba9ab4891678cf4be571d11286922268fa46892a24916665a8ea9a4b51db48714b525474b5d36921b47d536725348d4353331) (k 8 16 0x8916d476d2d72ba5763ac4932912ba8ea6c679618eabc67ab7131254351db0ced990b728dae2b71d24ad744cf651d130af92b5d9e37c994be0444d1d38cb4132691545a4f6679127d6b8cf57dd44490d1aeb2a347d5f6524c88fa2692db57d24a449f53d1c14ed4b92c76d235d714349121b79664b0a8692da46996cc46c5618e8aa56e5a156ea45c6bc357d15e6bd34a1869a6a4b2d2444752d55e4a4cda6634927a86a5a606265752d9d889da4cf2263a5ecaf4744b8da40b5c369269b1be910af35cda3e9e416e499b70a8686444f0ab89022cb495c4918e91347481a68b78692b55d0d3687a3ea24499491b4816f8c7659a422c7986a7a8ea666339))) (k 7 15 0x89455ae579174363a0ea776545d14662b7204930b257a7c98a3a991311753d5750d09fa42916bc6d3292a3a28546658acb5c6ba6e65cc5132bc86a451d13122536898896b898a463a995bc6446dae4885b45ac08aa20b5c8ccc4958b757c745b9be1455a9190b3cab)))))
(br 100
(br 107
(br 111
(br 86 (k 8 19 0x22cd321498912529fc4ee6244a2b2109b57e2e85b1c2c4814b4f2a2849084a16156d1e62a2c612149a2d44794b50942939217570be4494a509fc58d144d94ac7259152748495731d3a42cc425ac426d0a4ea843f9509f26d0a3c93a6392e0852647d1fcc6398d69f31cb713a9314a9b2585b97e4da128531c971adfc212a290a636ac9f24d2e0d2a8a43432b68d9265ba7619cdd1f8a89f24c331a451d3f712c445a6a2cd448aca54a4a55747494d167e6112624e7644c8a90a90cec86d1d3e26289a4a9f0cc90abf1d2c62e0e68527c9b1fd6f6904863a4a97e3f94e9321c388fe699211fcd3a5925487169f458a71264b27425b4e76292b694f310a73187d294a7458977714e4f8975b859214b46927545214a890aa542443a5d375304eced26a387f2c44da1e2e1fc871cc6b0c51fc9652a2d3ea3) (br 83 (k 4 6 0x13e859152454ac71463f922b70f628d6e9d) (br 95 (k 7 12 0x1a51510a4ac2c87216968fa42d3a931cc50d1f53c63858852449d25c879da36a50911dcb6258e635a362261613b3b3064893b0b46d2eb11659d8d64586618b3b22e3a0a68b12ea62ba8c0962dc746312644ac6768da16b7) (br 82 (k 6 13 0x1c47d12289254a1098c453e8687b9c84b4dab13c8a1aeaa226ca35dd1d12d9ba8698a7c22ca34fa3b1742e2a435514884d94628cc46113e914eb144a942c7) (k 8 18 0x7d1214fa2424285a4a54a11e43ea444fa7e98a7427d12509494952a3a8954ea5c488514ea6c135251750d48886c44fe455094c4b4a42849b44850936d74368f490a625d24298c742869226ca198cb5254283da16a124493264b1254ea10a399ed3f17c893e84ed1f3d8e61ed36770ee1f4893692ca4ab6929853ab72322c942448e24d94d4b51d4545f2241ec893ba744e9127525a8483da850d2253a6d0ee9f5b89d9ed4b22a5b26d2aa30fa12f3542d2ac711d1f61225a24e129736836a5cf20db4d0f6448ce225367d489470fc774ed171229f518969b450c55092ba8d82da6836cfc88d345117c893ea1a910f62593e4b5424c9fc204773d91b4fa3a85a756ec5)))))
(br 99 (k 8 15 0x3e92a50a94b308598a42848a75ac9da6e95d3d090bfc2cdb9ba27179c8a74250babab44649b9ca8c47485c255a12eb12b50a2c4adb4909a689caea51ad290a5a84ab45697e8598885264a725aad529374ed171472d48491425672526e599b65f90b4fa3e2cca7a3890aa33b5acdba7955484a6d25258bc6c3f9362a2914b5155285d12a4c9b52d4295114e8ba4b2d4843490f1511b4fa2f0922a6125689a6292a155b11) (br 78 (k 8 17 0x9092c264f635d4c6113e40a4230a2c486a630a5c9b11b44e2e4c5324c64ab712545d3e459314b936c512553cf64c43eab4da4952eb113242a9430932a990ea701fd19348428ea2d0967a7608a8ea4e2e276c54951b11623d0c9da4a8dc653e4944ca1292c740f25f1fc732583617c951fe369f06067ea6a5461849ed6e4949922c2658a1c9366109f1ec9962a454a19e2d8be7b5383da2c84862224cf4091722d427f26d5a285092b562a3) (br 75 (k 6 13 0xa3a7614c929ed3b4ad3e4e616ad0ad2c4b34f91f8590f1b0242ad84aba5994a9f29e8f1110a628c530a42294954889f33ca633c10a369ed1b56a7c0f6ad2453ec5254db848b34c94ea3) (br 72 (k 7 13 0x27c6a3badd5307b4f9264c93627c8759a14a5132c50da5390929d175ba1a4d816cb44ca2eb72c46796e588f44b55d53c8a424a616309309166d1170d6289b212309328badc5b93ebf2c50a11622cda86932c522e92c654aa3) (br 69 (k 7 20 0x50c534f8f61feeeb5a8e27e2e49616ad26cb30a9a8629a7d0b24d5aa71158888498b1d594a51ec3091729a98a2a3d86f0952c448d61f38a7c4f2a68e8f66721c425254f89346cada7e2e7f26d5a1fd4e214cf127171123490a4088491236aa6429c55a9f5f8cf2b42bc5d66a3) (br 66 (k 7 15 0x8dc5d3ea7a242c64a9514742e123ea2e27e4a4956e27c7d2dd12424b74aab44fc7d464daa29123f9092c4814aacc92846e2e92a7c7b5692549a943e94a990fa8b96652a6c5884f936ad2944fafc4fadc35ac49c91d174aa90c645893e298b88da4a711fc8ba37192984dab525464c20b73da3aa9a84bf1424c4b347632b110e46d3e3d936ad848a6a3ab72944fafd32a3) (k 8 18 0x992128a90936adc5ba9cb11154fcc22042f8fe85c247d45c5b57f44e12b72cc42d263fa9c5b9663fa243fa544c612993692526489115224c6399253da7c42c6d449024c93ea71668a925424f69b3cab44d9324a884a2e92ab4994fb14136ad264953c898ab5118aa943c932454b31e612424da27e67add4e1b57e2fc20d1d84936b11e4308f2890b784a55252658a14f150a73f9852506d4092a33cff0909ca9a8ba3e7f29a8aaab4384867c264b5f242929110c53149467a2e7f07b4f9026184cd449a4a13e931d47b848f2c526d5a1398b8c2790c20d69f88a63152654aa3))))))))
(br 132
(br 86
(br 99 (k 7 16 0x16eb0a174709f21d532427bc69460d23daa67f3796e8585ba2e85acd4db0cdc95a66a6937b0c7c8ba8e678a147c6b26d3e22aa658c4c4d95b9ba168fa576d0dea999ead84b1bd532c4d39d8519a73b4f8f69587b27d3627c9b5b8df85cc44c53ba78a5217311f452a625896e85aa7792ce6e2dd1b5accf42e3f25) (br 105 (k 7 14 0x58cd52114aa7196197536ada3a78536a74f538feb7cc498c4c4f926a6ab652a2a22a5b4cb8bd4ca9eac51e2e9dda455d3b8b92e6225c8593ea792a26df22ea3adc42d2ea39571fd438b89745d476f8935bc7c8b96e5392b4951f08d13226929cd2e0da9729d4acf) (br 111 (k 8 20 0x11d5b5612eeb4894db52547c46197292869dc954d4dd1345d1fab95121c62ac472136ab24d4e9728a51925348a93e83994f294e52d4dd1b5554f4751347c6936cfca9b56117d7b2ea7a7ed25194e286711fcb72a454a7cab8833149d2c4722794e69129388fe6296e859cc4a4c5a98b71a4b1316d27d36cc45594e51855a7633a6ea394f310c64a8da41a5d3f0c63895262ddcd215665d4c34ddcb722896a3f3f53d5b49428eda53cc61650d254fe3a5f2daa996d54686898629a51d8f88110ea9a86aa2a62aeee9d9a4b7117438e64da7ca99470b98c5428f174fe624393f2dd170be43d4e262a4b717c878fb3c28c85184b12866a1fc761314fa3a7f28c9e285161c531284b20e23f91762a173110b50ae230a3b553692aa5) (k 8 17 0x45c08d131cc5f21635a362face2e18b1709d4a1fcb14d4a943a8c4ed174fa160c2a510a5f1cd5711c6751afc3e839a4c831fc851f4ceb383145f29662a347e2e0ff514d489a6292a3ea943b3c1268593ea92962e12646d0ea967a9c4992a4c411c553e43adc21d462a4a55397e8b0fe239318586d6794e5f87144e3e628398e23f98b1729cbf2f8379b4592554a07f8b99e9f1b50e0df174d8cf2fc458613ea7d1f0fa4c52528a998da7d67a3e7b11367d4c5f12b4b53189a4a4c5138ba7e18e6e8f89f0e57e69092b3c3f47ca33daa64fa1c9b54a5c21cb754c53a26cf4466233d422876a5357f50d1b4475227c7bce8b751c98b3f2248531c29736348ba3f31bc8cf26cbf6293110b2de631f4dd3f928cf29c8717cc526d469d))))
(br 98 (br 111 (k 8 15 0xa1484b68f24a89158afa2457e16e912f9524a51f5293158515349b455c7f1b5525f96e5886d2fc4f9365faa52233c67ac4bf296ba26c4fd3e1fc8b67aa4bf2629f99eb1b69f452ac2098cdd3e8ba94cf2fcb73f8b896298a949ba8e7326d4622292ac4c0a224ee62a3a96d24c4cf90cb44962214662488859f4a125498a6d6e59448c2d7e262889427f54a745296eb48c22324aadc9f29522c08b7b084ac947158a431d) (k 8 15 0x45d1132c3da2a9889f9f49b9ba2eb7167b2a3abf0be25a9eb0aae899968d85893196a3a444774ea949693a911b69b8b86d20c952cca893a30a6288a949ba2e4e51b3688b0be529dd3a47d218ea449b8aeb58de735f89f1dc9526ea3a2e8f9b4968b45dc5f8fa8e8ba431d0ee3da7459a6c47522508a12645d2766ea39cd6e1218ea449d122a111b8ba8e4ba959ea30a392a362da7d2752d8b88ba3ecb13188b1a9c9c5252224ec6ca3678968baa346c9d0fa995faa465a36a391b22acb8b9112959ed3)) (br 74 (br 146 (k 6 9 0x1552fcb30d34f94a5998f1f1554ee6e4452e4b6d259adc3e93a8e93ba691d4b535b4ab62c5114b54adf2eeb1936163432c3552cd7e2de3e15155962b0d4cb74edbf3f) (k 8 18 0x5749d4745bd355b4fc5b9be7b176b323ec096588ac2909374d5454452117754e6e88c55294ac8aa4294c7eba625612533922e8fa429dc693f142659bec491737e226d10a889f6da2853313669c5469c7c57ca96a59d6166e9dada5e5399aad2a1c448dd8521a68df5458153454686a698f3358428b515862eafa8f3b4852923ea398f2b8ed544749d5f94e26e59a8c5349f5193b1728ec79c8a327428e7e3692e8a915509661aa444ba7e5986a3b9f4875b826d475d11f485474d8d8b745d961cc9b162b0a424b9dc5f16e558ee7b56cbf8da2c68a585222c491e0b573f4542ac8dac69a174733e89fac4ab8e8d4574da4e89dcfe3aa30b1ae8b18ee55bf19)) (br 78 (k 8 18 0x90aa49b4d543257391248521626aa1d36a6992dc19f7b549579aa87110ba2a5112dd43a694d9c87d196a21145394637c6d5b9767b151455214c4ba4c67242c2c8ba3e5d8539b51533d463d9a4a6c76aa534a69314ad179cd570a4446fa3e7b54d1d0b7444fa329174ad1fc2cc6f2a11765ba2213133c9785a3abf18c9b2dcc72ed4361161267511bf3148461aa8cb26c911cc29e1634aa68ed559d5086907b37cd2a12943a214520a16f96e4cd54822ec43adc1266d25cd2429224396e28c85588c62dd8e5da849a32c54b7ca7132c733cca31c678fdb12bf9d0ac5326267adc31c916f9ec6f9776116e492146f8df298ce534975856e2490a216fe67c6c258eea9a64fb1905b9365fc7ccf0a748b7c5897e4c96ec723e9faecfa14a98b7cbf14a98c7d3f27e8fb3ccb25) (br 62 (br 66 (k 7 20 0x58aead8aa2b2cc459242a8ea492e441c5639d13158a532d19e8b9316589f5bdb433cb7658cf2de4b79122a6d549484aa116eceacab6c644d9326585f33d525f931529310cf42cab98b2d6216d5366a54a4331039adcdacca425fd85421625fd34a8cfc5f4c632df25c1ec5f25d6e27d1f5acdb2ad7e4c5198baec988368b254cc63e67a4ad3) (k 5 10 0x1112c41ea22a94b49ca9a9287b42d3288a5b315546f976a113319)) (k 8 14 0x9fadccf2acbf0dadf17ebb0bf2ec9ace8cb142dfb686d3286fdb44d194ba1653512250974264cb604ca47c9a0e34d2c9426d5293f2ecd337c65a963b1906f86fdb5226d508a12c91f50d195285f9565994a5d98ea1ae8aed45810814850a63a863b5506fa2291388549cd420a5368ea1e8ba71272889be65242268da4d54aa1a696d2da9084a58a859d1424d1640e2b1c294326a965b310712fe9a0ba549c43d528a92965a19e5d0610f66aae8baa50ba75328711641c491aea963b25))))))
(br 137
(br 138
(k 7 15 0xc4aa355069474a562de43c95a2b53a628ad06fc7c6b569c43494ac5b884d94a7b114690da56a5a9f13652d4d1d5091d29f2d5b6a22dc9929ab68473146b47e3adf48d2437e3a1be99b165a2a355152c51be51952a156ca4474ad4c8ad2954e21e5baaf399981e4993893669ab452b14bf12f55e76ad90e56936b76fcc45f98e678a6adab72fdbf19)
(br 150
(k 8 20 0xa6a66b696b2c6d4a3b4d56d956156dd0d24534a5a9aadce5637915bbc93920443952ad2848fa1a50a74c527e9b23691a4e0492838c950d0d2b6a8a52ab421e9745d4ac0ada48b16937124a255250914aec4ad16ec5a4844ace8698b49b88a68a956d27036926a2c5a133d4d4fd6f21b5ba4d848698ab2a4a6251d2955b4fd53a4d64c2ab6b0a4a2f699e4c8f8a5bc98b851258f92f586cebc98b6915387a9e8bd6e92a6d449caf24e56eb58259a717a694d999530c7a9a971f2caa5aa73f27f0f9285ad3b1b47e39a1f6d2767b29cd36fcc452d3b5bacec393530edf29d67a798e4c41569fcdb7f3b53d890a9988251658b538b848b1454b3a48ac34d29b319b8b1abea554d452725868acf97c44a889154692296df29d9e5b5615e50db4859cb76fd7eb729)
(br 156 (br 84 (k 8 17 0x5ec41ac51198aaa7d1be9f99f192849531433c3baa667d44275be67a1f7b1be9fc654f12f45e629ad54fa1d497a7542604a546450a23554a9a52324674a7d146b4dd46fa2e999b44cdbe5f99e87a758b4d10a4a8439369d508195836753a5290f33c769fcc49503b4e94a9fc64fa92eb462925254c52953a0c253d453f0e643a74db8d0fa28482a296b4cc69a745ed3ba110f8d165ca9464cd9ea9899a6d44116452671243ef6759884cea2b286d1a475c693b31c28696f443872d093a3acc5455369219e7d6288ba1f311f64aad133162a518b3197897ccd2537d9e4bd538789a93658e0e7e22240943353168f0d) (br 66 (k 6 10 0x1f54d08751adc529569b06b2953a3695a3ecd45fa7f1913f8c90f4d9255baec4f8ee43a1e678a5638cf4956ed3) (k 8 20 0x5b9a70d0df8687ac521a5084aa8cd30f6bb62c74705020b16f9765521ba55152a7d1a64758a8c8d331e1aa52325289dd5d3766d6b14b1733d2f1625f94a49999194d68a21ab729cbf09f2056ec529522878b113e4a90eb74d4c516e9b2954645c4cd6f2f18abf43d764645ba5ccf2958e2634512545d6e4ca445b43c5b94ac769a741f6324356e19e5f96f4d1f4bb628df2c45f99e9f8b12fdbf1918c2fcfa245424fd355ee1ab714a0fab72b4a56f976c54e9b42627d254c52253a368205a64d96f3114a4d9ac5bb14555259a9f55a292369033112a40b163a146639bf3519e6fa76d328e9fadc67b161a79))) (br 180 (k 8 15 0x62c44224c5a494a4a89536c74be9f54d21a3ea52988bca662227d196fa2cae3312c34967416f316fa52888d326d8e51ab4545b15ad61a4c754d42d144a98a18d4a53e4fd174bce7312db4518d0e4c598a9241151088ea5471a3098a6909498a9f21e624b8f69b568b5a5f314440864896285606623155522f3188db45155a88ab39d3e87d515515669a29291564928a9a8f654a55a4bccf51d8b312664a96e252a59799ea78c5a3c461aa9) (br 186 (k 7 14 0x9a8b22b4623cae33146426cb734d5a2ed245262226c9ab4d7b988aac45614c632143374cd250b614681d68a5b2d254be6ac292f50cc49aa9b112624c5455694b491ad33e631da8a741b58a42a8a314a1142a4d153a444a1315553e9312a6a1ce8949f43e8daa50fa36b16da4c4126408fa5090ecf24a08e5663510cf9892fa2ca55a25f115661aa9) (br 192 (k 7 13 0x14d0dac51d44aae240a627d4342e9324fc56b4e6218a2dcfb4d1745e4fa9913299ab44755ab0d26a2ac9554c4bcac3518889ba8b11222d89743da651d676329d1112653a4c53f56a9a0df4be62a4aaaad2236d04e9f4ad98d36a2a9) (br 84 (k 8 16 0xc1a166325465b144410a7d98a325092a0fb314458b4d11198a7e4c51128495a6d1445cdf294e2232aaa2294a14fa509194a52a629b42f2589f662b8ab288aaaa492f535424a8cf0fa6294331446a29d27ea689fa676527e9d98897cc54512f98db44c50ab693b2509b98a8bbd28b1109b266634d0a1989f6a212f98a146d26745948b6d448115b45e8b110cfa2ca732ad1655b6620994e94731bc898cbe22acc3422e6f9c4a1314da3a94a4a8496635128b114e84e8eb3128a0db8929a9fa4aaba5e459ccab90250a6e63510732849b98a8b29569315661b8d) (k 8 17 0x67c445d889464a142902529254a5194a8db1d1258ca634d37ad2867c451d4a52a496e2408da7d12aa6894a563a868fa14b192a3311a613336d4662ad8df9fdb43e9759d6342d66fcd6322a33516571176634d14909ba999f316f8a4c5cdf53da626d46ad16ba4ac28cc750b451492563a1f431c4d916a3568ba8ea168a792c2aa93526b5b16e69cfe92bcab221a9fadcb88b2a4a1ad3179655915c4923ccd6625f488ac335255498c88dc65354c4466636119e4eeb71128a54ca39895b1f622ad49492993146a9b826d35ac9a0497ac687a8f359889bc652588d344fd25a486f90ab0a9bad24b4998c76a223aa4d857123abe93719733496335156449561a69494befa5250da2c473236248cc445d2f92ac25e5251658510a4fe4b3526bb998d45592628d9594c5459b96146d879fa6a9993f92c671a9d))))))))
(br 142
(br 111 (br 82 (k 7 14 0x1494546298f3912da498a4893a928ad1f4c59cac4435238104ca548a8c2ad13b25a48bbd25251f67351139d2b02b49434e62a42a5a4e9152143a22aad47d2d1f4da2c8894952d27491c29796349d1b61b31) (br 72 (k 8 18 0x6146b586728913954513311129ca6240c9453912a2c3451692c4b02b093f496b2b494313fa4c7c6b14ea227f4353d254367223f498a955436429521a1fe32909394955124b314e9f4544449c56908967ad29fc969229b5134ca8cfe32113499889da53494c62a5847d4c51b90a144b8a4a3298b5acc9158513c3b89e3143521106519632b8f6950c21aa045194d6e0de4be2d3e24a310539ca54812924ac8562c5) (br 77 (k 6 10 0x2624ba5aad10295102a8962448b1205339f834c7b40ce434c7b40d46629d15a4ac842b489274c5a1840ab48927663150712269240a4a8c881988569133190871205314855685) (k 8 18 0x4c44e8f242a434f17998a3292cec204fe454e25b8b71022899e7f34d3a0813f8e25bab47d4950a204714546d2aa86c852a19e9d8ca1c19e519027f0f27110a67add5a24279214fa4b5194e43ea1b21454794a98a370953ca8a4c6422b62a3088ca7eb121a67a928acc53a6290450c2144938d44b756921214fa4c5151067d4e98a4b0bf2dcb14e816339546629d3e89d484791b48933d3f4552a62954544fe4c5513896e5448ca04614e92a0e25ba4aad28d0a1315692b211029fa629d214fa5f14e5f8a8abe67a744855a853f8e2254856984ecc48521a4ac84fa2629fa8a9d8c98a690ad2149d9889d86a4a8c90d1e45b8c258a741c4b756a3292a148ca550e73)))) (br 99 (k 6 12 0x54469936859421fcd386a33391199ca8c99a2e8fadcaf931a8829d4a4dab5a6265174cd6f2f1394868e4865e2de568bc6c19f5197a565249d98b1a94aea8cad243ca9abea7c5e7325) (br 93 (k 7 15 0xaf93b2514665a66496bec7ade8fc5cafb1eb7a3f470a346e2f3f0cb4962ea3cbc658be2589f28d364bca343c3c3f9365099621cf651895274cb19ca38ba9c97abe488429fe4a8d87f6594628d1f32e322449707d8ba646762afcb7abe2429cd34869b5314565e5bc9757d2fa39395251712f3e92a4b9f9252f93f27c8acbd362628acbd0e26498c5d332624ec963eb7) (k 8 18 0x14356a322149d2b64a4863626c732c4a565c5c5999655a1e8711756a4a8d931286ada8f0f65a9c4d853cc5258b90f43a8f2f07d1fd9697a1e92c7c4294e1f5254855acf1254a93a23f19484fa27490ab4e64bd4733d0eb70a7448b75089706f47c718b8ce4bafc59902a72ac2ce2e4594e92c649288a9bd4733d4e8badd2a12eb313e25b0b56d1b4eca18b8ce4bafc4bd4747d3247e4a8badd8a284951318ba66714b4a1c6c2dd1714ea28dc948b96ea3a3f19428b127e4c525978952763eb71fd0f16256a9d360995ba85254641b4cf47d6e55a7422e714f99e0da7153936ad438a189d9289d8c89798c5d2f10e45d252652f0f24a464a4cc62e46517a390ecf0488db516062e4b49d15a6d1650d98917494994bafd4aa3))))
(br 152
(br 72
(br 66 (k 7 14 0x16948433ad33f5444334c34d12509bd330a91b6a21346d4656328642a2d342db3f34c252c44c88392d45524bc6fa676d4459da28b149672092dadad2eea2a915345a684334d4d4e569b88b6d454d6aca918e5bd8cbb10e427d2668b8a91a68992829a249a50925444fb2d) (k 8 17 0x455511bf614445d9a637cb7616a237c8b34d5136d3428d7e13e90aa5be5bc3445d1f2fccf518f65bcb42231926c0ee339bc935f99ec551822642a8a5b2517f1708197a164fa9d6e4645f8da89284c5434a4ae286d148898a496e2eab82c2a1a40e3488a2ea2e04a4d44223495c5192073b156f8a71ac772fc3b8fe6f91510d6ec54ca745346da89a5444d2a4a40ae37d0f46f9766d9c8b790921b6a5a14ea8b7c7b2664c8c56952d5464a53921e0adccf0a736a5a86c453a7d1462eaa20da929bf515169a0999c8da8ab14894e836a4b396c49ce949d2738d6044cd161a22e3148337916a31ee5aa5))
(br 67
(k 7 12 0xc7242baa5adf0d229c5f4f8f6a91531504fb7d5a458fa2b932850a28a91237c9731cd23d89758a74a19a6a886d1a6b4dc5494e50a1f489464699368cce40c4b11f54992a33514e85934c9d1b50d9686f98ead15b2d1129d8a836a1a714641c4b16f929888714c9f552a5)
(br 62
(k 7 16 0x3bb7c973d966a91666987b2cd52ad1429aaa29c8bb9087b54a1431ea61ecee2de229d023ec52c5be5d98e6d96a1a27224b030d22292cb4595453a0b1b489ad8a52a8a726d4289d1e44ed4488aa3815a66a19e5f8da62b2c8349465906928f69d4a45f885a5c9f6f99e929c410411be89731d3a86a646384a94a140eecb4f8e23d8cb2cd9e26cbf6f98eb110d22e524e8bf58c4552a5)
(br 57 (k 7 15 0x13edf4950a4592e4ec7b24da6216df0fa2251863da41f22f1128d52ad16ec5044a8c775ba74a2b3a86836b7c4db1cd3968459a663ab45d125a48b22b4db2d292698db3942863a146f97e639466d1757d4b62a3149729d3a16d38a4a4e8cb1710a8b26552a5) (br 52 (k 7 15 0x12edf45431ea637cd325c4316c6a8894628ca91ea9c6f0ad225be4452e29cbb63a741e5be45a140c6a9275156fb146294611262b7c448df2c4ee4d98ea31494e512a2b2d3a0da4e8ba658f6c54644e994869c55227462ada54cb62a10d6fb14f22246d1c50a28cc70da868c7969e46f8df29cda5198f1506d6f92e0dadf4946f6993363a155aa5) (br 47 (k 8 16 0x2a4894546f92f1ed5324c5b548c737e2a5143ccb44b98e6fc5499caa225183d8fe2d926a94b4314f3214547a2a4a324ab4569be459124ca145198e5ba5e31ca32061637ca32b4b729c6f3da74baa8a43cc75161a368bb31c3c8b227ce26d9686998ead17436ce4388b236cb50a25cdf116a331c42dbe5198e37c7914e71b69b57d0c5a484fb144d368b256cb62a0ab315be5198f0b2164c905110bb3b99e53cbc5190a9f1ed3a0ca510ea328c437cca36904869646fa4a4c9c552a5) (br 42 (k 7 12 0x13ea9454289624b837994c53d9129d25a2e93a851be51a22548c52253a0b14646d316a29d0e2a913b45a6831ec6df28c69d3c9b1645e429628b2509b48ba4a34dbe458b2a99686797e63aa454d149d1be5f98e87cb61aa5) (br 37 (k 7 16 0xb713444cb42658e2151510c1ad3e85aa5be5bab44b53e5bb141ec896f87b63a74276df0bb2cd0a3c9524ec5c274f88b9166fa7cae37cbb15aa6a5b17275673783daec4f90a5892645b7cee15a969524ec5c77678bb1469d13a4faa57e1e4a94b50d2758ea5) (br 32 (k 7 12 0x976f98ead224bb0811ec5398e3f8f64bd4c4553e978f76956aa4750930f68a9ddbe5b92529e2245a74868da3146fa2ea7a766d96867ab4bb045ab4bf4b5be5d98e6d8a925136cb2653a18a4b4e2df26552a5) (br 27 (k 7 15 0x43d114344f8c73d92e59aa454cb46f98e204752855251c8431c9754c542a424cb713ca24b946ad6f8ba37e9a4c89f45a146f93e5bb14a2b3a868da37cc728669916639766d968d331cbb15a2e8df519e57d0db2d8a8a79360c6df22cc7568baa6d2456a9a592326d036b7cc74948b56a9b35428388db4d04a37c992c4daa2c341e46d62cb552a5) (k 8 18 0xad32c55b7c8b17e9918e31cd3968a331c794b57d8a8495a6459be63ab52d428a331d3a27c57099388b25f9069731d534f10b4965a4e93913fb693b15a48c6afa4ec566a8689731cdf54cec4f96e49459c5d110834f8831d58e29cf65992ea90ea4094213475314b115227da63d92e63d4d453c94721569552ee9a2a42cc7b3cab4a12265a4b46f932a95285191747cc725d52ad8a8444a3284a52a5be929172d15227d2f42c1fd3e49d4dbe8894645ab50a0eedf29c56b1cb70539ed6e6d91252a8c4edbe8ba1e22e5e58c453a9b)))))))))))
(br 82 (br 167 (k 6 14 0x1254ad0d9cad2969494368ab10df86aaa6295b810ada494986aab7110a48a842b52d2768a9ca4b512a35915aa491b86828d3e58aa71751d2f29c86a4ac737e7711) (br 172 (k 4 9 0x10d4e489315254648ca4b515c442922a1) (br 177 (k 6 9 0x97b1d3f038c451b2b62e9f24a56afca4896c45499b91192b7c8893a2da6d2748bcb692132c726e9cb7d5a4461a09988c5e3345) (br 182 (k 7 14 0x38d259142d14a94544fc8ad15be5da845250da2a5a911493156369145277154b6920ad6fd254d8fd452509ba4a96a7c978b94e4b5515f92d495496f869a6ead056aeb179b9beaed250da2c4443522ae996445528aa4b19) (k 8 19 0xb8a85695446259d2c52ab89174544dd0a34cda31cc28ad45910e643936b126e4398e36a855a284b1ae93b490ad57693111395894233d4db8ad219eb4cbd2d88c3446d62509174de224dd334a6a31914eaea4a18e86a653349463a9e5e14e99a7d0ba38a79f95513a56d24576373925ac88b19cc944e69a92932bec662e5455512d8895b3709d58942a8a234927296923256fcec4b49da48fa8883cd255a2f2ad4e5118684b58a569156152fa4a5337436764455d43633811254662e2928cc5d5d4966ea3a7e4fd2e2647b2b54e2a236a1a5511131d469d4fd7e524a8c45256f888d749d5341be959a663a1450c569288ab44e9395e56ba6911aec649c92f51e228cc368b77))))) (k 7 11 0xad1f434e9e9fa5c42a5a2ccfa6295a54a7c2c5128a92d435465693a4badc486b6ab8ad2752d8aa9a5742c53a56ce52d0c51ecf32192894aaa972ab5b534a894290c568625c9ccfc8927eaad341427b42d6e5593f549629d8cb7c8ca1ab489295a439428cb7c86d3d2e1332f17c7f5989d4b4ad4662ac7)))))))
(br 132
(br 88
(br 84
(k 7 16 0x3d8ea3cb7c67b2c349369915e710244ca94ce5896f9964a62292867c447122325b689f24488d1d71d68df445250cf88a4b6dc6867a8c4967a15e9f5b4e2df19f1132efa6d24a889bd1b455496f2a8865ce59d5d5250f699446fa51c23ec695c4525b69f48b99ea189f13ea3485be33d960d34fb7cbf2ac246da4c6eb1733e224de4b2d)
(br 105
(br 143 (k 5 8 0x252abafea1b7c54e625999e31d4b252d28599ebbc6ccb) (br 107 (k 4 7 0x2624ba7d5312ec2aee44a630b28717) (br 139 (k 5 7 0x9f2fcc718eb31be8d87b42d1b48a5c88a36cf12e9b) (br 99 (k 3 5 0x8895a4cd1ccb) (br 95 (k 0 0 0x0) (k 6 20 0x978dd1c4e5354452d4a5434653165c5711e8e53eeeb789da4d0b33ece0da2a8954893697af849a5c5733eae287573bb7c19e4ad1d775bc4baef5f59c776f996af))))))
(br 87 (k 7 13 0xd713738adc35d6f751ae4dd6f391ae02b95a773f47d6f250b79f8b75292e67c6c8daea92849a5c9ecc53f6b88da4271a39218e832a3b8d5ed999c8b8a3a6bc954706d2258d9f94a67a633948b7c5298e9f96e499568f08eadcc78fa726f9319bb2c4dd856653528ebed2662bb86fa6e6d1f48d4492d1f48d5294753d2d116489f59f11) (br 111 (k 8 16 0x52a6267966730ea3b8f64c92a6935c2953e3aa3a6b9549899e6113e5f9424695a6d11a8e88d26c7d2246d24d5a1dcc76b87b14432a3c990da894fa8c6b95a478ee2848d29493262d7639e44e51d3a95a0ca134e2309ec774f91d0933698e59ab485ab624d218d86142c5114285a4cf69f0b4b632d574924847b2571a0999ce612a4955c5696c12628c6c6b4f893569b48203ba94f68d8d69f0da96ce51d19caa23a4aadcb34d94728e5a55b498df0b0f6a1a168da7dae9719e8b926b1a3a5694b11d21242519bc9ba4252a5d3e8b0568fa469147a114aac68568f48d4758db883e89a46916ba23426511a4ae23d15492b124cd746231aad476424a5211269d93e679715b93152c95b10829895b891499e97d19432dc529aece44a6da9e91b113685fce5254452a91) (k 8 18 0x11f0fa3d91acf0835b926d706d1edae52a3e6792d474ad1ae8fa2e5293f5b9b48ba225b9850614b172dcde55a7c5b84f9cc9b8f91e225ae7719e5b91ab303892a731a4610fa8fa8c553d88324c8d12b32d3e499424697f313688f24c4752646a8d4a28c731f455598518e6832949f2848d67b1c0bd66678cf6b91e35c8f1bcee0d27b1b48dacc46b3ca5639e42256e6791e599392646f4f89899e5997f3923e9dc951b29220a631163a4444d9e8fa2e1b8aa13f1723d1f2dc3b528cf54c7b05124cf68da7dae4d8b733c4fb5c9e45c7335cee2dc488e317598ad1d4184f69f0569b5a55752da4845486628ca444c90436a5a8e9544fa9e4797e67a3e732228db5d8e55a5c5594729e8fc5d9e4d8ee8b)))))
(br 84
(br 85 (k 6 10 0x9ca8ccb4442e9b6a389ca8ccb19150e624dc462e9f25a2727d65a4a55d2b0eb478888f4454acf069494a551939495214c8a54de22bf1965f91eaf) (k 8 18 0xaf53256071beaaa6d0f5230b122494245114b8ca7d12250cf4889972d2b4eacf1be9f9311c4918b89185856888ab45138a5cb32248f22c1752e32863a5cb328c893a9f44594669028e2245144774b8962b54291679ec5191e08396b7c2cb1c913d8d28590b23c7a544ba4e91f46d2b12231d1734a4b89034c45319e9259693b6524b5367a4c46c571dccb55ebe1778895a6fd1ccb55e960e25d1d5310bb1124a8da22899ccaf22228a452e0fb575ecc7484368fa96a45a625a91509392b48bc457e4dd1f2568fa4a714c450cdfc4a7292836a2a654a62298cf407f199c52e289065fa749c9be929314953d566232d088cf4da1ec7a9152a7c4ea1618d7742cba42cfa9922685a36a3847c967e25c675bd3f1fc98ab64b94a49a3c88a3665b3e2e46d2550e3e2657edb))
(br 76
(k 8 19 0x2164dade4988ec5cb326c93a7b1c639dc639175d9467f4fd1f09563a3c4195d3a859a744d4895a292388c72ca45818eb7c8b88ba44a18e8a185afc8e8529751d1f54608da48a2df4c4a54852214aa34e93747c48a3a25a3e8bafc5fc98c852209d3b8e691a4b068a84ed4b26d2256a366edf598a31fc89274a51464b8971cd2295accb259448a2a90c74c611252a2aa34a94737c6fddc4ad1a85a3b151376fa564792b8faccbea7b3113185a3aa563898d9490c748d11252a5576b705f184d7518468dea34885f8dea34e92e6593609b9ba2e8fc54976384b9f44ba45769f08a94b1f35c8a94ac75b97e2dc8896e9ca371713f4724b1f5db6c185463f93622a52a8c9b5b91e28d7e4748f2951617ea3294b74e85d93b1747d2e0fa309369f23da6ab)
(br 72
(br 109 (k 6 11 0x11b50c9ea26989572771246531b08afc7d17a18d727cc79cadcbf16e28d63275218d88e93ab728e72bb0a38ba9f11) (br 103 (k 8 16 0x1bc692348da5685adc9f11e4f96e39926a52cc47c89ca52b48636294935689d42ca48d66d22cb317e22a7e7257d572dc3796f3f1265bb5e4a12e6bd3cbbaca4fd1cbba371788a8c51a4a28e3bd2d5f25e360973189651c6d0b5b96515c9f88abc4455746d5a2b51e11a49ab49f3db4c0a2aa9a761624ad8fa268ca2212e5baaf3f9291744c2967eabc945b95f199c94752cccabab0a233d332b8c9513948569154998a42df) (br 79 (k 8 17 0x217b16246fd5c37a2e5f90b4b91d6f91f392166395e8f90b22dbe12edf47cd33d91f250bf47d4745ea31b04b9a67b23c6d2367a1b53a5a65b111152cca59b84b4ad172ec66af8a5224448b252a7492c740b2233d9127d1463b95e6d0f6448da1b54a2d136750fa3b8e64da34de495111262197659a34448f6599d48e2bf254444924a24898cdcd751d17889bca237caf11abb5085f2bc39ac657c2c28c46499427b0f63a8de2f9121d4fa46aed2e22f1b42d7eb7) (br 73 (k 7 16 0x6c4475bf891310d5bf572168ece40eedf31ea685c951b1be5fa2f110da3b8fe5994f1cd8e7b0634b95ead016c8a9726c25925b48a30b0736f89e7b1d44ba34da27e6d1453a2c91d1d48d26c7b598573195f13c7f638418ea0c51a6d31d5eb7) (br 70 (k 6 13 0xdf15b0b223170ee1ed3131c8a294971888a92e450c6ba4c64214ac72c88313f5194a4b93a6395e7126325444da47cb6921a48479b8621ec9b149374a49a92b7c1cc3113c7f9b92e23b1d66b7) (k 8 18 0x2cc76b7ab2df0bf23e728d86d18c7b5683dab49d2a72d5de231705f91e5798f3955cdf494a4ab7222d34998c2c3e8b49b49d2bc591129531e1628e88da4584724bb1236ae33f342c4ae28898f31b293f23e37a5d1531e3a2168ec545798f312591f1e48db7cc75987907951912952cca107d135be0b6df1bc8f3689e2ca5cad0461ea743baec1e4e223c5f1bc463bb1cf60f2509ec4195e4f52f650971ec896f97625e2e63c74c60c73e8da0e6a34446d2695e970a4b4a7e598f44709513d2e5b0452553126a7a1669cc2c571ecda7923aa13a8899399db5abb8e6449ec9c9434ac6247e4a494714ac744e4712b525c8a630b5287d12d0d6c225c9dad73f2cd31929178885d95c676504d1f44618f2d18e6d1f4ae2cc9d224bb1e9ec2243ea5a4e926c21a93711f5792c2ca2b7))))))
(br 60
(k 7 14 0x318ba174a2b705d32d6e7b062289d41b4b31dd6e8d01c52d36abc975b96693092adc8f4e4cb33d5e4daac1fccf5b976db0a23892d27662a502ec2c7b47442d5e208aa4d915ac9156e3489b115261969695ac722c63abcbb4754a13a4b98e39adca56d8a32749b2bd56a1)
(br 56
(br 80 (k 7 15 0x15cda3198e31d1a731466392c1bb3c5527c42d1d5b9154c4cf468ea1b49722265b3d3eaf1a45f8d2db0cf578aaab07b4f99e5697e2fc731dc7f1be8d11a591d4ad6384f9066d1067f2b43a95ac74752e106569b44195a250c4889855ea5) (br 105 (k 3 6 0x15ecf45c6935ca5) (k 7 20 0x9f2547746abc1b68d51b5c6b94b1d11a6716c19d3e31ab4568af2e94a611563d1540835ba34652fc4193eab579b43d92a49883529b6731563494a1e8ba568ab369fc559b656a2c0dacf2ad5e2a9ae9715e398d252a74578f62bd262a9ae2dcb31553e348952754adf)))
(br 52 (k 6 13 0xc722d430b04eb1c578ea5f94a6d16542cf0a167a34295429309d579665f8612754a0de9b8df1ecfea52fc8b2bcbb50a7c445465083094288a8c675f91e0daa1679176988f57aac8b9ae5f98edb) (br 48 (k 8 15 0x444512fc12aaf274a31461620e3ab71ec8884d906b73695a31a3434c8d5797e0ee3d906a3274972ec41abd6e22a3e906af4da7c2e88f32d5e176b245ccf888aa2f8b723ccb22936ab176db04ed76728eaea56892a7c9d234bb2b4679be5925b85524958888d2b42dd5a3e93b3598a944c4975b956678cb37d4a2aca55681ee7e2362ab72ac468aacf23e6597e32d8e579bea5ac9772345548f2551b1508d6395e11b3d4b5bea536cab33e2213f28731c485d23498a2b8d26244d5475b086a2933113b1588adc5797e2ab3c639965d9be4f52d88a94a2a1) (br 44 (k 6 13 0x5d93a33c42188a321046a8ca9b7cbb968da28cb733cdf4e95b110b727cbb2767eada2a678aa1462886d2e93a63adce6558baa226d1552d2b44991a3bb1c8b8b62a8ee8b2ed4aa1) (br 40 (k 7 15 0xaf18cb30be8aa5a2a87aae896aba59924fa928bab713e9d33a0932d27622a516e5db6c0a32bc7335c5d368aa4ed841b48d276622ecf62752f890af28d771ec97368aa4ec456e1be88abc552fd9e1248e8eac71fc6591e6fabcbb09f2bc8d2ee7a96c454aa1) (br 80 (k 8 20 0x65a94bf2b44d92a4791aaf22c9712944488ce494ab54a67b7c2dd5e052b74d8e6a309fadccf579164b8af33dbe4105798e6d18e5dc54972556e5599e234650da15a6d194bf3f95e4592adf0fe46a3a2355ac72ed4a0972ed6e55a6c13d6e2359e4babc8a491be27cab22d5e3994a13e4695633e22af1b67336a2413432d75214685a22851a351d2b5124a8750b44f93f4d9566d88437c428d1396f98e116211ed5aa50f66791a6d9561be57cf463a7b2d2b54b113686408d2ad5e4d884228a4da1ec579b54a0f6a54844199615f29444526d2e855abca515e5d28cbb25b59448ca250ea6251a2dd3e32d561b5330febdb7c10b1cbb528b733c36a965222ab733dae0dab724c2de529f36ce63107335d6e5d99e558971fc1369f3fcb47507f4f8eac74745baed4a5507b4456e2c2c4a2688add1a4999e2bd569d) (k 8 17 0x1b66d4d41746310675146574756e3d8cf2751a4982cc42aca52b74f92532caf26d566dc842ad5a27c5bab4753e82d196ab2de5a4b46f997610d525156ad0f64216e494955d4b51d9492d2b436a5a8ea4b211c9252b46d8cf2ad5e3ec851a49492dc48eca494cc6a22b469cb54a2345d9a6752092d63521544a52a8c42a96e558b736c750bb22954fa0843115495528ba0aeaf10651adcdb2acda0311f5462092e5dadc529a7170bb58d6ed71134a66e9da5a9294adf4695a36cab2349aa953b11))))))))))))
(br 84
(br 137 (br 140 (k 6 15 0xea5529ad29f433e723d0a332e2e998cf6f9b58113958d578b99e9fad66fdd433d3d6fda4a68dac0aebad34a4447a2eb02bae751524a1be9f2c67b8d12b6787b52a2a9d) (k 8 20 0x1391c46d0a59c932929f56d1330d5a414b395ac7543dbe6591792cb456a1a15aa6b13171f48b95a86ce4da24a6d5347d4343e99f5347ddeb3a86ce5d52a867ded974d4566e2cad453a33c8da6f4d19e98a9a3693a56a1b39d28b6a4a98c5d3713a58b7f324dd2f22c5299e19f3d5b6a3170a68da4ea1b3952962df2af25c68db22ecf56c5592f45d4767ab751c086f917314948baa34d6b49c9f59d0da3edb50dba82fd622c9b64e59f172bd6731c63cdc4dcc7284d34f906df4be5a4e52d30ebbb7ca7d9cc7267574bc33e664593263d1ed311454459326f92537cda37d6b2a29aa76c0c959d2a3753ea2a24a8ab3d5a2f2991b4aba6edf4967a37d3331c6fcde5b29)) (br 87 (k 7 13 0x10b4fc13f11204932c52ea398ecf12e638c767a9421f4725d3788a4a4591eab0b16f95a49445a1658b7cad4f858b7c8b2b52637cad1becb0cb4b98f256788fa5ecb26e97c44479a72522d573112612e52b7d3e5595b3b) (k 8 17 0x7b1114e5153ea9a969251f48156b3c67a4c3e9629f2644e6429489ba1f2d88b6c5084c9263dcc5156388343d1f2853e23c7b4ed2e34c4753c9299641a7c8f25d6229ab6a7a96cc577223154fc92a224cc3c45d2f2653f1f25d569b25ab4aea1b50d9284dea658b92c4cb5490fa96da42935129aa8cb62e12e9f245bf3b8888ba5692a1a09f4ed346d1f4a6aaab1ab73d43454e2f2d88cc6725b46f8c0a17754446d454fb31674122a89b6630d4f52d948276731726e2659688cc6320d2a4a2b3126e5f95609ba9cc5778b99f1126292c66b224b2d0fb4d272a6cf50d22e639396f89d4352d25a97b5b754556998c469ea5)))
(br 88
(br 144 (k 8 17 0x7946d22df0ad6fa5c6f92ed30b7519164f8976990d5b446a1a9ca3244e3486ada3d1be699b469cb5220db4d0f52d2a8d31474df1a1e8da96a44e627244a334d4b56d3ecc44b4aa2248f488fa37d2506fdacda47a24494df96a1a794e51998844a632f51cc74dc979dabc15adf265174881b4296fa2e91448911b4891e4c728c525be92db45a461525be92cb443e4b0d988adb1adf2db2545d691be92cc494912226632d2a95b3e919264892629c8fa4ce044496e8fa699ed726265ab62469e14798926df262972dc2a87a968a3a1a444e6625bb5cafa48d7958879366ba661a1e46ba1e26e2e971ae3eae2509ec57b1e6bb3cc31d) (br 150 (k 8 19 0x1134743cabcb68c764d6956e2628d5e44d379da3adf22c4be268eccc45a6691125b48df15ec706672494ad34865b1c9722c43e4aaf0b735c7551d3950d0f369025b48adf3c8c722c92abcdf10f6f916998a58b8891a539e69494e569929b49215adf2d3431be8b8579b4fb3927286b32b4d847a07a454948124a1e5514484924a7954692496d228cb7494a4b7e726d2a8a3116b6b7c191a4519e465b4cc231c53e72999695264a86a8c6b9461a58ead24a8badd233118e5b487913b4cc51226692da599488a545c8b1be459f46fa1b312467226e89b7c8b9486fce49ca4448964c311) (br 174 (k 7 12 0x2b6c5c95711221231358cfa9d9258e8ab390d792a763628daa31358d3b9c9b44e522208aa528528aa2943d9be6d0f49bcf46f912218f6679f523398984fd1348b7cc729423d2263abec649456c91a3ace136918b885ab6919f85797e67a45612a93f30ce63b19) (br 72 (br 180 (k 6 11 0x994cc8ec944969236cc492ca499a528ca4b112625993153e7a61495262a7cf4dac689519eb3a6663a8f194c63a24a95a1e8ecc5115684cc669b39) (k 8 16 0x10d5f56d13d436732909ece5be8ba231910d9ccc49788b2be66928a6a7aa4ce50d27257a06621f492c744963a9ece652c487d67452c744e67a8e8f50d8ce9411311a48d6a1b254ce5246d258c9712544a626a791356e633d18e6fab49d8af5266211657aa385596234d24a45c36726d222263614951d8c932c491d948950b44d12a6d2054929216f314092b1d0da4092b4d9c9544ee6645a2e6995e13299ca49ea7646a1a8eb3ab0c64a4a22b8a1b311e894a7698cf56d1135ae324ca634d1024ac748e931a6ada4d2ae6429a9ea77854344743db8b0a369338690d44cc672139a6a3a46b7c4dd312ce9a46a3b174cca8a3a9dc96326150d4ce342923e9554d2b53d9cb1a2168ba4aa48323cce4da267398688e91a36a1b252b5894e652524b34c53211353e7a86a63392662381)) (k 6 12 0x2260db1350d25988cf2cc22cdb313edf456ccf898558c84b8f4b30d743e2665ab66d20662a7cf44c55e1166d52c3435c9b292a8ae2d3268ad528fa18e99c6428f4a86cc47a0d398d2469a04ab1d)))))
(br 136 (br 76 (k 6 11 0x13f134c4d70526724da692f524819e92f86a9498b6c63a1e2456e5594922f532632f1ed4a9d292146b74d956a7897cf58d53469976ad52c5521) (br 72 (k 8 17 0x63d3d3337c24a6fb1d371dcdf2f0989a69dd4c96a1f2f262a4dde7244977aca331718e4b94745d2f1ed694b626524ada93395a4229032d988a31edaecf08b579ae31c630daa693a8ab7c5799e8b4946394997c5d4a931be4552653c774365e4662e8d1ae3d9191398690294a326d116ca8daceada4c50d4956dc6934093394c549465299e8f46fb1a8d18d8b8ee9d21a1b43d9cda4ac9124de6645a4a5662f2d046942691648930b9a2772b1552a7c57919afa765f99e978a6a7267a5f1311b898624ea94af1398da32d713a57cc49ca1a6ba636925eac89d4f66315485be4e54914d33e72a4c4d3150c8d14aac9ae98c662e22e35d174be27514c4b4cb64ab71314ed138b86399f134ee662b69edb) (k 6 14 0x899536ba7614adf43663394a455895a7298b1c9722c36916bb528b725c8b28ce61b45522c972ec4b53d235be5dadccf6b855d3cdf0da5557c54b6ab2565af210df5b8d25599e2ad5e9d))) (k 8 16 0xb1adc932348b27cdf13137c3ca656e9b06f932b74d9cc4f97f4f16f1d042cda2e95adf5b9324fb5c9b9316fabc2245bd253958ca7d6529578a316eaf8e8a36bb3c26f331468b57aac6f8aea3a8badcab4e850a62a536cab081898a36b88b9265bd454a558a535d61aea753206b905315bb7c89942b0a6252a662a132b72acd7156af908545214e56f1722d1b12162489434b8ce56e12ab74fb7c4753b44c51a74bb2269da5d210c737d258eaccc693a90a1b3122698c556e18e1dd7f39272811cc9da630d52a652319))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, true), (108, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 113 = 1 := hmem (113, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
      · have hcell : c 109 = 0 := hmem (109, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, true), (108, false), (104, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2.main
