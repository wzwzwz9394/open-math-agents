import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H2` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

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
    ClosedState 114 238 (0x800200030000000000000000000000000000, 0x881f07c0000000000000000000000000000) ∧
    ClosedState 114 238 (0x200030000000000000000000000000000, 0x8889f07c0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 133
(br 107 (k 8 15 0x10916b1d294172b55ecd98e8c52e4a0a62b51665ab4e0a5dc82a7a5ea5b4d90a1a16b052f50dab8b10955a9a66cc752129672ad13d8ca122ee3169b37212a285d5156a56cf60a4f57a484ad345415ad291433448b58cf6b5c665a4f52d49e1b1b16a8492d4dd4d6294a4850906de15494856a84cb5418c88ca624aad54f5e89ca4eb52825acb4d33263a34cc94b61ac104b932509bc575989928497a694a0815c8e29767884d5d1b4183daccaca8f4d295362d446c170ad6ab317c4692a318d6254e641b3c678c6498ce97232a5579194b44ba925cad54f60952d5) (br 99 (k 8 17 0x2d664c74265091329fb88b54249926c25d6a84a7ec62964b9a73d4b46ecdd2725a93a168e4350564884b145acb6731b1ba264d12d58f2056b2d67b2142d6c64fc6cc9828d161d6b5065a9486ea64d186cbc869ba2329ca94975353137682298dd18b82a5286a3b413e897b582be563ac14244d352c351d375a225a27e0aa5534d30c55354a9713e43b7612cb095953094c5196e8dd5e992192b516a6e9930912b3256b19969095042933950d6b4a96b5c9bab58e9413161ac1) (br 103 (k 8 20 0x4b1cc7b20c8b2cc485414f53941433c369e1a69f11eabc588f34c6722c8327c4792ec61666739819267a7b66b1846ab2cc8b13d5c47886d3d6634d3e370abab906458b31bddc472bc3551bb18bec586988e2d95641b552f46eeeb39dc1061235f58d4f65a5f875785b5488b60a1c0f78746c5b22db755d6a609a623ab526490c26ee1316ea5a2b60a8ead44b692b6876419ba15aa965c25413985a9a7054351da790e2b4bbc6ca099ccb23665edc339724189965e1d5e971aa668cb46cd56e93936ccb2fad55363a988cb30539356423461b27) (br 75 (k 6 11 0x54b2cb32d4659b22cda65f1cc871055095a3542556ab4c750d6088dad4d55c860c6cad212d50d52b56930612671568f6290d474a2ad248a430920b4f15a2c9524fa659646c4ca12cb23cb12e5a6af) (br 87 (br 155 (k 6 9 0x334a0d14a2a7a66c24688cb84cb5310c132e1329236a1a5e6d972629452d483554912ab3f6a99705) (br 147 (k 3 5 0xad354c128296b2d1b) (k 8 17 0x1594a9fb542ad1947b045aa82a5abe57da71b242a0a7a9ca5a98982344c186cbc294c14c545486824752168a9ecb08f4bccb14165a373f368992b53f448a0b2c2d5450ee0aaccbe622d684c6541282ab12d8c97a6aa128ead5824725e344b34fca56a86f20c41a3a5cad4ab608b94c4c1568473454f6589c23939afa964265a04765c14de46d2f23d6a3050611b354cb2b9068f4bda637099609665e97b0d682905afe4d9664e36414ab5cd934365e0469b69a485124754f486626084718c91c9b2c2460b2fc386a99705132849168d284ab20f4e0a565a728dda5932cd3110655b072e87182c99661665ed04449669fa62d129a4498a9fad30919a59a644265ac1a399c46c2ad1f2f1669f94ad5a39dc46ccb8291b32e324851d425a6354d320b1b4bcee1bc8d284832ac65d547728ed333832e5e98c148d20ca12ad0f77))) (k 6 11 0x9b12c5f0d31b89f4f12f4e5322cca934d1e34d576595c32d563784aab51b32d9a32cc92acbd14fa3acda634cab5499c4e5323d91e7715654a1c56a524153226e122b56a232994250f37))))))
(br 130
(br 91
(br 90
(br 151 (k 5 9 0x5b51d3cde431495344f36918a99262c93649994a9899f49) (br 106 (k 6 8 0x1066b93633cb3190e24b93d4d8715251ed127e204d12a62a2a52e24d1320d9ea10a9a484e922cf0d612ad) (br 141 (k 7 15 0x4b48c98a6894d5f5214d5413e9651ec9756a5b690c5524ad3d83e93acac64ad3153e1b47d2752d588ada09845ac95284d1314688b43da69412e89bd34a54fd7d3e93a344c5969dca0aca2c658d353f59541a39472c6959ed3f1b296ac44ba7e96d96d73d0c92b52e3b91e44cd717cf66d9a658cad35ce62da7117c58a83492d8a09ed26cf) (br 161 (k 7 16 0x464ad19f3d3152113d615696894262825e12549939d4d5692652a2126ce75694d4c9212952649a19295314bf9112a5095a6293d476323453daca42465715649a165a6a3b1923b3d2b4bf7f1694b8db6794a5de7f491495651d4854d6294d9e94b36d5a4d4cf50db4bd9b6afa8f37) (br 176 (k 5 9 0x27ea2a5a9bc249e99f4115e84de4a591d2c50a2c54b28adf6b15a2ed2b52cd32993d4fc6f57) (k 8 18 0x4f545485314d54114736e7a992145067eb193a90a12ad176c592d95a9627c8314b8492db48eed72b4bb475b61dd3f2bcd358d09242b7ac7ab1a262a3369bb8b1475791839ea5a9b8ef09a3919256505563d9b76925657cad51db6a5e0d3567d344247d1e4d31767ab684f9c4994e95a4d5334dc5d8b64acf6499375f2274b63ca5a7b8315e96a3adb12f47256c5a966db3e9b9d15f4d95f5db164fdb695831aecc19ed3d6ad8b2e6af87b2d906db2ef2b15e20db6cfa6e4c4d46da8f3d3888a94b3d4c90a5682df695667aa4a8ea2a6e90a5b0911957a9284de484a9333a6dfc56b1ab6afa46531344ad266d8b169b7527a9f93db2a8258931464275354873698a5a1ce6695a7e7b2624fd2b4c4f7772564f52d2bd3f52d2b6b977412565da96b10fa49a5a52531b7c769b6b))))))
(br 132 (k 8 18 0x256595418dac2abda4525679ea4296d348dcfc66eae8d895a97572ecd546e2a356bb28699b2c9e9264de2c59e7a969274b46e9a55d435051b4ad330c5344bb365128a93d4ad2d5054a4b1a6639ec63a4ed35f236a09aaa1846cfe6392c93afe3cbda3652ccb9ea5a9593f5fd75584b3354cda362c9aa55d368f8315a508d55351b5792d4f5a663b3cb6833ade57d0cafc6d57958acabf432934d55e660af55ead8b4ad1b9f8999b34d50c4cd6350d7665dfc5693b95236779bddca699e529651ec9f4767e12b3da0863d34cb55e669094d96b6c5094a90862c74a515a52d04b4a66b122ad54855e2aca69499fa2a52aed222829ea42cb46cbb4b8d533cd736c95b2c65aed3aab9a75dd6519f411a256b54b15481dd3a52ada8913a711f4a11518eb1462cf5b2284973257320d8f6b) (br 104 (k 8 17 0x11349157211e44752a6a94b150899592b4a8ea3e99212a49932652855a52aa432a2aaa95f95a1a3a95a2bf2b324752b552850b62547d5590d4b59252c474dca11e4448f250a6c531aa4bd4aab24d5e9112d435223aa3a568953243da369fab55297098a4299cbc7b2c69aceb1a4bcb196a1a4851511ea96a9375252d4858a484854b4a956aec8a8a2a428aaa2d3ab34d63458cb50d4289152848d353d4752ac712f8a9529086497321126a92455a25e96a44a94554a131a6abe97a1b4521b5145497cb50ad3) (br 153 (k 7 14 0x2628ad05652c51d2b377151566ee5a5154fdb65d4bb2752d2bebe5dd9f431b6aa9922937720cc932d7632ccf3155e21abc94aa493b776c8bf8f6b7dacdb57d8e69d7f5dd5f9bd349f966cb97f184b9bb9155454d2cebe2aca91f59ed51314eaa2ba9b22276bb4a2a9f8db6781e49dcdaeccb156db19b5d9936b4aeee5d49d546bf57176aa93da8896a0c2aaac6f52e924554d1155ddde432f) (br 181 (k 7 14 0x2b4a52748aa424eb2cdb35cbb31c9eb642ee2a4553a21ac72be4225ec516285295b21b6ad54a648a8d7a588e4b906095639ae65d2cc92844714a56a0c8e962974c94c64a3a58856cb5154849da092f2c559505b26f18e6c8d98e8895884e94a4bb644e94ac7177659aeb6aee827d) (br 62 (k 7 10 0x21a14d3b5118e6dc5486c84d925a4b5214e92d4858e2e465ab4909729d2555227abaa325ca949d6cd043653eb29628ea5e27b57242a8a7f4d2aea5a7e95a8f1b2426ccbe83a32426c96d365154852d2b68395) (br 55 (k 6 12 0x10d2745293b1548452b6496a4256856b4ccf354db488cb0f6d34b84a95aa4a26d312aa4a26cf35cdb4e84c8b2ad15adb5d8a5275b341) (k 8 19 0x1b50d21a449729d15290a544b931484b34e952ad10d9795aa52428a9b224254a748c906449b4753548aa42951524ea5a90ab4c2153692db2136498cb452131a69729ea5a43532a527ad50bb908994888998552ad0d8db35cd92aecb5d4a3aef1b1a65c92b639b32f1123892a979aa4c69a4c4dab6a7a29a2da6ea92752156a3a6121a8ea9abaa5e6a830aa45dc855a1b13a368ea2652a2a49d4855a485aa29d184c69a5456d4c67a96a1aa506daee424885d99e6d98552ad2aa8ca7ad51b822698a8a6154aa25a4b933da95164296ab456a7a8c92ad514530b1a19745ba8cf6a59556642a8a5a6ca748a2a50d1123ba746bab4951126a89927c5912e32906a936d5a4acdb4a984a741))))))))
(br 99
(br 101 (k 6 11 0xafa69ba98a04536825351b84a66a5282a7a67352628a9ba528a92c4a52ecf611537532a7a67352953f2f097374a54cad6294dd4c561a09a207d989ba8797d1c4dd3e2e4ce2e50626541a3a3adb) (br 76 (k 7 13 0x6ead341234b12be4b8f68aa7c8a9ba5054adb14b598e62e4b306d362a4a12e4b1418a52be239076b46c52a6c47906bb3d95e20c3354c8da567b52caf2b91d2ec7b3192b2ec813249a993152625d9927b3753f2f) (br 153 (k 0 0 0x0) (br 66 (k 4 5 0x1b7195ac6c1ed374be36d1) (k 8 20 0x2bcbb1365d8bbb59f43d95233e92b50a518ccf51e92d108c9ed6a16a7b33cdb63d6b24e824f5454de1225e9b9eda233c4fa3c7e3445a9a2555cc979264f9b67b1a8959774d635590a7d7d3e53db63465e7b11e505093469a2129909126d1c4835cf6b553d090f6d113e6d8db3d94ec22e435d4f3d9f48c8acb14b9464f6b52569bc24d12494709b3d90f2f2e8a3a564f97650962598f7410f66da6f09344ce16259b3c579629327cdb084a7ebeb58d15065e6d9ece31b)))))
(br 107
(k 7 18 0x16d2b1926793fa1a7c4f916db18a4f9b64ac6b22509678975cabc22d3e31aa63db4ca1aae489212d5576daec2645d21576648b916aad1a66c9c4854f93f10b1529452a2a6fd8f4dd479faec4fd155cabdb611d4b0b92555a66d1360cf69707b4ba2cb327e9a8d15e4892e50956abd9f1b0b92552e5acd6258b6a5a564e906255662046f12d3e4d85ca5c8327c9b3d94b50d2b26d2643976d5)
(br 103
(br 101 (k 7 12 0x8f27c4faac4711e3993e45d1c8aa4220c8aa1290a1c4715ece455092a6ee079909534108ed122e8eaf192568ad1b8ab4cca3d351b898e611668cb5155150913e41c84bba3ab3ccd5e970ad3252e2f9564f88e479211b44bccc2850e4bc255e9d) (br 106 (k 8 16 0xce3ba4c874cc9727c99acc51da299a12b111ba4ab245521126558f2aca45a20b9464c248d1c33a868d8a69323248a926f28eaaa8b59a0855cb53f096ded3fb5cac5ad5f95a7e5327e52e571b848ab4ae66af0de3e8b1aaf2b4fd2d84a66cd15915e93a08fa4ad2d84b4c2e896ac76b5ec5b4fd1b2f6bba7ea7cac89d2c579664f8de8e15e47a9f2b52c7bb38371ceae5dd5763cae2128c9c456a3ab920d2eb5) (k 8 20 0xcf4728e52a6ab1274c534c2bad48708719c972455e235264f9092a49708e2b92eb53144990eb34783249f4bad4d33dc6ca796ac994166d772c49f23cb38d896a6a9fc6eeabf847857a274166d2659c6ed610b092449d334b5b088f2ac7d2d4d197890d047d15e47956d12d4a08fa6889e86334b52a49f2ccbb9b6af2566dd0d2f1b85ae823e9a22274b1ee12674bece11ea9ab9414247d4cca913e8519a9109f66a742254934533a18d1979098dabd0e16b6b0b5b5d0c2bcc63986f49884abca927ac68deb535c6c46f1a5ae7e3786fbd9a67b0b58d96c89aad2ead)))
(br 75 (k 7 16 0x176d525a9093acb172698b934cc58d87645a4ca38b91bcc55d922478a3c7596ab156579726e9a610e89af6ab9ec506ae505339bd4c9baaec38a5566839b0f653d37505094cea6cdddc50d37a9e3cb0aaf8326aab1b244c6f58682a7d1d960a6bb1ad4b32c2d53314d76a5b063da04a5a8e6f24daa2bcbb324d3141cda12a7b2d8f2825ae0c5066e5066a9fdde369f) (br 71 (k 7 13 0x11b28ecb57c571dc354892968e26244d1ca597867244ae4bceeab0b331459b54b5a3abe2ba4c4259619c914c9aa26576196475cd4b0ccab688d5219668716a5898a2b5b65d9962cca92d45a966d32b80e29b44e822ee125ce9f4754cdb338db4bcee2cc36e8230a1255aed0e9f) (br 67 (k 8 15 0x46ccd1c4850fa5894a459722653322d0911d76cb32ab4aa654972ad0b3a38bb2b4b340b5451ed6959166d9765c825b34b31ac8b2ac4caecb99781bdb777096d353f5f044da65a90a9b4716703333ddc83558b6aa3314ad2d27498a56a0c868f6b145a68a298a2b6116b2970e9aa8e515334549d2e6ef2f658ad13256b34b32e4a3aeeaf9b645a9e84b2e36204931096597649972dd0b932d564f8b997c541b68e4facdaaaf) (br 63 (k 6 11 0x9915d2f4dc4de5eaf9bc5adaa770ce8da4cdb0c92965eaf855972cb2ec7b264b56d8ee176a5b555714d50533a9b2c84a831b2ac63d35326f2528a5a0cbe6e9f) (br 59 (k 6 12 0x12f2ac3155634c5ca64858da7c1216ea7e8aa8a6750c8acbcb55584269a44a7e6ed1ca3ddc49d4ca0cbd3ed5) (k 8 16 0x989ba26d1b52ccf470a2a42cba395c19647a38aedb28e28b1d19c83658dd4bd3f1ba9fd1c576aaac50c59a86d5a39472b8379a64188e19caf478da4c1bad5a381b88f1baf8cd2e4bb32db6559412444094ad12d65f37132224b9569aa4bdba2971b9f895a963890b2f989412aea2a42dd53596069d5c372be5e991a6156afd3d5e1c68217258a2c4f3344d56255b4eaecb0669a6b32253f3768e1666ed1d8f97b54ae11c65aad4b54c4cd532e5932f19259a626e9722972f5855750d1b1c45cab41c52d98b2e824ad7b1671ba7859c6c30aa6d584d1cce0af97a8f45177574845862ad912127596489b2598ad66889b2c7b35577411323884ac6d0a4fcb35693f6a8aeb5196abaa65594d294dda3c242a6afb2e9a36cbbb2e866acce6e9f))))))))))
(br 142
(br 151
(k 8 17 0x28eb3cb4c90cd192ad436d222ac9af8a12acd9526aa34cb32bcc76e85b91363b2424539354b32e55e2bd8263b76d699067dbb6b36ccf4acc934e8e6dc7f2bcd3bb86da5aafb396b36c6099ec91823eb74d38384cb746591ea134d2d63d3c1824c9aaaf1dc4fa3e8e256a5d1c57678b59b6afb3861d1e378eeb7aac9b1fcc3b6e3fa7c4d556459364f99eaf83867b04bb19e8f286996396932496ad72927b392d7494c4cf95e63efc64a529ca63b11aba30ad2ed2b69aab795bad4438a5aaa6ea5b4725b6b20eb516adb5792d32496b4ca4a0e8aa62b55b8b716eb56789b1928733cb763b4459c306a2b731d9216ab731e962e460b242d56e2d58f69969ba18edd52e7333)
(br 109
(k 8 18 0xa1ad449dba468475aabc33a861f50e9f07b4c4cf5a91a27d92d716a2d59e5597629b1929a99b74b582b73b4d52e86b513633aad5e2c4b92749b21caf63b0467845abcc760a3c0951c4d1849b2a4d34314d15b61294a96a4d0d395a89caf47d2e49d2b4d93043669a456869cad6822b4d144d492e65a1094b69a9cad5065a52d15e5ab3d3116a9ca8620e5a7b2254234450d394d96f1f52d52543508834fad4304cf5aa550d2722d69ac58cadc0deaf364c75090d2152d23498a2acd304d955849d9aaf33cb731e3214b438d122e8e266ab93abca3a7cc76e992cb08ad055664843aac952e4b16e8ab24e508e6b726c559fc4a8e65895a4d91667b5c24c739f864d2c6f20c9e10a7d24cfe9f5a94116e2e6e664949aaad53a1ba64d3c252654555658c246eb44b5669191434fad44fb25b254ca9a9eb5a0d8752d8f07)
(br 103
(br 101 (k 5 10 0xa1a0e5dd073789625a4e9834153c54522274b196b468e4b4ab5b9334f66aaf) (br 149 (k 6 10 0x2d4d719b34f263d91ebfb044f54b1a25ad9e9ab7167478f659d6e66cd3c98af34f125defed528e66abe9ea9743) (br 69 (k 5 7 0xc10cea1aaca1d2c7b13560a3c51d5fcdaa62ac9f24f162834757e9707) (k 8 19 0x5696e83ad483b34c10d316c67244979eacea589e24eb1a9f3d59d4b3c9075885bad626133bfb76d55346aa7aa5d0c1baa0ac54b2568e49a6b070912649d9e941265332d469a82ddcf54b4aadd5e29a8f5fd430af5aa13076682c682489b44f60aacc1a26afac6a1a6657ca3abe5ba86af35d092874f28eaf90763b4533a594b26a29e0d8fd59094ccc12be398eec796e4193ed326698b1f164b0c13391e19caf838d3aef7b72e8626b2717cafdd86741d43d589c9823474e670975a98263a3c2d6fa37b4ea2a8264a8ea9a630731f43a59ac99aa65b99227ab3a26b56242ae6a59d134996e6494fc4b04525aa9aa677f29e5ba662ff7529f674f6bf390d3be98e9a96e64c1c9a84aad4c131cc7e6d53ba90e1a78f9ed0ef62ac30483379562ad6f7515664e0d6721f567b))))
(br 91
(br 187 (k 7 13 0xb5304c589d65b4c68936959b25d98225592156c1366320fe7d4ac935ad9c55a564d9766493a34cab16cb3a6d2b4a9e4488d932d3a6092e5d85b2bf2b2ed6a32c6096698cad9f69ac4292d9a098227f415aaaaaf93f51da713) (br 181 (k 7 16 0x16aab0a11a2ab2aac92671943d9c31d42968874b8c7364cb6484aabcd95596a304852452d284c925c9d364c72d4f34b0bd2555e6cac62bc9d424792544eb0497a08bd354958c8b19ae7b232c5ac6ab4ad5509d57ac74b2556b3d1aa365698ca96968bb52d2e0e66b9ecbb52d6ab11822d4c13d95631d9713) (br 169 (k 8 15 0x4fd1522aa28cb1bd342d8f665957075849ed0c50f7e991415267a165995b5355fd495894b13655a87bf4a83d9574d356265fc835b549254b159d13bcad4baaa22274d4c65a4c62ad125232c9b136379eace2c33da596752d3d438a5c1d6127f433c94b5ec7b2eccb5897564d7f534ab50cbbedc24688b6505093452d3259650d07324cb3d868c4c4fac4792bf435d94c5b4b9609154fdaa304cb4fefe69cd749e9b33) (br 199 (k 5 10 0x58d1321268a826ad2d7b2ed2b1a2cb17525c934b4c943ace12c93a5a275f) (br 205 (k 7 15 0x2c47925a8713355a5665976588f241e6a50d074650f3d32432d3941ef664b1695d9c15aa2a54d5456825aa660f3394b53364d2ca6c4c5c8a4ad509345419e895c24b3d044d95695ad4d14a89ed04a5a57093450e12a869ab411365da570934460a0eb5589413462747) (k 8 20 0x46418e965d8bfd353130656b527a89a725aa5ad12961a74b5d5565da5709167a5b46a1b2695af74127a266332c657d2c19a977559c3793a56a663ea1268a1c5794b69a555618b2bcd52b54725e823045b8496a4dd2ca5a86ab5eca6acf2b4984ce4e258be399ae3321cbd97665dd4bdb2ec9ae639a565eccb53537673d8d532d4d89d7c19699a5767afb3e4654111541c66b3d7e7a4acbdb164d976958bbbad7cf232c2cd0719aea4aecf5f5895f4e627b316959e96d9a86c994b49ee62ac63bd96720e8ccf4bddd428eaf62d574b44ebfa7))))))
(br 85 (k 8 18 0x5ac4d2e43ab41b25a90eada3a3c4392e19aa5a2627a387725cde25b542668ecb08f109338994251e52e86dd077b59475ad1ea1cfc2453d52e8647a5c54ecebbc55aa26a6d1169128647ad421ed6a9ccd821bab49035f04089d774386f2052f6b4d4514669be821854e476a193a6d35497124914c8cd27a9168d1d96af1a727c876cd0231693a5caf21d262ab4f9a99262d9b1029727c8759c43a4cc91934baf8b4993bf13949d29be99268d4f9ad7f0626a40926af27eee2c53d504bab762d6ce9e8c9cfce4cb135bd8af15ea7deee7452f7511394c55e27b094d8d14c73f4b2a62da5aa9ac19baaf71d9fa5cfe8e2d31509ea8694c24d122cca3262a5e89ea53093449924b346597a4fd2966a449722a2459a9d0b322d2221caf36b042d2a0abc66e2d4f9f93f59e2a25c98abd9fa5ad6d707) (br 163 (br 73 (k 7 17 0x8b58d4b16b6ba684b26c8b9c816b6bbd9666b34c23cd74b0a6598ec6992c9b6a823ad4912575f34e86af0afb5833876afa58b6970af34e72a191e9f16a15e4f92eb52beb3d0498b46961baaf27c52d5e3b91e4fad4d7b5c1c5fd2b2834b12d52c9735a576b6084db0686c7) (k 8 20 0x792344ca1245b86dd67c65da45e9a2285aa91196a9d14375965056b2650960b1c4b839906cb22d5e4d9670720ed71768394365a263545e96a4092245abcb331c6698e6cb2d2b27a66aeed6334c935d7b31c9b1324db2c25cd365a2c65caf061bad55842be964d9970750ea69f1ae54d8e5ac83a87534f8fc534b330507af96bb98b632d2b4185091a41abc9b35c9f31e9635cc796827a87256953354bc6939b4a8aaf06b32d5f0719660b1dba6992c53cd1658cb50d8e839ae11f4b5ed4341d5332d3e5715e638bb1a6ad4f91e2b6860dd4c69641abc69a969f658a58cba0abcd9324d734e0e63166424dd4b59f1396ea3296da417739425516ea3219633d9e5aa5a445ec4b18d9683d155e6b8334d6489b2335394b4c3e3497365976b26c4d9977b1aa6599abb27b2b20ebf88bb59962bcc74b44d3e6f)) (k 7 15 0x41e9645936af2866a86d60b5cc5a0e504d1a587bb5a86c712b2566f44cf641c9641e6a44d92498a1b5cc72f6499925069707a99b31ec89b248399353d38899aad731c57ef64599707c78b9c1c31efec999652e0f5fc1841ea649ac483b3465a7313bb85da5da71dc2bd435692b6ab5c3749765b1c2d4c79ea6b0710765856ac53d44d2e262a0a7f07354cba58d52bcbbb9d4ed69f)))))))
(br 151
(br 134 (k 8 16 0x5142bcc75299e59b34aac54908bb22755998d132ccd2ee8a33eae51c66983070a09a3592960e6d8d1a3abc99a826895ab7a5aac33c9f31c8e15e4fa1cc7af915a58b64ccd15b88a9824716c4fd7d4b3c88759c8f2dcde266af27cc72dd0628eaf33d672dd572d06b1ec9b598c1558ad2f4b32a4cd156378ee65aed3e156a91968b274274a52b55643b059e1eccf132bb0cf4caccbd41c12a8aa1ccf5489b5289959b058e274c11355251560a5a90ccc33d3a5e95b413456ec914ba2a2a2aaabc554da78a7cd6d6968de1961ed8e678c783d146399e6acb5a2312aca2aaf2ec5794da2a36a9153691328d996cd304388ba609ab2da08b4d1cdb324579bc4f8b3639f42ac6f36d5e6798ed115f339086f236a2a6533a4b7419f572bc3d99ec741cbba26b7a090727c57aee9ea26b737907459071ed5715ebba26b731da2d3) (br 148 (k 6 12 0x15b2d0cf5659562e5abbb4441da2d50a699f2d52da3450b70cfaab03476aa5b411ab7916a2bccf2d5412c6c5b465b6b) (br 150 (k 7 14 0x15667b66529b6af0dd3455e871ba9f2721528f3056a2e264b74b94f682296cb3266668b1cca8c9688812acb567d8932666a0adc9cad25b8c768cdc5786e956af438565a2a096add16ab1b04b31a25d48b5ab3e8e0775aa83474f827cb36e98a7d172b5192d163857b449f9b855b44d32d56f21) (br 138 (br 91 (k 7 11 0xb4aab3d274a5a6e554aaa84d90bda5a6e9ecc6f2b513d50cd92c74b5a9936b0bd988c95c9422d75ac684ab026cd569a59cacd55719ed04176ab3668215f55365415a8b964ccc5796a28541176d3262b59e8d33246996a8116a64c6e9ad1) (br 131 (k 7 13 0x15527cd09b668ce46dad625454a0d914c56daaabeb516a32eaa5ca734115555996639592aa659bd35578af3a8af1bcb51b78d4fafe2975936e7232ec6dd052b3e9665956d306899c871fd564d8b54f98ec9) (k 8 19 0x6db74ab34c264d56e977559dc2d54a2d5b69acdc649ba5a85ca64dd3554b3385c96657a651b3b8cb354578bb314b91b8bb2ccaf298bb314b32bcde4d4db1bac9d8b4637541ca8a6b258f36f0e990c53d8dd50ca94c88dcd4814e4a56aad66e9f032cb955abe823466e264486ee636ceaca6aaf6e992870dd2ad0e6d9a65a9411dc2eeaedd2d4d34fa3c4e68246dba6492b20cb322cab3244f0b323dba649a667b388f32c830eeb327c305925dd4fa0a968b13c271cc371aa5498267ab8345356eabcb3324c143b3c55413ebb46c9d2cd1e6590a609f44890e4f9425cd1b5796699177336e84752c81295a228483234d19b91b23c7b2746d99e95b056a4e41f4735ea26579325aa7c27e96cf4acd16985c9a227cdb284438eeb36ea646eb0592c7))) (br 110 (k 8 18 0xb5504a4b545791e4f8b1a7ccf31caf5a86aa9a9f13a5ac1cfa5659d343696454d6894f2bd9f998bcb3ab8ddd59a0d54b49332d72298a92a08a5adeb1d645a982cea9b692b3492e6ab9505791e4fd3cde1a69f14faa98ac73e955a0e34a7a8250467ddcb995aa3d3d63aae14c8949566d2a095963c63aed4732c2ac6fa7ac6bbab2b89395dd59a0dac55e9e98aeedbaadd45a97699a8264837ccc41e9e7d11e6095ab52e741aadb42e53e8389f31caba9eb69868253cde2b458aa4952b25ca756a15f0755cc799a6f350c736d8f4d4c91be822a4b94d46f36c47d656a043d1d56349075897a13959379b6af33cc7325a345) (k 7 12 0xb6ad4c94dc524a695f555a94bb4a822bca0b3c9f69895525312ed4564a6ecd192164a3a6ead5a856ad5722d4c95a45e56b37988698fa596a49bde471225316684c5912e56b554dd8b3520e60a9a2e56a19e5ad570e556e620eab1b4cf304a0d369641cc1156cf2d4a5d245bae5a63066ed5))))))
(br 148
(br 132 (k 8 18 0x83856ad4d9304cba5a6f3d29a6091350d3936cb168852d215869b5310aaae245aa7cb09974151460ac55a090d569aa2a86ad46868ab54a36c5bce4d6ac2c130a90b2d8b2d15aba94a5d4752d67a6898ab294d2869ec1c83b2cc1aa8cb3065acd032da69bab456a5c89ad47d0bb5699a89aa8545395052a5ad56dab285aab68a2a5614853f5b65a19689cb496cdda262b54aa8c12bccd2ec5354332d5f4b5584ab04c2ab4cb0a931c9f4aadc56976c56494b4fd4151c568c765d0c9fb565a41cd731c6aa7c65b1655976a59926ba56b72ae2de8695ddca6b3da70d) (br 134 (k 7 15 0x60b3cd71824b9b30719a5454b4fc60e3460da4a93352d528cd41d213a89592134daf65090b25196099b954a92131a6be05135b4669f5aa2ef575b4b6a2751aad04968912a442c84cd658cb356264b4e2d1) (br 144 (k 8 15 0x55d8e8e4bcb4c9155325694dd8a2aa9b99ac52ca924f57d5b5493352a0eac141c41e7aacb557219a5c9826a9639ed542925cd8e8f2d11358e7a58eaa5ca934bb5ad4a59a616a60d2cd34de7a1b64f555a3d0ca3c6e5a5547d25ab96ae1c20f554dc33d079eb5460a0ebd12acd5ade4b6a2663460af441d8533f0293cf49ed9469a7a3e96aa4d35aaa28a6b54cb3047d22545669495156d96d044dd8a50c679b71b32e5a1765ad045ad2ca999e5591a59cb5376a99ad1) (k 8 19 0x48cf460af460adaba8c1aaa7acd1972d163a6b1a11a36a6b4da29815167a535754f4793051b969076686c96260d25992db856a85d69ac6a7a5ecd4c50b1aab3dbab1a2933dc0b543568ed39aeb38db5bcb483b36d6304c519e6dc6d07334a4b32c2b5412e9f33daa6ba3615e5dac4db2ea955b95583daf7e2dcd541c66dfcbfaf4c28835eed4968bd9e9c49eb6a5e99a952c266cdcb9d88a6a7ab71565bb549fc1c2eb4d634bd36e6aaa85ba0f639e99a46e5b6bd1ad41824291eb59685ab057a33cc1668cf8392d15e6bd1c41b3dab8719a11bb4ac6c096da2cd44f6eaa28daa697ad520e164a14ddaacd5ade46291b32e5a2d5aa1b70766b441af75256d9555456a89f99ed518ecb3059b41))))
(br 163
(br 160 (br 134 (k 7 11 0x4fd3d2269ecd46ead26795e63b34a58c6a456955e7e52d699ec245ae562f3915ed6944d4f9ad4446d0755eca3a88332d13c28a1a0eab17660b75aa1bb4332ca49966ea27572ae6595f07aac846aad650e12accb4658b2ad256de55f3136d53e36644ad32ec215f214d60f45) (br 132 (k 6 13 0x15eabb04cf2430706edad7541e4248495a8aae9fb546a982cd0266cb1b1958daaec118269c1dbb3d12a5855a4e55741dbb4515a5296eb28b5a86dd6aa732d) (k 8 20 0x57e36abc643368a20f456057bb3adaa5945b28bcae465a36336af19055ae7432dd935985daceae2928cddd13b589d2b4cd678b96094532d6b83d5642d520e1b665a970755d1b179bbb6693a9e658b96a81bcb5a1ad6af55d8236d4f32d6b83d5642dd0bbd9d5953dba5b4a5a42dd8cce46a8d546d4355d276686ae05276c8c9daccb46d872a77b1ae578b5838b5679750c237b54b5555ba3551b5a4cb3759b810a5a9f6b59d576aaaba90c9b0a59e0ed5377039512e6ec4c5c569a1c9e433d2da55ca9d159a6d9839c82d4d7366af816567a2d4bd326ceaf6c296ba885df276ba9ad2177776cd4549eaedd16ba797ba9aae6cb52b4b2a89a4f3d2ae1bad532d5744ed683d542d6b5334ddc089ed5d55d4a72ca953a2c6643354c46ea9253d35596365953560b2a5b996525aaa2ab32d))) (k 8 20 0x27a236d331d2b669396ec646e93711bb1b7555bc9812cab0d149cdb49cac3631635156225d3f2aadb64521336eea9e54b499a9fac63568a90a73cd24266b3e9e8bb4ad6e50db7bf17fcaa8ab19833353d2a6dbb68b4c6d435366fb1236b191b27f2ba38c89fc1d6155e62b5113aa96960cbd55d735545eb06abae6aaa2dba196cd27539162c13644f8c625d264ad6e6d97758d56b527227e426c96346d394fd6a6f19a9c9825dc7358cd75a9f49ca425a48dafb214e4cdabb0695a66336b183354cd2ab215acb464ed66d96b50d4daa9a62e65b4f0b1daea21b36b8c84cb654564a5a545555869f0d))
(br 160
(br 134
(br 109 (k 6 11 0xc11826395e4656ec4d5432d5e5b99a9f2aebb95e2851b4b5195b982bb1825b97657a5aad0cb26d8263976c923226d1b264ad27d92d7) (k 8 16 0x2c4ad69b5c8f25ccd2bc2a50e3b8b34b8cb639ae8385dd5cd741ea61ae83d7f0632d0722699a575fbb8cb334c72ccbbb5a7c3792e25ccd21d96568afb24338b64592e2b51ec134e0e091afd0d0757aacacace4acad2ac97a58d75667a32cd55351b8994d50d69286839f4699762bcd365a96371ae9934464612a2adb331962d8af35d76a594ea65a53d35d130a699d4f1e625731136995ead2571bc1841996a492a2feccaa9775938ea9db4465494267ab6ab24a9638b2aa6098f1335ed648513226a29622877b5ae429aa67530c189ab2456436912a6a94a525132a8ab2ec9bb9a3677bbadc34cc122666e355a48450d4f90a55592364fd67a691b6998f133359232cab2436b2d74f29a63c4eaa27f772bd4f21c65a9a4fccdb5d9c254ddaf9a641b1e56325192bdaecf))
(br 132 (k 8 17 0x4e49c89cc4d214f56a1973d52a8aad05797629552cb193074e53e41ccb23cd32ccb52ecc116b25d9660976af5584faa44e5968dabcb5272c109f284cb54982c92edb655475514a6aaead18e64c1ca2a7b1b14a3ab2d9edd0a91b53a4694a2eea7b024694d3ed549d644308fb9d6152a32d3729a4ea563236c9c9665a99269976ab0db65a729f08f9c9968db3dba142a9164c0a9e9512ad71b67b1516752d218c84ec647daa8d763432d3790a27555845aaab6d568555a68cadc5b96259aad6b54d2a5547d256ca0b24ac64b6ac2ada2a2a44d6d4842cd5a9fd265a2ac25556af1665aa7c2a4b59090e89b3dbad512b558354c943a375f1dc64cdd534f9b6325554ad9e32d8ecd) (br 144 (br 109 (k 6 14 0x56557615555aa7a8ccd54d5149c8c918e93aaf399aa9a9e86095456a7335aa9072ecad3056add1bb2d043a6e9f23caf5699660b343758219e4f98e5ab760e324839ac3f365962d56f15) (k 8 19 0x65a1c772725da5da712b304ce0b8564cddc32cadab8ee26a64d5d2e0bd5c91ad52b6ee9f16a6094f5dd6daa95a304b564c1c5789ed5e26acada464b904ea5cc141eaaa28d1a6b54bdad65dc56eeb70bb41d5535e6a5dd6941eb26489f296af31c6ab5d262e3575dc4fae237593071554893e3554d5dabd56183355a54d514aaa8a5c4d7838d9a68b960b54366aa9ec552d5bd4c2753d4b87b2ad5a8d895cf55913a56d54c6aaa5c95aa6d1435e7b356a89aa8aad3565a554c709741d1b579a663b1e298ad5a9169312d556d6c79bd59272a9aab3513554b25ba0b93453a9e91a6ea5c6e8f6374d665ed46ea7b898a92b12756a3260b24abd559acf)) (br 150 (k 5 10 0x44ccb322d10d52d4d12eec264ae4a1a366ab22dd2ce2e5ad345856bae33d23731) (br 152 (k 6 12 0x55eeaa2cd460b34dd13a9f883324bb35d822ea38a7c6684b611d4bb325961729fdac5d8d7649badb1926bb3e361ae64e4555192cb1aeb983c54ad) (br 138 (k 8 16 0x2d755324d51135d9555c4c965a0e226b89ae9cb550746ebe9f1714f8af23e724e425ed69a9923e8de9f658b5608b8aeeafa449f324aca973983aacaa8c929665a277d634b399253e96256b253d3f89b74a5a274d9c86aa277d1926d634b0a354d3766612b6146559226b8b766a2d34f44d5512a89b5e7a66b3c549766a96a16a54d85198d9b20d368a33892331b3657a52c5cc4c953689712a5e912c4d544ac6464932b94e91350d6752c649769712e8712b613026cd5519a683175f55e26bb27c89b5ca9b03552266b96faad667ab712a6689cb2c579763e92a4e9b2b719acf27d07558912ecd746835c1c8ca725c87ec12dc4e57268c6cd95a89f4dc9b35ccb1074a997552245eae4d1648af31c63c1c8f15ec11825e9395787ecb15e418a9304bd32d931b2edbadb) (k 7 13 0x9cac4b91b6acdb58d0d95892aa596d57c5ab3d53a2860a9ab6a558316b59aa8b15666ad528aaa8db645599aaf435cbb5549a92aaab05aac69222aad549db25ecf42eeea59d4b5ac13f4d5a976db4d6724f582dd2566492b2edaa4ad962bd82cd)))))))
(br 134 (k 6 12 0xab91e56a7cd741caaa5616954d73556b36b585925ac9d305458ca64b4a9228ab117663b34a9cf4db8c8cd44cdb6e8db115a6a7f1364ccc376a2b0a9250e5b4f) (br 140 (br 153 (k 6 13 0x32d3919657955304c983aac41cbfaaacb4fd4ca4a7ea1ac2aa93fac9592c45aeaed5c86eec786ce6c5d992aba9896ac5594f6beb716e5587335d2b5a95535d2b5798e66b3c35d829c996db) (br 90 (k 8 20 0x2a69b1ac7d23c2a69d36f3ac69455669a66b0a9e9c4a2a728dac695a0c5b9536392e950aac1cd5a9ac76d272b1976dd15336d6e54d5f6a8db58d5f8dcdc6794969c41a57775b8b6adcb354c5baaccfab8b733c732bc58d63774b95519ac983820d62cf13f530bb58adcb9906afb6daf6b11b4e6be2ecb7a992b6795f46d396d84ad9e59ddda755c3d95e95976b741c3588da5caf2ed625bb5cdbb5efc4e5554f6be559374fdb657d3f6785da5cd94c6a62ee9755c484dbb692a25efeb7192aac1c5b9b6d7b5ec48384f6aeafdacc1cacbb5b8b727caf58d562bf6b4fd9e6de8c4e45ba7cb5cfd2b4df5a1074f96e3dd7cafa7edb63f7e26ec5aff435bc2dd078d9026cd7d6bcd8dd364256b72accfa68fa6e97ab1137a68fa5e9badb48483b36ee1925db52aaac74d1495bd0c6baaa64c1ea795) (k 6 11 0x9755cd741c9e93a1771534d2b66890a8b5357daa27cc94e5ba35c6a8dac109d8aa56af37483b36d65acd7121b5b3cb736f460bb8a9a695b34dd3172a99))) (k 8 16 0x2b25ba75692f4c54c4cd1323569e266db44e7220f5f36c6de6d531ab91aca625ad4341d392d533b4b749e90725cc76795627a5cd7d6e2ec8ba9953a7b4c9885dad42d4f665dac226b5378b653d06db0d54194f5e56bb9d4ccf05dadc3d916cf5a9aa9719a55d27323075aaaeaa2ae678abb19735a555a9dada3155a9ac693de44f8ab49d5e6395364555679b733083b2e93d56a66392627c8f2bd2731db63559e554c9c8d3dba2d5430d5bcd4c67d3da72129a0bba99b779b0a62d18a1ad57718250ef35390cdc36ccd5a8a9d84dd99a9e06aae75350f2e63dac6bd3e432d))))))))))
  · exact (br 107
(br 155
(br 130 (br 159 (k 6 14 0x507071b4c4a0b07194b5130c659946c18b609f518c25cc6cf6364a32bd3646c632bd76a589aa829cc6d312869cb071916ab1c4db77724c5355795936ad9b689d7c8ca5aa8ab753) (br 87 (k 7 14 0x569473b4ac2d4995c98e9f2575f54c5da7616aa31bd3d8da5696a22465214e444972d114d8da965dabf09177418a851c6cbb4ad2d45511528b550662b711246d2e96a6288a42172b74462adb03793eb35dd4d8da5a988d58aa570b) (k 8 20 0x11b446764ec834eb66c19ec41b6d471b6870b75aa9cb342c932368892685b64c714d5dc6f264a7bf94d444889ab3b0d59ddfc46cd5b7e7cbfb078f5b90e4981727b26636a69aa56dfe1642d21a99fc629664b91a2e53212f4754e12294b12cc97234ada086d93b3d93242c6c8da86ad113a6919325098a84ec653d52a62b72322b57244d8a5bce44556ea3aa6d55a84dadc9da8285c6c85265116c85fd774ecf62d4992554942c6ca0a12a35bd1163a7c84ac2a0a225d45b9aa88d8c5b981505456aa745d96f098c9570b731cd52ee2b092af639591544c5646f6898f1196d7cab8db51e720db4e5472d4ad313662218c4f8ae318de506eea6cecdb8d86acee2a0978dad5154c6174f))) (br 138 (k 8 19 0x26ab54a5aaa19ed2b26d111435a94e2a31b5fd438493f2bd6d576522575758543157576564dab729af9135d48752c9531459e565d90e89a97294f69a5bcaf2ed3f2b75fa08bd0de2795e4fa852d34e22b711129c1a23e94ea3baa429ed3cf613ede1ec572f860d5d1150ebe28d5e50c89c6cde1795756aa7a831b1724494226aa0ad63262b54a74453e2d4a7504345426994d50d295aabc9885a9bda2ae86fa094e51dbc4f95750d6a205a37f2275f5bcec608b529e6aa68afd0e822bca7344afb0676ab86094f35429412167227e57ad53b2774d0c72a53e57a7f413463613e4c68255e76237194a4a94c66ab50b52a53e835ba22db1b63449521d6736d0a57ca753c5a98eaf609674f4db8885c9a2af5bd4f29b3d12f6721dab0b) (br 132 (k 7 14 0x17656d7cf727a6a7eb750c8cc6d470b79495b9a9294654d4e511a39118590b4ecb48889e9825dc4535a9935305115b9434e44bc6c50e6b77304b7a393d4b4c185b14a38f68593e5b84bcd50b8c95f1799aab7534a547344a2aaa56c2d6ad5) (k 8 18 0x98a9e68cb54525b4325ad52f22beb6162b5b785c91264d74991132ed6b798d8aaad5aa36eaea7cd446d439aa8a3049da5dab4111b29a68b167a5354529ad16a846ca3304d550d6a50d5f871aa60e8ca796814d3da7c7f2bd6b2d3149eb442bd6a53b049907f2cc975a8af68b56162be2d34d3168e1834dc1a7a4fc36696a2d34a6ab2a289fa39b69fc6d610d95169a5ed0ef2b50b754ca1b6d65236a6a87474f56a5965a55d1b5ed7427eb755cc15aa9e6a1478daaea197b355349ea9a60a7290b56831916aaba866c868d0d4d96a7a2c32d16b355189ea9ab5345332672d6a9352ead555d3990a1729142698908db54d7b4f15e2155ad104f96f6556ccc4fa9e99a965a4a8bd2666a19250d3c36e5a27e8b330db96a7a90b458a11a8c92ed126a7d28ebbccdab11))))
(br 147
(br 105 (k 6 13 0x2731d44415f199e886dbd5f2bd624f5834352a90cec1ed6f530c14fcb38ea5b4753c9f8b62593b3d8d644488ced2128688aae5bd1e5645a4c2371d9ea5a988abb051b86a230b) (br 140 (k 7 15 0x53aff8f4795e63ede25e7e1ed795053daf8a0b051146cde99cec5652144e5629e774715e9fa5628c836ad2baf8f68d8908f28f2cc286a7b7a922ec7bbf95e6f07bb3b46bfa0c51d7d3f9d829c6641aec3b1067ba9adc504712e5134a5aa1733b62860cee1a8884b16c6b62c8b2cf2b8eb3c3051b34653ced11968c12673b4458a4e4b7444bd8e91146e1adb) (k 8 16 0xa2a726cc746d8c598a56346264d488911a1b14d58486da271129e84b54b729f1b868b114958ace16c976dd0e3b2d2124d4afa9f571539aa774d166304d9569522a4fa36d1a44d4b1113a56adc9aa771b868db565134857a57d674843054536622182849b35551465a6a36b98a3afc3428d9e9fd0e3a2528ea4284a8d8ac910b9694d46d3d4ae6a3450b6a861ec26ad9cb146ca48a3aaae6172cf2dcb31a2a4b374da0d0c8498e276c1b0a869a9aa3554319e859b74da0cf63a9894d4e4d52f5454d4a1a726a96e33cdba3aa685d557323a98ad29ab2642b5)))
(br 159
(br 105
(k 8 16 0x4ac3f8b65398c3fe2c898eebb1354a531434af8de0d4b1438d9ec5a9325698f5de36504b52fe4351d299fc8ea9c476d261efe8f23a86a0a475154370e775bcecc78a088f8e8913dc154b23b3d11d318f69509d2249518c732794e57ac56f6b0a1c75354b48ea83292af134356f5f04aa76a5c750d5bd4c9da729aa62414a58c97a94a5a16c631ccc12ce3b4711350e3a8694d55c4ecfa1fc955a92ca9a76a08b1256d67b5b96b2d4a0a9f3b1359ea522d5418cd1e364d5311438ecad130b35ac65329f21a8ea2a17a4a9f4d129d6e4a5314d52d2871d4155a13a44adcc1254ad2953293)
(br 130
(br 93 (k 6 11 0x61daf04c95a47b98b663f5e5df0edb57c8dd1c5194e4d8be5794d2756315e47b98a4afead94e204a52fe1cb64b51d25696d255b29aabc4ebeb7) (br 108 (k 6 11 0x16b5f534282b74f6328ace4276b78ca9e89a1b3516a9cc7412b3dad48b2569ac26beb5aa74323a9ca269aa6416ca0d2e8eb5a765ad3b16cf71b) (br 87 (k 7 18 0x4ad0d4549eaceb0aaaa7a9296867dad77a1915989772374795a1b4b12b8da8659f0c9c8475b8c652d3ea991b4c5b7af11b1ac8b67a8e4751926b1b6d93928286cd5314b56f732921aa56a876d25696a1b492e48f5f16e679b69d8d65ad474ee36332364da76499b697) (br 78 (k 7 17 0x14c7f13d6e45a84a7294ad142b13141f4a73cae41e4fa1ec9336e12a79165396c6d99e2e5328494ec923446f061735f2588da56458b6c3abea1a8c38b5495ad6ad6789f1ac9ba989ac6d2b226959375f2576b54cf62b51b356760e64b2963b16c4ad5b4eebe2775f2d96bb99ec9b5b8a4a771b27b1547489cc5b6b5) (br 75 (k 6 11 0x6c28f060d96c8d9ac8b15f356763069ea3acf8d9ecbb88ec6cd567a8e630f645a8660c631ed3b8d9aa9f19e9d8b635a4c4b51d5182667a68ad4c98d9354c52d44d5adb) (br 72 (k 6 9 0x2dca35fd3955c2de569da726ac550d2860ed431f4a39cc649d9b633c8e60c631ed3b36cb65aee71b) (k 8 16 0x1664f9b65b9930914246c545dd6b8d87318db6358861665394639a046d96e9914639a348e2e74708f2363695b3c4a94edb2d9394d49cc74a4ada5cc646ac4ebe1cd4357c9b08f1cc9b8de0d6b137534ec4dadc4c94e4db6e96b512d47519266862542dd6a8f266724e52d13e4dad5aa0b7c1ad69d9b74b0f69d9b65b5ce36792a62dd53b592b08de0d535ad9e9d96e6dad69633c9b36d4b6bc8e11acf52d3b36c9b2d82de5696d3539232d5af9fc0fab75092a4c94a538795c95a424996491a23298934509736d2325c9a27d2b498ebc5df0e5ce8e679b65b13589a3a136b727cdb8cd7cc191b1aed6a9a761cd3e6dd2d6a85236018c9258b952ea625a8ea8c8f226ad2725066b1b6d8c609ca637351ddd5f16a568ada9abe9f3d842ab4a72e5261aa628b6a3296c3c6d9e8b)))))))
(br 134 (k 6 12 0x2ed4913b15e971e52667b0467c6c95a968982f8ae4ba969313c89b3d82182cf8db244a51d3889abf94e534c11523f9224ea544aa6652c7511d4e6898aa364adc33c9f4b8a3a76d5469932d) (br 140 (br 75 (k 6 12 0x7d5a92d4f54a2eedb27ccfa1a8c4089e22c81678c6a389db15154983ead489b15b6c105b69ab530485294899629d9aa7a4ed4127ca0a26db8ac6c172b128d3d3d93d3188b4993ed5) (br 165 (k 7 13 0x14757c4e51b67827edaa4ce54dafe0c4ca866aa361aa5899253cd54167dac608cf6a9375313e4d541346364293227c8f26daa60cec29546609b2305664d8c12d8ca02ca709d2fa7c1b16ca3935507065244bb59cc2f4b639aa69b5a992b71433c8ca264a52f54250d1a28ca16aa4c26b1b4e543136b694f4d4f4a19832d5a91a3063a5e8b95258adb) (br 185 (k 7 20 0x1435c91aa33549b1135dadc1c4b945b3ca1b6c2d5463c835572579664699262a8cb1b58d64da360b54f962899ec9b0d5285463ca271b5ba8e1ac28e6a9ea531b6784b5435acd5412351d0b59aa8246c54bd6d91c588a34f862a8caf305b63585a8f2b751d76227772936b36e363305ba378f16e60dddb611e3f96edb4749baf8712e4db0c99aa531b678b0b6cd526e8e5b) (k 8 18 0x5a8cb3547458b54454bd9caae474bd608c4a8e50ac53d142a36adb44ed6e2ed3b1447919aea5b5b69e97c1c4bb6a932608bb5b8991e5751948d2fe8c4ed466a9826796e58db65dae44e70662d3bb3ab2359b69ed24b0b264acbb36e9aabc4c27485356925ca26134b944cf2328c13551a6482c4e46d97b438e91d1474d6a8db44e2a44d479e9294d53b0f64db2e5da57831ac4e4d554d46b5a87750e250972a491ab1286db172a4cf44eec2a6b26abc4ebe26b432bf2b0b9af963a309dd35456aa5a8e9b69ed2513eb94716f5718b68d2bafce45aeb2a4b22ba92b26d629e8afcec8b89b54aca6b4346f862c57536d3d28f13306ba9b69e97589d7f5e47051962b715d779d88ea7ab7a38b746c8f6d8abcec8b46d8b67847656b711d44e56cf113ab941b0a733b31689a86dbaf85b9b7471396dd7f5e5b)))) (k 8 18 0xa58a5cb56a16b4b4b5598ace55705cad6beacac22b6b38c936d6b61697398ea9a9997733d595a66215398a931d96d0c16e6dce5495563a96cf4af8af96aa09638359d3d52d4335460d936b8ecaca191d9c95a60ac2a485aaa26cd0cd527b390dba1a6315a58d54c6d2a094b2968ea935f2db534f65b290b5325825b9aa3566a52551296344b5a094b54e5b390bb3068296a92d58ec4c989295dc2dd6b475ac23ab39623fad6633b0c7d0d6adb14198a524767a792766da36962eedb23b6b2dc98d045066294a36e651cdb263414b94112e2d31350ee651d6b36e971d64c6c89aaa9686796eb7a873d5245dd5fa1a926ad552b062982db57d53a1cb63a0c5305b72d16e678c596cf52b9491d4551b4b55311b2dd8a56cd48ecad13648ad26a8ed554f5268309)))))
(br 167
(br 134 (k 7 12 0x4ed411b69da571112ea493e525b65059e564a99dc6c99a929aa629692b4ee9aab94712ac1a433b42d2b888a4cc4526973b2772d4ae36c90d13246db1cd98d93b2bf2b366224b485245ab0518290a5a30656ab9312da5defea4cee36d3) (br 149 (k 7 14 0x14111b578af4e7466c98f0507b0fd2a8db252d0b531e0a90d6c1bc964850531b062bc6f4989caae88a2a9f2bc8aa226f9d92160d0524c478df3b2d864d0d5785e1c828d5535438e84fce42e60ad53062a18e519736711557a12639b3050b931e0a2e6cf2d88d7c4850b56a2a4753b42d828db4c4e6bebbb074b) (br 152 (k 7 14 0x2b6a6ced5705ac76773908eae65ab4a96a0d0c3263aa28db106689733b968b9525a6aca9a2b69ead585a0c6c1435ad2c46d6b691435ad05558e9555358aa2c2c18a5ac752d9caae2b436e4391a192150e170513b27cb9a189ea96679733b56e369996115b2e6969e90f1b85c542f4ad314db9690baa88acee0b11) (br 164 (k 5 12 0xd9534545458da9b1d10534ca98dce446e3b094453518b214cc20b47566372d) (br 161 (k 8 18 0x1a72152e82485455467a52cc2d06731d23ac53545cd4b90942485a652d5fd0a9b3528eafccc616c2d0a72a8a9a2a4b917260b24d3356432d14b16669a9b3b90a8a9e867c767233d4d9a94d1ab2196c149e9aa9c9772cd4d9aa665b57f29e5b091095a9924e4d982c2c283212a26ccf4b0a7b3982890cf69aa285cd04c95ccbbd2c9db4e3a5b57f28e9dae65a4e6131b1464aa964d94b5ec9adac7b46d9e4f4b933caaa5ac1484d519e299264793eaf8b6a39d89ca771b484d585c542e67a6da424b55f59c6f648b92bd5f3660b11) (k 7 15 0x3552d48490a0b574444856a8483d99e5ccee2a0b933e73471ec67dacdb13e30e41b1cde6dcee0a59433e23474ed410b95b6771528e88c865a5ac90cee9627ca689f3062a969695463a909733b69c6c56cb99c82d74b54d6a2d5a660ce48dd063a0d3275666796b1d16ac13161234c5a97a62a3cabb042e60ad58a89cd2d5522b4190a230b06dc465b33))))))
(br 175
(br 171 (k 8 14 0xa4976a5d0d3b192272a52734d08f3d9aa22d63273094fc5442546cf82867c168e34d192d6764f50585cac4ae2a888a1cf4a1c542dd6a5d982d58c88ca27156493b3445ba2242582c98690d425452d5a7292ba26c7b2ed4b8c91984a229482a4cf30612b5b24d315952e32828a5ade2ab5958b557677350265063fadc259164da7c182a32ce76b5a56cf8c92b465131fd9213eaaa7b194ac9e8a34fa77152771336d6b33) (k 8 15 0x26a629aa56d3b27699d9d3d8ed0c16a69b05438e8b5235aa96cac4e4cfa196150e570523a2b32b1634267b4396a9259d756494325a56e132b829595d667110d14267a20b2d4e45ee72a2cf63a59d59416570b067dad452d769615932d699a177f6a9834f50588969684db4149ea96829670b4ce72256a097a1f90b36d3e67ae4cc9225edfc48a8349a19394453d50ca5ada96cae9b191824ed6e5d5834f559889aa30682829092c76b1a2aea67115265b0d21a82ade4d467c7509435822ed3336d875b91934d058889f5bcb193a84c64a12569dc15ab13))
(br 179
(br 163 (k 8 18 0xd320c8d946a1a22c7119d79194173644cc7a58b76988327dfc6d94bbf8a737a5c27689a568f16e6dc6ca3d78c1256b7355115fc5999282c6ca3cd85d8674342d33b98b7354a327695c6e962370516eb52f5a62226aa36a196e6f236d31788dafea19bc34cdea5a673b42c9f6f14e379064697f4b94b95a8669820e324654220d7382a5a5dda6c99b44da964356c5cc8382a822f5a68908328e3288a1aa50712556ac15b88dd2c4349560a5db6af296b7b36ad9b636d7b9985ab360d5304b74cc614194e37c6521a5abc6aa22569464b4d66da5c9694699a976f9d8b5a2cdb5ce8622c56f5eaf52e56cf) (k 7 13 0x3dcec34e7699adcdb60d0b02dc509ee768d9b685a0d1e2aa86a32232a0cecf66da3d2e21a5aa0a8f69e3c2dc7f34c99d2e764cdb68589f6f1211023552e62c64305398aa9a88cc48caab0d9d84bc654141485a0b4ba186da9753077259b659ced1199a56cf))
(br 183
(br 171 (k 8 17 0x13b36d0b2325aaaa8590da092b42e0acf2566da16506768f26690a8ea19434c4a1c550d4ac5ad532a69f5ac64a1a6295a2aa19a88cccd1b485614c50d44e764843fad653a764f9166dad49db64c782a174b09da169fa591c21b21584b5c66764867a20a88e5d1328286992a6a428ca231b98931465bf21cd189eade9d8f23377347474ee6a4443ca1212cbb424feb721e664551123288a1b3b42d9e832363069f23c84b3d4351e6a51e677310527685c36564166209f2c56a5e983194248494e9daa70d20a5ec466ad3) (k 8 15 0x464b5315094f50d13b4d49daab2d47d34898d3414cf47c4495906a5a262972b5353b16a829771347847cad134cf2623237c2efed505250d67ced2b44c8724daa29b1932489a42b56089f20d7388a8c8ca1a88a9252e4296831535356c319446664250d20a475a71116ad50bb6a9a76b95adc106c08d942581b6c65615266a465499682d582b728caf5dc479165195ea510e57acc6994a59a7c1166fcd96d254b9a5b3e564648ca932d1664146f52d9e6dcf6fe16a4485a97a8ea7b4d6986aad54a9f28cc136c4151e4393ecf89c6c2ce161754f5054f99f872384ed6a64c848ccf490dd442d6a18c4b4ed7705131858b712d77733788d285051875bad446aea6489b22ca72cd6a5cc4b4ed764458e6f2d90925a8ec151b2553d5d5a743))
(br 187
(br 171 (k 8 18 0x11915b8da8ea5cc44170ea59a7431a71310d69a972b1318d93699869cad4b226a1a531b26e8ea99134cdb79f30e54cdb4cee6414bd435a7bf33eaaa324154b34c6de7e26998d352e57af1199da6a8da9224cdb89a661b6a5d0d131a6a5cec6dccd3e266b724c45a669f42cbf7f20a485330a5a425cad6369dcd446d4643a431510b41972c526a85c1632ad91942d21aaa925051961c98a6b052174ba19194161a5550552e56cf) (br 103 (k 7 13 0x1bc83146b5a3654d2ca1a32232adc6c8dac7434c56a4ea1a464c5232d543582435529714346e3a86828e26a1ce53182e1c1aa8ed2d0d5652136e32116359b7194c5294ac4d632b0ab6a1c6c98a871d4256a50ccdcae0aaf) (br 191 (k 6 14 0x46d434e4a54cc868d646d431e5161cc6b6da5c4c946c710b4a45e56ba5ced335cc99d0e32566c2aaab64ce924a61aaf) (br 199 (k 6 12 0x4720c8734c97146c7256a5ae6419436994346d2e13abc2dd5ea5ae66392e2d8bc16a53a828325d4b286d3578fca1a964650d4b98e25d7320d4b5797c2769f8d91121e8618d3b52d6e6f) (k 7 20 0x415312cc28ca90fd2c44d0d8da0cb5a864da365bb4cc722664d166da5c6da368589ca236d6d5a3222b929f5e535119886dab319b0aaab9ab6a48d316e49d2e5625d5534e8646cb786abc239066392e25c835cc95d2d412866dad55e5f0459b4a55a9b26392e554b724d4b56c8ca1a8debd5e6f)))))
(br 191
(br 163 (br 103 (k 7 13 0x1430c39a357243339d91625c8d294af435b64d50d66c6f8dc644ee1ab9a928ca86c921ad1ad625c5b8da665b53b5ce872d2124d435883278b6d54749caaf3325a9a8571b8c83702b65d465b93c9789d2c9ca6a16a57ce5214b5358da8705) (br 79 (k 7 19 0x5aa0b3d4343e9aa94c652d525432526a86ac6513d7a2444d214a52d5a932998a74cd12352125aa6623689ebd12512d6ae95d448a38509ea274b5ce9a5770a271a79319282a5a464c9415125f25a44d6cc0a52b594346d131e5163551125a64c6cd6117436da5c16b6aad45a9b38716ac7a176916b7926aa6d74a74ce32868b529e0aa52aa4b97252c6f25c90a22968a65b94ed39e896b4c97a4a1ab3) (k 8 18 0x1432bc1a6c12be77af64ca1a1a89d6c8913b64e3282a5286a6689a94a58b66497cb311a8e97a8296a64b6c2d860a9cd134c4191a0536a95ad150cdb4b9a625cd34cabe76464a189a4c1aa8294b398ca224f6364f6425b5211826aad259cf65a5e5a361e76b0911182598bf1d416b6466aa1a682cf490a7b2d4ee924b4c9868414b68fa1c2c5da768996b0ccbdb06a5ced335796615f3b44d2614a86a0ac726c63b4c2d4ad698dc1f860cf63686973a1abe166f))) (k 7 17 0x1fd2ecd9a6c388cac2adaaa34e8689919d1ad4a72324bccd3f3b31e4fa4c52cd316a94e1c990d390a52d19d93b99adc6493ba58a1c6d138291edb276a193b50d3e4ed2950f1f0b13b526428da2a18f2dd6a84a6b3d56485c849da16b1099d2d9b61e76c1a8e32464a5a33156488cced1b86a0acf))
(br 171
(br 103 (k 7 16 0x276a1a7aa6a6b154ac9dc6ca4a570b09acf561555318ad048aa570944428cb13eab241ae6a182656290ad42356a971495a93341a7450a922f92e4ed06a36a8b526b3d21c609ab2114b306764b906c1a8e2a32f3b42c90d24b962c6413b312e5194ae2a5688aa23434ad1962b246493aa0ae62333b42d0629cc518262b252e25d7354c34a58a1a1b354f636858cda8daf0a3cde3d0b5ae5705) (k 8 17 0xdb0b78ca0a4ec7b5aa166d96c2971362e321ed6a85a0c9587b2b6b4d048d11a939da8ea990585b4ca1841c64d33da8e6da5c1318cad5098da6650c69cac9b2b6529671ba38a3c6f064cea652c8dc15b64a494a2b394ae1632498c151968d2b12b5c94eada2612c6aa2cb326c9321c8f4b1318aaaa88a1a276b596fa365e328588d9aa45d2e268327650da356c7b5ae36459b646d1185a5c44d2b8297a29d0954e1ad3c7836e36a9a6685a0c6da16972768dab650519a18834670e89a578f0b7829115ea1ad3df834e5652d9b8d93699d1cdb54c95c2c88a2a4f642aa9112b71b9893b8c90525290a374b098ad5211ed473b34e264661621645a2643b4d4b95e3f5e9f0db8daa699a1695825d3e56da73b010cd3259369f9d926ad90f4b13d8da22db54c82a322769fa58b6415a71342ca5caf1e7f))
(br 103 (br 207 (k 7 16 0x2d52d1ab1912b50eaa29b134ac5ac6e9650d2b969438cc748c9aa8da5b0d1434b933418b5c6d4d4e697351924ba331108da232b44d872d89aa63132372ba5860e3ab2c6d6b52c7729d2b2cc8b379064b95f05) (br 199 (k 6 10 0x142a31465bad5431bc832225d67628cb58d8db22e87872a496a0a8cb0e2568cc6e96b9906af27a8c95b4f63646cdb4ee8697) (k 8 19 0x2dc8323c5b2124e509b6846c1943a0a8c4251a5090612aad27695966d550cb75a8f24f12b44d095aa14418de8b0b6a191614264906a327a4444da38da76a18a5b54b710e2d916a320c9e9d25620cc984a422849923495294c9314a73c889a760b68f27e36a1e1d6a324c3a36b542837906b545836e278750d3a1f18a418de28c51a3d1a2325cb544585f23d4653c75095a853c745bc359216a64906a329c9ec121aa914214f134c56a42916488c9609523712d5682dc1562538ad28c8294b9ea5aa492d8cc6c8da66d5236b59b69dd0d6a354ad4e96b0b98ca7b1b4cc8d88f6dc4d43608d544446d9258c355297232466d64f4cdc64b6b22bca7b4b8dae664d739989761d73a18c1ab7af1972df06bdd2e56af))) (br 87 (k 8 16 0x534a58b7379a72b1095bc457542c436b652d9b95c6c4894690ab636d2e64d3125f8629ca3b984aadb8758d5b70d73379a7433266d94964d0d85a360db8ca0a5986f24cdb19e1dc31b64f9269734e865ad1b4cf4606f25e8686cb51b24355216d3ad84152185e1cc3a4c8892685b4d4b95e7cb59432565d94d932df0e67f862d4a1506b6d18859365d9b7432765d94c8f46d2e16f31555494353d56d0646d432165b95b8de7da6b9efc5146dce63296a5288a42ada7a86890ab4c1355111826a91e88c650d8585a95269a5b3d082e156963edab086da0ac7db561d18c14f573198d8a3436664146b1e4a34858316a9525b5b2e48db4c8dd2e57af) (br 79 (br 215 (k 6 12 0x11d4857327688a132b435194c456e36971138da62c7146a58d66d88f5aca3446562b5118596e464a6ac7132d72b64d8527b5b2cc8ca1a88a963664e679f) (k 7 20 0xb551886472e68334ca5946535435a86aad4de418a52245690eb36993c36e865190d68e369715b44d438da6288b1c96a0a2a5125aca32de6259861c9b368be5994ae189eb521649a148b24442f0e9d31cde28c89dacb72d6d52b695a26b5c6e9614b89d348ca1aa54c50611695c850b44c5ec442156a449325994b1b236b76985350c458d7113546da8d2f9f)) (k 6 14 0x1165a96c83112d313b0c3a12b55b98cb616e6354d3b69906304836da164f0b64185b9b68596cd320c9f9f10b36e362d4d3a1a22c71aa88a32a1a620fdb697))))))))))))))
(br 103
(br 147
(br 140
(br 142 (k 8 18 0x15635ae64bd155d4b45a8a3a86aad74b55a52a868956689d6958ac1282ada5a9d9534ed7714e5cb0687751871ad5d51cde51d564b8aea82950faaa92ab50dbaeb15834d1b62ba95d9c25d6a3058adb4f69a4f71216a4eabb4dba8a392f3b62cab4ac86b6e86b70d13a8aa674b92c449972a1cf56a2b65cad4fa2749e9b6b716e8f13ac12652a2b6559b6371b73b1ac28e64d6d466ded4b96294736cc923dbb392f6958b0a7333506fa1ad4328c3f154974993950ccd4f68e1ecab4ad6ed52865baea9e9b660b2cbc89d5d4db2eacdae9454e43368b3b51e662ea9d5752d36da311) (k 8 16 0x1475553920cc919a9e91b868c96ede45e4a53352d2d5824356e9ca9cbaac25a98a3065a6e9aa56cd5376728da7b090a6b75551626ecb67229aceaeaa1cb50d5b9398d92b6ab4451d8251daa9cccc19295a8ec15161a3165a0f75d1a32d6e8a294ac94ad4728f89669336ac44a693d8da8a059b3b5d8daaeb0acaa2d1c649b6a38b355e8a51636479794ae9b39121a3a5664b2dba4ac32cea2ca563e99b554e4dd534a3cf5ab410a55559a6aa8a968b23371a5a8a2b148da22cd6352223688982cd08d6099b0d3159329))
(br 134 (br 105 (k 6 13 0x13550cab98e7d16264a2c306d25152131ef242d2fd18b7ca8c7bea9e5a70e6e94f96a9c9da9ab096e2b51d4adaa4ee3709) (br 110 (k 7 13 0xb15248928c2be5a62a1462963211970904c91284a8e8e41ac6958449424aaac8729d929d057a648523e5e2bcb3156c9888c942636cd06693a96a9cb3106af8895f36d0b5ce5e2be36c725e65853916cb1424aa8d924ed4346e56a9) (br 150 (k 6 9 0xb290aa314a3a8a331d4e28c4e96c6d1fd175d15a4ee564bd114187929ca931d92d116544cd58891b97d3c4ed4f526c309) (k 8 19 0x4a94a9ab049d197090a52b5323fa6aa784694ac114aa9b4a5c29d9a849164e92e274a56089554aac84a8a4e89d0daa3234ad294471465b94e529bc52aad8244489cbd4346d9a12a43a4289a5d53af19a155a7aba84a0c476089d4b888b34c155e94274a94c8a9458ad2f2c1514bcab29d2a54e4a4a7152908a7608c123da6662a49d6894d32d1b84e6c6689d4c582304cd25f214a454a8a66983699982953abcb1b55316ba15652aa5a284e442a52a426ca5298a242a9346bbac2c129a65c245dd6197a86cdaae1c4451b668a52f295608256ea52acf69564cd425522b46d33475256437d15d6096150d9a12a85aa4d7acf3353cd1575452ae42e5ea1b36d284dccb0a6a6394f2934554911264ad5855746d9a35eb3ccca4d3c94a935d6094d55e135f)))) (br 132 (k 8 14 0x292aaa72a089dabf39506ce66a42dd3063559a15ad390962504d32c6371d1aa5b99628ccd51d4f88865b74adc49624ed0b50442eab592c6732d292aacd45054d155a6c751b4e56a2c31d4e48d6994a2b655d54a4d04b091ac146d9a6285aa054729456a3a56e8e95c6c5695e8da9a8eb2d396e88595aa39bb3996cf45353daa856d55395853d27b410ad596ab354465a05a90a9a9ed5b56d351b4459a4d52d0ab56997551f4d16a84a65a649aa9ea8f394451b628d331c6599263d05bb13) (br 142 (br 158 (k 7 13 0x97da5714d45cc84252a6ad6eac68bab4aa69aab5b48a7acf431b74d90aa24a549668796c4916056954543412beaa9392e499bc858ad70e524831c4a4de4de3e9164e5434bd4e50d2fa791b50c94a934da0b4ca8ad29094929eafce49c99721336fa5a5815d4b91e54548457e9f39a39491645aa42b4ce4b96da6add) (k 8 16 0x18f25aa8a434714669b24556925c98ac12ce90adc16a90b76d22ef472dc68d869259d21c4972d52ce90b2c6e967aa95d334d12e65a69c44969ba37562374b1cd9a618a6ed7cd366c6c556a290895356726398255549668a72b591344aed24b92b612e9534545949322c721575454fe9225d3f5cd545ba8eaadcd6a344b95245692136d2f5a8aead5821ed2b6389519455ab456a859b5564856a9c65b44c51935b18eb909793aad314b95a92f6886dd1d2faea83499697d1b5412826d96297a4448ae6bea929cd1468a92a0cb4998c9524b9aa8b7d1d8f36cc9a0c8461d732ccab539164869e556822552199b34484ba2594951cdec783d956ad28c792e5b6b53364bb1dba15b5a98f55374378c767e8e5bac496aaa6eb342ee63a54b9aa9bb211425ba22a39559dcbda743)) (k 8 18 0x4c53d2822d67a9884cd2b42d5a9ed3531226aa2829ed5545a19554c54197b3415a5cd0556554b92d84ad04de3c8b5468b54b89ed049eab689d549eae5a6d510b4bd35326aac514142d3556945c489ccf5494c6ea50531ab93b4d5136a895d04a0c2d965749ee1cd11a2d516a192ad4e6aa4799651c6f6aa9a2e67b41a18a38cbaaa8a69d0e5edd13551531668a1abcc925cb915557a1495a26a1b1c6d04ad94a5356ba29f391e6aa9ab02ba8aacad13a8a74b3a664e68650e9a89a44aaafabaa9a89a6b210a5315655ce8689885ad35d53d5f959475252b9ab35ba112acd94d5091a7a5e859f498851b74c521ccd95a2c156db2bd5a50d354adbaa712f314d5a18a5314d51ab5995a26d19684ad2144dbaa29494c59a6ad746eaaa9ade5a711)))))
(br 151
(br 144
(br 134 (k 7 17 0xad27c5391a2dcb7050cd22cc115a5b98a4599a609644593a60ddc2d08d53b1c95c3b2415ed12166d99657a9f0e19b7411aa727cc52b4b7648a3872b12dca396eaf31e0a2c4c52bdba832eeab86e2b9413b92d3254717c775dcaf0dc6495d162a49d5dc44abda25b856d54a39926d96f414c89d53aac649112dd4354d6b14596cecab5382d2c516d3) (br 152 (k 7 13 0x51ca72b4cd0b751e96554b91735941ad44756a7919a8aa3a8d0b78aa3b8726b690d12d63aa2a2a628ad6691d4d4d1b4b24a2a6a8aad2d3159aaad20461e8af4b2acd30cb2aeaabae1c9ada54e27254a3d1b2b56add085ad74b0cc5b15a5b916d320cab5388715a51996a7a78ad314b95a8ad235a305) (br 164 (k 6 9 0x42d6b5516aa794edd11655c14a69bb410ab8896aac9922bd6f4b20aa69aa5563a6eb4c325056591d4b5b69d8b3abc369ab774ed8b5598b192872dc43b1e965ad2b2534b4eda743) (k 8 17 0x2d52b2644147132c5aa0b4b2eea594eaba1b4429d66628c717758d1d51d59239470fe1c4794eab34e86dd14582935a08c765e966994b474d3a86a2a730550657790b532696699ba5360aa09050b5325875396e2d58e29f4f4b16eab34e876d1333465aa0a0a19d3b2bd77559a615a62c14dd34c66947325bb4195d9c5656b51d6a2b4c53356b648a6b44a78296b2d5ba1aa3d6a48b2e4892b4dd698b72ef47a08648f246a5a6ea1cb703d99647c394bbba9c68a9643b1cb5d1c5b94e5c44b2e2afa3aac5396e6396bcba8ed3a1d545a992a0a0a3746494f41415561ab55224ad375a631d57a590b4ecc394e63d2ca5a76d30cec38bb959d5a169dad667b38ae5c5bf62d9f53aae874f))))
(br 134
(br 105 (k 6 11 0x16755cc72d2ac931648b71fd6731d57a09f4ab87d3058f4f2c620caf53d05506564b4c755e7615aa49070b4eed655a9c3390e3054e8b) (br 130 (k 6 10 0x169325492f2a4a5a8531c4396e539496395e5265a9d141bca62888adb491d46e92224a52b51b64b34a293353ca79aaaa9e846ab4d5536824cc8b29e924ae62a9) (k 8 15 0x1625995acd514a2aa45bc541d453a7cad238adaf8ad2d87557c9f3c94729cb731c63a35072d0ad6099a5494530569574b3d8e5651cdb294b713ea99489f29cb78a8b1a9f472dca796aac4396e539572dc8729c8d8a8a725229e2a8d0eab48ca9a9f4ab0a322d5653a54558e6598fe4f90e51a955214f352be9688dd05354c62aa94e95f4b429c874d56618556a30951f4a15590e13aab20d4e9946c338955391b43ab59a1064495aab21c4d4ce23a8e43a8c3e95a529062388155a9cb76084aaccc107d2948d2da9c264a31ec691cc7d3045a52d2a8fa8d53a0c4a9a2b763b243c8fe29caf8a88aabcc54287f4cca728eab90e53a8d3a14ebaa74274d1324a553cb464c558e09d558926395e58a647d28f332d220e5aa0b5e36d0b1665bc3956a766843956255466591553b244c94e9f14f50556afcad52dd)))
(br 136
(br 105 (k 6 9 0x1b47f1ba9127a98d5c2bcb96e95a2bd9a9910e375154c8dd2958f6b12d9ea9218d0b9592b1d86ea0b2b2d86355a9c3390e3354e8b) (k 8 14 0x12b2dca715eb1d1d430a1a2698a8c98b053a2973526b3116998d159a2751d23ad12e42e53ab4cc4cd8a89d2b58ac927a4e9523159a27a8996c7b106a5caccb2ad4e2a5392b451a755d18acd3e85c98b432a26693aa2aba89d24459973d9989ec54a92b5a305172628c59994f68863d7c15d4e999a24718f4b19479197a5c145b94eaba18b3a8fa35858d31cd4b129cc167b2d0a757895132af29452a9cc92e4f21a253a66af4294344e5a29c7d4893329cb99335452d23e8e138b32b4c9ab8af5390ea34e93329cafa0a52d4498a27751323690a3092b4f54e99ce44c94e9113e5089159899578c22e73d50d2b53a67150a7a1a6689cb58e0864eaac872b4c72bc8a8ab9aa7a52e56a1a9c89ccc29d92629f59add))
(br 130 (k 8 18 0x139272a315ecb2dc2a46bb59565194a9a8ab6a96e27d973d13e4c593431922750a1e5b12e4c9388d1c485bb12792e6c24f54d376732b03f91e41adc770a3a099fa78a9336665a9a2ddd1ca7558a72d899adca30b55856e2aab7518b721d1e2d4832ad4f6b3d9692d6a7ce42d56e63d8ca0abf3f9588f27ca728c9d65c4c639394c4cd1466ac55024e457ed72b2e88932ca32b54a28cad649393265b0b0b9a08b93156a689454d45ba8f4118a6ece6564ad9761cc3d1d57a7895ad4d122e922d54153cd11392b56e68b4eabdcc8b18e1b549a3a6a3456eb996c3eb4e7b1b0d3525319592d65a96558d112da494b9cad5335b84b6929cad489172d14cc9993f4c65616cd38d996a5d1c964c539524689395aa66b72e91b32ca5996a4d0c4e96a66a2ab4cac68cc5931d) (br 148 (k 7 13 0x1390fb552e4c5344a085aa5ad1234c5335922dcc75deaa2ef552e4c54fd0c575a25c8a699ab5574d1aa8d1a59552e5a72b11a6296d3e99b3116e2d547a58a722da6525479684ab32a4a5698ad42d4639f6575d15a63b44a3996a1ccd924b496d0ca1b2496d254b16b314f5b71d) (br 150 (k 7 15 0x564c48b3374c5aca444594d68b2aa0ce453a7c62b24c38c144ca32dd6a4585bacf5999aba68b2f5518e5393b46e7b4f0a7344b55a5922c2b59cc75492822cf63b08374cbb0b249aaa2b95c45ad263a5861743) (br 142 (k 8 17 0x263692649aa7eb91439fa8b4916e525392dd6a6d931a3d2ca5d7c51a5665a364c533a584c54ecd2d4c76d899b34b5525399ab7452d4e46d8e19bb4caccdb071b52e8e4e456a644e4faa49aaa1ad4a75bb4caf96a689635bd5f5465669a9e4adba2a355614d1c3951a5ae6314a7a6b51b489929cb53454f1a313a4862da4d137672296b51bacd30457d55aea9652e8b4915669a9751a188aa9d494d4306aab495a8a98b5d5e4a4ad45ab4662c9) (br 149 (k 7 11 0x179ac8c7304cd6bd92830aeadca719ac9aaaac4d6c2989679e8b394e99304b7aab4c538af418ae9a2671dca75584394e9aa64d569b7463aae2e67235aba544c52e4d14e59211ec709d4c96ab7698c7574b3d3cb398eb5345bb5f033ddcaf18cab69d4e06e53ddc346da4cedd6e5bcaf60d9b638632ad4f15664b06af4b) (br 158 (k 7 14 0x14a60946a755cb0adc60b1cb3aaeb990655898eb47523571655b62ab392a4ba5c5631475540820ece63aae991563d91eab94663ad42e94665a9eb231e6add156529b65b96729cdb29460cd4b7b1935575714f8ab3045cb6c55942a52dcc2d66ab4116e31cc12deaa2aca722d0b46e7231ca73553ed3) (br 161 (k 6 11 0x8729c62a6a52d6918edd98a9a3445193ab1b768231ca351563a8b24376a237561a0a446e9a661d4b2acd353bae0eab534cc95b8db638a71dcd1545871416eb22c699b85bbd54324a72de96af9a77f) (k 8 14 0xcd099d66729fabaa8b755f34c2acb56e86396f4d3755d689631bac6ce6c3410b730682b49a65de9618e53ad453aac5c5b64094b58e6add34d3e13eb52345c53edd3a850a34c50a1a595d306829d182cd296c39a2aea82298b3aa4c72aca3174cb53b75920c9b69974b2978d2e2548fa5a8db68b0edd5a6733115629da6585790f4a15a8cd574b2505715a551328b5156d33e88d2ba9d5c98a1dcc721dba3342e9712a6d6dd184699f469a2c548a955cc74c9466096eb51ba66d042d53a36cc96eb4461f32b8b5264ad35d98d5426668b255647ad64396b32d4e10669cec6e992c3c6d8e1a735504a514a5a6b3550b96e9d4abacf630d1ba93aa8853aac5d2a5328d9826598ac91596ece6634f)))))))))))
(br 159
(br 134
(k 8 18 0x2dca711ba3aae2b96e53c245996e53c548da521dc572debe11e5bb2d6b46ee60cecb28e4fb5464add56a916e192b72ad527f25a6ea14559468b1674f54f44e1232d1396a2a1136595a4ca36c904764adcb154a5c42d2b659334ae9aa195a4ae3655c8295664adca751a74ac9629e87f6a946569614156e2dcada691d4ad672b4a32dca7a189dd1cb720ab4a5d738dabc1466715c7720b576a8775157355e36cd25ab191aafaaa14da0aaeab95a3a29b1d15646cae3216f3360c6d12a569962549d53a8c53b34b0a371364b041f4c14b8c13b8a2aaf415b9162ae2ca568eb054ed3)
(br 132
(k 8 17 0x1479c8a75b98265a6b1d18b2a4af829bb1b4a49c9972d11e50864cd533474475b55a94a82ce4e20e29759d57ad8c52cc7723c9ca3a82b551b6e85aa8cb73054e14eaf305971905799a60a9d5b32e328ed54535358ea3696d3cc6a9a4153b0c5354b59cc75334b6328dd2496a329da8e8294151cc1167a69bb3b15558676a0cb67251c4652d51d8aaa95b393566a455054f48ca8e4f99256a7b358dc4c23d6ea387f10c6b32cee27694d5cab95c65a26cb91eb716b6aaaf4719aa75583d956d532cb394f3928f1b238b755d4716e53a8e42d5f51d3b4a6aeab2d85baced532c5bace53ce51b3794711e5ba9f1b20a94ce6972b)
(br 130 (k 8 15 0xa72724bc2d2d4ac399621665895f3953c751314ec3d34ada9298a5a89d1ca7a162ae5757147505552ef398ca66988af2ca3dc56569695f2334d5d45aabaa0ce63a1a72b12d8b52c7b36c5a8db51ebaa0ce56189adc4f52b8ea5aa0a660a9ac9575ca732b8a866a2b2b4e6324e466a2a9ccad2d4ce26d5053e7ab59ca8229f39988a7a82aace5354cd6116b31356264e51d95aae4c52b85ab40b3a3aeeb52ee8b5ad4f2b6a7d0672ab8579a63b91eb719c62d1d5753e565b56156d434f56b2b659d066b1b) (br 142 (br 141 (k 6 11 0x16d5e672a88b51fcb128e624c545a48c957cd3a1a7a9716a688db238d3478eeb725618b13ad913a494b3467b47) (br 161 (k 7 15 0x85d2cb136c58e963795652d7334f1ea9a9c36d4e648a723d4f12f1e53ea6afe1c182b55e5874cd4ecb89cb749ca634b5569e52cdb0a63d8e6a72394b146db2b8d1375554646d5153333ddc34d6266a7a771871debe52f2e6d8dbbbaa6b72c6a794bbb8d9abebf67) (k 8 18 0x12eb38b55bc654753d132aa14e5bcae9252e52314dda89295267a2d2aead5454b4c512d5a99aaa98ac10b75a9a2a0b56334d051cb757cad4f44d3da691960b2d3115d29cd1b695d3758abc8a9de430f83b9d755f15d61cb7c5a8e3555fbcdb6325e4a3a96b5304aeabea3a9719b38b9a976d34cdd1ba69de41dccb324a72dcafbc9662df1661d4b57ece62cc14ecaf62c66b625a289aab50b58cd748cb4579a486ad3bbcab65e55ba9a8c64b04d329e9e14f969926e8c529cdd8ca8c629bb69146649b64991e3ba8e36d6eb5988a3ad2afad45a95e59e3252ebed15e4be9b6a3b74a3b4c6e9a6b3d3e7b39))) (br 148 (k 6 12 0x2e45aac26594e689734b4b4d31933115fa5cac46cd532d3e25b47488a68da5291b155152d1828db34c5648af34d4b334c522ad51626299b454ee5719) (br 150 (k 6 14 0x15ed9c642d739584b73546ab45338ca9e22b392b6633b13958676a6c4c98d04a1857a9d6712d3b8ca570b) (br 133 (k 5 11 0x55428c6e578c169c655f5053d04f54e3baaf1535633392fe456729ec6c6095a9ca5625e3731) (k 8 20 0xa2b545652e5ba5614166a2ad53046f57c3257f8ac6e333b1ba69abe5b4454db60eaaafdf55328216e3ecec51982ab99cd58ad34a6b14afa86b0aaea986acee9add5763229e5854fa0c554d22aaeade365368f394f4aaa8a505555354f8aa8695a7b3304e9bb3919ac3d5c648a74fd062a334ada2a8e9ecc43153a6989d505aa3268a28eab8ee538f647ce464adc51d4b25ca34fb556a2d547324d5608c951c9f3559a19729e96af9bb390c164853d35579cc649cac7618a89cd2d7355e9e51e7a58cc12dd5551e625685b55d9ca7aa6ad49cb74d533453d419c94e5b94d64c5531899395c4b73240ee5bddd472c4d59c8ce1a74713a9755d3e5fd931932e3b96eababb4322b3d19256cc63735))))))))
(br 171
(br 167 (k 7 16 0x12109a9b741566424860a283219d8a5d05b35dd3b8589dc8623435244ee430d10536e868691588a773306eced658889ec454d99939445835ae0a4ee1a50d835ac9ccee4331276a5a9228288d8d059e8a0b25632b54d4851198c6c31dba146909624e8ad6694edd5596a59d21aa8bb9494d5394459f29d57092c63317729d565b46e0a43429d0956a37054ed35699594d6972b) (k 8 18 0xb1ab2bbd04aecd6872126a9ece4344a728653b74a5b4e7b3b20aaaa6add9973327699aab3108734d1b82a6b2b2aaa4a82a1ca4a1a7a9da6a99a62237059594194c34a59a66e9413761a9c8a0a0b3d8da921ab9f6cc869ba4860b771bb3b95c244d5298d996212d554d331626497263c14a2ab29ca6299d0466a1b2976d0e32d1b13e16b52d0e5acad434cdaaa9cd4acb02aea8b2923673cf865dfda31aa65982354c169cac34556bda5665d0c5ae6a50e8294c6eee4f5550d59e8a2aaa996694d6ea1a3050d299454355530de49c9f46691e5b982c3a361568d8767725d6a3edac589355355556c976a96e586369cc2460a9c84a36c3b445b66aaacce771928a51495a3705bb8afcad1b2379f1cc34e568da877758eca1a64b2131b22cab4f8828c35d1bb09344a5ccdab11))
(br 175
(br 163 (br 140 (k 8 19 0x94c6d3332cc726663847ad4c532cb32e4479b6c115660996772dc8da86c72f8608ee6396e5f1b94346cc708f2b25e7c46c5b22d6265992598d5475820d62d916b1324b36690946d8e25295a871bd9a1c2c2bfc44d54e567a5ad6bd9b6458a64e57f6581a54711354a6adc96b2d615ad09959394a52d33649b66bdad72b2d75b2f2c793b7f8d96715d6052d5bc9395ab71d26759a1abcbcb46264c12349f1f41c49d08eb35ab56d63551146d39688d52cea5ce4a2c6e12272a32dcb3dae673b1294ee36c093a2751b536122833566d89234d5475823554d4443bc6d9b13) (br 134 (k 6 11 0xcb36e273350d3d192a1cec506bab495260aa284cac44e8288ab2a6aa22c689d04dd4166a326771b21266a3a58543a0ca44ed2b6a8b1a9eacd05354ee365054953d3ba1868a66d527cb6d96232d) (k 8 18 0x1352ba2f3355750559e7265ab71d2733b29e9c9498ecb465ccc5a55d6054fa083455ecfa9f1b11bc1acf8929f7f32ca4aa34d236b7d0e3a505590cda4a82a1c753b96cad3d19a5d5674b53933686a49399eca45a55d546564ae829d8b0d042d251d055d8d9971d9aa7a2c2b54cd51334d194c4c62a0aac9832dabcd2d055653b95ae64cc475aa9dcaece33575544d1516c24b52bad8a1cb57554545aa935475330dd324c7b38d5c192d5554daca0b2ba78aead32b47563545354e529a48c49732d31d3b4d5290c1596ba96a3b2b9e9592e54f26a994a45499a60cccd189c4415a62c6e6a94870c8731d295194fd396e25ad5b5c44968aac45bb8918f7f2ab6115ba495b8ea6a315bb1b9585965694a6a8ec454d4e67b09))) (k 8 19 0x4e63a9d9795853b8d8cb96d0d492228ea6b130a1ccd3b8e9434ee5a3553d4448eab2829ab334ee262ca86a872d4e637874ac4759361d33a194d32cab36c1ee675b52d495053b899434e636182a346d4332cc1abe57770a0c4d112871d5565a475439d84553d8ed0e7209751b27114e4cb50e6642c4e513519967f12651996b5abe57670374834b4a141546d39673d91eb5cae224469a545152c5419ca7a22260cad0d999334b496c4495a971da188299a2c49f5951196aa28a90545551849118e905476832b4ec95c3636c7))
(br 179
(br 163
(br 137 (k 7 12 0x2ad0d465092569890d9488caab1d5ba0b4d14136c6b2326eced5b266bfd2e3a23ab74c53382ce4465214e531b2b1252d73554dd4663b110a65b8ee439291ac94dac90a972b2973b14660cccce4cd1d43505db84f2dc8f1ccd31df3e4ceded520a3754151982cb) (br 149 (br 165 (k 5 8 0x1054255ed532c21299c7445b555f1108eabda215f1d446babcd3466a0a8ea2377) (br 105 (k 5 9 0xa1d053d4c52d4a450e43050dd6ac24b2a76bb90922dab11) (br 85 (k 6 12 0x121a0890a1ad532e0a544c119a90aa296d0cbcd348b8e854b449922e22af0a7ae919446d6bccec57ade2191e50d6147496aab114153b3394f4f) (k 8 18 0xee338c628d6e2329498d316ed6ba1abc4a8b531dba998af65eccb58c64398f9f12150d69cfa67771ba146dd2d4c94152a659b363d3c5bcec8c8934ec4360a94a336b6a85bc150d4a49dc669a474a365863947691858e8dd6aacb2d325190af6aaef0588a0c9d961418cc1ac6324cb36e96a60ab625a94abd7730596129466d631abca6a233b21c11115abed62bca73396e1b16b0fd5e5ad466b0b5b54b5d348ca0b1157ade4b12957946cb4191c1118ea12a1e4c6ea0abddfc98af2a0a138f0de45dbc50dba536b665993514cbc7ade47578c986f5acb324c7729efe45996af0b74196643b1d7b6df6632c8b0a1ad6a2abd6f2398e4bcf8a6a228322ccbbb86ed75091218cde6779b)))) (k 8 20 0x29b21444a5c748e852e9ab694b9ea8a94dadaa5351d608a6b5468a12dd1a26acb484c7672b08d588c64535295863288a3aaed546ea225ae3294aab4953ca6ac22dc9cde63a9491d88cc48ca22aa8d596c349db8eddb66bfb2658c88a0b6b2d6cb1635be5ab4a333b232dbd788ca769756c9496b4ba2cdbe184b529b4a333b36ccb1999f25a4a6d28ccec4b56cdb32c8e0da5aa5c6725a6ea8282b2cbca333b36f3614e8eb74576424754f9ca634113b29e3b2d0cb57c14a0ca4a0ad251c351116b22d5e9dc6556445292f65ed971d466e629b214c490cb505243291ab1169d0cd7ae60ce41a2c6a932889969715f73b5af6097a1a731d4a509273196d80ce3bd0d39446f64a511b5abd5623225956d5232a7a93399d896945334c14b622516731923294d848cd569733)))
(br 133 (k 5 11 0x5ae23315042b34190a221638aa0a86b2511476634322a90969a1cec3387fd79a72b) (br 157 (k 6 12 0x25a4355b4d5ac454ad96a629094b2f299c4d498ece44e4a54765aaa8aac75ba27b1da592152ed612ea35554bbbc44a592e4aed6d51154451d4ad39969394349cc56824b52b2ef11b49a743) (k 8 20 0x11d44464b1f2d23b3936d772725463ac6dec82a1a88921b8dac32d11318f6506d62d625b396aaeeb2c448aa1a88d34374de64a1b41163338cb3f867c1a22a1aef1d10d4554d20b11b5831982cbc189c3312a6e906c70a324cc721dba2236b5dd0647d786aad28290d335394b531416828e99d565dd394c5054251569cac5453d8e84ae3b43416ee5dd8920a95aef434f6ca27321a09b659531446d74b13958e2a35453b2e0a86851b24db32cc1ded4b8e92d5262214133aad7b5ad3952d11908a098faf2acd3312bbd2e571312b193718894b4ad71486861aaa1c7573594559b74bbb8d54e4bba569cc460a2ef11ac91d36ea733))))
(br 183
(br 163 (br 136 (k 8 17 0x66c4c60a8361d735554b19284cb484b7498b4d192d6bda962bd4b34c871574f95a360ab51ccc4acce4798f0929c96c6ccb22f369f1baa5a32698a74cd094fe244c736c3aaa6ea32a59a61168352cd34fddc4c94e848a3998a7cad1b4654525a8ca8aa1cccbaa27312aa9ec86ca2caba98a84cb48ccf545c4931516ee6913d4c696b9aaa335439692d33632236af324c52e45698aa30b635972c76e90969c749e8a196842656a1c85514b5454f60a25a66ccd4509d2e65ad18c89093aa8a12af2b4b96e909515a6d5) (br 141 (k 7 18 0x4153b4b4586ef4127696a325dd6323e8232519063578865191edd11fa32336d32d1328641519d1a567711665926649662cd4353d5e670cb506862bccb95adf5e6f23a53e8247486d8d4f96884a1add35ea1a9b194b6778729244e3a23d1da0a868c9134251d9a889c66764151996b4c2be7a4d6f24391eb1ac2586fe0bebfabc8735f77959054749f0cea321e274b) (k 8 18 0x4acdb438db1d23b134f5092566da269dc342ab1d414a2a2699c6482c36564ad134f6969d92d0aa9677753d3b90cad331cf6f52d53cd395a7b052aab08bb9a72b4ee92a7c244d64215a62cd61282c4c609530db59134b50dbab5436e1a9a89f4748cc853353d2d4c50d9d8db4ed051a68695b3513584a1a82a3a4ec9f21e66d589d3467d772bca0c8656484914b4c15363230626cb25a9eaba4ed754f48b06d4f556db8e919334d34f6562ba968abbd9b71d32e0a12c8b29cb1982cb4ec65992196bfb26bdd3db35dd634ecce0be6f24c7723d6e2d54eab10529eddac6bbd0556374d3d24a7958dd4b5199d9636591c2c741b58d79aadd46677879085fe5635a76bd9966f1b645dce1b43))) (k 7 14 0x1961b685d0ccb155a1a276b2631ba594b2d899abcc132d0650d1329733c39431ed1b305a777276899352ef1d4ed2b4b4b5a570543515a193b5356b13b8ea1b436088e93f3b69d832869da3aaaa565ae96509bb77888bbd0d2b44d96a729ab592b434a5c868613a8692d6694ac92562d9873db7452e56c3a67055ce22c7))
(br 187
(br 163 (br 149 (k 8 16 0xa0a4c33b3e634ec5096a64aaa73e8220a6390f9f19c2bcee5b8cfcf24253e37b70c733d79bc998a687721e365b02c318eccbcd8cc1b94d46cce28c90941c1ab232e0aaf146673791c4cc5b22ccbcdaf610563533d7b54cb4476e35ebf8eed5304cbcf8c163a0cb08476d39f6de4248511bd84995ecfda43ba9f7b8d9935edcf2bcb5913bfe7eba2d6bfb54b716b599431ba2b4c2c2a2af69999c4652123af6a32661badca2a66cfdfdaa5757b514aef3d3367e9a03e99d469d2a4c1658b8c858133f69a1aac2d4cd306328e933909892b6acdfccb4a6221acbf8be318933593e3733e871a26f22e374b) (br 137 (k 8 19 0x37490a671934c37498dae723044bab4b70ce4ba8dbba689099a609526761c371dcd36a8dd5549093599c64d39daac5b9aa32e15a8cb71baad30461d064f8ded555d2c8cabaaad6c518cc94ea39d89c9826a89388a8e9612253a82cda76a9a8eb628f265b153518c648511435050c58ca0b391aa86ca45aa8331b59395357f20a569821dcd36adad5661d4b74dc330fa35fd839d9ac5fd5a5b8cd43582db1a25c9054d511424db93319504db222a5a333b4a4fa3042c5ba6895b6d30f6153cd6213354a5114649a8b651a3b05509292535b5b54f6293b86c6c46e72156674e89caa68dc152923699c355243582cb) (k 8 17 0x5ad29444b2aaa88ac242521d1861d464ae0d6b36ccd29b21ad939484b6aaa94d2eff190cb111b2f3d615c58f16d9ca226aac37f56467d59b0e8e3290919a4ccc486774f0dbbfa82b9a9e464dd9dc349aa82544cfce521276d35ce3a19a6ec85692d335aa85590acd8972ac5592ea36dab645c84b7116ada66d532e0a20a6ea772186832e82aac75352830d948d3564cb2b665c16222f699c8499da41b58d274d32d60a90ce6334315b8284f9aa391944fdb4589aa6f2b62befed39a8b0ab73568e8218a59cd5419096d59561536764d652121a0c74506730523a48519a0af335282d3a18d35b5654454d4ee9e254dd282b5a13354ee1b1b))) (br 99 (k 7 13 0x4ba971d06b36e264768695ce41726dc766252e560db28e2698c767221a8ad069aac8dd5050d34c9caba90a634b9da0b1b098a92b58e94a4ad313262a8498a86b045a59128483d792e4cd39c3ae64c52baa8cd256bfad6a1a36dda58a5cae0b11) (br 75 (k 7 16 0xa5adb396357f282332c9de66aa6c853b42ca8983111395460a88ccca5ae6a0a0a2b4995a8795198269aab1d11d505599c9159dc6c476869da664560a416222736b3054d556421b71d53545445218dcc488a3b4923a47696a485e4db9cc768229b1d9d93534e0a84a224d5111465ac14519974b99955446421ba69abb3953559425112f2b09a70523a84a0b41486371312156682899559da6a416670d) (k 8 15 0x1974b5ccd32e6a59a6871434ae964190bb99a620a4ad1b4b2377320c4ae9641ae6dd23685b4d0eaf29611b32d0f4b2d55e379564195c23a85aaa88a2b3929a86a2a88cc686243318d93946e2628684a1a8aa27052e29ca3b1114686b754b9993150e778721a8da2632c65d2e56699fc45a168aa5642d094352b44d5a23a89c14dd4567244d094550d2ad821574342d094ad136590d257051965c95ea115edd888199974b1bcd327298c6d0b2371320a60e962bcb342cc169caca5ccd0e67))))
(br 163
(br 157
(br 140 (k 8 19 0xa5dfd8f56c52efe1337f50d2bbdab6372422ff4d5651b25aaaa3b435ae1c9ca361b73927345486f25323aaa96d565556251dbc9842d5622288da1b87b29434b63a469bc46ed24d5839ca5a7d29aaaa3a4d446d323eb550d476f3b12f22cab58dac288e8c29aa4b55353350d90869c6d11a2a721064792ed512e69c6cc11aa60a361d9dc588ab6aadd6a0975aa0c20c8f5ab4ca61065155543532d53085aac44525a6ea1b65234de2d4cd604b6acb394b4fb6b0a39c96e889822dd11306d6d185bc3a9c524c392e69d6ca4ab74d6a8adaf286d3582b09655654d2d349586362e2899b75b586730925a848af1e4a3274976a92d25ad52b71d9c939a18d5476222c4d58db44526725fec333) (br 134 (k 5 8 0x1294cd451835b6362a5aa88a8add266ba929a18d588a372d) (br 136 (k 6 11 0xd325aab4ad1b2947525a53a661bb5534a8b892ba53d494c55534ed23365aa5a8b1d15550d3d6993d9693da5a66d5) (br 132 (k 5 11 0x11a8eacb1b9eb74c9069aff1b26b4d9ed2c9ea3b554b44b5ab2b) (br 141 (k 5 11 0x11d5aca1a9e8eb74a1ce48ecd429aa4a9e89c85bb8726ac94a40915fd6a69c867ab0d2c53e432d) (k 7 20 0x1215140b4e267acda3b4316a6bcd3a1b5642dd11d5b5656ece41bb3d265aab2a3aa7a93354cc4754d6ecc498b24a1a7aa6d54536425353998d2c66662b486e972629a3432dcc1356429ecb425aa35ff0666a869e92d324dd2d34390cac90a9298868cb4c9476869cca45863a4753169860c753564823c6731642d56eaaa5565313))))))
(br 137
(br 106 (k 7 13 0x518a669a7d333444cd56ada3665adc23741446422137946521232a1316722ad1934e5299e1ca595669a9e3b86f24cab2dcd327c699965592677cf9212428c94262ce469a33294cf0e3706b4acc1518a68d96e16f2b46cee4ad0e4f212908dd4450528552429212a52211e50a42b1142b72a53a282aaaac8d415196692b152ab235822ac7320c8727c2da3da667) (br 136 (k 6 16 0x95a630534cdd4645c827b34972a48f09641a8d562acd363d4b53e56ada3631cd62a5969f12b4f60a4f59a41555868d331cb96e9a486e2452d9252ee6aa8cd8c9ba29da71d) (k 8 15 0x2124ad4b51952425a6671479f36669a5c872566dacac48d252d5b36c90ad2a8cae3ab70b16269a575314ccaaa6361156359b6addd63a86b04664d330632464ad8486ec6521a0a529e9332969e8da50aac506965b2826b062a3d7f28cb75b36e3a17367d7fa5a8c6b262a0a676b1475b36c98a3a58a82b5ab66dade0b391b68c8d18ea524d51d11d9ec15615248299b1927290a6add478a0a7b05119a093eb2cd50919a6eabb214a45a93e519725bc76f22731d3345260b2b15d52e3b351419ac248e94a9aca4828b566c654220aa5a128cce5214ac2d6968cca452d5d8ecd58a4ac84cd61b1b1568cb3e18b194a6722371d4a5223164250499a3695c1529485520a586a6ac952cc546582cb)))
(br 149
(br 167 (k 7 13 0x82dac90e3ca8a5b83121c996b5fcb58c66099f864476e70ca7cf98e8314699a861ab2d554c1c7535504a1a1a889614761305339115af6e4773e53aac90943286478fb1b2370982a6a11f1b20b6150e3ad3) (br 67 (k 7 16 0xd52dd4532c334c18ca0a86a4296d35974451b1815145bc275e15e51ebc253af578868313c8e22247e7d1b69dac889798de3c2d8478b79f06ca769b877b15ed9896e7caf5051bcde0c16f83d7a3628c630c6cb46cd3cf99fcb84454665e7ef74b) (br 87 (br 105 (k 5 10 0x474ab3bb54ad12650a96b70b36a96f092224f9564986911cd6a5a64b0a8741286a7) (k 8 16 0x287af22296a324260a670c617d46b716a4a8dd909218cab221383829dca7050da59dbf888adc961dc672dccb31926222cd98cd524c6b32ef618bc765c2db05628a3ce8b235af37f21263e7ed62d52d2236b63c6598e5196f5bd7a0c254ad32c890be835bb2e5387c195c9a8a98ebc82e7ed6444a0a22829968ddaf365af2e4451bc7955234b55041331146dbaad997afc191ccfb26bd9966cd9317d432d6a1e5ccbdec60cbf8f10d6a996888c1848d528e664cdfcce16a84b544260a9ec74695056b60d6e44482a12624d588dad8f23aac2dccbd786e8ce6598e5bebf0608e65e0f3e17ca0a1247236a6a2245e0c270de67c794e46ca7cb841909264cea11214251141841b44cec51ac12d06c192635b1ca70deb3bf8266fe6729ccb2dc0c66724efe2fa5263c46f74b)) (k 5 9 0x9f18ec4a34ad8ab32d43538ee20d8f1d0a2dad8f16d5b238de11c6ed5))))
(br 153
(br 167 (k 4 6 0x1434c4a71433063acb22c82a9284a1adb) (k 8 20 0x465490db32c8f43232b0e8cb5867d930ee867754cc7dcdaf1053396e435465b6877f0d3dfef6cf97b51b2cd7a86b9dad562dc992b43bb2c530472acce29a8db6233731062dd566ddfe960975b6d655d0c6345abc0ef43cdb5e336abbf88ea8cdbb991644486dcd7f65888a62b6d0d73b59af5ad7fa592c2bab4c66fe2cd594354db9859b3f19b088cd854daaa9223b739883322e86732f622265c64a6d5561bf97fa4a622feb5b96ab2d6cba19bb63c32e876b5ece7b30cb5b59b35e97b584748f876daf61824b119578b64bb6c8bb98b0ecd4d36d7bd1811c638cdcca767e9687))
(br 161
(br 140 (k 5 9 0x4d4db5052927a6aa833913555683214c482a7a4e6ba36ccd96c7559) (br 136 (k 5 11 0x9929d891053365a8dd9434d655b53d5ce729a8d196a52d52e71d) (k 8 20 0x16356458d756554f6acf4cd17b36ec6a9ab71d15b8eb5ed4b2aaca9f55a0c84485755cd4f6e8bddd52156565a0ad339282ae84e4a92e5ba2bd574132642698a0c8722aaad24e6e735090b75418ecc46a9755246aa6b6326ba92c79553e8298921334b6ac6b992e55b6c8b1b75b131baa42cb8ecb429d953465a64a82aaab216b2d34c485aa668735aaab418eca49e94f968a8a932d34c9c8d7d8d5b90d049ccf63a2831d34e6a1515863b4194c6c576c6ac96b36e9e2bb4f654c55246daf6ad9971d566722a68ec86629e8aad066a525312634f2931d968d1163475baa48a0d3d599ca7a32e5a9725a9ca7a6f0b549b36d328269cd637052c6a786256931ec74153e5a9e85194f90c1662282a7cb53d8da6a485515763a0ab539a32d242aad06530d)))
(br 134 (k 5 11 0x2cb4f2c65785252ec3c8559a7d04a7c445a69f1d14196a3b3d0b1a7a97a0a1335) (br 164 (k 5 7 0x4156930f4114182a532d29e4794259b4c82a5a4152dbfe6c334af5096616caf25d8b19) (br 167 (k 4 6 0x68a131d1ba62c8482cb511) (br 173 (k 6 9 0x8286f8c837c64e611cc7a590e2d57921da79f222286325ad6625c4762abcd788e4b8b322c49a3e9763) (br 203 (k 3 5 0x1695955d2736d25361) (br 176 (k 3 5 0x11d4d43463a9aa537f) (k 7 20 0x84cd529165d9860595576d6b8a9ab4ebd9363d7b5794d5973e4a511b1ab284882d8d4b5963b3d06bed6cfb1ebdcd6323462259612466528edb482a5a316324b4d7b37190bca136b5d5715a67a316da59d2c59b4d5e4f45767a9716f8e3376534cb6a3aacd2f3f7f))))))))))))
(br 99 (k 8 15 0x4ad154748aa828292b8493b36da760e3b3923a99a5689a5a5847123a95ae5318aa124554a4753552d8a55569287414b61ac127a9c8c94c496983391a72b272dba084bae669dae9a14d3046992fc7498ba6dcf54550d2d1ba5ccc63a4e4dd23a5b30ec91876e9936930f2d12d32539c39bc84a1a96a2a89b4c4c62a4b67b4b9dc6c2750d294cd64823ccd96c749f50895d94b29ec4196350d4b4ad4e629665cb4e44f071d2569f6e92b1ec9f4ce0b11) (br 83 (k 8 17 0x9311133b34c12d450ccb44ccebfa56a318265a2c19e966596c83286d3286658b555943698dc858b695a9669a665ad53121558b665a97132970b1a6a59472b4cccfa7135908d3d05658a96588a3a36ea64b5114851d8989ca0a86a228ed0e1612133d0d119d95399a5c95906698238deb99a7431b6a9ccf4eaf0b59b7134ad334ee724cd0b4ee224ad3342d97b708ea9b53a18a9d0e6296a124b61a8a8ab62cdba08ab50e222b343a5b06445314e45698288911519b7439d829b4190a0a8aa229cd0ca1cec9da2b0d1965360a86a2a88cc61623b394ec9dc462787) (br 75 (k 8 19 0x46c22b4154e42485415467298a5a4b5559d93b8593b8d92d4c5531b73b1b70b8e8994ed0b88d0d492aaa0a865052d4ee370d276283154167288a4227341444bfcee368e93bd98d330460ad521c189cebea71314143511456f6d5a62969434b5318d8a332d435648ec46664b51515d5562696a128ace4474c15191f1121ad525aa59a634c5e34cce4fc6c45682455394c511b4aaa96d0e7624282a62968dd254cb8aa1b4321acca2a9dccc4f5059ca2a9092165c4ea6141909219d8b99c8b998d0c4a9ba3387917c6c54a6257b2e164b59332d13c1e1ca09559d91b989115652d4c48da733bc3aa627298c6c98a739714b8da733b859619993356d115851b1058d99688dac65d4e27b712d17f58f16a5c550d4449aa1a88daca0a2a9ca3b0ba19434b531263972830b2ff6b8d824335446d658ea7978994354e67a7) (k 6 14 0x86c845050553642aca2343286aca9b2d1218dcc513196a586382ccca1a275313182aaaa59ba69c2d83)))))))))))))
(br 99
(br 151
(br 130
(br 152 (k 8 17 0x63534b122a90dbc3b19a52e14a919223ccb2953e61cf6a71ba456dec2859f0e9ba973b2bd1314bc2876b7e8d95539bc4ae2685a428a8d38e84fa643f19c712143787e7b2163da3ca3539f46e8a8a8ea49bcafc390b325472eee61bc7f2dd0659daf23da623dafa58958d352e7657a266f2767b53daca5a761bd961ed32555393262a32469c56562f25ce3c29f5e69a976b51cc98e9452a549868b4a8a9c99d852a6234f11166a1689a3aa88852647b1326f324b79085bc8466a7b11a28cd4ada92ed711731d1516e94a69a3ac98ab44859154851d5b8792dce242cf62dcaf429134551d2a532b528aa58b1b362608e419a63794a5bd562b41) (br 138 (k 8 15 0x5c4345923753262d45115046ece45d84caeea2b8ad22d6b4a663a29b81516725c6833d0992e5538eae29c98110ebb5c5399bd8457b52cfb1659d7f545699d8992e4d98e8aea1777514a2adb8354c378fa68abb3b132529964ed6f419bd54546aa8e84b4b36b32ca79c93946c4393931d2c36541aa92164cee6f4f26ab596b2dd35b494552f32c4989248b229f352dd7246cd36c8b5b7462d34a2cf67229f6b13ab73264229e54a644ecde3da9c9eb46232b2a24de6a69b1e529922ec9d996b5a9cb5378cb46ca51bcc6344b0a82b91a2bb4395d5b4aaa83674cca8cec32ea36b12b4e66e41d5d6f13) (br 110 (k 7 15 0x27495a9f1b15213a68a8c85649732123685a3b612d2554b94d64311222c690e4fa43392bab7ad2a2a3a326425491b51d0b594c595d25512ea5798a659410c6993444ed66579be362a29c95ea727266a64d188a1737292a8b1a85a568ead2a291b133635151d9c89cc6d533d09d5c88f21499345521f4994f864aecdf13) (k 8 19 0x3449c9b2c5266a09a296d246ca733d1423ea7a629a243caca49a31d1b2baad2a2952a0c349ea1b0b13d31672a08c5272a8cf69e28ea890ccdad7935a6922664cce4c9244bb10e6494e5d9bc5710e6307565a764d9225dadc1f4b529e6e32d1b4ecc9379a69f8994129b3d514628c54eb1a2d4a79ece6560a12e54e99dbcd12a4539a3855a6225242e4c59ca932b4b6162a4a2ad23e9529932454a5b4986a948892a629a231692aaa5685a1a4850b1929a94b0d21b3d0c58dcde9a4d5370c58da1aa5bb852c34b95448da1a8ecf6d27b0d921ed6c7a8e5b96b4d4b721c57a766f8d8b996a1666c48e162218a689466f0decd8b6649ecb710e57c6c4396f1d14e68c4428a6f21d323d91f0b958274cd366563a922649c4a0a66364a94ca543796f2a533490f6a78688706f325353d90f1b0d126636b713253c448dc2e6eb3))))
(br 134
(br 105 (k 6 12 0x304b129423b1b6ac9b4ecf646d0a2ccb111ea92949b60d3c5b8831666f478dd23895906a4b069e23d4f2988f19295b04c3411925995e5896ed111a0af48a94c9378c632d3ea7) (br 110 (br 165 (k 6 16 0xcb1ac13f5d4c5475398a26ca31cd5e528af60b6c578af4f92c29d3e3c94a570a748906a3a3a2653e632cc29d3629ec65fe76bbc2c26daf50cb34787f60d6b18e9e87) (br 175 (k 6 12 0x12b9a94aa918230682c91a24ae8389282a6abb793126489ac555dbcdc44ae83691874c9a35923b1113296a8349) (br 185 (k 7 13 0x28cc123ca39924f9069913f331924c9424d9465296657a16d10f64f9f41129d0fa44b24a1282a511ea7a7d7632499598a322aa12957a24ea32cd8246d5e6f08fa08a3982db26d1ba79322eca52cda25b) (br 195 (k 7 13 0x1ec3d8c68f11e870bc53a7caf14990aba15e59c8453b06d28a955615652b2a7c54a5a083ba2452a2a60b24a3d6549969bc689323d95e4f9b6485154cc90a2b41069b48c164947aca932d3787ca6a9214e308fa68955335746baa9335265a454c4abb55a091ca09a253839a9ca52f4bb11595a365dacc873788310ebb4751e17a529bc5e5b) (k 8 14 0xa72649da86d105e47d0468cb46095d4caf2b8b128887919ca2a43633051bb48c91a234da499c88b5a648aad6a72428ab4533cd8c146caea67afa086590c939ecb30f25291b448b330593af968992baa722ad14ccb4a668dd043d9672d3123051bb4a8253d476265bafe19bc53947a79a299969457222d6aea2aa72648ab453346f3657495d1d1b0a929d8257a37c3a08db21ca7ade99a76939ec4cc863de6e5a45533475355344393f4512b60ac68dd044ae8ecf975c4abb55163a3a2a99cb75e83))))) (k 8 17 0x14a44966cd274a9099aaae3152525483ca92214b7449bc470bb5296cb8ac75f1b6d2294753d81c57648a34a7525665c55511294952bb8a85b90a274c51f4a946c55062444560cb4a7a82688449666109d1de2a3da621ed2a5283ca5487599bc2762a599123da9c8a94ad15184a8ea48a5aa72f4539a251a94284de1ed4e68acd318889f1b2121aa9229d2569a61c9d8a98798a96a709d53a9429d135259137a8214e6fc381da26891f4a126ee62847f41aec14f6c8da8a9bc874a94ab34c816d36a52a48328c99035a541352a43a74775189d4c8fa529126f0a7a5489378954c8bfa54654d4fab30952f4a3274833783e94a4a8726f3da9d8244c9b0de2ccfa27d329507b26e66bd3456ec9)))
(br 136
(br 105 (k 6 16 0x143689329d1b48d0834e9224f9423454a26e8742d72608b99bc6327d4edd0af27ca76e860b74de4e4552731568cf4379a34509f29dbb35113688df2d1a253c74bd) (br 150 (k 7 14 0xc9c3b74b96546e91b3d2ca54565314dea3830ad6b76726f9ed3c3748d4499214f89085b754e8ada6aa5c9594a46e966b9305159ed745da3a64a7ad11ba374c19eccc528306bb2f69e6f345ba60c4c5ced2cc91b36d4b9cab26485d4db2bdba4191b5550c6e94a8aa84b35385669edd4f4b920f2a2948d1ba4693ac920da337) (br 100 (k 7 17 0x2f5ba286bb8aa848aa548929444942b3166c103c93639d0d2b6ea625991220c455ba14d2a5cd0c5297244cc4c3cdcf60ec5b1ba8aa3a7b42d82454e2a702ccf660a9dba6113ac689d30498c55ba1828ab766aa284fb749d8e86e92a50a9ca966a642a2dd2e686a4ccc5753a555759086eabb75294aaa7298a751b8a89ba768a2763ad1) (br 110 (br 153 (k 4 6 0x4d551474aca72b9cf54919ab498313) (br 104 (k 5 12 0x556635d0aa9d49529461aecf51d5a4264ea4a90a52ce45797259939475322e503152568aa6f21) (br 83 (k 7 14 0x362b7dcc2d8f685e1daf2174b060d551d4d5155af3618355177154748e96caaa970e2ab214d515176a396ee658d1d27e974330e1ccc3cec3dd3caf2b98752a972b115bc8c15ca72ac96326ee73d098ce4a49329ca4569484c10af90e56aa2da98d549c98d952ee2a2ee6a2aaa38634e54259e14a5a56675669f37) (k 8 16 0x4e489524598ec9c912a4944318f68d93d4de76671399ed64556a34308f5555e899725299b598b9a966756543a7951474cd11f15d18aaa3ac1274cd4572a0deb3284a52e49f2bf0e99143566aac8abe486e666d91102a3a37871028dd7c59dcc832874b4cdaca4a7250ebe456d24e6aa296afabca515e4fae44a94a8a93a48acd335d1126bd872875f4dc9261d37178c618b8503c3b56596142aa91e98a86af2ba8a8dab90f28a9225cacd32530af2cf0a1d8af2ccce2268632d431b6af294378f643acd3261)))) (k 5 9 0x22acd14f2a4a73462b3d1333519a9aa7a4cb1436d4ebd)))))
(br 144
(br 152 (k 7 18 0xd12e4608b7289674b272aaad22ecbd2e48d2cc5ca7c9b2a4fa2748d15561eea9ca9a42946a9334b93054e46d6a2e437a35a2dd16d53d5d2f66a66a2a18a6d9f49c982a72d4d16ecdcb3a9a5e8cd3e8b55c9156882a48d51a9c851f4d146dbac9064a762a46a9a555698e8d129cb527dba1527d2d57ad3) (br 149 (k 6 12 0xc11552e62a5a8519065cd557a66b245ad2d3750416ad116ab98a97ad309f1b846258e64395e28f4f5ac4aa2ad12164ea9ca2d0443abd461bcaf29caaa9b412d50b29ea0a1d823254721e36dd) (k 8 19 0x2f41ed4e4d95e296a72d733505465c5474759636caf4751e16a9f474c90f85aa7d63474c9c592723c7b2990e1966f2825aa679b5d854547208bb18c56c2d74aeb6d792bc32d77412d66edd1ba9688ea8a64b742659315334b52de86d1059ad66e16a6f52c429829c96b376eb142e56a16e6090e952e59235e6f61d730de439744391e7b52c6888e1ed4e47a14acd344fa4ea390e8e976cb10ec16e82651e872965369869c54c11b6a59969c8a760b745b976b39bd5407b36cde2ddcc471963d9b69da8f871336dd2dba2656a13b2ecde4493edd344b9648cb26d4b4eda609cb2ef228d4b4eea228e8e8db75150dbaa98ac12ce6f4f053304a5a9ca3b45baa08c15a8a2b74b5132cd648dd698a399260a722bb41aaa8add4b66f49)))
(br 148 (k 7 13 0x1312ceaaafa96a1ad4d3286a4cb419b4368943b692d34d43b084a94e5c983875dc2dd926095d969a6304b95ac4eaa50d4b6285e94aa117260a9c4eeaab0d04d131432582b59b860a36b50b95a91d68b4cc99585eb4c69993410cdaacde6315) (br 150 (k 7 15 0xb4a246896add304509ba304b76497254693431bac2ada54c9c9a2432a6b789ec22e260d65890e2b0952bb5a4692e4b5aa6caabea89a3399e8c3cf48996eb51892e5699eccd5d346aa1f4d12b29c9926f10669b6e9f2b25accb46e72a0cf69e2ecaad84344b55cb031d182c919341a18b962453ec3695c4c92966894ea7ce66f15) (br 138 (br 100 (k 8 18 0x995055919a8e8874de861bcb5474d659de49cf049c904a1966a8a83910b33796e4286f538a54ca843344c8ba42983514a89930682591322a74d23551609943349d4c87b3054e9989544d43a0a244e91a5e8bd2351d89a5627e86b9256a8a725cdb45754f0c19da9f41aa97607b53d4541274576a24ea648514ec1a189929e561be26dd1516e94a50c4744d3a0ab512a295113a89b4852945c94e9d518aed0d4f44e8216685cdd138d8a0a72955bb444c96e608d116a68cdc171a2306824699a5a9dc60a9c6086fd793f4f248439b689a6485106c8a8244d1b9b89d46ee6a3304b7b382154238a263b9662754e214a568a8cb73045f31) (br 110 (k 8 16 0x4893e8ea6430ad289a249d95e31b16859731f498d058b43931a788334d5f1c65627e2632d1b2a298a829913144d33792bea0964a7a6289a833929ea0a268937dac4def25ac52d37c7d45994c9522aa992a4bba0a725d169b8969aa8cb9c9760c5a5d5539574bb1326f2725da82399889f17a5a9326f8993d55437aee862d65dd7ca7d554b95d644ad6b44d77626aa5552b9894b8e8a962489b882a54398dd43110cd346ed230437a169929e53aa48918750d4b4c71f6ba890b21ca5a0c3890a899469f2a291131baaa24eaecaaa972baca04658d6cd936a58a71bccb5448f46d762d4bb44cb4dae5652e3a5452b53e733506b23d5e2822710e765045da73732728ed2e6227614eef552ed1da189daa6a1d549c98cbb9b89f1528f2ee26db) (k 8 15 0x6f29cd112a66a64aaa57b3175314e46894e389394ca944c94ea7a564ad0f351554e4a531532295392a454a729568adc2dca52a291aa85bd553e0df134dcbd2949d13ab75da734102cd2a98972af4c857a64e23d90a47853e7298cdcb8a73418d836d2a9898a591246928689a6ea0a629923ab960ad446d0b9e89ee856526eb7a8b415a49ea27592da5e95353d6957e7a2de6f392aa6891289dc4ea17a2d25bcf4bd4de729523571339692dd5f1369dd5410287aa96f310b723e762da364dc4c4ed1b5b8f69acdd062d2afdac2d8765bcec5996e330fc27659a549d5b92c379065395c64f6653d6957ed61326899767cda1c4c98247c2e564c555282b9a6f3d27a469425393a5a93c4ca1c2f48d95a86aa899365af9e88f55626954f92b27a98da42d5325caa298d54a1d7e3ad3))) (k 7 15 0x5cb0428cc437acc89a626885acc4c1418c144d43cd8b1aba6696b315a454569526aa98b070ec914364a7b5f18259828cc4b35ad2ca59663d9492e5822d5555a6623057ad30aa42932112649335166ae2a4a6214f512a34f49d336096a337434acd35268a12b44ccf6b227790ec9c9f463d6b32547339514c5393ed3d332d6d2544c9525314ae9630b3d50ebedd))))))))
(br 147
(br 167 (k 6 11 0x4b4dd88a8624c96d04638d91b5cef646d7646eb6445974712d8ea2247521a08873f95e27a96c7489a6290d04a0e0cdeaf8b2aa7115066edb) (br 87 (k 7 14 0x4ec9d91b5f20d372863475f478b94cad4d354c20d2a909462df3b60e564eca514b5b1199db05312586f68dbf10649d7e3665adc5e8b9a66cb1ad7b19684d6d1b65c8fa38cba9a1c1bd7396a6e2f5a646d6b0b1ba46c892dc4ab063a3752d3a8a14c67217a911d511436be4666edb) (br 71 (k 7 15 0x658cc2ccddaf92d8f18caf91d6991b418c11125bcd883bdab69325a69884c64d312b46e3ab5af88da335fa08bb32f1e50706b731eaf92653d4c5a55baf9a656d062e295a866f236d1e3c69b477f236abd7c84b4669abf3944420f1e1befea73d8c617a86b4c8ea1a688a6c7613192132d12aa4d05a35bcec34d552863a5551d6ea5a9593990a223452d86a630b) (br 63 (k 7 13 0x474475ba649114cd638cb6c9ca5a88a369bcec88a3665c2c4b53543495a7b1d5b85bb45094ce22141acadd0b1ac8714cdb8d862a1a5eadd0b65d7c436be8e95f8d8db42d5f8895f42d978f2428686f20d5f8e8d11bb094cca7889976f) (k 8 15 0x14a4750d4856e4dd473b12d4653734e771123a889a69b91134e774321cbf946930f65190e4ec98d05375b9334262250537a1b6c24d43959439dd1c88c2cadb264b5968d8a319b8ecf5595b8c934cb53daa64655556c8896f37111434f7592af3d9d9354a5494dd1b4445297a5bc35b6292a2a728ea7a9ba64d150462c261626adb2129ccec9da6462a6a5eadd0b25a9aa571b1674f676859674f56e27685b06ea4ed0b9ca371d14d848c199aba68909346370d1ba69a6e2dda24de6616f3784c44de4ac3950469ac49da94bd236b52ec3ba6eb70665b896a9a7626e46992a34f4f64450d6d8c52f4b925e165f1f90936c6ea6a8592b5055d8e8a6c261ac12164ed0b8ece468a56a0a6f1b21299c442130b43aa63d8a0a667b4f4979d89734cc95b8a32f4b925cb76d839adc8325cdb5a97c9f5f)))))
(br 167
(br 163 (br 109 (k 6 9 0x137262828a0d0ee69bc8482a6a99a5b0904fc6e0b132370d11e29cbe28c8f162c132d2e28282a5b1b32d071d) (br 73 (k 8 18 0x12b4843593e1795e1acde14d4167a96a76dd224a52cd1e23cb3338af25a909a68f3890d485374285a966419bc90a3d331b06e967438ea62475414dd35898dd25cb3909134d52d849314251348533390dd4dc96d05359084af0edd50450f0f2d325af2569ed7c5a94e5c962d325c50d3d9dab695a366f0deaf8e9394ad351415570f2125d3789841abedd2bec925e1ac1096cac9b46f5e4ac2266f20e5625b757b46f0e037e24b93465a8d27d65af91b27d2e6bc9712d33656bda37872cb5f27d9229c98d95538288dced2b5dc46cde53a7d6554e6f11) (k 8 17 0x1113044fc6d130bb20c6b32d3e971519592b4e6375f227731962793ed32d62bec38b69bc465623c8515e9912db5a7e3626f1144c6ec84b5c759633065d7e569b93f8316b475136591d41509bdab75312b4f5131a72165837531d1b26c1cac9b2ec95ae76b8892d1054466e69a94436828eb7636236b9abedd34d824b11b4f95f16d732584b3049e57b0656ea6571434e52d215378d96b88852c6d8244d31121b9d0c89a43376598c2ee720c71d4ad334dd0520b136584b4ac9099235a5689dae2221aa525c898d8505ba66c8513065d0d1b44ed625b071d0a2d06370d14a46d670525618ecadfaee176dd335053495f4b63b11439bc374895dcc4aaa64aee82e1ca8ad28ea675f1464ca5d37889a644e7221aa525b4d5de373b))) (k 8 14 0x1935b51a822f72d16382ab32b24e224152d4554d20a8ad06364d482cc429e232d053b2ca396c4d210cb64d3388a9ab1ead5ba9a7c51aeea9abe083378c24ca62a34f859c84689724f6aa57d672d25b313d97722ab2915dbb24456febb13d27d318aa1290dc6365fd3d4c521414264a74fb12624c649c46ae32555237772bc8dd7c1ee22b0a366f60cec3045760a9ece53b9084f53ba6c152d4c63604e92264a9eaadd4c5354b446942bd33437b1622db))
(br 171
(br 163 (k 8 14 0x1655053b2370b2d6a991326d2624d134ac960cf1b26cb356cb10d2b79d91350cad9625956b5bced6f3191350c416575f5bd0e2feb7c85394ae16485134c5296da3c4da5665a36538a72d51ba58bd224dd698cb4b94b37499b0e6ea128916aa52665adcc44b4c5d8e66d99697bf91161d7514aa096b1b02b4d9b665a3683051aeccb42cbecbafe9720a6eb4f1e1366d9968322265aeb4b34ede1195260a86a7ac2a948da5d93256bfd3499b76be9f) (k 8 14 0x5ed1b4ac4174654e228dcec8297a87139cfa569dc2cc3a66849295050b57e724d52b4a49ea0b210ce5a8b54eaa31516953676bd8b7cee57095b8875654d4d52944c89ac69aa835342c94a675f658cd909b8ac6bfcecbfc2cbca12b48c58a88758ca75f8d89d841ceef26da164ed9bd1b2aa716e53953092273388a7c415414d596889635b89fc790e499112f6b732c4fc6ebe2fe9f57c22b3d534bdbfabeb729c2ce125398f57c636896f119d895a331132c4fc6e167f))
(br 175
(br 155 (br 136 (k 7 15 0x19b2b10b6e99aa6ab31b2731913d8a99a22aa9aef052856925a8da5cc162850b1512196bb09ea958b2d45495abcc146dbb0907b2357746d4354e76a390e22b2b4e4c985896c156ed12f42869ea7cf62585dab21da577713e9b2bf3666ea6604371e5294e4c92edb666e8f33) (br 130 (br 101 (k 4 8 0x172629ba68c6c508bb3598b194b533) (k 8 20 0x2bc424935195eb1b9f19146b1ab25fcaf85cad2d0938ce4c9c94d56d3b8ca6ab0a5696adc6d8964385c9364a9f46b14ac52853e689093449e4ecfe578b31064aa92689ba4fa64de13e37a1c5997d632bca61ec7f2bcba22a456ba992bab50b12ccf741424d13893b1661b68593e5f62942990b9439365794259a77410932bd8a50c24d151899654566f2b0942a4ad4d14283de7c2f87f7758c9b2c44dac650a7cb3a9227d42599bd6f1b)) (k 8 17 0x10951a873932cc12baa2c2dba9e94d668c109b58d77435866a109a2a83439dc644ecdb42dba5e98a4ae9a169bc99aa2ad4a2d055d12a668b762c266a9cc6c2726096f098c8b0a17195a9a210930687199d8d18da672d0bad0e12a69435aa6a5e99a4e4c185ca446d4d374d1649762c2b759ca6b2aa2b6e72aa92d4ac28d7136e72bfc6c9ca5664b0616212a0c6ca0d84c128284afe1466de6d77439a8af176ad9b695adc2bd466dce4519b6852ea6db06521b75112a6dd042ec9fba979bf8bb3259a6daab434f67715))) (br 149 (k 7 15 0xd7adc415114251e8727c21e0ac1941aca3a5f14665a36a191e1671b1837f50ca31068f4986bc5f8eadaacd34a556c56632c15b8cb56c6b2aa35a865f213af65d3e464b534d0585abc56cb3578993446eab709438d3375050c5415a32d2d509859092d488e5d3f9f1a25b88ed756f4b686bf8c12ded6a8ac33b) (k 8 20 0x43a764fb755d8ea173919a84cd54d4cc8ecb5292ce94a5a69ab3112b24d5296d857db5612b34309f57dfd678d85aa132d5061626c4da7cdb999695844cc44c1615439dc64439354b55e09b49ad71da183463284cb5055061620b395fc8ed0e775b2669db3e96ab28ca2285d54a685760a6e8a2a1ce632a08a0c666a47535425414165a94d2450dbac28a1b450996943a0a3a29a96c245b9b64fa87419a84b56384a32a0d0e5220a8eaf6b5b2d4b26cdb4ee670d2da8e8a1c75090d39cc150d44488cb61626a94a3b4368ec621686a3aaed0c84c46773d)))
(br 179
(br 163 (k 8 20 0x5345b9473b42ccb2168990f1108325ec64d8972ce7686a271b12d46541378a6b99a7430b74a62625e7634d362373b52c9b8593b4a5b77f2762971d44c575799da6e89d35825cd3734e86137af4cd93889214ad1365dbc998162825aa0a5891a930fc4b9b89e90e9ba674b198cb23cc146c338a647a722d6369341911414b52f5a611a8e90f1b50d333189c996d32bae620a8e90590b2c6590a609acb5c6c30543264a39587620c33ace3693379371069b96a69ddc9b9a75b5be7616a8298a5ea1a314bd2d6624751b436b66d18a4e97a69a248297386a941064ac756ac15b8add2c94cddb6af) (k 6 12 0x3d90929d7988ac2a69115bcec4b6228dc2c3d96e30419248a567b9dc44cb1159da2343378c95552b85dbc8295b1accba988dac6bfa45554ae7646c88a8294ce48da537f22363555b6af))
(br 183
(k 8 17 0x415094ad4348499a126897b11096a12b744e9a4d52d4249099b15a184fb1251de4bcd0cb704b54a8a98257b14a1bf8c55ba87092865796ed188cec32e82a18b79da5a32d2d828a2a2b3b4d64227c91306262844c53ec48f7791925db36bf898dc55f3388b6caa9196598288a570b10b4ac64c845dc64deb990b9b92111234e86d1c745e484cde764ee8719263614ad6e4ed334dd1309ecec9b42f0e6d89bb9a6e69d0c193435564250e3a89dd4968869ad3b2830b34e876b13d50caf8ea1a605554d63289d858225b0d534aea6653a9a5dd634f59fa1c644fad66da1b132829b9438ca0b216594b4dd194ad51515212424f65a34e3b0925690a3a96d744153732499375094f889dac6366cde196af54db35b89f9dccca18de42e6ebf8be20d2b47b441d8b64d91e1a641a6c2fa26b1936cb4fa9e2347)
(br 163
(br 87
(br 199 (k 7 11 0x2ff4d34c8ca0a90cdd3342c99a42cb232829a6263334253e34e161a284cdd0f111a6cb84fc651d426b613eb5345062cd5b284de164529126ea84b33166e344ad9bc8386c6cbf85ac2d4e2232d25a88b7453cd66eb99a743) (br 191 (k 7 15 0x2d482a1a25a918ca56a510d4c9375191eb32969b9a6892961bc8ed2d6a9bb0434489294b38888347946608dd4dc9bc14d34c8992528da161bc838eb056a934cca694aa1a7250d46414a346e124c96a9f23294a2284a1a448b5ad8cb415094354a232b512b8c92c9b60adc42d1b436964cd214a66edb) (br 223 (k 6 13 0x35f6d5548dc353d0b54f6375b0968dcaccbb5e9592653a669d8b565d3e8310b46e96cd91bd7b0e33049cac9f42e225ba722568f65e36d321616f2b4cd3b20b0b2f895c2d3b539bc32e1773) (br 231 (k 7 12 0x4b4dd25719414416161d996a7111415224c529484ea95cdc8d9964f96ed30b78489f5a94e831a62cc8297ca74dcde1bcd34dcc62373734c8da6e834989bb2d5b0de69a6f0b43846ccb224de5f2368334d3e29a65a22c1cac9bc6d6e4a482a168dcddb7af) (k 8 16 0x1a25382c8dd6d2b16e43a1223cb727d6a53a0c42d1ba5b0ecd8cccda562d4b72f851b270b32d4e6f0b7478ee53b4ccd9965ba1642d4e3b89f69d0c50d398c9354b63627259c652d1671b82a522b71b9085b8a6e1d3ea9a170910b3aa56d12f4a788cdca5a6e69899234b5132d312b435978da0c8da0a9489942e233729d2626f1b5ad43182a5931699439bc2cc629c35966518a353982465052f8cd4166f0b37a662171150c20c82cdda2298de245434ca66cb0de9b9066eb050e1bd3720cd32f48ca428ead498a3aa094b055b84a9126f0cc831438ca3684a4294a233709926d0b426225b997972125a8bd3e21b3350d1b1798ca4294cddb7af)))))
(br 191 (br 55 (k 7 16 0x2d50534c5997f3f0b0a52cc96424b65d92d2d54b34e173b095158b6338ad96a5b1ae769316f1317641a96359968da160cf1121299a8cb72d31b9d92b46c5196e8dcef6632c8324c6e1185f56cdd2582faed1b24c6b08c35ceeee266cb4449ea1a82946424a556c9665adc65aaa47b4e2614a4ca224b25ce69f) (k 8 17 0x41b2cbb16c2d5092d9773b0ee9b0ad96a5b1ae7652d360cc375055a96c67898609ba338ad3b1ad0693022aa68eaaab54b45aa358223ab56e9664b0b5264a719cb63746d419a632d09097c3ced435b98c52d4950d36d988cd2e764eda6b9c2c899369d88cc849b4c94edb1374b666699194dcd34ca12212b75a93329c8dad50916b7325a8897ad352852b4d7320eb61271922695d2d7319b372772d34d1218c6b1b63588c418d73b1cd2e14e4cc4447666849324ee86a30fa4c94ecb6ea7c1618e91b1326d6a16d4e16a849765b25cd35b86e92c9dd2cd38590552d6b29db629d0925cd7b2669ab64492eb7272a1a8d1b4f93c5383452f1920c50e3ab54156e4ec2596d7385832c9b53a665ad2c2154a449116ecdc6eab68d912830629ba892e451a367d5d8a32ec736d8a346cb5359054652d65a5d3e5f)) (br 79 (br 215 (k 7 12 0x212574a34262699d34659474309b9994b2ed4e84a1711226d98a1a1a94a96eeb191358d124bc6c9c99618a4a91241a8c8f14a5d9b64dade1208f369124b9f543374a94c88ea32b5ac2a1adc5163284a3a23ca12e54b1b5a84dc4452cbe4db2d4f9f) (br 223 (k 6 9 0x1369599f4dd3365d3453ad629eba4dd134ae1254d3b99c448591952e2664d09132a39bce4698ada278f4482d6b695d2cd3529691737758c4254b5b2266e27643cdd2f1b) (k 8 17 0x4a489a129994e4266f4d177519964ec7332d633794e4666e69d0c52c6b12ccb54d3b99aba2ed0b5393725cd34f51384c44ada7a89a8642484a22a556c8927643a5e6e14ab54242e25c5e44ca590669d6d4347c6ca191d9c89b9a66d1a68926e97375321ba479a699b5825d8a4a93744906a31526ea649badc9c8a3264d38896f971ba419a68f8491d07d4b63290a3a11ebb26e86b729669a6e524a12e54b1b5a8859375d9371114b2f936cb53e7c56e764ac9639a2644ccb6986637506b993b1765e96b43085e7f0e39e8c5acac8ca831375c449bbc322695a0c33099504b5a18b5e9b76d1a26975ccbe16e6d8d6659a641e7f2e0be89b2cd35cd3920d4fcf))) (k 7 13 0x10d464d1add9705bad4d360c4d7528ca694ecb42c42e7ac1af2b082dcc69b58c4da329342eb64a5630d35bd6d8311d4266a9091994a4d3b36e2656f2f1b217111b60ce9321cb7c38a65d819cb635a4d0b70daf37ae62e66f14cb728253b6d2e4eda743))))
(br 87 (k 8 15 0x32c2c60a94a6aa9adc4151b5a929ae94edb2228da8650eab3b105132b59c93f0b0cb446168dcac287395552b2563f8584cced835dcb54cd3e2125a9329f13e93a99431ad55285b64b5154851122a52963055b86f59dfc2c5535056e16e82a4488d552b9d89ece52b554878597f285316df3c32c9926684c453e266cb24c32d3e6b438a096a90c54c52aa52a63052f465937535b9054b52146c454b54fcd529050a66f299c45b650c82ddd7f0fc8716a9f253554ae17af28654d438496a9989b24c8aa224453f3b60c82a22db42ee227d53419294d5314b50542c4ca6268c44a1c86ab8f) (br 199 (k 7 12 0x46d4d276b724c8892265c2c96a52374958492942515252265418c89b84d356e858aaa8612eff5336d0b659153145098b05109b89773b6dc5dd7b9de6c5c4c982a76db3370b27685dfe3632c3699a6e94353de41335556676a1862933555fcc9a9a170904eaa3772efb344db6a9cce229f) (br 79 (br 215 (k 6 12 0x535294445b8aad35439a8cb8285d93644947094ce2353109a6a728da538312d82a269099f8da524ce22db504287092d73f0b) (k 8 18 0x1132669585bcd5438aa124d6428d8a74262294ddc4d95544559535b69aecc5353253a138325288a12ac92152d33bb89932cb76dd1189911b1d4c8d91b4c96eb0909a68cd37414a7b46d4362942339325b95309888a15388ac6d6b3b11b4d9112d51b9dc2c46e0a22b1b9da2244436a7b055ba162528ad345ba429da174325690a5339ae91b32c28e22b0a9a549325896e8dcec5ba86444b732d8b5315258c2e12375432aa2394298909a1b27111b685b2d4e2524a5094569a5653d4a672b71056d8a54c5159d8994ee171b5ae7c1f55523688a139f3d91b319262f299c4529505b62d5094a49a94e94b6d41c1894b2d9328cb74d49c946536529adfc29d2d44efe4f57984a6698c46a62369b2379f859bb0c53d93233c24a313284a82aec6e77bf)) (k 5 10 0x9a8b33d8d244533a9add1b03794f11264f6b0a9a4456f3b06f88a3612d970b))))))))))))
(br 147
(br 91
(br 134 (k 8 17 0x28eb9aa69ddbcaca273f1136caeaa291bb4829db22558290d54c5c3855ef33bd1860da6ba2aa9a93a4ab04b3999a21963fa6533346e72f0d95d4c1575324bd1359e6612ac126b4d849a35f27a6d996ba8db5d6c26a82cf0abb8c93569a5367f09083c3a9c46d2290b45339d89994ec13662206aabd833329cd194c6432d1b97a3a9d88f2773f176d5a7665cbd4e1e4a9485a211b9aa5694a775f276a9a3cb4a42af84b4c6999250ca3c449fcec9f94a59cbda2324db32cd33454e9a8a1a7e6aced474d6132d) (br 142 (k 8 17 0x13f3042d4d197a4258afad31774beaabe884d567ec90d5315a24a5714e56a5fccb84cb432cb93055e5551f410b63d97665856ebe1bede47a7e7b276a9abab992d8b0b95190eab143ad94ebbb38c10c1999a284b544b9823d9563c97658ad6ea18a4a96a60dbc3786fc396756ccb4bcfcaf6dc649f92e60859cbda62ba68b0f2f59d9215ab53455d4265a4856736e82314b32de3dab65d96243d9c2bd6adb8cd242127ba6ab613259212c560a7e27e25582b529cd116b096995f66c7b1aabb32d7563d430b5364d11495ac269a3055b2be873b0af3056a62a72db8c8c125cb3af657b0a1ab4d616df3b18259d1c34665ded33a6d7e833d25a8c96a5fd3f2a2a0a669fd7dbf6ccbfabeb7e6d8f14dafb1e57a7f77b39614fcd35045aa135f9e8d3324a6d06432b) (k 8 14 0x16a89a829bcd457a5e9b96a2bd492d5a6d527a4d66ec526ac9060d5d4d9ea925095a34cc132458b4489962ad9686dced132af35276a39629aa6f3d628aaca5350abaa8aba4d04a09a2790ad558f32d12da4b4c56ad5ab0903056a999ee76b28b54cc2f5a24e89d5aa673b1652c6773d628609a664ad48d962d114d51ea658a942d6a6589532c51b68b142c436e9a9ca36b5c394e304c584cee5a2d4478ab25cbb68cecaac244f5779dccdaa4c54d2bd5f19d2ed3a368c15e8bb4ae9a9eb568319192979a2425332f66a29d2f2b456b45092126da5ec596844e5a8cb44969a7094cdab11)))
(br 75
(k 8 17 0x23a88e3c5da225732db63d95636cfec191160cde23a86996ab2724c996dba391d436174f13b42d1d609354767251d9623adba1cfc0f2c1c78bdd1d9b60cbfbaf3b15a5ae3d5610c5b2ec7b37890a5a52a6288a3a86b04cb85a3c24258d0cbf99e7621ab123b3d8d94745850d76479471333b23cce48b544e51d166425a922c11554de424ac44acace9e9394749190b2d561763386ea33215654f4f5968dd1c6a90a60abe42596ab43862a5a90cf50d2133785832e428cb7456c351d1114edba8684eb2cad8eb44b104ca4465c85ba528dd294952b61a96b046095a4cad5b6af)
(br 71
(br 83 (k 8 19 0x89a7ebf91195840b05574e6f621479245974711353488dfe8f9b19695820dba8c9a7535d843182bb2b42184c5688c5d96c3ca0d56cd8732ed2b57a1c699963182b68252902c126484cd4cb2ca15ea646c45578f05b5da5627288d1c0f2238f0b68755e0c5d88ea6b4d16a294b560d0cbdb373944556ad9bc20ccbc790e7b085344d92d4d3558b634c5bad8f6930b32d9214655744448582466238f2f284b0e304be59dfc3347960a733f5588316a4e99a419766f1823f31e9f95cf73b1ba28a5a9b2d38e8569a254c465a9489cb749db4e7a1355d956dd51662898ab1bca9a86c19563db562ad969db746354566d76d587b2ad961ee772d868558f62ad969db7465b769db4d0d90a832f14d585826899697a5a4ad7a304cb4e63a88865a22dd4b529988a12ad554b61b0b) (k 8 16 0xc3a5ecb46cbb0dd4b519426e6330dd465a284a0c4bcc6d31a78325e86a568cd7ccdb76bd92d97a12ad8a7531114251d4f5316e8bfa770947498923119693218244a9b2147531a092b4c4a3a5640c756a143206f69ac752b4c52d0a0d0d2ba3aa709434375a24cc469e69c86a3a88d7d8f60c489063b82f8ae3beed7650d1195d1d2f45aac4696a4ed11419198d8d6698419a73ba992b4757f2549d99c8355a4ca08659aaa6c251196a628692d505170b))
(br 67
(br 87 (k 8 17 0xd54c4518da476e64ad3daf90b36ca7284de14aa141cb46597229531a0aac5090955a433723a869214e419957434b51b4c453ca73463b0d182599aa5d9a3091215ecc6d991bc1866418bd9974f0a368e5c775592bafc468e11d5190d42596aba992128c21b1d50535d79bc2371d4d4df9b19688aad5f0afa9f392ee228dcddb620d1d4455f09929e1a88a42cb1966b326bbabaa0aad1b97b74688da1b4d58491b3561a1ba6d2ce3a4446e9671d488a1b74b34349b94f11a2885a5ecb90b4c6fd334248b57d562c2cb444d514c6746c6aa8c53b2f591966aa728dcf521a38cd1ba66d05474a428cde55c75b719) (k 8 17 0x18288d1c50db6a3050d3d6e97d2d2434120c56d5788a83376d83dd4d5626edb2ad57c183063a4ca23432e641a8c36cb655b2e8e28e161b660a16a312ba3d0cdf4f0cb55946859fc0debb1823647f56aac55b2e1a2ad11668c12ce3a476e63172151488860dccab65b56cdcc50b4f4559823d9971d06f61c835d8f665848b05570d6e89944460a16658cba49070d18259c75a650cd599685857c58b4e1d4fa487b42d070d28b1d96a832f))
(br 63 (k 7 14 0x4344ad5347462ce4d551931374ce244345ba44a7f5f26b776581bc996ec35315065eab0b54265aa0a6f0b0a52ce768595693112444a332d5619719436bedb1bb3daeeab84de227b223579d857c46162227b42cde2166f5183757a579bc832adb62624c9bd0b2333b217779c866aacdb658559070d19a90a7a86b74b50ab86a3b2d5065ea7) (br 87 (br 109 (k 7 16 0x5693a6692d4354f4f5315e9624cb74a0a8460a4298ad451932336223429ca5583190bd089469bca58c94212ac12648eab56a15b33484a318256ad414ebd335460aaaea5582304d64c890af499569bdbb8713912a58a45465d91d9785d922dd225318882aa6add1babd2e5824746724596ab0cb8ca22156509a25ea44ad86d7c9c8cd5152d4d622858dd4f5354c64337) (br 133 (k 6 11 0x2fecd60d594e4669a7114846991d4a68232e5a90cf496a8294cc4668ab6894e242d1166a7699330d0c52d54d334d584a8b37) (br 151 (k 6 12 0x489774355a6add34d4113b4b54fc7a8e4594755a6b1d46c968d64592d558ab69a63111a2a78518d6c5a768d9bc51a374f19a65a65ba538d129da70d) (br 55 (k 7 12 0x88982a316aa0a3246636505194584720cd61ada611c5f5257f1dc3b906444c19589120ef6a3122419762b1065188e3f111418832399d574717a6698a29d1a2b49928d1b5a82fc6da6286a3112c10c18ec45573b) (k 8 20 0xa1d6c95ad495a36a9a0c6aab611e36a9b4d372ce0b896a6f11273354774e286a0d3ccb2b8338ef435fc6ea82a182b8fc2b122a320c67bf9435cd4fb788cdfd3326465504ef7b11da6919476865652188cac2838721a90923bf68911a7941998771ac914cb2e8e1829892b272989826750c51a82cb3b8cb61c8f470ce6595f362441ac67a1aeca1921435461a245afea1cb4d30cf19889412659747c798f29a9c92d34e2215d1d7fc1830433a3d0d392877f25284a6a51e3aa3147205358ea1a84b2eeeab1064ad6a6988ba985d9ac8323a869aa37468a67194de22a323a959222a4d11a2771a24741b2d575f11b5febe9b937166475a90619cdfc6da60c13469ab08d1266229ca8c49899344d61ac93238bb3bd0c4fcc184a82671194354633ccd573b))))) (br 151 (k 8 19 0x169306aadd1519fa9a554b9d14c16e8c15a9a71d30ecaacaa3aa24ecab1ed1d36e232d12d2ccc134e3b2905cd45494e5ba69cf469aaa2d3356ecc45ea5b1342c52a62858cd2449d304de334912a455535294f645a16c14185e95ad915acd2bac15584e95266977b4b1aae95d22d545193a54dd4658ae45a166d956951d4b4a970e2756313a609bc5897a2aa3290a7b42d8283182ab0b4d25316696960953876e848aae6cb048523a41a16ad32da632c852b4d32a4c10ae41a926da458d0dd42cb3304de3d8b16d8dd2250a9aa8d4596c3442eaa98860ab4bd4c51d1b637a62ddc381ef5e85d55915246ee1d0633495515351554d5825db755628cc13256a43455a7665d0da6192559a6bb32d7162c234a36ecc6e7210db32eaa36e9b41) (k 8 14 0x4b51d4850d609eca30c14dcf7431374b5193dc4451a56cdaf74708ca42c19d89ea8b3b4c52d4642d5831d05ab063a8cdde8623aa1cee22ab2768ea621131d4f5374b53544d314355a555374b4ad165555355d9565eb7455546a1cc48988b6c0af8705f88a83376d8a18f665d4d835585f21a88e3dbf858a1996ab26edb23a88a6286c2c7e4754120cd35ec88a86bd996ab14665c2cc395665b6e8e25a9ba63115045053751aff8308ed0d1155d1c4dca3a68c188a730b37d3cc7a8e69a7a94a6e89a1a42c9da177f1b39307b42cdeb9a6ea31465add58223256cb4dd4d4142db8cc767221617ddcdb11d559b74765832cab8eb6e873f))))))))
(br 151
(br 83
(br 87 (br 109 (k 6 13 0x28296a1a8eb4e17b214553dc3915474a3c348ea8f31a59312624da865dc552d52c58c86e6dd22a96846962dd90a1694cdc8ea848ea169095ab5) (k 8 18 0x1054dc22256b750541a6e69aed4b0271dca69b827199371d8951dce65db2c8b1464c8dd609a6304b31d8710d34097aad0a168966993057634cbbe6d3712a28ab29691d444491ff36484952c91a3b94c5291a3b9761990c2b4b1234956e94282a8c56912609424852a73658dd34cb51ba9b96a96a52829313062234e1b8313260ced366f1836581990c3b5d9162642657639a14a330428d21c18a3cdb2cde570b12044a5154888124a94475216e8bb2462a0a188a5a94a2a9152a1d9633837b4d372841649143b745f1225da1aa54c81be4296a0a88b74a55691e26e12a91485965da1cb56098c15b052859a588ad5a97223c832cda65e8c3ae72d4dc86b4c8aa4305659830b)) (br 134 (k 7 15 0x51982548b62a4c1418a9a5a82146889bc8a9525b52d414e8a58cec106f52d82791fc1029b2cd829105b60a829d2a52a2755ac913f5d9824190a5295b2d192688449329d214a0a5aa56089d174ad10a56d2db2ab12d4289d2b592528a96593f2cdb30509f4e92a5684293d130ea64a1cb119695a48a52b8a52b50613ab33063ad3) (br 142 (k 7 18 0xc11428a97a988ba2c8ca5c9a3551f4b991352582952b43ea7e4fd35a1a2a55582b515aa4864cc4b92558251906509313454950cc15ad2c9a8b598ad24c69a50d134f4b52762a608a5ad655ae69d59b4c255312d4ad64972689961731516b3169967051125c98268a932d) (k 8 19 0x156d3344cb3641dd4a34d6a324d34e8c95e8db364c10fab5414a98fe3256a36d469d16a4499228cb550af66214b4dcab44d2b649b665d5416ccb20932d34a8549b660a74bd5c8951d4b52941424db24835190a1e53f5aaf5a23644e92aab156832aac3ad29bad4c3ad2a0a6ed31a66cc167b1529a9fad634555196699a33d2c29ccde2b2d262688c94b4d1146a15e828cbd40abad11f5315a95534cd15b4bd1f52b29079214d93054a4a93734c6cc153a4dc954167a96931196a53655a0d18aa66a1a26c9514419b668a8b374f52d152a15ec442e53a304d14a8fa3447d5a85490a5a93a5ccc55a2d57a2b45d9966dcc66a5265b21))))
(br 79
(br 91 (br 90 (k 7 13 0x5253719313113629a66c9ec64cc4a50db98af2a193120d133551eaa8ca26f1b2273f2b29d2bd2d628d34b44f1e4bd414d526ed95095520ac536cbd3252b150faa1a5a2866ad2496ce67e2b5435253d3693d4e62a20a2f87f41a267d5254398c74a4aaa0e29bcd4a4c7505988c52562b21) (k 8 16 0xc920a86a424862ad3139699925ca742430d4c53d455a65091534e6e64b642ecf241a8c3e95236437b4e2a968952b5922eca91498da2ad322ad98294d1a6b3456434113d4c5a6418d32ecd5365154b5292aa5ca9321a08b944d49649843662a4c52946d0d6490643521a0a5a34cbb505436b0de6289d505b24144289d95a36a321a4eaeca9648f2418d9314951154fd2a6dabcad508892840daa18aa542a60aad69a6426c7b0deafaed4b0a5454963db2e0a2e4a929acb1e41dcdb65d7654a865a28d061c4cb2863ba8ca90deafaec94a234927e8ac4d9333)) (br 155 (k 7 13 0xc50b5988d326566334bb196959b69dd3c56ad5bb210b590cb50b04b69ecb28cd5574de2ecd52cc2cdba336629e97335204db4c84c9aa5ce3c334d54c97335294db5ac541b6b58aca48599a3c97a5db022ecc66ac21d8d9615acb2e4bb3353311) (k 8 18 0x4a45348465a926e91259972992628b06f599bab513382921a0899abb0d15743968a09bc15e2259972996e94368d3d4ad2d4a50546d6a5f1214d65694a5a4748b4a541989312960a8586126252a2c9986869a66239712b42cdbc3ae64c432cbb3796add5591b42da74f05ab7556b992b5569669dfc4147928498ad4dd238e65ad0b378dd418dd4c5555fd2ba5837a22476989c5cd0b66cde2248b55862c3531a59a64345a9a6a0cc486cfc669565e9a65ca24444b94c96add238dc242cb36ccd28cde4b5413756155494a23494f6664548aa3a54b7454c146e942d52ccb94c8dd36cc55a9dc335329986e9a6cd2ecb90ab26d0b46e9e6f0dd90d04869b733a399c19b0503194777659666a8d65cb744a9116eb4d3232cbb2ae662e4a12ad1687)))
(br 71
(br 91 (k 8 16 0xc52b45295ad31695653922a511e49969d74a11b211256b4cbb3645db1533051764e9a72d19625a54b4ccb36626988c15749d4b5051826f2661a94860a0c6ca0a50a453913a50932bb8a841ab54990d0420c4195aa9829439687d25445489295229ca62959154c4a5418a5445212cabd5619641c145260b2d161b6afe38a922caad762a45596621d42bd21a8aa94a4906ad22a9569b449ca9218b3f18a6c9ee2652a620d59fa5b495e5715853925ab0a727b0da3dda43e84a416873118a96b063a1a73d27abd364c12972b2ff431a660d54152328fa836998331106408da3bb149ca629495241b44a5a82a1a265e9555058269a562a5b549554c120aa0aab151052b4a9b6906a4cc642b5) (k 8 17 0x4854b20cd314b8e90d9692d4365220cbb8285ea25312825ab045ab764241483858d1266222045720cbb03886a1682a22914e422cba889031d12cbb20c6eab11148896418a791e161398c6e84755a3adb1322626ea2ad127e8a9ba5897660a655605f2eccd2a4b125556a5b44996d99c2bedd285b625a51e7f1d4ac4c99c68916bb559dc10d1b2ce1a94a162cd4d90a2a51cafa9631906829a6cb4ad0b2ec9c92247515b591dcd9214471651e962ac63958968583751240aac712628aa0d76432628aa17932cda21a34b1ad1b29824596dd2853287))
(br 67
(br 87 (br 155 (k 7 15 0x9c9794e4bb24532c3848a66ba32cbb1468127a3697ab7295314e5a22dd352ed0ba0c5468cb42862a456822ce9e98a5b1b0594c4a134da3292825986a8865baacbb1bb2b2cccb689332119a509962ecd34c92b42c431965da17772165dacda311) (br 59 (k 6 9 0x5d96e1bc5dddc83659156ac148aa7295a1690a0aab17265a7aa48c12ce1b2d0c128c538692b90a2a28d0d5253d6891d2228da44a08b337cad32dd) (br 179 (k 8 15 0x609768d996dd1ba4492a65aac65966a141486b4c9096b66cb4a0b8757cd39586a96f154146ea5a98c746a947770955b90d5615a449669127576083c3ae6afb7448b4d052228ea0b7765b44689966692b46caf84ecb6e8f22be4ab2cbb469151e456c154219b110aad156995a360b32b659771519a6ac85a69921a11c659be0a509568b17657d165dd965092d55ccc29b2b6ea5aa492b1bb214b4969a62b5764589e1a3754d2cc90a5b0d828b927a98d5571243634e62b41) (br 167 (k 8 18 0xa1b2c286cb31883d9836c1cad0b1428b1a660915476d24151dc691d444da304958c6dd90a664310534e5619a965da16b32c65d95560d054565628d338ee4c2ed1b52ccb21aab265baa08cd374d52e4cb8291546d492631d4854306f6ac35a7771514f51519695ad66f0cbc3a65ba48682344cd32e0a2169946ccb69a5bc723a4151d455222228eda4da4af864351dc68dd4c6425190b5992b474a3c9895c546ec851b4751152437696c3a8269a1731436efb714b42ccb4895a9c9768e8bb2231d4e6efa70bb32dba4185da8699344cb6995622aa51a299c445da7359c3e5c6ea8296a7a4b53d8282cdbb21515314d54128b05958ab4b622575835161a2832143511858d34363747) (k 8 17 0xcb0cb82906559a6811338a882cc6421826ed0e3b6b1696893299c449cd64b988b50662a4a7a32e865ad414158f52d8395d1c4550d414a1c392b69813b26dd2cc82cc515689052ad164a52145683b7262a4a7aa1e9c2451d558b3354b922acb828996992b434455113590d5651165956d121b5d24298a1a8ad05bb7712b8a91260adc1964786a1696a522ce428a88a8b38ed0d731676d22a4551d6e94a59d548ed84475ba5994b4920a85a528aa3b310e228dba45529295970d6889582e19ad6a386589647cdae6474cbc3b74791968d0b323a843763a908dd5cd555862a23b492e4dd98b4d3222a9894b0523423cb4ab458471566592b0d5266797))))) (k 8 16 0x6cc152d0814e9664ab4cc91b24e946a114683182b4952a28c1968bb2ab393262a1bc254df1546c6e3049c976419a71521b2d228d309d699466f13acb22ad9828569729ba0caadd54990d0409d2a4fad3364962d8f607f4e9f5965311d414835ca7a988954c5154a521a087d648de610a908f4b6a97a4b5761368aaeca1659152cd922cc892e4c960ccc4b4832454a2152a25a4dc55452844ac9b8a966d5214a55184f62a94a22968fea5354ad3463fa270d548519a64daf4a6a2ad52b576d10c1379059b8f2418472744e8da529fd1d699422ec2e53a5692ac91826f20a7920c6c95a60cdcbe99))
(br 91
(br 90
(k 8 18 0xa1314db13062cfe277712b3ea8769226a4a6e36656b4a867b1a2a52d29ccc44e53aae8fa286206568db4ca6b65424144e9594a69682cad6112a418d9576275519294d0cb49326c85d1f54d4b6529ccdd8a1859bce4bcd0458e5254ae29cd84aed54548a9949899ccac9495264a8343688c792a389e589264a90c540a3682ce44db641428159cd9aaa5b592c65daaa6cd067a2f44dd76c5176d126c750a128cfa34eb2549328317a4eb26631512da48a1a7a6aa5b4944e7e27f49bb92db8ac29c93d555615252bb4943584a1a5b4913f35692b0cad3d5a4da5855508136653431333d4e62a50d494f58226ca1264835244d85234ca326d06274be7d13a4c89482a934398c74a1adaa4aaa256aa87d2bca32729d9bb143e95da1aaad18a89bd5462cad49608388fa9b0faaca0cad2a456a643258a56a766321)
(br 104 (br 105 (k 6 14 0x4550d55d0a54a944297a528f29121a5e9132962a8ea8426257c15114295a8ea640da2e97a89a7aa10c23a9f54367e2a2851350e5222a7d2b4bd909394863a95) (br 87 (k 7 17 0x50d3108e1ab4d4442446d4ac74ad296864ad8a48692454a99e94d4fca5868c5296630520a8da4341051b15434c62a0daa6a7b1582a36414d52f4ad90cdc0e2912e489314a9295563c915535072d2ee9f84e66eaaa874d1335d2733d1529ccb62a4dd2b4c6521b52d2b6224b63a5361aa1) (k 8 18 0x4dd4150a0a559326a93b176338bb50cdd411422546d4c8a16a97252c144d8f24c8a117c9b5e8795554344c9b4ab2547152c258862a96892e4b12047d106bd518c51747d2f5365694b2d041ae6aaa969bb14d52f52d12a4c912ab51c848a94a569aa4ad4716405f8aa22989f44d9b50d4c962bb2b60a9689b29aa304c5465d5b42d0f46d8aa223eb152d089a62a1c55215191250d2abd2b592851923c9064551d415420fb154850d415564c95a224790bc17d8a17d2a44d7a2f4953145f1b4de1bc5d1b61ac9113435924f1aa1f52a52912ab21a46c79155058a9120f296c545e59a8546910a315498a9289a1a9e9fe0a29a9e95b059b8598ff051f4a52b65a1fc7d255562547d4b4ad435922541068552cfac88b2262852961a56a7b054b49695a86b24bea9))) (br 153 (k 8 15 0x474992b456d0c17cb386d554914244ec25c95a44d21aa96915e60ca4a98690d9e89f96660c36922ab1532cc1535072d1824e4bb2855d3662a1830d948c14fd159690d2e555526434112a5895e454a58f691629494e4994e9132149d5c85b5552f9069ea72a493945626c55d8bb2ad525553d43489d24a4a7ab96c896a274d2271565c1482a5ab9850447378a76d183678695a5c8a6966265830d446c218254a54ad1823e95a8332c9f85e9bca98aa9a173151798313aa90513a9fa5a549830da4851ddc077cda96a3379769b1ce86c9) (br 160 (k 8 14 0x1492aa98c4c9f966d52d298b2c5256989a7a5cb646c9322549d2f6aa31a659b355a1937554c950d722aa83245711424e93638932a1aee7a284d34149d326631507d50eaa98ca432582548c196a2a32444946649a659cb4649a715146699b69d2d25184ea8d69649a6c1378d32bc9d1a696d15152a4a613a48976c936c6493ac14cc34416da354adaaa5613a51b252d414d315e5319682a661a34c435a66cc152d3569321) (br 181 (k 7 13 0x4e63a555693662a90b4c8ea432d2730528698b2486a2a166a315ecb14944d8a65b660a2ecaf508bb0ad82a3b314fc56acc4eb048e8da28d132a52a2561a4ec548aa628687d2e4a94e95a1f11d9891d9f8958a9fd9213b1515b1315b210de3fc75a699) (br 76 (k 8 17 0x1111731547460a8a3f952102892e53a4fd312cd8a56877204bb2aa868fe54a545ca762ac91b25d95ea109e9421689a3eb14aed349d8a86292a2746d5769b156495a135aeb14952b6433711d1d4a52b55e4e95d434a91f4ad274916484d9063fb2d762853f4549d295b21fc909b22c966a324451a74419463f88a2caed8b05037a943f8de952762a0fe9527626276229095a1bc456fe7f8eb4c4751522a9095b3755921274912428a93a54b2c65b660a44d114851569e548e9152e45d9462c966c50c186a2a54a54ad6484a93a64c55219b89d314b92eca90ab28d8a5db644e952cb828d928d422428aaac83698a134cdb3055f87) (k 7 13 0x18a65cb42571551922508509965cc553b3714a314a14f67248512b497265c1498a1ac90b927a9ca3aa8a860a64b645c90d96a6e4352d64b0408236a749125498c74fe2767f5987f3386ca748910aa12548ea44f60de324fe9d214474fea1244e60feaba852124506d3)))))))
(br 155
(k 8 19 0x568d6b33053b1aa6095a5054f5d8bbdd8d665a76dd0bb4d5ba60aac099488ce419bd7f0debbc7848906ab2ec77528bb9ac542d5ba9a8911d4bb23448ad62a50b6c6d8b3346422cd155acb451dba1a2dda281ba40942d11bb4f37e3c264deb52962a2d66b2b22a9891a508dd4d46692b4e5ba4191a4e56b153786f96c6c204b595a721651df47394ad4a2d5b70b02d6565de3c3548568a954136e2a4e4db50617291a26e96616a6697648a648920428d96a54d62a19a62539bba846b2ce362258f2952d4c495a724ad4b1585c14335462b6d2375229089d8cd2f4922ad05c08c51ba55b04c65dc43659bc4c8cb3353d50c2c4b4dedba78a52d251a42dd20c96a43051394acbb8a94a2f662225baab2d24c68a9098c55ad269c2c50b6da311)
(br 163
(br 109 (k 4 6 0x375311ba96c7496c348eaac4b4a186aff4b) (br 133 (k 5 13 0x504c14c4167214fc69d160b2b46c90cb416698c853f58d4582a36a5942504d196c34969a711) (br 49 (k 6 11 0x34d2124286b043b8aecb132689171121a48529435119889b32d1b6e91b9f83ca34ab2d4996089924341176b5cccb53b8dd2653f4c45da9655b04ce6f) (br 43 (k 7 17 0x34d414b5290ce869e9179b32c90a5269a832b52d1b0cb4ad1b5cdba32d1b96a970d37661e56a5a37050d368a66a7c441a79b4b63a65a9634d4b2870d9593325b0d948989ba44c752d32e0a244672eccb52d4f1bb2b177319093332d2b52d6348622ab) (br 59 (k 7 13 0xbb4b57346c998a146e825ae6c96a82828a1e1d9b27a6ecb6228ddac4b63a145a0c3656506521126e9031d19cbb82a2250c506872b90aac25632ca1506878746ed619694daee6270dd65b3628b1d4452155a36331316ea8296a0a4154195a5228505196ab2ec6ecae1a12bc3c14ab0aba1a7b2d88a364b) (k 8 19 0x8e842448bd304b5489ac18a82a8ccb27ad568a665aa0ca5a0a20e1a88a2c2ecc14ca822652144531375a267176608dd5ad2b46d0552cd32ada25ad4b99a824acab26d1ba791d1a6a0cc4cb52c485bac39a6a5a832b4f52d19652cd38eca45ae865167a112ab61e5632d6da5c149692b688c14ca671125a4cdba41468b75969592d6ed2ba5c34969419592b82a22869374f2828294f69a971b239bcb98bd35481b3afe2f94f0cb8296a6991f0628c6ea0a376428d91ed65e46e9a6a5c752d182448cf2929694a5a69d3423a9f630cf051224c4cf2118253ec690c455608e5d9bc66106ab1f8670659b4592048ebf9bc832e64191682afeb5976516569492b2ee1a8de4c95ace22f2ebfa0a8dcfc43258dc12b23aff4b34f0634d4f52cb99a665a964746ed626c6e27))))))
(br 133 (k 2 3 0x4aed705) (br 109 (k 6 11 0x1a24c86634499b9b744caac9ca5256d042451b2ed1d0cb305225da3b0d283316e90d4a51b4451d9691d2451b4856a77) (br 59 (br 49 (k 7 13 0x4ac2d5aa609324b5964778f7309148490d05336e898a528ea6d1b5a99396e6c8e8b5c7511c98bb50d2b4152943482c76eeab10520ab5345569691546e8250507b721a98a5a2ed39a0e9c98a5a95a5286a23971222ad214c8494868226666287154c5294ad05177b5c756b87) (k 8 20 0x17714195a1a5ddb79d8a0a5b3d4a5494ad054451bb5d7c4c53d4adba5065a4ad3b26d6b9b086d65350d882cc543b5dcc9de9c44515475216e9439692b24448a66bb4ee0a5ad214ec6e98b2b26d6b87095c54a56e89cc556ba09392ed434365a94a0a414814b63a88a42504bb4ad4950c5dc15290ce5dc3432a56a196b284bb57d029ac76eeab1a2a096a96b4ec38a0a5aa4a62a1d9d73105459965de1ed628c999d89c314d5358a6a42dd4159632f0e21aa19358eddd56331336e942486822651b4856a8290d4ad294151b4767e354c1265661ba4e683154b52941451533b5c7511485564b10d4c52b6ea5a2451b4ad1d5a9114d60a4af8623686d6577b986ea5a86d646e96a82a9496c470e2ed054851d4445dddd5657)) (k 7 15 0x204a32d244ab28891b486d64365a262a4a7a96a2a8ea1addaa9a6354d32cc48b460a6f12a236cd354b3305ba374c155921445a69925a82a228685daae87331438aa0a50caaa9f154e5314b6b21569da56ac9be1b41)))))))))))
(br 159
(k 8 17 0x46eeea99634e5b715424b099256cdb2eda92be32eee6adc451b2632a09579888cd35611aac54c62632636969712b54355c8ca7a62c6e12aacd4287712c3394ae36ad8b7cad434cd31272a1936a5a67190d1314f650cc531c6eee4ad1950d1b57f1e56ca6a73772722b49cb16ef1b55f064c5394b42ed41a6a73191a262c6db7050d54b53e58d76d492d64a56176ada56a32ef6715dbba634b2c69cb6e2a25ad127296b14ad4f4355159cb535f4ae1329)
(br 87
(br 136 (k 6 14 0x13eafb14bd354c10c14da5665ddcdb2635320a5091454d056597a6d9825320a9e8829b69a9690556869d4c453557ad113d4b58a56862a7e0a2b505689a615a974b49d455aa60c244e95a99) (k 8 17 0xa696543285aa4258a94c642d4bd316333526b3130e8493329a60c26529acb425b4d4e6332b0bb3169a448cb3154a98c14314a14a8911fd3343946554bb4af1e28cb54c7062eebe6d85e96a472c74328531a0831555a6ddd412566dd7e0a1b69f2ed2b9a862d35312ba4f946aa977439dc544ba2a2b456b455d2650950482a2b8728e5df6c5da966d94c82a2b332baa0a12414aaaa715c3ebc9da8e99dbe862ee11a5c4ee87153045932efe41673211194556a8488addd8358e76a08a34860a484b528f9e345094e73e4d5314b52142496d1c5ecec2c5a225dab0537868c65314d49942458e77152634105895aa1689aa534b562c17471b))
(br 79 (br 132 (k 7 17 0x4652d6a95a8288362a9489862a8c9d2a4d332462912bb9db36a5a3665a5c52ccb18a50aed2e1f44b96a9d2b54b770c94cd5532e0a2d4b128d059681ec9b2ecfb1952543555ab4d226414b5508d96285a91b4bb14d9038cb4b52649d62b254609d51b14a134ccb4a88dac29ca2246e6aa9b14cb34e7b150a3464ad649424b9a6b3) (br 136 (k 5 8 0x9d2544eb14ad34c414bd2b5b269a9c3292e51ce61948325c519b26d9ceee3552d4f6264b53733) (k 8 19 0xaace429a4bad66a1425d8a553536b54e5336a98a2b68913aa52cc32d3b4d82c642bf4d4e6332b0bd9a864ad56f5155182cc48ca761aab5c3a672d1aa2d4a74ce5b2905da274d25c5ea0aa55a9052b4b54c8d52f46a9b66596705a09359893b61e5b1b142314bd355464e9b26993527a9cd7c36e3696d35531a7290df3b12d4a58a4aa8c989365092abd5a89ade49ad753d27aaed7c51919555b64a96b4d54c276f2ae94398ced322553d1b3054ecdb539394b5312ef2954e6636c829b69ed7c4f4b34c6e2aa9938fa0c5415aba9ab35bbab227377aeaa6414b5a388aad6529d9574e5952984c56b3b5dd5954d475545aca70e2d4cacd4db4a4649b33b378952bac3b144ead4ad4f532324db34ccb4e54e143bb8b3a3c16665a4aaa73152ce8321))) (br 63 (k 8 17 0x554593144d62a32dbfa6a23131118a94ec9d8c536321ab358a94b54e4235495c5521466522570929c69b453388ddcbca12a99794269ab088298b091b24e9a779889514b494a5b092428aad5ab3b1923553d5345192abfa76b1c56522cf154f6669588aca53b968a6ded2b4eccb257578994d2944b576ada569dc560a4e496b56bb4ad5b32c68d692ceae37cee322650907b518c21f4b337973051612ce2a84d048acee3622a69ddc46d46549a6855848aaeeb4905a6c2446d46356120d551c26f24893a6c9bc456ca34aa6992b65de566597721d773388d7c4651546d351a4d5cfb66b18aac55091a964ac7194ad210a934da28494e99c46ee1766cc6ca0a9ab0a9c4ca1311356776f) (br 175 (br 39 (k 7 15 0x2fa76d54f4c526a33e64ac735628bb4e5ab194cc17665c26529dcb52b2d24269a426c2abc4c2cd5b8ca565365b051aaa0913948bb9aa561675750e76594d52caa19ab29193410a15d8ea64cd53b37c546886aa2b41524ad424a0b44df1b256649762b9b225b9f44d69456ca6aaa612a5095b891828ab5469d4e122567b594d515abb34da311) (k 8 16 0x4b51950cb316a4152934da266cdbae99b46e13bf11382a233325a82a22314ad5fc4a5a2bb26d9b84a262e37726d138d84d6128aca49ca8aae96719d192d565472b32941519425139985b2eca6971a299a5a8494d5a62627abb32539535558a90957676454c946652305092645db4622147054d52d14d4f49d829474ed8a968a0aedab19237131aa2accb4ee1289ca4b1ae2aa9419c8d53a8a12cc1c4f6c564c543d8d26a87b08c7321d7744e664c9a3114b9bc51d7158e32999094ed054ce5a95837c142f2b55055d37cd42d66aaea0a62c249dcb495c56364b4a934c50e5a8aa57330f66ac249988dbc4d4bb8ca223679b6a63695a524a5054648ce6cbcaab2bd1882a273b5ed2b299154ae6757)) (k 7 14 0xd90b59a98a5160a6ac6533135416333105a9a33b3563299cb446eee96a772b2329e98a82a7699a5696c2450eb69896660996415ab21155326825de9a36e6a1934d5d57f58cb1aff434ae7715266b19a24253312d51b44f6314952b4d2345ab11)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, true), (135, false), (139, false), (143, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 113 = 0 := hmem (113, 0) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, true), (135, false), (139, false), (143, false), (131, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2.main
