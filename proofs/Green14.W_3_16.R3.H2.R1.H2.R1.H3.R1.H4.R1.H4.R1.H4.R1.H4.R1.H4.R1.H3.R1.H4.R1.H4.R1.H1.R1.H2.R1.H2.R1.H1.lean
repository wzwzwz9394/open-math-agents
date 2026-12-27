import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H2.R1.H1` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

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
    ClosedState 114 238 (0x408020020000000000000000000000000000, 0x402107c8000000000000000000000000000) ∧
    ClosedState 114 238 (0x8060020000000000000000000000000000, 0x4442107c8000000000000000000000000000) ∧
    ClosedState 114 238 (0x8020020000000000000000000000000000, 0x4442507c8000000000000000000000000000) ∧
    ClosedState 114 238 (0x1200020000000000000000000000000000, 0x5f07d5400000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 126
(br 109
(br 164 (k 8 15 0x334af0cf5365ea292796a4a2c6adaf7272f6c6aa2a2a5c5ed2e522e24099e55b149549555a096d134546aa89614a3c94b689ac2a8662c115e6684acdd414c58311122508a3aa6a7cb5415154b495823054166c2454d2f25e9bf2c2bcca48e9d564c497a62912b6a99ed41b889aa5a8f186d71274dd6660a62af5e8ab2d497304af67b4483ab6989429695e25e9ba9649ad59e2bd9a334b513a5591e49b5ca9ab6a7a4e98abd7a2bd8629a67a4a98ad4bd5f8a5a8325244928ea8925284a5582e1) (br 94 (k 7 10 0x1c3312a270971576637926230512d4b33111714d55d98a222a355504a14c5c36915168aaa556225b5374d6624c64b5926262942297252853149d83290cf2bcc7588cd508af33da219e6bd2d6725ecd49d8319) (br 136 (k 7 12 0x34672a0d3c5de9f352e2ae98ea7a6b31141688a3628af306322a75bb097769d8759cd7a7a63332cead9ae98cbc5552a5e54b4e553688c54c7325a559c794d54f0a54d391836b2d61714c639825999cb5f3ca6a73bb297a7bda6b37) (k 8 18 0x2f698d1d354bc68ada515334d6c2334c18c95d4d6623066e2629a9c459d6c68a3295b99291648962460c64b1344e142499dcf1ea111950a122123ca859a494a170a144a50949d716099a183255b555709832327107d68a32831ec8c9956d4dd425748116a51b8484b350b6508d0ce97b3d5a4e9625a9862d4c32cc298ce97b3d31688569124ab44a12c4b4ab298a13832ce634b19ba4ea7d059a4cc50cdcc7c9d2f282cd60abc2323895ac1314e1408c5232aab052a51d4f4cc4ceb7674dc4be722c8d2848b52be329bedc4187653d2a9beb48ca4e84a73a368883a6267b44e1cc883ab651d1d2f49d37c788ca12c14c49ca62d13870a14f4dd2eb7b04e12128ca72d1a998f69d53232aacbca2c9ee24de6b2d))))
(br 99
(k 8 15 0xafb14a38f62bab8cc56228f315c84953158d1e5214a19b49448f6b3a63478c8b925aa6c46a6bd304a6a5a9897294982444a1946aeb1459b445766294af4c158c2c43931495196696a2f5624c5072957249d2d2928fa5b0726b3168830a4e4b9e43a87e5eb022754793a5292a54b160b0c52d7188a1241d1b58831622b92a6aeae29aac59a2964b52a66c45414a5192528cac57a1329516788a3ead2d4b3272aeabc2bd2a5d10b4e52a6b09d88ab24451f569661cd5e872629a84aa6a5a9ec5d96aca2727b41e3e57ac44e6228fd2da21e4b7a964ba54af12e57ac582cf)
(br 104
(br 103 (br 96 (k 3 5 0x9b22cab2bc97) (k 7 20 0x871629aa5e272b6d9d315857b1677188897d589552f1eb9aca4d29749162a5c7c26cc543a5e5896c4b51f58966770a399cd526696446debd1221dcb325e3e12e779692d1cd4b47c8b25cd25ead46055f66d0b30c35e669bd752a2cb599c82eb35564e233a552e2174354d1b35861a1673266a18ce974389be0c50d599a98b41264bd17562445352c49aa22adce65eaf)) (k 8 17 0x2ad2f5b2cd3126a8884db5caf11e578735911fb3262a8cd457c465e1aeab34c97a6ca32bed62bc83a1ea6136ab1ec839129893687a392f10f5f26ea3cc425a45aed0e5c95f074faf498851a3c88b5c47c9a348ee35e22975582f60ebb2d4a328f312cd3e13a60aaca31fcb31668725a50a7e5ed51431fe0e9395b41d3147ed61ec445ae57cc4479a64e55f0797897d6c5592e69c1ea641c335565194297a38a326e4ba8ea4cc48f9424e47357c1d3ee1166699272ccc157893aacd326cc16b9314fc2c2be4e2bd0e4b8a12f45097a9d1b45d96c6728eac9627310e4793e7917647a445087e2da5c4d68650e728fa4e9797b58ea6af272938c1abe5ecd8384d91e3f95f2f5044acb5822e56d52662c3))
(br 154 (k 7 16 0x47c5cc44955045cce48895596c244459e8385ab3cd3a48cf92883a62c32fc5c95a5596224d6a4b9674bcb157b3c678f6d34f8d534cbb3b89534d0233cd534c5f97669a7d16e101496b4970949a09425ca221112559e58956b959b3444aaa4a95a0d24495b31588a5224ad1124cac542544892945ecb366a97315c85db5ccd12f2c4bf2bccd44a925ccc43352752e92a0c1dc2bd) (br 164 (k 7 17 0xcf3350928467c450b097216a761b04aa942122a8cbc5d94666b0545504a3a8260c9d1f4b43055197a3ea2a5aa0a863230cd335ccf12a52cf251b0652224a19897118481284aea9751334aab6a6b559928a352a97315c8cd12a21e5ea594666a04579a64792f52dae334d3438cd6193ed09bc66a4c439464f97eb3d1dc23344eb6ad58c5c6af25beb6556baa5955a8860dbe8b2f47d414c622bd) (br 94 (br 179 (k 5 12 0x11955499232b12bac4af2b8ad2b92325c95b5914351632aaa3e96d45411732919e57b0450972e1) (br 184 (k 5 9 0x1765f99aa5b5d7741c699765199a5053158931545295c8a8ae491889c35d) (k 8 16 0x1a7191625c9c233e228b1a62ed166311958a22709729f1625c92f29e22b30bb334a3a0eb18c8a597666c65424a4a1545722965d99b19608c14b682266d751d7718a5ccde222e45ca0f55495c35326228cb18c96570929385725551f5053188850963192e42be32c154541252a0b849bc46a7a320e304e12c57666856aab31254b2b85191c2b9446bb9917741cd78c94252ccd5c8a58cd6b95f196091928e8395ec1a09774dcd788955495c22b294ab73119a4c4cf19a7b58c6498a52b92d2948d35cb84a3a828fa6711aee3c286624c4c8a62b18c8519a7314a57231f31605657094d5155553d1f4c6220938cb22acb42b16044e99aa10bb33632c125a9bc4494b86a78526ea3a0e50d41acaea4de96464e14459a0ab56e62a096b23e32b119ab919ae1286a09aea3c46bb7b))) (k 5 10 0x2ee24d0b69c9f4be6e83b5458972cf23e97a0ec3)))))))
(br 112
(br 93
(br 139 (k 7 16 0x131374c123c2fc699823f06661eac4b9aa60e3d81408bf318bf29c8f458dd4fa1415a51a050a319a25b1ba448dd25d2512e5f94ec11124b982a3a49dc335aa305465ac8f28e72149439af5b1af3709fb5acaa0afa62d5b5d68f4f8d835d836b63d3597cb425c8937636a18979c93225cbf56946a11aa5682694e8f14ed5494ad44841a9292a3c56b5cda2c4912d5216e92729c4b30c25b5d82bd) (br 97 (k 6 11 0x9710aa723c98abc1dae63194257c344d8b3aa72f2323cd0d4e29d0e10e2fd4d5e54c2749d1ebd03f23d0e4c4f221ca74c54d4365e14f112648f90a7c6a8ad355bad1) (k 8 20 0x2ce5fd2447af48f91ed10d728d4726c875e9a2224dd2925095f0d21b35057e3db30d8af29c87b584ee587e2baf44795ed13b8a721c4f182774d410a6ab74c15395ebd346ce12c7f23c874582b4d553af4539bb3514e50c34d12fcc72f1494791659d3522e5f5f0bd436d2bb85894e8f2bdba3269a4bd4c25b2f4099288897a4258a2490cc49394e57b057a17b3125e6a5b4a7287490c1354cd479aebd284af8686a92f5b14690a5f3168aac3468e3548528ece1625f94690d6c51d25253b9692f4d59b94e43521a68d1354a49a2b54e52d14f21988439629094e8f14c5ea2290a14445a22d66a86b540be3f8e6872ee4385fa39dd37b5b06a36e86ecd55d18cab524a39ab0d4844958a6890d6ad4d2e9f)))
(br 105
(k 8 13 0x24ca4a72cf1ec9c96a58b74318cd23caf2fea62c4a308b438c72f2fe8e52616bd1115266e444c943a8e989496e94728e4392f53a6ecf3766a9f0c656d16272931ba87a99314f82b55ea4a548b67a17210872fc6329c319bcaf97864d0d334bd9e4fc3427d0b6e845cbd0b51e6251caf83b445952d5192625eb52f4c94f94f4bd475f89325aa30cd49a9296afd8224ca15252d2922065a50ca349b054e292508a1b1d0c4999353237474bd9e24297a9c8716290a7dbb17)
(br 102
(br 104 (k 7 14 0x17aa316a55a3c23c831c4952b4b12ae0e6e8fec326c36d115191155898aad869704ce0cbd0ed464d83297b07505315584bd5383a4e2725d8f5ec83a9e9383297ab1c1ea63b4c58685823dba98902ad4bdb6af) (br 109 (k 7 13 0x17b64dab33aacaaa8c589074b56a8895a3051141c952b5562c48912d4267260a2292dac49a5b5551a5c2245b5694241c5b5892e51d1752d6353c97a969b21d461474721d0725d568f01ca82956092e988c194697a54656e842a4ab0b052f28d124bd421a5411944dc97b5b02a0ce55a1128725d1eaf0ab2449d2c5823d897a2455b2457ce55a12ead2acaf888ad1fcab21e0ecf) (br 94 (k 7 15 0x8f0ab1831747a8c890ce26cb65cc4f16383d4d171cd1ec3149aea42222793254918521988d5b4931a684eb552544896ad298a82a6c64c5ae34932485926a36088c8b219d123cb0c7b0f2872aca383a9ca68a19886aa9d12bf18361aee8590d226ce26a88aad0b3b83bb051111955c1ea6af) (k 8 16 0x56d55494c4dd06a933195559e222519aa97c65372b555b49255560e5a4c9286a7a3f39555ba5e49916add2b4217095a57957927559085788753cbcbcacb3749d410dd538b53da8335a4a548d939b2a92314dd508c107b24d826496aa723c6294e5aafc5faaa4392e304972d51ea33b8b52c4ad284da2fcc12b49d26c4a9925095a5aa8d03170ab33cb12fca329c90a5484926b4a42989dc84a86ca2fca3b9925304162a72fc97b5b022feaa479dc60860a12a71948f664913b9641dc856098a6197e589428d98c61942589b450a069259c61a5f8f2be67a4d532a68126a408de559dd5f0d))))
(br 96
(br 94 (k 7 12 0x19d0ac310aab28c519874b11742c93519572724e30d0ba585b24c8b588ab42d2745e4226cc32a645d2d2797860c3393c5d0b1ec9351a9c2ad2124f2f539271ec9314724cab93a3d4610aab274a36d9dc59da322d4e85aa63244ddae2e13c856d88b498948f24f10c49a966d96d86d71b65a5291b7494670236c4b5b688cbd2128f4a54c6f4bcc312f6b8939bb6e964bd0b24a97b6e4eaf) (br 134 (k 6 10 0xb128ca2a4298a522ac51d2aa711aad4285594e853bd946290a35c97519862159e10ab15f8c51b485275561269512a852754f49076a98ee5589524d21678ab186a9a978f978b0ccd31505254bdb6af) (br 139 (k 7 12 0x4e5695455b53d554a4aacc451d1c35e7253cc34b9439389c8a6951b5854850b651464892f28cc5c854e24a349c55514e48a54cc94eb95aa822fcd7167c0d058a25ea736dbb491bab888a2fd2fa4a42368a714ebf28d21409395d56b4bdb72d) (k 8 18 0x24ea1c2c3784ec34bc85ad6bb83b67a5e9524ea5a1667a5f8f1865599e37555526ce591654b7264bf4ab7937a59499cd4c9890b2accf4bc5ba48933494b1bb394de2225d379693c62a626e8b52aca7a48d255549374c52ae229698c2bd2a2d692989ba6d0bf2bc3d9932718e5e315315599e770af28ca749e16558579bcab3265e4bd4352497d553167a2c9690a888a349849ab4b561824d8a46a8cc326c51a5485069a48a39dc6996926b5274445495b541629124eaac1cb16ad4b8d72669baeeb1aac278fe9b0cea3a5d9e0d75692a4e8fe4bb0c9b15aa32ad1e4bc4b92a49ad48f2ce90ab424d5ab92ad7e2e4955b43924460c8d505ae0e4915066e585259392ead2d6518932c47224d2211b3725c77b6b755edb))))
(br 132 (k 7 15 0x83ab486ac45a55b88a4a2435312a86b0e0e56b1490b74d708dc84b14fa1acf09d50c91908714a9ba8d8cf17448c84955691e41d62d12fcdb1aa6197e678cf2ada214b56d29c0ae6b2a93075351b909355249ca42293479aa52a7a4e4a5278fc1db6b518a4d4d15a8db57c7b21c936b97e6a992a3) (br 81 (k 7 13 0x4949a9256d9264fabedd17a58b44d7077379164f84fb754db592655a16c52fc6497e6a89f2ad4742da220e98cbc98d1c4c527a3a4cab9a82fcf72f0c997a7c9342e422e4c5344429421ed3196b5c68a5caf2f5b61b6a48db24cf75b09723da25f9aa5e93e649266dcc62eb5) (br 78 (k 7 16 0x90b3cab45c9cb6c689b6a10d15560e479334915a6acb44aa966dc7c625314857583a366aaf419e3c9c46b99e85186ad4a8da3b85aab4b12e4838e256b153e33d770b120686cd92f4846b254ce50c672ec1d1b15b4c6862e4ce992a64fa624b932ad68856b14d186893c1c35e0e46d12855e91e25c4bd9e4b912ad12e851864ba3db6af) (br 75 (k 7 13 0x273214b49188a4a27c9113ec383b144fab454cab839324795ad115a92b6c486a6679b70d0bf5889bc1cad4a8c30c324d9ebbafc6b0859291e56a562e131619ae67c6cad1866bc1e422c54b48481689652bd491262858a68c1c4c67234a4a83ab5b6b5) (br 72 (k 6 13 0xdb20ec32fca719249a42689076db3c9ca924794e4cb742a686927072b58a10a30a4ebd2049f28b0d6197e14bb5b1f072b499688b1264ad3459e19e21d12ad23db6af) (br 90 (k 8 15 0xc9354d136c30ca7354c98b91b324d55e8d73264252caf688d72bdb7311aa8d8992b51b356637728e53a6e4652a46d774c51624e2e46c99a484cc6cad908ad2bda23263dc9456cbdb6cf13e2f4ce3f89f24d9e19c7749d5e2f4ad3554e19ead6db7457949545374a962a594b408793148f2551618aaaa636515624d9e619aeaf1866799349908aecbc98dd54b2c464c857a27c8faac458ad4f88b20d9eaf6881f63e3ba925087322d269f13667986d76dc1c466ba64a9242c8391e4ca369363d6b095316925ea62c9909492622fcc535ccf9491f5c91f64ab42ba9cca5554f97a6bc1db74d) (k 7 16 0x25e5f90e369866eaf46e8f267a7d0d1ba67b06db2224c82f4b131703071292e68abab4aad23c993081857b0723cadae8ad2c549234dd2f5654d44ca0e30d2d5d368224594a58a5cc1c61c6c5e8892e58b111865f98aad2650a50c619270793c8433d3190858b44b936c5897321242a49325ca15ba484909e4d162ce423298af4a1344c5888bd344a14785f986db1296e9125fa62bd34494972d2c855b2d)))))))))))
(br 110
(br 144 (br 103 (k 7 13 0xdb4bc34e3646d5b50e6ea9a72979ec091579a65a927812f60e979c424d7d8d91b3352d849928510a5a90746c84e055e252a1345092c65a34d7aad0c53895a2850a2553566a1218a9ab0743286bbc6d4b639434bda711) (br 100 (k 6 9 0x2228f41cba94342f0aa2a6ac7176a330aa2a6acd0ee8898e5e8bda28bdba9452a9112b4bd2ed0ac1) (k 8 19 0xa72ec872bc2ec8529d0e49d5ebd0af304d35ea4c20e51aecd331cb52157a9f0a163983170c15e94353e224fc2c21c9f508b6429265e8509a25ed0d5e2bccd344b9978af526724d4a1ac78f5ad4b0c7b5ae34f4be362936b2de31cb52144f98eaf24c5caf7074358c15e5ed0d6b58f071b1765a95e3453e63a934f302b997b27139215635799b5315ea989f2bd6a2bd5366cbe0e1cd4b2149a8a339135b5ade978af1fc5ea7e6e53aec4783890a8757a5c4aa169ab1c9ab36222cc8f29c93059974934b91e6391aa103ab1b091e4b9526864bea285cb437926b592742d4e49d8ebd04798d4d2f52a42c44344bd31e8694aa23fa4eaf60b0c588a6ad74926f2d2f47f0bd93abc8f6084de5aa2a7a5eb14bda6d514d49ad4d4b0c12e57a3f90f27838c549d359c9394b535136aa8c727d8a4f66b37888af27e5edb))) (br 100 (k 8 13 0x1115248529c214c6184a14db1c5e9a286a2e24b5163926911832153e4e58ea30c748ab254ea29489cb1ca342d148691f444db4358e519270916219c9ac6d42b2a3e4d43ca369130281236a12369a946b1a4850c351f525359894918f3510b639754f66a4f69295216db888c736d0d84b3459986518bda52db2f459d4d0d0bba497b270ffa497b1747a0e24b4924c92942619270d1423b9271712abd5386b2544ad248f94253b0d17142db28d8ec1) (br 104 (k 8 17 0x30c9f09f2e65a88b544f8c2bd09b3a8aa2652a0ea4add4559aa8a0876197a7936ccf96abc4f8bd6a86dce5314b44cd455e911862cd4a41d9e6d86aa7d770917a222db57a16a3088ac4a59ca12d30ea348f64091a5190e2453215ec34f94a8b867cb62285b1c83838c1c3aab59e13e67a4f1f1a467946a16aa1619ead355fe1315251f2f127226a294b551b41d7ab51365195e07f57a3e755158647d1142cff469322ccbb28cff6a9272ec6dabd7ac125e0f648a84254b1296864e4995266b1126aa9c7d5f135388fe4bd49938c7af92732abd86262a18b852abcb309957d5e88b0dfe8589ca5e83cd497a2f2742db6cd) (br 132 (k 7 14 0xd3334c115e4390b66b0c5a99acf3545c867c1cd55a94604999d665186952542972164d9468f6092757b6c46e7a6689551426d2a35b06ce5251b2bd5f47ee226c9ea529ba36a623e5c94257ad69cb0507495116d93d3356754cad36d9ec7147292c0ce5254a586292a2a72c125307495b6679ab0d) (br 136 (k 7 16 0xa63d96d97cdc4cd1d77169668d357cc59caa3492936717641ca72bd822e65abd15396982305496257160d532eab4a5b6d1544dd4466a34b3c2d8633485d9d5128e99cb59ec70b996a7231d712929c9734d11e639d4bd6092d4e4c11fc8d57858982c52629ec2d9adb176639a62ecb14e45dae65a09a5298b395256919e61a64812e44b4cf59ac59b35) (k 8 17 0x59b3cd530c5d99b1719a57b6c8f986c712d336923362e3366a2ec9c99a96c5ca8af42656ac0a923567266c34db1592e6eab4aa33558cc4619aa24ab2d25712bd7a45ca3638a49730b5b5516d8bd36c34e92b13561a1272ce2e2c61ac325a8fb5428f4da88af45e4e62b6c4d8af47d326998ac79cb04236c734cbb96863d45455a91731d1f9c846a4ec725f17434cc9814e6da204752e4c32be4e30cb92bea262b6c8b8928ea49986971fc8f6dc2c86861c9c56a5c8f2bdb611edb8bbfc59a1a35a64296a7978f2518d2839b61e49536d86495fe30c9b42ca8a4e92b6ca36392728c93b6d5ebd12e3f897599a65d946538d25cb55822bca325cbb10da890d9cad45ea166d88f1bc5b2ed8629dfe23ec33fd2e30cdb57b056329))))))
(br 132
(br 106 (k 7 13 0x107146669a6a1c345acd494a6adb18a8ca8e19eb12e2815066a20e59aecc1688a3a66a7aa6b8b045cb35b72d28e619fe668d3314a327489304a3aa631aed6616269aeb3559d3e41cb3305a2266c16dc445899a438a320e59aecc16888f41ca327c87335b71f) (br 100 (br 143 (k 6 9 0x33d0b0bb638c76791141d3f530955151963d745298218e95494b96698a5ab6cc2aee6793952d2754e0ed1) (br 136 (k 6 12 0x4d55d3452124a345252e54a4692a4e53ac70b333e6aae972b09434d55f42ccf63a4242db6cd2426898e528ff54d66bb18e6da4ac1) (br 80 (k 8 20 0x10d5e52acd2b4254db6690a4598e5da944a90ac131451976608c15290a12ac12ed3a20e8dcf53329f3526b434e57910a90d859a62d944a51b2c61a4355d464d15290a4e5439a98a2cec2a428ca86c110d36d359e9a290a4e94c1c4e99b3927abcc6cc5b2f1c28e72334c734e0e20ebba194733cc38d983b910d295854a9a26da4242a6a628a1c1d3921a90b051bb2eac254c51919ea536586965909a26d8bb9ae7491039b348528c91274c72ee0e2ecc78d8c75689e93a94d9485485838f20e56a36459224e946434db28b216097773) (k 7 16 0x6458158aa3352c3212425892146d65669164e92251829e8e6195667c3494a8ea7a4edb2cb21608cf27d21698db27c49ccd608e248c353517321dc89f2cd3536f560c633cef0d22c9f182b3a16b31825ab6c51cd73a33d5322c9f4d4b336f1e2d4a321a8cb34869276db070293)))) (br 98 (k 7 14 0x33c5c96251982b31869506728d7f5ad82928cf8882acd733c47832e26793ca3a7a6583b6c4961683858ab4b92659e6db1c2b6d3aee679c622095579a656c44ceb58a5224c3a184a9622bcad66b0c5798ecf0ce5ab6e0e30e363fc6bb6c9e9b690b3d8216660c2c83a2260b6d46d1) (br 96 (k 7 13 0x2a6c31fe88aad0b1414b51f4ce3225a50a5cd714aaf93892d347533d7185b6c9c8af618ff559626d9394959f0d286aa94349d0b4aacb21090aadfe2be94a54579d54506354d2e63a95860ea52c9c5adb50b51493a8e49d0badce56b25307445b64f4db4859ed1) (k 8 16 0xff30c54d350cf3fda693d25424d4bb2b64a41c6792651c96324d51949c51bfc56a4251c2d1224acf28d0b3fcab5cacc265fe214a126586292c32e4ff90a54a1a720a750a9257c1ca3a36b35a586233474cd9f0d15f1668d2beb8a8f3528f2714947e0ea3a4b19618990b3569463dac6162647b2164dab59ec71478ca4e9a9394853d2b6a5c9c50a5aa4cd60e14647ac561204b99292524b3588b6c96a3e19cad2ac568d32bc8f52e14859b77717669d6c52b3e2242d6116a88b6d461571115e479130b30ca3a195f34c50a228f91e47d11638a3c451f2848f5d9495b4c1a533747d2757b0c559195798ecf14f565555255352e6a9392d47ca15ab6e0e15e88966c32928889b57b3e36d1)))))
(br 106 (br 136 (k 7 13 0x98a75392cc4b5399aac49690ab909a8e35d4e89aae3072cd3196b4451519565a2bd244649025c85091b649729ccd44ea5b0b1425c993195985895350c657a325392e45092a649731942db6cd0c3318c53a956af90b3146b9ff671725d96655dec619575368830ccd35ea7195e9372f67513735e163198b712f4ab6db0414a5693a8391e27247a1d0b53acc59a7ea61e5194e4c9272b92f66ad3) (k 8 16 0xbf3fd6649cd759d4625d4ac1139608d38cb34b6a4ab5093b7ad895449d8152cab5128249ea3a512730cd3949a26257330cff8cdd44bd867f94b8d60aba186b9b04799c8a31c41c4a78c96268e056a12a286a5cf58d227031914bc094a98b048dd04439921c85389b8120d1258ce59aa10b9ca58217360a867234cb516aa10c128cc6912cd10653ad543818ca1449ca705da9d2a6db0c6924468bfccf35d824c4994a494b0450d6b5fd33a8c656a30527282608c1b493d22579c0c659abd)) (br 134 (br 104 (k 7 12 0xc133cff36ca295a60aa25649932636564c9464715fd6da1af42b58621db62b4a53059e2632f2630746cad1078cb057b810e22f8b53059e7f9b62a27156c388f62bd464c8a2cbd825f5e85795ab5304cd3488d8bebd1515edb4ef7315e668a531582b0a87651822645297ac10bd3255a519322f5823bad85ae04bd19a60d9506a1) (br 100 (k 8 18 0x1454a94a92b04b1245315a498a4b611b64ad644ac652124a8d99e8398214a4aa4ac146cd349d249281fe4a9aa8a4aa7455135839e456d9533e4a83d8cd328a92b069209ea954560d270277199262c151569a48d290d9498a32aead214334e63b13056960521b28a5c2b2aba83b29cb29c460a3669a968a524a59a9954d4c0ad2c7ab3752ea392ea9d5952aa11a69aa9ea5a7ac098149692bc949496d22d331ac94549682305458ca42bd) (k 8 14 0x2f4af18e2bd865ed0cb2b02a4cd43b97ad311b62850a8b2f4e64e30ccfa18cf69c840ab34eca58d5692c48a144869cbed260492a8e9ed26825252550cd3988cf36ca298a9287a3cafb4912a7f8a1cf5866d967819cb04bfab64a9421870728c61ac69902152a7a30d32a0962c1a489927b49578bab0507c78c3038b048952b3c50944519a70226a98b3a4c9630724ea1afea0a6698b056b162488a4da582988a4b0579c0cbd7b19))) (br 102 (k 7 13 0xc5608d32cd4a56ca55dd32ff132b38d326eca20e28f0a3b50d2d9a89cac3072cd8a4b5591a49c8c2acc654952ac4599320959ca324ca93353160e2558298b0c8c89bacc96c1d319aa16305191a54962b6c4bc52a8a4aa1e0e5ec73254ee7f859d1c4a9dc4ac1d1e295aebd) (k 8 20 0xa52f4bb15ad318e31c57cd6724e68a51976698612eca35e9e441c870ca3aa5cf21c4925e438c64a5524c2594a519edea0f353167219d43524b920e98ce74a1079cd94a53173252cb136ca54f4c5c688f2b69891e8387739ba855a549bcf52f0fe871acdba28712b48f9693520f455d4468e256d752d5d88727cab166bba0eaf51858cd53319e83a63390cf750a52659e64d145995a83a6251cb58e272b120e9bcbd3d1079cdd54517b2d69a74679b6618cf3085ca73351fd0b26d3a216cf56c30c1d7a4e5492b58a192558c561c1cb35d94630c52c994db3c67c2cc5638b317b0769c841b7454e89d3a82e55acf20456b0c8d2652a15e56b3c81234ff2929cb6d8a4f433e72a5cbc5ca54a3528a791345254752957ac1))))))))
  · exact (br 133
(br 94
(br 160 (k 7 16 0x184735754b0c195a8e9fa6aa595b9293f94d8caf26aa3adacd18194a5aaa95b92b8435c874dcc74449351c6054ba499a9fa56aea96ea28f4b4fd5d58e6a2beb7cbd7b51d634fd2baa8a3d257b4dcaacd64b31125709829aa23450b195a6aa58d74de534f302669c2a28bf334af29d660d9b493301284a94a4e152868a8dbb64cdd99c8f28b4b4be6224abaacb494ad67345825256d28b315569b27) (br 152 (br 159 (k 6 15 0x18ea3afc63aeea3b6ca39b32f3345492fae90a4bd3547d9a2f0c363a8e07a4696a508d46a934ad555b96ad4e5455b555439ba5ab11b697aba42847ca52f50e9631d9a63) (br 174 (k 7 13 0x56ac4e1444889e4689c244da450a0270a9b49146579014292f47d3753da7290bf2ccc75693649ccd57911335564f92535463ab4d15889aa22c5a24ad528356444da6b64a5a9ea191147d493c94358d165154353f0e5254f50d5ea9) (k 8 14 0x5b4d52d420cafb591e49f265b465614b5101a596b5553d4d514a3c96e2db29e93847d7e3cdbd271ceeac892528e9bdbcb7dd54518bbe9c3512bf272e74d9794753d370c7a3a6ea7dbc51a5f2724f936d85a9432930a32aaaa2dc5112be2993797ad6a198c644b528652d095528712b8e06974926ea19770c658a7458b0375a5a9aa7866dad7b5cd1f49d4753cb994d2c53a3cd2eaa49d930a6674d2a69aea2d2ca5b34a3a9edb29e55e0cc9e7ec614e579ae63a52a78d7a5dad6958ea33506695593d8e9a58d55a299f5d4db49e92978a493ec3cbede536be58d2f2eb5f536865bea261da729aaf91f2735e9f2b))) (k 8 16 0x4b5273354f097a24a32e692aa95a2caad8a5bbd24a4b0460dc64ae11496b9c293b44344551a4a5a4a8b3509ba7ee135e5a9396349eaa33cb3aeaa258c56e5f27a48e135e9aa79633025c94952d4752c9d3f53e6b0129695a7e5dd9759ca70c15793ebbcddc2545355349ba56732a42e6eeb1d2dae244a1544a4a4ae11424a95ab6b068a2cec3a1d372baa5b5e9e12ab88c150973492b4b8962c51836d0c730cc12ce929baba2cd5d9aa9f0193ca42bb4d1b6bad24a7cd4cd959494dd4b29ea5d16525b4a4ada52982e109d4a551a495a14a59d258a16749576ab453365e286a3d8c6d9a2e15165b11)))
(br 99
(br 103 (k 6 13 0xc31dd092bc30d455492f2d4e5354c4cd0b322ca63d8675ad6d34c7b9f909514cda9c7c5dc8727ca726cafb5b26073ac94ccdbfcdcbb89f5fc7e33d2c929454c65b43) (br 109 (k 7 14 0x1295354b2d14aa144428e4eaf24a50a529fa56304bf30c9f982ada6eaf988af4fe1226c971ee4ed915e88850b0d271edb2b114257ad46193149d524b6124b58288b7410e4bcad478492b52dae14ca32c64ec51252c602988d99392b52e22cd) (br 82 (k 6 8 0x4ac5764a96a57430954b8d64f94c2852a9e95a5a89525d828f24a8f8956c96a5c911364af6090949d8ab1) (k 8 20 0x3649ea7296a6292d045c8dd344ea14cd71668718d02a6cd4a3a3ea1a5a95c44509b25a853255724f49560ca407321d2a3ec26aa92942989256195e25a9ac24af49d31688b58f6a1b65725a8af2851147d9a4c5271a4d9444af6084a92e518c62cd0e25c2451c9d8ab11b25a98a688c5285724955b6692b938d14d5670a6d39594d51f2751c23e3f3f50c439665392e47cad869912e9f95e1d525214b5988d92a4972d4438f24aae46eb45869f))))
(br 104
(k 8 15 0xd536d354ac43cc42cc9b589322cdab273842cd3a3f92260b0c589326d956628b92d49bac4db989864c527ad8709326d92b4bd8658d5d379f9114d488b0ca7986995992760abc216624c4db5b50916ae153e6e21cee384b1314b930e8e27e6ec241496ead65a88a82e130ece9f0b536cd51b2c3988f625e93aaeb635582d70ee162ad1c2819b93d2c4e1a18444994d55ed71aec326ea4a5a88a82e19789ad25732eea1a6e6b94357983114b6622226ac2442563ab8ceaf384c34c63ecf)
(br 109
(br 98 (k 6 12 0x96b552508735d3749d5264d2e285472904ba9aa34be5ab9aaeb113625d096b949424a55f99ec10674b94f4bd3ed909ea730958ccd35e56a5a6e4dd4596a5f11) (br 102 (k 7 17 0x4ad2f24a9895b97cdc19d2635937270b58f651ddc3f1862fe9d8f95941515354e4e163d313664e4d4e12b6a9a8f7118e4a9724e49d254b9bc5a87528292a6a9bd5c254e64d9672f26ea304e67579dc55ca34be4e1b8ce06b52ab659d5cee49f0e28d5759d2e7f21261859b4e3f07f274c4406569ba4e88a8c93a626757a1c92892c25114055e5295a5ab5c42a129a8af8894b4fe62cf) (br 103 (k 5 14 0x4946d26c87b5aae2249b2b57197aa64be7eaf2c49fafc4d82dcb52e25e224dd2f57b044c56add) (k 8 16 0x2a4ad13f5694a25c928fb314fca554afc9d2c419c3f64d574b93125d4f4fcf64954ab528c28552589465ab5426293aa454a7449ecac2a6a98a857e25c9f5283f4bc6723c4b90ec3a5e9c86756d2f93afd5e12ee12bd275684ba3c92a62bf588af10e33b0ca55989517ea1294a92c5aad901fa56ab93a33a5c8f21d86dd12745926528a355c498a124d46abc9c24d463397c372aeb314633aae204b11f9b2889429b28e9594f4aeae2cccec34b92763c5729e61a5614249a8e4e53c7baba5cfe5dd2b4952d0975bca996a5f4729658e5a88a5e95d5d1e2564ae629ba4e97a855707b1ac5b4b90645a5e47cb45495b1112e931065292e4e91e5096a56b0c50a2249a6dae29ed74dc26c6b0aed64ad1e4dd4f4aeae9726e29e9bab7494ad4658d5b339092e341386ae97c9d5ec1))))
(br 149
(br 79
(k 4 6 0x365c25cafc2e56358a8ac51674b94ec3)
(br 89
(k 6 13 0x334c12ae488cd3150e21c6737a5c93afc8f0ce3f91693049b5612489729919a3f97e629b2a52bc4b95e2ae9721c8629c972bef624eaf18baba5c8f39b0c64c86538a724e47a6297bd8c136516ab)
(br 69 (k 6 12 0x6bacebf27e4bb14b53046996a629115fb54629825196a314b528daaa5051b14d3364c184972b18c198a4eb11ae6c9a62cea4c9d821831124d7ee1) (br 64 (k 6 12 0xc51434b90e6b94e47a5ec325eb399ae118ad515e9b90e3b9566994eb10872c52f3855e5ed63559464bdae30cc15391ea9) (br 59 (k 5 12 0xa9579aa5892ecd37457b64d70956696a6c9626aafcd311155962c5) (br 54 (k 6 11 0xa6a7e6e982c318a5c9826aa945f9aa61911629114e59aab19ab39275fb8430d2e53ac45dc876194319c60cf52f578cd5193d334c16b8e1264ab2c58f295355f91e3554ea9) (br 49 (k 6 11 0x8770afcb116239a9c4b94e25c8721897bd8a53981faee39a5c8329c8754b0c58b4c19c6f29cbf23d7fbd8feab) (br 44 (k 5 9 0x3046eb84305c2a514653b54182c32fd2e53ac4305864c9269a94a58861a9c8f315aaa9) (br 39 (k 5 7 0x2c4c31629712f3f25270962c114edd049a9f1e3750e29cd797861a9ebea9) (k 8 17 0xb128cbf09314d8655a5ca708f25ca721c82304ad3753263d2f21d5e186a721cd7af8af2fd8a091424e9525194e11e299069714ec13758612e53b0d4a14e93afca2a9b2f28288b34a0d9dc211ea54fc670864496abda5ca35585f9569729d6295146538976184bb0d4a24ebf0faa6cbccd59dc2224b55585f9569729d622c46aaa76b1ae55e3c5067a97a4d1112e2bd0ea5548745392921d8652939224b555835a5d634dca0c9ca758897d347d2c567375c2270cd28d4a3351229e7e49ccd609ba49cb12fc8f156d7186a726252a1d523113125cc16196229cd76a97b58d562fc933540e76b69d434bb0c30cbf1ed2e53ac45ed2eab4a8ec37586528bda5c6728d56156974dd6349ca7588a5445c20f69729c9f94a60b0c53ac43062252b8419ef619ec651aad5245))))))))))
(br 154 (k 8 19 0x14d4c4dd33c6a8bf6c99b671a66796a6e99b530a95ca129ea02989b26e99b3f1726e99a6997e5886696a972a4dd6186ea5a88a92a96793c444b92c59a0974a9bac3295b22c44caa5aa590cf2c552669ba17b4e52ac335c54afcd36c98c4a94a569314459a698c3294995c8892fd012556267898ae4b1255aa6e9b412a50a8298c244ac459a2fcb1294d534db26e9dc2e4b1549112e4b1669ba2e4b1354d36ca04172955894a699aa6ea2c4c61247d31888ab5c88f12a754a5112c42558669a64a517e5caadb25a812ad94b96a53b0ccd34ccf6e9014c466a8a98a13a129f8b1726cdd45ca12996aacca2986698558f6a394ab92fc53d2e43a5ea3b0db29f) (br 159 (k 8 18 0x162974dca719e57986a2cb496cc44b8cf1f0579478b53a972f13d2cf595152ea38ce153bbace9761c61a9e521c32d53e721ab5951484a9f299b8a3a6f2d98855d865587b2959e9719e3e262a75dd5751e5ea9136a299a578e1354d91b2bf23ecd19ebba5e5fac65799a6cb15527727a384d929ec5948b5a8f1f526621629e946a9968acaa53197a04386126ca725ed4b58e529889e9465faa65a50e5e8b1529e89719c3b8d94ba6ea929e5228aa99789719c84972b1a8aa996a541c252a127358d6a5995e25ca72bca9618c35c97e25298a5a97962e12bda60ce97b0d372e4d36c8b128b2d4bd8a9f) (k 7 16 0x4e496a3f092bd4524acd53c2559e42447d6388a8284b3d8a5c96a6c8c56e8b90db9172f67abc426ee6ba8ebf28c449725293a5152ac13742bd2d5fb65c251c9394f8f29e9ea977b18252d9d860d92d4c19395747d4f4b8974395f4bd5e5f94ec32128890962b3d66166a6cb52f18a69cdca751d3f49))))))))
(br 136
(br 109
(br 155 (k 7 15 0x152bd31c4bb042858230552558a92ad9e12aa95798e305a22a57a304ab2f5aad715e97a674513a94a5e524dd609b2509a25eb849aaa6a58b1abc6cd5e55a1ca6956b1b5cc7958a31ee66cd163aab4ac296fa29292c7839a9454d58f3569628a7599ab62aacadad852973535452e6a6af3c14eaa9a9abbb0ea1a66a6ad5ef731) (br 151 (k 7 13 0x66982af1fccf15ebf0c12cd362b58630d7e558fe18259cad5b54d5e67860b8457b36ce670bd28cbf305c227270a6aa2abc60b0e8f669772fc9f2b69ca8aaf28b97989dc2b6cf4c5169685b262bd262bf578cf5d59a3d94608f5195b6f0b64db1ea933582d7) (br 153 (k 7 12 0x14619b19146c9b0b31bb9dc59a9ac799e1ab31bb8cfd3866acc7b33ece8709b52f1e292a0a6b092bd19384a2b0a6acc6ee54d4f5dce1232cd0ceafb3a5c608c11828fd3b7629919bf85795a4395653c98264e1536ee1f8aeafb0546d7) (br 165 (k 7 18 0x37430eeea7a5cc718f51534b5a9a17a5fa34692c49f31cea27c2fd1a349866393f55328d38a651b26b5ddc6197f576acc48495798d04a4d143058357e12516633d263390c32fe1270869d9328ee2298d2a2ddd5f27b5731e633519a5dcc798a8a9cc6430ece30d8f29) (k 8 16 0xb8b15012bb49326b7a92ae9495c68ac28aed5cd76a8bdc0585574ddaacc4516e25757b516533d2b6a4d046c9aa6298e6ba633918e6b8639625e9ab013754998cd4ab831e72dd306d6b1865db74b8a66b98f6b10e6bb375723ef6374b39a8c99169711e3db5c17ba7478a6b5b1ea72d060dad5e5f931098abcb324eeecd3b866acc6698b4d0cd30d5edd4c4398b651aea2bc9fb1ddd0e1494c59a449665e982af0af43b0cab16698982bfab8c1182c318662a1c60c24589bacd2aac28dd9acc58e31d311c34d28296aa6abaa2a7a62a68a9a4b05ae13953d5e60b343983d90cd3aeed99ce9ec32d252571bb9ba6093594957090a928cad2beee60a9ad72ee5aede5558535535abcc52f2b)))))
(br 103
(br 154 (k 7 15 0x15f2f52da3452945f93d68cc415b2f57a7a5f92ed7297090ab9894a84ac4a5a5e5894b2a4a596331514d75eae44c53d549a6d50b14be62dd1395c94a16d52558952a55a2a4ab2b52e4252d5f89f12a42a72549166653f2f579a6e109bcc453cf5492e552262c2a925cd158e5e53d2e52a2557acd) (br 104 (k 8 15 0x36eaf18a5e95e9f14bab90eb3262c717aa58ab458c62e4bd4f8a926e9d5993163d24a5b0696a7a156a91725ea148b304af97963a30d75267a4f501596b20b2a94e65e58e64a5a7a4c69258e3c629634a97a4f497254c1314dd2f6938527a4a88fcf706ba8e130e9658dec9ca8a55e7a2b747505439697757d2d998b930cd78c95b4ccaca8b391ae70aa4bba74548c2c197d9c619624bc4fc6d1f10e6bccd5e266af4b91f4c58f5d) (k 8 18 0x296a1cc51f4bc6d4cc5165e58abca2b4c516628fa5ecd0c554884b142718a13af6ce212b18c5c796530d41bdaa49e09b549a61e582bd16554b345150954b14e13188931429585989196688946465a298abd384ee17355594169506dacd54ac6c5408b925ec50d724e5ea08f6bd459ba30ccd3049d0e133559978e1334f65ed8f61a82a94a90915e61af418aa92bd7ab9384dd4fd24579016693130c84b144e9a662ae4578954eb742722e90b2f1ec19eea62d052284837625525cb3692b32962f34b98a3e8c94b9494b9c8c53767a51d3d58d4119aa2cdd4b50ca1c645ad639ba872db38a5ca53950d314b6e24c4cd376bac7)))
(br 97 (br 99 (k 8 19 0x2966694495a6a98af41b549a198c60ec6a5ca4a1a3ea7ac6a586ea62af47ed6870bd526864c50fd7286a5ade58d6b52d1f438fc50ca74a8f64192e09b2e5ba4bad36761d0e374c14c51f52fae572cea1a569f2924d52b5269e4ad49a5efc58d6729a6ea6343438e3d3f7e4feccbd84bd3d4395ace4e52d47d4307f2bb5e9c5ae528ca368f96b95e6c304a4a6b4346e628ca5a8fe3c66a52334d92e54a405192f5493369a4b52919b356e92d505494a5822973514aaaa6b4998d1c4d54b9496b1834b26b1b98ac613db1d354111f55524b3aeac1d3c478c11588ebdd2c478f76f19ab3dae5646d414c48f5ae8f770876e982b897aa68aca7a58d3d4b94a32326a3b4e47cf5358f8a512dd988f6352e5753) (br 104 (k 7 17 0xb32626ea3cce23c573fd5c12b2b47d2f2cd5e4bcaf988f6870a4cc4c15def6a9d1c20d49a38bb51dba59a7c9593147d2bab860d9d2b2bb7ed9957cd93e4c71e4b52b4c74e4b54b47d2ba987095659b3559254b1cb8d0cb5494651f4f53925a8fa37853049aa9331a39572332b5044ca8a8dcd4a5a7a6696331386ee9712f4ad824f662d7) (br 89 (k 7 15 0x17763c8f993bdd4d2f1b254d2c1ec995f8589b2a92a6af4389d4fd9c1572f5dd1e1f8fe13255cbc3f5f8cd13c7f2a43148e3fabd0f5723627addb37579582628ddc4872654d95a537709dbbcd696157bbcaf1e23e9aa534b53c4d63ed3aaf935eea697296ab8a5d2446c9f98cd4abafeb3cae5ea7) (k 8 17 0x8f15337b7ecbb1e47d1bbba5c4b97f470cda68f6b48e153dba8731ea735c5791e58ce14252f538122589546f57b747b438a6a52439675df06a9d3c558e69cc252e354e1305af2b1475de62275ba529414b9415d95e087b5d9ca51672fd31b5a5ca714b2f9594d295414aea62e4c5a4a7c46d2914952eeeb4cad2e4bd2914f2b60885514a53349ea964299a25cd76a94b2b988c6ae66bcc569173989ae6d2627b2966aa919a51cd703ccd54e5f95f8f296a3dec2ee8e9f14b3366a42a8b4913a6692d5d95557cac52d4ebb8632ab2b97935a390c6aa8a6ba8e519889d33435e57313d84eace4c5639593ea735d4a256d7256a72bd82bd)))) (br 112 (k 8 20 0xd53746eb34a9845cc65e35cd5334c66092f57d533d926a90d903d8f2a35c94a3294e559425493ad534caf14e69aee6a9f13e55a862ae6228aacaaea5cc65eaa85495e3d9a6669832f24c28495669834727e9208b1dd0197a8e52d3f3125e80a954d9a880a9499ddca1a6e999595b47b97d6c66d34c1a9af45fa96304cd12a54afc2ec8733563a698353558d32ec52a6253afd3e05cb4e92a526aaa95d5256fa1a97310de55acac113edd97cac337795be6222d67ad843abdba318f61ecdd4f84fb755b1eea64b82a4ad2e6622b5ba9f25e8e56ccd25c97ab266cc556d1) (br 106 (k 7 15 0x53ae427d2f5ccc498c24d7262b4aacb134c98afccd1092e4cda984bd4d5697acc5c8d32a4aeb349198931305aebd17ea79ae57c58abe5fc249eb2e53cc53e2ae4bcc44f4bf98b5c35e1353558c1316cb943c393d556eeabcc4608c198b5e5f2b0bb314b94f9662eea623c9755a5e262ab2842257262a8c7b26297305aed1) (br 85 (k 7 12 0x66966ae8b368859b44bf3366b090b92fccd9a90b311a3591ae6098a6893566895a6acd14a3db5c669b3312626b8d7a98c19786f22166cd4c452a62d7d38cd28e4dd5e5fcc42bf3156d1aa9b5ef615e214955db5cc1344c54493ebd) (k 8 16 0xb956ca92b6d1314dd2b66eb35310b11ee9a6693534662bd26aa49590af304a9335aebda9a4c16d4b22d7a11631c8f2bb41438a710aa618e699365194e873daf68ea50539825facca93466229c29cbb2fcaf9a8af9593551d376998268cc45798a609a3452b25147913c34ed695a8687256458ee93989594c6b615e54e4431906a9e9c472a6891a64595e54a4d4a14e612eca9608bf26ca7304f6d70a5a4abaa08a5988c2cc66aa2b357b2f095a6ad9344c55c8b32a659b14b9346123454717268cd6621a3313165e2a459a5eaf159639b22bb4754d4b514c5a6966b9146a59a228cb12bd8e538d33465e17335244b795349a3cc57a9f)))))))
(br 112
(br 148
(br 109 (k 8 15 0x21d274c4a908749d3f4c55ead12e9389749d3154afc57ac424e0e338715e4954b8fe57852d24ad495315fad45289357850a5a7b30caf5ab5c57895525254c57ed928c5f88f08f1ee7e9894abf548ab2fd6a20e8f518951521e90a8910c6b97c4950a6d4c52757af44d926a4a5a2a57e25aa952d1e49d5e25496e2d094bb040694a8ee989bb4924d6a9695a589825ac5306db590e2836b29cdc29ccc674bd5ecf) (br 94 (k 8 17 0x2ecaf28c43b4c4a9625f946254a1405aa60aac2a5ae578935f976a593f56493295074fd4c5a9764c4a5163076c84954b5d11252e042ce8543c1cbb699834728e0bfa490a839a6631ae4fc786b97e7718cabd186315dadabec1aac7b458a3a6ed33553e0bfbaacaa2d24ad406ce64ca4a4aadd74a952e7e35c8f2fc42abc7b27ea61836b262810d352d7e54a02a595cbc98a929292a3987b25e58c1d52489075a93f15293c1c5f579762c47925582c3) (br 149 (k 6 9 0x1a65fa7c6c96b5f982ab182284af3654a63c8b2e895304de34cdd364c140cbc438c15488729d3ec3) (br 154 (br 74 (k 6 10 0x15f251bb4f4dca7a6ea115e5f9a6322b52bcd534d72162cf354c36ec7c152af294a7678a8ad4a72a5861467b5c98164da7490f250ad2d9) (br 69 (k 4 6 0x17e9f1765faac6c9a7470a95f962579a6cf) (k 8 20 0x61e0c5f9947b29c5f9873f1ba6a8af5d59e699765a867a1c7b358a7a5867e75452ad7e1a4ab589469f1266199e19e5da1d4b2fcb128d3e3b19e6185fc7ca352480a932d2bcd94f9146b9622c5865d97e24d9e2bea4dac53e4c8f46ca341d3e4f0976194b2c4a7678d90c343a96519fc69d153e59058b0cd72fd526c9a627d766315e6c97669867aa57e2bcd3364bf3caea2a47b34d6235ccf2ee96519b45f8a934cd52d59e589dc35cd333d0ea594681))) (k 8 17 0x2d495364af316bb9372c55e162af4bb3c3ba6e5395a57b4c4e4ee3394e4bafc41d6a488fe538951e52e57b0c1834730d7e5654130d2a5196b57d5b97a962fd4b4bcaca965665e5268f7925e40a8e30eb2a58cf1ecabdd91f51ef2452bea392651c816196c5fa8ea5d8ca5cde7e2cb59186bf52c61ab2c8a9749bd9634dc5e58db297d174a558e8b49b38509277324a58986d95942d54b678428b6a0b3ca12bd7e6c9762547b61d26ba12a58d64a3afd4b4bc51d7e4a945596ce17e61d165ea5d26a6a9)))))
(br 151
(br 150
(k 8 18 0x29d37579ae61d545d5125ca6a68d25251ba1866eaa67e4fcc15e8bd2fcc130db6215655d44e55eb5355a36d0b7d27129caa2b2a8228eadb44db4fd354dc449725aaea9a9a349496b3b317aac9716895956d439f95b4cdb69aea42a6b5e8569a4aca292a9b8aa26267229292b5d9761cadd1c9aa1d37ace7c50492d65396d8dd68959504b6aa7399fa6b951829fa921b69fd55855a4a5306da524d128edbada4b8b2b2344db4d6a2a08bb30d6f2cf3354693450a5214b5202a8af49fa48b4d24a6d566a55549305256d8a4ab68933da3811a2346b663d673468727)
(br 152
(br 94 (k 8 17 0x71151306925936493ae42ec9b6b8559dc8b34eabcad3f538db5f91e2f0e64d8662b8f628c5310e57a6c7315cadaac7bc789b2af461ecab458a8cd46f295474f96b17f5b6d94555d515be579b043aecc3176ab6b8c119ca8cd48b116a8d753f135a48ae41cad4e29cdb30cd32ad1e116a9334b534d7e26e83cd45dd1c6f2953e6311b2374b55d519a8a09bca8cd4bcadf59ae8b5abe57a9d4741e7e9583ba0e8f2fdb6b12aa5566a6d951958d9136bb4d) (k 8 16 0x4fabc579535d107b9b6caea8ead9b557cfc57853abe7e854ac2d2b6abaacde58d13a8ddbcaa94a92d6caaa4a9ad1d5236e6ba56bb2e4b533c50ea2adabda21dcab1694e44aa8a9abaab2a1d1d3e3045b334a130c60afca6b4e93a6eaf6dd242d6a3d5525514c1a8f3526ac3d7456d6b2bd9e619573f102c794a9acad524ac9fa56aea044095f8f5653551da217e7728495af2b585f9cc7f23c8badaa2af6dd5c554d54955d54843a8e9ba7c7717e8b9a8a526a52a2c528ee9f958bf294c1335b6d9))
(br 146 (k 7 17 0xbd59495a6ad918252a569a887c48872ec4af0e544d3650b528cd9304cd6de84bacd6ee62433952b7ddf1622c956853536e4e36ca5a2d245e899ab78d545451b7272a381a4dc45bd7550d4b49e929a94b5155b9f93f95d0417ed935ca32bcb12d4b9335459f953ad8854d49aabd9f011073055ba988b2bcc118254d16bd27e921a6a893f0733cdd9a8ade9456d01d29c44fe3cd3a8b794ddb759) (br 156 (k 7 17 0x101354b919934d51a4a573520365107615695366a959b7552569f8b9a92dd1a2cf2a2bccfc6057368d6ed63468e15b69d3757b3cd913757b34bf28e83b0db76d26aaa8b2d2585574a4dc52bb6e7cadae2958db1b7554dcb5b3b2bb6e5483ab633d07aa89fd6d552cb490a59fad26ecaedb8b0b2b76569b8cf13a5d9865cb769236cdd41eab451551b69fd6caecdecab99356caaf5913551da256db727) (br 154 (br 147 (k 4 8 0x1073755f5354714e3d9877360c30e934b) (br 172 (k 6 10 0x13716ab928aabd24abb746ea7ec0a97551bb97155526f38d2862eecf41d4da49075353faa853abdbb33266aba969fc0551) (br 162 (k 5 11 0x1790c0a376754ef20cacf28507376ca5dd4b54e674914bbbaa6b2da45a4dd5dd4541) (br 197 (k 5 9 0x33ca4da45454b4ce9377292292cfc0ad37359c809baa8cad07) (k 8 20 0x14d36454d4d99a8ea8d24a4b72d11733655e699868da8f691794cd07a4aab4119f01332b4955a88b5a8f695d5514ccabcad4ba4ddc2a6b9a36a3da54b55d33546925695133da233e022aeafaca99a97494dc80caeefc713359692a8949c28fa525722a349688cf5353f809516eef45ad736358123747b4a6629b812ed2ba88b4a67492b5554fe8280ecc9ba564cc99aa381a4955526824ad814fe03a911b52d33545474dca3aa2baa6777a48cf4fe039f2a2b4a8395))))) (k 5 11 0xb2a55555b5357a54d24d12daa6acaaaab73f2eea6a8b2b))))))
(br 163 (k 8 17 0x13f524364bd4b55ba98db26575b8858eb30756e922f4cd19b7552e7f2524b3917ab8a5a4b67e5d46d8a1a6d77acc969268cc5374cc68a7f1b169a49a26dc9cb09ba33567a486694e6995652eae852e6ab973bba4c668c36d8cdbad242a2ab91e97bb9099fb649fa0ebd928a92ec55b34abd2e62a79af34cbd17e525694a97b7512a46d525eb349899a4aa738316a5d97ec197a69d9e3e0dd5350e67d9c80aaab1292bf2925edd4a4a8aa7a6edb968ab29ca32fd9f52ca5a4c55ef6c7b0c2fd8352eae51b6e4f35) (br 166 (k 7 14 0x4a9172b25699a6296af4b09378094598a5adb10ecb94e838bb17a4ab54bf25696b5ccd55957524a4ac31f4cc58cb6a62e46ea568da1247d274ae92376a280a544052aa599a810be2fd4b2552ecb94e83a7d86185c0aaab085fe0692c9a7266c7d314b59e524aba9299c9ca4aaa6ecb5b735) (br 169 (k 8 16 0x53d574fc1aec15457aa48c7de425ef3574b55156e7ea1c953917aabcdd3314a4dd832b19ebc9ba5466ea5a662c2a8b657355d49bb93fc58cf35cd9334d32ee124dd57b18b1d9c6897a69b3467afc4b9b2374d1669454cd3f548abc953fe497759322685b5634d9a4aab81137b1a7f790b3aeb7760545a4da45f9a62c5525d99a3b902458cd34da361107377025e977518f8cf272a4b75690b4d663e6dd5d3f10e2f5626dcdc99b5e5a55c7759d3735ca4847eee9bdac8f50ca8d5d13691b661b765735) (br 172 (k 7 16 0xcf30c525614c5396dc9c98a932d296ad8cf22c9f36e932524a53a0e107afa6f1f4fd434ccb4a0e99a8b274b5561a3315dcbdc1cdd20e6e98c4ba5a6ed9c83a7c5ae3eb1a5aafcfd86585491375495e6995760cb5cdd2e31f37c0a7266c7c8fccc25ccd8fcc43b902505164dc2c66eafa66af34d3f2526ea4cb59e34e9bd2d332eeb28a5376c630d5fa5a672726ea4cb5b735) (br 175 (k 7 13 0x52d524f89cb5ccd6dcfd4327e60a621656b90edb10e6ba96ef2b4ccabc6c8392635caf6d94b2723e354cd52853ac4cd98a0e9f84794edd35c29f7b1bca727acf0724b3f61975237672626e9868741cb3a0ea74f94b20f1b2ceba99b1f679330c34393e6bcac2d4bd30d5e6bc9db735) (br 109 (k 8 14 0x2c6a5aa2adb673f2f7372de58f1e26f255170663e97274cc52931aaa8a52d3f5464b2b17ec199e60d5156e4aa2cb498a0e37507618de23cbf5899e4f8abac7272af2b5cd33cd893a56b12939b4cf4e2baabd2d334dc52a626ecac58f06a5aae99c9eef351579a855cd741e83794067ead93f2af359b89acfd37969552ae35d8354662529bb3595dac5de7e9b93f5a4c19593f66d3719ab486696aaf30dbb2b9a829725bbcd58f998bba0f254e4b494a838cd2c4c36ecd64e585251bacdcd65b65) (br 103 (k 7 13 0x14954c952d2ae27e62a495e152b12fccd8f9434ccbf60d752c65a15269afccd156bbac4ee3354b4094315269afd7523f6760d4b458b1a92bbc95330c3a4b069cc7d2b351332e255ac4a493960e3e9552e6ad1) (k 8 19 0x4ac98a4b77306930ddaba96d7b2ea78ddb3b46376564acbd4c4de2f72746d632ce8dd2d4f23f3f1bb2bbb97759ca741d3e2ef7b4ac9f4ff7e4ad1b58d434ff6655d4f20f672ce8fa9f77177abac7a327c6ecaf362377747d430c1c6d93a5a864fcc44fb748da4e8fc1cab9af3fc7cd49592b9a81fc4f354ac952f48127e9ba568faaf1e4ac2ecee418fe61e3c9626c6b92e83a6ac33184fe4a95d0441d674acbd9ab0c61a6e6b97e631f84d52f3f59d2b1ac9b0bf8f8d795aac4b97e63bb8a34ac95a368fa54de12ac328cd7156bf152a73d92d47c98cac1ae83acea99a97a688dd95b0d0e13d5d4fd2b2045f94640aac8391f55a5526256b15d567364bf0952fd2e2cf354394e83b0d3f6b))))))))))
(br 109
(br 148
(br 108 (k 7 16 0xad52b1cb3304bd05ba3a9695825b07c8cf57f2fe2fd84528e24898b49a782dd1c9e94d4aa9225d8b4f4ad2fb6897e454958525acb0cbf8ce21e0e41c67c1a6ed3b1eafa8e17e599ec6718e3fc1ec6ada66a5c9c3064a2a8ca15f255eb0a30ab8a92c12f54a9a8bd2fdab3114a295866097eb08d5284a54d66292863dfda75ac6714a59c1d8b09) (br 96 (k 8 16 0x1a4ad528fb31564514d5a791226ccf31cbf5ab5c478fec34249882854667d84c799e9b31dae17e679af2d286122c2848954da5ed72c537136c7578c71fcaf61aa430cbd6b99e63823cd533cc3b0a1220cbd4db5c5794295b1d53930a96ba12619224f09b1525aae24ab5ca7a8ec35165a29e4d986a92126ba06ca3b8a796a955089faa299b5d592a33116745a4851624a7ab6a9a569bdac9b99c8f57a5cb2ab64dc2d65a5ed8ecec79654bd47282b2a9eaf98626cc36395ea397f63a48b1b1e97a8f492f666282af2bec7dfda725cbf19ca7c1ef72729a23ccf5e8c34bd41a486aa5e61a8565262a2a4f490d598986a2a4ebdd19652843152295a834918e4799ebdc48a6a8aa124aa2d24a34b) (k 8 17 0x9fab66794f6054549d2633c38a946194a48a8a752065a428c350aa450871265512d485286ca2a6c1d858114691504a12965b090a11472d84986b1131938b5244a368ce6428af18a92dc46151452a4a4668b410e26295a910af61a5e29725a0cc55231c9128c4397e47aa542125a0a5f315654f30c911254d552aeabca32160218e5fb0c9b49c98a4eaf58af413ea1264a4a4e14a4c93f0157a6250aa58e0a957b1d3149d5a0a526542968f70933d6a4dd66588136a928d42a8c25272c58a31c93abc4bd5f010af4b91eb161b74499225093e18b2d254855949f92ea14c58628556599622a4b14256a0a16191ea95e896c2527284b523c5096ad72f546d5)))
(br 160 (k 8 17 0x131579ae83b453912a19e929b99b60efea5b64589ab092ef3324e34549404d9354bd296ee4f56152509b4901526632b1ab2d17a49c5592acd27cc70af93afc2948258b0db214b5e9633135e032504e55ed7c989d33466ac4d531430d5e5fb64e62bc434e44c55ecdd58d71fc9f518c8a6a2f4cd809b2c7a7f315fd5d1b2c0abab2db49fb1f250af99f8b68dae566ae83a4f49a58af1498ca02d751c17ab32cec15355e6bc9d459993f202d71676bd64a4ae26a8a53555d448d5c8cc6b60af27eeea29dc24cbd2bd829ca8a988af68b5c4fcde572f) (br 151 (br 147 (k 5 10 0x1394c4a530c8c8dd534bf9c949345314e6b6af41cd72926be2c8c97e3f9b34b) (br 162 (k 5 9 0x152af30ccd2fc66946d50cd30c699a91a335315e9aad124a4488953662c1) (br 152 (k 8 19 0x13770cd95bd4957d5774c2bf016b979636ae838d7575714fd8f9e98f69c2db0e8e29acfd26df73179636ae6ba0ea3adfbb15e2bcee55d4b2b880a9373464d16b96f4f55183a6fab1ae83ecc20f71b7b1e33c4e602b7b5cabddd0751ee7a31996aeaea3afab7e6c57936a59575f54b3b97355d5f4f5ae838d765d07b7e4c19e4fcfca1525395bd51a395e28ea5cd53f356ae2f4a183e2c2beae55ccecb846696bd294d54d5ae33cab1fc9f8389f28e8e564abcd55d9bdaca68cec5949334af63d5dbb8c1354d14fd5d6b8bfa3a6f5b0af2acce3f860abcee19c579dd7e4f94d304d1525af2b) (k 7 14 0x15352d4741c3993655986224733ba72ab89ea6f01524d14d4b6ce4b6c655e204a12c4d13060e4d460a035741cfe12657963194d480ce59ecd1074fe6a968546e252d49b293f546b2bd2ca9ea9496a7ad5151b6ab34d8c92d29296af43363296d34d54d457946928a39ad660234672d7)))) (k 8 13 0x344b14e452ab2d91335254f689556ac24a4957669ae545b2588d135e72374a68fa2f4dd2c4d552d3c6ad160230cc72aacd2d4d5055ddd2e52566d184caca49ba5dcee424d14392e40551ab9af311ba4acbd55d47a48dd5893351e7213a9695e5fd5cbf94c689379899ca49edb2335554c4b1292b516658b4498b5613270ab1a539589091011953a4a94a58b0c58b1ccd6c8bb987310ab2b662b114752e6233ca5565af015e9bb25))))
(br 148
(br 97 (k 7 13 0x52902a92bcb12cc4aa02588871e4438f6bf2c5522c50a489012c4a95a90157af421cb34bd7258b749faf65a92a12b4b2a57ac104ba9ab1b645ca026ccd53e5d982285310a74a8a11145b58cf33f54883d4d3f27e972d4c15989aaa453b644bc7e564c4872b25c98a792545aafd7ad5) (br 94 (k 7 13 0x4ac51d3721d4659a0e10e49a8d4e29d522fda6b928e97c9c60b5c54aa260858aa2851e4448c7d293ea5a2d45137398c242a44a88f248a4a9a90aa2abc439025f8bf48a02a95c9452c535202355625f86adcd5b97d74ae8ad9635d97edc51d7e5ad3756d7151e5f81136639225a9834b98821d3552d264d97ea929626d52c11535765e4aabdaecf) (k 8 15 0x12f2c44d49ab0a79aca964b65e58ae45796656aa24be62545734527e4fe7aa5c24505525c93d2c4af2cc9eb1e1250499244816bb142633fd394b5255915b4525f71b291231495bd8d742545b3852e92d751509a98a925d4b63b04425316791e5194e2ca932adae2ec55aa658976a90b154b3e6a26a2a49a6c92650a8ab923eb29b29ac24508a8c7ca15c9b2849092e454a6ea13667f314f82e696d658ba99614de6ab1ae54f19e97cc452d592c501a9c2527598a9c254f284d70a725e62a7b64afc7e56d5)))
(br 106 (br 160 (k 6 12 0x2ee62d772955798a8a5ac4c54f4b619af3f1424fd5d5e92796b44a2a626ccac5e853afe9ba845559abca55b29c85ec9cd7808d94c61268893b465b35) (br 163 (k 6 13 0x2725c9194e59a1874b2a4b9a7e62a2cfd5d49c61a6293b44a78b922ca90b95ada34de5ed93446c9ba68c9e6249e72554b2b45274c6124c49894a6ec9e0335) (br 166 (k 6 10 0x20ec35dcd75144653d6b95798a8b2b06caf6629fd7435e326ca8b530b117b79545724f497af29ecc5516c8b95567253d451764e9b32f809796155149d314061335) (br 169 (k 5 9 0x364bd2132d47c26e83ae59f30eb22b3194f5014d5396b8aace68b2f) (k 8 20 0x4e545273274c45ad855d56955cabd6e624c4d780aa25f4d99c95735e7ab2a5a4c5654f551bb92d5468b3f1511af4b13d52ad757296abb666255cd9405375953dbb965a2cac364448a25095240955588d9b8af46cafb2b34662344d9595279cd7498ac6a2a1225cb34c5772629cc7c9ca8b274b55614e5ccc44e952d124f391a30913e25cb5599ba9897b016182c51f5c9a3314b4abaca96c25394059e2c434d62b917ab8abaafde53d13abcc0455d3d405274de62d916955c5cb6662a2d453997cd4514c349e5a4c4c13450154545272d959461cb4b5d5e7e0b92c57b3134539516ba33cc31668f97a2f2b95488f97ab920cdd68cc497ce498b0a4aa7a9bafed91a3090bd55cbb27ed997c066b59))))) (k 8 15 0x63572a9162d32d632a0af42a4ab90ec35796ad114b5353f61b04a096214954d4b01203412e4b159854e022258258c64809625b632aed057a9ab342ce44b0501a0852b022a33facace52ea62a551aec652d2b26095980d057a5048ca82bd68951505393366ad70cd2e602a098a5e857cd5411a48d15ebd68983450cd2a454c045c99a8c96a41d535d5e8af2e6b32a261da7539aea3866dad7356d5dabaf67e504a91124d5522a59a57af427e5d10a915eae6924d54d2c5ba0e280dc5415654d1528b2e6a597366cfd820852a55f3515eb15042153a5a95d57af5a331)))))))
  · exact (br 128
(br 106
(br 108
(br 154 (k 8 15 0x951dc3da7cdb116848db5deda29cbb56a7a1b64fb0cab29d3aa52f44b8fe494a5ac85128450cad551765ec65fe2ea9ec5d33a79194adc2564db296a3aaf1984d34079388fe2ad8d865289957c1fec669aa28713ba1614a52e64e2755d2b5752a68ca669bd3612b30c3295279e887a5849d3a5c95a55af4aba2c51d4b55586b32969f5f89ba7c8b35822e977519c2ce9642a74b5a564dd55a5d44a8c9e5e2ac27e96aea747f16656956976dcc45654f5c82ee5eac97c371777758d4f7086dc65318491736dff3f) (k 8 15 0x709a72b46d334bc4be166992b70ce436ca5cadfe3fe7e3354bb18abcad3f5d5c28d95b18666db673194244be2e599175c57a45d2f2f5716dcc48b8a19a6a8c5d3f2a2db9888ca86cd11aa8a87319785f96a98a6f172872b15adb27ec4abea19a68caf5fe081256ae9ca871722ebd17f2f93cf49591798a7299a1214388cc5394dd339e8bd2ce4f5d2564f9c21c32b979535e92bae8a8cc527166559762751b5392ecd272a3a62bf0bf25e4e41cf62e12e3f94a4fa32c32e4cd425b6143668bf70c5cbba632f9fc9405f979fe85cfc9fd757a5051159885abf2f25e9fc953321299c65b755))
(br 136
(k 7 14 0x15d23259a569ace44d5fe9894552945575c29d0dd45a8a3b951514854f92a5ea444953a469ba164c39e8b12acb930db6274dd4a8ff45d312e5665b5452349d3746bcf5a249531262bacf57a2e53d95b0495898a6e92983174cc9ccd4bd7f9352ccbd5c8bd70b4c95999255819289ca333d8b94b4f5b65e94717b43131648f33d4e6ba23264827673194a91959c5c8cb6e8acd)
(br 94
(k 7 15 0x4c9125c899176894653b510712146b986999a9124ad3728d5594869afca34a67a204a10c32457e9917e8ca26a22626e9ae618b148ca494a26bab525ea6ab227e69da5791a693a5e85ae55992959496820b9cfc9d97a36a1a6693d554125e8da4b4d8c8b49a48b8a1b4b03199eb3436d864c5272331742d9a2d48ba9c3789631a5261aedae4a53130c8b19a936792b49d312d2a8c95fec1)
(br 80
(k 8 17 0x1392732717e56b845150ab9172612745fa5656a446e95a4d67aae845a4ec0aa29ccd49ca8a4527a4e9655d11938a6e9f2ba6ea062e45c7d13e4bb0ca52e5664d5174f44e5ba56a7b655742766a9eabb9d0b99aa32b2e3e56b52a685aba42d41384ff2ba8163e5627a591155d282b2a545f9624ad34aee2c559a661d7c29ebeb315f3267a818b86bc2d196db34948ac8b9c2cd34669a4ece435e9b294a898aaec7ae34d1b695db48a10b9ca868cd358d174a692a8cb1e9d2c93149c916e8459b6590c335e2e9fa5494cac61ace7ac1)
(br 73
(k 7 13 0x70ad4ff42494a7e4592746d294b93a3fc92a7aa5a6e5455f97a535360acc4253149d7e64972193730f22e97eb35acd4294b92ad9a5193a608c128d5719ed345867a5eb53350219c5b25c9d216cd59864ad53f2b04f216ca4aeae4b90b4e5374c52b4659adb)
(br 52 (k 7 13 0x4eaccc92c497902535454f5392062e9592a6db345153d4e62e959b668b0443917939ae9aaec4a93a5399e6497258881254d128a4e93d37673172ac97dcd761b4db34582164955946d4acdb2aa2567a84a059a85) (br 45 (k 7 11 0x2cc2fc9733ca78b83dc5d2f33d666db3449531464d17fa5e6bb0449c871ce2e2b853c5c96a9aec5f9925c8ff2e56636d1712b65345822e4b35189c8f2649898cc5c36aba4092b2b36d9a25668bfc87097319fe25aa6304630cdcb12d53b2c5d7685) (br 171 (br 38 (k 6 13 0x32495166bf051a5e2e679ae0da891e499599a2b50874ad464ab4c7f9b667a56294cd8bb04938c64b9aebb04e964b319a811b4a6a562ea98e1204954be566d8bb6885357739424468fa9ead66a85) (br 31 (k 6 12 0x2ccdb25459afc272bf0cd4bb3e2e28c9726566b511a5892ad30d17f99e979ae6db0443aec28c9719a818b92aae92f57537a98a542ccf1832f9589728cbb68845cd1b68fa9eabab5272bb9a9b685) (br 24 (k 7 13 0x12fa6919b295dc4c5c97a6eaed4ca699e709452565f2b176d11173456a5dcd4598b345d6a0bf64a329cabf174ac9566828d9a3e92252c5d8218c735ac4b0e12962e4a96668a6a8754cd75d9dc42abea8a6adb) (br 17 (k 6 15 0xf2439226088733c7b3688733ca72ecaeba8bbaf82c9ba5757ca8a046d2549cd750b171fe262855d52f8ba173f0bb4293a8489728c9d22d6b35051c5d2f30d7e4bcac5d98651a1260b44db) (k 8 19 0x2fc9733ca757c208daaf902b317e70a5f2b2546bb6c2fc9c91266a5cc929ca38b87b33c84a0499598a368ad410eb333ca78b84e962ff385099a9179592ad3052c9c92a62ff8b9b649e5ec10afc9cc639ad6258a8ad717254b33453543977a99aebb25e8d85294d235464e964632beb316a66a046d14593a562e1279cc5eba22f2f4dd5da986494b1733ce128a4acbe562ccb9324b114e59932b525c5a90ea327418e2ea99febb9a8a32ed09305a24bd356da1429cb93349aa5428cdd20d6a4b94e679a66088715cadaf7275d9de2e26a950cf34cc12ee2e85a5e7795866a9aa9a12a0a6a978977f98c5391e7b13928c974299a84a1c5ab3cc3598bb30ca3424c1688b12fc854d5b615))))) (k 7 15 0x28b2b345352733f26b7546c4ada55d544449928c8963e935709395288cc5daeb51563447d3756b090bb2c5c2849fed30db2ccda6892ac1081386562ce5ea98256aaa3abb3951412b3940982c4cf62e4bdb6cd)))))))))
(br 110
(br 151 (k 8 19 0x50d862d96626c4b30d771718651d1c598b65d947270c3204b12a461af62e2f4c3859313362270a9c304b53458614659a6cc35e9c2335b66724e36d9a17b1729d766c9bc3359288885a229b2957a708c16d9dc1b249b0e2e858cd4c622708c130db67f0bb4a51164a162a68baeca77092d5e85da3c996192742db2871665398614693a3c3faccc308549d7a54a9d822524caf4cd30cd15a89a952a76cbfc4852d2657a17a99618bd4b51121470992a2a8d762ec4cb0c23d86ff6ca7c968a95e96a23c9f5d8a9668b125a54af4d91524991a58b34c17f84acacbd2cc9f1324f97ae123d862f52b4b498cd6222f4c117a4e4a96094b6199a670b16097a4c59a770c32f5c2a8a6b376dabc6194a13296a7ca7708709354ae8a98ce448a434b1c298a1470c6d5e094d153256abc2b55ee1548e127a98a4296ab59a4b49eb3622cf) (br 141 (k 6 11 0xada8e90a9658b3c12a9b50c5dd2aaad4586af8cd67c4494abea6a8ee10489873d21c64c866230ca5242c718697a791129429622b13259a295293268a2c48723dc317) (br 136 (k 8 16 0xbab342eb492eac9668af30d826cd3470a8669ce4c2adabaacb5112aba94a50cd32b30b668cd4e551365ff3d0db1e489186d9b1860cacbd36dfe186579ff435469e14656b6cbd70cb49c8709ff395e65a30c95bfdb3350af305357f8e14d5b696ccc29686274d93051a698d39b9c23666b171332ee5a639a633d4f34cbd324bb31d0a25aff30d83290b12f53636616708cd3052d366ca17663d7481524bd428c15c52d3655d216aa5c4812f5555254a0a5619fe5eb666b31) (br 96 (k 6 11 0x29a4ac5d3258b0c8b89b42d4e243179395ebd0fe478c331e2ea6b249c9864b8978598e57b6c536629c8bd5365aff0dbaa96a25aff51531424afa684d8b154b6e7329) (k 8 20 0x17b0b19aff252b2a6a45d293d9176ed1e42d4617a3390e4bbfd2d49d2117a6c8d996a430b28a9aa4317a194d4b5352172149ca6a8a9aa431717684a4329c993d4b5214d44870ab292d3666b4dc4935485271ff2d4a6fe515094d4db1c29a9b72d49d2126ab297a6cc5eea4242c6172d36c36e5a98bfc85c84a2a431724284ca6d65944ce9a6dcb4a6a4e90a52af366c224293c2c3666a90a9b1736c96a4effabab4a2a4209d61a64b136e2e30d272ec6199a5dc5c8ba5b47535c2054d955e699a25a93ee126a6ca94b115e5496a6ca65fe2ec4c9276b14d595b96ad73b5abc2c6d72d0b56197fb28ee49a5a5316a5998e2d49731d8667948b126acf36c66986e118663ca4f64a46695e5db8494b6c0ea52932cf27d5e4e9a66c96a12a68b859aff4288ba64b14a48b932e119adb47866bfd4739)))))
(br 102
(br 136
(br 146 (k 8 15 0x157751b4d3af73357c5999ea685195f8f5ee86a5a665d45fdec59a9a52974e1a9af4a394da996217b4b4dd8667b1c618ab57b662accfb1953cf9435372a61d57c594b4cd3d4dd4dc08cf4bd0bbb9574dc5c9b2bd20439a54c7ac9972a77761d377f9c32b2ae9789ec2ca957d193865628a9ed2ca6cceba4c47725cc74f4709fe3b92e63cdd33bd8bdaca70a3c709e56ba9b6c313655353dc68b2cc52f4f5375370229ba162d5fb78aca6cd3384acc66ea15359a8ead99f3d5354328731ae8d08ffafd0d3754d4db494318269a879115269b868b17) (br 162 (k 7 12 0xcfd198646533b3aa64e55f464d3598b34ad24b995a619c21855d2ae70abf49988a92e65a1c3334b632db272708e196a5e8db44a1abe859194b59e4c5196db1c324e12be70b6cc3988c350632186e1293439b95f3855350e5f17) (br 150 (k 7 14 0x5cb6d2b2f4c70a7a5e9b584bdac5b6598cf2c58e68858b6cc7344ab6508cd35b62e5695e98e688d1a3a5e31cd1384bda98b4a9eaeb6c385b72b31cd1b2a1467a6ea1a9aa78bd3854f6894d2175753e562a45e9665490699e14a7f145edd6a6a51b654e565e91a54a86464a942d432f2a1d96c650e9e95) (k 8 19 0x464c960499a62386928cd34c0db4988f28db64859a68c9c3395a4c28fa256c95a519429492f4d11929c8db45e323c9a2759e9714f4851b469a1670af48cb1cd132dd45a5814e4cace95a2f78d6954f22e68b4b814e67a2178d4e5815c4859c28cd3569c28a49a29b1639ec650b386ea4ad314e4635815d6568ba328d9815d57198a664ad194cef61532b45d3346722a79492a4d19ccf6daa51174f519c08cacad194ced225699a3670a334d9c85253995a7a99c64505634f6570b386ea97a542ead93254995a365b5819c939526624ad2f117548dac2ae22a46d614aa6890a4ae04a49b375069d665642e5e8d8a198ce67b652323467a2568ccf4a6ccc59a1663cc50a4c54b5054750d3d1fea3ccf4a5d4a6ccf2a2368cce54b51d435049ccf48ca37334a86059e52539a6cac364c99ecc6cb5d))))
(br 133
(k 8 17 0x29b3d4c555515194dd212ea63cb44394e9b98eaf15e2cc97269174855daa8ab534bd45d4a2acaba5ab110236b2ac4a9451d728c912989b2bd169424d92254a3657b65098af4c74acdb486ca5172a28ca5c4b245e92e8b9b6e142c9445d0236962708958b36d9568ba94b122e68b85473909d8b9b6535593264221c909575ad454c54395a7eaf15ea3a4e8bafc4c4a95e9c264a9d472f0ea92939184d94241e5259c8bea9b391e65a84a044fd5e969226ca12951b23ca126d3454a1532b14192a5a97b6c6cc5cd170840a42709a32d24ca15892f36449aae6cc9592ad12650a5a465254b5b62562e33cbf2bd17549a236c6345cc32ac1b48ca55b68ba94692ce9a2bc855352d2cd62485255954f26292a257924a52aa458d6da6c657a25e93cf4a2c851928aa1cc44aa14bd0a936d265ec9592c1)
(br 127
(br 96 (k 7 18 0x15f2beabc5d274ad2f1925ed0c64d1eca50eb22665ed7d915a54334e9b25524959859084697a52d364b192caa6ce44657a4694a4644be3269c85392969b551622a7714bd890af54d94855e92b2ccbd50c28d7ad3a6cb44959345) (br 86 (k 6 10 0x2547549436ca9152af92840cad25a68a996b8445d094a9666d9a2a5242508db6cb242ccd193a5a709a6b1) (br 81 (k 6 13 0x11949c3867e44966c1a672d514aba4e9ea5697a8a14e4bcfcb2c5e8e386b22cd2b45e832528a848b9b0695cbe3215e4bb6cbd709a74d0a54fd4db5a9699ce4295625a93f40a92a692a5486d2957b43) (br 156 (k 4 8 0x385270a950cd358917708d3386b255e8325) (br 167 (k 0 0 0x0) (k 8 20 0x232a1a4f3d484909932eea699a872d514599065f95e4b9193852797844af4812568625cd350cb2a15810b63f8e669a4c21d526da4259abc22481384a95793a244a969af4464a95ea82a694d70cb51e1c32d08669af455abc325662d3658ba425ea145629b571c293cbc5e92b430e1ab8589535d30d7a535413865a8f1a840a94971929510a34d26534b3968d35e92757a3c7e112bd594812c4e113ac92b22ce8255d9270a9a2e2acaf481504b138512384da3852e8f248b2a14934b470abc45d77c4977ae90261af4a60fe399a6934b464952acaf4465212e57a64aca2f6b2852e850cd34499ebd36c790d35e92ab9204a929a67b8541324ce24c55db65496690abc325665fd432d5123694abd0895e889a09c2a6cb42cd6264867d64c95e919424da56561325024a8b149e428538870cb469a4c34d62529c264a14f725))))))
(br 139 (br 162 (k 6 11 0x97b24a53842c936182c933cdb3b859348e133cdb2869b4984a9a2e136c6d8da4ab2a90b246dd350b571b64e5c36511b112c164939465c349) (br 146 (k 8 15 0xbf57cc933cdb0cf6b54a2548136dc236ccf38592850a91b54e599866d9751b59e5f97719e9b1c26dac470a16ae204952cc6d5d4db57f1e2c4e1c084bb6ccf38435d62a9b2a4c5c9c254869d645a6be6dd3434d13653850a605656acc72ec70962c0aca4329a44966671123499254c6ca6a751e46da129aa09b4649a77511e3b90e2193adb518af8d3bad65ad13dace84c908d549374f6b264e54aca3264ad34d60af409d61a9452952c924ea1952bd14ae1478a6b24db3850a152c93855ad9) (k 8 15 0xc9c48cad5eb2b8b04baa826cab43993f17b75214ad5acbc98ab31b2be6dce48ca7234c9cc655fc29194e54125469af6ea137bda6c8d263434654b4d11b528a5385460f26ca955a294bd0731765ec93850a237895d4ad4e56b6d15a6094d3059e504b6d35b62dabd9a71b50d750d98dd34852b254a8c5667a98b057a70d9462575192858d85966290c6e9a9c8c92c4e156d7497aeaa1a369c9531592e662a1a5e9ba7a58d578ca72c11492e57a61c6c8ca8669a8e9b55))) (k 8 18 0x4852b1669fa56294bd57d0b1b19244962494b2cf52d5e9394ab04a1892b252d54ab467abe28e8e11f2f28d47a4abaa98ad28d5d4b4496ca6ca9297a54819589693f4ae4b2f14d5751f471674ae5e49a8ea312d97a8e92c6d7a08f4fc7b97cb55330c971874768b8427e95a3e4a15f254b55a1c26759cb69c252d492ee259561bd6d3354e8e137572ba3c6f1361b8b33988526d1911e42b8567579dc2b5c33716733860d5cee7f0ab608a957d5acf0a528cab648d25ca721568f28d5223caf10cc116ebe2e6a9d352d25b258cb5e5edb)))))
(br 94
(br 154
(br 104 (k 4 10 0xaf3867e4c94652cbcad33c6997711) (br 112 (k 7 14 0x15d181928f65195aa1a2252aa42eaa8a155d9292555497aaa859894a555195f69a11f2f4c68650d3f2fb4d56897aab310baa588b6428c9d2ecd9a692f9fcb42632f254bf2f8bf174b13682c67f253d81b33f3251e96cbc95a194a14ec929546b5) (br 108 (br 136 (k 6 11 0x1b643aea5f8468eb71a594b6057597cc45d5639893e7b2e236cbad2cbacbe6289266baa5a21d19a5a5e4aa9421662b3) (k 8 20 0x4c52b4b4c9022c9f4388b5f83babca96dcc4b31ae549773f4c81b5feba9733f248736958122c4f184bba68baa755122d3f4b4db2e826662599cc4f69498912a949cce2fadc90b45d6a64cc493acc579af3f38885c9cdb3d84eaea9fbfca5216d749cb94293125aff49d5b2f1317f9928b95b4314d6b94a5c84dcc44bcbf2b662af534a52e452e6252b5e162164c8e331534a51ed8642ca5648979568f13a54b0c61a945047198abcad564b9215b725)) (k 4 7 0x24aa1a5f2124e52aa4bb24e5194ab5))))
(br 146 (k 8 18 0x214db28cff4bc9098e52a743fd0a939274e94abb262678f652aa4484952629913659a8dfe31e4e17c7b33dae52ad4a59525d8a305da6e2e85c84a5b02378ee3099edb9890b33d2233c9529d4a4c4908c25d90b595782adb66999e5794e851b658a4251aa56f1a6bb7f89baa53352cbb27eb8a9645cff42e426dcc45d88d548db33d534a696c322f1b6b819d867f9af170a38bb1d712172b93b041659f982d72962e5ca8e51d4b9895f51e4e28ea1c9cd3ac8acc5d3fa08a526d9250d4d1ae529726194193c5d594fd534ae5e152acb0c5fabad729697cc62216626e97c2d5e4dd172a54a4bd36a8cc498ae5596db64224aecc47b29552ba8a9225192ee5a54c9f94a9525e5d13f42b46a5afcaea2e8717e559862b48f57b6db20c997a965f9628d9462892f3dcfc6497e97963312956ae1) (br 166 (k 6 14 0x45cdb4450b4a5ae989862bcc24c511a58a9b5cc34bcab324af5db048b965444ad2548ca95fed90ad445b66197651965555a60dbc0976ff3025db5c88d3d316094f4c4bb575b32d) (br 170 (k 6 14 0x46d1102a6fb895a5195662e6da5246575546222caff36d291fea7a631196b0449d829e92d4bd31888c16da16d905d2165e4c622e1) (k 8 15 0x385315244b6223065e35caf8dcf46c93ab499e49ca795e93e55829094f3fd2796a54d29b6183a518395244306b2852e2a9c0860cbd4346ed24bd29445312637125ea1a3749504a0e965aa525e8d9170854c45395f27608a53fdb296cbc304a38ba167fd0c94c6e7ab525249e5e8da22446622ed27a09471313061657c64ad47393cbca0a5e7fad26cd0c69a1696aa31125e94c6e7b7525a60a4ea595136494dd4609c32d4285dcb4c712f46e7a6db64859fe6798eaca96519b6c1528325a56c898b24d9656eb2f08533e5f2d25e5190b565299eb0470c6d6b6d23233e2ea3885ade93e04565826cda4939b3759784dd3d4fdfe93cbe5a1818ba16c11827fda47fb64858c128dfe28dc32da1898a426cc5cc938637651c28d885256235d)))))
(br 146 (br 90 (k 7 13 0x21663a2eb118ea512657ca456c2554e4b88d2b6cacf22ed74295b30ccf4992b5792f4ae5ae116651976539ae6793535ccf129386ba5d5215767a2951a56d950a31d57b9860a9d5f1dc7f2528f33c6793a9914e7099f5749a66c908bb0a98b0e6a528a535c6b94b176485f8ad97c5cae895568ad4b94b354adc2d9) (k 8 19 0x15a9f8bb92e38afc991529ca5aad6d962af35ca316349caf5f962d315ec32ec888510f4651e65246b3290911548a90ff54a2f3f22ec7159594a6ab259c2859ccae228e97a2f654a552db2168b89bd94af94ab3395284454554a1294a9427a932b4af528a596ce4894ab044b59e699766194a4452912688a5aa54e582b91761a64f90e63ab50a24e8492752b04d349818ea9a2aeaa514ac188b24ac83eb0cbb3246dcf54d4ca3614745db697966c335cab384c9478acb6d8217e8bb25110c74d89fcd5412a57225caf52b6c6d89aa7ebf26ca75489f579a636ca964976e1568c92951109f56b845ca12db4291736c30e233d2b284d352d3842fc9f94a6534c52b25c284ab52ad914d44539528bb34c69a4c6094b116495e22ec30af19260a96625ca12db0db324a598c45b29d)) (k 8 14 0x3845898618652a3d926793f2bc57a747d19ead70cbc9786b93e67cbd925c845eea5693b2f70a6424c9d149b691a5693a49cbd925f91751da62bda2a319e13b3f30ccf70885cfcb36cce44adc221615ea515f3f97b85a26790b3fd2960867a6295b86362c4c31525aa12cf36c579622a52b2c5a62a58628cb1295a24e5292a4d12e4c36db843fca7a8adb9490b5882e54a5891aa8b6d21a68db14a4acac61aa4d188b049a94a97a223fd316d8bf4bcdb70b655b2d))))))
(br 132
(br 154
(br 106
(br 108
(k 8 17 0xbf04b9064eb0cc9314ad439563c8c52b443ae28c956b933a8c957251fea75f8b92b562aca7c6695a5ca4a8c8ff2ac9f2ec50d3e4eb0ca74b84ea5f0a17281172b10b18cb843264b51a68a8e7cb11ff672328da534b5667e102709622c573554951952a54b8a9a949374ac9fc197513299a4a88aea7b23292aea8f2eaa5d5c5693a66c6e8e302a5aea5599b11232b12ab41546a65fd2514b5cd2b54d3fc99512c4b9aba5c2669658b16acaea8f85acc2229fa82c5b694d574b14464a2e271605418c84489a2c8cb250b3166669569d38a336d988225565aafcb327d72db)
(br 136
(k 7 20 0x3442d687a3aa6619ff4b1564f9feb11fe55afc2cccfb68b341eaa2b4d1c292519e59a0e98db55d0d2a2ab459a0e8d2626788762d4f8393c6794e5d9769652cb9173556148db45253c861a97076152a55868cb5624c5291672b4cd2d6daa4ae95a46a5a1314fd1cff14aab5da8c5c8b95197e58b4c266c99290241ccf2b585549b6495794a856aa4db989792c572cd)
(br 150
(k 7 16 0x950cd5c93a4adb4c50a9538e213722bf8d32ed2a5c8cd5690719e38aa4678e29728d8ab103f144b14a89531b7119ab15c8cfab37117eace06320cfbcae6da8127e6785599ec55cd044fada5498ae10c30aaabab5d1d52aba4edb8384fb6d0b35cc32ace19f899962a96789536d3a4fd46b48a3dacb8b8a21f065595961c1cb34fd76d1)
(br 73
(br 178
(k 5 9 0xc51c298962254a0b16da49531ae91aa90ca44ad42cc893892acd)
(br 79 (k 0 0 0x0) (br 192 (k 6 14 0xdb204b13845557d195413242d0f6ba2551a21d592555aa908d54a8c6d966385798ca628db348c9533fd2ad3) (br 199 (k 5 8 0x4489741d5a5c98aa9107295525193a66a546696ab3) (br 206 (k 5 11 0x36cb33842329d2b4e2d0a8236ca3989c258aa4d3) (br 213 (k 5 9 0x2da3153a5649528d5aa9342da9122cd62cb8b1504e1c6af2cd19ed3) (br 220 (k 4 6 0x151644a89c4e14c493a3698aa21c4c55461757) (br 227 (k 6 19 0xff539b6619ae5599e1baa433d0746d52670a754a566d99e5f9cc2fcb933d9a7919a7f18a8522c3348d1b4ad15a469346954a5c588db2559a9d1525f9666dad498a56d3) (k 7 20 0xa5a3629cdb2ccd733c8f2daa46d97749c56e0d5285aa237087254db3429887244af2cd46d52670a733d526d9cc478cf669e46799a7f15d235528522c598c52c4b92346d2b4cd19a5691a4d1a552970ad254c554a74408b931552a3256599526695127502589c2b50d2a2a32295074aa56d3)))))))))
(k 8 19 0x16ab69a67d1a2a8a628d2322cccf386da989469d1a698d74cd13ab68cf29d6d2e91a0716d9a2d6a757d5356d5a8a9255a61666d9ae890b336e4ab69c458c64956684e8dab691aa921667b4c4a9b6cd428db05d29d62ac9b656aa454a8c2ccd74486bc956d38a326d92a36d0acd19e85b4c4636c8134446adaa92b46db34d3188b690adb24a98ada46aa4ad0b11f45997e6ba2519254eecd21667b4c7e2a4b515269a176d534cd0b37f8a9314bf2ccd1678b125481544d1858928e2b69a2b56d9dc9a0cf599dd2b42cdb14eae8da46ada29c8f19ab33b95aa928c2cdfe2159e85b4cb61b654a744c6ca4e98a85db54d2da85b4cad070c94eeb6a3256b34d357)))))
(br 102 (br 109 (k 8 19 0x2cd4d4fca6a7e93a648f13d51eae55d7f5cd6b58d5f54d47c18e14c49d2e6da2bd497fa560fa44ac464b852128ea5cc51e1ae93a4cf63246b992b9a4d49262af518af314c30c52e5ae34a32b10fe6b8d75e67e55d633664f2142c94a5a9e47b2e0955c656972e25ca9692c86ee26749b49254b4a159d3d5269a55c3fd2d9e2ae5ca934f0ff4b98c445c9423b94b0b1a5d4d3f157a3d264a5263229685284abd264e1734f4c45c96325888b6d3d5953555525970cfa3d9ca3d5d3f49e5b07) (br 112 (k 7 16 0x2f2ad22492a322f353505774653357d27558a9a22b2a8293aac9fa9a93a38888f6368c244d349293256a8f3f5a44952754d5e8894250ecac688da2343a3c1d8615392a733f535fe951335a54a61cac097b28c2952c64abc91233d075552515557de55aa4942a909bc1d3f61abe2323da6669c1ea641d3fa39fed1) (k 8 16 0x98a9a59abeab1574704092a859293f5367229ad726268946ab888d729c68aad5a44488b1c4aa564e51154aad32464599a2ab52c2c18e999294d2ad5a10e6910e956e47f11a52a924aa4a62dc4838c798a640da8e95a6e4c462345212ea72ab18e4aa7296d3622afb0c9094abaa3292a722568da4a99acca392561c1c1b2959295a50a36a52165dd0b5998f3188b249c8a5a5663a64859291b57c98d1d4b4cc5494b2cd92b4903254b49babe9c95fa0a92a5caca5a6f212e2c788b3c4de4a88925264ad444abacaa495e8895b771494962256b3d5212dabc44530b9889ec92a3c58956ad17146562a6a8d662cc4b6225195aa527e52a644864a50a22c34a8bb98652c45a2ff))) (br 98 (k 8 17 0x8d4f47eab9554f549298cf2e8b32acce33ca556c44b4a7f430c333e221c5b7072166da8c163112359e61c6c6b8a54fa161574a67a3ec1d1b27a41d0b1103d2167a990cf2ccbf1c52588a16ad548cf1b488c1ca54e856aa546216852cc4fb3c935a84952130e0e59c44a12fd76c91254e4a146e7e67838d9557838484c94f962851a4933e8a34e95a9689d2b44ad2556a42519629f1472d1252fd5a969644452590946589b44fa5a7725a56a2c30e0e30e36889462690728d114ea555e1464ca3656da44b9dc8b4fca55db8409d4c95a64c845b4da4c95ae1928db25a56da42ae852667a4ea5a56acca58891138636d9) (k 8 15 0xc32c56d12929586859567099ed119e55ae434562948bb7f9c2d914633d492860e34d0725ccf569392b42525599f2d6d95a274ad70c1da223233e9268b863646d7219e4fa4c41d0a9ca376512669129839199c9dd922acc938470c6cdb6cad44c586589b617e71544b19e94a04bafdb644a647b2e4a54e93d888aaafab48f2b156869d5c2e25586f76a98d24ec44d90cf36d26294dbab9b2b506bb1d4b30a98aa62242ca56cab5921767d1b54d07161a0e6999e5245fb6d21a68854a56d12e839a58d53467a4cfab50db3fc4dd27a68f6c306ca5258d35869741ca6b4cc91ae699f56a951511d434aa4a334eae5da2233d2b19e6b9a65d97ea922c4499e69a7d5e51c9f6cab5c325))))
(br 127
(br 106 (k 8 18 0x27347535411753154796925556233713751e5a88ccd19098d1d4f968d92632d56e4e297314e54514da3a8aa9cb63228f27157a3b0aaece5450875355da3cb5534453392b6c28cb11522a632cd2e259a9a951c2a6a7c46555b88c6a6b6e5a12d54b3496e7c9f0d393f4735e5ab28c64c951a6abedb92cfc98885aa99a4c5baae93f929434c5374e53f5755528a9ca665ae7ea7d6427c970ff265db9e33afeb591ea1d4c98d065a5a4cf4c4a8aba30569a1c94629c238583553762254d5f444aad055954496cc498d75b32b24e98aaeae9454ce22d1) (br 146 (k 8 18 0x1629594ec11b69594648afcbb27cd30bf6d93f49e4295ad4304d734d6a95088b04cf95a7e4fab47094a4b93d50c2346564519bb99e695194f6b7495482accf5893251dc2a99fa9a4ad374f54d29b3f909ad6549ea3449d0b58dc5652945596a5c93252d34519565a88923d5ee129a9eaaf116d8c14dcb92accf10e5599ec4acab1162a517b5497258b12859a71159b342a4ad5893236e222bb2b19a3054a25cd721d464cd454b56adb1769f70b14ac8a35993e2e4c330454986cd95854b367e5dd6b56d5f6dd5369d3f61ca4a5b4708f1dccfa3d5c87132b294a70c9db6dd0a9d1d276da8649d9735d77958d7147479fa420cd4f5533f15da3aa656e7edb26f21ab93f10adb486e6182a1cad2136e22c9) (k 8 16 0x5493ead5244aa4e56a22d914656a828ca422cc4ab04ad50e5a2ee5299eafa872b4ccb28c14a94b2d8893d4dd332b51105c9424cd5e52b04a36dabaa195b271654667e93a5a2554134cc9384b356a2321a6b3494a8aab9295355a36cc934d462e66ca8b291676d89fb6e52a9d346da5261cb58219e649462cd9a60cac95d2425e569ba6299b444cd5e5192b4cd9adb88b749f95a6893d51d372522cd8556ccf9ec8533146a1cac6da57550cd36656dd1692a4cf2ce56908d96dcb62238458a22283492e5116d92a585672d08d6db7582c5)))
(br 133
(br 106 (k 8 17 0x4b9b266a1c9bddd8b53c589464b54d66858cb55119aa5cc5290a733e5b195155246531408a32fd1625cb329cbf4acfc6eadaa28b1274a32d4d9336e228c59afccd2c8b3364cdae8b5304d9334da2d4d9334ee2d4d92a6ac932b340831f712a7a796b049ca6ed32863b97ed94a89310ea32acacb0ca719a58b3c67982a1a62d72b243a3d532b0a3608a515c876185f21c43a9f5723c8899a6092d5aa8c2a4ce1faae2cd1ec34b8972c4912e4a50ce43a744ae4a5cad57e2c4c530cb52fdaedb1822acc16796a305aed1) (br 146 (k 8 17 0x4c9b6b333d31111959b627a4693b1163a949499218e959565a99269a3c852654ad918e90a561b2c74ad2164ab44ad4a364a564890b255ac122294895a6e69b3d92c515e534cf54c649337b5c58e4f52d4e5535c454d2f476d893d34c92b2a695664d0ca1cb4c0a86a9cf64254c33d77aba6e296bea9cf5552d260d0cac8cf4c8c15c6ca64ce656cd14924f2d5b55d0e2a28ca8d1f489272aea54609466cb14a3b35b6568628c5a5d14a9ad6a6d0d27908bf14e93a6ec126f77292a8a8a9bb3e56e10d9639435165690895cf5213353752d9e30466b1c889932161830e8693c846199e66cadc221c9b146599529727c8fa5a88b1c2cca34b8fec11825298663a3db6dd) (br 110 (k 6 13 0x31cb330d2138490a629b8e196d0c6794e29aad19c9923c4f66ecf2629ba5290b24db6389bb3da6172c36cc44638c79494e4a463a5adb8884a5274b8fe47b6d322a454a9dc228aa731d92c1) (k 8 20 0x3845564251d3112b39305436886dc44b14a451a2217e6bb6d2160b858a28670ab5b32d04fb44b92fc70b041b690b05c294b14ad50c60a4e39b665ab5166262b1568ad70d3494867c44b12226094729629435a9112b4b555ca350d933d09553c93ce561ac95948686a08bd8e69ccad214c622564529c2c118b61214589c2ad2e3431599cac69ea824f6a698ab6a1a8f119693951d414c464a8230adb2a54a68aea54c999ccf42ee67ab75764ca352c95ce43170268c8467a8eadcb5319ec444f656639a298d0eca5e56d18ed14c5612b2a0cf496ab4177529775999f2b9eab6a3a9ea5a824f4d19c8a533e3e181b2aa668cf64214fb2a833d98c46ba2ca70ce499506aa13270962ad28d111dc57aeab30a52c55a4c62251b1c4c84aa5ccf35d8288b6e9acd))))
(br 136 (br 106 (k 8 16 0x96b1430e96ac95658aa49d304bb34c69a829cb345d8b4a62c35dcd30d39ca96a0a87531ba98d7c52d592c5524e982cfaa8cd1864fabe3059f4b2d2609bb434ce4a54c9f1ba54a62c3282cf96cac5589735d8aaf883ae471254c526299c942e531a7a672d549314cd2d6c92566b6c4b4adac89f30cb3a5962186559ae67afa479b44d266959b698a343c92aad1ae679072cccfac92a41ccf4c5624cdb72d5489536cb12ed3a18a4c552b3d1c95aacdb518c32acd733d82d1) (br 110 (k 8 16 0x167639a211e53aecc7a9a7c639a3471294c6aa4c529b2892d4d4925a8da52d1253214d95324a9e92d4dd2bb3ab2c72cea5a7c4950ea6ab2b894d5c495a9c844dcaaaa69ec853143ae2d1a18b3242a4966af256bb09e9c45526d2a4acca92b1ea22569f15ea399d49264b362b0c15ec3325554a8c32ecd34f84b46557976c368856a4a66856d549d3354d4a9a2c315a68976519a69f90b845790234c4f5985cabe423847126da24b8b34853a564aea573d27aa6c858e18ab331d9acf1665c826d42cd2e44db444b52570aa2c35784ba8cc312eb32e4708feaf936af6085ca346326c5cb158edb) (br 102 (k 8 18 0x13d38454d499ea94b4ac2bc8c8ab795235615e5499eb14a994962e346199e5dcdb18a69a5696d4d5f9ee144e541302a9abe5dcf58b7d067cb58acb971c48ad99e7d24ebe698d170dd49e9b2ba8ab57cc961461957953852a2cd692a70727adb27aa4b3ce162db431d8a9092a384a3b0cdb68a621575351d7709921595b68fe4db122650762a86c3075549314db123458a56ebedb0c557e56605b6a495b60642cf9ed9430ce154e86a78619c2d131e8e14acaaeec31d4ab51cb2b12db57cc094acf9ed747099e1773156961a5ca5a92cf9589eaad772d283b0ca4b3e422a6b8b0c30ea7472c4b2aacb2ae2a4a8ecf59851ee2c32c55f33d8e2a733257494c52d0d3d4d772b75f47b033d6dc9450ce16199e24a8f5ac63296cba669b2675f385b65286ddb4cf57c25a9561d0d8e325754dc6199ea3b2e9b34d674d) (k 8 18 0x18667c8421d296195670945294e12c59ed128e699c2d9256909861524598269ab4a999ec709ea969baeeb5a7cc32ad4a5999f2b1825599f216497727cc333c5293752d9f2b525c26dc945b54990894b0c2b56527642cf13a46b6da219f2136ca32ed53295922cd2b20edb2946d8a56185293a60944a167b443651b2eca3598a9c84db838a551d7e6b92136d2b2759ec99e86da869cb4454cd34ada33daa92127adb05497753599ae5f9b69594a4859ec95242acc333cad909b6e1928db294ad15659d53595295c52b51d866d843d9d2136cb167b4427cc333e4228da26db865ac5)))) (br 148 (br 106 (k 8 18 0x60a5460d654b2c46199e2c44291f3baeca324d2d14b2c64a96b653f3f2b24aa96588a333d5918667d2cb19faa44b51f3758a3751f939451a416c8f8fb02b2d748513edd083b4e9c946b5a5cc7b5c554ca21d069f628d71269f5c8c16ecb55247c5ccb56a49d5d49493d342958b2d6cb6c33dbac6a4aae8bbd54a9d163e54d5f30cdb6ccac3747da291a1765a98251acadd2aaba96aad8f85d9564799e488a92c52e36d471fae8c128cb514760d7b174a54390716d26a73476d94751962a917b35db667e5c20edb254b1548a951976c5146e149e5ad1) (k 8 16 0xae95a519769c982e11c2c336c56b245691f594d32ecd70a56db6435d929bb0ccf839466094733e373d14a2d42d2345a9f5265958a569070c55ee7aa597f3f1535696ac70c75a8a362b6e3e2a655acd2b31c2d536a898adb18ac36c829d3f4b644b6abad5b3ab29b32b0a39f6da2d69aae9470da609476d5758adb70c94648c5146638c5495b2c94f8688c74f9b249b268e36427c8729e0e47a4abb242c11254ac972ed3e3051b9091b68b8586535071478da9a15f6192a0f3d12b8da0e790879ca7a83d9c33ad6a68b3346374b2364de0f216784b98e57a3ea28af23e7ac12723d8af6053ea30af60d3428cc1a398f250b516b4f91e63aa4c128e3e13d731ed4d515421866898e67ad4a3306cb076db7428f076e98aa698203dc1d5251b743760f6d10728dbb271ba1d4b183b15b63154d23db21466d983392426dd35c32d)) (k 5 9 0x90abcbb09cb6d21608a956cb54d18a5095a09560942dba6b3447e5696952d5))))))
(br 140
(br 112
(br 106
(br 104 (k 5 7 0x4b54528a96a5ca2a5b311fe6d13a5e8d725d3133e5a28e8ab5) (br 139 (k 7 12 0x17a4eb644ece451d7953ada4a9315eb34275112f5825b67212a77057b4b02bd66d544e97a2750e4a84ad7a9a8da4ad5d814459b451b217a58b656a50555668bda2a732515b4a57e5899a10abf2c4b4b3567a395b4a65e16b5899b47988b6d5d614fcc0d4c40d56720a35d93a5a9826d182bd17acda2867d1d2f4fe6b2d) (br 94 (k 8 15 0xa10f25894ebb0f2a31455da7412b354e90a559626984eb0cbb2c4ab28d1e7f92d25e85a673f56c57d1241d347b09ad7d33b48633126293b0eb1ae29fc1d4e2257ecd02765aa297c6d9fa9a5166283ad4998a0cbd334a67e98aca4c47349e5a4fe4a14e5593abba246d1ecbb9feb6d344bd4eb6973319a83da4f4d4fd314b656d90bb30c679f8c35397724cee93a0e2ecd37f927b38a714e83aacd32ec55a5e77176ffa99aec1) (k 8 14 0xc530e9ad92754528c28a8387a9d53858e8e8d92f5747d11156d95fb344b56a4452d5d9114b5826c8c128cd314e2fdfed94a892b04bb2d4d919f2d40cac2734d4b66a27f4d1f52d2356a0ff2357e58ad52e2d53a5194729c975353125a4e92e4292d67cee53a3f3f5d8a3cfca733c9d2c429e7ebb69896a154b5bd3929a46a5a9727433e7725e7ebb302b7976d3a986c99ca334cbb1624aa9cb7a9777176bba1e569f))))
(br 102
(br 104 (k 7 14 0x1113fd1b50434e0e3d959528954e67e98cd483a7e98883255395266b85272888db5654783a377d1fe1c452a55915266b752821565da3cff25caf4cd799adb426379272abed4bce5c98e348392f3327f479ad74978b6a72a4cd60f5526a27f2f4792e2629d134c588a372d) (br 109 (k 7 13 0x51ca3a6c6728eab30c4d98717099294ab9294624d8288a5c5266a4ba2307186871562c43baad1e438c14452eff25e2acb160a0e88b3c25f5342d1f4cca2a668fe5d873b8ada67254387fc950b4e51159cbbd4d5b4cd2e2864eaf) (br 94 (k 8 18 0x236b1b0ca32ac41c899aa2247ea641d1f9fa56399633044d27e33b64b1558ab30d8711c8749d7621c631ec936993f4ad4612f9898252a8c92a2260b0e2e8f09f94a8f285463048729556182369128f5dbfc4182250b3f19c9fd347b10aa59294d26b3113aa58893127e49a2e7b518506ae88a674525ea0d544191e4292a514952ed121c9634d0c32ed1226963256092f1454e8679fcd4a383a9c2ae5e889fe3048528ca6cbcb3cd430cab9ac1c92c46f241d355354556f56495114b535d09111572f3fc97abe499ff5bcb92f44535c69354463e12a9fa8c92b06164bd5399abc2264a1d57953525519312962230e36bf) (k 8 19 0x60d5d392b7494444ba8eb984bae75b2b78d51e92889b32524b6d17192a235d0aed5c8515dadb1aa3d264b551255191e525474e5824fd3933e5e2fcc1316232d12fc1a8f351fe9785276a305868d9b34d958a1b051b41d2f4e67e1829d5e49ca9288d1533b6aea41d2b4feba4e4c11feac94aa3cbd07aa857cbcb99b30b2a6ff292aba226ccac25f21bca66a3cfe4a1126cafc51b1410a3dac69d53956c314746db2b5157ab1475f96a51d6361e845a8478f6a72acb561e5ca58a3c18b650926c7849b0ee6a492546db38d2bc21ca725d5e25c9d5091b4971e14ea6c951b6c94d0f6cf88de421c9d979111ed9f3315641d86294559a707a9899a0c7e6a2d4a32924e70250a234513f5f89d6196aa3cd62e95))))
(br 98 (k 8 15 0x5352d57d471564b9365c94d4fd294d55e4b47fa8a93d355b2baa6a5a975a977250af4b4a697a969b33f144579b28992cbc9c9356cc444be4248a724bca2a9b355a82be8b354e93f485b3071ae5f97745d3ead88d24ca14b89328557839354a43fd0b3baae6bcfc968f24ea942ac8d4f9168941d5e10e399fe9f344bd5da8c92a9a4683fd9e8392e46d349d5aa6427f8d4ad9d51521468a292f90a36aa2c693c843fe4247d116dd169a4e8a32c52f051a4465a4b6c6da045ca932b1feb1c865ac1) (br 146 (br 94 (k 8 18 0x9095960da68512169a44485a6a317e90965579623c92251cb45351b3d8248f236d767e4860e2454a4fca51ed07cc907129aeb433f297022953f5357941e8a2965ab50c94494b2c67e52946bb1635b52746e9a2c669a374d4294d29b7746cf613c55cbe2c4da90a14bb46c36d2142a367b9f86da154a3029f89f2be96b7cbc6dc454149e0ed90d342ade5da2e177174be4e4849524e5d9e4b128d4e1214bd0a4da96a734c90a4eab36ca3339171623c94628d76a7378b14852f24cdb3b94b49e0e12b519a727156bb162a77f8589b690a14ac946969b63d49c58aed5e14e579e4365294da963c93c61b6c8dac5aec1) (k 8 16 0x14b4bccf1b24b58317117535829caba579b2814d46499e6c95e9f0389624cecb2d1f54d608c1325b2db2caa2a6a528d92bce22bd72294792448119e6d177b2a0e6794a2e9c441ccf3693436ae6ba10b652c58d1035727e8b897304bf6da42d93e8b19feaca4f5d6646cb6cc113549db24bd355892f3fecb215169a21651b6c7fa7eb2c852b2b667838e8582b2c5e5ab51766084b4b275184b12568bca4908cf4f8596d934268d2498ea30962949f490a52b95aa341f54d609b20a5b65579aa8ad69b445d356c84a9489b6531aa2a42d6a344fcb9368c34ba0e67d744d4b2a93773fd5949eba3fd27c6982364b159642a2d356a95)) (br 150 (k 8 15 0xaf13e5093157c4457a631b131699b6a30da98a2251aec8db642c4539d4a35d8bbc2b0250e4e25e9087d58a9c9b35caaabc50eca3ae540da32a247d588f26de150a22f2136ca3a2b049fa6aa6a8624251d5b4850b47cfc5867e6d5365e678595246d14636a042e70ad692f4e54d14e92db22f2b1b629cff35ededbb024bd4393af497b6e7fa2e5954d50d2f216092f8dad456d4d97a36888aac84b128d8229b2f33c972425eb051b5aa7456c4ecbd4d50d4636cb922e6d22e811b7493033f4ad828d8bb23d591e488afcdb08745d27699b6a30f26d946c12ca97c6d7aa5) (k 8 16 0x2bd1b28c619ae10a88a9a58d75a69d146bb25e8d86ba160ea68a35d9a72127e9894ace9475b549a6823ed2891ec5de966dcc4a5888bb0a5caa1636d922ea3aca121ceaeab0cc4368fa5ea149f9ecbca8f4d2bac09b2a533e5e4fd5d5349733e7227c9317f4725c4f97ac32726bb3e36192699b4949627d14b25cba574e2b089795f6d9ca749ca434d0a74294538a9aa5af60e41d392f258aea90d345ca7532b5))))))
(br 108
(br 127
(k 8 17 0x9529c9a84294f359894a4489aa16aa4d69abd1125293f5357b2d1494f55b9faa6959b6cd14a4a9312243c92aa59a895968abcc489254e252d170f74750d414f52d56d2f6698b11036e9b1166853622cd96ce4a3a8654d619f9579884bafd2f14e529769522c5f99b1754c4a99b3f1725fb6c4a93e98af69a17e9792a5d62ea98a56d8894c4db2557b4db284a87729d3f2b27e98af4534874fb6eaa57d4d2b71759c4fd4d56e7297d4c4fa5edb27eb89b6b3aa6bd9e8619a65d8a7c9a9455d17b4a5c4bddc8babe5ecfc5b542bbb62b0d342feda5393f42d73319ab544aabe5355f6d8db8b97a4a4d53154948429d7693af65ac1)
(br 147 (k 7 17 0x242c12ca1439092251ea2a0af4a52c4db16652b264a9689514a3b9226b98ebd17ab514a5ecb4c560c5d070cd15bb397e66852d6e5e6dd344ae9b6d1626d8dba694b650a5336b625cafa9cd3b9a873d1a1314dba694d9ca7a24b5b5368f2d8bb543065a62ac216aadb6e0e14b6194a9715b4be9a9ec5dab29) (br 152 (k 8 16 0x97d76228b9b6a55955522eb691146d07529114bd0b42aaacd22e85ad4344855357a538429a36d15ea72e42e4a7b1aea1c4a72e55ecd186579725b4a72e59a9d172a588888af4b93250ba1885db56a25eaf93f118dcd48bcb494a2297aca9ea5a5bd514e45d54d506aea8a5eada873d27a2a54b65162d193dab9872d8b89761c66a9d5710bb1aee36d865ed35652172d95885cbc56e5f47504978dbafa8e52d5b9494766cf4a3cb67e1624f4bacbcbf6197513441cf55566a9c52c8b46c66e65755a4e2236cd2750e1854a324bb1665eb0ccb6d0b14bd4b4a54e4b88d9b4b54fb4ab48b327cdbbaae66ad5) (br 107 (k 6 16 0xc5054d6b58e7ebd1eca52c4c992a869c8c54b583172aa107979625faf58122f6392852af66a46a5a58ca6a72ab6698b1116d16266a94979292f5de22494bd315830b) (br 102 (br 187 (k 7 17 0x163355048bb24a0a3e47d799a935a3a661b68ba3e99ac68f55e7a186b325cce26b4b29b4747d2b4cce251d3d6452b4ccf7110851ee6a9fc2c45d1e2cca58895f2f18697c6c4be230716d255660eab1a66b316a58b6d2e1b49755a0e4d52f445172f57ed5) (br 192 (k 6 14 0x1e4af294975a66b110b32f33f2c7699a8b356d6988963a0ac29cb5451f0aad8b34fdab1b41c2d33588a8683d7427abd2acdb88911a0941585ab251ab55) (br 197 (k 6 13 0xa095ebd09fab68f224a58bb2426b1747cbd0b0e2a0942b18ab45d0b4b84acd52b45cbd5fb5409559b6a8f35439a725f9ef0a1b74bb488ba3cbfadc4488c6c4cd2f28e979b72d4e62307) (k 8 18 0xb12c3351638bd0423e2f2f42cb18c4a3c85c2823cd47b575254e6d22ea9d2bc3d89ea146b5bd1f63a685d1cd3913a579662569a8f2154a58eb611e42a94a69b6972bea3a5eb329aa9a869cda55bd98a527aa6dd58729a52abcabab72d14b9aa864d54392a6696a7b63d494b11e428d3d1d3959e1426b6d4be8ea5a869cda55bcf833dd49ea827929a52abcadcb4c296ba694752ed2add8f2b1128225ab32a5172f4db439350e69ca54db2a4a0af5860fe4baacb0a825497ac324b1725625e6adb2d2adc445fc2ec62d76325a4d53db1c442ce6aadad2a6a729ea84b1d4888ae3350a5c466a50db5614e49a95fb09632527e97a2f3d5573e504a122e88d8f2ad50a6cd53f6a8d5b1c6c0495875d5eaa7472ba68a732f36e22445ab07)))) (k 7 15 0xaea9a36e7a256a1c45410e654c5d0b5e9173250b4ec940af599125494aa5c45435ea373511141d1b2a4c15ecb45362e94a1645d8283a36b512e25e228da0ec50b336c2e90e6de952e45d434fda54291b27a5ecd55547d25c093d36d520ea9717ea721e96d5))))))
(br 106 (k 8 16 0x4f672a8858da65aff27245d2b96cc4a8d6420ea92fcc99a97a68b0a4f4bf8bd14b696d7f86db0eb22a9633fcfa2db394b4a9a2e6db0e8a45c96cae622a4589769728c9ea848b96295946a76b8968d79ec5c5665b2b5288d5b495c946b5024a95268cb572c11171725fcd4bda293d58d2f50d2b2f5359892f2f433e5abaa72a2cd44c525b5947546e69eac64f6a6a1c5dfed305c95258c5e8ea182ccdb2f4e62e84d9ca842f4b32e8839c9e434f1a2553aa90a77fac698ac4549b658a621c92ab99a991254a94e498a5a9cc5c1c495549620e77550cd44b51e1c4c9c0b6e7a2749e84a4eaccbd14bb4a5ab12568b88ec1324b99289ea5a9cc5cc6a72284c94ecd496a6a64972166549b73d26a54a76722ed4e8acd) (k 8 18 0xb99a94b312ec2755e4c5075dd145c9ae579772d27aa2b043fcab30eea4e575529394a8c0a9539162274b1528f7690c0af4db2ac291b6558eeda51d1f1ff3da4972b32db0728e55d47b693d51f6a2c573319a8bd0db3add4bd8e2a4ab6c88e69ca9495052db4b959ad2839412e54398cd6ba4c44f5865e9314e962caa957513a9510b2f4b1a3aa6a1cd65a4b5331b6a394a619fe7318739a2b344d545668bb61883525ae4d56555545305fec5))))
(br 136
(br 110
(br 167
(br 87 (k 8 18 0x20eaeaf49aa922544d6d63b041ef6a1a5477839081192321026bda98bba6e4ba559b167b5a878354e5659d2b54c94aa613ace95b84a99fc95aa7436888d1fcbf97a4ccd5533156626e98a3438aa74308d4397a4ccd58ec31432ceac9555353590a976b6189a98aa8b0eee4dd071632ee435312b9b10790aa3777096251a7c0fed6a9931bb93e4d74ebf86e1399a936a895eae4aece142449324799a689725eb849aaca711fc8d2ee5cd450e071234e6499376b19a5998660d5c61a3d2e0a350933352349b63b6c4f99a6d846936db2958f5f) (br 99 (k 7 17 0x45ca3a2eb909b23496b149693b355cb6c15e2e3d8b193296cd44dae5b6cd26e8ba4295a522ca5292aa697a60cb44aaaab294b292ab214c5972ca52ae3894d89e99b2d45caac852b4c6866153d5d555596a213a69194a512134a6c8d2c6a8dc43893246a5452a2433a0e3d8c6448ec438c66f19a6c94a5c9546caa296af66ac3) (k 8 15 0x4f90a97355553e2648f32647a7d660f2428ce9f5e88f5284ca5d62c309a9368f1fcff26a85b3ac3ac5866289541c6f23d4a5c95721c4d62e43a3c6713531586315629759b34709fe8391ea322e59aa6668cd2948bb852e2a72112b2b2371710ad135425a4eded5350e2e8f6192d0b196aa22993a6adaca3a422762f431714d9c28f0335ae8ea34f890a92c3344bd1fc8f0b5c85869f57c8b83aec5189b136b111aad2e42658685a2e7f9aa6dacc6da42599a2a3117619c2bb4b8db51cd183841c9e218ce5096213d7ac312eab8ce8bacc3862e59aec90a8d1ec1)))
(br 102
(br 99 (k 7 15 0x3d8d2b90d2a11653893692a162b49552539365319ab0c6c94248a344d94e3c95e255254d58699132488579c4551b28d1b24ccd4b892a9b42d86a513526d86a9abe54ca6aa7638b8599ec571a59e8584aa6c634d50bca89b42f162a73d5a5655855d133b1d35214e70222f3557c9b42eee5948d26d0b2e33598b244d49126d5a28c9b5c82366a42a849926d5edb) (br 109 (k 7 12 0x598a343986ff1625683cd5c67599494e49951a5c4d92ead95f4d566508c12b54613651d7d3558a3c568b94d94262862a44a15989b26562284994d4b13152ecf0a1234358a246a649baaeb92c66a33c994d8992aea6a7223e93355655d1359ca9aaccb447937257088d6dd9761d672a646a1ebeaf) (k 8 20 0x2b4b133ce116256926294c10992951e43ab58614a58b3c8769850a3cb129576304a5136508c146d4e4b94a58aec53b4ccf3bc5c26579324b68c4d99a8c95a4d9ae867cae9a1932b7f8cfac93533e5a4bc62b172b26b812bf599c92f47c266d22c8f264cac4bcff9ace55d565c225aa723c9726c47d2b57539565c2af2eea61c2af324c5304bba48cf21c9726c9d2844d586679c264a9cc13146c9826494abb8b8c3525594e49cb2414e69164c99a98ae190a54a4a7242ca4a726ccd4c56197228c8d94697182a709baf9634b66a8f588850fea52549c8753ca92910f2c0ae4539362e92256ac59e26a7946c671828d8ceb1a3c46a9d0b216ff64acc2be5e8b8a52644aa6d2d25b432625262eb19333512da1a6b0707f43932af618af2648bb0dfe858439feaf037cd55ec326abb13a52cb5c2d1)))
(br 127 (k 8 16 0x569a236d94b12ccb930c264b15999e5cb4ca58b1aea724bd3d4dd334e5a6911579ca5c384b15e8bd4d5726198a2ba9e962bd27a58c5d356992f2d0b36797226f2b4bda2628b345cd169a74969724ea722f5a664a8c215b651885cad296552a628b35453914b25ea2b7cad17057b853957cea58cc4a5aa23467329aa9291a670ce5812575109795a628bd36ca0979bb6cbd45ca6a732b2573150e5a0ad6d96235946971496d8d697a156f92b0423c9f5298245d620ce9f5e8c53047722c4ae964bc3bcace612a7126ebabd0719a8fe4db455e0c94a97aaf91a58cad1717a5ccd54e098a1cb1aea6abd13ed10c54fc5da6d9) (br 112 (br 96 (k 7 15 0x17681538ef21061a5e85c854e95121538c0a9d2b170931ed4b4bc58eaa92c854d29a955389556946bd146db0bd619b707125275864862e3b8ad4a9460be99a8c9d30db6971255e849947371dc6126e94a66974e52d6d897378bd2665e1744492e47b6c4e642b29b695a5586af) (k 8 18 0x4b4915449c8795c55945d353465b2f52ca891627cd14792e2f461244c9538d146c8b56c845e98a4bd336d8952149126a929b49f29a9ba6aa495594af4348da4fb3c11ec327d7abb12f4292e5dae40794a9728523cadaaaea2e66ad10852e491aaa9a38a6ac590848ab5214d4a50c3428c236a429ab44a8ae4bb26ac59c9591295eb0c43a429f242cf186689225c97a9991edb0ee4f9b72f96abc568450c444a7db6909351d4da3b847ce4792252a5253926b214b5a24d555215722158a2564095d4b5a2546ef2f097b0eaa9a98b215da7414b97c84932b32d27d5f5e98a4bd2b14761d5f4acee2ba6e4b890a5b6b4383bddd3739a7d76a303c90e9f23d215d99e484a33455e2bd714bc6129251a447913e4795e309175dc857ad3)) (br 152 (k 7 14 0x52d554f46dd246dae463b246794a5c962618649869b5d95d5558e594d5a18aea9268acab1172d569ce4958d331e2e6dcb46a9b62ea7229295c2d43618db5245ed548b98e5e9b725192854d8db5c83fb6cc357b04328c342c9794361a16bdae98e30d0b95892acb431fcd38bb645c99230cbd2bb2f1874b1434f54b3494750d4b97ac5b335) (br 97 (k 8 16 0xa1c856926a85a872d123512aa4dc4fcd6ce4ad534a4a9cd442cde424d55150e7a132975896b3150b4d543a5b64388fe1856caa296e0439a5b935754b9a88519d076294b59d3da1abc4dd4b51ea24f54ba18b7cad4352d4785b0445d294e68ea592f4dcd55952d15347e6e31e8f25256979ab3da89514e49ca6e908c792abd0752686162d913294b26c0adea5b0617592a222ec542c8ba97356c86ccd4c55789ed450b6089ea5f5118e23d830bacddc5d5554d642a8969968a6a6b6715d5be8f3d0e66290a4babab7c849ad2db252529252d114b3891ed91b299578b29ab3d5d4db484a3d2d824b5212441c49b5e9665c94ad92ea5d565356a226e9b96aec9ca7a5d69a42e5ac12eac2aca486864855d46abeb36d) (k 6 10 0x9ca42cf22e90a9c244979284bc852daa8bd33d0aaf0db90aa29c8cf48b1cbb136599a6495555782064a7158a16d910b1fdb6c1)))))))
(br 106
(br 102 (br 146 (k 8 15 0x43956a9294549fc4793ad342c7fd7cbb31e3b96638569a99073fcd72fef62a4b9b8af4708a5a66589569733c2c94e4ab04b95497a1b53357d0b34d672b2e25e9fe709692c48d2e4c91e4e1b19074cc95364b13253a69cd45e8bd9c29a9a62bc58a92e4c3b6458e86a9a8239da545368d3384ae1465d9568f1a660a9cd7afc5c5588b956a91fc275673528cc34788b90e9baccc37f8a36b846acca32ac45c9554b0cb13052edb) (k 8 15 0x33cea8389a6c962b91694dd666d8cf13a9741d52649c25a5855dca56c849b3c975dd070325dde459a0eb1096a5d66d95ccd459a16a38b92a62e6d88d962b3274db2ca5b4ad4e962a90c9b689a46d5ad92e66b31056aca58aa57932459b666a3e859cd5720d35497240cd6622d33541c7d0a942e5b312e5b7611526489aaa539325668b9b626a8b8e2a94e6621914e71b6d5c8b2aa4c936d312e6c3451926ca724bd394b469cacd9598a5284af8974794b2b54856942a920e98b24d919240999605522cca56ca566a1824ab249aabea1b64a1ce4a98b839a8469d6450e62839669ab641cd42a95e8d72ac9ae0454af6276be9aa3db73d)) (br 105 (k 8 16 0x11292a1d5741c679435fc5c182a79ea5b2b27acba82bba86aba5a4f4a3304cf2fe2e2a4bf9a8bf2cc6d3048baa535a292baca949a97645d350438e72f42d668b94745167595390b41cfe13545e8b2f2c45e967596791749535514bd5fae44be625684bd4f1728d7226292a87174ad7e2a58256c5197f31305075eb8496a62998aacbd3d505434dd394cc13f3751d672da9859d4ece1633750ccf2d2bb93759cbd334f4a2cc45a553259a8a3166872ec9e9629f33cb5ace31686a9afe2eff) (br 108 (k 8 16 0x20f2d49496d744d5a126a7f12d4b93ac52a56629725b498223f5336e0e4b55d0fe85a87252873dacb0c949568b85ccaeb2a515336d2baa862952b325b073067a2b66d9625f98283cb572177b68d2c2b14892ea4b4bd59ae66a3149aae54b4f286afa1657d434b50b95854abea1cf52d8b861972a957d0b6d8bd46ca90e29d494aeac68d97dbaae4ae93a569629ea966b312d22fc9d2d2a0dd66214ea54bd5b1529aabea1cc67a2f5352163fa6b31aa8c5216a1cc4c196bfcae8bf9285eb05314b6564962e18b6929497aea5fcc66ae1) (br 96 (k 8 17 0x22eb92b2d13846dab25f90a58cc46287fb155150d313865a3e854a3697d44a8ce531be9313853a254d15ed54a894794a72988952cc6daa4bd29e52a625cb465b6d13168896aa28d2a531aa8b6cb4a5629c3651862e5b65e8c3294b93fda22d2978bd94a73556162e1b65fa531761663451865a49d2b261cb6561ae58d4d7a1fe6ba8c7925462ac462afe2e25cd72a4c32e54b6dc945e88ba84a32a4549465fb6cbd345ae35c20cb3255074b8fe6794e33ca7c4aa454d446da570b50d8625ca31ae61cacaf98aa1c5d4b3d) (k 8 14 0x45d352752b054bfd4f565122f5221a262a25ae1525e8bd68a2444b15c3691ae7f892afd754bd3d8b945494ff5ed6c9ca5a225295e8ad25e9e963175488daa42a68aaea752d68854cf5695d44f55270a872d9584ea36a99acc49686491270d14b92629e98b391632d8b8914a84bcb14f47f8bb5c62a7d524e43b93eb4aa52d95a946b852972bacc4a5d14d79a89f25ad725a54b0c9d68c1c0f24593aa915262cb5fe1fea99888ba5eaca627fcb456d0796a72792a572b3)))))
(br 104
(br 102 (br 150 (k 7 15 0xa94d44091ac54b931304b96b91e2ad5edb13a4291e11a42a5caf23d663d9434d5951537127254a8aacaae0e2a5820f28551662c31ae083db5314e98b39564a911ed961a9428e6956d0b35d2f4390baca624d55b3162e166c555ac46cab25caf44e4250e4c54b94a0e44d18662e1) (br 158 (br 152 (k 5 8 0x186858d76da0c468a23c8c4cd54f59475a097d5b) (k 8 20 0x9d5d4af2344d862a8a991ed5257b0c6291aff2c4ac8d3c28c3614a22a4593651a1646926542a509728a823c8d930ca52f4abb696dda8549b29cdb7465b47625cc7268589b6971b65eabcc79b8c32f4ab2969225c469a68f31da323697cdf964d475314a529297ac4abde829599b6b72a92dad928b590a5549b3b50715496d6ce8d390ab4b8fe5798e3b12e63934549b2aca7337d78b6aa433a2f49d0823479a497c4d15e7f8f663cdf0ab3057b6d0b2c4bd90a729993997a375b095a66971524da3caf6d94a50d0b2bd861a68f2bd7ac1)) (br 174 (k 5 9 0x1311a72146c70acb2f1bd684355994a4ac57a94d347ed22bd7534e0e1536d5e497ae66335) (k 8 18 0x4bc97e8447e925c521b0b229d2629c9c38d0b8d3ce1615495a66e99a7297b14c8a668ba8e8f83845f20c95b1da575bca924870a8d850a1c8d10e8bb0cbd1a697ac44b91eab5989d5d49ca86a7e14548a2a1d848fd254a5152f2bd2134e0e52d7930a1c36963545568a3a87695158d2c4fb3728bb5282b087dbaa8ab912f6d68e616f34998cd418ac6c5e6e8da6641e5e988c39c82aed32b615474cc50d79b4c851b1632bd0e469865e956b30d35de2e4e5475d65e8da6685a9485a8e5292f5c58651d575597570a8b310386d2a5a8a9cabd752365e4e579234512be4269c1e6b6d2daa486d9c261d256197a824bd5b9c8aca93374e54190a6654e3e56d49989775a4a541ca2cc42854a5b5459896683abca7a6299a3e2daa4c5ce1d69775fca7e156dc1a965b6436314a45d8a4a8fb751fe85b4e6b65)))) (br 98 (k 8 17 0xd959b0cff35c25d434bdfe6bd6c63b3c6191aa54e42048d295aec120e599214f428a74bd13e3a97a8519e34aa66194a5eab4a357859bfcaf41ca5698ab25ea08d2cf1aedb6092163d142cdb260a72524a535c94a42ff29294a42bd36c2b55ec3a2d5434c69ab4bd2368a5153a214a92744119294d164230d4f27672294b36ccd428d622c460b3cdb53dae42d3d5e529256a9d3c53e0e52b644495abb618a527a94976c3252bd36e8b2d12e9a93a9c856d1539051a2439a29559ca755e147392ee5ae1) (k 8 17 0x10aa5c1ccf2ce6aaf044b125ca7b5d57a74167219aa8c9aaec556625992a5284bcdb52eda5c94b9bcc45050e4aa9498a9e1c51747ace6ad90a1295ae6790b2ed5ec115e4c5072cc4e8c294a820aa772ad413cabd219a92f28d211fe3d94a98a433d6989b234d360d1461962699c24c4c320ce11626cae4859c24daf6aa26eea594451945cd0cd338469982bda28a29c27919ea93666a2044d91ec30a9619a69f18240b6c2e59e9897669b84b10896a5295655e4d972518895d982bd428ab4d545061839523d96660b0c6b93e214b3305865caf4e1468619566dc1d5b1ae54b3c5159ec10af839826791226ca35caf52a0aabd1f46797aadae49e90a5ecc4618b25e97246d14e14e8c734c4a946c1162d92524493a5c9b260af54b2d)))
(br 102
(br 112 (br 146 (k 7 15 0x2c2c95244a879527224d52b48429b9952642955d5922a65b656845d5923c8a9968e46d8d21c52b36cf24c95a4a8c90a532d271a611ad1a4cac88953058d648653cacb7908ba9c97b1aea5793141ca53c8ca5353196b6428a5ac5) (k 8 17 0x4bcea4ed24a485ed253aa1242c5117615715e8ad5c5b7315844e932409b62bcc8ac298aa45a6da28952b0a055a2758d5d44eab5613e89d2b5790a95e53b615082771a2f6f2a1a484ce929d364a4de52a5a445d8697b3c4cc1ca562cd48b92f46d1748471a498a98ac2324a11b2b4b142952a685775f6dac2a0e2958b49584525526c9b6a2aeb319ad942a4ad36e62152cc9b2bccc66a4d6c24bd1b56d334c6935d0d995a36142be8a2469b32b62828ed29cab32ba4862cad452573723f354cca2cc5b6286364c59adb495976a1d26423657b4d1b2645525292b28abd2a6624c49aaa4bd508a699edb4aca54c6c23658b2d)) (br 146 (k 8 16 0x172579776156941d4d6184babc9b30d2656d074c84dacd4d12f4dc1d7a194c52b5615282eacd4d5a4bdd6cada9b6555852a0e7926b7514a9d64db418b4d20e992f586af8a91fcc58b88ba3ca59328ba5d4d41d5b6d94d2955b8580dd34a52cd5b30aa195ea6ab65d55d8c2c4ab2f566a6855c2c7f26d434b9212c4db1fd5f838951956152d642b25cd0d7a99a9a52d332975d615b62a54d2c7438b8bd29769694c92c6cc95ead2e66b31) (k 8 16 0x28375594b6ab442c6d98658d96632d294858ff96aba950adb2aea52d84968db41cad4a8bb42ae48b8976d9322428bd34db2a58636d664b60e52b144dd662958a08ab312e36d66c53889711a42932c5295854a92d2cc975c86b89b3729ca5aba0d68d094a92179a1cd7bb4afa64acb6d0af9b8e24194ead1415e9626dae663351b654864e05594e52d2bea1a6a4108dc087bb894fa1abe9c96436d4357d3654e442347b25e9a1fd67794a857d2a59286415e4ca0792ed363f952a1abe95214afdd42556619295a6cd4e210a71038e9d655386188d0f79a64afa128aa71596db35296620db4d952afa8695286853e8549664c9812be0e5db0ca536d8b3d)))
(br 100 (k 7 12 0x4843894650a42bb1525152156845953214ad1714e6baf5823054a304a55dc9427e9a5fa4a5149952b14979b65f8a5b692a255310a95292aff9e8d71c2a79366ba24b32942ee0e529ae5f9ff3d62842952bba944a94ac141ca691260a0e6289acbd4d52d4ae10a5952a5b19c2c31ae5754b36d7a4e94b52cc64ad9) (br 98 (k 8 16 0x2725ca743fece97cb41164aa149d5c935bcad2534a695b351cd4b949699cc84a6a434924abb92d6794b2b242b4a6a9694b8394abd25aa4a8a13f2128cbfa684b5132152496c5eb609928d3f211dc8b24a7faef174b94517f2d52aec4692f4cd1f4a5b64a8b94a5499288d2b57d9585c94a8d2b49d8b85cb6d2b172b48bb94c865ac115a4e8d25a4d72d2e1614b94b84e95a36d542f4ad148db35ca3690d28da6825ec6c32bd66225612b54a1c46d9c2971b75b17e6d86dd3c6dde4e34d29e56acca5186639b70705dc85177092a6d94ac196858d854b955252aad3d66155b1d4cb192edb8394ac317ad72ae10a4b99d5750e9a4a53350d2fad94aff9e8bd14d12e57acc6dda4a526ea3c1ec6c30ad2f535aa93545efa96b864ad9) (br 94 (br 108 (br 146 (k 7 14 0x25e55a6d4315ed320e52aa4838c1859365494d1229b50ca9acb0c52a0e304a541f2222ec129507bd92d28296d355b41cba39b5caa8cabea5a3d8af1b651243554b69a1e52d5294b4bc5da9657c851714b57b6d824cd4b2bb2f484db83b8456e968fa6614e6bcbd5917542d2997ab74b5551f4cc6da9628a5b4dae8abcbd75302aab62aeaea5e50b51e5f4b9a85895343534a3a833525ed326ea3b862f31) (k 8 16 0x38455194a52dab1ab2529867fa54aa9a916585529661c2952cca544cd4baaaa52952302a5d54514b442a94b39aae44d976aa94a1b73729c8316d4dcb11747a17e58a15a33285d2fca21445ddc83ddd51a15a851948d3c9c49797e4bcbf53a244bc71ae90a548a925ead21696b99acc43c8c320eadb5cff14f31aa87fa62a7d54ca34d51216ea1414c4ba32b4c9b2a417c65699e54a14f312ce6a29427d86528e62ad5f4bc736ba6c632f22ca34ff4a87fa54214551957d98cd4e33d)) (k 7 15 0xb49524845d21cbf44d54a6ae4a117e6dcc4575a6619b6a4a2e2a2d330d2229a83abe422e65a28a95a5a90b4d4611290b4c28cbf699866da96c0ca5515492f1e52135cc35d883aaca528d4b2a4bb296a4976548894a4bb2a66e83abc4a95e772424a52a5192b48545674653c8a22a35996a9c1e449ac95294a92d760c942be425365a524b934d3a0f64fb4d4614a83a62d336cc35485e66252cbd2128d7735)) (k 8 17 0x2fc1af2d5fab449496b6cd734c225b669ae45ad2f4cdb625a97a87212464acf0cf90952529311b6cf2965b2b2a21b6cf2965b3556abca2a5a484a956986bb097a42af6793123d865da7431d174d58630caf34cbb2e5ae1631798857b0cbb559c21772145ca92cc3a97259b6cc71b6709145f9726399420eb96d9626b9fe9518e59a9418ed72cd62578b19884fae4bf6d92d2fc4f9565fb6d2b45c54a2ed734cbb70c946d9ff3d1b626252d5498df4d32edc22e4bb2c7691674869eb1d34b396cd55ad918e9891655a2e2c4ab294589b7254f55a25b2b45c485295c8a92b32b28721aa861d572a5b4a9486ca36e625292d4cca1aaac6aa296cac96d4c96c5c9792e565514b66e5b559a1c864a36d5154c495b72d25a9cc869a5b5311298b88990c968aad10298a75c2c1))))))))
(br 110
(br 133 (k 6 11 0x33c2f4a723e4a25d464b51f24d5ab514d56a5e51b348ba4e25f455d56d5345499b2d538de192a73f88124c4ab0cdb28d2ec1) (br 139 (k 7 13 0xb93a98a47a52b52745390aa90cd49a5a5eab45259f1b13754d3f92925a48c325c71ab827d3f92af549a1a7217a96a6a8f8d89acb4bd56aec2f55ad30bd4b5864b576095a4b128130c40a1493af49312656eaf452c661cb54e1b7491b67724c49d1461a3694cb52ec1) (br 154 (k 7 17 0xbb21ca749c5797a49d1e49cf7250cf36d2556b2e496a35709f569b667aa73915a12e4fab6a667d0c55ea23d8ee5665a5cd8f1ec77bccbc47d866894e67aae12ac321ccf24c6d1dc39a9656a7c8b57830a4eaf22cdb5e8cf2f4c95487b33d2f698a98da3b96267952af47d9b070af2f58697c6c6d857cbd0e3d92d4f8af4984f9b65ecbc93bca52a3) (k 8 14 0x554b529e938a9abe6e36d459f8c3344db4bc1ca934cbb28c619b6c114654cdbb99458fce45d90ec190767c6c6084793e8d8e2bb14e5d9b6c13b8a713e53aec53b3453b050a06f60a9cdb14e5ab0c5383ca9cde31aecd311e8d9a687146479a65a9929f5e8a6a1c751a2368ee5492c5714656a7c56b3c2a68a61a4aa68ae67974234ee2ed3e106852ba732ed275e8851ccbb12acd49f1e6f15b19d51ab839d6d299ba4edb5785a914c50b416d02752f45d149aaaea629bcdb252a8ae6add64ad8acdbd5ba4aa38b29a2e89bdacde6dd165b2f))))
(br 102
(br 154
(br 143 (k 5 13 0x950b1aab3f53531558af619b62ac8567c946795e2bcdb9f9a70715753ed7392ae34a8b1b) (br 188 (k 6 14 0x4e52558d1b13f6157741eaad2afa4e499b48995a88dcfd6933e82af2e62a73f34e4a33e7245d738da4c4bcaab72a0c967e8da62d924abd) (br 198 (k 5 9 0x5f48926569324b2a4c4e6aabead2a0abc53eca98b64bd) (br 203 (k 5 9 0x2f63b9b6af24a62e6467c6c92a37634b44fe4a8da0e4c6d29ca9f65) (br 208 (k 6 11 0x12a596a489644d4b2238db4c8adac52d2d12cb312b23493faab522d4512a68bcfd1b6ca72e69bd5c55ddc91bd2b2325) (br 213 (k 6 10 0x24ab698b4d14e57cc446eaec0a5acf2362d55f07064cfe4a8d871346723260eb48c8b17575554598a9f65) (br 218 (k 5 12 0x56512226ca149a298d544e4d9aa94591165aaa6ea1b0ab6a6369324b69a32d) (k 7 20 0x1735b52d56a74be93ad117adcae73149457a5ac5125a6a62d926234c2daaab0a28e65b9505b25497164cfd3192a365660e4c6d255493c9673650d9596da688579b2ad6c54d9884fecac9165ccad54192f244e97ab9b025898a262af58d1b6ca5a2735511266571388c92a723252aeaaa8b3153ecbbf))))))))
(br 166 (k 8 16 0x5556d25b492cab7ab6aba4f252aaa4ce47f96ab4ab2648a4ab7571128711e9fc1c56d83b3c9d314089fa36d916c409a52d3187fd24d91feb55a4c936895ab6a1c958535238db45952a44d24265027fb15313b9593256d2cb494c57a55d5b41d276dcbc15a97a54a3aa939628d95664a265395a4da25451c94ee9896d28a96c95316d97b0b155526ae4b955cba4e635653148f91f34d25a95a53911262a92d93252a15662a54c649451d24da314aa98a953b8c49926cc95455557b41) (br 150 (k 6 11 0x494d13143048592c5cad22e55a8c5664a49569a4b06ff42c9fa82a2b0ab698a688b3aae60d6e932f25ea0d0c4dcc52b7498ba5f1b) (br 170 (k 7 15 0x19e98cbcad92fa498a68a633925f4341c4e549b2937bb96b17a6c95e6f174225026c9653656b4ae8457b6e5e264a9b88a2abcd34aca49265ec5eb25149fc5ea60c346b046195acf15a6cd6c499176dcfcbda0897d6d930afa0a6f77256cf2f2a4a723ecfcbd7f898d8c6792ebba62af34e1725) (br 174 (k 5 11 0x2b450e36b19a7251a6a2ad32f1394dd4392a5eb4d655324a51a5eb4bfc58cd392c2d41) (br 178 (k 7 13 0x264492a4c90dbbcb129cb14d126e9c9070e4d29bcdb6e4b53265e25ec125ccf56dff4915a2d5b53265e85cc495a929f9490ff9f9a6b51539fa969b8a3b91779fa92a5b265ec889caa6a4ad49fa929bee49ba4f918b8ff117498d9ac9fe64a544fd62518ad2255edb1123051b2b4caa91b2bda094156d2f182b1d2d534c61725) (br 182 (k 5 8 0x296a1de46cd046cab285cc4c54e42df575262e4e6164e4bd16ac4b5b493265e47cbd3268345) (br 190 (k 4 10 0x236c6ade68a7256c5d4142d31) (k 8 20 0x2bc62444b22a92b6d9a0836d5e24d525be3e5e91b4fdb341bc8bba8b5756ee250d4b5148da5c17a8d4494158b042355e49a3ecf41eb22b3413267325022f5bb5b2aabab2a9e94b5324ca63492a3f954a96b5644971a28ac6e975a5bd45c4992b4cbd125dd8d4bd536284ff4adcb2264c959532a95315fe35acade51f6356fa0d246d9fe97a0ec8b44d2b1ab8a7211736d7ba4a97a56e451326b28592fa29455acc45265e525818ba1634682272acae31728a98a869cae30b0afacab616b796356fa4cbc4496fa48db11b32aa4952b6f2c693f6cd064b85)))))))))
(br 98
(br 150 (k 6 12 0x45c9d2ec5cc94adaaa9291b9496a4fdb2ad1764fd5ea30bf1b2b48f294a5db625cbf2bd025bd1622c7a2e52942897a2e8122d76c1) (k 8 16 0x264ad41d1f19ec1a724fcbf97aa6859074bd39272ada09feaf1febb08b172db468ff4e8db1653956b045c9179c91f20eaf22ebb11f5cb32c48924c9936d46860a0f6d3e91715f2f3fc5d95f4156971595533fd2f41c4992f57a0ecfae885244bb28d075ec9444a7236d724bd4130438ca5392e6da304db3ff22648d928cc12ec62549408d92f5b64fca3514bb64cbc4b946214d92b55e5ad830b292c49325d8996256a64bfe4b4d1724b97e7f8ad1f49d2735d1deca324b9546ae29b071e4c94e51b2649d192ad8f8b94e42536d55d41ae955a69694e4b94e9792e5295ec1c2754d67a5f1b035c1d4d22539979fea30bd5554144ab55e29b252b4ab97aa32657627f2550d2f46c996142d55a8d93264d35b335))
(br 146
(br 94 (br 131 (k 5 11 0xadad640a966489faccbc559465ab6ca5ab6b79595165f531a74d0c347d52649466d9a735) (br 96 (k 7 19 0x939764d896499523d986504b153c5cab36c34cbb8bd4d4d037a9cdb32862327072f10a54a96938a93254f0b10a15b174bd2b5da4e1bcb153bfc162793250a36c93a589322cd39395254d4d4bcff5db5c2b2ff42d2f93879429594bd412b5523fcc350576af) (k 8 19 0x56a5aa08fad928cb91436ca82236b5a692251952699ec24f4d6c922699522b55b2151b5785690a8dabc912eca9bba245a9b22bd0a218da364db324d344869a24a6144812143510c649a6892e83c912d92d4d33386d0dab526853b64a91926c8dabb34cfa5c84595e3ca5ad92ec6c8d2b536cd3388850b542a4e8b2a4d33d8d31726d21469aa47fabcbb5686c97669c5d4d8d8d32fcc92ed47310ff214b14d55255d735da96a48a5b64c4aa4bab2549b286d225315cd555277e152a4d976a26ad92bc56aeca30c46b95f1bd59656054d52c6ccd74252cc4d972e45d530de45db72f3fc4b29652edb35bc85dc5d530c4a14b16bcbc56bfc97d2eb615c774de3f3f))) (br 74 (k 7 16 0x12f0a99a76547e7e67a0f3514b25d354fd076f438e76ca30962a89f48ba5e8d1b230d2e16226a6a85594712359e83d74a28a8d665e2a69789ad92c4c924f519a9657fd345954d24d79128c924c9a3098d534912f6b9a4d825ed071b45d6989f5652f19e5f92760bfc5cab34d19e5f90e4fa5d5e2a4c9304d342e3e097559a64d95e4f926b907b49afca6b250711749b05b2ad) (br 70 (k 6 15 0xa947cb11b63491f4c8f2a2902712a2bcae4126a92049f6796a588a8ad57210b57aa586519922e4c918c8b10a96aa582698c125d76ad) (br 66 (k 7 14 0x6a4263356c9c4a48da2c8d2102d91a4e264d346a5399aa9ab906d45ca95c9746c8f2544a8cd4ff4bd4d5cd742a4c9536ca8f8c236c431dc5d5352f6c9627d292549732d06d22497102c6b04bb8ba9a304c97f893b05314ae1636c8b36497216979b28fb04a32ed563245d98264a0457912304893652e51b6c862a469224b996922ad) (k 8 17 0x304bca64263356ca724e545174f2711353fc9f4c9224086c8b2589c5a91a54936d3440872389b21d4d929b1f524dab90f241db25cd7430d1e5c94660cb4b29369aa9a859fe2a49f69835d77aba9a7fe0c7f46d73608c121c810c140ad491135506725c9126d2ca1829336e824d89b7f83297491978511966aa90936097643a2c679a69f578a6ae46091b4d96244d64c4b52acaa65a13f5313f2f10e378ba6493f0b27e5d8c94fc5c5c97e5d992a9051579628392e5a9922bd82db6c85db0cdb33c679566d917411926d8a92ee6b53534abac64f941a9c2e3ead23e5d8d20fec14986dafcb11b654b24c12edb22c5515b54d0c9a8b02326ca58a4c549732d12e4d93e27e5e5dda310cb18bb64a896285c7d6a7d)))))
(br 94 (k 7 15 0x14550c56912a6cbc4c4d12e4a4a25698ba52a6a5f1b089aa85490b55d4945c891750d4d42e62159aaa2692c10a8d2d4d9892a554a5cc53f262b6d355a0afb5a9731535460c356cc42ed5b3f534a3a18a99561a2794c4ad505272a4b5619aeaf09b2be5ed3838b49523e95b31254b9262b3a87173445355159662b3cbe3735) (k 8 15 0x6caae8faa2ad0c93655a36551d49042bd5b9120ea6aba590b6abd7347cd956de4429b27115a7d15e41c755651b2763e46d2f6c857c1d3928d1b4de5220eaf09d83a731f11b4be7ed9bc89fa9aad50d2f28eaab91b2ac8579b28fcdc7120ca756875274af3646cde51f5c86dc7d653ecc427285b293a274ad57a3ed1068c5ccf535358d93f534cf9786c97242cc425d73550975cd258213f4d6b24d702a2cbcb1b02225024f95b6dd349ad0c4fc428dea8a835b9792f4d6364bd7d2e5414d6876d286d1216a1a36564a7a8b1b8bcc55b2d))))))))))
  · exact (br 102
(br 109
(br 100 (br 131 (k 8 18 0x2e45ca8ca52a42baac8f8fe4aaec17c6f47d460f75f20d36c74fc435315a93a4a9426095257d4f23a88a2e549fd4629ea34382fa8d8ed70834c952528835084d47f868e250a0d4620ca94398ecf24aaa9428aaa298a5a4287b19c50a64859a931194a12569a0ce4c90b35a39474fc96cd55f5444dd0ca1a3e9f9fca9948952e5258e8b6ac2b94953125b1388a7c4c47d1a50d2852d4189689e469523f92d4ecdfaf2d87f16c671749955943cd8a1437221956d0adda66aa69f5612850dbe90d46f0e1f56128495496e64fc55ced47474a1c5e3226a8ba533154451464652550d0de5453255a86aa13e58ced6527f59276b2d349fade86a435351d1d44696a7) (k 7 13 0x13f27c8ca1a50b3c418de6393ed70de26343535ae53c8bcfd4e2553e21aa767a8c67a14297314351922f439aa2a4c49f0fa4a9431ba6a6435cc7a7abe29eafcd51d4ee4e28d2715f9aa3ad79f89fca51d8f8338ee43b3cd742c9444dae53d5f63896c954328296a4b31938a6a5a8acc62f1124a8ca1a509522528bc7c4f1433f53d462ac2948b49a84d723286942a367976c1)) (br 140 (k 8 18 0x9f15e6793e63d346392553a2a9905fe9aacc1d3e2d4c5a3ac4163074286847183a84d1c485460f3b4ceea15707b5907b09512841b4318391eb13469a13b67a7e478a5579ae4f1af831ed8218f1f4fd076581bcab5799f2723c9f35cc72769fc1e4b1d0cb8ed042631b304cb8f96729e7e92c2c0b5a5b3e3657e866394352d1b4ec558a9a3aab67d1c28eab52f3e9f0ab31d9e19c4f31d3e4ed4b3fdfc1154389e8d6089f31d6218eb1a6d7e0e5e47f29c5a8fe71534508c14954d4194dafb5ca6af250abc8da4acf9fcd49aa828ea7e9894a3125094b3526a9eac4c38deb98a755c760e26b0729d414c852942b10b6af8debb2ac176b183ad483a8253a669a11aa323c9326c6f08d5dc1ca68b63791649b3cab608a731d9717) (br 90 (k 8 17 0x1296b9333f0a1ca5af5727e52a1b471aea3a3b1f13f4fa8e4fd438e91d9dc1c3457555c924c49515ed12869a2353bb091d4d54d2e8d14286793e57c6d322049921435e6b213464a27e9dd3453542b894351e4298ca49089950cd51d3460f55262689422ae8fc9696495174c93547d1d099909022054268d560f691424a6c268847e5242a16d746d4741e975f1ae52a3e26c8d4d59d12b4d29a355846897468a14589364754e639c60e1473b92cb423b1b55eeab0851a24a12569a2e4ba35cc728cbb20ce213e419771b4cd040ff1d5391f57906cb) (k 8 19 0x2a4b930427ed78da8665867b5e228e91b4445db04ab3511d67a7e609145191e659826518295182a508b8fe67a8cc729caf469761529ac1d4d09251b0493c452530aaa91132d8a2ee6aa1238589a25cb5d4712a5295ebb27c5791151d3e505aea1af91f4fd47146508ff07a58a92e4b114667b04a7a3b1149483a3e305076ba8e1fca347c3da3cc15da84b650c51d62a58b6a68958ec1ca7abe5793e8ec4488c944a4a1a4e62c760e6099635d1d88a84ca1ae8eac4813449f1076b93e5da84de0b663c1d2532cf20a71767b50c1c4c64f112768fa172532d072d08ed0cafa9e8ecec51cfe0e0b68699f4fd4690c1e8e578af33c65a9e4e49d534fc83a4f1d51e3e28e5da3b0732d118b8af1764fc7d172228e93ecfa08bbb36af8a8c76770711d83d1c67d6983a8f3f2bc2a2a1c1d478ec7e96ab))))
(br 103
(br 136 (k 8 20 0x95d5d5f1dcb8a3b0712b4f66aaea9ab28d28ed1ca393e95ac2a4a3a0d4a54555a26259cd5154757239ab693b312b585175a3aae8ba9f3d297492629e8a22b499a78d44fa951d5346523b1550d0489a4a53972454bea42229628eb14a518a83cd5424748994ea3a3aa13787f5a493a2a52a6aa13c92718b351fd0b41cb45ed215a4b4a43492d290c4cb4a7aa6cc68e4ec95a7aa0d1d4d496ae34f6955d2193898a7a8ea5b4749e0e28f31157134f489a7e2ed328217760e574b474d74b55fa795f42c695352d26aa694b410c659c764e5fd71282d78bafc53e6a8e9518a8958b335e9f3553515b692d454275299a8ca8adb5424d49aae62649c49d2b51d4fa08b2d1cabceed251d0753e97352ca52cb44d682a595269adb1598965b0859ced294acafccd31267734b4af93b83d2e4ac9) (br 139 (k 8 16 0x69d1c5097ead32464c5434e8e464bf6ba3a4c51f11719649412e2a0d541a67b42eaa44d5ba0a5b3124e54ada9ad24476d24c4a1306aa55515296833d47d5b4d0ad27d42558a3cf53127d136983ad549f476320be38cc44fc4d1915663ae592df152409422c4a111a5ab156d2d699916ada773516ba789699a269daae5a0ab5ce6acd94aa996347276aea3ea9c7412d5652a7cd78c854a32ab1733b13b538fe4fd6d9229e8faa6a3aac8b14f51d1355a9da7071555a8a0cf73656d6d27a5cd55491bf0e16a28ca756a3b41b994f216ad16467d3b4fe62a7a7d1d5f935454712e59255d2753c8ea8e53eab3d5cda64d4c928ea7b4e0f1b) (br 133 (k 7 15 0xc545452cd74667a8ad5c2fab58a752a6aad9e851c9d1f98a334d155ada765345fae65aa9669cf69eab93d55e7eaf85faaf3f57e325fcb98fc6c0ad4f9674b9aa562aa9ed2c9aa7a95a9c9eabe95b5c87a7a5a2775553d4d192aaa9b3161caadcd5f4f4a6a7b2d938d352ca59a73d1932d8fc9447d4f4384d57241aaca321c77ab93d4ac95d5d77146abcfd4eb3864d7d1b47d8edf) (br 154 (k 8 18 0x28e63abf2b4fc1a67ba3aa627d53af8d34b555a7b5625947524d64594728fbb55b164f5734b555a588cec4aaa33854b677071071a1bdd1d27485a6435924fda15a81796b275fc6c8c91911ac934d6232464afcd3a88bf20f19324d360c94839218da4a41d2514d37e8e41c8b4ee4e9f8df536fa83053d556d839bea6a4aab28e93a369fdcc304b156889c3542494515cd7d9229a8d96b4714eada7a8acfe96236a6a274729a8dc9c33952acc1da64ad1b2629ea973f49d7e2b6afa26aca4e55677075365b29) (br 157 (k 7 15 0x69c953d59d2d15f52ca792cfc46e7a86d1c62952142469535f64aa307029e1a5cb260e8dc9c2326295d96a85811c57125ab119351838853154f0db07535822ac8caeed3325be2935550493a8f3d41e3658464ac469a3264b064b1d) (k 8 16 0x49c93a373d4ad332bea6a662b6b5c954d46e7e46e4ebf15199a368f8286634d5457393a56af80f6d792a1b5f49e7ec904953dafb5eae4945a9573d4ae3e0c92d64a8da9ad759ca79fd2c8faa646c9f9ea5647e96d324e47e9a56d6b4ce0f2d127127afaad5b2b74f54ca4d2d1b9e8d0c954b2bea5c6cdf1be8dcf65641cc1296bdc7d2b96895a96559925ac94df16b1b9f864a32a5c954d99c74b0893c86aa34dad988469624faa631642d320e8dad67a295272d4c5868314f6459562c49fadc1d4d96834cc9466c2c11615d6569fb7c34c6d57e968c91928d49665219695b94c1c25662a925cd55274f5a6435924f6971b8ed1c8692755d1f2be939a73d436aa2a52d4354a0c956d352d4356a8a81d4df2e6aa8a96b6129249d519ea1b1b292add363b41))))))
(br 100
(br 139
(br 140 (k 6 12 0x83a3a4955c53875294958396b4d14a5d26a234b52560e71087838afc1d3e5fa14a6a6a9914d55d7e839aec12ea1324ecc50729b3f3066a42c9faa90717cc196a3adf) (br 152 (k 7 16 0xbea83852fabaeb4a930abed445491a859a77127e29f115ad1b55caba378b09fa8aaf072793755cadd07764ecd45466eb496b18fb1d0d3f41c62d5bb4d5e6aa0db413d439bad20eaad26575a093a506db5d30a54d5a216ad9a8fa5cd54294539a6b6cd4b59b8b5276820eb8d4a4a1aad3445622609be4556d34e0f2d) (br 92 (k 5 12 0x15115f5b66ea78afdb4b6da68689cd54120e59d742c53b83cb483a871d09ba3699282ad8a96755) (k 8 20 0x1257530460e4579252a893a37c993062a644c1183295e5512752a2864fa0e95adada50d1f1d8c141c995389d54626a12f218e5fd0ca7a7e27c6c8fc1c2aef639b7d425a8d4306524e90737c993062a12591485410d490a0f1b32290b7c8aa643ab052a4110237d07484c12089910b1b37cc1509342655140a425d490d345d21483a644c90b1b15654b7d4223f1d1a582591415c69a2e8958d895485be11aa7b2239a55824284ad0d0737e3a6518213a50c8571a6a8230571969f45894238850cd5515067e50d4d53d1f59841163911c5518394341eba9697113e40ae285ca52d27f5147e2a353072cca1a3e89d041063aa08d2c122b715442ce42184312a521a891d609648aa2683ae2909839109f8391542e6eb69371d95127626a1aa88ad455d14d4fe6ebe94d4fd0756ed3354b4a89375086266a96aa66960d56f2ad))))
(br 133 (k 8 17 0x5dbb935a7a8c6d0752669eafb5c49561a78cea189b2cdae7f2867729e9d9292644462b5f6b8ce3ba7c518da3f827d3c4ca7daea70ad46e2a4a56660d5c53e6a96abf4713767d69a1a373f23a4dd619f8529672524b1b5f82ce4abf3b92555cfe24a96cc5af2723630496cc5af1f2825989b13ea35855746d111d41ed153767328d3e5fa648aa328d931586226d125aaaba4465b5f9b85297e59c951b4c64e2629f57e8e8fb1c2848a94a90ab47daa89aa83154fd72b09354748dc544d71aabcfe322e218a6aa735c297114652150e6a4b6ea52aab472d33f989318f95535c55676a5d5c529ae60aa2a7a975f47e4adf) (br 136 (k 8 17 0x35ca7142df262509762b7375bd4f6b84c652a6933376f89289635ab73752e0e22ad724ac72870737ca10d737d258a8aed0d4b83ae483d86be143afa670752cbf37ed69f14d53cbf9894f2fd4d9294db09255845494d55d4b9aa9f316f95d27c52e6a12daea6b791f6be54c9457e4b611579aabaa6a5aa5a9e6fcc60e29cbf93cec1bd5763e86afa765fd7d61ca1cb489d7d3e2af25285614c52b6f81bea6afb7c3f93b6fabe9f9b93b12d50e77071bf375384fcdd7e29d3b5fd5f2fe4eab26a4a69a9398ed2883cd52d2cd720712e47d6f9575056941cd731d3ea7cd4651356fa149a95aa51699ad952d98ac347) (br 154 (k 8 16 0x37c7f1af3f49cb30ad6f8de93a9cc715f63a7e29c54d7756a4dbf3b056a1b4714baba0eafa4b3b6f8fe8703390e6d2955a2b525589722b4a92e47f4844a8d68da8c9dabebb2ce0e4ed3f51c13e6eb6aee41850cdd55a9c1d4e25b072a25894286d7c5ca4a56cbb988a1cc579263259dcdc9894aa6a3747638496b7374fc5355a9f9be8dd1c96c1c50aa35f6ba7c1ec572c4311255891c92c35656f8b9494556a64950d2e495b695543507074f89da56df1bf374fc23a1a4fae637a7f4753a4eab1564fafc90982a08c2a8af29584eaa30750d42181b293ac113aa12c541869555c8c137e3216240a7cab2333b2d2acb064b1d) (br 157 (k 7 15 0x4dca94b5434f8a1a7cdea8c1c14627a7c40aa2509567f2ec2b49928d3e37b1e0f5f51ca8cfc5055a5c93715b5f2be56aa4afd0cafb4e4a5865adf12d9ba7ebf27f2714660a361fc4f29e57cfe8783860a83275467e584a12c5514f857d3f0749d8e24a8dc9d4f5f8a3a0e95d547127eb9494a89829fc65bf1d) (br 163 (k 6 16 0x4854260d544fab4b124f310dfb68dfaf91f2aa52b7e8693c3448571aa94349e1a5ccb4485910872ac52208b2c150483d45792568fa84b9aa89f31cdf47d07b09431c52786895214a52d6331d) (br 85 (k 7 15 0x27e43a6ebf4752711f44d434fe530725626d772c66edf09ba669fa269f1154966e96a969fb7c6fa7ea7949574dc7720e8ea7e3e23aa793d4c4a60e129a1a4aa8a26a5c1ebeaba9e9f9be4757f6b1376fa4e5395737ed741) (k 8 20 0x9b9472925a43652d729cc715f96a369595f9fa66050ab66ec71254b5159ba86df4fc2964aa1c7c41b36ad8a95b42b65c7f2355150c4b1ad5b9bc1c4550d20f6116d2a56156a1b81408a52c35550899c9492a2aad28555a888394b252850d2e5635f1519ba3e9fa5aa59a624a17753b6cdd1f4acc9a9aabcfd1b52ebf832b65da96204b15445f95156942a9236be4dd1f46da77729629555173815c561544b1af9a76b94a7c4a54f6fa4e6b98e4dd3f47429652df46d3f41))))))))
(br 133 (br 82 (k 6 9 0x1172b428e2e53a7c9591b51ca393abc4f8ea56b1c539a646b7c3fa7e4749fa9d470d12654ead263176f8591be83086c68fe51ab57e4752b4454750c51ca343b7d5eab) (br 79 (k 7 14 0x31c51e624c4899b9313162e8f8ad45d1f59b4c46c99445ae831be8b84a4288bcd6ae45d1f9098e3293722488a5b314fd8aa11ae4c53f8d93251ad42334d455316595a53d19494a3a2eab9473f28e51c7b53a7e8bcc453a2f156fa6e4c53f4555e14f4ed469fcdc5195b175f8ad495318f966ab) (k 8 16 0x32d2509fc666a1732d62a4a496be29cd7a5a8235d2b9ba348c94f4fd4e8323a3b8495be55c778fa4dae6584c66a92b7c6f5381b5216ba57312255ed314f2bd3f2569f8f6df9a8ca23aaf31d8aa123e8b98e2647b31ca76bad416698c9d4ba79279f850a4aad2c44ad1d4b6ea2e51db293d4a4a19a8a792b0495942aa9ec5352d59555a3858a23475dd4e8bcc4aba2f1528e8b946abcfdbe0b39ba868f9be9fcac41d54608df9fa2a59c740cac128502304d2535154fd214ca22ad5f91d4ad4714798b7c6fcfc9b890b7d3749e8e5063ac14555eab))) (k 8 18 0x6c9915e872c6b4c5c51cbb839673d0a727cf6af90e59db46b9be578a5194854fd3424a9a9ecc12cdae2bd7657e563aa3a4d4629ed4d4c49aa94b35083ea34f214a9aa4a50a1c60a4c9f41cb415b172bc7b2cc4fa2e6fa95434126e49d2c27c4fa56df2be6a628ada68df928a3afe8ec1d27060d1cbb4760eaf37e5a4b4c12bebe1214f89aa9b314b521a3a3b071472b60f37a589f2bcdf1946fd9682ab1ae8388d9b5655754d4b569484751479bad689a3646d372ce2ed74752b6f85db5ebe10a2953d19485509855698a8ea4a6d04d20d4a2851d4b58a1b4ca92925211434dd173d8968da561b55798966d74f8a52632748455c1d5ed3)))))
(br 98
(br 100
(br 142
(br 105 (k 6 9 0x122a28b59aa1a2d5a2b10998ba4e839ae294b96fa54295be839076bd2c1274bd3cdf33e0e95a1b21) (br 93 (k 6 13 0x36c28d3e9d8246763fa9e976dace90c1d271b6af851acf5f839591e4db8f90732e5a59cdb8cc5c4fd1712b07456b2278952e91f1dc9f51a42b727e55ace93846686a346e2ebf) (br 111 (k 7 16 0xf6b7294a89614352224caa90692a94b768a2234468e0511cf9192522cab4ac30753d554667767c8a8c4fd3e1e59e28ccb33c79528d15855a4fccf5bd2c4346b22e9548b0212ab768ac359322c08b4a5c43144a51883b95a46916a3256a3a0f695166a22e4db2e9722d2a12e4d91aa322da2b112e5ba2e8a90b45d4abf2868ba0f21) (br 78 (k 5 9 0x484d10996b855c1c7b4556e5f8692459e106cf2fd4aa3) (k 8 16 0x9516667c84455215b96667b4441d6e67ac44ecab265292e4a5838b14862e10ab6c1c4f4ac559ec8bacc8fa57155b94309327e2e949330707f27e521f9327b455ae0d2b1294589324694a9f0f2588831854a5096146c7946b444293e4c94ab3678b32957ea30938ce8ba8d9e19ea326dae33d152cd7e8b0b1485155b9666788fc1c274547b2cc4a4998396e8ba7c8b92745d664454a47e2abf0aa8d8bf0e2b336c8bae91b495a290b3d469105b9669536d22c089536da241d2745ccf9088558827c2d13e4d9721b9d85bd7c39a8e9da7e524c89f295570705f2ad3e17cab5b9371f0b74894aa792642d3e8fafc49932468f216ed136d221b65ba4f25464e6cf07b4ad1b4f8792349327d9e142cf6db5c26d3b838b929e4dd7d875ce860db3b8de4a9a24191a918cc5d4697)))))
(br 134
(br 157 (k 6 11 0x15959cb7afc1c5194258a2696b3cbf34d4b11a588589224aa8d3e4e8838ee4bd7d2d679769397edb) (br 148 (br 165 (k 5 8 0x9faaea39b6d71aeb71566dafc57d3ea38974c56edf) (br 105 (k 2 3 0x1394c543) (br 180 (k 5 10 0x8396e9397f434d4b397f3f09b25c9183a87470b72b54635a428997edf24a8397ebb) (k 7 20 0x4fc56a866fd1c1d499254ad6b8be529362a8cf2fd522c5613c971344fe35d16286a9a8ea327e9aa86a3d5c6bccd2e272a31ad5d51d2250d474e426d63355a84da8cbf44dbf5f0b397f3fafab66d9394b6b2a3df45b9ae4b59e5f850932cf5497773)))) (k 4 6 0xcf25b2711b5893ad72ecbf)))
(br 139
(br 138 (br 109 (k 4 5 0x1a55d23446b3665cb50b) (br 95 (k 5 8 0xadd548d96e42e726fcdc4451b9bd3c5288d48d0d1f) (br 172 (k 3 3 0x235552f32d) (br 179 (k 4 8 0x9312cb74eccf53cd7222d0a5295) (k 6 20 0x18d57409fbaa728da669fa77555149cd4c46d455d9b89b35d3bad86bcdd1b4b69e2349d5b55d2eb7d5cca9a9f2d9895d57d55a18cb5ae3e5d455662c6a34bad744fa161651ab988d42d43afab722a3))))) (br 150 (k 7 16 0x1314f93f5f89126d2e44d9e598d15c5295654a33c7f3aa6aa30b3518ea9aa142856b2c67e5d662adac249d1367b2c33c974c4b3275359c976b70a54c53e4fd9619e98a8c7f9cb7c29f855554a598b167856e269f234b691ab12b654afcdb98c444992a4e9222d57b1894b99f4f6fd1a2768dcd860e9e55a66ad8919d9aea356448a631328f214f9634ed5b2db4f2da8cd656307) (k 8 20 0x11350ca2a16a993106bd6d67519525a99452a0e4b96a4f16290aced31a76154d5a26b1b50d070dfbeb459d5851a54559089a7e624b94a46a17454e8486eeb1acea8a9e9f967715f5470d74feb641e8e32e9eaccd6db3723e99a52585139f93f4a513ad837d5a4ee154a088a8d3e4462625d62ad2748d27e9ba9e17297ad95783db66b5f17d0cf6fd151a1537d4d53b190bf485679bab29493734efa5c6be13ab696d34e63375f4989629cc655f9ad74548b268888a7389223712ae9cdf41526d48662ad99e9f976da5c58927d531f6ba2b29094a9f26252a430b19e529a53a1a49b35c6fafd6714a2dcd31322321569bd1b48d97e5bacc8895aa54cc8da7699cfccf2228d9a2aea43314696d0a34ccb58992a2b49d576422ed7eaca7c1b49d888b942932569215aa342fe224c50a9c95a692429b8bf36d8998c2e6b55)))
(br 133
(br 138 (k 6 12 0x296acd3c7959cdb1dc51ab256b7c27edf5192aa5adc2467e67a9ebf35c2aecf8e69fa8d6e2764a8dabba9e9c9529135d7f37) (br 146 (k 7 14 0x16933d3d9e238ef570549225c8fb4f67a5c2a4b35189e2e9b690c9d370974c5625c8992b5315a93a548a92748322d9ed712214b3725ccf14b2751afc6797f2fd7755d2724ecf5193ab71572968dddd2eb78bba5e9e8f8af8b1a7a3e974b6d227ca32dd9e26ab115d113454a09d4bd3e62df) (k 8 15 0x4d498922b8a222c91a4dd4f4ad199adf44c51fa58b79babead15f4dcafcfc792968a9d15f8f89f9b652959114aa422876953d3752e6b6d2fa26a68c655f4eadb6504dc7d355b8915f93567a4e4d57317f1957dbe14adf33d3749c4995ad769d7454e3eaca5251d299884ed66c2585314a6e24c53b50d298888fca531909195c45ad7e6dcc4a799e59a6293c866b5517e93898a3e5cc9c77679ae26eb3a8e2729b8fa4ea333c9d5b898c9d434dcb76589ca4ebf35ccf889432973f5fd6f09b4ee7f6735c95a866bd7cb4a7e34e76afd1dbf2d)))
(br 136 (br 93 (k 5 8 0x2266da429f2426d9fc27d4641e2690adc4c56f2726ebf) (br 105 (k 6 10 0x4ad571134ad2d67d1c25ab14848d4f896a4ab1485273728e3fa425599f0719e90c9c37d622c5214553ed7) (br 111 (k 7 14 0x44c4993648ac4bf15394a8e95db45d2769494a83a568d26295a742fcb1beb5ac68b733d2bb689f2dd1b2508d5197f1513614689a8aa3a975f54ca3ca53e26e2f8ee7b51c4b1bc295463595258a2690a969f9d883acf3b0ef2b51d9e4accf4c5155b97f2d) (k 8 20 0x1f419f35b6a2b070b183883b3ecf2d28a96d1c3f92659cdc96c9c4f89733cfa27c6733e5ad71ae93a6e96afc44d9e33d3e33e9627d7ead050b3d62a994520e276a5a8707afacf2d07396a8b471834ed4796a2b4f04aca53ea7b5c5bc9c41d2751e5aa2a2a95b3cda36c9f2dc9ab3c83894c1d3ea3a4e2b683a2b5f6b883a7e9e35d2751d9f2d269275f8ba2ac429064b94a29562cf20e3390a41cd252a6e9f0369ecb16793ed712e6ba4ebf568d736c83a2ab70db8387e4c9ae9f13e26f3b57d6e6bafd1aa312e0ab51a7c97838cfa389f9b896b3e4e4c52733d6e16f3749d7e9d)))) (br 148 (br 150 (k 8 16 0x30b391be4fdae54cdb8fa4e1bf692968f432724fcb3a1d849fa4e6f9975b143515398fa8f5509f4e5476b97e4ecbb5b8b74ec2c5612853f69485be65cdc4ed4b4dd1f6fa4e9cc4c5b55944ce24a9229093b5acdb63d4747cb094290a7c4fb5c518f290b7ccfcd93f33d47d68a3eb51a36d8350d6b4ed5912a4294a46b44d8959b0a4521b28d1484d29bd9c8d1566ea56de5c1287b5169566f39d27e8f8a937cd3a1e156307) (br 138 (k 6 11 0x36cab2fccf156b737c0f64fdd485519a627c7b2ed74176bb53322d8ae2988aedc531544592564a4c44ac96da8d2ba33cb735ca5388a523553a88a928d422de965f9a2ad) (k 8 18 0x712c458b3b79555315d4994e449cda1f59d42921604abac7315cc838fb5fba9812852b34d559cdb49892141d75b6a3428c529ec7520c7d17e7f1469397e55a2cda33da63c89894290a7c909ed520dadf2a47a116699527317c9b4296aad242486aa37d075c6f220e9fb7e624c5a62fd395dd748fab6aa8bb89a6250cafb7ccb2ab39b69554c4a193f6fdb51a51d3f13e33b7cbf27e98aa667b5cb75697148531aed142c66accae22c9315446bac433c7bbea769154848df5be5d8bbce86796eb6962d11145916a5d57d98aa3351464897f992545b99e4fa63ad09168adb9d468cf0b8a62529c48551a7c564bf518f23450a4584aa8c98d5d454b9741d10a28cbf2c5223c8792e9343d34c5faec2fd767dae86b94a71262a8d2d132fc528eaa591ad107d2a8b71f50a3cac55b25))) (k 7 19 0x2728d8fa28d1b9da5c771255169f572263f8519522a56a9f1fd5792898a362a13c5f2be25e764c9569f19c6f11a53c9b4f9fcbfade779a92d575351f49d25aa9ac92544d19262909464e89d54cd6a613aab25aa367c1c8395792a8609d83a5d5d46d134c446a3651977692ab2d9ac9c2864eadb314856a26ca35884ca752d54b5d1f0a9928a98dafc20e9cc644eada6ba731346c8db3d279aa8b47)))))))
(br 109 (k 7 14 0x11141cb713a54c7c85aca8e84a8e30752455a774322e28c976bc451a153475434b91a9124a832a54a1066ba3aa358cb45596e5b52d125aac754b23aa5c1c28c9b8ea962a59ed73496d43452d2e489165d926559371d3a91f41cb090747cb792d552d468b747d0724a41cb562b52ca8ba162b7074e49fa4f258e8cf23c8522c972a56319) (br 103 (k 8 19 0x162b0ca452916588f7114745890737e52584b6ac3078ea344696236896a8c6d528fe3c9162952e2953a10b9691aa31b47f1e48b34952474b142c4b68e83a4ebec455e474791fc8b25c9d2a4af11d96c450baf83fc448b25caf42ed211d88cb5292349ea96aaab1068994a8391f44d074e4a52c42b4d72956285c4483c765aa124a8a8aa8e2ada26c12271b495399eada868b3a8d3d236a4a9e8f8b792a7283d2c83c863a1218ec1d394965a24b294b483a5b1d45d62b50b18b82ea923a962adce42c67e93c94ad96292c1e3b19) (k 8 19 0x47446aa62554a295494863a4ed0758cb45893d564b18ec64456524a5633706b95e972852621442a84978b87d2b459cf5150a29587b5d8c12b497295932cd1741d3146cb4254a32c52e8311a5689b62c46aed3b2632b9692d256aa26ec14c67a2562a8ea856e0b12366e83ade961be94a769345da62632d4750745c2be264a8a54748d51a96b755c442ce32a5a5a4dd2d94a224c53f35a46a245a9a68cc951d1a6b35893d08d58cb45bc64d352849c672c54739495434444451d4855e3c88fa8d216096ab716e8f45d570b))))
(br 96
(br 100
(br 134
(br 109 (k 7 11 0x53d1f35c93afcaaa4aa0a728cb3c49cbe14643b1c973785f6b893a268332c4e94aa1678aaa9aa7c9cd75fcd421e0e31e9e57d255fcdeb795f93893a0d9e25aafc9d7f3b0de2d63e1371f28dae143276797f29) (br 103 (k 6 12 0x59264a11f4ad1845197e69a957514658c94b50568ca8daaa2a92850d54da3e8d71ad212c47d5a92734ca92fd4b2917e2c527899655d4ba95ab12fe3b35) (k 8 20 0xa713f94a82d710e5076aba92169490a7461aa88a528b6c7d7f37c2d695b1c971bd078fafe9fa54651bea51bf75948a75ad1c2769a63565af9655053237eea5355f694afa9a4ca76aa274b1928b12656a13493a0e5ecafa6d8b2ab4b2ed2b287658f94b9f97e952eaae8aa4fcc741d2a44cbf3ec9483c549392b26e3e4ad4b9fad652b70a3485254e95a3096245483a96525aaac16e55c1c838bea3b1ebe306b752d139fa9e2322535557e4f1d53d7f3b12a2fcfa4091a27ea79bf4b2fd3a2949d5d4bf1c8c231d2753cbf588d741c6ba973f37c5bafe5335)))
(br 138 (br 140 (k 4 5 0x41cd747c6399e6b9bf0b) (br 146 (k 4 6 0x15f50c46a5a56c449bc2c4a87b42d5b29) (k 7 20 0xbf8ba3a9d16e41d2b9d94105aa3f896b55920b2250a3454e6e9dd752d27499a3f1d8b82de5a46979a6adb3750d2b888bf23b1f44db65e4a12fe529512b44d1f67a1619146a54bf0952051a4d9a71d17e67c44d490329aa91742cbfbcab49690b4e88d11a96a94e24a53519f1142c8fd2c46a16bf44d5b31))) (br 142 (br 86 (k 7 14 0x2fc392845a9c4aa90426d464d52d5b642939214fd4b2fcdfa19272973542d859588bb0a9542c852d63e9d0df4a6864296a214b5a7895214b58fd849c90794c944a52aba96a52a4ba13424eace2e9843890a8f86a51d0b4a88fda4d8ca4c8ce64ab1) (k 8 16 0x8f8e443a863186fa0f919a96f4cd6e2de3e0c6b74ed8395a75290394a88158a529a857c874ed2a1be9f9f66b913226d8a5a90854ad853b251b6268539b64985d5bd5427439aa955b0b6ab56852ac68c2590dbb4ab2b08952056241ccf949c409a554d4392c93b36f229482c52b9112a59928b14a4e2a5067c1c9cb231f686ca255625ec99b2d651f441d6b53499e64b2a50b325181596aa9288731cb118ebf3ecd4852be43a2e8f95559525c188745d0731c9637d179aa553a23e9533d35146928c747d2a254fa9d1021893f9a8b729cc74aac56b1905b9b4454844ad1f9385d4e56e85a54aea6649cb742d2a25667b075590b0b6d0b74ab4b190a720ccbaa88a4acb74652a466db3526641e42854ea52a1)) (k 8 18 0x464b13e8b138c5c6798e6b87d26cd731e3225ab11949d8b8a319e8cb6eab3513a4694396c2c6da9667ca49a8279a68d505352c62e11fb0af32d94a169510a4a96abc94a0e65aa36aa5d5a547d312bf855e4348d3198c48c38d5c52946d562e16b29253319a8856a4952a7552ab794c622255352152114b3126ab51754a90b6185ab49a86d98e4a9c53126ca950e5229cbf16cc7858df49d078883e92b294ec4a8b311a693519f0b07d50d1f38a63294451a26f0b4465a4a441c8754d39948f73b17e3da22ab11a698b188b3c19eb1256ae518bf63a430b568b11470b46458aa685ab46393631e6a2ca16db4e808d4b926559d4b13ea9a0fa3b91acf164954ecd435e9e53d9e5c5ad2963f0b13523e85a54fa27e954689556ca56b25))))
(br 109 (k 8 19 0xb5454465272caaf2330752cec96a331713b92d645293a26692add4315e8fa6c25b3aa787529ab1a433d2249d48b8a24b65276db2727ea7a3e4ee0f4b16e4da177d16e57883a4a9cadd9e85dcd6a294a193ab523f15969994cc1b67a3aa447b60c085591ae819e8af33c726dc4b12e6be0ceab53065aa545296b0d8cc7424a4aadc8ec9c9b10b26d22419af2d1ae4b99f4b5a85aa971d4354233c47e3b2d19f4b55ca511) (k 8 14 0x1651af29146a50615188fabe5d28d6a47c876988796a431d12a8e869c767b1513a46852d194a94690c75155b893abd1725aa5b7c4b54b8ea2a9291d4952a51add4b0b1424952d5285ba963a4693a56c442950b1ad218e95a8a82854b0b564568ad52a2b294442354b1d9692923ab75a4a58d689d7c296b74863b471218e8c6b6cb423ab7a5a5b3b25a46c4b69a2293a38a8c83c863b2706ba5853cb54690c2c49d218ea168ac5d6a13b4fc2794e4887339494a5b42acc1d4a2961a312a4a72aca4b3d0fa46a8d6b1d0a58ec5e32cf)))
(br 100
(br 134
(br 109
(k 8 19 0x8fa344692e3b936a511d19e28ccfafaf629e969c5319a841a7c9329ca64ccec56d6daf89fc794ea7adf43838a787128d3e28ca767c1d1b2668e57d4f0a31ed06499963eb3c838cf4a54665a9e4e09f33c9b83941519414ccd51d6b8cf32c67ca63eb509753c9f32e0e67a3e4c8950fe50a1c9f14a6593a50b3d46ab2fc1629526c47d435aa7c8d274a129494a76a713e4e9425294e5383894a7707929072e8ce5f93526ab52545aca4a1294bf4c946c70239569f8396f1be4e5f9292fe3ebb)
(br 154 (k 7 16 0x2bf3b50d4744d4b0e29295a4c96a2fc83d0d134af028114749d3f2564dadc6b91a4394a4da8ccb2b4a1a8f71af8acc1cb72b4cb50e5aa5ac423546a5a265f93f2fd2a44cbf528a358a842fed24fe973123241d79184ad2d49c95a9d2bebea96b1c082fe4ea38a1ce5252b67f5f27e5fd2c65aeb19c8852ac49c95a9d5084fd434cd479c95a4ca742fd4f9c94556ac6831d) (br 157 (k 7 14 0x4c450d294f8de28729c78b12bb6752c5a8fa28d0e588b121ece2c6b329afc1c52ebe69d3c8cabe2b35f94cfc59c2ae0ebbaaf2923aacadebeb78adafeb0ca67f2712750e525d98ea7afc2c4bfafa828c8a0ac5215a9a60b12aca92d6bf070a3564bfaaa5b2716ab2a2ab727f2534e52cf) (br 103 (k 7 13 0x27545195251f4939624696ead0b150546a528290b7cd30722dccb58a42b50b70aaa0942ad116aa8aa4a24b5b4ac93a5c8b6b86fab25fd55253e9272dca39599f9cc899276b97c494cb899627d5a8a91fc56a0f2734d4b29) (br 160 (k 7 15 0xc728d2a2ac6a57cab2648a51cab32b4ac28a1a2863264ab484915a94a9d0c74ab0a57d4d2ad6a51d4ab115552984162a597e89d7d6d34d3e155a6ad259c7cafa670730ab2a2b3f37d6e2dccb28c872b4a52fca72430729690b7d5647da54fd5f37ca5362b0d568f29) (br 163 (k 6 12 0xad29ab72bf1b0b2d555f63a3f431752967290c1c95ac290b7cb68b7a1883a87696954b2865b60f552963e0b15ac1c651d4a52b755af9272967e56d4d11a7511456994afa95bf29) (br 169 (k 6 10 0x2b33f4844667ea1c7c57e725667f2727f3316d9fa266993f4ce0e4fe4e243694fc8393f5557d4b4b63e41c8d52d1f4fdbf29) (br 91 (k 8 20 0x99a4f4d242c693a992ac93ad237e7e83d7cbb9622d2aaa96684b1afa44d726d2a41d4d52d3f454ba0ab4890e95368b131c9faec3da3a58ad4fa15d4fcf6952c4ea16b1d2be9f2c55a4ad3f57d4b2563d936934686fd0d334c45563eaf9628e9bf392565dcff6627f694ad4b2f665a975fd38aaabf434ad2d4c54b14bafcff1e193afcfd57554aad353152f0607bb4af69ca5aa59671f17f3f11adf28699a629fc1ed729) (k 6 10 0x23b0755d4f4fc94b7cbf1799c94394a7e6f97e2c4a15846b98e2adbe8f94347e0f294f9294fd274cc9fd844fac5a13469b5f)))))))))
(br 138
(br 86
(br 137 (k 5 10 0xa99414c5355467699c1c6fd9d570d74f9565f92baf9573467737) (br 95 (k 7 15 0x11aa188dbbc5cab33c46e241429f94b2ac499f5f1518ba4b4d29a494df4fe533b2da31c8d5cd4b9899f3522e5b946263352348b9aea94f93a2769f45d8f1118e888df31dae28cc752c2c143534a146973174466e6454d6b55f18e54cde529990b196a18d788a16a9216c70b78ba7685b7e628fd04a192b638a8a05416fa3f1d) (br 165 (k 5 10 0xcf20e5b99e95a3eaa96b1d21633e7e2de6f2924a2a33b54ca9157438396e69a6f11) (br 179 (k 7 15 0x3491a344815063adf2bea7a5267a3ea903458f1bd2e43c1d3729c2aad15063a46b7e7623a46b7c9b9ae83d7c4ee0ea187e539af4f47c26c8d6f9ae4b23e938b95f4ad1f6792d4fd5f33cc74de16a31ae4dd8eb794142dbe9f91742d41a79112a6d127f6d838df95a3e95) (br 81 (br 200 (k 6 10 0x13b222ab33c4fa8246a631726f0b28295c7433c9f23652c48a7cc66a33b5557535a0931504539a263cde1634551555735a5414ae3b75) (k 8 20 0x13f37cd715157d353495557d3ea091b172accf15f8b98e6b99f1126292a6f0b2f2aaada5063e95c740abaf94e679ae7b2628d155b8a629f94951c48266bba36969a62ed11a1545819bdb69a45d3133e820695cd416fa9e67cc498db66a53d1714e63cde1631cd72a25095f50da2a0c1d2b8edd496aea1ec8d2629f948d1c4a9a45d3f4b46394f378591742cb8d7d2d9a8d733e22345a1544baa852d4463a4c445d6b42e6375a0f2425b174ac55cddbe27efe4cd2b1af17679254ad379fa3fbb1566785d6e2a69a498a7c8d8b8cfa09514c5419a847f02a8d7d555063a45d3f50453cde1653e23ad0b8979a69a48d27e2e45d0760d5667943046d7ccf37c9f54eeb299d971285319a98115fa1b463a33e224de179f)) (k 5 9 0x4b4d245e164ae3a57c6f2a652d1604234b33fb023c90a6fa044a7229b97341))))))
(br 90
(k 7 15 0x262688714c5432e4954f99f07286a731c46857e6e9f99ed15069a0db44e0e9baa6d1069c1da2a0ae65b29131255b73512a46d4f4c525679ae63c2c5b49d4b662214cbaa894a8c934b49d0db2b8d34d6885368228922c8d541a69ad14aab3170b9644511915352a91aa8a594ba196e69c1d4f2971f4ada31d)
(br 78
(k 8 17 0x17e67ae4953453547c2bea7a4a52a8d7e679ae16e4ccdccf63835ebe9fafd67565bf0b054d2c2e5313468637b6d67838a15b9794c5255f99e0cf5c8955bd9c92afdbf110aeab2d2b0bc16a68228922a8a223036723f8356542544a0a226da87556144f9b7795c828932a0a226d164ce90b5d4d45fa866268c5c446be4459923e83882c0933a09025046aa690a88a56aa03b972951b72291c29116858154481b6851a9a88d554213688a1655a8cc72eda31d)
(br 70
(br 74 (br 140 (k 2 2 0x26f0b) (br 146 (k 4 7 0xdb639761adbe54c4481) (br 56 (k 0 0 0x0) (br 200 (k 5 7 0x11f47494dd425355b69558ec4551129476aa2a622a1) (br 64 (k 5 9 0x1cf82a88a341cb737eea504a1164ba2dd0737cbb22e94a8459a68a0a1694f05512e4f355) (k 7 20 0x2ba4dcdf41d134cf1a1334a513c6f0762099dd59b8ba3a94b33c1a684dd3347d5de0c5d1dc4b525c839924a9ea8d2b289595f5b66f894a420abb698885b54d9ba8711c0d54b69535114d50495a3e83c75514a50b23aaeada54c46aaa1)))))) (k 5 9 0xa3444a90e26555442aaab91999d99e6da16549732521719))
(br 66 (k 7 12 0x2e4d1464d32ecd0ae268a332d05d88a532524a8cd3494a22509a28c868953295946fc4535368afcdd4322e6da525db4494c9519a686ba2e6f9425cc448ba1645e52d196a540b9a1a3e8393b6fa44aa969b6a0483c452a3889534d431d) (br 142 (k 7 15 0x4ed330d712a7899d055112d83a86ea2668150491a682a8f2415445110ea14c933504c1a6650e45518f8c4a46561432de76a5c1e229522250911666aa545070d352d45c8aa283ce57550511264168daa0aea4ca23554aae46f832a5aaaae4ab5184ad1f5556e5294e5dd9d2a28c4b686949179d929aaa669512b2bba9b64ad1f20e53a9696d1) (k 8 18 0x4dc6fa0f1126e83a7ea8a728fc5cba8e217475596728395f2a49f88ca452e228ccd44a837d4abf34cc72dcd78599e6d883a56222a2c88b3a8b37a09229da2294a542444d389a7318b8d146450a227051128519a0a54ea09a32a2331554d128441e224c88fd04db4a511aa9a295464689114ab7cd336d7423271ba9554653292df41595d53e34aa636868d8f287837559e831717f2906badc9b2a66ea1c452a13f4aca4cf36c999b73b0572aa9fa668f9a52a2f259c4da9a95466dc5da23446dc453b9284fcecd747e334d0df38aaa5c816a966dd54858e39d688a1bca3219e6f97f1142e4a312cca52083c10a59ba9ea1ae4a16a52928769aa842e6f5545c4fd3d43bc857d69aaa86a5aa6a6cdd0753e4b1113b54e22508e0c5c26e6e5ba56a1c44a1aaa338116554e2241d3f94a2e4dd3f45e16d15052b2d)))))))
(br 142
(br 90
(k 8 17 0x950f224d4a59d754a91b41db6d11b6910a69c451116c2d08da0711452b6116b5552583ab659a044a232810e7020726ba8c639ec6792ecb16728e0e678bad34631cab2b768a6a41e4365125b088399f618cb22c0e3458432d07b0d552a3ea4a5855a19ea346c67b2c51a96ad6898113520ac2aaab496aaab90cb4ac66821074aadc99488b6955c8ac2ad2e4d1135569a2cf4ae429d25aa5a0e14b170b912a6bb46ea2c375556cf07af883d5490ab53e11ad136c93c859e344ad9f8a1a96a0922b91962556ed1296ad8f93f50ccb95848902b0c7d3f92ca49a935204fa32c4ed3f29e0e65c655b53d2b1974320e65c7da211f8cc1ccb46d2a31c4bc7c94a77071aea1a3ed10f6d08866892e810fa4fef233daea1cd64ab1)
(br 86 (br 105 (k 6 11 0x515a2a09035125692ca450eda14a6f37da231e0e49d0792ac51f11f56ca2c956383107b488fd45293f8b1a2d2c14752dbe67a4f29aaa6aa28cf49e5721) (br 99 (k 6 13 0x2cca52fd1b2dc6794adf26a5289529a59c848bade93afeaa56d859682fa2f5b536bf431a2151aaada8d49c9b51ace3456d588aad05275a52d4d6430712a5897f1f0a1d7eeaaa97f25) (k 8 17 0xb12056114b5060e6794a4a97e7f11751e0e67a572112714f3f3689f21cd759927528f6181bcaa3356149529449e42508a1964a1a88a1446f3552864683fa1c7b20c8d5292ad1838df4fca72fc58a8653c9c46d9ed79592924f79544b6ac467d9cbf8f8aaaf259a3f0715f4d59ed729c539af272fe4aa310e6f9559f886b4ab695a4a37d1749d4a49ca73d9668b15124ab11868a1c46124a8fac6d241d2b9082b69fd554ba188b957555b60e8f9432fe4b5106d32c9faa9a227c379c4d12ad2a4ae8a23e95b454a92ca4a2a4a4a8a55149568925889420da68a4c6723f1750ea214d545a288ad2a551495b397e4944ab44a194de426b4347c352ceda295a2344b392ac546970d1a2a0e344952fc813f87f1069290a4a9172acff071ec9292b4966acf266908815f92a9a95592c9c9f99f0b08783a6d469d))) (br 74 (k 7 14 0x196b1285111be838bce243553522c0811a08cb5e54250d7988d541cd5541d7b1fc914adbe5190728d8ed12ba3c87a2a94b28d2218c488aaa2d4529389a2888c71be9158c942c60e9298e5444d2829134546143514cc6447eaa6891f51d3b45d278c8db929210d1a28b729cfedf16ec74b8d710aa7c5eb60d12f9392e4d136a8c3468a1ed222ad46df9f89f48455a8c4d8fe4ed6ec715653b7e0e9d) (br 70 (k 6 12 0x1944896290ae4519625db4416e5dd54aa3290a9aa8423e599c47d2e4596664a162df16641a8da2508a31c48549632a5) (br 66 (k 6 10 0xda2686d3eac4496bb5124419eb941e2228923551a641cbf5886d48c649a9a6a10b9051aad466a2e4658894218511284b240a429d) (br 62 (k 6 8 0x2c4c718e58a4a5fb7c30aec495beaa9327926a40a42688b0c1d250f290a64b7639611631917e58c9458b45be9d) (k 8 18 0x4d5252224440d4cf58c666a2ca42650446ba656148a2c35d614b19295526483c441864a83d4488ac66a90ae45da2224f0732d1b37d4d4e4a1c44ca28cb12ecc7929114968ad112e5d87ba290732828cb12fe731955483c466aa112d27622058c7ce2888c73594b59d7431a63d4511aeae488e6459a87351664a44461245992baa0a22b9aa9512a271605415e4b12e4a0b421c6a2450659947158b0335166325551931d4250c7f2cc4e8e645926438fe59b3c971061c57253962df10e58b4c51b1da2a50cb509a2296d15552161465a845596319328b9485796149fc6450954d123265a28b90a19c933199a865614afa5b110b1afa9657d2d52f3a28695b7eeada8bab6b5d5453926863a2f4334d1fc2b44888a336da3550b120c83ae4592ccbf519a7192854a6d)))))))
(br 146
(br 90 (k 8 14 0x678b1d352d8c86555ebf0715f83aaf3f232a1a9caaaf2588a353a8727132c70b183b22429964683e91ab1a68cb4e83ed541f4b146adb699890753d2790cd51f1464a9624844fa144ba42cb2dca3be9312ceda35cb71325b946cf162972953a29cb335cc733c9da63279689513ad0c855b0b16298867ac5614c439549224c5712c965408a319eb144c4de3e83a7f7d27ed0eb51a2b271254b90b19faaa2c66e7db68afcfc3daca2dccf46b4426b8559752b48cf175a2bcac49bcc69a102a326268d2c8fc4d5b29) (br 78 (k 6 13 0x41d2733cbf19ea319e83936c7155535714b55d98835bc8b227ccf2c57250da2a510628d9e37cc74b8f60b25c9a35f20c51a654b0b162859a2db) (br 86 (k 8 20 0x14b8326252aaca5b3c991512c52e2fd4b678b13454b5f0bf4852e67a6259dc428cc78f8cf2fcd7a7dac58aba41eea14a2eb5a71234992a859254553c90b235524c43957461545990a5519164b87f6998e1e892d11a220962950b31ec795198e810e268aa7721fc50c8d12a791553e4da1667a8c33eea8997ec70f24aa26d313e33c8a46a16a9268bf0a5af90683b7c43875389a2a920ed342ca44f95689898a7e96585315f8851845558d345569e1625fb1cb79b9555c64e31cbf12e0ad4adf1776fab75f33cafabb074fe52a6cec4ab5aa6aba41d3f9885498f31408bf44ee218e698a5308f24d1076f9a68558852d554b14663863cc4824ccde17350afa7ca78397e6b93542d272cd9e17f8d54529548bf4586ba0e9f254b32be83aa2948cf3a92aa94b8cf19e85c8485afc6bc4d8e4851352da711) (k 7 13 0x28ab25fca43463eaa8d62ca630b287112a62c4839be9fca6766793b57c6fca46fb3e1642db68d0c231c38a6230963291a6309630b0b16fa4e5dc46ba549f4236521463d9be8d85931184b19a9310851b6678c2a9588a998ca50b3edf4a8b428891352ea64a59e0ba3da26acca55629753222cf2ae6a1a74b9d9514c4d1169a8b4268a63296dd3468a622fc4deea89b1ccf29edf2f23aaca58c1e2242db72d))))
(br 90 (br 162 (k 5 11 0x19658c5d2942d4312998a421d44e4829da0898a366594a6d234659f4652556335) (br 166 (k 7 15 0x2145195a6589f234914ea822b472242ad3a93158c5c8390732d22908cf0b7af9b667d949ba26a1d4cc1ad2b12aa8d6887b2048d27d814854156ca40c733cca40c656236d3a083b6dae3eac48148531b683ea6216c66f24c4815e6aa554cf9492a27490ca55b35) (br 170 (k 7 14 0x113048a43072cec227699a96a1d955309583a35a25c92158446b455b291718392965c5c252d1245319c921a1c2c40a5a1729d5f53226232e2640c5c9092aa5a269d5e44b4cf90a632956890ab5652e519644514c579428811467335) (k 8 18 0xa0c1ccf2145c95a5b8a092b0726240a8268ac24aab44aab2b7c68b74e9311a2b5a32a3588a7173410e49d2c59717047e8699a6e9da7f07b08a3255859c90a44ca3bc99633d1f32c4e70abab6aacadab154c8d6882cd3fb0ae27120450ea6585b546b444fde55b290a32dcad9c8a5cdd1f4fe870b0a0c5d5a40971486522b53a2b495bc9622867131b9d16e65db428665dd6da41d1bbeb3a429f4a594b94a42ad15a6d9329d988b6cc4811f52d10732d439691ab10da96de49c9329d8ccd419f1949e0ea18cb858b732d1315f9f8489a2db2c575a19b52558548683079482377d3eada4ecc49512d6dc666b65)))) (k 8 16 0x1565891a4fa975f5c56b26e93d4cbd93fb5945214952953e5156b26e8fa7f3647d3f33caab425368b31296a614a124a93a875294c38d468df4e5072a7112634d58c5ca993e5892a90890a9755296aaa9498d16234711137d4d20f758b88fac3174a91152d0441c5548598aa7122a6f64c5a69384295269e144eb1abcd545ca94a1a8f4588cec4e69e9baaa33c8399ea6a7444c82556425fe3463ad2b12ab85889712845f8a6a8e9711bccd455abe6ba3e6786a642296e3551219aa8a429214adb48f92b614f888d545ec73aab4467d851a50caf9be67a3ea1d54b393790a268f99e9fdb489a8649da933d71aa95b33eeb61a98951359b8d1a19458fde4a3a8a9f93fa9db5620baa69c5955d545296832927e51d3f6fa424e66249d962ab27888cb2ab398f8aa97ea5ce4a5c466e14a59a633751d1f4fe870b))))))
(br 134 (k 7 15 0x14fa6ad447ac4bb25aaf0834e4af8c88396b3c25a7f29cd72bd1f2c56a312a98a249c8a5292546a8d2136c2b562b28a3c1d1b2d67a97290af52832eaaadadf272dec7c1d4f2aa65c7d6a0a75b9974d19761146ad2b32509d9c9962caaaaa33b47c9cc9e0e6fc659e41cd7a5c74d3) (br 138 (k 8 16 0x1a53d13c8728d65056a733745d6e6fc2d7112d4dd2a295462ac2fe9fcdd6f4b85ca418f2967a286beaa73d4a53b21da696c5d6ea5c740a1a6a7a4748ea5e5a9509ecdd2a51aac3ca5a4a956ad0a125e6e51d2c43a96d35b93b1114a54a1628c7944d562853a4a447d0728d6e96a171d5aa32cf23a22f1d4a5562dcb92bd4a45d0b13b50e0e2ca67c1d1396a972911b32d6f5262e67a5a102b78f86256eb6d560f1d5a8af5950b47e32db) (br 142 (br 105 (k 6 14 0x3cdd5214f4b30911fd074aab20fe952790e58a9490a0e52ad45b8a5a42b75a96212a92d358316f3d52c6b24ab1528458fe2dd8ea5c28b559ab70b10749d4b11) (br 140 (k 8 17 0xaf16e42d5e3f87a2aa0c65a2c33d0720d5e59a4483a8433d6e47a0e0e23e9063fadcb92c5469731c52946675b7588f2838a50a32c69a95adc96a72cb05ba8e498e54623ca122d630716251a0f256789f94a67adc67946cb496162848129427ed727ea3c5cb6aa7272931fa6adc4ba9aadd0c678a733e2e8fb2c45d3b12653b3c72d0b1a4ed393a853cfd1f33d630712683c95b6b500ba518973d1d4ce896b1a6ad56e1b6679623aad60e33cd741e4a2dd2541d8e2dd255d9be8d097095072c56a16e5395e8f8a783ad5b616b1731e166fa54928b129adf31293c1c5a89752ce46ba7e83c959e9d) (k 8 20 0x85a22df2549d083add4a4aabc0bf9fe7aa4a0e1ed07b7a3e4f5072267f175b8b7495071ad4a28c50d473f16f51d3f2bda3a6a86a4adc5254f939179fb2c9fc944fd6e6bc7c6ba4b5b24e6593f51d6f47d6f076d84fd272de7b1b2a6a3adeb39969fa1632e4f4d5251f2da93c1c8596ebaadeacc959e4fd4f41ccb47c8389da728da574741d1f5bb3c9fa868fa8f0ba5ad42759e8584950751a7a4fd1f51d0742e96cf032e7aa4d35075bc5d6b5f28655a5625641a95752d46f94e8baae1622f292c4aa94e6fa5631e168ba9415f2ecaba3a77074fe2eb55b94d16f3937caf8b593858a42b52b465abcc75bc1c5293a294ad88ac25acad9e35cb70d72dccb5a99f1f1275d9965c84b9ae67997271af432cac68819491f58add6b07053d9d5554993ad57b2760e29e8657a95b72d))) (br 90 (k 8 14 0x16f250a3a725dd949d176b196c1c6b91faa8b29630751c2c60e9ecfcaf20e5d9631f16ed79695908d2b54d9fabe8fd2c1b658ced3351e0e9f8ad8f9399ecb59f2914d49d3f29a8d253255b929679256d8db0a6adc8f2c90667a8d4a2744dd1f92a52a19af2d1276b99611ed792d356212952ab258ce54326e35cada696252d3794c967b0b16e6d889adccf348b78384a5134869ab7091a6aad0b09a4eb6c94d649eab51a44c42db689b2c8f27265a8c46a2636ccf2352307529690ceaddae4785f390db6bc1c2634d5b8b783aec5db2d6317) (k 8 14 0x52aa6515554f51b110d2468ba9fca46f8df2ee9a296e2514a52544a94b4f12a8f88ac420e9ea36524094a49d6288b3c9499e2550259d4b0875b94667ca54a146a52556226ea6a96fa11a85b88b12accf88c2c34cab2cc5591f11588579be63c2d1952834e3e63a4e47cc737e5a5366e8ca944dd77958ea2ec9ea5c58b4cab56c456e0a6c9d1f52cb455c4519678a52ac5288f95ab729c52b7d570b15acf94c9485a52db)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, true), (138, false), (142, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 143 = 0 := hmem (143, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, true), (138, false), (142, false), (134, false), (126, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, true), (138, false), (142, false), (134, false), (126, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, false), (126, false), (127, false), (128, false), (129, true), (112, false), (130, false), (110, false), (108, false), (132, true), (106, false)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 107 = 1 := hmem (107, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1.main
