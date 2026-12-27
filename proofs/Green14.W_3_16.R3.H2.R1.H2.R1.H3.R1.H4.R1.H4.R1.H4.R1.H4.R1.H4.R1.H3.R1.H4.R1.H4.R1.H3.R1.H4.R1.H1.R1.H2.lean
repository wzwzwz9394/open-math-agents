import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2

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
    ClosedState 116 238 (0x200080c0020000000000000000000000000, 0x4700000000000000000000000000000) ∧
    ClosedState 116 238 (0x40080c0002000000000000000000000000, 0x20004700000000000000000000000000000) ∧
    ClosedState 116 238 (0x40080c0000000000000000000000000000, 0x20004700002000000000000000000000000) ∧
    ClosedState 116 238 (0x1000080c0000100000000000000000000000, 0x24004700000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (br 124
(br 84
(br 148 (k 7 14 0x5e5434e4569ba71272b312624e3a9e93dbf93b4f6ea625753791d8da728ae8423499aba369c93d46d3129f334e597237194995347c99a73890fb972371937e3c2d3796196a5555fae8afd555d534351a666a7a724c6a230cabccd4f1316191e4ca9f7f46e3254d3d4e6874707d29eba40531465865d56aa78cd99a7b35) (br 92 (k 6 10 0x2cd793147db49424ad37204912856b1d18957d5145d5daa84a98b1d126448ea55d34ad5a9433128643cb398a5653d5f9992b4ce2f19) (br 141 (k 6 13 0x4cd592b2a9d74b691a669336e8893155b351799895a3aaca62d349928ea6a6e99c4452e624c58a6ec74aba8e9ba56556664cc6451a673918a5092315) (k 8 15 0x13355d3b0fe8c9824ad354e71e30519bcac66489922e5ea954d26ccd4783e99a813293343ca31fc61d3964a323f982813993122e88a9b334e5354ed576126288a729a9824d51e8c93b53d174649955dbc2454398a228c94d4f51f4ee2a0c5479573145452d0295a2b3bab96928d359cd4c5554d3faa2446965a67254539518a50dec3ab922124aaa469e4c4994ad11475575a8cf47c279869ca3e4f4d2669225114398a32855566737))))
(br 77
(br 90 (k 5 9 0x285315b52b2f4889294c52bba92b45c7757f1e234c32f57e529845591e5c9425291697) (k 7 15 0x26e5598e5fa9444a02308e22ad222fccf08792a2e39057459226f12ea550af44a4732654e638812648f1fd565eb34378958ec6345cc75589953b1466866a0499246522ca92a528a9dd7b0ec378fe8b4ae365ac50d754f9b90f1fd5617d6f43c911fd8ead24a0ee31b0d17264a1c94ca24b1f0d4c514a5ea575514ad24f4474dc25cd2c3d0cc54c6324944b90b1726542b9))
(br 70
(br 102 (k 4 9 0x4caacc70fac122453afcbd22c60916a5) (br 82 (k 5 8 0x7b244a714f3b23c5a94e8716a568ad63c5c538a147a1eab) (br 57 (k 5 11 0x12e4893250acc2cd424caf450a32639ba6496644a8c811826e88b5eafc2fc7f6098a5e932ab) (br 72 (k 5 8 0xa1ba935c78a738a1430d2c1f499569425e9931510297) (br 52 (k 5 8 0x5996b5360d3b18cab0a322e724e55d1e92e308c52f62a7d) (br 47 (k 5 10 0x3898e44902ad26459a843fa9c1e97eb518e5996a4792e4c94e87) (br 42 (k 5 9 0x5acd499175111bcc925625cf68a8752250120315b689293288db6f611697186be2b4572fe867d) (k 7 15 0x1922ea3ca29bc7f47c449324a92e5994e5a9571d06f568e250993311424c9826286728c8b0667217eb522e9623c8115659902571c48b4b8a150cc24d62a7d07f888de64845d2c94ce451a5c55942a1985153e8b4678fe379561bc628333916b4b14280c54613e8dc9a8971fe2264853378519173952c389169719261203153e9045192a53a3e378fe1eca74e410d6a639846097a44c542ba5cfa4b))))))))
(br 98
(br 102
(k 3 5 0xa73048112a4caacb9)
(br 92
(k 5 12 0x40a5c8f12eb3095dad472052e639860fa814389297566990fe47a8440872ab)
(br 97 (k 4 7 0x194992ccbd0fe4caacad10e4c992a7) (br 57 (k 6 10 0x8b0ba88a644c92a43a5c215114c91664a9c4c99ec12f41bc4b8e4c95e982a118e4b84bd7cfe2661eab) (br 52 (k 4 6 0x25455982a10992ad0e5990aad) (br 47 (k 5 7 0x16653d142150e8f13253942116bfa1ccf56c6c3e88f9328756966c7) (br 42 (k 4 6 0xc9264bd284509663e92ead09ca04faab) (br 37 (k 5 11 0x43a5cc71124aaac6098e4baccbd0811ec956096a4b8e25e992a712ead) (br 32 (k 5 9 0x324bd102ab09525d6a5e88b264975691b23d4e598814448f1fd5687) (k 7 15 0x25d6a5e966539571d0972ae3b592b45994e55cc45e91b2054e56839205567d1565392a4591e214c7156284b3638a72cd1f4f0fd7f57c8ec7ccf43864678b32aca7a28b52f4b329cab8e8ab29e62304992f4878fe63aacad29cfa23102458e25e8854c99214e56a0459184710de88a8423cde40a22993250e2d04ca9cad284ca8d8876395637))))))))))
(br 140
(br 102 (k 5 9 0x236c323c63a944892ebd17a6198e990934d5114885960932ab12655932ad11e4b95a24d56b9) (br 138 (k 4 7 0x137485350a5b5a6aaccf52515abe97b29) (br 75 (br 63 (k 2 3 0x10f51d2b) (br 56 (k 2 3 0x13d474dd) (k 6 15 0x1175e8f661c8529a1cf5254ad310c353da52f8de67a1e390cf5be8a098a7cf4dd9088f519434ae1e0f25228f2b4d6d6ba9354c529a1a3646e4a1d1931b69ebfade3799e47a1e2b))) (br 174 (k 5 10 0x8551956b908f5ca3a9928460942bd374284992a8d25cab4999855b63a98933305379ea6aa5) (k 7 15 0x51d5346c47dfc9ea6a8ec3c4a5375eb1abeaea9297558e6a5463a6e933525294dd4346d255b4a8a92b1a1f1d374e610b1d554c393165555255e8bdb69ba4d525568c1374c381067609725b48da4abd374e624b6d37492ab52217a539bd5f22e4594e8f43d0a0abab8f653cf4c36f)))))
(br 154
(br 49 (k 5 9 0x489665194e61b042254e61b244588730eba284aba5ad4cd) (br 56 (k 5 10 0xfab6a6248ab4a13745998660b24cd276af90ea5) (br 35 (k 5 12 0x488b28094259986c132455ad4cd29428c36a85825a99a7f) (br 28 (k 6 13 0x4953321d564ccd261ab4c1324cd2945292211243aac9e194912ac812952eb507d2149125d15569426e8815a99a7f) (br 21 (k 5 11 0x4046795624d02ad374429020aa932055ac114e599820fe8749956678e6a1334b6a568aa94c9) (k 7 15 0xc33491bc3848a227d30d56ad5142ac811d5331ecfa4a64a40586c1186a5186c9142528ad11e43986ab2949e12527ebc7b5b6ba1213ea04a1324c11a4c30235591e40a44a54bad455b3425c8912e349e442a055a22aad48843a6e40ab5426e99a10e618fa9710e3a8fa508f56a7f0ad24444582a13e99a6494a3798650c52a5c3d5a8c109aad9283c922ad15d3e8de53a84dd33423d2e1ead4fe1d))))))
(br 161
(br 49 (k 5 10 0x2f464acc2fa9cb51660fa99525265e992b930c44a9e3ba44cd) (br 42 (k 5 9 0x30c9354cb50ec4f1dcc71296194d595454f6665ad4d444c98b89957d334a69e71) (br 35 (k 4 6 0x59904651467714ebf1465094e5756a7f) (k 7 15 0x17f43cbfa3eafd4c5a8ec43ece4f34657d0f33ec2429dc56b1c46e7212e61cf5552049327b475364217ec951e62948ad534cd889c457ea6db89e2b6ce5f8ee639535952922ea529f4732511388ac46e7228f3d5554d9091798a52888ad4cca129cb531cfe39))))
(br 49 (k 4 7 0x132a32cca74445396a1844f1cc85336be7f) (br 182 (k 4 7 0x1113346096a2f4b3264a52b4e351) (br 189 (k 4 11 0x8b0ec2926ea8a718ea6e25d6f90a2a94a2351) (br 168 (br 42 (k 4 5 0xab2648b12eb51725288b5993271) (br 35 (k 4 7 0xb93745cabab519a4c97a26572529ba71) (k 7 15 0x14ba13254720256a2b6b4e5110a21e8ca2f5926eecc684a5446d2329926ee5ca3992a6ad688d7c30c6f5192e30888b0d56334bd539165a49340591145326e8bd23a88d7495a5d6a7f28e64a224f51d51515d98dd295113272e4c5114a6be11e99346a9b0c56a9c4bad4fe1d0952fd822b532204935657224ce2a954723a8ab248ece54d444e22b091296d25ad11aa8b9649ba30c612ac5ea9c8b2d4fe39))) (k 6 13 0xa72fc99aac444fa1a48133cabaab162ae62770eca4a1e99a8e1dcdd5868b6768c3099a8b236bea2353))))))))))))
(br 136
(br 72
(br 152
(k 7 13 0x12d4dd4358d45156afaf34b68c5695f86a5a8e92dbc90d4752dd1ad46790294a1a55b46c323aacaaaa6847e34492048eda6965194da2b7c57d3531696a3a865255950e4e96c9454e8aa6aceacae6a1a5b172bea594752f1ed194b5351623cab5998e2e6b4d95255369251d595254519f43b3a2f33)
(br 96
(k 6 14 0x25c62875404c53edf4b7b4aa5899938a56f98a3151a268b328cab3edb49292a4ce0262d34055278fe59aac819392ead12a5694252b3492a321434f4648925d8b1d)
(br 103 (k 7 11 0x358e6ab21c2e3294b8be25c9f6712f7b1864d87d5489b1ac8725d5a770935a936619461f4c331eb55598c286631c50b5a94a628c354893a74c52a4ab56acc9aa3294a423165a4d64e2646d316864654d3166717) (br 89 (br 111 (k 3 6 0x254c5284a923ca5) (br 71 (k 3 5 0x529574709ea58fc97) (br 143 (k 4 5 0x15b71254569126912ea5ad345) (k 6 15 0x16146497624ad0629aca9156ad30c9727d3c55992528972f87c5684f2a69e2f0c717e9faf25a9998f9f1878f2962fb3e3f29f7f)))) (br 82 (k 6 14 0x2671943501224ad2aa9aa4299a0253ccd96da486a3aa2a42aaa6bcb25aa5a3a8fa4299a6bbd0df9ba6693a6baf11a8595293a6ba11354b6d255e4c8695b4d25aa3a3e8e94d998ad4666b77) (br 75 (k 7 15 0x12928ea2a4f0d46c8f1cc3faac28d02314e65687f55da45be5a5092d8b89ebd8ad3bef446d47b38ab8bebca28e64787f55e8428f0d46c73a69579328ea490d96a4a2a64f8508f5a8a728d8625b0d46d5b77) (k 6 15 0x314ad28cab2de8e8aba59526f9491152d474752b4a9314c9a68a32b4d52a42a69ac32af262b45d324d5c28732a4df0ad3492a3fd36ee89152399be314a923c56a74732ae9a7b)))))))
(br 83
(br 69 (k 5 11 0xcd2949b296630892cc7333487296a621ca52ce6e28a5f28abf23e962fc7f23e67b7) (br 89 (k 5 9 0x12e35a64ab1824a9567d17c51a1c4ea944b99260952c3) (br 139 (k 6 15 0xae9cb17dbb9985168d89a58a352ea75f6bca2a726dc4b99e7c99e3c6f17769e86a98c1a5c7c8f0b530577a59194a5214c51fa9dbc484c59ca6aa2a864b5452d4a3cd94319a8f3145f4f) (br 59 (k 6 13 0xb5324c1182c3b7dbf4dc9be7caf9fc6fe3c6f121afad6a5a36c3a66a1b46bf0c1a59a35f89e28c9768cde2fe876f14a4b9192a58250e9b4f) (br 49 (k 6 9 0x6096aa2d2ca5cdc60d3c1f51230c3328475336621b4c31f4cd60d4ca59535dd1f9ca5a52d5f47e63a3) (k 8 15 0x14f4dc9894b331534b2d685b1e2951f9986fe6dbf5dc6f63e96a19435242f8fe51554c09bf21af929354aba78c52ac55a66cd1327d30c3888e85a946694b6327d9c23e6ebbade8fa9617c3f12ed793cafb12aa9fc8f1219b8a551666df5becfb7286a7855da4b5cdb1fa326a43a9e8f926378c314a3e9864f4b8a58e690d7c8f67cbf1a3b1b56a5b6ed3b3f1f356cfac74f2f8304b61b92d36da4618d67f2639f1314394ab528eee304ab2627d30c4cb345aa944f53))))))
(br 182
(br 84 (k 6 11 0x1514e5374b44b551c59426a898c6d2d544ff6925a49d513fe344b4ff7b2869c9658daa2a318b5589aa9b614e85175da38d9aa2cc6095653d863494a669466f33) (k 8 15 0x2b463a943491a28daa66897528a56398a1f4cf29556294df59a8430e32389123e92a8687f46cab274c75694231cab2844790e4b98eb3628a566a64132733351e4b87f142cf23d561f4df2557e2be8fa648f9f4df30d662643aaf2809127d30d46494c31f55a2350b4649952b04a998e4b94618267a84953343d99a9b2744d946a55f84ba8d86595a14049d568732750d31ca7b1e9b93c468f64994adf0a51f53acf59b444b94611e8b25cc159860a8ca55f937435864e98ac9))
(br 50
(br 103 (br 77 (k 2 2 0x146a9) (k 7 15 0x410b440d151d0c63f9554b552629254b4d5ac87f497028e8631fcc56168a7d2b2a2a3a324a93e92c4c8fa409aa64954499664797c92a6e9995d555254740e8de62a97453e9a423c972656a4dd46568a3c78634cd372b49e3b8b559a1c5596611d4b746474a3331fd5273)) (k 7 15 0x2d4a12a456a8c10b3150e4dad4ab05f43936ad4c8c728cc32fc73688c51ccbf6487f1cd3325c894755266d3455851a343d1b4358fead43999264ab15946a84a9398a10ea44a8ca90c262ab4fa2b4a166b042a4c922c7d479be2a47d1ec75324932f8df1f4d21452fa5ca792faf4dd8f5fc6b11a3198b1f23d0e12f1f37d86b3))
(br 61
(k 8 14 0x4dc4393221d1e4b8d22258622f312654d25d36b508b1fccd304cf508b533536bf1be3789926c891e44c9a56a8c97e23c814dd82a51163c90e4d8c326cfe668cf4e90d2649d4b982ad199a5aa296898a5b0d4dc813548f5a8b522c6e27296d9c635ec8b3f92923c9d3553799aa43392e4d8e6478998e6cf27abe304a6aa57e0ec633faac438e62746d19c4e96c7921c7307d9996a39aa59e15d0d294679cdbe182878f8895846f94a43c651eb3)
(br 193 (br 39 (br 177 (k 4 5 0x8fabf3318e479673723331) (br 205 (k 4 8 0x23e4797f435bc8fadf532425aa8b4f15737) (k 6 15 0xa7a6663c64569666798655b144b9570b16a0fa4962666a92be145554856f16643584c79ba368b898d7d8f5bd37a98c58f8731dc7f23c61afd6fa1edc599862acb52750e3f84346d2e2f))) (k 8 14 0x2fcab544568ad2acaa334c32acc63fc644e85325d6a3349756956c526e8f96722cfec6af65a9172fc8b11eb31fe66a911e599570b063c6d335ed26478398b6bdd4d174bd0c9899e4c48933c973355a618bf6086fad67f117335488933cc125d6a4dcb0ccd4f54cc72fd563249330c875fca19531f33c3992edf598e42747f22cc19c8ab304b5b78b3398ab2d47f4b8b52cdbe4c47f2d4618a33354897156c16684bc6426566c516a5f9664baa4318e66397f4342cab0618e6a9306aa909fc460d)) (br 39 (br 226 (br 215 (k 6 15 0x2b4a919c8f31cbf1bcb32ce59a5c7f2ac4792e55b34599563fb0cb1993a78df99a6e870ce618c68b) (k 7 13 0x4bad4b32b4ab166629527d15a559524b1264c8b30fe67ab50e5f1266a9924c83b9a2b52cd192b4ab439a45a9825f8b54cd524356655b0c4e97e54956731561fd52cd12193a861c63246616203332d552a5)) (k 8 15 0x9d264ad2a4b30975a88b5694f23ccf5988f55a1c569565492c478b32b5264c8b52cc3f99ead4397c93a6a629521a2b5464b32b4ab439a45a9164b93a5f9335489d4356655b0c5993a5f9561fd527317e4e95654b34669821be32858973888ca03332d552a509d2b5265492e5991e18e9316c6b1bcb316aab25d4a23cab25d9a24cb32ac7f6184b726a2b86b18b74f2eeb9adea2a9f270c3c796658d6b42c7f45d1f639bf3331e59cdd0e29eb3a4cdbdacc318d17af1862b4cd47492a3b856092e6154a52499d2d45087c6b4637e159e14b211fcc74cf262b54f216d1324a9a685aa66a9304a1345199888ba4ca925cb323c4b96638952a5262a69824bb3499b0c2732747d37b1a662da1cdba2f5fdb)) (k 6 15 0x2b4ab324c50533449b5a9522655a2a69a55a5c2a4a1ac8accb539525754d5253e90d494d22b4c3314c910eb5a2a3acf096da552335433110e3998624c9521d9e186ad8f9beb303fa1d5a66a3ac1))))))))
(br 128
(br 148
(br 161 (k 7 15 0x37498ea46ea1abaacb671323d91a678a329cb52e52633c59ace46a4c961124c9baa6ab4bd29cb52e4de16acf375037d08124e8d4ed676f88d4649b1febe2ccb567a9f590bd5985e91b936089ca349caf59e52d334b545a687d26dba6aa63350d14f54f90a4eaba6747) (br 140 (k 4 7 0x5158219d666ed5cabdd454c9d48b2aac97361) (br 147 (k 5 10 0x2b2b2aaab1a9e52553556eadf25c1d5bac28559f5a9205592e57a3052361242a2a6739) (br 154 (k 6 12 0x5728b5f15a2b5a22cca329d82548dd344ea2a4915ed34be902c88a25add43469a98b544b57558d5d4cd7a375026ad84538c12cd8e90a8a99aeb39) (br 84 (k 6 10 0x33c2acfa349225ca628157c435b357ece1cd1655d335861ec78c324440ae6f6932aa9eafeba95d704aea9fa5a6a7347) (br 156 (k 0 0 0x0) (k 6 15 0x43499524abdd51f28e5a5579da3ea99554353151d8f47c61a2d174d8ab274b92cc8e2b4c12f460ad4b92ccaa1ba67a6cb331d7c51c932cebe7129a155beab22b4b3a3d349898259d5ebe8d)))))))
(br 154
(br 106 (k 5 7 0x139112a4a72cf2f23c961a4a7315149449a34d2922ca9b31) (br 64 (k 6 13 0x50d392329ca949c9b452a727b0a357d4a890a5765bd684d14e6c2559a14e519a99194e68acf06d2a4c550f123895a2a6ea2eb59464a96f852aa64eaa5591e519b0b74a998e55a8b31) (br 70 (k 6 12 0x21c8b2f497314b317ea52a445e9e8c97ea9b16bea3c2154d4e6de25cc3e1b6ad3b16bea74524adbeb4eb78b5484dda9959224a9a69335be72ab1595e5ba34672d08689f739a6a6345) (br 94 (k 7 15 0xc598aa4dac31abddded6d0d4c224a947dd46515390a67392a74d11e4488f48df4224714788f5488f48d84598915098254d52464c12a6c22a69a9caac256dd9ca928c852936dd44922525194e62a22549a68b560b1c528e23f922549429d) (k 7 15 0x139534449523a88724ca547ac22958e4e557892621a3192a54aa2dc48c9124dd642d5563042d552ab528a5a28ca2728ca958e390a95294513955a8aa519452b1c7211254a96e2466b24525a509123ca329c8c723c9d2ad4a5113a44952183191e48913d4b54d5591e4eaa54a5d139525828c98a6893a5483ab1caca33451828f2ac9d2a54a69)))))
(br 139 (br 106 (k 4 7 0x9ca7a98db55f2634317267a6327) (br 94 (k 5 10 0x4cc6094ab68a325ccf484abb2953a6ce44da86a68e254cf493aae2e44ca967295a6719) (k 7 15 0x93cf5194cd21119c5abe2a6ea4e4a25450d515214c98b267ae4e531c795122c95a4298a6c4ce7260a349ec66b21164dc9c90ded5f1c5192a7424653921a8cd672a4e490a3e9b27295a67192ca86a36fa26290c9c8d4645c9528cd96e2a50b94d95251462ce50d4c51a4c4a53a9394ad3d57d434cc5cc85334d))) (k 8 15 0x2c32750d314e45ca8a55cec93a864e5439dd4c4e533a393950c95a6293a6c9ec654a33cdd272aaa7a98a4e8ca950228a6fa72a1a6698ced1b591214092b4e5564e8a54857216b574c353e32acce53b12222cc39096b2727b2b15d8ca7333a3af4b6931afa864c5394ccbba6267c9c9391299a6267acf5f50e8e49d434eea6d526650cb928662df4752aa96af5a12e8ad2a4b917d5caf4de27244a3448a66a9256bda6c98d0d4a43d5753d2b4c533ac8b5aba5498aa7cad3927254ccc7da666acc68f4d))))
(br 140
(br 142
(br 155 (k 6 11 0xaea3d8b57c50af2628da3dda499986a7abe5f9bec1051478d662b74539165746b2787eaf9356facc96a72cf15d37eaea3a6b31) (br 149 (k 6 12 0x17751c2a58252d5c42e75790c76092e52aeed384bda68a67a8451f264baba54945c78bd4d5be67acc172c160551a298ec528eaea6b31) (br 163 (k 6 11 0xc15a4cf515254a45147149529b088f314c72cd82489575fd3998e1433e729ed242f4ab33d5fb0afeb5a4b35) (br 167 (k 6 12 0x1170c15a672a4a7a96ae448a7430672c71171bb5731d699ca4a998dd3066b61139b499e6ed1455d7f5873a5175ebc9f729) (br 164 (k 0 0 0x0) (br 175 (k 3 4 0x1314f53526745) (br 177 (k 2 3 0x15151557) (k 6 15 0x4f5452f6304669bf335cd7b9e961306bf11e0f68f3272631cbed5b46b9dfcdf9c8dda2a1f5713d5158763d5743e676b))))))))
(br 148
(br 100 (k 6 11 0x51d650f4c459d145e93a910915e94e59954275225f12e4e89759a1c599312ce7a4eb0c59a7a4ea62b9) (br 92 (k 5 10 0x7124440a56970fb50d5a4c99a50d559eb04576a2878ea9e99b311be264c31a53a9ea5ab30e2bd) (k 7 15 0x40936ad102bd3341c586408c3a888130eb215a3a92a46b0e6218481544d232a98d85433993166aa43892737d6925d155699a0d24c902ad19e8aaf4cd2b29acb552911455e95a4689726498ab4a32cd0e2ccad166872f84f6848d54ce654d330e299af48d26522234bd264ab2b59ac122a14661d0c974544092255d4346cc4fb5698e6097e4c49925b433ed52286c145446cc54e31c9d4b4679ccc321d66d1)))
(br 154
(br 100 (br 97 (k 2 3 0x9d45d45) (br 67 (k 4 5 0x454dd14e6fb04c511eb3) (k 7 15 0x5649ba36a98ddb093a911834527b3126e8da8a46e62370b325ca938ac245d82516724115245d5343d465992c5f97a4b9312354e37552599546094e549665f1ba989666913a3eca75e9662453154982a5))) (k 8 15 0xbd1868ba9416ad22a9ba3490f52a048db1a87cc417c81568aa3a9522b3152cd7a157154c4b3348a922abd398bd6686f29c5697a59a2c9752a84316362ae1e524c58a83aad3619985bd798aaf42f6f244a2aa51d5429112244a7a8a8c54551a0e5172a759228c54f4a24553d2a68d2e8df4cd250aa4899a5128a6199ba10cd30f2b893a8df29d0f515311545f262a2b0c914089ea2aa715a87b0d4ac12624b9ba6095319f432bf1b081baa6739528d20ca26de5a118f651669d468a7284a9142c10914ea6ea2accead1))
(br 133
(br 100 (k 6 10 0x13328c90a6641514a2a869b8a9204a796a44a2a6e5509d90a8a4897c5998a549a4bf8de67abeb7a8a29e6e4ea9423c6f52966b9) (k 7 15 0x31e992e4a11f74724250d37b7917574fbbf890ade8f278be4569e242991146f284d167abea518e559720baa39025299ac110296a44b95edf440a8f710dd2775ab2856abb512879317cb7c94baa385f37d262e4de53d6f17d5f33d7f5d4a2d8490d0d4a6549097468a42a534848b04b92b454adea54092d4dd471bca1a951b59))
(br 100
(br 163 (br 92 (k 0 0 0x0) (br 97 (k 2 2 0x2cc9d) (br 72 (k 4 6 0x2f4dd5b51524e98d149d) (k 6 15 0x2f56db0a369b868afcbd4ea94379bb452c331182549662d0dc43d57b6a8a6e8c19e9045eaaaa2b1ab69ba55143a79a27d97c565319eada3ed5746d33aaa8a69)))) (k 5 10 0x9caaf3d2729d1575b67293a636f58452a62b911e409732d13d235825859e989bb45))
(br 94 (k 8 14 0x9124248b3d853749ea8ac12e4908cf2cd422cd725bd4360d1c609ba2fe8f5f2a29085994b475082862eafb3d85375021434cd1d225bca4aba95d1d5214290a94b35cd94123253ee2aa192e6796621e67dbd8550d32267b768d8f18d525cdc44552240a42454cf2cc975092b4f537548c3295825c8abd1499a425864f4353c50cf62f590cf25cb317d513353223d4f17c7f2fca9459274dd867d85c94262ce5431ba50d962f53) (br 172 (br 70 (k 4 7 0x14355c8a8c392afeaba8699099a2a86a7a6317) (br 64 (k 5 7 0x1434cd4f4ac9ea9ea1a942b53d4cd1c989575868f53) (br 52 (k 4 5 0xdd13a6ed1c9ea36a19454f62ea5) (k 7 15 0x50d7f4ac569ba4ed1c3762e6f27a4ea42b0a86ab893cf52d2b4dd274608ac95a6cbc93aa98ba942e53a25d15569ba304dd8baca33cdd17f17528e43ed566e4ad26cdd4dd32374c128aa7a7aa58b917a9914a388aca93d13d8da86b0d1d4a510ad574dd4f5324f5312c263d0d2b53e2e5448b27a98c5ea65d)))) (k 6 14 0x459660d896618f61fdc42a51e2fa9e87a64ab33c4e545aba4e5cd9f33e661bccfa1a9f1722f5f2865bd5f9898b264ab15250b3e8f53))))))))
(br 144
(br 92
(br 96 (k 5 9 0x27b290b496a629746d4cd34a50fe9c8df858a12158b1d) (br 152 (k 4 5 0x12d4f452d34d50fe37d3662a731d) (br 89 (k 4 6 0x49c7112747d1cc50df43d8b1d29ebfabf0b) (br 82 (k 5 7 0xa6917bda6c4dd7ca69aa534bd4dd0c2551e5bd8f37abe17a976fc2c27a565e94327) (k 7 15 0x585be9cc74c917a274894c9aa648993551d11f4c97a8ea24c924c161326adac9cd1cc924c3213655af44959144a64d53275e1329497a6aa6cab24c4e10e47a644eaf4d5324931a844a72a323c4c9aa9b24c874d13d9489913b614e63a45cc5648959a29e90a4953db0a3e99069265292e89bd08deac92ba3af4afa8f1d3269a23ab097d4b69a9923a8114d62b270a97)))))
(br 100 (br 98 (k 6 11 0x21461a5c3994f4c5734ad224ad16a714ebd1154ad4e9d29a2e9312cd863ead48a99e5393a4890aa1) (k 8 15 0x7330c7d16b4713a6196b171865f8f73b0a56e8dd989a2274bd22e6f946c130c61accb5318a11a25523cd4c69ba8f8a142a625246e9a3575ad4da88d11f495284a8b750dcb965214dd2258d28a40d4712254a137555436f612b4d284dd4c5554b50da1886cec4ec5eda1f48ab52dd5b5554c66a8d1ba9ea2a98831a3ccf2fe8e2fd35a984797f47a68bd30cb58b84b986b32f49d2fe532714e5194a4a50d5fd6f23ccf5993d1f451b757a24467932529aa6f4d56b0b)) (br 104 (k 7 15 0x27ab5304c32cc29b0d31d6a4e98660860ca50b5994e50a342447b1228d8f69730c9b274195122ca7242a84b529d1b350d260a8a31cc14349d16545a694d9c94d2c3453049d4e489acacaa51825294263966b28c11bcc7182a2ace52990cf4547b2849d2b29ca957e185275a932d5) (br 76 (k 5 9 0x9517aa6c942ea8e40b1426d9e64c932953d60862c7559356d21bc9318b478aa852d) (br 72 (k 6 12 0x2945e8e22f5315a4b5929aa6922a3894a6a9e40dadd2cca3a4b155e94a890acc54b35ed241e51a47502142895257a52b0529) (k 8 15 0x24b4f5853d18a2348151c74559874d03faadbaa4ca4408949027d55afc951ba9e834a66dd5253d9491aa689491e978ead494892a628d5853d9a8c38eacc2d63aa708f5589723d661f5460fb2553af498ab24aa9426ac1136c5468dd1f4cf29cbf26ab54082490a60ac35922a556ca9ece4869ba79156428f26f9165aa254a294c72d5aa1174d94acf027134aa8e4a5c9b04494c14497907d92a24449a6b223ab88a779072c54f6724e47add0c59c9394d6b2a4c557aa1))))))
(br 146
(br 104 (br 106 (k 4 7 0x8aa7298ab44e942bf2524dad4b9) (br 154 (k 6 10 0x151204a4a746097e245465996b29252669441fd9d2ce525d09da489d94a727504bab4b526cbf28e5269) (br 148 (k 7 15 0x11f4342049d4890e3999a8d102a3954868935998c3a873334a7922618e75946887408b33768f51139868b225e3e14e8d11ab5376629b069264488e666a349b1fdd7133c5498de2757d408cf2fd4faca8f431435698e5a97233d670b) (k 5 11 0x9951c9dd253110d1ccc7a8a923c9124e88798ea2973515253d275335913a81)))) (br 69 (k 0 0 0x0) (br 148 (k 7 14 0x12b42c8593625e86a8da4a8d344da8731262b3346b3a3e0fa239666906d1f4684c6b28d51c81a88a32767f47cacd46f617a46d644991a9cdf46fa049cd1e86234ab2f446acca30fa6697aa70d44103e9fd7a28c972cd1a6507f5596651b745e9952453146891262692aab66a2729ea9ea8a8681286998a656b361fe56934d616c1) (k 6 15 0xb307f33e8e9da2e5bccf2f6b214f51d1e2f8fe6f99f0b315518e88dcccb0da4298be3eb1e6ac13542fd619a951315355863a13662c757331))))
(br 142 (br 148 (br 100 (k 5 9 0x9d3024a9828f93abdaa459d2b2e66217361a49bb511baa4a1a489730b) (k 7 15 0x25c9b12ea4d4485aa34d2cc25ca33f937311ba988a4d44711ba81244a591fafcc440922c0a6285f5c48aa237663c5499612442d526679ba46cc481c786ea04868d2911ba46cc551ac85e4c3a6b433104a9661b5a8a2dc9baafd849d4e4ab8d29cd468ea9098a7ab5292c2a7a51374fe0b3aba733d5261619a3eb746e9454954841224710fa4aa3f492a28fcc51ac1)) (k 8 15 0xb08a55c497409430b31459a9b5112e564a3ab35f1124aa7ab50d55ae952d2565fa855257d362cc5a943a1136674e2a52c295d1c95d66a251cab62cc462a6a31535ac8b23748d28552142acaa4c55c84c51b6d1425cc2c29c9633e8e40b146eada8a98b359c8b931c1c8dd40d845ca625b53d4c4ddb0ce545a893537d4d0cf2fe8e42d269ace692c122c5358a868993553950862ce7224d4a6d26b240857e36a2d24dd6089ea7695a5aa91175250d68cb385ce4a49ba9ecd6c20874ad24a4ae4812af45a884ed4e4999e6353da68d58b89ec34d5d2aa4a68e2b2b6a2357326a7a44d7cb908f5494e50966285729bb149bac33512b2e5674d6c2a4d4662c9)) (br 138 (k 8 15 0x51d3526b312a255d6135662388712c2aaab47d9bedd255824c4712aa98aea51d35a4b0512152fb37c30692bc92aaad3d221c4911bac14cca442c4e9ab3548891c88c226acaacb7535499508a31a4c32958155c619c850d25824d5571434911ba49bac1ac9574e6a23551b315514d54798949434dd4c652c912b8587f31e6a28447d5a53952d526485b26924d4669aaa694d4cd26c224e96d353526ec9a8893b5493b242a5aa64cd6622a43755a63982599526912d49a8ebea645a52d5697ed512298b2652d1) (k 8 15 0xb353457d3654a4f315249894ad50b0b3cdd4087d1a4e20dd4d99b5752d4316acc872cfc9e62131618e69351c618e759336a2584df2b2c7a8f4d0815ab4ab488255d4346cc44aacd2257d4b5454349c48a56972cd732909dcb44f532bace6b2096a39269d2e4754f495a4e8fd449ea4e9bae29ca969a45d71514a2ae2288ae8f3592a53946d36620ba4093949e8e8bcc5aa37d390693f9225cd3448887ab4bf29ca34694349c49a8e40d7d6b3109b3f8b68793a5197e5ab3c5a932dd132172933a94351d5743cd2b394b44a1854d5e8e26293d1c54a4f539c87da2f315a69a24f895c4abd954d4e6c229a9e98ab2cc6b22fccf17e67d7c87aaf43315399d8a38585fcc44e6633b42e9225aaba169394c4894349e629517e5ca1693dc652c9)))))))))
  · exact (br 129
(br 95
(k 7 14 0xd92e457d4f9d88d92a6ea32628c868cde8251c6c5ec539ba969f93133e3646d471108dc44ff6299a5cab4a9973296c5a6d6b9fa2a4fd152954d62e764c51549e36b714558e6eb9a9e4dea6bd8d664916b5894cde965355345636df)
(br 125
(k 6 13 0x2d2a292753db33913f51d379ca8c93adcaca624fd4d2b53126259ade4e40529968c92e63b2f1b266c94324b13fa0a4e69aa0a3a27a62378d94c65e1a2569bc4f57edf1b)
(br 89
(k 7 14 0x4d8f75b07b5cefeb733caf17326cab62cee1bf5b2f95bbf94f3f222b9d2c4fcaf889275b9bf4724a569be2336b35b16a5936ad84c95b6b14caf5fe4e2be8f4f06b0eca5a2c56aad8a37eda18a8b57ce222c3b2ad5253c8733d7f15abfaac8b93825afe8b5b8f72f03fbf8f61ee4a5690e2fe5f3389925aa92225495a9cc649494ab96f862d2e5f37)
(br 103 (k 0 0 0x0) (br 83 (br 151 (k 3 6 0x8aa9ec529ea94fcb7) (k 7 15 0x4d96d9da96b592d47525ad8a32b54d444d615a7b28f8e5375e28cad23a94adf465371616b358a63f2dc496d6c5ac67f12d546228ea4b5bbfcfc56a4aa693924a57a8e774f25aa69295054b4ee4abd888a767b62851c46333726eb7a831b)) (br 167 (k 4 6 0x22c8728cdf0ff338de519be9b) (br 77 (br 179 (k 5 10 0x125139494f6519be629733729a8e9be37adf1b2b73b) (br 185 (k 4 6 0x47488a72519bf370a6446b69c96f27) (k 7 15 0x1dc494ee2996eff37caf8df9fa765f0c52b64a64e72296675be22495113d87f4fcff518b93656f8d8ad14ab96fcdc56d4b7f8fe6feec8a9464fe225b96f8d9bfaf2769f8ff37d1b2f8568f72528d1120a88b7d1b9be8c9ba36a5ade4ddbe939ff97115535251466fc466e8da778b))) (k 5 11 0xdb57d192a4df0de19dfe3da5e1fd4643b45011629517655ae44fc7b55976c5))))))))
(br 125
(br 141
(br 95 (k 5 9 0x23a90a4ea52729ea828ea4a90d3450d538ba3b3123315) (k 8 15 0x26f5914e3ba956b324ad96e4b947324b754e9a2de622f0c92de622dd2e3d93cada6ebda8ea98d125468ac34d2729ba9497aee8ea24a9cc515af897a95774573e58519346fe5f26e92a4e45e628e882a3ac72629ca4f1723b6754ebe5351547531e794747517df9670a3a151563acf5fd78a55a515cf93749d4758d5328eb3a2ea9dff1e1ec975b4a55a51d514a9a6eafcc65e7f0cd566825a60a8e8a52a74d2a731978fe6f))
(br 151
(br 89 (br 91 (k 5 11 0x2c4b94b93a5497c4999c6329c7b06319ef625c5625c91324b683) (br 86 (k 4 8 0xa590a2195f931a37d2c525) (k 7 15 0x2c443a4e8e85ca45214071a4a54549d1da5927466c21535910f2758a645288949d1d12290a038d07313d062fd843464f4b4c99ca596223a754c8b1c99c41dc893469624f4b1cec27b1b2365fa13c8725caf93a628ea14264894758a469fb2505b1a254a5ca721c3f3a89d2d4a92fb7e3151d12f27bea4acb))) (br 159 (k 7 15 0x8cb14d12b45c95a4189e5ed0e37b2c32464aa59632cb128da24e519569dc2a5966891956f1c4197632cb94b85c316c2c295a8cb269e8666694b54e621dc892b676a2a9c659a219b2666a620f6872ee4e196c9174a51f9415b475494cd4b894c9d8b19a92cc431492c986666d64fe232c986666d656d53a8b7f15268972162a6a43592e73b51532929fa5f) (k 7 14 0x771f41bd96832248cae4a73f4ad159524d94665a8e89ec6501163499387ed0525476965650546527476735b06c9fb5947541a5865ca549938fd9c88ea9f7b1726594edb2e78f9086cdec6cb6d17a286591253c855d52d45a9d34a5959535054a490c752e29a8bd6545474f615b6152d8d5294f44da40c6d15b8a5a72a9404b9345964855d515467e8fd5155b31)))
(br 155 (k 6 11 0x57caf4fcafa869f93f454fe2ccd15793f53c6f2bd47395344fe529cad64a515a6ab4af95f1ecbe57a7f2513f3fa964fcdecb) (br 139 (k 7 13 0x1b2638c529cadbf8c73650a0ff930bf7f3393f49d3b3dce42537f2fa52cfd4f29eaf2fd5b43053cfd3b9c89ca7ea8cc53b4a686a32522bca32fe026cc945067eb4941ada9a49d5b6494afd10e538d12e4c929c9e4c45496b3f27f9f1399fa877f2f848a94ad2d4a72ac1b6869da8d7ecb) (br 159 (k 6 15 0xcb03bafe5faa2a92acb32e59632d5a9cca52541493857d2754652908a968d8539658a8c85294b546568589932928252cc46299664c84b0963277e9272b69a4a64b3b) (br 161 (k 6 15 0x14f0e36f2fc31d5353cde2f8fe5797e17ea7d36ceaf8b7bbc84aca9b252629cca436ede579a35fa9f27) (br 163 (k 5 11 0x63dbc51d3cbf0ee2d6772dc6368cb35f89ea78df27) (k 7 15 0x13932c25ca59edfa5b8bf65a73291971d49429b67d7a4e129505fa9ca3a92cc4892944a4c792c56be344c529c32c6592aa2a9c776d98e29ea609b90a3b4db39bd5fb784851da6d9d535f88ac855d15e4298e6c8bf5195b3926294bf69f3b))))))))
(br 141
(br 95
(br 138 (k 4 6 0x9ca628bb24a0b44a0a3f19) (br 103 (k 5 8 0x19a8eac7a362c4962e3baa7430f622d8f5195b371525696acb) (k 7 15 0x146c92c4aca72d10d12456e7eb648c922548a3648c988911565212ce9bce69a1fb194e726a519234446a3a88b6445b269a7b232888d12c5211628fce511a6a2490a224842bf394dd8b4eaca9ed656d123454754a4456d47513690b1d9e768b95f29b1145ea628288d4efe064dbea7412a6bfc44a691a6c9628899317a1943939114ec88d9cb3a968cabea0e3e6f31)))
(br 101 (br 103 (k 5 9 0xc52755238c4488a053b4842351643d524f5155195ad1) (k 7 15 0x3451920b394444bab29c89eb2642485a237c5f88d345c9924e492a7b595b48ca22aad151d4bda4888a0cf4a0a0b19282d125eb1a8a8ea4e8fc44a2ce4a34952f5b047d365b953416887ed05921fab926481244c9908b4ab293cbd0f8c893c7c4ecbcdf88a941a46fc6462aa622908a52354d445a22fe2deb69b89242a4b415351d5c8a329c5f29488c64bc8ead14f593312822453164941325a315)) (br 143 (k 6 12 0x4b94548537a6c45414ed150a32c4b7a2aee1de4e9d93b49e4ad115359e8a9d888a5cb38c6d19b67b4558aa720a46682938d11dc9b224a59dae44be229ca328aa76ad) (br 83 (br 135 (k 3 4 0x14328697cc54d) (br 151 (k 5 9 0x20d8b36da314d4deb2b18ea5ec88c5d6d54d1dbe96e5ed9b5b) (k 7 15 0x27652e349dd956fa1b762768badf43d78a0a0a9dd0dbb26f2ec5898a4a9cd0505476b62337b2776718cdb9bd7c9daa6146d12b6864a9712566e6f1054744151db3b26bea4a7fad95ba5858cff4144505a19159badf7f))) (br 77 (k 7 15 0x37ccf43c1bd6f43eda41a4a294b128c2354a4c98a58952cf5be6ed123228e93b3e22ad12d50d8e1d8c6bda2e1797b68d176fb1e4dd17b7a1eb929a9894745e866fade87d9c445314959e11acf6898a5cade344a6a4a2e68298a2e8ed7c56545afe7cbe1525d96f11264ad2e5bf5b) (k 7 12 0x2a4b12ecab0ed43132295621fd431bd46d11622a4ab2c66e1fcc71bc528de87d0c214991be8687ac4b768a0c20d199ba5425f37989522863f8be9799f3788833e2282cde32ad28256d8d596be1fcb71f89e37ade879416f94d1bf5b4c43b98e6da942b5064397e6eb9))))))
(br 109
(br 157
(k 6 10 0x3f4b72949d3644ba2a44a626c992c50a7979431fc9b5196e214a352a62b9292449492250598a7249d7294ab45298a949774c5152be8fa9ca5648c94c45f29572cb)
(br 169
(k 7 15 0x5b4446da2dd2257d4d4a54f4f16fb69228adcc1bd92888a580972cb172628af599be1bd973719653a6f4b2f6263214b54597d0c5b5325b8ea3259694a6f471fa9ba96a3888a9b2fa1bfc598b396aba4b53d56e8a66a2a28cad7fc7c65d6612e6f8df5b90eb3a78b39b8b38f852a2b1f4dd972729e8facf0f)
(br 161
(br 143 (k 6 12 0x14f5142b64e7b0915369ec2adabbab666a4e890b728d7256996a524e535851225ad154fa585637c2b3ff26b3) (br 139 (k 5 11 0x49cc75165e2f9bead262b91312795e4e4af3f8cba9f4b97a9ca7a6c24f7b29d4b28e5ecb) (br 147 (k 6 12 0x589764e91956a0c9b131295064dae4338ee2dd2e69c3b53d6f279615dd4b18c6b214975797b64c64a5caf7f82d4b74c93a52ae4af6facc4c622649725b9beb78b937cfecb) (br 127 (k 5 7 0x92a5296a8c96d2d6328a3aa9a9482dacca32965a29e972f) (k 7 15 0x8c992df1bea69bc4655aaf1632c769294a3947b1d3461561b7db459d3caca9b31908614fd5654f4c4b79492956e4ab31312de5256d3188a9c809925cb2e9629b21594b4a6311a2862d690ed6652d3d4556e5b2f)))))
(br 177 (k 6 11 0x2328ab7caf272a69fb2f0fd97d2cff025caf979beb3ad95b4e66e2b6df1fd972709b47527adc5c65a5f0f) (br 181 (k 6 14 0x23a7fce52d23e7fcdd3d24a1931d53cff8fd2d4722219a3d96e438fe4b90dab22264a2cbbadc9cc9ad28a862972a7146cb4dc1dc9721aceb6444d922a93d6f2a3251d3a8a7a4f5bafcbd0f) (br 185 (k 6 13 0x1412cc65cdd47172659667ecbd1706c992fd0854b9be264ad3bb141cd626c972b7978c59ba2e10eb32b459b14b78f8df2dd3643c2b58a5c96f2f4dd974b) (br 189 (k 6 15 0x9790e5466e87acca70df9ba2e9b59c4be2280b2c0c9968b329d71a5a9b590a731d37968eaaeae2a6d3d1d979fe2e4ad25e8cb2c9b8b95925f4920489166c92c4b9091515664da6f193664f5b) (br 193 (k 6 12 0x23aafce5154b46fa9e579465dcdc6fa9e579454a54f4763e7ed2c9b946ff196a5d1cada9e98c5c37d664d91f26cb90dfa5aceb72723f0f) (br 197 (k 6 12 0x1773751c5651153e5b2f25a8ea7a949fe98a8e25d1f0ef4f16ecb978cb47e1e172476b64a57168d7fa7cbd66545a35b66f4b) (br 201 (k 6 13 0x1158fa8e93a6c0e72f43e9ea3acc8fb2c476729692d93a8e1b2972d4af52c1315a8ca9c53a0c7f98f4f23b1f978a0a62a732e2f5b) (k 7 15 0x25b1f23eff1973745c9c9fa968b393cbd470b156a3e4d901325968b0c965eac9ba8e32e5ea30b15697253aec4590e8f972141bfb2ed9cbc474ee4396f1f43c97d3ca898a93cdd662b6afcbc97bf4b753888b7c671112e63ea3a4eb74d8df47d2f262811664b93a5294ec92524f662b9122ac97298c059625ecdab68aa8eb4a1e8facc93cdc5ba9c5ba1e9b23e5853d64a025cb2f474b)))))))))))
(br 157
(br 101
(br 100 (br 152 (k 4 9 0x8358ee6a5ab6a1cbcd78be53a9aa1c3d37) (br 148 (k 4 7 0x43cb09fa93a3eb3cfd15) (k 6 15 0x14b8fa4e8ed842fd3d5ad2f50e3e8ba2a56cbf43d6796a3a9bd04a1b44a29467ece42a71f2fb61a68bf47d679fa2b21))) (br 92 (k 6 10 0x8fb16b3cfc4ba0a8ed6c4151d4bd34a0ab63a8b5a6a3a6d2b25ba8f3112d80a622d6429c8b5a6d5f4e5434bcb72a682a5) (br 104 (k 6 9 0x8d5552d5045295b052b29694a4860a294b7a0a645469ab0ab29889929682a92833919e8aa6228d3f4c6b2a396f29) (br 144 (k 3 4 0x1329ca94c5) (k 6 15 0x4a4106a5a091a82931a680a373b0a828facf3f33d314dd1594aa44fd1594a44aca8e5ba2a22aa6cbc528bf1743c4094b1f4a60299)))))
(br 95 (k 5 11 0x8bd0ca1ad6518f7252b40f76718ca4d4ccdcfd43454a58fa62b7) (br 155 (k 5 8 0x17219f2956d0c28da24a9724558a4a55b2f262a6a828ea5325) (k 8 15 0xbb92f43ccf18c4f19317d79772f9174d92f31c7f57ccf26d173bd0d67143879215765f4f29e16e549fa3b1acab03b2ac5b17d6cbb58e5e0a9d353190a5a8ba8b2fa194328c7fb38fd2634387a9c2dd214a456e8627afd57e5e5196ec91469e912d95c99a4059749c56cb929d6f39273610a5324b79cb2eafa8c56d465bd0c5bb2ea1cbc57d43a0a532568850d929912eadb462eea6458f654e2a1929cdbd859fadc4859232562fd6285c952d152431e9b394a55b1f))))
(br 161
(br 93
(k 6 13 0x88a0c13c654192651ac467aa41325493adf31d0647d464bae40de58ab4c741a3f011625488bb7d729b19254a02a72223a97d24eb745cdf3f592809720be8f9ec53a5c8926d32c5)
(br 101
(br 147 (br 158 (k 4 7 0x1054a4c91927b08c59a2e9f93c64a9a65) (br 54 (k 4 11 0xac96ac4a0290a6539132a6d24b932505) (br 184 (k 5 12 0x5aa5c3711ca593c4b8fcb712f1f0f67f37cbf1326890acf) (k 6 15 0x66c5999f7b5ac98d2c222911fcb54e52948532409494a602245a2245725f4b764e94888adcbeb2a994aa38d12a60a3a82ff473f4c48faccdf948a51ec978b911234a51a3294159e39)))) (br 143 (k 5 8 0x97a2ea98a6c467f45088a5cdf5988c8d23fca54d5ae7f63) (br 139 (k 6 11 0x232ceaa2b8a962233f5754b978bf33cdf92a7359233452caa0a52a694d346b25362225262a7b3f575454e59331) (k 7 15 0xa3a223dcc494d348cabe6fa94cf0ed7b18ca694a67af7530cf42a9653acc33e222fa929dcd146642ae84c566adc4458cb559ca46368c4a54daca8b7ba594596cbc31b194f6b2b28b2ac6a8aee9933e22a6819361d19becaa232f12f64cc4b7334caa965a54b54ccab22b4a977b57d7f97a7b595de533f0b313c6368e5e9ea7e0ad59a7f2f9892f4c5415163220a9fcc54596a4b0f))))
(br 77
(br 139 (k 6 10 0xa5ab64c69a6fd6437ccd1bf5994a7292a4f7d26237cbf1ee4ea518e8f8adcfcfe56d7b28d9e28d7f11) (br 135 (k 4 10 0x5ae9e67ac698d055953490c14ff) (br 143 (k 6 13 0x504244532db26b197e1592e505beb318c4e46388a8294b1c0a7245b254c4549a6aca53d770dfcdd8e533f) (br 147 (k 6 11 0xdf8294f2fd9e3a911a68cf1bebf344b9948379bf377fcfc988f64b99e9f98c2b5feb7a9e379be528854b8f6771293fd472ddbe24a67254475f99eb3) (br 155 (br 165 (k 3 5 0xb79bf294b525) (k 6 15 0x56cc772d9b1453fcdf5ad5b9f8763b8c663a8c4a4ff66e7e1d98e29b3f2ccc76ef262b1be7f97e4454d4a67e5b14144632908af9bf3f17eaf9bf9b6ee53632528cac690a8b7b)) (k 3 5 0x689bf291b32d29b25))))))
(br 165
(br 53
(br 83 (k 5 9 0x7d2e4a5132568a252a443896e731b2ba846b453245d8a850c6af192cd) (br 87 (k 3 5 0x979929ba1eb3) (k 5 15 0x7b1d58a499922b4936381ce5e27ade8fa9e42a6493202ad3b8936faccbf07b5997eb7)))
(br 37
(k 7 15 0x56cfe5e5ad255bcaf4be6e878ad4f539223258ba9c29e2e31a7f1f2729892f53e524a64a56894cbd4f5de22579be2632f9f897a4adf8ae7711d4f2d71f2bcdf93857c44ad37e6e4c52587acc22f11494f6339413fd6e569bebf)
(br 21
(k 6 11 0x429fa27ed14f4f656a9c46a2225ca531d0a1c4af499be568ce23e87b453d2b4f6b3126345252b4f6bf)
(br 13 (k 5 12 0xc59face8b8c610f9f8c68bb45013d95aa708b87fb44c93365e5b539267715b3714abf) (br 5 (br 95 (k 3 6 0x94c9c59cdd413fd17) (br 47 (k 2 2 0x2b537) (br 155 (k 4 7 0x3f3b8ae3987b579beb3) (k 5 15 0x2b427866318e65b9264b92f25d458fa9e579be9f827c7d4f4bc972bcdf9392f4f5314961eb3)))) (br 95 (k 4 10 0x4a973290579ee22569bf3714f94c7cff50517) (br 89 (k 7 15 0x14d2c65bca5410ee2f96e6f8ce3195e539250716c9be64e2d2e16e4d2d36b614e6444c929429e5292d656d58cc2d14f72f0e62396e4b89ea794d4a4978f95e6fc9c344c93d94e2fade1dc5729e3e24a7b5bd5e6fcdc98a4b0f) (k 6 14 0x4a52d4951f43e7e43d1fdb86898b3f2790fbd90fb38c519a629ee2ea7039cfc6353cdc3d94a5c842cbd1725e0e72f47c4f8b96d4e9b92677))))))))
(br 173
(br 53 (k 5 9 0x59f56c3a0c569dc4e75666b6ec3a9c59a6e31d473b8ff53decace4ca3) (br 81 (k 3 5 0x3da5ea71a264c5d1f) (br 37 (k 6 11 0x47c6896633ca72bc7f56d8c4196653dec162ad2e506238833b85a9fe7719c47d6e889fa33a5cdf26eaf5991715d9f99a96cbd4e5b) (br 29 (k 6 10 0xff2bd3717c44a328097268c7c7e95a5ba9c5694e770f618c5711d5e1677f65d674b8be3b94f7b166539fa569bf63) (br 189 (k 6 12 0x24e96857b464a9b9128092a4651156972830972bd6f4fccf37e4e325479b9274dd257facc92a5aa7) (k 7 15 0x47d174bc7fa3f3f06c96a7719c972bd664fd7f68ca9ddd072722f870972bc5b15263962ad22e97a7b01344b9418838f9173fd2f5388fdf55159d8c29cb326622978b32e5fa4bc5398e7b2bcb3569be1309f98eb396d060ad2da0cee27e96cbd175383fcaf37cb7272831f59eac2bca525433ab4c72dd0620467122428daad294c716a52a5cee294952156147cb731c67598b3a2e7f1b27ea5d4f93))))))
(br 181 (br 45 (k 6 9 0x7fb44ad9f91f3ba9c97a4e31ca7494b78f8c97facc6c992bf04ea6aee62c6d9f9122dcc719c4c95a7729d666b) (k 7 15 0x6798eb31fc970ff31d677b1639f8ee5992ea72fc9f8a719ccf5993f5f9cc344ad5397ea310559912bd8b32247bb4aee444ff4bc759f92747e9a67853567274bd0f47f564fd4d33d466b27e31ca719d661cd4d13c4994ed5acca347cd64fd7e2b25e3fdab58d668f8ee47c7729c7328ccf358ec29ad12fe7e8f89e2fd635ec6733d6643ece14f7b25cee15a6fc157124f4d29a9feaccf28cd64b)) (k 7 12 0x4895228b2f45d0f68a024a892abc56532ad2dd8a830b0da4accfd4d9793f5361e9b9194a62ea70a99784fd0a63cbd25aca6e4a5257fa8a2bc3711c2499c771d5252de4eb30cd364a9294c9939fe4962ebf)))))))
(br 104 (k 5 10 0x13a5295a4c5455b97b54cbc26ca96350faca8b1725f3728b1f0bfbda8b27) (br 128 (k 6 12 0x2f7294142658a5694a314a54097254cbc979529ca7a94c5c3f68b1f0ee4b8ada627721dbedf8dfc7843b7c3fbf97f68ebe5fa3f27) (br 92 (k 4 7 0x5bd047ea4e49d5f2b65f311664ba83291fb39) (br 100 (k 7 14 0xb321ca6a7e2fa625a94a17c675990e47c25c4baa4b559aa72f45d2729d845393949d372c28fc3d6624f619f8da24e9bacee68a99412e4ab155f29ca52f65aaa65e9b93f0dd551526fdcd97939dca0a633d116bf) (k 7 15 0x49ca0c7559414a8a3434856a1d712ae922ef493365218a52a44348de458fa4694ab525aa0bf55224ea94a4e31125e93a6e49c94cbe2331117548aca3a93aee4de62a994a05390a72dd2238902a8a8217f9fc9d3717c29cb717c6d5ccadad862d6d2e529279fcbcb69371f88a7299)))))))))))
  · exact (br 101
(br 102
(br 92 (br 75 (k 6 15 0x2eec2cac3b1dd172526acfd311774c4d5958ab3ba2fb32563567e8be8c4c9565be4c4168a3689eb68c548d4c4086ad4d6e831054c8914c652409ab4312b3ed0b3f892ca519345224a61e93) (k 7 13 0x282a4a72991d56515d49a8e546b24396e93ca4a5c74d508147505355365095a474d5414a2354a92b4569446a1d4b71265121cc44c96eb2a3a6a91d41428d8d5350e635b132b28a198891254a12663a4c5aa6d)) (br 104 (k 7 14 0xda1d493ca5ba54d4324d2e8aa641e5ba4ba044a4756eab64ba141d5154c9154c652912e653837a0c9122c8f29ea66950ba1a94b990eb1911414a521ea644565204b18a24ba4f294149ca22a54c515498948929920505444a6ad03aa76dd1445f455325295ac711920c5526ca952a52294a924d6ebf) (br 136 (br 84 (k 4 6 0x12e42cf652a44858dc4ba627f) (br 76 (k 6 10 0x2ceada6e29cb7a1943a991d49e9624c5d94f433dcfc2b4ab4885b58e8a1d4da14c77284ab2b4fe970733090620c933a93aa5) (k 6 15 0x51354a52926a91d5449d174758c8925a5634c6524654a91232a4a52529842acb79f92e529a42ed427107b5593a2dd4e5f95a528a5509e43f892368f29c89b274c52fcb72952281))) (br 80 (k 5 9 0xdb3f4549710b49ac6506a6a1906a513d20d4b1d12ec693b05) (k 7 15 0xa0a629da867f102989244b52eb48f68aa62911419da570f23a474ea8294a174a54144541d22b51316b2612a293ca44aea27dc748e9048edc40c2dd5dcac9536326d565d96e2a4a8d651d5158a54c54d8d4320d042dca9a0ae28e9c53214795a4e9b91597a2e4dea22dcc5a092d4dca537541b8a643a89fa2aad49c414ca63292ea388959cc8324cfb4cc752319)))))
(br 92
(br 89
(br 147 (k 6 12 0x99a1a972f1d50b10aa5d34a3a9aa5a5ec947c8ca7292c742d53d47a3e95c1450d4d42cfb5e4df489fb29) (k 8 15 0x25f4b68c42d3252b1c8547c9588fd995997a3e87159414c9959f613264cfe179f0a5a5264d665e2954552dbe878a197e178b1454fe566f94b87a3f7713949682b8921a683989643cbd4d2330b06d1f53243aef4109d315328c9a6b252d7747d925151982db44fe6e4165618a54993599790f2a4fd94a3f6318b49ab26d96e4394d23341528fb648b53ee0b310992d48fd04df496562a4b7a58a096b3f4948f8592f4ddf71d))
(br 82
(br 81 (k 7 11 0x6fa6c7eafcad1327dc6426cbf46662275a22764247d2f80db487a2e9da5e1a3313253948501466db99286475634c53f8c88ba1f3b36d1b4d82d6765724c9e9d5525bd7f4fd5f37e1741037b190b46d365450e43e7757) (br 73 (br 147 (k 4 6 0x9791e8fdb44056a7ea424f11e8f97f2b) (br 142 (k 3 5 0x9b2a5193ed0b) (br 152 (k 5 9 0x2b4fb22e689f719544b518e5d96a9b29a38aa4fd) (k 7 15 0x95a5a52d0b50e8a9b2e2978fd42e8b9f09957cdb39985217594d90e1066dabf59c097350f5e51553d09394b727b323e97e2c8d89936e568fddcb8a3297919544fd42d5327343a2db49fa1e42e5697a3f63)))) (br 65 (k 7 13 0x3462790d1f1649b0723f60213c776cda354e7a8512e6f9f6790921f61e7eaa48fa5e4bd01574de2b4bf3e89ec6d0b6f86f405327daec409423885b43d0a3c842d5d0f255527511ecc89e2a89e872451564f1650a3c8bf5d9ac344bf2c90f3f50a4663e37d369d) (k 7 15 0xb2a590a5f96e4d90e9d21e7eb063ca8226d8e549845f872278bfa09ac42d0ebb10a5a97749c6b2652e2da26656a0a5ca9214e66397e1cd7625d6e09b4c9cd310e72736d1f4311e26c7d2164d8aa2ba5c7937c8511ea91d4439369d0ae1dd0ebb39d8c16e939b69d47952559193f53d11f2b8614ccad2f53))))
(br 75
(br 81 (k 5 12 0x11d264c908fd7e768d963a1a32859524dd0426e2e1d89b3be644993691) (br 161 (k 6 15 0x64a043e9f6b70595146f52d6d256a2ddce6c58739390bb191f2157756e765da644ec1b21e3309eb2314d54082d8fe991a5924ad3f5ba0c1cd6dc5aee575414c6c64168a4fd6f47e4e93) (br 169 (k 6 12 0x912a49d25e535be8fcac37a3f192573d25eafa4e52c851bc7f4fcdf2face1658b58c8552d45bf94c264812dc5a1bf2b344b22650a8fa0c4fd5f2face4bd3fbfa3e93) (br 73 (br 177 (k 4 8 0x214ad8caa293cad4b0bf0b) (br 209 (k 2 3 0xfb42d31) (k 6 15 0xbe3990e938a61be8e97a2f2b5ac57d1f9390f4b27e97bec9fadf0b087a593f59df685f0c52c6f3990e9395fbba3fb3))) (k 7 15 0x20542c907d218530ccb24ad3f45cdea5a6495a7eb725e6faac37a968713b4bc4b1beab42e562570f42ca15471e1d8c9b38ef6318d58c9b52d315de568b9312ac9b3becc9582face8f9373b66cb3aae7e57e2fa3037ced9b42d324fd6e55885a64bfaad671dec7930649022bcec330660d8af0b4c85926d7f47d0e4fd6e83)))))
(br 54
(br 152 (k 5 10 0x28725214711365a95a5596ed512d504b56ad645ad3421ebe38a325bc745090e489195196ec9) (br 173 (k 4 7 0x133595954d27293b54c92331d) (br 180 (k 4 7 0x1fd335953490a92c93545da969ca331d) (br 187 (k 5 9 0x1635655350c832825ad34a0a929cb54479225a92a50b251d) (br 194 (k 5 9 0x12f5156d15350ca34cd64a0b54a2b24a0a729da971d0b54c901288ba3aa828e9934d) (k 8 15 0x938a25aa64750db5ae774123ea5b249096a64c742c76b9d8a9946a1a66b22d69a205472dd5949daa2ec9da8cb76492b52e3b3f29a4e4b5d0450c512d5325b9934d9d94d9389d921466573f8ef2caca9a6aa4e5363bbd085a04ad51ec69d9f60e687ced633eee623e87cecfb51927a18938a25aa647527741474c9a6ebc2acc921c83b193b47483b98d5a989ccecfb5191d32483192a323b7354e9ba122e525734ae76276992dc753269a564c91934dc588093a991d4a6b26da485374651f24264a3f4db194d3264e484c920ca34663b93))))))
(br 152 (k 8 13 0x11d41463976a12dc479265f96ea905924b4b94a3a2d5aaab126ad1fac68ad4674658d3b21cde63a8c6a90e6496e1fcbb2852609149a6d6a29a3ece2932dcdf5486aa4c915697c31d06a18e636cc931d4631cbb2d4a92b4be1907f4a875519261cc93bb8bb24cde63854a4cb52b4499b62fd6e6fa6cbe2716ea58de638c92dca95f8a9c286faa6568c9a22a4b741469534d5568931264396e629aa9b2d449922ad324be3512624d565693b5183f97650a4cc92dc4990264ad4535265baa482ab4be43) (br 100 (k 4 7 0xdf2ec344b28fa965ba74b5) (k 6 15 0x9cd3451cb748ca4274b52ecc726d3254d0e5b8b52a4992dd0255d2fa09436ad64265365f850a0d535b90f3b093a66b2a6d145051995ab69da971d)))))))
(br 142
(br 100 (k 8 15 0x152912743746d48a9ca12fcbb16a4c9425f94e5b8a9274b72d52293097126915498a122a95f9733ed6e8311a5b9325494b4ad0b25e85a6efb23d22b308324d524e98a5a8935b891599a429d526f93aa313a3f92e5384b9164edcd6e5993b43cb35485f91649aa4a327454a9c53b142f94287acc5994eb7489cc1064baeee65f94e07741a324baec8f2fca7b18a6932a933ca72fd264653d274bf5196a5349933d66a52329392760c71234a35a8508a76320c8b628dd47c62abe93d2cdb11e9bbed6687) (br 144 (k 4 8 0x11b36c3ecb55a4b2349654f4c54ca72a1) (k 7 15 0xb30b72c92b50a947114a8136c97bec2cca595a16515417da4429656dd13f52a6e4886fcfd2f4dd41959f6a914593a7e4fd279b8b9ac36313f5164e97a4c29539284a9b9ac2b3a594114b2f14a67cde36535b711147506567d83155248c6d3f36e23314ec146811f73114145e964fe167da769124e9b957959311cc97a5a7651a6d5329)))
(br 147
(br 77
(k 7 15 0x117121529aa82a5231ced1156c8bc2d1b52c2fc8adce96cba3eb59b6858bf47d3f52e5652cdb65c8bcaf46930bb575324a5be122ad688db2166da3695a4c959ba4b94d6b6309929a67a4d5a6e841afc9952883244fd2fd52265766293f2fd6e1b47b3743d8da52a4d6b43)
(br 67
(br 89 (k 6 15 0xb5cbc42a3c57cb9cfd7788911989a24c55964868ad4fd94a9a82d2c4452f48ada8ad4c52d6354cbedb4ac479a30b) (br 49 (k 3 5 0x1324992ab5132a1) (br 57 (k 3 4 0xcf64932bb) (br 65 (k 4 6 0x8fab43ed92569214caecab) (br 177 (k 5 11 0x2d4ab4dc48a32689923a891324754e8fd2d4c95094a5d95693) (k 6 15 0x25c95324c5284ab0a9ab49988a426a898a2b4b4ae02216ad6890116ad14e93f454cf508912d54a648995d95693))))))
(br 62
(k 6 11 0x242a1202991329cb4445e62c92a42a5a23b97e5694bcc8ad2fcf711152264d14c5176484cab48bab2558f2b52a6221e4c9265aa0b59f92a55a5c7b0df9791e5592ab32eaa4acb314565291)
(br 57
(k 7 13 0x1113245092a6f9167d8c92fd1968c844fc4f4aee62ccb725e8623f2ba9d14a90b36490280952fd132499064591e324db2644e98c7b598a927449906a55f87dafc3f494df2652f1fc97558991eca9274a16285494a992fc42cea2fd26d14956e91)
(br 52
(br 72 (br 89 (k 5 12 0xb71ec4bd4b374ee458ce5b93c24cc53293a5f47c94a22374eedf19288a528f) (br 49 (k 4 6 0x16ea92649d0f66ead4ab) (br 161 (k 4 7 0xa51299f94a98a9a931a292a2e43) (k 6 15 0x5cc4cabf4b5acdb46d0b47d2b2628aecca3931a5ad66da1695e8c4b8569a28c97cbf65d1f4ad275305f8ef4b46cdb4ad276323c346a644529b98d13eec683)))) (k 5 8 0x5a97e56a4c429a25a94264952b31664095a6497e5595283))
(br 47 (br 82 (k 6 12 0xf6df22cfb5d91e50cfb5b8d137d7e83176a996a331116f99e338d61529d15cee324a94794b3ed16b30d14c992516723253997888accc92fcbb8c95293) (br 89 (k 5 8 0x4a4499754d0cb110ca62b24288ee751323a91a5ba748f) (k 6 15 0x409aa9325c8f152bf3149d106216d149a867da4ab7098a42772fca149ad4316d1b2ebfd2d1b42d2b49895a1693b9828a4cbfb18df496865dd295342762e45a4b1147c8541886ad))) (br 42 (k 7 12 0x9304f2aca94196649db45a8d12a6da390d1324a9419662a50149cac64a02409527b2f690c54528bfb188f9568ba5c68a0ea60c556a5c7f23cb52de862dcc60ee7f14a3bb7c94c7cbf498992944911cb70b797a164f37d1f23d6691) (br 37 (k 6 13 0xc92d479404812a4ac8f2286fb5e51737cd194a424a63225c9d2dcb52624bacd92286a9a772980849aeeb51b7174962291) (br 32 (k 7 11 0x1526496e8316e5592e2dd0631d4c5496a31d0c4b8f65b89e8f9be0f7712ac6d47acc9da162646d36c3db669d9b6830ce8637cd12d6c62fd2b13d15246a637c4e4ea45cbd1f2dc2d532649528f33d66a5) (br 72 (k 7 15 0x445291165b95647cab45d2e2fcab2dd07530bf34507630eecb96e2ff151ec9765c773f814da33386eb1dfc29552776f9114a57e8fa4c10652a5d5a5a96e1bead274a12944b94ab52dcbf49d0c549424e8a9375561ecdd5a98c928992352e5b89924cab4fc4a50b4c95f42e226d9311ed92529dc5299cb7278978f86d94a889ddbe314b78a2429d51eb3) (k 6 13 0x484b50bb2df6e2ec8f2a4b74c8a9c59b7430992175f49dcc2d527632565fd4c37c8b50901485322fda21dcbf648fb54a0c11e5bc0532889118c89ca14b5688b564847ad552b3)))))))))))
(br 152
(br 77
(br 128 (k 4 6 0x50c35682828b594cac95946498df5368717) (br 136 (k 4 8 0x9bc6c49d2c67925504cf9bd0d472873f1b717) (br 84 (k 4 7 0x29420d5195a96a1ca452a0a9ba3719) (br 140 (k 3 7 0x5098a4ad050524529) (k 5 15 0xa6a1e82a2f515953d1845a8645b8e6b23c846a0aad256b59494753672d1)))))
(br 67 (k 5 8 0x14319204d14055113b50bf480a528c91b4fd4b889196881ccb353b1449ad59291) (br 62 (k 6 10 0x46b2511404812caa1b4468a0288aa41d5a254adcfd0c93f8e21cd154683a94ec92ad5243d3b19290d0d6e15fb0aeac93574a075b0aeac935454c46da445fa91) (br 57 (k 7 14 0x6a91aa91aaa13745394663966d10755494e598d122ca4a9d6ec903aa9cdf649026d91ac5045d7c752ad47415178c877888a11dcbf2460212287a4319235922331757c6122cfb548693248dc64a72569dadc349398caa5a2a5) (br 52 (k 7 12 0xfb46c4ad4b49845e7ea62a32b59a865f0a9498a92148b4192b59ddc5a9f612e47aa48d68d8c51cec51a3616e52a0c6323695a4cb329a948ea59e2cbe45d3f43cbf2532bbb894b7c6f15a9597eb5344fbb18ab2fd1b22c8dd4d6350c688ee6328e7691) (k 8 15 0x4fcfb50d5318c959f68da1e93256539f6b31aa1459288a421f719544fd106afaa54a20cc940451b4441aa44a686549117ea32a898a911b8811667531459906a520d8c9f9f6a1aa62871743d1b498c65988890252b7c2d65e87a37a323687a5787574fbb19544fc82c3d17a194345ea67da360a325e3254b4511404c912b3ed0f94a9aa38689d50f97a2291b191b082a96566d9f763cf82d9774354d5b36c67caca0a231b2568dc3eee4b11a6a8a93465220ca312e5b9065197f436483ee0268992830a92d4bf2359268a8d4b3b07f22ca618aa72dcc62fcb741854a4264a04d54988f31d662fca92ecb723c5f9764796e83122688b554a4c50d192de5e7da7e29cd187acd4a5f))))))
(br 82 (br 157 (k 7 11 0x4ad2d46d2f0835b95a51a645faa4c0aa2969150e243cb7324ad1547d2dc48b5c7d2dbc8b750ca33f6b3011467e8831ccc728cbf689423f55339083ac8d29c8ab2d53230a67d0d534e49c9f655a0d4227ea69a5454bd39265a3210fd17651aa4a72d4bfa0a42c9) (br 100 (k 5 12 0x16f13d4b22ca309ca432b859fa4687522cee4867a584dd47e32bb0a323a86158aa46afcb5) (br 128 (k 4 6 0x16f2f4852d2865b9fa5054d16f59dea432b) (br 104 (k 5 6 0x2a25bd642456e4da645ba87392de4b9794f67319) (k 7 15 0x27a994e445e825444d1d53d508f22c24cd05791372a06930a43414b43ef4226a7aa1c495150521b2921374a8a6e9ea86b25cd63143531764ed0ca340c6442d17505818ca966fae2915348c885e844d9c88ca167523e97a436563485a3e8bd449d4c8a11858d274f216b4358d5313a8328d020b359124790e25b95a994652311))))) (k 6 11 0x2d4dd4144154dbcb1245d25ac915a4c0447e03394a467a3e96a0a25ccf949aaa90379028328d5a53952638875a94329d6ed1)))))))
(br 141
(br 92
(br 152
(br 142 (k 5 11 0x31d0f37c4ad3d65daa6e9b266aa431d4ac78bfac9935f1033ed7eada7a95adc818e24296ec5) (k 8 15 0x286b12869ed64d0b1e6db5428e869398ac918a6498e6d94616d793256e31ac2a8a81325be3ecbb28c9b3895f20cb115350d0241976c54289b26e95aa495adc2b36955eca43d63434f5aa57c5fadc5bab26dd0ca1b164b410a536dba5a9aa315921275f2a54333eb736cc518ac9a0d343f452aac9331cb736d03958bb37c93adcab28df62acc728e6f2f2de97abeb996f4da1e26d6516e4ddbd0fa195f50cc92064d956b72a57f3b))
(br 110 (br 140 (k 4 7 0x2dabbd05394b42746131565a0d1527) (br 144 (k 4 7 0x10b25c82ce4bb37c8f97f3b26e5fa571d) (k 5 15 0xbf2da2769d6857931451186823154258ce4a685bd1441cee82b4b448eb650f1926ca8349))) (br 82 (br 140 (k 4 5 0x2eec936c3452651b1d27) (br 144 (k 7 15 0x2727ed64acd356d0e2859fb6317e50cbfc2cec5ba171d29a9da3bcb0fdaca9ac5b02b68fdb190b8eef4b9b66d190bb189b2ecdba19415b55751ebca0a0a6496ba127250e76a6a3b9312b6a9926898f772162249d596b369) (k 5 10 0x6a9266d99236cc9b48c9a28c9518a363ce426e725ba862a45bce6b250503272a39da4ed1))) (k 7 13 0x324d12450535442e431d146ac8db176c9316422c5419c8912c5b228da2485393446ab65272431d449811c5694e4d1504a236cbf26cbb0fb37e429c9b268a24bf4d27268a824e4aca4e6cb4549465135b2d26294d2c51d356426f94149e3223e97aed0327cdf2dc8fa8c8f648933ec9f2c69da8cdf6889b42c9327cab2ed9a97))))
(br 142
(k 6 9 0x314a72d4fb16e93a162dc8762b24649ba9913ba098957cc5988c528e72a904dcc521204cba4e915f898a6c8762b644bd4e29c839b8a5cc54551d391473749d7f11)
(br 102
(k 7 12 0x264a142c2b29ca8ac54c9434114254c1428b1718a6ecec3c9ba54d056331206316869ba3e14254cc4972954e123312047b2a4cf5fc4437d2f539264457e0a9a0a644bc44308ea6e92e44c144c5594e56eb14d8a714eb731e1628297a0ab720abf7db445b98e2dd0b25ccf36cc72edba4eca0a2efb1aabb5fa1ec9)
(br 147
(br 67 (k 2 3 0x95b14fb) (br 82 (k 5 6 0x6899297c642d57e13da31117e67992958c93468b39) (br 62 (k 4 8 0x36cab1ba679525595a5a9769b) (k 7 15 0xbf20c4557e9320adf42cdb1115f96aab04e69abf33db22f267a2eb5b14df364d534467afe2217ea1c466217f11416329b082bed7e5ba166d888afd562628a9babf15255b3c3ed2b55b148a9bab72ed3673))))
(br 152 (br 77 (k 7 12 0xcf16ec5162549aa528ead11525b92a5298e489a319073a0a8633da22d4b1156c5538cf5693763cdf2accf5fc445295228246b14a711a5aa82d132681a96a1afe234d2b6af98aa194356e231709ba86d1486b21129cb44a9528629766aac49ca06d15b875355b33b) (br 67 (k 3 7 0x489dc8323ca73ecc5) (br 62 (k 4 7 0xc9444505a28ca224659237552a5) (k 8 15 0x14354d452947e95262a3268d0453cbd110d1a0a9a97a225528653a5e67a2e14e62a3268a1f414bd11b192c528a731412df653b4682192629a258d046e2448f88ddc28cab29567538ad22c52a8cab2ed7f3b0c72fd174bdf618a6a926a74dd2b375b616e5da0c8b24c8c96f0336d4a5f1065fa06499b62946898b414bd11b187dcbd17c582dcc72ae82fb446ee14655afe76691566796e29cdf1be518df81a457e0a98bafdf64ec374a14957e5396e58a8cfb6898a73)))) (k 7 11 0xdd132264a9a08a6d9d4347e7233eb2d12429c8f6218be44858afd6f1bd0f6eaee67b642fd925895a17ec98c8c5936bf8884e96a63a6c8b24c50d6e6496d5f98efb0e64ba8da22868f88350ca747e72b09434e54dacb4420c5fa3e9ba8d0b68c8676a5))))))
(br 129
(br 89
(br 103
(k 6 11 0x12f14fb591e3d9a723eb6959112d54b2718b15c6fa0d4b31252222989f5b24bca3648e652c74a7a3a2174f476d24648294ad13268a344c95a946af)
(br 100
(k 7 15 0x12925361284d1365410a97fa3a939793168a6cce44a5274c686ab8bb2c49fd2e5e25eaf4a49ba52adbfd1d4c47e29445cc44895e52a64925acbb10cb152c93a3b0b29893a2cd112748a8a52a3a992e9274753133c446e9b249e5ea584c686bfd854b4de227b21650d4d6e91d2bc87b089f58a8c88a9a4ad2f12c691ce3a116919392d49d574fd2f2fd7311658cadfe25e9128d72b7)
(br 93
(k 3 5 0x57972c5284b1)
(br 98
(k 6 15 0x4693f112c4ab29a9c847a64479ec8b26c732ae22089489531136539858fb97c9c1199386b1ee5f114c52213e916c9531d07514393a6e96a3a97a64892c455aa62224e88a64b168bfc4c962b911aaf)
(br 104
(br 127 (k 7 13 0xaca82df157a0a7f2524b372b4a0a7e564b195ce455e869fc442668a889559cc9ca0a732f45421d3672c88a2b9bad95b3d8ad37e573114392a6e3d854da4b1a44b5958912d447a6f574ad3f49e164ad1729) (br 147 (k 5 8 0x4dc94add4308f4d94a42d5f111b3390af88c94264a12b4b77d9172f) (br 152 (k 5 10 0x1be92a236d54452d0c5513648a349c9bf1917e26c4dca67e62e5eb7) (br 92 (br 162 (k 2 3 0xb14bd05) (br 177 (k 0 0 0x0) (br 182 (k 3 4 0x144871d505) (k 5 15 0x14151d2f2c5050489461cc2d192dd2f4c94a58a0b5915e6fa5e82e2c82e045b9bf77)))) (k 5 8 0xaca732b4b519216a69323a8912d526439394ad254be8aaf)))))
(k 4 7 0x22cb58e894c94a314eb75cb6444662a2a3adf))))))
(br 95
(br 157 (br 91 (k 6 15 0x92a564e54d62c96d0d2b36cc4314c93ee62af97c0b619a374189e398ff6728cab62cda137672fcfc4d99b15143534a36899aa5) (k 6 11 0x4b52913964a5267a9b4319e46a528e8cf51c948e89b235271445f9f92d4754a3262a67b54334cfbe9feb594aad)) (br 147 (k 5 10 0x1764591f1114a67ab46889b5ad2b2ecab9f94a67b5468895a6cab9f9539894ab7) (br 149 (k 6 14 0x11d0a1cc652a0a3a7f8d13244da0cbe192ff17c62a6d3f4769a52a2ab714d4fca545536334a54556e46b540a52dd72ab9899229531a091da69592bd854754d4545b9933194b7c15f313fe52ad) (br 161 (k 6 13 0x2ed4b075a0a2282abe67cb498a6e88a83191fea699f2527e2e5632bd8b28c831be9b2ee6252d7b4fcbb6689b7f99f29) (br 165 (k 5 7 0x26ca9e5e63112f72914f4c4d9a891d536da0df14d6b8ed9ebf3f) (br 159 (k 6 15 0x23a98a53734dc6fd8c37d9fb986fdcd374da9ea985c91a80952dfb1aacb9aa64b0d582a3a58e5220288b7d4f29d56a6e2c2e53147536a7aa6b196c6b15a6aaec92a9a94bec4767296a4b6b) (k 6 12 0x4152918d632e6cd94fa9ac6ab1aa66ee6a992c57d36d1ac641aa65b14d4a48912e2237ca755e2c4464a8ca537b14d4a6f6a99ac4c5453ff36a9898c44d5c5a2c519aabb)))))))
(br 83
(br 102 (k 7 14 0x4a49d9f60b94dcfd8f23e564c5194a686b70b5cad71506329894a829414f54952c95cc63a256a1a6e57b449fa62b932652df09fca686b68c93ed6e62cbc2c682988b194a3b2516e589254a52f15258cc4a55687b1b5254752f4c58b11) (br 98 (k 6 11 0xb136488916399069d9112c537312224451948c742c44ba64a988911132db2ed92475b22632b495114bda2ff2325894d37d3b64abc5b9014c962464bb2dd92b9) (br 93 (k 4 7 0x2e4518f68896ec93749b) (br 100 (k 6 11 0x2a45052946686aba8d4d0a3a18a354cbc3763a689fe2a50b5796a46441c2c7323a8ca8d72df2326889128c9317d72b71ff11) (br 109 (k 0 0 0x0) (br 110 (k 5 14 0xba9d9ff510e49d4c9263a94a8292f28c8f58b44b5) (br 111 (k 4 8 0x294a30994d8e64894ab72bc4c96e5194ab9) (k 7 15 0x25f1d25eb14144d95e4894a216af146569329b13656a956222c22d0b36932911325f1228c93946516a52569da861b4a51ec4356c5aab65f9fb3e56493c7ade50ca537a6d6e4ec9d8672b0e25496e9342c6325e6b16e732ae5ba6c4a499369124ba8d72d1))))))))
(br 125
(br 93 (k 4 7 0xb94a51d33451a9a6a96ec9314dd) (br 91 (k 6 14 0x2b6b92f24be62a292f57e7657d5b4eca6a4c8b26e4ed12742e5a2df36c4c515688515c9278cb342e495162a198a9a8ab244b91da6a2ac5) (k 6 15 0x4745c9926691d4bd8a4bb6c5ca3a648c96da8c4bc94a0ab953452ad4b1689b6284b91528cb7c8ca8d922b58aaf14a8e84dcfc975dca54c43fb7cdb375195c95e629193559aab)))
(br 149
(br 91 (br 71 (k 5 12 0x5c93620d2f0bc7f2c4937f88324e4ed10ff26d2768a025cb6458972cd23ac5) (br 47 (br 93 (k 0 0 0x0) (br 100 (k 1 1 0xa1) (k 6 15 0x12e25c2b2b8c615ce63d94549d7b55c5aa6d263f95e3fefe97b441d47f6895adf0ff68a025c8adbfa5ed90a5505054bda24a86fb453628298a0d72cd))) (k 7 15 0xa1e1d8f55d2f1bcdf068ddc5074ecdced8b1be7ec79311a2629ec66a95fe12eb940495284ad315bf671255cc535a24ca4b437fa4e39885aced122d2556d5e252d14967e4a494bfcaf6fa5f7f0d1315fe8e99a1a292bfc6f37cf68a95e471a2569725d98a6686898b4d2949749dfe378b93149d6f90116d4955b6897662973673344eb7e7e9b))) (k 7 14 0x3443549926da2b109b4bab698ae492a5e6ab34dd3146ab242b58a6e99a27e52ae4a1335aaab083285925c98a5a86ab34c5235361315c95acd2d556df0af2ad5a37c85495ba324ad1ec49d451fd5e8323da215aaf62b3c62a026e8c5568bd901b4aae5aae5aabb))
(br 155
(br 71 (k 5 9 0x58ab45595ec52d45598a52ae4d915b2bd72d528c26c731ec8328d5ed1) (br 59 (k 6 12 0x12520cb7d0c9296b7f16a7b21d2f22ca31254bcb93759a222a796a9b2e58aab1724bd9a649ba62aec2d5b645946df) (br 53 (k 5 9 0x98a7eb937cdd232889bacd3642ae22264d9a6b14c9) (br 47 (k 5 7 0xb918abb27ca198a6e87b57a6cbfa5e334af4db6c31536df) (br 41 (k 5 9 0x2bd72d5162579bacd09b3547b0c63da648757b445cb246a9b6649babb) (br 35 (k 5 9 0x276858d531536af0b9669ba6c96a26caf62aac162af688dd5c992a3172404c5375364395ebb) (k 8 15 0x24acd37cd536437d1252ae50113215ead929bec501fd473b0ad0b18a7b57b44162cd5693f4c4a55c9ba354dd5d9b20b53d913112c58a2bc6721da29b0d53655a494df6289f37caf5c885abda21725a9769f18a6a96a5d9a2ff10137576629a26f15c3d9be2d4db2e546af4d85c264611f4b537d3f4c4a55c855976991c457b7d8a6e8858b14dabda22312537d721772537d8a07b37c8642962af16da219aad1aab9374bb3642ae2258b143555e3d94a3791a3390ed14d8bc152ad669252d4df629922d2a28fe5186aac4df4dabda23b)))))))
(br 77
(br 167
(k 5 8 0x156579bec524a29622cd0b99ca02d536442d274ed5ed1)
(br 179 (k 6 12 0x4951d3fd6e5dcfc4c4d992a3a96cec6286d9aa6cd34994ee4a34511969312652d8c8cd36498a7657946d19497743) (br 185 (k 5 9 0x17d6e519bf3f0d525ca50bd6e5dc9c57c995364a9ea32346522ee4f43) (br 197 (k 6 10 0x1311015253192a5a8ecec29a5f5bc9d4b2329495f4fcff3764a147af4fd971dda246501374b936cd5315bf43) (br 203 (k 5 9 0x4745bcff9293996a3b3b06ed7c98dbcdf929313fe5a25d3194d0c19a62d0d5e5d95727) (br 209 (k 5 9 0x6fd6d1524e1bf2d4a51949e87af1be6d9766c8994753b629ba2dcdf21da25f0ffa195b939568f) (br 215 (k 5 9 0x5b9466fcfd3b0f61a24c97c5a8bd6e2ddb65dc9c3455d61cdf96a323465261c579fe9fb464f43) (br 221 (k 4 7 0x13f1bf5b4545d9be559dc4c56d514ffa1a4e8f) (k 7 15 0x37c6fa7f4302670f2752d6e1a25a94d92a82a5adebe16aa0a4ab72bc9fcf89ca4a42ca634a85e6cbceac6eb79f8ff4feae2dc94a335f2ec92cfe8618a7faaf434fdbe5f15f5be863d9464fdbe28d76559dc55d7b61d6f25296bfe862df5b58d8f2ae4e8f)))))))))
(br 161 (br 59 (k 4 6 0xa56da0c5c9a25aa8ccf14abb) (br 53 (k 5 11 0xdb33cc506a9426eb2464a76c557946294952b4dd334c93159e6d857ae57683) (br 47 (k 5 10 0x334c533ca78bb33d294c888a9ac5364dd2e64a376822530b33d7b36dbe83) (br 65 (k 7 15 0x495fe4954157d6d8b24a9fa7a968af25e530b098a9a52adf5e4a6ce2f6a2abd2f3fd2ea7cec92932a091e9f1aa3d8b95ba8c66856abca5858a0abcf6cf12519a67ca616bdb7cbf91e5b946db0cd494af569ba62972bb) (k 3 5 0x2bcb716edb33ca3))))) (k 4 6 0x12533c2accf629532f216498cd5599f27)))))))))
(br 125
(br 102
(k 8 15 0x2dc6a90a5696e7f15e5d96e490a73749bab96c4296e6d0a72adaa9296e4295a9109b5b95a92e34c70aba253f4ad0250847b74974fcc7588451747559496942b4b5449daa2ee5e5cd435bc145bc76624fcc727637d258ecc6a24151d23b312fe9209d4ca3a4ad62dd2fcab98f3f56c6fa5e92cc682b926e9d885ce6565b943978d58ba2a9384997ea19b66397693b54b737e6217f2745692c91725593f4b48eb22b8915a091da8ce5322aca92bc5fb2497a4f1d415be26498ae4c95b89ca6297c14a556c644ad314ed275b8ac96e99294ad16eb19c899126b718c8b1ee5e21693adca5415be2b4a52dd056397ed1)
(br 142
(br 140 (k 5 9 0x8ba4f390b95992e989b685992df0ad9675749d922cd8b2f) (br 144 (k 5 11 0x42c9bb7c6498b2f0c9599269d90b51adc08d97a6e95a16b32dd9263a644ed379ca5ea1) (k 7 15 0x112a8a96d522ebf374c709b225aa6e8b32258a264a32dd8e49cdf5fce412b4b91298ae45ca65aa4c5b66e98f291394ca9a6f9aa2729916d9c952a32dcd5509393541663f0a4551ad479cd84e24bd6958d4b5150b4ed3748889408df2dcd5a0859d8459a4541948979bf5f52c9ca976d2349dade62c9)))
(br 147
(br 89
(br 146 (k 4 6 0x5d97f591b30b1b25d97e9891b4d) (br 111 (k 5 13 0x273052a5194a54d089232912bca582a9a244af978b512257ded6394b44b92ecdb29ac5) (br 126 (k 6 14 0xc536c752ec8d15e525554e453d235b4fcdd52cb197b2464a9464ac74d2fc19337692a7a729ea7f735759213258b24b96c8d9575b729) (br 156 (k 4 7 0x64a0a344c96ca6485a56b72b44db6745) (k 7 15 0x2a245b44bb2fc2959322c4f5265295951e5246a65a23d9b625290a44b90e6872bcb599322ce22be325491a8f2967b6484ba448762976364db2ed5b2f145689b65f8916486895256ca5012c49d2e4a5374db0f645b165eb7)))))
(br 73 (br 185 (k 5 9 0x1764f9be5b9295fb54579aa5f9315bb444bd2945e629fa2ac915f5f95ed9) (br 193 (k 5 9 0x36c68992324d14494a3dd34a6abe8bddc6a9566c9926d94745e57311beb5a4aa6a2f15) (br 209 (k 5 13 0x294336c8d65615754b5be86c5a573112951d7e5dcfd15) (k 7 15 0x25e8ba8ea5a9eb7ad74d2e2948d136e2f7706d5257e5dcfc2bf56a7a96b7cc423d564f95e6f8af355a222cdf5b9925ad5f45cc95fe4c2dcbfa5a16b586c9b664972a4d34a54c4649a25c9064ccfe87c321c64d4a2fc972ecab9f88b9b74357d8b4ac8798a2bb3)))) (k 8 14 0x5faacdb13e439bebb14d5f94a5b82194abf13eaf2dd3626c432bcc96d89f26ca5096af5d85fa7c5253f5fa6c911ecdb31d0c1b76b7e96b6a8bf0a55f952d53d89b4796b1fc55a4485bf5be5acdf4bc14ab96a95e6c9ba62aac6ea4a629aabbb989dafc97116af0d53f57e6f9ba62aacdbc989894abf2bc57aec629ee867309593f435b84be86b76f8fd2b543345b26d93b45d2f50d655358a0dd2954d7e92b6fabcdb142488fa24572b7648859325bb2576132c537cd11be4c9b6c92eec683)))
(br 92
(br 157
(br 81 (k 6 15 0x224564c941662ada9a31c9b1624da9d1249529504a76e94a19282cc55b534a513653b7457391b66e85d36ca7448bf52a1492a8e98a7e6e8bf5291229489cc922539cc6eaa4a79ba5b94e97) (k 7 15 0x29eb790cbf4d8d631d0d5309f0ac8718d63a9aac2b55e5b92e18e55d3c9f1fc5b95aaf4bc5798f43158c9d3d9f1fc57dbd5f4fc862eeb71d4ad57cc3d3d2f15e3f93e97e0cb616e4295aaf16e9727ca70c95b93e9b956538ac5b95e4f96ea62574327eafd5ec68329a36e4a7e92b2fed6356c6214a7354bfa184c9aaab36e5e73))
(br 152
(k 7 13 0x534ab0bf5b8b72fdab050baa9b51a3ca54116e7e8c9a96b715f433f656324db366322dcfd94a4b2f1beab95a37e869c9fa354dd324d197cfca5aba50d4d376a237cdd31d47205fa5064a96a4337025d42a8d0d4d1a32f518a8a0543286db294c96a9192a5515697350e4b17)
(br 162
(br 130 (k 3 4 0xa32b495add2f) (br 100 (k 3 5 0x10b51d2f45d19) (k 6 15 0x495391664dd474fd8e6f9ba6d9a2990c736d32451677113f56c9737533650b34bcdf315327525e9292f90d3445d8e5f9b6a5)))
(br 177
(k 6 12 0x286a0a7229d419fca425cdd4fe5317159535059ca02a890b5ed5152c9fb4ebbd0cfd94a3237d4353455b56832b13f286dd2ce533714353c97519439b90b4ddfb21)
(br 182
(k 7 15 0x49521176629aa4e5926ccac37e5696a4a8ba6c4fe5a3565697a2ed12fd1924280aa24acd54fe82aea96a48a0cad4d5c55f9ca8e4866e18a7ea872155d4b5765e4bd5351d434fd374165a4be324aca5cbd3f4b62f4f)
(br 187
(k 5 11 0x29f434fd1951d2d49450d4b5fc4babcbf5b9416a9477ea4b2b12955e86a0a7e96a4b17)
(br 192
(k 6 10 0x4a52d485192528cd0c94a5a5fa333f26e9fcac598be4ad193985f285254395f2f1197e9471727e8c8a1ca5414165625afd3562e2976914aa5d6d4d296588be89162b3978b328cc9afa50d4e6f4f)
(br 197
(k 6 13 0x10160d2155e9e4869a4b46daa759526972f25f4712baccfc4193639925599473712d4652b9fa8e4966f0b29717)
(br 202 (k 7 12 0x932cc3f519a9946b988f2e6a337cd5d99cd4d2165498a7ea328724296a7e8c89bb7ca5cfcbf959438ba6c4c992828ad2469aad9176e8d92ecc54b8c941566af25a3746f52ca5d04a5a4462d5e5e9f86da7f2145d198592d9b8fd464b7097b49baa6a7f43121a69bb8311997aae6f9fab32ba9cd4e574f) (br 207 (k 6 12 0xa4a8f2f252614ada9ab73714a4b905599bb2b15b97a6e95cfc37672a8a7f1712d50491a994611742d064ad2651b77064bd0bb982de432f415474652b42d664b50bad9573f67f4f) (br 212 (k 7 13 0x4b5254649fcad2f1931712621b5e4b9664ded2a68a354e7e8714b4856b9ba869f9574fe568ba6c4ad374be9a4b92f45d376e8c941566af08cce4d55368257cc52a5194b65ea589753529a1a7e535293753f4b62e45ca9aaf2b466162a50b54e6f4f) (br 217 (br 167 (k 6 9 0x2833904fc193952e82485232f4fc52d3994a430b0fd4e65290a5f3714ba194aa9b0637cfd5992f37cfd6ea7f2b) (k 7 15 0x12b64c419b48ba949728649cfcb32964bd73344a5cadba4b92d4654a4ad2f598d12fd2b9f9cc5292b6ea7e59ab6372868bae6598df354e64b2be8b9254bc5fbf4d523cb9ae2df3997c95a169ba7e871928292f1fb17415ba3152ead8c941566af)) (br 167 (br 155 (k 3 4 0x1678328cbda7f53) (k 7 15 0xa6ca5574b45b9b63990655c9151929342b4c656618c4f232b345f0636d17a19935ec91a9cbd3f15eba9b64bd6b374972953f5368627ec2a9a8ba5f434199b5af8612197b0e55b754dc193951d2f55cdf3f5665a5654b55da9cac4e54d4fe5227f43909834fcb354e570b)) (k 6 11 0xa9a573f1299ba4296a329f8df4fcbf959434fe2e9b13264a0a4852b4dca1cbc419265fa6ab6324b11a264a65056e8d12ecc54b8c941566af))))))))))))))
(br 152
(br 77
(k 6 11 0x1432022edbb4f126a1d1ca3d5c3649f4ad7e6e98e146dd2b5a33b0df94a82a38c7346773f16a5986a8e44b63cdb2958e35577370bf2d4db6a98e6e9a317)
(br 87 (k 6 12 0xb115a6fa324ed431063da8649cad6ed136cd92864e63254a5228739464a7a329bc55462a5be50c3f4ec4bd0651a856ec922e9dafcbb) (br 67 (k 3 6 0xd5364db31c6fb24bb) (br 62 (k 5 9 0xc7504d51aac9139689127e8d1224db8ca0254992a5) (br 57 (k 5 8 0x152a737c649bebf2ccc73442a5aa8ca5e6f9faa5) (br 52 (k 5 8 0xb32dcdb16e8b992d52acc7276bf16e2dda26c8b3648c9344df5f8a32dd8e91) (br 47 (k 5 9 0x1266ca9cb72cc5b93ed12fcc71261a26dadcc92ed064bd3f4dd66a5) (br 42 (k 5 10 0x1a2bf16ec716e8c9be54a2ac9082cad3f45d37a7ac6bba76a5) (k 7 15 0x15a52c5c90cdc8c9193f47e9baa8a465636cc7a1a7e2962e9bd3c8ba6e2032b50d3f1bb174de9e4115350e569fa2e9b92b28456c5d51b18dc3769e1ba2f770b1638d55b9a245543648a350d7e17ea354c5b99255a0d4b3b0c959859b44c94192614358d4e59b24d91bebf17ed131d224b)))))))))
(br 157
(br 82 (k 6 12 0x5794e9f9aa5fcad2f28d151391cd5350e5a9ba5ed116e9b96a639b63f4a36497f21054a0cd528d6e5596a6e8e66d97f01) (br 87 (k 6 15 0xd94a4b12729795ad104ba5ea6a0c9b1ed7329b43252a3689b6b709922c95a5e7b2dc2de4297a8dbabbab62428ba8ca9256b75362ac90c97e9013444852f41b257350d6e56b14bf) (k 5 9 0x4c8a9a096256b144fa86b99aa51adc9593e2fb442b5a26c946c72865196ebf)))
(br 87
(br 172 (k 6 10 0x10555d4d142465a25d98b2f25eafa0aa6d0c809baadc5ca1a96b6ab6a4c2c85946ad8fd42ea7372564ae5e4bd5b8ba4a96a3345) (br 177 (k 5 9 0x94a0aa0a8650505a2cad4b0fd94a87371432b6563765317) (br 182 (k 6 12 0x6f8e659aa741232465a25d98b2f52c97d0c54e5697a5a51c5c95c2ca99468aa5b371176488bb269a1926dacca35cd53a0a0b45) (br 187 (k 4 7 0x7e868976935bcad251fa96a4b17) (br 192 (k 5 12 0x4e652a0cad5b52ca996651b072f42c97dcc97a174310156dfa51c5ca6919a0a0b45) (br 197 (k 4 9 0xc590a332f0bb97ca52528b3742d17) (br 202 (k 6 9 0x141bf9ba80caca6b26398d1316a651cdca1a32629b65dcbc8a9baadc5c9c932a4a326c90b5251945d9345) (k 7 15 0x9bd34b325c9bb7464c5416729595a2a09765f88ba6edd56cb3649f490a9296a6e324b73165e91095adca9689b65f97625e85c85928ca9464895acd7354e820c990ad29ca026ccbd3742d174969a3651982d14344bb3165e859054a65625eabb762e1bb5328d7325cb3153a0ae38556e8b9f))))))))
(k 5 7 0x25a8bb1cbf256968b397a2ed125685a8e9794328e2ec9139649a319))))))))
(br 109
(br 89
(br 100 (k 7 12 0xc52347d29e7fa4ea28f24b9b2172c5235190dda7c9e5e9912f50d5b42dfe3fe620e2b553c4bb3eaea664e284875363b1114e8c91fa1a165aa8c216b0aee6ed3d5e4dd214bd0f129b0aee58cad5b7f895a64979334f25290ad64efd) (br 98 (k 7 15 0x48c44b100e69788a42991d54d48825f595255153522992d5b2245632711f53e228ca62a0a1c25f415653224e8fa1696a86990e64e90a6940489888992249b2444c8f244a1562ff282ac94116b59908859c92f4e63212d90a728558ae4448df5c8b5245b31d) (k 6 15 0x92ac50528c29541415274c4ff47542948af476223fe0221693a3297a64a311949d328e94adf5c851ae4a558aec9294eb7)))
(br 110
(k 8 15 0x5b894a427592ae428d727ea2491129a8a92274b1a7729a09055654248a6428d5e5bc044e5731908f3fc912e562468564b15ca4f394ca328eb1411251a9602948a32bd628c885a8d72bb062a64b727485a0ab23aa3a82858adc7b98850d594ed33254bc8f1ec144f2408fa4293a4a95949d32b79485067299282388f298ade32cd232628b949ca511e53abd320b92bca54765f1942c539064b9774351921464c728a28d4e50d1eaf21e94a56ff49dfac9)
(br 92
(br 82
(k 6 15 0x9b21c8f2dc9f16cab1cc0fe44a9c8f2ac9b418b739926850fe47a169b936a3146b525e93a168caec538831fc871cdbe4f91e23d46c9026e72994bce6136994988f26d46c7)
(br 152
(br 47 (k 6 13 0x63a18fe2d53693b5449e869d91f251368cab422ed55054d4a5366490ea997621d4edf14e37ca795a4eb7) (br 40 (k 6 11 0x12f2dd27147371ac5595a4998e5bcac4bd4d5051d6f88ba56ada5f431fdaa5696ea70c7a18fe8c8ab6296e8f) (br 33 (k 5 9 0xe24d8fe93b55250a72868650eb650e96a9b7c538df4da8cb7) (br 26 (k 5 10 0x23c9b0fe5b98e2d9768311e631cc39976a30b56aa4a1cdbe5195a89) (br 19 (k 4 10 0x3f93693b55394bc9dc9458a0aad2b6a9b7cb7) (br 12 (k 5 10 0x2b1374b16cbb1434ecb6831be6a95b63326bbd4c95a76a9a6e730e65da8c2d5aa5694689) (k 7 15 0x24f4326c8bacea707149daa29d6e56cac5dac631cbb418b1a98bb51d6c16c2b26cbba18df2ed46b98e6b18ad2de762b4b795ebc1629b464ada1aa639ddc3244dad5aa928831365598c736f9195687337d4689326a59761fc67244c713e3f98e5b2ed0650c2b16d633192654d460b)))))))
(br 173
(k 5 10 0x25e93ce51d364c90d920519b8922a884cce56226e028909f2728cd0d122eee64bc63b1aa65f)
(br 187
(k 5 10 0x11d414ad355250fe256d51d51d325061626c9934358cc62dcdf54d6339943494ad37d134d)
(br 166
(br 47 (k 5 11 0x1aa4f8ba4c96264d0c5d91e4fa0c326e6b19cc39907530b1405514c899929aa568af325be89) (br 40 (k 4 7 0xb14e54140458b64c9162a8a0289) (br 33 (k 5 11 0x4c9223fa8b4318c73286a32576314e35d4c5899226c7a26ca74aca647d2b3f95689) (br 26 (k 5 9 0x58d3c2990653cac4e5aa629b29b132ad099475053264232562a8a0289) (br 19 (k 5 9 0x37b543c96a7518e5da64a0ac4c925653b724d89f8f98e648a73256289) (br 215 (k 5 8 0x4ed7b5ac47e777324c3fee649cac315279594f630d941642aea4f43) (k 7 15 0x24cbd856a5d0ca314e95d8c5a9563793e5ba8253e3a2e83d645412ecb54c95507e4dd056249d922444c9928ea0b2114e64ac46ca7351286a8c051210649cac49e869b29c519271f0587fa3a93cac5ba2e93d3cb9a96a99471f242aea9693d0c3393)))))))
(br 128 (k 2 2 0x1fd05) (br 144 (k 4 7 0x3fd328fce494a3b2f2b28eb7d25) (br 168 (k 4 11 0x50d4752e9eb19ff294753d52519) (k 6 15 0x28d592b4d9355190bb3357d35652b1a0a52e3aac81d4e26aca51f64a926ca337114b43e52a4a3291)))))))))
(br 98 (br 161 (k 6 11 0x162a089f349933111f37d372713622292a5d311ec9b5394d2655a58bfc48899525394ba624493150632cd) (k 7 15 0x9b23eb72ecab22a26f11505174748e99a8b2eeb6476f64dd2f43d171772bb982dd633106d25d367fc048eb64c99d8bb2dca785a0c438d21bea748911669361a453a3a93a4488b349b22e93c2c97ced061373149d1d3fc88962cd19848a0c5f1224459aa726c862ace76313e938a725cbb1cdfe4459b53)) (k 7 14 0x9b2bc6a96e5887324d4ac709922433528225fa47c735ba95427faec136d94a686b19265191115ea11fa579ff015d962087435cc8311f8095e58aed6e14a9b2eca309b162ffa194c246627fa0d8e45c4c9314e60b19163290934b92745e631166ab4c9)))))
(br 133
(br 89
(br 142
(br 146 (k 4 7 0x5085aae4cfa8b65290d92258a6798f11) (k 7 15 0xd926ec71214ca329c9124e5521a92f8af3fd1650a649fa6f5f648c95d8b5122c96c8a096b37679412d58f1109c91254b14bb31e222d5b25cd342ee6e324c79ca8c2b233a648b6298e605212533944592b7))
(br 127
(br 99 (k 6 13 0x10a8ad04ad4f45a911504b1525392e64a9e9412d6534314dbf839dfd936ae862b68f2b0b72b6573f12b4fda264a2b5b) (br 98 (k 4 8 0x54d3f5154993a5b112aea9a9e7e96e9fa5721) (br 110 (k 4 6 0x3f543058d448d4a64ad1) (k 7 15 0x49d2125aada5693d844e64ea7a5a94a7e95a8777222a1e34afa5230ac44dd3258aba50e529fa2a2b6569392949e224a52b49e7224b2b90b444e45149d32244795b858bf4b728d92b92d6aba223d946bb))))
(br 147 (k 7 14 0x4a423c7b4895e484b56797626ecf53cb56c94f136b52bd8a4b5292d52168c446891122cb962992b70536899e2bcb96c8b92dcc53668b390b5889629094f574b5649ba19290a654f574b562848b24b7314b96cbf46cae20aeb657b4cd6539688a3a92a2a575990afa3a91a545715848d48549a689ba9e57b14a2a9296b3c9ba8e57b462325) (br 162 (k 6 10 0x16a82b64bb31496a4295b2490a6e95a5a7e94d374d992ae44e4b78c92d88922589726e8a33f592a5) (br 92 (br 182 (k 5 8 0xa1a9b4114f5b9fb2b4dc7ecb42c5a29098e6cc9519) (k 7 15 0xc72ecc5324908c994a5aa30d1374d9315192732ba78d123c9f4d9214b73eb70d9a7bf458a9a6e84990e8f2bd8e13b596c94d2ecd93a82896ad12ec68b74c794c947e92d5b84f95f594a64b8b25a25696b44a75b9fa0c5a78beaf93eb192e041214ada34f114a79f42a5a264a9d6e4ad2d7e84796e4cd647553495ca64b77)) (k 5 10 0x444a92724aeae1cd4ba18a551b44414a12d53243926d92c2c6a96c92ecc5))))))
(br 83
(br 98 (k 5 12 0xcd1ed5b192dd04db7cad3f65690d8c8b2c69b9cc90e4c669fe5c95753172668d11fe57c453743) (br 104 (br 81 (k 6 15 0x7321e7e4795b23e9e4fdbe2151229e9ba9aab95329495214b56d6e929486c64fe76b929a8a8f6af) (k 6 13 0xdf3fd3b0ff27d6e54962732bc5798c27d6e5895e2bc48adce683052b7cd52b57266a7690d8c37d114f5394959a5295e3365615f195c69e24292a56535c5fe930e6298b73353b419268b)) (k 7 13 0x1174ad25474a114f9f8be52c8490d24484b1ac8891468ea5d265bca49f9aa27e52b552624dfa4796e2333f56c8951b249594250e429493f294a364b7c5a6726a9be37d2ead8df44b34948b92c56e92844a325dae4b717290a5aada56df1724994afd64b7429ab94ee528882a67e8aca51912d9fab652c459a465bead)))
(br 149
(br 104 (k 6 13 0x7fa0c454a52250639abd9316e6b24e9ddcc29e9fab6b3916b9a0c9f8f652d0d6e9b15e49d36cf07fd0caf33d3647b1ca799a93a2a22a691fd195798e93) (k 7 15 0x14112dacac51d464d90b757976c9126365252644cad6a0a4aa6a4d6e12eb7225be528d537cc5334a5558936386ada54d2949ccfc6498adf1dd76b9041a4c2f9fe9b5b9565d94f3fe4a6785d99f194845d8d6c96fb74156b133cc536519418b9464d9a191936526ad))
(br 155
(k 7 14 0x6291f4f1b325233411764d93e5791eb9056a2c8f1ed5ed115b4fd4d295726e8af4eda2a3119629926c99e688d15198c478d1519cc9d9fe8ee4c2e54d298ceb59fa316224785db144494ab915ed141dcc2254d374cf3664a648ff889761bb3b3fe528cd0c6295a6e8af518c5375564b4ff49d7753)
(br 161
(br 71 (k 4 5 0x1bea7ae492d145b95e51a52ff) (br 59 (k 4 7 0x344cd324c51726699262aec7fb1c4d94acf) (br 53 (k 5 12 0x2e546b7294af334cf31412935572df2bccfac911a28af33e76344d94a5fe59d3f45e9e9b) (br 47 (k 5 10 0x9fae53b294af094a433fa7aba31ccf53cff929674fdbe8ba6c2bb3f2dd9a6f9b2648b72edba93) (k 8 15 0xb6a7adc53d727f8a7ae53b3fd6ea329e62abccf06f4fcdf5fd7257aec19c634f833a7caf63a2e2b2b9252cd0dd5353ead8a567abf3b16e6fa52ffb39670ff33e522e6433f15f17a7a6c5785796a7fb449d9fec527e63a2ead4d8cd2bcc55d8bc5796e3348bcecff0df2bd3e6786763a2f970df3fd6e6399f6715e67d3d3612e31d368cae4ad315763b18e44ab6a68a2528bb33c90a326ca6dba20ca324d5a18e6795e9b0b71fcc72bc57d8d72534dd9da8da24704dadc932ecc75c888a2e33d3b94a3237cb7a7a6c93668a32526ab1d1113651c95fe53)))))
(br 167 (br 77 (br 81 (k 3 7 0x8bae4bb33cdd34563) (br 177 (k 4 9 0x2bc6792e57b1e3bacedf23d6b) (k 6 15 0x51d6e5599e6fd9c7763d172e606f17ecf3b0de7fcfd6e1bc872accf63d7322d17298b72acce1765599f3f6fa0c37d066308b4fd6fa30ee93a2e93))) (k 4 8 0x54cdf0b9579be9318a56a5c6aaaccf19ea3)) (k 5 10 0xce3d89fae65f5bc9d174ec8ba2c8cd8c5ca2e9da3aa3)))))))
(br 157
(br 81 (k 5 10 0xfd2a49b5c95a136b95fb542657258b1c18cfd5cb24cf) (br 77 (k 6 11 0x17e671ecb70ce3996f731fa56d8c4c9fa6a96e4a490af67e98f9326e7fd5c3760294962b7419290b56a90a4c95ab92a4a795e679ba62c06861725f94aa3b5445e86ad69c6a9fa4fd5b575aec6bb) (br 69 (k 6 12 0x17ebb0ff294ce97aae5b8a6a7263a424dcff7ee4c62cbc5fd5c6294eb75da0c5f85799ac52b4dd47ca72fd7753) (br 93 (br 95 (k 4 9 0x354dd235511ab271ecc52a4ad) (br 83 (k 5 8 0x294af0b57eae4a91725791a8eb147e84bbf4b762b24325fa5baa6dd0c52b572cd) (k 7 15 0xde5296f4314c731ec870fd1177e852a5e8654b54cd31d725b85ca3a7f99a9928298bf4b76289396e7f98b012e4a956852d3c95d041415092ec95799a52adc8fc5d256ea0c404c925eabae50633ccd3fca62d65bcace62e5012b63e2b4c5324cd15eb793eb94dc6499b1fa19ac152d5324c718efd5c98a14afd6e88314d5a77))) (k 7 14 0x5324a6718a54cbcfd354b72fc494d53f7263da5e127569aa7ee4c21cbee65bbb619f01484d9bd86e98ab997e53adcb9cbce6831727e8b96a95a354cd5397f6325e3169e8799e0e63f906b7538a6add7f53)))))
(br 89
(br 142
(k 5 9 0xc5132a94649fb1e52e9e5f94f5765e264a7a6adc54a425cb7c142c8ad3514a5b2b0a8325)
(br 152
(br 111 (k 4 5 0x2dcbb33cac9765599ea5) (k 7 15 0x143325192e4d931ccf08b33d9246b14649b24a54b2972f68af24a561ae94b4bcc5a0891314d9538913fd161fe97b454f504a7a68d122c7d2949babadca6a0b391b26296a14b4d163054a5a2ad18e629b2fd))
(br 147
(k 6 13 0x9921d55689765fd64a19728c8809b25f6428c97d4668699132a1a328dac85599f255956347324555b2649ff4d0bf535395b95b05)
(br 127
(br 100 (k 6 11 0x1432a4c513d2c4c79ca422729fd3d7350e52b729a53642152a9a1d2d2fd432654da09434bd9d61e52fd) (br 98 (k 6 10 0x27ea8a5aa2c0480a8254a5b5912fa0a9ab914580aa2b105664b413f56558c8428b595a52d4c9125648990aca565628d) (br 95 (k 2 3 0x5156ed1) (br 93 (k 2 3 0xb94049b) (k 7 15 0xfd0fd5c96a544fd58c84265725696b2905893a49a652522d6f0128a2a4a561d5b5169a28b411534d4a6722a5432d24898e2d945574a931ef654d5945ade5e09b4c8f64990e5bd64a1d04b12869cca64a2873f5153956b446894d2a4b1a88b7949721294c9425cb1d459c828b5127532d116b292c64a7eb742b2b71c49b2a44d9534d4a53226ca6a15651bb294694d5954adf)))))
(br 162 (br 87 (k 4 5 0x51ca52343165e7eb2505) (k 6 15 0x294c92b2648fd52cbc4c9564984cb1c9737cd15ba32649192dd4b410c725cd92fd6e56c1464ab22dd253f4cfa089cae60a7d0b9315fa9295a82a1c366963f52e6fa44528df1faa5a091a2b60a9b)) (br 82 (k 5 9 0xa9234fd4647eb242a65e6e847b1d6e7e9be5d992b9) (br 92 (k 7 15 0x465394cd644e58a4d94d4e5324bca69574f5b8996e8c55b4bb6f8a3a644bd194cd658f411591c65e25c915b9fac90995ba324bc5ad65190695ba728cddda22dcb109b68a65ba7e97616e4da64756f9695756551d592acb13f5b229ebb92ab7464fd64ca44855d97a7305063cbcc54c8c5649fa2adbf63) (k 5 13 0x15a7ea4c8709b68942549256e9b25a97663a65052344c8a09552f225fac9))))))))
(br 77
(k 8 15 0xff4fc672dc5fa3266b7c6f8f6ab83f99cdf2dc338a66f96f73c999337fb62dc6fe0ef62dc6717e66b7ce68319316ca6354ce33d1e375155ba4c6a91e569277e83191eb92a4a5284d5232cd2d4cf6fd8c0d5639fa354bf33dbf83418c99be83338b15b86a9327ea0c5cd06df2dcc6ab8ad3f498a32948a60db7c4a5196f98c318d54151d408df2b4d5ac94a0dd5ec61bd3f37c6aafccf24e66919aca8e5b98c3757252a6266a8bb3a185c96254a028c9ced619e66ab46a94a63ae4dd2fd26bb)
(br 73
(k 6 12 0x1b27729d2e52ae4dd1726eb34cf066a64776eb1c4785ca02dd4556ebf09795629b54cd31c2adaa6399a775c8776e8d533d5a354ad1ed7ebb)
(br 69
(k 7 14 0x2fc3357e29aac8f34415aa517cff1be5ba5e67a6eaf334bda4e97aeeb9a6e1bc18ff318a53351d19aff49d7b15a929ab774bc8c9b35b1fe52cdc374bf57aee39a4f7355a0c5799a4394a16e4c99e6a97e56abc56a94ff3357753)
(br 65 (br 93 (br 161 (k 5 12 0x3247b25298ab25f559a9953d98c9318f6af20b4549c37c713f4d5648c90d8a0b24c6b9192cd) (br 185 (k 5 7 0xfd18a991fa6a97f4117298a3a938c52b5fedf29a8ea5325) (br 169 (k 6 12 0xd56495258abc6e98a8716e62d146a86ad5cfd549ba8c8a2bf5922658ab91725698a315925fbfc62b3527) (k 8 15 0x25efd3542f99edf14a578ad7f99a7b0df7f99a4bcff5dcc623f2c8e99a529fe23a4eab0c9628dfa88df8c8ff4c5fa2b4fd5494f5dd67e7897ae51d2bccdbd91d4164e294cd5be0c37cb7a7a4e53ef69b8b7b38df2ac7b334a7a8a3f6628e9fe6698c8b91d27b1f0c19a8eab7674c682bb8df4e5259f87ed04a0a527fb7cb7a7890d3d454fe5e2e4ad11daba8223519a292736b7cd525ea0a5298bf6c7b31aa7e9293fd176f86fd3d7b5dc5b9bf5b2f693cdf07a31375ded22bef62e58e9085cb754d294ff4c5fa14da8da42fd5d2131c4a5fe98bf6c793)))) (k 7 14 0x27e37e9eabecc4749da3037a78df5790e9388babc8749ee637d1720b83d99375cf477b2f7db1327e9aa264a7133735b8b711d373388cafccd6f8b9cfd4f979cc334c77faee37d5e354fd37c53adc7f39af6938af5dc7324a6fbfd27b9e4c37cfd1fc4749c86354cd314e7530999c856932c52e4dd31ccf978c531dfa46417572549025051d52afccf6f9ab63)) (br 61 (k 5 9 0x2fca717e299cc314cd3554e3b8d55faecad0bf5799b43) (br 161 (k 5 10 0x5c98a630d529a995ca9cb712ea51324a886318e6324a553831a9c061aa635f8630e631a9f06af) (k 8 15 0x37d2f4399aa725c4399a772fc0ff97b14cd33d1e5397e7e8bf2d4bb33dbe6aaac0b7234d6534b90e2bccd16e635397e1bea69126cae466b14dd1725699a6f88b96eb92bdb267899629ba5318a4394aa7089375726295ebf55d4c5f8b75395329d0e3b8cd16e6a9b2b90cd4c8c2c524a339aa285196f850b7d255bafc3557e639b26698a6e91c5c9536294c1fd2792899979277e8bf6a9dc5ba3262a9d561be29a9c2e65e31dfa6a8d56faac14d4e5f0af2adbe6a856bfb191e73)))))))))))))))
  · exact (br 142
(br 133
(br 111
(k 6 14 0xab60a9c2dd5651b74182709f46b3157f53cfc4dd1d1718b359066d9764d8c125d8a47cac25d3362854b049747b2c28e9cb0666aba9e2aea7a8ec19592efb2ae958ef23)
(br 101 (k 6 13 0x1dc59adc970fcd2a728f08ba148bce4a925d1f8f0c1a788ba6e99a574f5292e6f1fc2f8ff5f141264fb47abe3fdfc92a52968b353e670f12b4dd4262899dad66bf8b3baa733f) (br 156 (k 6 11 0x16f57c45d49609669996f2ce7f4f5fca3a9e9f94f5b04dd5d475955bc2a7e5ad23a4cdc5fcbfe3e8eafa66a78a553e2efb) (br 146 (k 6 15 0x48d2b53d474f4bb334a0a52a4a7b5126f7515b45d4fa09615b5599ba936f5a455e8291a5295c0c28d8345d23b787128d766692381d143369ea3c3c51f264ad4f8199b33) (br 96 (br 181 (k 4 6 0x70acca32ec516569bd84fb) (br 186 (k 4 9 0x19ac9ccc66a9da3655870b3abd0491a52fb) (br 191 (k 2 3 0xa74dcfb) (k 6 15 0x1334ac66cdca7a8e9ba469594f4dd4ec393d4fd2b8b9039993357d6f7dd5c9ba56d1b2ac392b8b9f7a7133abb0e8b9f79d256ada6e8b9f79325227ba529e8bc0c7daeccd5beaf89)))) (k 4 8 0xa324cb348d6f40ca91f6cd))))))
(br 145
(k 8 14 0x4ac8f91e4f9665da565fdb6df23e95a6f2f26c4aeae99c9449986599271d4e128a999c85058e64aae70ce54660c61d5d82314ccd44abab7394acb7d14a2cce4a4e5275ac92ccd2b167576f8a8ad2abd1d334e54947e5efb2562eeacd44915c495a7f419293f2bcbf6089b5fcdb11e4f97efb56c6ed16722fd2b6fc0c6f9026492b4bd334dd394fd0e27e87ca8619be62d445bd8e61b05321664797e4d9f695d44a15e8ababa99ab73949d2f4c5594fee2fd)
(br 129
(k 8 14 0x26d473ec499664dcacb492293a2e57cbf11f4f9994f13f3351cadb1659f4e94cfc5d9f71730eaec1094a92a3d85824da8c2be5fd46664ce9e5842cc8799d468aa4a8216f276cea71374f16e49accb3942bf9f8a4a8a5467ec5182d9182dd9594149d295754517f3f8bc94264b7a28b0d6cdb1b65f98afb99933a397f27d4f29f7358d5f49d338b8359764dacd4f2fe7f3917e598965b89ca9ec128ca7cc4b37d835acc8f2fed62ef4f6d859e2cb9e6c5997f6b14edb9f8abbec9b5fe8e21c1b12cbf2bd9b0ba386d61fce14096ea3aac2dd7e62a6c6296e5597ab3958b3aac9b3262edf)
(br 125
(br 151 (br 143 (k 5 8 0x2a299a5b4f4c45f69f391662f8da4ba56ad98349) (k 7 15 0xc5b0d1760ca8ded2b5ccbdccc4198659848acd33c982d97699a8eb3ad8da49d694b4c9d45474e52e54539988b46143692ead859d6cb62da495ba3a63b9292a3a622f639946b330aadb04a54c6c3a329e9892b4c573b0a6664c974c772139c2d85934c4a5d185c53e4eaba5a53e669891764c8badf5b4c6a22ccdb45e72851861145b10651a667137d823693351cbe0a3389bec1c9947c28c328d2e52a626f)) (br 139 (k 5 6 0x2c7454b4b1a4eb4b0b39196a0a5a55ccb53e7331) (br 149 (k 6 13 0x24cb35b8c73351e3394951547ab957bf95731eea54557b5b0426639aacbb20d824b94714eb72acdb2f56650662df0b36298e30ab364bf44cd825992f25) (k 8 15 0x1be92d05514b5395142ccc3a2a7242d6c9395fae8df336cead94a2ceaeb04b0da4b1ab6b0abe24eceb34c6a25167257d6716160a62df14ab1ab6afce683330af5998ec7ab6b3849956af9caa35717b3f52d4e726ad9754e5615c4c7272db1be2cc637ea738f157608935994b671be37dfb7b99d3c5ed82d794a5eeee58eb65dc57ec2b998fab9fa3064b851825994b6718592ad37b99d1c177a7abf49948cb1976b37e5a5452d37c66abb4599837f26bbc9d3356e82146516b6de95d5275ed0acc9728aa5342aeb04a4adaa7da6725752d4e551506631f))))
(br 149
(k 8 15 0x558e147d666db0459c8f4c5564d976304bb59b7c4b5324fd1f9991f4c5becb02dacea22a298d3d594dec69fcbc1f49921582389023149d509225256d70c942ce8a2ec9bab91f2cd312c298d5d9697c146298e6494a3e4c518e990c72ea1cbd142c92956610ab3166c72fcc120a52b65264d8419663f4cc4f67c8f2bd2f2fcdf5596326282a525e957331665337c628bd23cdf59c9596fd2d6499566d996c18cb37e62584df968bb37c6f9b763a28cb37d5736e6632cdf4968317)
(br 75 (k 0 0 0x0) (br 109 (br 177 (k 4 10 0x979beb5a7282b2ca759d3725e65a735b) (br 181 (k 5 11 0x47d411f4a72ccc318ae390e61966ad94eb395b1f3618f8ab4166f33) (k 6 15 0x26c9299d7f0ada9e9b94f2599a3ca324a93a3eb72669285c5292ad1f56ec33387b2c29c8f28e4b170aba7ab627ab0a8f33b9a1e9bcbc65a3e9ba8e92a5e8bb7c65ce42b6a7ccd474fd2745e7305))) (br 101 (br 89 (k 6 12 0x5f16d5450aae9533f47c8f37c2a69e18e612651e8fa5e6fbe4584fdc9827ada5ea8250a14c728eba3f5530f23e9791f05) (br 99 (k 4 4 0x16fb314652e0c4393a93) (k 7 15 0x1a31573131437886ada3c0a14991ea97c932369124e88f2dc872754a2949d3be3c285f228cc36094a314ef7b0c14285a3790f3f5422acb7628c5bf54f56d3737e625ad451454b50e5ebf63f3f151b5a7e2849ea82aba3ee627aa0dcf2e505574f53f516b64c447d5d615171717))) (k 7 14 0x42ae2b090e186df2bd2f7ca0ab316651cdc9fa82b0c7ccd23cbf24a2dcc1384c7326ba2dd6bc98fd9ca4e54853cbc5f9455841f53add8664cc34e4a951d6c538b724ca511e979866fbf50525f0f5999aab)))))))))
(br 172
(br 130
(br 126 (k 4 9 0x286a992130666486368ba6ecb37491) (k 8 15 0x13328d0330cfb0dd3367e5ee4ea2a422ac42d9a54abb3314e4f96e55c0ca32ecc316399a7ea2a8298a42fbabb042cd0b3eda21849d668fb294e13757e618859673d10b499666d976dd03cca5264f93230912cd60857c2cbf266b4a8adb1f64caec9b93a5d936c3568c12ecbf30ce11baaea7a4c5215bb4547430fe4dd29a2847e3daf67c6f1fd5f29e45ebf43998bd908a19f64794266b049ea53775a49ba567da2499a4295be4bab0ab6a7b31ab92748545b0b2c214a19eada21491568614dc9949d2966856e6eb7a4f3d1c290a754a2fe30b2ccd448cd2bf274852b4b850d873749d2b0cbafccdf31b))
(br 82
(br 126 (k 5 11 0x3ec13d7c986664c4b3619f623d433ee2ecb29c30ae228a7a4cd21a8b24dd) (br 141 (k 5 11 0x15b5d67453af44de436d1c268a74b693ba115a2b6ba612bab6a6e8912fb2cb42ae173d) (br 151 (br 110 (k 0 0 0x0) (br 176 (k 3 5 0x17d2b4bd5b52d) (k 7 15 0x32ca72ed2330c45d3721d964057a2acbb2bacb6098621c7da5653c5da22cc7f154bd649c285186186b1a47571b5212570f4285c1b67da0d2315268a4c5e9a264acd0a2d1966098668992708b796e54b2ca748cc33785e93a96c85570b92324cb31bc5ba3286499766196699a4645e56c7))) (br 161 (k 6 11 0xad5ed74dd5d4519969d146894045197a6095b5522e42d4199a4693cf458c9d42e2e709234f5274c92b4f53349e9f65) (k 7 15 0x486cb7d5b42147f2a5a25597a639862bab6d953d344c331d835727a53d5f2ff8a5695d4f58249d3725b0b55cfbd89b1304ad2666dbe74e42c5ae66f951f3a262a3d95374b555c993d4b53149f124ac87a6e95d5efeba8a2af57d133cea756d4b6c2cb)))))
(br 94
(br 110 (k 5 9 0x122b343d2b26d170b72b656ab0ad8bb6c5064a14eab2cdbf03) (br 145 (k 6 10 0x3ecdf1fcbf1f68d9865f8736399a9b010cd6bf6f885275924d98ea30df928a397a36db1fa314c936d01429124e8e130d36b3) (br 124 (k 6 10 0x156b315b619374326e87a5e244892b4a999942cb13629d864cd412dd56275471b19a285964d92532cdf59cac2cdbe8da4b03) (k 7 15 0x9b30d033124293d5b52d4c95a7e9b4a194661a0627202ae8c37e8c5968d481aa695a8ea090c7e8be511be56996a99fa50cfd9f899a073f8b8cb2ad3f97a244b62e40c9992561a071754d122acc328e5ea0d6c2431749d0f6594e22ecb384cd43d3649428e7eb4cbc61c9df6594c93f63632cab18cfb95a0697186998abd1df628d2581a1e43ea67e8649b6913865206b488db8088990a14c2d865eb3))))
(br 124
(br 178
(br 112 (k 4 7 0x2144edd5610a325cfa3690ac1186ad) (br 139 (k 4 5 0x263434cd2b0df99a86cb) (k 7 15 0x13340d7f5bd5749c61cdd2b19637db66492637d4f2fd862ed334f87ed3d6f1fc9f0fa50b7d0e2849d1b4124ccdf17ec311e3f9be8727c360fe6fa1c9f2dc5a1be8714665adc9f24e5fb0c7e2eccb28e0c53d0f950cb30e6681a4e15a96b7cdd314cb55e5632cc3316364dd5340d4f29f334af2aab)))
(br 46
(k 6 12 0x46d2b32c8da564acb326d96870a75ed6b2fd86819666591b50d375f18624cc921d9695c5c818b3ad9034d95d5152d8da56e1)
(br 190 (br 112 (k 4 6 0x10a4eb0cc73143e8da4295ac1) (br 85 (k 5 12 0x66a5b2b2ec315fa9ea569699a569335dea6cb30c56d533752b97a4ab0b6c92ac303) (br 139 (k 3 5 0xbb20691a6ca1b2d2b) (br 175 (k 3 5 0x10332d6350d33) (k 7 15 0x4cd231672b40cabac256d2b21ccbbf892a752d30961649fa21c212dc9f1a4fd3241230c9f21c693f47eb24362ccbb32cfd3249f1fa65a1c5a2dc9f30cc93f47f8310e1f4a162b1a4cc92a1c090fd1280e5465a666d93e2758640cdb43881a1c9e95ac32dc8a28491648db27cc9168db32c7f71))))) (br 214 (k 5 9 0xab1a5231bc9330c56a04c90dba1a463149d59925306062d) (br 22 (k 4 8 0x4cd0310a7ea5b51185251fa66b1501) (k 7 15 0x6f9566925a318d2db1bc59a4cc315a2165a811fa62b24e11be2572f37d0f1be87e0d0e1bb5d5153d266fd55850d756d4f4569bb25b8925515034cd234ae2e0c33153b5d5153d70813ca71955b5d5d45755abaac36d1b52551431cc94489ac6aa262bf492a8add3372a45))))))
(br 112
(br 178 (k 6 12 0x96a1575584ad25e576eab095a9712f45c4992e519174cdf4fa1f499216da1f46d9e85f1255ac1049b049728cc73e851a5e63a167d0c924cfa16955329692f1e4da5093ab3) (br 190 (k 6 13 0x157c49174c92d5b55542b7c6f986ad18d4a6ae56a7aa2adaaab04aeaab751466095a4a50118e9da2923ae90348d3349e7b4330296d8428aaeb0b296d4c54f58242d664b9454f4a2d756d4ce4725) (br 202 (k 6 12 0x4cd455d4449754be5280860a36979758a2027d1e828912609749a29d2b3455b5d494808db6d22e97a4a30a532d) (br 46 (k 6 12 0x94a82314897d8df8092b8ba1f5d15d6097e68ab4688ca2b52f4e8fb550b3aec94496168d8432dc9b81cf4325123092f9e92f46e532d) (br 10 (k 0 0 0x0) (k 6 15 0x1f4551946d6358558575495552532d5b44cac29d081609a24e932ad0c15683ea6494b0460b6a851349892e60ab6ba2249d406da2b6aa0c1d6ab46d5b64a46d2f49485ab67a45))))))
(br 100
(k 7 15 0x3755d4f495a4613a66ada9ea5a9914659aeab0ca6167dadc95943146a74ae1629db61332b42d765b4cd7d89761b7c6d976958cd575f687cbca0ada176ba2cd313165a1b4894eb2c4ba6291c6c91a2ead95b61851cfc4f9472324628e5eb37d840c8d76274972cd960c77da6e5fc8e36fd)
(br 160
(br 52 (k 5 9 0x4f5253744f6462cc6d5f6ee5156dad866d45211852e4bd6d9f9ba99) (k 8 15 0x2c36528440cc0c5eca92b74609bb5d24b3d27a6e8599833d5153f574ddd690143c4f58291a7e6ec5cfb27a369666eaaca2adb83be8cd09465314614072a46d672027d3155d4f49d15185a06ddb2a6459d512dd256ea7a35b5d5b4e2cf46ed14a2f54368faa15249ea8a150da6ee54368c131c7d315ba1853b654c94418ac15d460b1ac0e26ba369894967a595514f4c56e89d1b5250c2249835d21645d823152e91cf492b34604c131eca92a7a62b75325d))
(br 64
(br 148
(br 110
(k 4 10 0xdb1334fd454f582638df305a30b43cfd)
(br 150 (k 3 4 0x2067dcfc97) (br 126 (k 4 9 0x91a7efb26244943328aa2e90acb37ca7) (br 158 (k 3 4 0x10b36cc72aecb) (br 174 (k 5 8 0x25d2518298a7e91a6ead0ba65994c6aee63937989a237e027d) (br 198 (k 4 11 0x1314dd69b2981beaeaad224974fc5692f45) (br 190 (br 170 (k 2 2 0x20345) (k 6 15 0x4cd0343c36a4a1a27d1b45d31d824bd142869ba8aceafe97f0468d456160975428c14bcda4bb0b65)) (k 4 6 0x97a6e98d94919435d5579fd1525))))))))
(k 7 11 0x2572f25a3f6d29f96197a244bd8a689969727aae9fac13749e87d3f53d60856d74fd4b53d448cb544fb43ca19f8db6ec5c17757419434d91e3f525594ad7d8d098a809f46d2b4dd95c8ca29234deca6b45d5967a175659695b0b))
(br 76 (br 178 (k 7 15 0x30c7ea063ee8e8590bd0865ca547bbacc68aa2909436910197a165162f5b28e1bc112dc5d9492945d2fae83faba7d154c56d45a2bad6b3a7d1e8da22ea79e90b4053db688bb146d7eb046f945346feb797d46c9b2b4fd48951b69435fcfb59d6dab8df4bd6d95c8c244ab629b628f0345ca19bf0b36d822866fc2d174bda2dd) (br 190 (k 7 14 0xdb58d4325d5b3ecb0c0ca1c3c689865d99a6d9254b5f62ccc14f58580a1f293f47eac353256809477d8adad2fb96aba176c530cc77ecbc96ada9eaba7e951485014482ed75254f4fd608cb29c7ea86a2a4afb25b2b40d2e6ec5c3edbe979335164ab690148491304c337cdd7ea7b23) (br 46 (k 7 14 0xc730ccb33a60ac292b347d0c166e345175a48f3a31cc3c69a2ad0cd316a2b090b45d822175140da2dd12948d25668fa674d156951275214a71a18a44c2d2f6edd425c9d214c1629ba46d8efd0a24baee91894c0d1732d824ad174a523809234bda35d1ba2cc929be979fa81b76a2b0a4248561448cb334c32d0c154501ab8c130c859864da36d14054e18e6591228892c1404cb3d) (k 7 15 0x40c6599a68a5c6d27aae99a7eb046da06dd1f68192d85a8eb31a56e95a28501ae927c6aea4deda5746d2c2972ccc1a2901344dd9e9fa2ee9712b4bd6c948fa7eaccc6aeaa2ada7eb043148560b778a136639ba9f27adf919145a50f374fd2b64ac2b1a2ccfd376daa29519687d374ad6157525a6fdb55d3f4969fb8d25a7e985013145a514a2b358d2a287a8a68b74a8a036d574919266ebf48b95)))) (k 6 11 0x334512a491a7e4bab4b48c23c8da31cc35992e91c04dd0dd568972ceea368971b4b348cdd4286eaa28592b443f432862309147eeb468976ba9eaab31))))))))))
(br 152
(br 130 (k 7 13 0xa3cac5d726b397536d336e8adb68a0e34894a4958897d9775766a7ac115351c66cad37ab94533575b6a7acb14736dadb2937a28d122ecb9e93d3e89336ca52ddba282afdd54566d0c6b6ca6749a448c722eabb2e7a3e94f45dba66ce4504bb384c7344cb2ce56618a396ecd485f72f094cccfb658cb61a5e539bafd) (br 124 (k 8 14 0x5dcf55d4b45dab45da148f4ac4cc9b252afb6d2ba1956b713f57d4f998909931710b41a192bba8505292ed75655156d28acdb0b2c33656a1866cad439493349d5baf9334ace1a3895b262e2ccdb23ebb4ae46df28aaaaba514575778fccea637d3391a6e25775605450dd6b6c2314b2976eb5d05daab356da0c6c4cd0e558c337cdd31e524f4d0d4ca5b895350ebe4ce464cca5a3bf48b91b48cc921cbb2ad9a18e87b6d23163a0a4ea9c6eba576da36d239e9fb2f) (br 112 (k 7 12 0x5048948c919297dd74b292faee347da571743c91a8e4ae2e4a4b77da1ead2524bd230b76c98f3271a62d0497a3664ca6ba43ca0a535da297445ecaba8752828bd96da879b423691a6ca3e36073d1393ed0fa3a372d) (br 82 (k 6 12 0x1711716548791abe9792b17156947395852f2a29eaba6ea46b1d0c9eb062f65192304a32ddb230575b28a1c3ca1a5f179e8d9685654f6da46d176ed04fd) (br 100 (k 5 9 0x46cc0d05474a45da5e25aa36d8db47a561d45d544a165c5c959b68dc3c26aa22825dae99afb) (br 178 (k 5 8 0x8ba06c15d446e065bb753d0ad958a8d0d336da4646c68ab53d8191b5d4305b69186d5bab5f729) (k 8 15 0x21ec53742eb5b3d08d9a4dd236fdaeb0a2b46daa99a43e7a2ce5be1e2046da8d14dd3345690a32cdd15a6eb6d2340d74b3a1e66cf4568da9ed548a10f5457522d14a7a6e3f51ba9a8248cdb2288dab446d23c1a564abf4a35d06946c2d568d6a048a0d2ad288db55ca8aeb64df12a9e95a38b2cdd123aea7a6eb44575b65757568887ab57565a8a32e7a7e9ba812eca46f99660855d4754e0687ca67a1f4c54f4dd48c3750232ca346d2f4988daa7033ed6e14f46f07615d5b691ca431582429baba85d2c2baa5e8db04853765395aeada969d49e85a75b3d6145b92a8799343c8a66d75552baaae54ba90f9e9d65371)))))))
(br 112
(br 145
(br 158 (k 5 7 0x26cb347c97a3692d0497a868f8e44da3e651868f966bd) (br 146 (k 6 15 0x59d5d3f4cc605295c6aec1a575d177aee747d98659af43e9b4c0b42c4ae29ca92ad2aa56e545767e99e2c2857a369293655b451136d) (br 162 (k 6 10 0xc747c136f92ed7462a5237d3b7d1926d0ea229f2be87246f4226db48d9be9caf45f6522693a6c96ead) (br 182 (k 4 7 0x6498e7ca74894044bd3ad09394be0355) (k 8 15 0x2729496309bb19749ca37771b294e0682958a0a7efb46d2b2aadfb6a80b0694e06af5d06fb33a16b6724e6ba56af45e94ad695a4e4bd4a557aee7450cad4e57ad68c726d774acad1499c95abd62d81aee545e8bbb034111b4aeee93e259d264bba4f394a6bb852bac492b2f4ad2575d2038149e7255527a195526cc309ceeebb776ccaea6ebbe7d63abdf4306fa2ae9fddd41d695a2869fe0c59ec6caaeec0d04bbd5ebb75)))))
(br 133
(k 7 13 0x8d9b264a5c7d9465598f5b15a6fcfc136c72ad4656a36a527ab693a27d462728192ea3478639268f28e4ab311e59895a669bd1525524309b3395684a6caa2ab49a2e849956409492c739486cb7d139b29136d3e853e3450d6725ca353956599bf7712928d4e47a6e6f31e7ac1)
(br 129
(br 77 (k 5 11 0x9746c45dbe5195a5ba36c32ecbd15a8db64256b723c99a39f2c5) (br 66 (k 5 10 0x12746c46e832b2873717aa093fbaadaaaa2e82ce43051b55ebaaaca44fe8e949f32d) (br 187 (k 5 15 0x1be266a7a7e7ca0a96a4f6b599ac832aca2aa694a0a8ba5a93bed1b16e3f95f2b) (br 176 (k 6 15 0x23694a5c5b9466fa5282acc82a24f90958725daaf472c693ca517506bab2a0ab68526baaaca54745d0556b052d) (k 5 9 0x286abadac11f294ab4b737d1b1296092945dbe4ae378d)))))
(br 125 (br 148 (k 5 8 0x1b292a5c37e4b3f2cc4cc3dae89aa28da0cc1d4955ac1) (br 130 (k 5 8 0x634d9345011a27d5b451539609a2ad0b3619769d) (br 139 (k 4 6 0x12f27f390c54b8da44c944955a24ebac1) (br 151 (k 6 10 0x64acc51a5c89294c11865793fc5a4e25c6d294c164e9e2d1065191252a5649e7e60a14574ad60a565296f9f9bc9ca3699a5b1f) (k 7 15 0x6fa87274fd39157bba7f3314a60c6c99a7e2ce5795266b6ad2a493349eaa9ce844fd3a5e895acc9715799a8f5b1473fae8a3306aa5b64b4128e4b64e496368fdc49f925a08a1d1e564ad418da3f6b0b393a72aba562ce6647c95a676d0c1586db8d1349d182bad74bda0d9492a8e9fa86304898da3f5f25a90a669fa3f53))))) (k 7 12 0x892cc4194e4b9468bd6c8784bdf62e9b0de49ad664a8ebb1825f98e6492537d563052d18264aed264d9294bcdf3e44ec15672b0af30505599265197e274991f282acca3ad8b3558df2ce573308f91f3d2b5824492e24a99b1c9ba865063e5fb0cc118655976c57c92b47e1f1b)))))
(br 147
(br 148
(k 7 14 0xfb4cc8f1865f86ea7aa2b6d821b58d5057664d0c2674347db67d956b70c11fd45a1ae6b1aa699b2c31a6ed953d55545a1ac65dc8945cdd3e66691b7c6595553d613053f7dcbc26dbe648df65a6629eb315d2fcfdf691bf42ecc337e86b98f93763e3048925df6305971b)
(br 124
(k 7 14 0xc34cca2a829094f99adc99a8a908db176c545e86c1121516862ad5b999a72ccbd2ad2d95abe30e2e56c6eaccdb2ee46df117959534154724e6648646fd28a619be314aec7cbdd0e8296c6cb6a06619b68da864cd1b30d712f68eafa2f250c1359766d95647a372f)
(br 130
(br 102 (k 3 4 0x37497145d0b0489) (br 110 (k 4 8 0xc134656b3183031571b14360a728db6cbb) (br 104 (k 4 5 0x25e8d974a1a5e8dcf4ad) (br 109 (k 4 6 0x59adcad27a56adac11523fb2c609131b) (k 6 15 0x7d899ddd4acb27caf2eeab2244d93e559135b2ec3e9f61329d5b4bd4f4fd14d96b30a0984fb52afd3f0d94f4ba26ada1bc997e95ac116e25c4ba94932dd96c3)))))
(br 160 (br 128 (k 5 11 0x40d431be5d98662b42c98d92dd7ab3145659b2a52ba5ea06a9cfd23) (k 7 15 0x15d609bb4354c619b66eccd231962746fa5e32d2f37d6e6daf4c95998551465a37775754a3346cd75459185ead6a2abab1b2c273615464a99123a2abadf9f866a648160bed3728648d7725cdd8d93f46d43374b323e4a2fd2b50d6e374992958303)) (br 100 (k 5 9 0x9f966978b35decafb0bbdc4857daca6ec8d031fa979be478972959632d2340cdb3eee317) (br 184 (k 5 12 0x22e37e656d54d8332637cbd2316661a668d9b6819393f64626723b2abea989fd84851be5ebd) (br 94 (br 196 (k 5 10 0x48b62d0bed032856554c59596a99869fc0428501be9bb17) (k 6 15 0x40c4bb0cb1a66c1956599866da0747286c19b6b1a66819432ccc336d3340e8f6b1f681d7c30cdb52ab6599bb6520630e2f5315a6f8c37ea372306b2acdd36d663b91e2cca54fd972f)) (k 5 13 0x3747e899b2c65aad0336c9ec1903b6c5d5304f55abf4748c63d4f8ba3f2b))))))))
(br 167
(br 124
(br 129 (k 4 7 0xc114795a7a96a66df22f25) (br 153 (k 7 15 0x96b6d5b30c56a5acb10a9798257aac3f496e4d966e9b655aa4404a12f5576585eb2cdd30d5650d256d85091e5297a4cb2cab3998215a5e98acb30c1cb6d8e5793b5d1965e98664a8edf192439964184ab2d2624d56cd) (br 149 (br 89 (k 4 8 0x51d652a66f977451fb5143d572a72d) (br 85 (k 4 6 0x5950f4b4969ba932aab394262d8d53) (k 6 15 0x12d5154358c4314ca9a86bb1ac5699a18d5360d295da0c27ea0a2f1f50c8f285965395e649ba9314358d96669ba6fa6c92a86a9a8e9790f94a0adb))) (k 6 14 0x639634b4c937d2197a7e8ba1ecb21e9b12f4950f65936b327a9fa4a96a52a3a5ebb12f96abab092d57482c8686b1ab6a295b9f9539ba1edb))))
(br 130
(k 7 15 0x3ecc328294a6e81a422665198729506ae5551f4853db5b0494a7a8f9295166690d0c5e8a525ca12ccb7305b24acb3639334adba225715049d2859b3912b5053d47d334854a9b8a147eb65b4ad1424cb358227a8fa534528d214b9334e566cb0b3295f6167333ed17659864ad8e6ebf430566669a2242d9335f64859632cc32ad5b18eb399a86256a1acdbb2f)
(br 148
(br 110 (k 5 14 0x157a18abd0e56a4a6e50ed2b1a669f8a8d0e8a4fcb39ec2c4ae4aabc3cfd) (br 96 (br 58 (k 4 7 0xbb8df4512f7dd746d334859b73d) (br 46 (k 4 9 0x56a1e811b5452c297aaf5d4f4fd28acd) (k 7 15 0x15d4f47ea7a5545d9be36d155d3f53d408811b4cd3f53d168fd4f4cd1cdf4669faae85a85e5440aa2545333f72625681bbd9449acaae9fa2b42d0f4556b44d1b4fd57479409143f4cd4f45a1faae8f281228932deca51))) (br 89 (k 5 8 0x2bb2f26c544674dd925ebf4574fd326566daa70f2c2a1a7f0b) (k 7 15 0x32cc337cdb63cbf27ba164465976559866f9b7015c4969fb5117a36a4a4e9fa96a7a7125a910cb95976618cb344df7d9435850f85a5c5a468df571307514b68632d43b0849992fb30dfa4cc4750e4b3f))))
(br 160 (k 7 13 0x595214953d139a2a6e97a7a92d6c0bd859b681c95654f6b64bd034dd0f49726b30a3336725baae6f93747d6155e8a17b2b92cfcb687d1771a10649ac6a9d159a9e8d9594a1cf502c1286a98a1c953f4ad378589ca7e4e687254ac6fcde06dd) (br 100 (k 6 11 0x1454853757d3d5c499a7a90ab69bd944b939598fd6e90fadd1c5b90b659fb5325661a064e496b2c7dbf67e32c8f28cfd529554853db8ab66ec5c2ce56594aeacb5b7d92d8b9bb2f) (k 8 15 0x14754d174bcfd14757d5328aaac2f025a65e8164445c7d9bb2f42d02d0d844bc95a86b1c5d0b40d44a3aa64ce1697942d8b22375029114752ab64b93997c04caabe4f62e45d7a68481a8e85a94a2684ea4cd2f28aa4a7b0b45f1256d7740d0b37418f6956cdd97a06206bd2ad5fa393d4dd2185a95036528e50922809333eebe406a63eca12cc91404dd9796d2f4a4abb2f1fa6ea075312f52ab6609bb1728699a6f0bb2a6440d5b4dd7a294972cda13765e4cd37177a1c956d5556585a2f71))))))
(br 162
(br 124
(br 176 (br 139 (k 3 6 0x19699cad0349521) (br 130 (k 3 5 0x12b40d434fd21) (k 6 15 0x95a1e99e644cdbad6aba6119ac10aeb1aa8a024e975ad295654c89d334ea4ad7b4727e87a6690d7d43))) (br 99 (k 4 9 0x1772319661929506ba5d99b1b43d1719b33) (br 110 (k 5 7 0xc52362764b4124a8d9c4b2b624ea44205be7ed446fa4b21) (br 77 (k 5 7 0x8db0c4cb14a18bd95b2cdb13250d75a8b4238a82cd) (br 55 (k 5 9 0x2668baa6cb19651c6c6299a49c8c87a469ba86db0df65cac8ba46bb) (k 6 15 0x264a32dcc1675895d52555c82a531b11e558ab599436597e335039593354d574fd1750c8f266cb2ccbf48c6d99a81cac86304832066d2ba811c44b922579826690c0377))))))
(br 130
(br 110 (k 5 10 0x59cad1f17668d0c4856b53961ae9a2a0c6c8bc2c9cc0c5067333) (br 159 (k 4 6 0xcd1b26899b430bb60d5c6cadefd) (k 7 15 0x2c661a66ad3f494b342fd2b9cabab7a060cbae9756d3f4b7ab494b3583772669e93d809a231e2290f5d3f56f2b5392eccd60da49bac263a2e95a668f8be9853d2b56f2ed393358216e66b1d8d257612571f288bb40c9c99a5db04bf5b05bb2d0330cd1336ee2dccb30cd1336d2ada5c9c9964cdfa3f582b3)))
(br 148
(br 110 (k 5 10 0x19f6146715c2e9be47cbf22f43c092b47f42816442f64a42dbe99d448dd04d1) (k 8 15 0x17f2ff2b6251f19aa89a2808df545012fd0ccb143afa92b7ad2a88d1aec949599640ccb4ad0ba1d5cfd17e1be867d88663a3e7e944b1885df4b7302c9a191faf88d8c9a1ddea6a39635bd5f23753d08c91b25d143c0aa2a0af70a3ec5b993432872525680bf67e9713f4ccfd46cdf7d8fd37e5660497334df2a6aab82810cd6fd44d1a19435d4b73f63f23099aaecb50cdfbb8bd17536574bb3258e8f84da45017eacc2de5dbf58d2643cd74cd229515dd23b28bb886aea053d3f46d1fa36ee4204453eaba9e8bb36e34cd0fa9e8da56abac7be84c9849e9ccabd74970fa37a3e9e8da56b7ccd2e83e89a9e8da66ddc29cfa9e89a3699a6f47ceac1))
(br 160
(br 94 (k 6 10 0x1ba378ddbfb7d1b2469bd5c37522cc8f26cd848f8dd4ce36abe244ae7e36cd93164626d66315bb25161376062cd2331e1739) (br 64 (k 6 13 0x5dc92b1d1f13946cdf26646584fb608d952d74ae94a3d18225d23304ba4d095a5eba26e34609b449557b391762a3edd) (br 100 (k 4 9 0xdd4c8e2478dd51ce44ba466eb7d1b13acb) (br 58 (k 4 8 0x6e581608c591b349d185669b4658daa5) (br 52 (k 5 10 0x45c66830b1c6f3753ac6939186024e58a336a299) (br 46 (k 5 15 0x4ed74dd1badeb5abea3e4a87d3757d62b6ac684bb353a48cdd1b57da88c52742a8095d276ca99) (k 6 11 0xdd404375ad4eaa25760245061668aa274953347d1570250df45b646369826ed944e46d1859cc0551b6831d614c96e65a2f6d4e84ca76ba2ddbaa5)))))))
(br 100 (k 7 11 0x4e49fa569ea7299e247e859cad394f52dc4d1c9f98e6e899b238985d4c55c8fb7cfd9fab6265393f54a6ec5cc09ba48b2268c8c85ab659899c2cfd21dbaa989168521344a15445eb1ca89a2dd47e4765) (k 8 15 0x1664bc9491ce4fd09712f232945b95a6fb770281644d88da2b503510b3c49bac8a461d502a8a446fa4a9cc8440e2ea3838a85215e865a871748d472ac38af4720cb1cc5d4748c48af4ba31cdd344a8af4a248c50af7122168bb42a53a8dd12b50ca1da4b0d6cdd8ba94529ba8fd4caf8973757b470ea2b4fd5ec8d036518ac6b221bf17a892290951316464e8c313946db66398a4ec8c91aa6b322edd22ea9a462c2439368f13f1e37917b789ca5b174cd1b4dc27d1ebe2871754d1b8fa96ca99))))))
(br 102
(br 187
(k 5 9 0x37d1b4e44ae824a6869fa73552662accb94a3e9cc1491a173d08925d235e93d7c9924ce0b6d)
(br 192 (k 5 11 0xfb1925ea537b0ffb11411f5f28bb1d0f2825ed549ca53052533d103225235e8df6489d7ca0b6d) (br 197 (k 6 8 0x2535d54482a464cd177c97a64d54305f257571948a15ecf49fad24ba465555d45d617c8df64a0b6d) (br 202 (k 6 13 0x141544a2cebe4c9112bd1915c44cd043fa66c17c8a16497b5d1f29cae38528294aaa9c9925edf462a53751125071a4ce53051515a5231d4895e92d7c9921f3412260b6d) (br 207 (k 6 12 0x3ed033f8fb9998e87d7482e145260a91a527c9937504f975f22ecdb2ac9f82941544a15e9935515547e527c97a64cf425d692fb235e92d555f21bedb42cb740cbb648c6d05552260b6d) (br 177 (br 130 (k 5 10 0xd126e95d24a1872509f6aa8cb5553ad0d04a0abb2907513582a094339) (br 170 (k 5 14 0x1290fc6f27c8757d172e8a23485af932448871a8942bd) (k 7 15 0x3e47caf5414a4b5da42668219275b88b3d04c4b042d282c4975f2504a15e91f5c6535d0a18fab3be6826497a94a728784bd04a134494b04ad4e67b7d1f23e67b8514347e5228662a3f3d7cdd49e9f36d))) (k 5 9 0x5f44d95e4bad25f646bd1829eb3a96aaaf91be5bb2427e99e349b2be82aa91305)))))))
(br 145 (k 4 8 0xfb3fa6f7f136bf2731f37d2f) (br 129 (k 3 4 0x14718a59cdd17) (k 7 15 0x1939b94abe90a5e9c825efa52a6d5b36e2e4166e87d0d5303bb1ea9aee4710eb33140bd54be6a6af9be9ca5f1f658a198acb10eb329db62cc7d315573315b25cc1829fa50d4748541283377cc6c2af179ca8ea18de5fa429fa3efb)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, true), (101, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, false), (134, true), (97, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 0 := hmem (98, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, false), (134, true), (97, false)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, false), (134, false), (140, true), (92, true)] hsym (((closedAll).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2.main
