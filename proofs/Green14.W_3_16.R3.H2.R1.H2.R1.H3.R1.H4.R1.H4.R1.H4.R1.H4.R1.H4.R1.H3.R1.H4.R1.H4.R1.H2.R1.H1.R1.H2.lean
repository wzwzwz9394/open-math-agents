import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1.R1.H2` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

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
    (hsym : ∀ z : ℕ, 115 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 115 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 115 238 f := by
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
  have hn : ¬ Goal 115 238 f := by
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
    ClosedState 115 238 (0x8200000c0000000000000000000000000000, 0x2008700000000000000000000000000000) ∧
    ClosedState 115 238 (0x200000c0080000000000000000000000000, 0x802008700000000000000000000000000000) ∧
    ClosedState 115 238 (0x200000c0004000000000000000000000000, 0x802008700080000000000000000000000000) ∧
    ClosedState 115 238 (0x200000c0000000000000000000000000000, 0x802008700084000000000000000000000000) ∧
    ClosedState 115 238 (0x2400000c0000000000000000000000000000, 0x22008700000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (br 141
(br 136 (k 8 19 0x16d34cb4d7c62b84afada62dd4576be62ada70ccd4b2bf47171b4a96575375a6674326e34e8f270e1999a261979605993259b2a4aeacec0a4f91182a1ad6b1aceb8da464ccd99aba68d7e9a16bb4a4f4d5955f5ed639b8aed34e157ea631cd330e8f352be49e861be61ae287144619bf4d57e6b55127439324d55d614b69c33759d6313eaa96b5b49e9a58d9b4dd55a1829ed25ab0c9b27cbf16ad3112c7a38a6d9d8f434b4dc697390c5306aa4dd5550e6a50d4b9ca67212fa51d4b4b94b5f51257d434d553a68db2fcad2c5356257b57d276eca46195a57d352fa56ca4699926193362d34314c33269b852be4a69b693d96224f4d28e9a946afda52e116a9a9c9f31d8d0fea330d8345) (br 124 (k 8 18 0x60c7b19a2d58a9320c27299b8535294a94589094a8b2789ca76a9b84a5374fe14b354261ec315d5356f5ad3b52f4627929495394d6ce45a5c0ca4956ae1334c961a6c498c97da7c4994226ab88b1a1b758660992a31721f4c50da62a669320c8b4786d1f58256894c9d3554cc526c85304837d8b9304ad5b49b3858617f3521261a674326d46c72c251e5284a2a9c947256424a49ba76a3c8458a6d8a4d490b15256089b2a6c5618388f660cd5094953931592a7121629725a94a6494309c4a68ebdae6afa6ea19ec4896aad5f8871914e50a5496a7f10c9093c8b618bf30ca52d48a93a62ab58edb) (br 132 (k 7 11 0x93945b8af459e8ec927a908b1585219dd9492a8b5f28a9ea4f531454953950ee24e61ab3858b254736cb08a7c4b4c64d0e774d14349d5f5a52e3357dad857ecea9b45812c69a14654dc463986d1485bb2914661b0e9b8b1b68b0d35334ed45af89babf4d0d1a6a7b1556da72f) (br 144 (k 6 12 0x51d4358d5f075689724c9c22973d6756d2a72d275636928e585b14e66a4ed474e75ed096351d5552f26a51c38517728cc39a9325e94730cfb70b0417b535156357e6aa38b92d4bd2c652dd) (k 8 17 0x60cd54d0c19acf43a963254351527422b473fd2f648b0b2ab8d6ca55a45c942dd11221d2662b0499b466a0c53266a8aa8462a5a93864b166ad11799aa4e2658ac1a6864b02b0cd6ca1699aa6e96d3463a4a5ad1c4b66a9dacb432774b70ce46489d689c250d474d52d17b3925a5554b9eda5121c268d6cda36c4f9b67f0ff671ac75314afa9c3149968b024d56231dc2890a9a9da2c089f2b5c26da695528eafcd4a3abf712ceb1abf7b15f9a9476252f4e535b395f4bef75b2b6aaabfaf2aa51555ade846393ed189ad6ece3eef7930a92f5922b5c22a5a385171aaaceb1a4eafab634e8f772be2c24d0cc9b19e6a3870b4d4b86899258afc344fe2c4c93466a54cdb2d686c31a25ab1dbb29)))))
(br 136
(br 109 (k 7 13 0xc324c5896a669fc3fa7cbf17e672cc5f99a7313626ef93757e5989b27cb36259266c9c274895a8a96192f53884d0d274bd3324e90d7d6759892a5f454dd0991b4c186c55994e50859b156a58a46186b3273235f8b548c99accc36999adf112569625f85366693ab4b57c893ab47f2d5bac7) (br 77 (k 7 14 0xcf5ac51adebd8bdc968a30ebaa8b4c64a72c7129a2a9a9aa4a5166ea9b7c1223d94f1794858ca4c92664aaea6e534cf2e3952debda1ab8de45d6e2d9dae734b14626ea3cf8e6339434e52e3fade29c891d4b333da650d475ad8e4dd252c5bf0917b699be272b3294b497ecf3e697210da31cc9316da1bebcabb6dd78598e7062fccf328bf33cc5488cf1dc973d8599164fd6cc766da727) (br 69 (k 8 18 0x5be9b3316f3fea29aa4eb1cdd2f14d99d749398291d1493d4c93d1c4a5354bd516992e34ce15355149430d5345e8b354bdbe545635bcd3848a6acb45274ff4be661beb325c9f34e4f5b2a6a3a4e34ca6a5f33424e116727adeec90a8a99a4e34d3337d27adeac4f8a2b1d4617e60b7cc729e9cc9d3359894a6ab9adeb3ae297a67454dd5569dec6f9fe53d8e54d2590a8e9b8a9848c727d4d4e53793887385175355d2a35b4e53799dac5ac69bfc7098a69b1c6ea9b2928eb5c36722f6c534ca7db68a928a2accdf126c734e4e2a57b314d349e6e22ea69a64b1a66722ec4ede674b) (br 61 (k 7 15 0x12e93ad4ad15abf12e3fa7ca7038a6acf09e931fd7e3594eb1852afccf6fa8c83286edb96afa8e99b26adad64cd5d51ce6515891ad5d6f9432fcc919e64d2cdf234a951acc56dbe4cd464b937294a1a8c92a5e96c309d225472bac4eed662cd5a14647ad42750d23d66ad6799228eb311c531fc8323c976298615a35a8eb323c9730f3619247a7ca330f160cf3268ab0a5286accc319ea325e96d3) (br 53 (k 8 19 0x13538459aa284b4c34d3aa29ff33166a9c9c67a869394e4b8e618f431394cf4e8bd45462849729da663d4348c31a8d66a986facc2628cb3166d333a8f4b19369ade4cdbe938a1a8c5192e4794ed3266709a66f90e5994ec351e97ab1a699a4e14e9314ec32b66f8ceb3a5e6c93843b0ca7286a3a595b31da78b0a3a593e24e46d2d660e6b32b4c725c8f0675996b5b69dec4ce6a31e8629d1a70906267434d4e137d861c33337d35598cf2b460ace4f6b) (k 8 17 0x3fd4567d09034d9aa6ca535a2a5e51672df1464f9263f92f6315d53d395153a7fccc2a66737d6669c9c50cdf4cd660df25acd8e1be6e9a26098eb333d2e0c6a9966df64d4e096a9a46b329ce62fe47a5d3308712cca279394cd37b6b7d864a53954c2cc97430cfa1d7c9ca669499365e6ea1abe8d19a6f9a2a951825d6623a8c6fa9da6096c72fc5491aa33fcc48655b52eaea8eb3146d31dd2c0ceb333c3f939be37d33518a3698a191a548eea31467315a1f86ee2497574ca4cd225c553b698925d6d57476b3146d3a5dec6fa4e2fca18c799a72b329c31d334e566539cc99a469ca6e54a8c6392e6fb0e976b))))))
(br 96
(br 81 (k 6 14 0x476a3392a2d14045ec8490d7c9c8aa1ec7f93b6388f395747fb36661d43f2f48b4eede1ec8bb193b1ec8b3361f352640cd9ca9c932c5926ea0268aa461a1e7f) (br 125 (k 5 13 0x4bd4e4793e59ccc670f64797e4993e7f30c51566971c24e6a268a42df18ac722aaf9be96a4327) (br 97 (k 6 12 0x4ec8f1454de7290a76df059b7c4f35dbc549c28b28a479169708b4ecfe4ee8627647acc9570b1ca3a86998f6458c79dc3c6f8b32e4ad29dc2af88e9fe8bb1e86515534b) (k 8 19 0xeec718e99afca929cb7ac2a9a8a384b13255351d8eb349c63a66939cc1433549cb9384b52c58e6f833ccd3e37d4e18e18e7fdae662e5236fb8527598fe6b0c727c5ed6352d8e99a1e6fa4cb612751e86c713363dac63cbca737c1264ab1dc293aa6a29feb31fcd75b1bea1a1e21c9f629533b17e2b8df39a8a5c9fe49d0f514ff599ec63aa6a289f1c293accd623d8b515373da76830b12958e4b9be5481ac8929b1d3e2c23da5e6f95262a05453fd4e4c8df22424cb16391e7fb852711ea2b15668b))))
(br 111
(br 148 (br 147 (k 5 10 0xc734d772fc7b3122d4db34cbd31d5a56d4b35acc26d5a1ecd35a97a58b3cdd) (br 144 (k 5 9 0x624b129ca1a96972c29dacea7aa6a5acc9d8f65f696cf162dd) (br 132 (k 5 10 0x8136c409266daa462d7520c6fbe93952d262f5b7512469d93652c9bc79696dd0c265726197ad3) (k 8 19 0xa9a474d4f52f53ca6ad35b50c9b8dba1e4cade1c1025eae4cf488919ba59ae491b8867c8c35a4c814d5a22869ad6c9acec4ba6cdb5893565c2fac0deeb6b8ad25f6cb4354d4f4bd75536034505d68b5b459754bd43bd9434dd5b6ad7b4d8689529aae3457dd8c2c68a1ba67d150237858d14bed3543498a6d6cfb2a6b3a9f459a896acc896dd445194d54d6a63943152a1b8a930b16792e6ea04628912f686345a77d0c534da23156323a2d2c5a6967da5e0d6d14044e95a54b8470e85260cd4b50d5c57bd0d6c3de3c709a2cf4085e91b61544814049697aa6b84d19a8b1dc4274a35997e5c96ad116a4f563bdb8646584a6d44a6c05b739)))) (br 144 (k 6 11 0x2352d37453c67d8676bd29618e5cd453959d4f9db845453d53d459dd942c2bd594e19dd4c53cf2294dd5c9615167335) (k 8 17 0x6249ada4a909b529253ec9b58ae486a3a27aa6b0287cd50d476f22cca55c9328a92f45d254351d29a4b96652ae44ce6a9ea3a86aa6a215b4dea335435234753b4f54b26b330a59dac315b4b8430ca52066a4c84b94a59a466ecd57a205618e93526aa12669a2a2a1a9691c7469aa293d345c98a63cd5a209b3fae41fd332d6de9d07f5a66a97935296776116661926c74ddc33929a4b5514ce5ea29895355d9c90f49d2d1a662aa437553996245b4656658eb0a8b390f669946709865992e5890229d4ab99a8a2ae4798bc0497a46a293b929392aaa8a2ab1b288d49c6d94b715ac52e728aa7a93d948aa7b53069d16e2b2a2a9cc8d175e90d2969d9b74326c575459da7a92a7297d445f4fb4de5e5c49191db49da46d349e9b09)))
(br 151
(k 8 13 0xc389e56ca73f89bc555b517167b33f6b0a764929265a25ed668b0b95149d51864d84a333df27096151515809452bf4d50ca2d461224cc3132a2a2c5f99e732c2bd901b68ffa8a8e73332d69709aa2c9a98ab3252db568c316cb30ad6e88d529337c8c58ab6d1e1395552db5899cb555ad987695554de7622c933fd3b31d449dd0c404d645992a2868d6d6b9c9337ccd546c70974c86348d464a44bb855a19cc31fc971464bded9b3d8b3455230a7519c2569335b458a69930930ed2b3656aab39384a2ca67631cad05c9668f5390b094a5b6d3)
(br 146
(br 81 (k 6 14 0x13b47529544b69f290a724e521a1aa34b23a7c97a5f9ba6688ed448ba774326d8f7b27252d5f5465250d5f7ca436f1a290cd47f07f50df24ee72849353e643330d19ca5250c7d84a42d32130f) (br 86 (k 5 13 0xbd1475353593ad28aa9699be55109d685157cce49c9fee11c263951385a729) (k 8 17 0xc327cb10e14d58e0e68d386663e64e87dac2e5662cd864ecdb5897f431664594d4a43fc7470a8747286a9cd58e485099993526c8324c64acccf938a3c2448ca4e1485a64556128f094861e8f186879a65383f9b667af4c319eb5266b11b6a74794c5888d26b2726ce1b589d2fc9f1227fac68629ca651c93a66a1a6af954469ca4a8ce458a124cd394d5f3211f6298d24a8fee147974639a64b8c7126b94a49d598cf5f96224c25d92b336ccf34d1e6709d083499b6b16393e6999e274b114d8631d275f94e26c8324ca713641b3c3f94e87a66c3172d314d999a6db479c45c91d4e8d325dfe9484e9422752d5cb4c84ccc9ac9d0f479ec70916474a2c24d12c252d2268ca4e1485a63e54d4766628f094851d878206c25cb16a9a8b475364e99)))
(br 156 (br 76 (k 7 16 0x28aa1b44e12e4dd2f46894270b24478f638516c32f6a733c678b3b68cf30d3ba18a7374b354a8c7f2c2708fe2494d59d5d5aa964a54d2deb4ae6aa8ffc3cecb4d2d46296b3ab76f4dc96a9eaaa7b292e2ff14b5ca52709931d0a3b896a384d23fceef64f468ca4aec068a276bd624ff4a4e190b4c324e18e9f27fa9b33064accd333e5266d6b166db3ee8f27) (br 71 (k 6 9 0x8b2f6a59b6d349c8094284972c726ab2ccc5c52931f4d48e9623a5ad2d3648c4d9529ad36d6374c331df6a3) (br 66 (k 6 15 0x22d271fc3fb4c9a9c2a6ccc5cdf244a525cb1c4a4a1cd484916539f668a0250d349a9353e676bba9a41db929204a5152f9ba8c931d0610e67cd4c91a34d998c92863aa3) (br 61 (k 6 11 0xcf16ad30c53751669d2c7fa9b3308924d925356b6899e246a6edd751a25e8a724d92678d31da58fe202a6d15373fe661927727c3a99e6761c971fda6a3) (k 8 15 0x52d3325cff0f92969a94a12c7434425a693901285092e58f7f1a6bf8a1424b96393593a67a7109698b56dac6a5a4e99d0c4b972235092e58f6b29a9a935d0935474679f32953702325092e464972a1b88f9424b91f3354a6c23e45397ec9424ad94ab919284a86a20bd94a6aa6b4cbf1429bb3c56c9b9a9a694b1e025353b136a19529a9a63fc74236a23fa866d0cf8ea9a94dd42d3353267667a9b3368929276f9276a1a8b3590a8cb68e169a9633e66147459b659936f94a5092e58e33ca1a9646936c719ed35199c69a96999fe4b8812850963a1a11a70a2c4bb4c9996adb26c9333894c24224b963becc3bf8b54ce861f250a125cb1c97b58c7d35231a3751926899f1d1926897e4ed8667ccc6499a6899f6305eae4d19a93b7c85ccecc37f95120335a68b92f652c70c99da3a25ccf948b9284a2c24d191b4d4671))))) (br 86 (k 7 17 0x14d2a3354544058e2034d545a60cd519a663d0d51a594f3ee4f291556350160551516525e94a18f454349398f29a6c24a8a6a868a7b4ca69f72794b8449e6a8494b58d0f49d338abe49aa4e8a92794831e7652e6e94a4f4d849357c90f49dc37f06055124e870928727949093861a4cd018add44d52780a1a8a981544b4cd5437c886a674d84dac9aa2a33e521866399b4d848a6aa293cd509455f24a5c361) (k 8 19 0x43cd3068b0cee4797e919662fccf17f7b19e4f2cc96698774b121a5dac48edec9b0e2527ca1287a678f6bc99e9c30e6a8be4c9ae1d77ad863d2d6f61d7754f1652c84b1c42646d3bd9014847ccd6d66b15d99a1e1dc470ec6345ccf23a91acc689f264926bfa590f0bfc78763bd2f1617f8717e671fc97bd86725d0fb59ec4d602648c758c5aa2e6198e3a99b4b546527c894c8e1252e429b0c3c858eae864b4e12474f94d49ac84a2c061f3b)))))))))
  · exact (br 77
(br 147
(k 7 16 0x28a2d8fe90abcd30a52c4b357532294b18488f1af65d5e265625297f434d52b8b8992152b68c4423d6b4cb0e1274d4e6124d52d1012c6527c86392e47dee33438bab4216d6a18f650c532f89f212b1324c72b463accab47855a64852b47bcb88f1ec851fd7f250a5398bf3f92ecb080a4268ce66aa6a321224c9a68aab437ac240a6a8aac65228a2da4248abccb31ca52c622df)
(br 87
(k 8 14 0x31240b455d2971714e6889bd2cd34c853aba84d9ede34d4ba3ce4958951a699b58d1264baa18d11a690a5687a64a6142993884cd2d2b34cf65ad6f18ca5d4d0f48d1751c9463a1a284999c8993e44ca864aa1ab42df378ba46948a3d2e4a28555194dd9090d57495a46b7b44a71a253cde722ce8b86b5aca359d2c57e969bdec51efeb5dbcc784c4442539133454b56140917574a59a7099b823ac49bb24c539891284b14e8cd314b155c1c425624048d2c652a68ad374cd274a13441d522b19a9392544086335cdc9cd6c90a2f2b88a3adf)
(br 111
(br 83 (k 4 7 0x689224cb14a53343598ab1) (br 86 (k 5 12 0x4e50914270933195344d55b54d3b849355463270a4a96c5d0d13295962424e148a2b29) (br 98 (k 5 10 0x4d529484912651940511122334972e86aa693288ac4a1) (k 7 19 0xa11948f274951355651594a225cd5d9ba1e213355344dd3bbe92d9aa568aab329446be25b3b56d2b4dd1145f6e4852b4dd1145f424245e5095666b21385112760e5648f4a5114cac44091e4ea2e8889d4348f59a946892a2254a50b1ccb14a7096743c4b93aa6a535f265622c59ac3))))
(br 99 (k 6 11 0x2ac14c7d5e9868f1c4194d32f58619a8a9a65eb0e7219290a120fb3945d4287af64a21e43b44371f50959a8c4e612285293e64aad1a292a569ca1311) (br 135 (k 6 12 0x10931e3196648d5b430775ed2b4b8e63f922345194253a51b2c162ab276f24b6d63e6ba48d3b84c1c95a965855320e65d168ea68e191a3b25) (br 105 (br 131 (k 5 10 0x514889c27cd746f61d6b1932524a90a460ecab9bc24a7) (k 7 19 0x24a88e7c57e764797ba1a56b19fc0c357686968fb4b58eced18a31daf695a5c25286ce561b38586cebd29cab2ceb392e1c59e8a55ac37f5dc88a8624ab0a728892dbfd2c91b074314d5192da1ceecf6f056d152192a22073b783e1b93a4bd145b28a7f253219c921a1d1c519114e4a3b78a330c88c24ff37)) (k 8 18 0xfb4b0ec29e969dd7d7741c2b4b34395b4ef3e22253a0f4b50ebe52d9f58529bba2e22b4b4366e3724ab1953a188f58448e97530ee0e061d0e524e507b2ab74bb38a1a0e2b5532fc6f4b23e2f870344fa4e65aa19091dd9c5895a77346bd94e6328b2b12956d150ab928b1848eece1df46bd8c695dfc4a545586ced1af7871577707d0eeced18c695d1c9295156ecebbb3f17a5a5c157254790a29d5a122771bc87659434dd1703e4c6c34794e0de0de813587d4789cb31323e8eece25aa293b2529e0e18c3b5ae6e1354de0e4cac4cb324bd2b52d8bd2d4618acb1c413268d2d622c54e5f94b57d0759a8ce76f246a99434b62e7f)))))))
(br 85
(br 105
(k 7 14 0x202b511211284c453283844a654a42acc2556a61a3c23d665aa9c214d62f8fe6381ad4688b1dc247a84265195098648b3440a4229ca5b4642a66224460226542c505ad2c598885ac45220fa92c4499508529031121aa12449912329456124a53524f11808a3214892649d0fa4e5024c922b5122b325dc2ad)
(br 135
(br 147 (k 4 6 0x6fd2f26aa9a9a7ca5e5f) (br 146 (k 5 9 0x42519292266956cd4ba3b84508a12c5a2609c233633350ad285c260d34564996894260a331d) (k 8 19 0x1334b54b1092792e66a2a384f92c5094c8993d90942cbc58a0284d34509323156a6196152c62cbc7b538a590335295a2c112a508a12b6fe2a6c78bca11192850d4565e8ea9690a6b6735868dfd9763c9f41a8c50c7d29e6a304d1525454f515466669696127c8c98ab39d89ad0d3bbfa56465214aeea091234c5464d130666a5a57350e6a5a664fa573b51ed65247096b593048ab44f90ed19346631a2b34ae5e14ae1266c125f012d69a29612cb0e696a2a14f35808539a3355249aa5f1d7090129c99474b57c935908336673557c9ac861307)))
(br 99
(k 8 14 0xb1254e11157c942204a19c848cd458c6b978ce999fc97c9e121fd4349cc5809434e632ad058ccca525452b74a619a539296661828567164c599a4a531f248ad44ab0c938ff0956c444893e5288924d172d47d25d8a08924e665345c7d5087d47451564692041b51250903110fea568b042b4d19a867508fa4a8a18c8a17084e6973511b430a1a7a5e9b98c3064a8bc644e52f6887d50b84344b14a50945d2f4692f70e1cd60fa498cea11c295066a04911f485425424b4854e509448a16e9194a9ac8e1a23ea3488c64688a63e9214ab8506a3)
(br 147
(br 75 (k 5 10 0x629ac238b9212d583454a61d8c65150d95d3c9a89a8a6552347f8b8c68f) (br 87 (k 5 7 0x24414b112c4a68514222e95c452a45e5e99135295424d5a2c1) (br 57 (k 6 12 0x2cd1797a72990b34cc442cd6a6297e7b222a6a6a344c5274b5a98d12d5bf318c6b4e92a9e9127489215662942fa9eb52162ecb0fa359065f98a3453ec1) (k 8 17 0x4c9a231a568ba44495494e53e59a2e95c844899b452d45289f4adc23e9322ccb12fd2218c853c8a2cac204a64c9a29f23317608d1264854e87b5accc1f4793449d2d56616a6b1265f16a8f0be7b8b94d9594d1265fdaea74b22e45cd12648bc84b5b1863d2fa1c5ccb1972b27e667f32e23cad11e910e4831ee2e1d842a6445344b5599451a2a5c843cad6a625eb7c5ccb197533f8aca9a5e3d85f4cc47658d65f87f17cbf03b4acb32f89f2cccb4ad2fa78b5a7d7f332866594332cbe5fd2cce3702bc98be2b6959965f998930f649ace960be2b15b4acbe65ccf5e32c5a8363191c2b17c498be319674bcb97e1978b93e158f7430fc04c6388a9a49a6a95aa6cb4bcfe4f1023e8f623c7d1ed220fa47a44f21f2ad314a52650a668934e861e5e65d4d1727cfe5b))))
(br 153 (br 87 (k 6 11 0x48962891f44f8763d8fe4ac9f1150945d06304992fa84488a11f4c6454fed12329514227ca16087ca7297a525330c7d429393e60ec5) (br 81 (k 6 12 0x4f12150982bf23c9babe11f6f57d4f9a8fe948bf4dd552849f8f0952b68632cb53e8914548d47a7c22559345094a66a4a4f946868afc8f3fa331709e4f83b2b4a13f8f62451f67) (br 51 (k 6 11 0xee479965fa143b8f64fa57390c54668eafa5f150c52d60e315323859618b59b849f45c8d18d223150a27d8273) (br 45 (k 6 12 0x6327c4fa2e3724a1fa5e315964f0855989e3ba2f871071f43b5698a5f8561f8bf3d909264b54787330d967f) (k 8 16 0x1072cd1727c5fa0e6306096ae14648d3b85d244b5215662362e50d3e41cc76f0b3afa862be83a86e1234ee8be1c2b6632f87e2562eacacd22285257394551e17e85132cd17e734560e2cacd1124fa14b1b0ecdab63dce46297ee587ecd8f673a181cf321cccd1951523aca7707b62dabd198c4299a39c5e5e2d44897f152140e465174ee5f9cd967f1430ee53d9cc52cc6323317b78b345c630f8cb07232a2ae59dc099063b039454ee1dd978f1ec23f1e630cdc8aca5a8e7173f8ac304ee1a262b2c7b215668b96b50d3e1a2772fc9598a1d88e5fc1c8b8ac3f142d1a2f2f1ec4e9829593ecb3f8dc1ee2216a42b8519334c54c8a513a42b8455314b5658a11225087641ab42b4d13b88f8b18a1d88e41cbc852fc3f2565f9ec2d6ce2d6aa12c9fa188e62b2cfe4f))))) (k 8 17 0x2248307d2651751856a10919a8399acfed11328c90a9510ac508928582429322ba84ad7372da9a99b23e876756c3853ec7acf4f25353084a2ba33189eb3cbc4be6a46935486871751d8c589a2264ad4e51a23c8d15917a18a71ac8bd0cc60da40b2d7f50c8f4ada30ec4f18c90a5b176289096a1794e47877677098f45c59d3735a0e5f891194631f51e2851d3e4b12948f351672734f4deda3da0e488a11f57e344f926491195965b51e8aa3483b1e4dea612a4495a4f1ec472845741c8fb3b85462844485f1ed433518223a0e42b142fa355f4b))))))
(br 101
(br 135 (k 7 19 0x3eb047ca12ad2d4538a7629863f92b4b97a4f89f519093055a3456629cad18c9f4acb30f8b31464f95a81168b528cad2cc7612fb38c6a32cc93451464b8a32b68a5703e56a972f4a311a4aace8a429cc4d61224eb329cb5688c52b4a570a7425aad315c264a130d) (br 111 (k 8 17 0x494315c284cbd3545c386764e52597a6a88939484b52f4c134509a9a049aa221833548d17b7901426a68f18a808ad608b530622849a34511120535609a25a97a23d4a569863f8195a2b5424e129cbd2b546304d12947f28c84af4ad4fcdc5398614e51b84974244ba644bdc28aa8a80a12915689ca5a93c056a151235465994e93ad499689095eca4568b330ca5888488c240af4a52b6121b47f2724bab4a3295c249d1d2951124e46acda29d0ad70a1228a93ad5a30d) (br 147 (br 75 (k 4 9 0x8f2534f4962e0c98ba5633bdad4a52b49f) (br 63 (k 4 9 0x95a64954790eb52fc5fab49f) (k 8 19 0x13a60895a049d4355a52a4c4a9666090e7b2fc5293a8f0814894a4e98a569829f04790e995a90a6898a5e98228eb32f4874e8b3166875297e18a99275267314a4c8b52f4814e8992750e256b513ab34997e24c5f2fd5a2b126628b321d3a6097a4355a5f93e3708f599263d8a5304bf1ec933990c222735a9822242b88e258c62f9cd6656894a1a39accf62cc734dd0e5f9334f93c4e97a23d4a4397e568c52b53e5b))) (br 75 (k 5 11 0x9e91d9c9f0c12a2b52b4e211eb530ca72949d2b51a4a4bd2b49d628a52b5c34b) (k 8 15 0x13323a97a461bcc7a2ea7a8e275290eebe7399e7ca986f598714648d2748104e8ef393987a3086f4599e1c4de6a4bdc248539a1870a1c5716c94a6e6f18a83a2e2c6b363d17238a728e6e18a5f96793576be2ce86739993c97a46246b32bf5359c9f9693748db5908e15462a2cd1758c9f24c531bc518a73b891344e112c70e0d66304b58b9cc38519378b5166c550ce64f99dbc598499cd5d16627ce5155199c4c9a22235125232be56a1394998643ad4bf09d49a6e5fab439a2ad1b1e428c34ec3797a4b27a8c9f999fc5a97a45c775386629cf69d88d314e11ed6623d5522f670635fede8b859d7d1733923c3d0c1e8ada293923d454dd825149dc3cd44a5024485ead5f24c881244b36493720491194a768a342cd924c9375293a6184aca5372755a22b5323d3760b85474b)))))
(br 105
(br 149 (k 6 15 0x4452116a6fa4e37d4e0a64aa5e0da0c871fd235792d4cd4b61cdc1433580a427c993451114e4972cd1e495112bd47338e16fa5f292224055ac71930d) (br 157 (k 6 17 0x137274ad059c9d508ec4f27d7aa3294c92540ec9f16d4627d5a2fad4c3186c50ad16c2dcbcdfb38ee4fa9c08c3f5d4572b547948e62728ab8456a85293e5214ea1ab30a1254c3518a15698ac7) (br 165 (k 8 19 0x8731cc309d598599bd4ea325c0cd4312ede6f8e66194e2b52e146695b441d9ba7dec349bf8f3185a94a5093756a0ea329c7325c9e16a6186756a3ca725cee444a78ae93a8f2920e2590a73598a330c80a4a50ab58e6b0c623cc328c7314e5798cd6186578e66b278618e65790e6b6386c4398e619464b851a0ea1dbcdf25c5392e4f18c5395a4b9dc948ae39acc9296a61b1cd62b1be83a8e23c6518cc71bc732bc3623c6331caf2cc660b5b7a3ca3514b3918a325c963b0ad18c774792e0ad286ce9b9ad4626e4ea848913aad579450f94468e24e8ec46ba70899a4e9cc45154d55a9d14537a6a88992af967bba4ea3ca5667b) (br 173 (k 7 13 0x15a628af290b394d847c92270a74814345698ac72129a92d4e54549c57949671dd02284e13261a21294a02ad212a1986a3639ac84ace9a83348c6315e521ad028693a28cad638ac2ca1a5998a142a320c9718c51acc770c351b1cd63b13d5092a0d6c4a8eb325e93a8ead16a959484a6cf3341cb0a532f51cb0a522cd6b2743d3a4454d51d290fa6f987354268a4261a7b) (k 8 19 0x585450bbcce2269e6aa6d9d7f43c88d7c2655e6192e4789d1bf45213294356623c70a23632135f31cbc3f9be26aad5793e3bcdc56a0e15a5e8ca9f5ed064789730cee0262b87e8f2ba3855a0f68e9d59a1a30ca7097097a393f268792f4d523c3d9d7b0bd2d542628a3a2b092450156b1c2d4c72b51e6192e539dc48992398ad6391186accd613a86acc772469384f43cdf61ece16a5790aa1314ad6385ea3c9729cee3247315cc7435666b1584f9c2ad30ca31474ea1ab309b986a393c471bd0f21c9761ecebd8ee59880ab58e6b2585395e4391f6731c7718e86acc51470a750d599454dd0d629ecb76b)))))
(br 97
(br 149 (k 6 14 0x1ac7b2cc8886d14b39515216f8862957f31d7745d5f3388f444af90643b7c7b3f92e37d5f7b081274c743486bdc3c4dc9d515be1ac9312d8e4ba1f4b34e0ecc743ed624a9c9fd1e2c4e1305bf33) (br 61 (k 7 17 0x45d454bca7057b394e319ac9d4dc224c1344c52f94e599431833761d7f57d471ac62d9c314be4f2ce96af25e45c8fbd97e23ace9d89e7f0ee97434274972d68f3756a57888a65010b54be5286b856651b7c278c65993ba2a1b0f) (br 157 (k 6 12 0x21c9998e8325c4ba2e5fa8c2b4c128d8e99863cbca33061e1468725cc52cdbe5b21e6f98e2b1322249512a44b1c59d37dbd2c31f0ebd94fa58bc6732e56b5f0f519664191743d4e6b) (br 165 (br 45 (k 6 19 0xb12f49729c1554489e5ea8c99358c7195265f8ee4b94e7157cb318c4ca0268a345397e59b8415a57966936f92ec5) (k 7 19 0xce8f2cc7743c970bf5194a4992e23d0f5387223cd42fcc72551e3b92628d4e7111e5992e28d0f53b84709624b94e87b14528ee499660c6a9a2f6f61c1caa27091a118ca5ea2ac751850d463b90f3751c6e2a76f45c372184a9ba3055a53a8d472788f375472ccce6282f6867118c49b155e31c6389994a6e3915e518962321265166518964f21260af5be24b4529e1e6b)) (k 7 14 0xa307d1655a869664e58adf09329ca394a8a28c7f4eccc272a794f6f425462cc234e197ab6a38e1b7a86c7b5899115b5b1c4e4652f51563a8c7fbd8a296663a1b2f4454d48d432ce3bcdc5995e2137b4992a1c2ad53c9551d6dbe4d50d5154d3e5231655bd464195ebdd0c53d1e1e6b)))))
(br 81
(br 61 (br 134 (k 3 5 0x17b2cd5b43cdf) (k 8 19 0xdf25ccd06bb38a2d2c96d8cdf8b82bafc6b29cc64f8a5a5e879ac832fc7658d0f4ec5fa2e53d2f86515394f54321f3b26b4bda94b2866fc5d2fd38a59ac8326651696bf29f3259c4f63c9798c9fc58bd296979be6b15a8322a45d45a5afca7bea0461d7f267174bd7e539667315e7094e2395d29d6a41ca75e84cd61aeb844beba632324e5c2ad235669d059d9e6629dbe09f432b57b0ec56acca711a9a9c2385662394f67a593917a53b7d439d97b4ee5e17a50d255f94f4b8bca445e66b3b262bcbf1335f95e7f1aef69d817fcf8bace50f1e2393c5454eafa586b20ca714253af5bf37)) (br 157 (br 45 (k 7 15 0x22f554341ad5a419a2538b25f8bf31cfa5988f351512048e20ca7158406a2df4e525d995125cadd28c74a50dc490fcb86b20cb329ef62b492a0e8795ab39a8b3afa34a9a529b93a4a66687a1a63b844e666879bf19) (k 8 18 0x22e5329cb30478b93e073b3a9c9e13ae159ccc59a2e5f88e0cf1710f6738d2d0d1670f0b33063232eb3305c24dce223b1c5e84fd3d0713d170fa68b1ca9c3d06142b12d450af4b3a9e94ccd0d43ca6096ae95a1f93c6fa7c571c28c99c9ca2a56aba8ca1d662cca112a2bd2d0d5f8ec2ccbf4e8b32b4bf4e65228489254ad2cca76fa1a54cb329e1e29e96464e123415d07431063391d8e1b056982c745d534186e9a24a82bdfe1e1ce663b45ca659d174354e5f8ac84a2e2866f0dd6b574a1a9e7d27260b448ccbd3745ede4248cdbd7745d2fcf890a134f4bd37c995d495215156b17b39424a7cbd17c385094eb1252538cab51375094ebd2ce979674be52b30b3224a158a6e568b15eb1dbe20e6fa4a8d30eb8a8a60cd441ea63058e9ba52e1a58bbd4d0d28a86acccbb1e1e6b)) (br 165 (br 37 (k 8 17 0x3ea3cd11bc5993d170bf1c9222799cdf25d0f1663468a2b4cd2f6529b98e31f4514e3d3055b11ebf318c727284dc49498f5b30402127454a49d31c1e514c74dc9d0e80f4c131a3cbf11eb31592931d37167453047256c9cd14c123cd44dece8b98f0ed67183179a86b639391bf37137c5acf3531ef63e51d28a4e98e9bcd6da26a812b6be1acc124450af4c49028f22ebf2b686711394551e29c8f2cc852249516a59b44c9244b145652878ad2c53a22f6f13cdf9b8c4abab33058ee1) (br 29 (k 6 12 0x23c4793223cad46acca7a6eb7a1e11c6723a91db44f2f4e21263908c4f194bd9a85995b6d15a3eaf51a8a90f4e4392529b93d15709acbf) (k 7 19 0x8f29ca298ea9ad6b30e45991c1f54e569555f91e7114e1bc8f1f50167cad59a345f94e4798e25291d3d5f59b8496a6e24c94a5b535ac9b9393885e8798ea219cc70e2935ac9491f2302be9f8f73d9769d5b62d7741d37cd9371798d0fa18a9c1c7323549474a5107496ce8ba6fb72cebbaa683a6e2f22ea9a0e4799ca2c3e6a23ca714f2d166639822cd4f3920f1543dc26b))) (k 8 15 0x15559c7d0a6ad434b386a86b443e93a86a9c63a1e6f90a33acc45e6697aa6bf0a8a34e150c8f9792f40622bba2e50d17ad8812873725e50e6ec70b0a06728687d50d2f45d8e48ca8d3cc7a2d6c4beb61378cdad5f9b62ede435451178c8e36b25a1832d688c13ea7284a2ac7bd863935a2a1b2f4454d45ca791e8bc8c2f633372de97abaa8a5a9cd0ca2849d3e5288a0e8b894ce463cb65e4a50d91d6dbe3e450d8e86cbd4d48c456ce2c4b53048f5325e86a9c2ba96adeb3b1d0d978c78ea8a91d6e1e6b))))
(br 65
(k 8 16 0x628c55692e4c93e5fa046517e9d21f0d31c6f8ca8790d43d0a4e95e63acc2be1e6f8c609140a1a32abc2962e67bd92e10d23d5a6893e52c9d0f2d8c125c9f16d8e1be13c6f96c5748d6cb5abc284956f92f56a22c743d666b09f0eccb97b66cbf275792e2bca76fa1e097a0e93d75be9d13a86a142b53a94a1aaf21aa2c3d667b07f9392e53a1e52992445075795323d823048523c9d63888c9dab24f931bf7b28b6328a94ccc2b53a86abd0f24e87b1d672b21e2b58f3b)
(br 61
(br 89 (k 7 14 0x37c731e44aa4457eba57a9628b3361d7d58e8e2655a0e62da8aa395f112c24ca6a70a8aad939072b61e4446f22297a6a9da1218ec24453b4f716a2d75be9d08ca651199ac656835c45390e1265094eab64e2f4488336897a4ce243f0490eece2f64e6b6fca4444c938509939be87c341549d938b5275be8f) (br 134 (k 4 10 0x264ad0a188a12709925f95f2737d0f) (k 7 19 0xb52bc772fc5686897d5e37c972bca78b899d6d4522fa766d8b10c5b1bf7b4f8ee95a041fd6a314dd2255e5f87f568ec5a81ad8a812255e5397e4914545c9f2f97e539cc222c55792e3b8b56e92a4f8df53813c712f8d6af3347f5697f2912a5393e2852b3f8b51dc9f29dbe8f0df23c4453999a5256a424ba1e47b845091f272356a0fe39a966f97c8f6283fab4c53455e9d)))
(br 57 (k 7 14 0x25c5b274bf29caf222838c7478e11870fd475b4a74798f114e42a9c30725acc4a8e12348f3756a6286292aaf6093e3050d23d4a37d4e41c4464e6fa1a63dad666b0912149d6f8df28a94a648599a9637d8f3b) (br 53 (k 8 19 0xdf10d5691f2721a63c3c93e6c56a2e529294355e19d2f23cb61952e16a48ca48f6f85094e579be2b4b6814361e3048523cdf63eac2b5a737c13f5b4355a5b23e4eb7e2c43ea63b98e13edf51d674bd072df0c8b927a1a5e24e81436d64bcb61354468a811c30d15e3294f296f8654ba1e0fa8ab048537d8e2d4a529cc747dec4291e4357b87816d1fab5ee4f2b0a2abd0f49d0215e8149ea61badf0916f92ead29c4895b43948286d616b6da1b048537d8e3045a95a53b7c52b1d1f4b056b272709393cbe522d43848da5a869d93b69e9e56d3bbb93b53ede978ada9e2faa29327e4f29079948ec576f868a12509c2df24e62abe1a4361e16252ab46f24c42c442d4950dec528526df63acc7f) (br 157 (k 4 8 0x9f2b6522b93a1db7c2590a18a46ab50ec7) (br 149 (k 7 12 0x94a1a2158e7729c63a1c8898e2b491955be8f08f4646f29d0757d2f6f88f37e4e8792c598ee24eb198eb329ed643cc72676b298b317c3b14efe24a608ff2758d4b13a52966c74791531caec3e5e4cca2d2c4ec3e0e93) (br 181 (k 6 11 0xa2accc1145585669bb7c3789e2b90e3bb1d0f25c3b8435665fc9cc743c4eccd2623ca72fca293a5798eb3a5a6e5b) (br 45 (k 8 18 0x1be9998e8f29c772fe6f82b98edf52d6343d333b94f5b0c511cb39398e1665fc9cc743d339782f59c62ace5f2528698eb343c87a9c40ccdbe0652cc91c3a72df58d0fbf953838b30ad2ce522b4af4098edf0b394aa687a9cbf0ad2fd024ec1c6f98e8fa5a4c5f8df4be524e91e8698e21f7118e3d1a44994e3b98f5b59a6fbb038932af2f93a4f9ba6094a15e3e98a83a0497a750d5691e5397e4e49498edf41c69d263b83bca4c76fd6d67ab12f3349f2f839194a64354e4798e5f82165286b7caf31c23d8a2bebea88c751d0770d2d679b1272994e20e47a9e965f88f1679498edf41c1de5e21a63a4dbe5393f5b59e2c31e969991193a1e5395e4f90d10d5694adf4bc434c76f932978df4bcaa19c9d4355ab311c86894a5e86b7ccaa714e8a98e8f2fd277b) (k 6 13 0x23ca189d92acc23cc55393a668e14255a5298215a931bca72ba8f1434515a9d59b7c59c3c274a5478ad15adf59b1c97)))))))))))))))
  · exact (br 136
(br 153
(br 166 (k 8 16 0xbcca4f94e43850a368ea174b1475121753214d52185454e51b910b12e99a8e8b1224d12451bb91324499a48889525590c375515512451b7d16f41c9ab1e95d7d4f298d11d489244da1bf375bd07c592b23749ab87f13270912ab1565995a695151a264892445792266a342b6923656856d85bae46527c991aca92a88d4a532b322b6decc8cd47cd26d25105fd2ca4c9c4fb7ca9348ad0342d4745d1b46a1c5071b489384f92a49e544cecdd915a54b9c8a968ad4538c745cd129c8b559a66d8ab244c72c4bf2bd1a22e4caacdb256d32bd5a265172a59a2a2bccae3aa10bf3fd1bad8a71425a9b4b33e45d2a68ac9) (br 131 (k 6 12 0xffb4d2c70b174753c2caf9224a95596d335fe9bd44b696dbe95b591f254854957a7ac9594ca2f452da668f99ac849a86d32599b695a2accb4dd9a59899132b2db68b39) (br 124 (k 7 15 0x1ff515246494258d15214d40ffbad45215271aa28ab9a9329d26bad17ba894b49e8a1336b56692b2829d5643a366a29745525352e8a5d15490b343957353edf45a68a5d69290a72152ab57e6a2648127451b2b3451d79b48a5a1ca7a86a5aacb7a975fac8a798e8dda4ceb0a55d66725f4ff286b3b1ea31d2d229654d96a2ac932264c1a4850ad266d9672ad) (br 96 (k 7 14 0x11b4acc708f3f8b64748edb55e1fe3610a93a7c9363aac6393952d27335566b17e4fa56638a707a5397f1d3347d559cc709328b8bf11eaf49c2c9fc6713e73559eca2a369598e4ac3b27cc745d56831355f4ad15b6d2dadead2c2c75568b1324f9525a95acb1398eada3695ab3) (br 89 (k 7 14 0x31cff514a88c7c6a6a264a92468a9d06bb2ab2a8a6a6268a37c851f977cf8af619511fe57a5f8b07d572a2a2e7c6f90a57b0d3b7d2fa5598e7f8a92c68aad0ca288ff4e54546999244c9514da31cff56db4559fe63a731d) (k 7 19 0x159a5ca56d474b9cd494d44baa6ac6d25391673fe969a8c4ab264d7d17c6d143e95159d491f535be8852a539568af234a8ab6da2aca98e9694a5595453910b756b49cdb49cc76b65945d274ad4bd475b4b4cd5214745f6d2a4ca539de9515d539165476de2c5be2c5529cda75e0b1458853f90eab37cc713a2e91aaf15e55906c332f262b77d5b51dc28ad2a4b156eee8909fb38c32394e2b5126d))))))
(br 141 (k 8 17 0x1690fe53abef90fe53d344d486a26d2302ab1fd45a698757df22d4a72fcc72b28b32d83471374e545b48dfa68b529cc37c88932d839719557df2a69371565aabe70996c15dcf928aa1a5693d368f8d2721fd9d5145a66ea2a869ca4f47a69474e5274b921515434e4b5c9df29783dafeab2fcc732d838328ea49be8c853593b4d1e6a4d63a524c190a865349abe4c1938a6d1ca72fcc19cde4594a3cd5434ded249c9ca4f4725e9a0c3b2ad7374d5274bdf21568b27cbf32d836f0f6c39a2b58bf34dbe6198f15661dfc61b7cbf5be721a29f1a2bf37c5ab4e4e136ff30cd35fc30eceafa4edf9585ace65f5b0c09237d334ad16a5695248d34a6afb8514f772b22aae7693d9622acb111a2e8db4d274ada9acd2b52e1564f8bb4d2c4ad2a51329) (br 144 (k 8 16 0x5253526a9ca4c9ca6a7ca9cb49f22973762e3a52d27869454d54966d1caca4ea2a6a54e72474cd3e68fab272a49394994e4351da3e84baa8a9a87f0f5715143fe3ab5b2e5c50eb251e927ce34939539ca8a4ad27a3e0c95aaa434c19c8b151cc1225399aa877916d9ca4e5a66aa2a92634a5c74cd4368f6f0b1306929a91d5b50d4dd4349d354496d30446982b4b351d7cd4454459d2539286a8a738529365869654d59b29) (br 147 (br 173 (k 7 15 0x17f1ac9b27445ef64f8df2da9637d1617d7f3da562c44ee5536af09ba2ade137a75365224c9f4eafc5fd9717d4f4f97edb1be1d90e5793ea794f5692f4ba8e25c422b553275124371ab313e4b9665095a578af22c9f4ad6ad3296a2a2e27d2f4c9173f8bf15b17c69a252d6aab) (br 163 (k 5 8 0x244a69454cdac9ca524a69a48e1aa2ad45354560b4455b3665a574f) (k 8 19 0x1f34531cb529a9129b514ac869564658fbf1f260aee91ed49c8c74b97b5dcd6b9e849aa723e577536a29593922e97be49caa3193593546539544865cc8c9af423e5230d7a12beac5257d4372a6f92f4d62e689fc91b0abba32336729a8358ae56cdd4ba691721aa68feb5a8e5c535491f4a4ad4df345261be68d25193587cc5cdf344ff8d1497c96b58d5753e46c2aee4dd5fa694d54e7230eb5ad54f37c959b717a8e0ca6a9629b519a863a5e87791394d5f24e6465555fa68b6a2ef93054da8dbc292a5d94a4a9775292a7ae74534b554e6461565895e6b14f45f3e550fea2a5ca7a2eada689360c6fa9e6b6d4a896aad59ca453c5ad45494e5357c86b2b566525294e6460fb7d5b58301))) (br 165 (k 6 11 0xc90cd6fa2ea797d2b5662ced245d7f50d73a6ca42871753e52a3c8c60cdc2a5a365579a68b35361a668c718f652af472de5fd6e3a21a66a9b295456515f5b958b528f292ab5330eb5d164739) (k 8 18 0x24d6b0859cd6ca2a6c6091e42aac4a50d0ded223b6f2b4ab535294356a435874a4b64d5374bc5965e91dad7b2528ca4787a2b4c8ca5228e8b21ab50bf42982d19cb1c86a6e4351d5a98e1832f48c91ca491d6e8a2a67f2d4c714f91a0e60d16de13753e524deca53eb739b4b7c5965e8c95b29e6fd34b3948a7a8e69ca64634cdf31cc151e6e4bd6f053652a9a6f6968a9eb594fa294fbd96aaf12fb2ab653652df28e534ad33652c79cd8c51d235965e8c86fa6ca6966b131e5248e6e07a50d94a295663a6e95db4a2a56ada8e56cdb2aaa2dee534d26e55ab663a8f1d25e95a6e94c36735719216a60be4bed64a93265e8c9175a66a1677d1b49d3354d9496f435534d52f4a4c929e97a5337464b6d567351))))))
(br 96
(br 89 (k 7 13 0xff2bc5ca9c7b16a2b9fe5ca4c448a25aa7c9c9a4a8a5ab6a7a25b39157198e81cc6501be921406e24b501a69d43e86511e7f9f50e3487d3a8ff3d8429f4fb29cb92d4ad5593ef90ff23cb94994e568f612eb52244bab556224b52453ee127abe9fe3fdf24569a464aca92a2df43aafaaccf4fa2fa974cd0f21eb923cff8e923474ff2265a9915156e5a9e9598a8539332d8085d0b54d2b44d7c9354b642b1) (br 101 (k 7 14 0x2b4b52e4a91ec439261caac56956549729f16d80aa20e6722a47d2e5f2beae2a69d427c8723c8b7c9a4288f2554b55653d9cae296896a9d592d6422b42d1346d4b6328114e6457d2d5f29c9334e5478cc744ce32a2a7a66ae23e4a93e93996a9a27255ccc9cafa5acf5158ea640fe4ba64fb559164889e8da44932b94f8ab4dd53538814e52d5455ae1) (br 125 (k 7 17 0x4b916498a2ab3e4579be5f94724cff144499fef9559d4475566f98e6923222e937ca048d91b4e63a9f1157c9a37d15640dc42ad121143922e93175f22acf61f2bbaacdf31cd229c9325c894089dce4df4fd6424e7215649ce5454f450c55f34d12e22c6729c8925d2755893ddc5f9be53a153ee108d9fc8b428ce19c8b9991793aee53a966f88529c5d4fa649693d33642b1) (br 69 (k 8 15 0x2bd4b43cdf296879bea727c9a9832e8d23aa9a58d14570e1284871d57e4b8875347c9d54f1b1624f97e3e94d05d2f57942c72641f5121f56a4e4d20fa892a44914e2c952448e49ca02690899adc54d3a82d4f22c912969915543e9952d9ace499b42ada3b192722731dacb45020a4590da491a44752d1b5027905912469409f54907f3e94e47ad48ca92ad12e4f84f3f91e89709494f51515b01485624f4c6ae611d1752eb21fcbf43f662c74229a9ed671e476fa4b08a3a8d2588ad1c82b350908a4592fa5ade5199989f2d4fe8107d2155a53942937c8418e65d33532ab) (br 65 (k 6 12 0x4e4c72e43e93254d4e6b15e25d4f2b1023a9325c9ec27d4e5f98f1b11b9a8f94e4e1a692b8ea760fe933e9a21fc734c9b31fc73538ab9fc4f1f258abc1fd3e49b1e2eab) (br 61 (k 7 16 0x1be37d3e8ba9c7fafc40a3aaf1fe9797ec3a563453922e42cbd433f87f2d8ce0854f90e37257871327f13e3610a7f0be3f8dcb3a56c39cc4fb184ac6342c6c4f19eaea588f1ad4b4b83e9d48ca045abe55e4d64eab) (br 57 (k 6 10 0x29c43abc5391c5797e3e93253d2c5792e9398f2b13d4bd4711d4b5397f1b04bad4991f4d6264a125cc727cbe08799912a12644092e4c85794293ccd0a9f298d11f57e13d8de647f11d4b25d4eab) (k 8 16 0xbf17e478278c64fa66bdabca72fdfe29c995c8b52e47d23d8e5b23a59c9c93c9f5383b63c4f27d7e284b163c6c4b88f204b14755e63cac23d0a40912548c74ad2e1f23aa3a8f13e95927338f92c55e06342881338da9f24d8e5399899c847ca3b194062e23a811fcb111e8727c3ea5c895a850a9a7517481688f91d4b109f24d0aa5c3c6690a18c238d935879fc3a8fa1d4c68ba5d4e25c9f23c29c852c6367f19c484b54b8cf4b25a8ec3c63d753f8cf331f3274caac13eb516250b7cd11f58e4c846e1e4f13edf25d4e18e289728c9d48f2045abe4b15789929c8792b4b95e25ca163d2c578fe3458e25a9929cd18796c27c7f4c93927d4e3e56a485a31b049942af3fd1b1fd0f958761fd3e3345093eaf31897a4ca163ccd566b))))))))
(br 131
(br 144 (k 8 18 0x2050116aaaab2b499a46ac4385593cb4ab496ab934438512205592c4e15c92d4753d3c8a8c74cd614286f23cad2b8cf5557ca145897a204f92c4e1428d4ac85d5c89aaaa85335f2491124f5f25cec41c25d4484f4bae1344a1084f213caf3349aa8a5d285f2514bd334491ae2434cdb32df242989b49b15c9c43fd530a63fc8d179e834ca6558fe5aa9f3da38ab9b93d406869993750d33ac866be4bd625715668a5651d96a644553d3368e3845ca02bd334a2db66a4d52351d6dac8a5b36bd9b66fdbc6fcdd1b8ece41e5395e8a233ad6b85895953d2e9012e502384913451a10b3d4e5432d5172729eccdf375) (br 124 (k 7 15 0xb93fd7da89622accb2cdc3331512c4e199a474b28eae8fa386671b1339b956a9933385818dce4589423894f4ce734515924d474ee66a993952ca68e2c495a556b29ccce6a4e49743e5e4e6470114270a9655d4b4ce733d45caba969b95b5bc9aaac9d8798164471386371d) (br 128 (k 7 19 0x5445469ab92baccaab5904c9a25ac8c31eb38fea5b36ab2cccb99cd49992e5acbede9b9234d52fa9ce4508a6de4f2215730f256978ac962c09e45d664b92a5b10b1acab47111adc855a06da9d8eaaea9b399ad149ca6e7f9335450f97c54624bca34ad4e53248cff4bd62156814dcb11e440962b94e66b2d) (k 7 11 0x1334dd5346c6485aa85518e9514f65ab925a549922371d1568daa62848da2cd4c99c92d0ab5c4c99ace515b49451459a993392651dacb44534ad9992f8a8ad456a225f155467a01cd573348ede284c98daa7359c8b7a369bce63ae1))))
(br 101
(br 128 (k 8 19 0x54cd41e9173b2fa5ea5b2924ea998e27e8e87a764b5394b93545c864cd2d4a4a24a52d4d53954cbe4e52d3692925d2d4e4f7770e1272bd14597aea5ea732959e1487aaa9c8851e4912b4e12365a515394b52e0ba569e44ccb46a18e532cd71219292894531d532f854d145691b2d25b393d8db4d1c20ea9691ab31c29794da49ca329086d4845b2d4ae96a9a9fe4e25339485a651c9312e1789e69dbd4fa59354854987c8caea6aa6a92a282a69abe97b3394945a59452ac53cc3a697b2954cc79c92f156a298e5ccd5238796d2e4bd90be426485244bd26c9f2a51e2a4ca25cd32a5563857d2fa4697b594e98f15) (br 112 (k 8 13 0x87c8caca329c8e3151be8b88ba5d234eae44b90a4ea643e49d25d199c88f2469a31c97534754e47ca649d5ca7c4e90d4b90da689cca6460a31b52d0f25df2ad03fa66c31f4fb2650a3ed5727d2e1f28a9f58eab08b0ba49b7d4b43e2a1028b13d174b845ccd0f7ca9c4a4de2caeec694f5fd6f57c5ca526fa5848a5cce39845d3c49a3d2f27e4e434b9274916f8df1cd2f0e69122e6623446916489be47a4c9d2ad8eb3) (k 8 15 0x1292f44de6687be42a5f26123aa2a524ea3242a72b910a2d4752a48530b244b915171949d4948f2bd54854ca50f4c8bd2e4a2893290da44a2b51648d32e54552cc743c45d3d3351d5491a2a57a538c756d45f2712522e329a88998c9924753928b2918e53d2f2eb5f99a9687a8b517c84b553293251943e468129ab8aea27c99474264ca75204bd28a2165ec912d45553719482f59329a892d09748c893f8972ce8a9784ed151bd08cd5152db8ca420653515c85dc594c90aa895abaacc2cd32bae1569454a4abaa2a2b238ca442f48ea6466a4ea589f6f8df69a1f236144b496c757112765565329ada5721c44e5125eaea4289ea3a85408934caac4097a26c854ca9c4491a42855a5d751cd3343c8522d32b30e221465465324d5595a63a1c57ab911a4e4b92663abaad5f321)))
(br 111
(br 145
(k 8 18 0x12d514911325a4911e55a4b51555f624573a22ec32bcfbc994555d4b4571249d4ba18599a69ab122a26a58a9e8bd15571674b29b2745652acb44b494b488af30d62b928455d2f4dda250973390b34f95e24c49accb699a96d5c516ca8adac94ab3435884f9d48d2c499688fb2fcaf34c9345543211454552250856532bd336431910f4e96a5895a2b49123d66296ad92f35acd2e24e47ade7faccb12b5265095b7d84b53924652ad2857ee1)
(br 138 (k 7 18 0x2c429cb12ce7661926e10b370af49ba668da5ea4a7268d3425b4d809a227a96a9a34ab699a5eb324dc2ff09d4ccc7245665f89b2cd4e0e24295aaccec13669a8a9ea9aaa97cdd33524524d34d58a42525c129246dc5214c896accbf2bcb1205a23857124537525518cca4349322e297accbf2f5c31d) (br 89 (k 8 17 0x4c899688b45553d949140fa9921a915444cb46537d094a72aec05214c974344914865297d9425a99688c25c922266034d1010cad148486a4652751264f9862ecd4265a248a431d0948a2319743cab285112aca649a939174bfc48fc96a3a9aed59f25da2274a6a658d246028d048ae642bd0694bd5b5a916638b92ea4651d4c95a9d1357fa44c7998b923c9aaceaba5f2926b531265cb1e722e4265fe9ae1d714664209fadaaa6b2b5352652f93b841b67fd5cc711a639524895b450d21a92f31ca968ccc31d5b279487093f2d1361cae33580896a7a7fa6a2726a3d51642b1) (br 166 (k 6 13 0x3a91a4cb44615c41d48d25da25ed44a1061aa66da2652b109948962b908d265a25c9433914e5c97a5f98627cc34b89726c9315ac3369294f50d47512e111a268ba5152d4e52e122509d48d384db01) (br 173 (br 68 (k 5 10 0x915c8af6895a1368154ca48ca729eaf4569425eb84126619371b545331372d949a2b1) (br 54 (k 4 7 0x488811a48d68ca425cb56197e56b84949c2bd) (br 47 (k 6 11 0xc334caba1e97a2cc725adb2ae9ea7696c5c275191596190d408eaa929e5230ca129d3270894aa4a13857a7b) (k 8 17 0x102ac8a7499b72913e6d9395a48de86ce5ae9f350a794a6a25295dfca78da1a87bfc9ca3687cbc24efea5c5c5447114e5fb444e91b0112d809a25f8eca89a248a02d095559948a730cbf709294e438b1251673a108d386ceafda66a2528c9c3350b48bd2d7a7b066a1a81116522e8ea468a74c9c24657a0ae8359c531166d95e699ac9b29d2e1912622d2b36d4e34cc33eca7a788ba4cc31fcdb26efe4ecff237352fe23842ef585684aa5f901acca49aa96bd3d89c418bd298af36cd33586b2c5362f4b93854e2045d2322e8b8acaa9286727513a8699a9913e5094e5fb848caf4f63503330c4b5649336e5231d0f979017f8afd14c79a92d52e2e2329ccd46197ee115ebf97e544d1404e12a8d1464b938501acca470af4f6430c729d2669986405b617e619a66dca446e5335186e12f4f651)))) (k 8 16 0x1a254ca5014e4359864994f8709990a7287dc48ea2e94c64a18c336e767f1654056214358b6c93127a70d1589c3591fe6f948a76c5892b5399a8b92bca98e8e12c44cd1bbe8b1ac9b62c49149a3329252a4899909c2ff09b384915c95e54c75123848da7b2947461cec4f54b948c3386768e8d39aa5ca22ce99a9e2be6eabca44b8ae36cc33594e99cec949ff534749ccd4be113294d4da0a944ca4539fe99cec2e5128c9531d4d4f769))))))
(br 141
(br 124 (k 8 17 0x1698eaba5ece48c96aad2649aa8a8ea2a94955326725e46390afb27242a9c9950861933194551d4a44ca84a24e49ca84991728530e0494a722b4a6a8e5ece493a6e9cc5423c679c8a72e50b1d26543910992f5a19ca8a8ea2a7113bac93749d2b4ee9224e66ab471302859aa8a17553234999863390acd2f4b4ab4b4aae63a8b8194ac4674b12f4ba2f58d5b6ea5bcaccdd479c8998fea2a3ce23356d4753227457eb31d3350b2113a5e9625a9162d48b0ce438a63e98645a1499558992ad1e23d6f43cff4995f43c45aad2e25c3f89747a1ec34d8ad4e43e9168523c994f91d22c5d1c44d51945ab57e2acb923d8ee1) (br 144 (k 7 16 0xbab849caea4cae4d1284b52c42e4ba38a721b67f2ad1908658a968cda532555292528ecf50a57c9f3fcf611f6f27c5094bbbbfd0fec95f23c9f0754eca1b4bfd0fe58715d53921e7fa677a2d3471b6a3dbc94a6b3dd78baa3d3925299d096743d5f5bcafca726972525a896ca52f85) (k 8 16 0x66ae444aa51514e1f79129d522b7424c9729129aad89930e852b43ff0f5b53463a56834b9916062ab125a2ac9b25e524d50d0855592e4dca6b62ad33274a12f5298a935535474f50d2767fc54afade7f8c347ca6d24f5352e49996b290c53e4352925248c557e4cd292d58ee110a4c8bf2a44f91a4b956618731fc974bd4e5f9ec6195658912990b12669a96c5652d11925c8664c9a694d8aca562534971575b26a9f2fcc77084d6534d25d6945575136a59629968d24516b68a98e25e7b25ca2a66c95082b7354565e29d374f9155ec9f4dd7e7b25e99688478f62fa5f4d27c3faf69793e974542d69ab4a2abf11ec770ce4a3a529aa2a5a515489394ec5e9929ad6d69455420851cc97559425c8f76912e4d9323d93f5b12d5753955c548aafc99b1dc319)))
(br 86 (br 156 (k 7 16 0xa294246a2ab6a9ac492f49eca992044098f3509750af4274f2638d25481691a5eb1c458fe63aac9d50ae22ac9913226542dc96a46c05a1605021275a91a81a883ed0e5eb1ce2f908d6e43d5a52d2d602b887ca0489234b54b6a3290b2af5524cc6433aa69672999aa69b8f948cb39392ee1) (br 166 (k 7 12 0x604bd08552d566192731e2a2a6a5a2c7db1d669192eb114956532565495897aa2a6a0daa7cce53012664ba1a4a571544999395129e1ee115199a4e4ac99a77695c4715462aa4850c560211258d45813850145652f9) (br 171 (k 5 8 0x968c358d0c96a2b011155157a2470194c6499a1e91a86e1151a1a4ea4a9687a2af9) (br 181 (k 4 8 0x135284a9264b124ee121e4b95e63a9693a2af9) (k 8 19 0x524992c4e7a2b2938499a1e8aa52f9232b4942aca92a89235892726a969334b6535b48d6980899ca5357c93330c55c3dc34312d8097748e3249d297cae27091928b2948d15252f997eec4cd622b7291b5235a60226a5fd6cb35a5238c9c24a5595256d43d357cec431d6256cb35a523808b35a5238c9c243d6d4d5f24d4992c48aca4e12528abe65fa7252b4ab2a89424a5692cd527092f8c9274a5f28ae74a889748d624d49acb60217f5b5a4b348e32709277c9012a549264b12a299a8a8aca487b848aa1ef997e4c9784be5b29456024a5592f552508a18c929465157c9c38902cd8eb1a189acb5158088925d7748d158c9f243dc37f15194897ccd497c9c249d5d54602a5a1e4068a405298aa1b75))))) (br 151 (k 8 13 0xc314d5885a90caf2758669a2c43d662330f51539618c92a491285a72b0f92ce662a481244a14d5a64558edb29a272f99a86dd348aa025d58aac2d53343d666192b698f94543466687accdb266c31a2d32c90f28a5a8db3866687acc59b4cde4b51522b3343cb59f6559b72758a648c9c234cc322d2b218d3379391c34d1014e66693be5239a8559b6619265996459926539bd327b0b330d1634c7322c9731db62663fa1ef922469a1e57c54972cd5655c4934c9131d0f95855a4e59d5c490fed307f55873539a625b012c567330d3949c280a448cc3d3285) (k 8 15 0x14d190dba7afe2f93e3fddc590be4fa143ed2b598f66d9bc1669b1453fa8f7f252434789e23cde0fe53cdca3a6edcd153e14e55ad2689fd452023891250ad6de26e27ddc5928a6f2169ed313e3e6dea79264b94f2568f59894a6e9f16b6f53da64a4e13e5572710194972a2859a15771bc3e6ae29912a19fede166671a75750e9e253214051f33080b02b8a428f6985593359a3d1623d2e11eb32aca725f3e28e61956699268fbf8be5dc64dc450d656b2d6f94ee9f4b)))))))))
  · exact (br 128
(br 96
(br 101 (br 136 (k 5 9 0x575554d42a5562958f3329a52d562958f3926a4d4fa26b1ab68daa695b45) (br 124 (k 6 12 0x139485194d49a94b6f17a3edf45496b452665192ea29cc2a61e1267f46666a5aac9aa3256ae4516aea5d4c8ca6ac7) (k 7 19 0xa903d96a3232a7a6e8da75c48b9296e24b53d374ad1c8569ba395c48a232a5289890e451294ba1ba7534cd5592325295293a640cd6b544739a8abb8a9a48ca5232abbe8912b28ba9a9aa3ec249d4ba9852a2c611f4b545d8ebd))) (k 8 16 0xa10999fd2726693c64a95589728cad2d58659af45e66a93952b1286548a2a1f598ca4e9915e26a9caac9abfd3799aae4d6962324ca725aaae4f112969583394647ccd21266a7cbd17318999868bcd4e222c978ceab3f896d6c5ea2f4b22e4b55a2f499c45ba59aae862c52b4444e511509ba5faac4595688962b39389591730d5652c4443a2e55be4224a155946bd8cb1c5487d3744e65a28a966aac8a6d0c552a5274c899a5e91d0d352a4b69356ec9e22d114a58a6a8886b1ec4869627eb6ff0c3a58a5445273da3c5894ac74984f95261963355355926454c4566df))
(br 95
(br 80 (k 5 11 0x11114d4d8e68aa763d9164554659b7ca69f28895a83847a94812c5116f98edb) (br 89 (k 6 9 0x1866da3c34622851b65798ead0a99489d9aa2231c9d30e5e4d51115a3dca64edf0f6a48ceab95e445be6dc1ca3) (br 71 (k 7 12 0x22c9b28c93133398fe378b5518bd27516cb26622e9657b0c30d4693b846595a519064591128d36c705530e5e8888b9872f4e511579113986e8f68accd162c5112b58e83b6c529c2544589d48b9aa223747b94a2adf) (br 86 (k 0 0 0x0) (br 44 (k 8 16 0x1be9b30c8b11a5e96a5c9fc93252aca7454c445854d6fa22b118e21470a8a94ce44b54a8ad844598f4d659354b4455c26eccc54936af36e0e1623694a6ecd4e1535296f84da46a5384d12c53988de4949c22e672428932c7122c69a88894ce465d34a6a1452a2adf1334b5232e69a5167242c1c9cc46f3c1094ce42966663d35964e54d4a5be14566d6999a4696d345d2ca70ce485839398889c8ba42b12a6b2c52a2aa6b7c99aae579c26f9b707446abaf0a69b45722b3336ca6a4f5f658accccaf374e136e0e11a528da6ecd4e1535296f852b44b188853515998da6d94d3e6becb15270b7c5e95270c1d112c6ab9d13a5c9be5189995f35485154b60e4d5234a6221614eb2c94b7c6f9b707446ab8b) (k 7 16 0x7083a20a94dd1963887cca553186ab514fe53aa45296a4a5529d0a7658f683af44a5be88ac43e5966fae4274a51164f96a4293a52aa4e12e5962a4b1384db8385ccd55953529384b16fa223504694a7f54922539265a8a92453a14ecb41d7a13adf2146944562295233e5720855496a529724eb2d0714adf4446a1118e6da0e2a4b96f8a928c612d49329454a74b929d9623))))))
(br 101
(br 71
(br 92 (k 6 11 0x13521ea883d145f33d6341d4a5385354e87b7d1239a9f35d2d2be87a1361687a751b4a9384f34d09d46532849864254d4e535288c31147abd0919d4b594a6b2d) (br 90 (k 6 11 0x4e52125e4253991af426d32308f24091a52d643752322d693f84cb75854e5755a68a24edd22e5f292662a6a231d299ca8b112562acc754d5d9ca8aa4a224cd4b595454e652f9) (k 7 19 0xb331c22499618e1234c35998ea504e8851213669a24320894d4e49d1883291a9920821d329d31c9234c8d4e54d13aa9a64a21fcc77c8c70db295329d2c86d1fc9d13a3fa64d229445e468aa74e25189d294baa9a89708a3264a71464ba952340811d61458de1fd33191f44ca9a510fedd48af425d1a1f4dd275324994a4548caa689246a39b67f14e9d5e87d45c9326556a9)))
(br 161
(k 8 18 0xdb2bf3551d3b4444f98e4d5beaf94b45d5126b2d49d2f7728e2f98e6fa224f86fccd274b4abbba5ea517d1748d1d6524e57a2a5399aa22564acb129ccd49aa72bd2de39ac663a6693ca49ca4f11d78bd2735925a3aafa9dca45490f5ecd511ec849d33be9266da8f292942f55f87a669ccd499abf11e596f21e6b1473321f4712d94a6a889ff261399aaea9eccc94a770949d2dbbb749685c9365adf55936d479492d4854745d655293988da469862c9e30dbc8526a9eaa66657eba4a6aea895fa592118735878b50da5aae68aa98aadbd4f27e72f908ba9eab2e484d16669d909978afad33352d45948b92448d264dd13246aa463a94aeb465a426a74d0bec3d4f27cdb5cb4e9794bc592f27c7f36c84a6a9c9c288a74491a6571865a994519366d93e81b7893dbc8ba7d4f94aa723)
(br 89
(br 79 (k 5 11 0x7d424d2424a78c911a2a7412751d3a48b44bd29da68792eab) (br 111 (k 6 12 0x234dd24499344b50a59aa2294a74338df531525696a6892345099245a25a9b6529cc3854a8cb1c4c94ab9) (br 135 (k 5 12 0x3a94e1f926278be2352e33aac52946499224c97a3392eb926a5ea74c7) (k 7 19 0xa934a8a8cca55315252946b931c099cc88e3094e732526f21e6607751d3b3345aae4b84e972e14658e31c8722cbda5e4f2f24e4596f19cb931cdf8f18e97dfc49e665f12e97aae3384997e4e29da75f))))
(br 62
(k 7 13 0xb4a467ca2aa93444eaa6a5222469297c93a52ad4b0a5a48c973e652a297d4d53aad1394bd5343d0213edd3e5234be52bd13349ebe26669d7d2728c7e49cdbb792734e9e1b68bccd6f25d27978a2afe58545aaaf27724e97e3c90a5e96d9d2b8783fccd274faac22a9f25c9b28d7a4e84daf54a569275a4f934d6ac7)
(br 53 (br 188 (k 5 9 0x21eab31c9192e7cae443d56a713a55b74518974e9565385f13e9e264b94faf493ad43793ea5) (br 197 (k 6 11 0xdf43c4551170aa252e6a69d9c2ad3e6febc8793e6fa9c6fa1e24f2f266699bd8f27c8ab7c4baf70fd78bc9689f52d565a97b07) (k 8 15 0x156a5384c729c29cbe29cde4ccfe2df3355d279789d2663f88ec72ad3ebd11148da6a892393ad4b5a9a9ca5e296c229b4752f2217ae149c48f471934e9e3e54d1f3615cc8eb92728ba4296939485234b5294684894e3dab45598691b44a5266a5af43fae66a1f283a2b3352cdf22b0f708a394e6f17c7f43cdf69d9c5d5392ad7a22eab5a84e902bd294b5638a6af4b594a8a2f57d5349ad752d5147cae6475c92d17a2f4e22f51a3fcd57b0fe46d445c98e94b84378be3fa1e6fb4ecfc118e7094e18e94ccd5734d275e8bba47272235124688b4d6a21f235a4f926a69d35724e5214b4a9a528d14f9992e879bf3512f999be87b84aba8e91b4ecfaf14a7098e1fc93cbc55a7d7a564f95a90f17af925c9a9234d1c2a514d878fe4f9be979dd724b49ca4296d44409226894a5e97335115999bea592d87b846fb4ecf9d))) (br 44 (k 8 16 0xea2d4feab2f4c331c529526397a2656a23535154a96ea244898e548a35e96a6516a7117a4269a17ad3544a93870ab914a639c22aca35e8992949d1849125a9ca24236525e9c56a04a4daac9d5155229a7f25a93275735514d44487dbd564b4b527652a298e2f4e22d52d5c8bd29496a72b5252cc93aa912d3f9264eae545aaf045a97a638d331d0f558bd2a4b53292d1b4bd2745eed57229413ca344ad4a90bd5a9c4534fe4993ab9aaebc25d7a638751526197a849fd562f4f95a83a9746d274bd5c85e96a7f60c6118e6d90e934de74528949c56a2257a6390f558ab525552a4bd2d4ca12e7f24c9d0bd3f8c24e927675ce2c2f4b53f90f379be294a930c49cfe87aacee14aab14abd2a4949f2b52f8a913abd1f2b53282ed346d274bd13294cb57379) (br 188 (k 6 12 0xbd14ab516ad1374559345598e531566396a6517c9a9c269ae491a9a485f22767f24d47156534f99498ea28d4ee31d452f83fdbdab51c934d854ad4a553d544e8f948c8e5554e0d4be23) (br 170 (br 17 (k 7 17 0x4e94655af45195649ad4a52a5452a62d652a29345294c4cca51856a4716a4497c2f4975493e5198e5596a6517a528355a9534a51255a9c1b4bd3fb06a3a662b8c2498a54e8d30b9474cc57184932746985f5e17a9696a36a2457184932745e54c9a25a89184932988eb9) (k 8 18 0x204912a45a9345e98e1856a710e25317c639565a99413baeaf4b53f8ae36e8e49a6c24e46b487f24df252ae45e9565a94aa704c9869d28cab5e89d51552156d35446ec9ca95a94a13abd2a4a52d49a4a4c75148e24eb52ac9f0eea2aa4a5298a927ca52acc7514be13abd2d4ca13a6194a51af54517aa2aa44be5252a22b538894aa6bd514ab24488ad4a5539214d5395754d4b42f46d4b512498a54ed3c99a8e218ae4e926171394bede1ff564bf0649a8f7f1a7670da4e89d1ea4e528d30b899a246124e9e3b13a4e6ba4d2467c91c6357d5749acb512535157235)) (k 6 10 0xa5126b52f4c713eab18e5594c43d7a639565a9945f1f24e94a8a956a707b5a4f948cfe195c2274bd549a6b9)))))))))
(br 104
(br 136 (k 7 12 0x2db491674d14dc6cd453666698ab48d535998e5ace42ea9a5bd539c9399aa475d252a696d53673570b3a694d94a6a534b331cb59cd2c83a9a5f58d5365225d078ba729aa6e2ce5f452daa4ac2ae8dd5d6529aa8b27) (k 8 17 0x2a4a72947facc96abcb92469a8af598e148c96a433b28b170815793ea7a7729a18c72cc9ba9f43a6a8c37515b08a94569a59cb39c8a32aca72bc8aac4b94c8b11c2a1a4e992487d06d2347d51d9c51a77432989ca2aa349cba1f438532b3147434acce29cad9151f5169da8ce225cb912e8aa8cf62c5431f47facc70b1d0b2f1c294926939a612e52ae4c72d6f228c5c95e6b1cd2b035ae4a72a546579ec8b12e5ab4ece1ba36a8ca52a451ad4c72bc830d64da4cd3a185193669ad4fa4d44e66a9d1c252a6aa69cc52b1c4d666a2a728a93590bfc1c36755d6f4bc9ac9cd6234b5c489927c934bca566df117518a343d56539875c49ca2a90bfd451c297a8a9d08d2c499879fe4faad2d5989aa86b157852ce44ecd52113258cb57216d275c246ce521514b14b56b07))
(br 99 (br 111 (k 6 12 0x1c2a11891e5c293a9444a2226d355296670b0c4489b1d49f709024b89b528a559ae4528e64d92929566b5094b74db4550252ab4ada9a2f94a598b39a9294b50f455c2222b34564eb1) (k 8 15 0x30c930a53e6dec092e8ab6d2b2b64651638497255565bd5d2ba4bd6c949334a69a1d94f16e2f4b1baab05725d8684a2ead95e9ba1a8c2e5b695916598a520470a843e497509babd0c3ada964dae547390529bb33298b64d8fa1acde22adb4ac458fa37a8d6b45e5e294e12e67285166478e23f8a14d9a64a53552c23c9f6dad612a8b93c85558b32ae973314b99c3c94a8b272525acb6864d55953422a490b5428caf4b91432966a8117a3c9032926ab6aa23f9368aa4ef99c9391843e91e59aa2632de4292f4314f55c9c58a4e5516b359166d986710faa18c32d51720d567f97ab45b5294d54d428db15aabb7850be470d349aa325ab74b3ae8e120427529448e240ab459956a12bab59c8a6ca45692a14b35545ba59cce9615af95dc55b74b39394d3e68b11)) (br 105 (br 94 (k 8 17 0x57a9e4fd6c4ba9e4f9a5191fc25d42b0aae3e9064dd0f55c8b4d89d598b3a6a8c4d9722847d20c9b5194c13a9920489166b99c899a69748793e0b34cabd7f9c9ec16b394d91271097358d2218ae4e8fe8c86b10c9d15c7f4ccb351a3c99a4ea8a522535711a7f28c94cce728a9b922a948539113394df47fafaa1a6ab451c2e537ae9375ac8e728789cc8d3d84856972578ff2ad67339aa562469ad2c9ace497909334ae2b07) (br 92 (k 7 12 0x8ca5a5a9749ea529d2ba9693a2652926b2d4f67225cf9b08acaca9ea5339ab8c312e9913339a6a8c9c82e8da4ecce6a91a421396246d25d334d96c1c25244a1cea29a4bca58629c6b26c9712ec37094d0bb2914d3865a6d275321b50740b7c204e11250f5451e30c83aac91a9a83a6481b3840ca54d156e12468392da6a6686ad) (k 8 15 0x91bfc9d28e154429c288d1c974684a94e8d4f47d22294a753241d1125d0e23d56a91327091a5584cbfc84ca484a1e4caad1213996bfd612aebd9222349546666c3a1329308709be3ca7c45a52ab32abeae270a52994eab44a45086b27566b2ce53213a99175462b4a148d022b4a30b39cc8dc2252b3166e16f89ca5295acc892732388891a56b2ce451666afa471183850ccd374ad2312349eba4692bb6ce5214a5f2b51468894e0ab3fd8b1f5135b055d9d43448db4d1373fd299c92984a1f232723ec555a25b5b056a7b299ca23233e56ac3))) (br 92 (k 6 14 0xa6abc578f6abcbcad41ca5a664661e4a4b1136274f62893536d6c518ea588f64c9534d2cea191e970ff4d53a5496ab31369a9354b49d54a95be0b111ea53fb7cad15aa96db0d27) (br 109 (k 7 13 0x4c902af2c4a922c4cd5258c441c4992a55ead13288a5c52852ac4894e95e2c4af5983ea6c4ca524cd3ab3548a956b7c15e3da5309ab897871bd8a1a6471aba42af26e7b9c92b839572455a07fa3d2997abcab29a45a9ca12cd430fa508815792254ab666bd) (k 8 14 0x4c91e38953392b44ca8c4b9335d54b5353951854cce0e22d5aab09996b293fd3247962b311eb39662bc9d93c5195f4b18497a185192e55dbc58c565e1462354356a244ce8628c7f4da32999c95152d6f1194c94355513398884d91ea3051a3c5f53e724babf4b45450d5a0f6a3539673304d8c31925c95a1a5f0f70b0c2f8eea18d62945950c6b4d969295153e89d25a9ba863e8d69b4489b2bd0612e9b274e128caf2d51e2544ca229d1114d50f4e8ae265fea91521329d23dc2b529566222994d44ca9452a0494a22b514b56d3ba1abe9a9432cc95a6536b16e822f4b4ee86264fa4788fa6a244ec9ba185891a6b0fe2a8d477b388b26d1edd15246a6a70870a2d62b311ea54555adf)))))))))
(br 138
(br 88
(br 112 (k 7 12 0x1be5198b4b59d2ce4a8db0c6f94638a0ebd27c4b49db38b24852541ca34a5665092d545214a61ad10a130cd151a3620d1e23495085536b290a66895a4979a5296fb1caa93d545212a34d2e83c8a230d64a95e83294b595865ac1) (br 147 (k 6 14 0x36ccd15a6fb1ca690a4c9be8dca44c9f64ddbe8dd8437e535106db7e5291d244cb444951b16650ab58e4c97a66be45264a26cdb8db246fc847ca42c1) (br 84 (k 6 13 0x849f6a7669665f9ba14f1b64a3c26d9a5997a6e9a29912f6497a619a2559666ea8c68c1c669bac1) (br 77 (k 6 14 0xc94b97e8f0c947abd0f1331b1fe8786f3fe36a31f25997a6dab4908238d6478de40926cd2cc9bafcd1949fedf24307) (br 70 (k 7 15 0x12f17e66ca437d25374cd94d4492a368390ac919aa8be43e64a83c84336521be66a4b29a8a92909f24951b41c8564ecc97aa228c7137d1b2665249507909f246d0764e949486f99b29a8a92909f241d9397066d7e527c9496495184e24274835246499b5f94892d4612919f22fd0790dec16368589a694d53eb2a8cbca3cce1208f97a6ec732499335f21333b48cf941e436d) (k 8 18 0x31cdf1a2538d12f5bea325292bec4864a56a0e17b29425bedb1b6509ba21adb3757e4a59a19b29a4929525a2495079098225ecd285f21465694992ca497a4b0920ea3a4b2130497be6a226697c24c128f21237293e497a0e6098e4ed3d6fa1e7cd476619b29484f9304d119d97ac292a0e569827cd474a225651be8dbed672850dcb9213e4c11854b54ecd374d10ad49652aca42849827cd471221a7db0c7328c932769ea924ee427cb6c37ca32b525949074964260925849f351bd897a6e99a47093049da47213e6da7f))))))
(br 63
(br 96 (k 6 12 0x2f52709348d516594263be48e99a6e8a53e6a3391322a5518eb4451d3b48eb2528a132c47a6e55b35f3190499f4c3559321f4755193e02d99aaccb22c9737ca3538a929d7e23aa69e4654652ae1) (br 104 (k 6 12 0x5351d264a924c2749924d46494a332d5651c933fd5252b0c9492661902cd0a97090229ca92863a2a50952afc83a4aaf1566195ec7) (k 8 18 0xbd2943757a5694a811c431d4a6e8ad26d7a2f5969120e46d076d88dbecb0ccd5142596618cb28cad41d9aa91255797a65a4e698e233502335221c702990e22f5022b28e94b612056d15f51548712053339091b4cdf5e89948dba578df5f8991a4a3a46bd66a845442a5023892250d1c4ce2449551a3a6f7d04ca5654a04a132e8ea4d64564a9ce54248939a8cec4092250c8d7a0a1144715eb4cbf15a47b1d4a34cc33347da5e37636a994c6465932428cb294bd2fcdb34cc738b022b6a20932ad2356b2ca536c97b352215ac7264d32a4cd4084dab4ab0a35eb4c932bca72fca950be448d7a5286fa0ebd2651d5092531ccb7cc8409adcaa24dd6435d1c9b9bd235e97e2952911e29c9f65906bd6f8218ab2c99647851d428cc9536bd6988726c42a8495274a52ad8e26c9d29c4be661f546878a3af2ac9f63686aa586e1)))
(br 73
(br 112 (k 6 11 0x136df1ed07156cb08f28566c70d137d4a37d42bf0a74cd7e31d66c913941d1b64966a91925f9365393a28d5f43d1b54b0c1f5394f56da39393e69a968c94b464ce52b8e9474e5fe3fe46c1) (k 8 19 0xc93fd4d1931d25e90a56f917e6e93b292b4a89224e9ba52942142751972964a428d18266848902c92852146d7cb490748847982cb2b4ab30d4630c23ca15565e8393e7fabea31436924636324d128466a3a6e99268a92c111d68a1264db55f998afccc9157a1ea90c32d8ce494ad41d5e23ccb63a1e6fa6c2952320612a4932132d12b4a99485fb2d252531b64982908c1284b31423291a4e99ac7236c97cc9c3e4c997897d1d6137ea2908f992a4656c4898eb4d1e5251e5615266ca6929687c993470c9a7cbc64ca666266c948e7319))
(br 83
(br 84 (k 7 17 0x43c46a327ccbc2beae248cb344b330cd32be6648a1f472a24c84b18c7b30cbd2fdc25098269d6421e71184a15e95e5f966618c32f4bf7087090eb32bcc3699a26f0af43c8fa9850dcd4730e6e2654d1c268cbe521f648dc4a1296c13463625ee186b24142479f6bd4b50d1948d648e1619a6811074bd922cd826189b709a2ff11eaf85b25d69204918d8569325b2455e698af15a30e3665d8666db) (br 112 (br 95 (k 4 6 0x10d14642a84519cc3e943331024d94adf) (k 7 19 0x9b847a2c4f1cc9755843c973ea04733fc8f25546c126c1236110d4b60acc9d0c19993a4b89b878c151852b2dbebd2841023891a3cdbc3cd65463fd376086f25245d2d3359936c906fdbd2d28d6664b44528b488b99a42a55994650992d305b6093a63d535ec7751847acc774b9a6c3)) (k 8 14 0x89244814e529071b88c248b242bcbf6497a66a852112222c87a049164847b2521508649be68dbd2d18256a1acb2fc659be96becdb38d441c451932838c8a8c9287a0592325222bd0f7ca4268a6c10290a769919aa15e95558551564752058232d4a51d7d14f97d4c50cdc304a18da6f3b648c12b4b0a3697b348da6ec912e57b6df2334bd24aa8b265319121619662acaf30da2508ab344a1668a325286abcb364840a655ad3)))
(br 78
(k 8 16 0x569c5592045eab22b2a4ccd7b1c48154652a92445e94a3885faf52230d3217e65ca4a52f53354c24495614e5655663254a3aa10bd65a4a66883af543210cd2165e4c95a17e81244a18d86993261af64af904f95654ca4ea289021e5215f4be953291c5274c94ad1146978a5285be2954b12f68aac1f49955aa596294254d151996ab6381c59663a2c6f119145595859659b7d7a4e4b3166bd196438de8daa586e1)
(br 53
(k 8 19 0x1074da32c909c88a3d93283b85926ea42374c75086ea64873248523aa1295a2b31f2cd0d326da250aac264cb689c2c30e124536979065985350a36839be38871658e11c46f8f638a84811d8ab204af20ca1289511c4c90a238a4481c286ea4469204a13eaf4939611f4c93e6320fa47a8c830991f596a52cdc2c115e32cd120e31cab65accaf30d4a468559465794ad1488698e2939c2d14c9ba1c268a8c31dc226da248acc47a0e3448f69894c949941d364e632af648b32bcd137431d0d59b25421927cabc9f2859a1c42358e9f2649712284aac6393e3d956a12bc7f956b337441ede7fb0a28532388f69b5e8a5534710cd40a64910bd8c9ba66a84154715448d6388d6599a61be55a0471c57a408ea2f52d33593191325193e4792ae11c2a6c9d8289)
(br 48
(k 8 16 0xcb045a5c9b648854c9a2b32545ea32a104cd1c65932839375d59a945299a5eb0c13640b24a13351e5e8a14e533485322f5be83abc65a0e47a7238aa4264a97094268a728cb04a88e2549224c9428c982ad0c352852acd92324dd4c99a32cc32cd821c238a949b5f859a949b5e8cd264c12f53e17b25264d137d073055e26c0dc49ab8494889f99a1ecb1c3072c24092270a6468966c15493942460be5214654275)
(br 43
(k 8 19 0xdf04b98ec9708c7489ba26493a949b68acccd1966189946566c114a46936bf0b32fc7152848a3d1b32c7120536bd23224499344959288f2665e6f9191c582af08110533648f24c88cb24f942522908c9264c32ce24566bd708e11c582a3132909a27c9826daac608cb2bc9b346ce32cc1344fa32ca3156c1245663248db861aa91923e8d313942546c71447d5e95228c9b5f8ff434c75998229556a114212541dc248b24df1a648af44db44db14a68b2c978a56f846a9596c7598e1484d11368ca94bd18eb3618c31a6a6a64669214c942a6a3c7c88d26cd346672a6a8c6dcbcdf5785117ae125509374912644cb44a1558cb19668aac65accaf21e40946c35484c9f2811c46999aa12455a1920e4475ec6471474a91562ad32549464ab858289)
(br 38
(br 68 (k 8 18 0x25e34acc97abca9122ad3049092546d0732cadb88ad348b35550d978c9484e18c8e160864a44549c4810ab52952e1484295664a95257956d110248ab470b045e4951b41cad15a2a9525314a568f4569a4649a270cbc64a4270c6470b0432495295666697a494df36d07579562bcc35495a385822f03864a448d9c4e1484979564ab44ad192c124a8da0e6595a9789134521298ad34864a45213863232582430ddbc408c9388cd325221466faccab254a5474a968919608bd304b3708a91c29b1867db4448982ad182b3434875b121304e1478ad306ce3256923566345f62a4c1182ad1a2ab248669528f23acb46cad948c9334c13288f34507304849f260ab50286d1c548c9475a2408cb3464260854964609f42ad4a6495260acc95345c333) (k 8 17 0x30c9b2cc60abc65982a912541ccbb887a37cd22ce5e2bca98c8b332d8217a5992a61b84dd14a6195e598a570b24cd12ad120ea91c293a32c1178bd2ac5495e55dccc1166579823f182551835d30c55c6c3464a36ca965a0e60a322be5e430ddbc384c126cdd344fad78d1306ce324d120cdd255f628cc159a1a345673ecb3434875b0a526c9f2ad1e304ab2a6ce344a93056613d8de2561535394949398ec17d8cb46e1b47091205527c94d649394651d60a42688a327d672cdc333))
(br 33
(br 68
(br 96 (k 4 8 0x6486311d7b191c51d2a451952e1) (br 173 (k 5 8 0x186ad10d5794ac914224af4329feb315e619be8d97a388912855ac7) (k 8 19 0x8d2c68daf69b26ea7b4c61a6ee115ea949c579425298e659865495a5310f31d5e5995a3d0cb5998e6195a6912b599972f236a4a729bc64345665094a638a5618a5c95075787ca0471244a156865d5c9154d1c59d0f9dac64a69e9ba4e2a4ad298af2ccad1e863accad34884acccb9791b5f5378c883abc65a0eb30717c9a650a12ad0ff436aea9a3efc9d92548d294b4a9a373d49ee2196b331cc32b4d24e63232e5e32c56a3665a0f7118e6195a692728dc6465cbe8fab166639865195a2bc93accad2a4839968dd1ee254d1b4de322ccc332ca397e5c1b48d284a559833a6cd349d5e548df264711457a3e4a1568d134cbd32cc715ec349cad1a2a9298a514663abcb32f4ad1e886accc730cad34870aa33b12d1b32cdb97897a72bd12238902ad1b67dabc5eaa6336f23254942408a170919909a333)))
(br 173 (k 5 10 0x26cdd0fad10bd31d36609a3671a2419bafb0df7f98eb30c151d8e40a846fa370d) (br 153 (k 5 12 0xc1294fabf20cd137468bec27d966ed9c5fa3c4bdfe4665263acc518af69966a1) (br 163 (k 6 12 0xaf26cbf18eb34344dbec63a84235662ccd133536305322f4c14f91b3054a2cd4217f575a553d30d1304a55997a4d97e4f92541cc157857d5d522f24e284b369abe285c260969285533d) (br 203 (k 6 11 0xa5204912349926c60a7c60abc5fa843290248ad255c92a91464c9b68da0e2847a3246faf4c32a4d22a5276092948e322cc5fc35672865f6f) (br 213 (k 6 14 0x2cc69aa4af0fa5fa5a237575a5533d252a68a99da5b7911d48e722e2298d3395351994a4e4a66e37460a32b3286762a4af2865e2a33b475294b527bc9511c260ce465a5ef924f214267b6f) (k 8 16 0xfa96acca52fc6da561e982af24e579a6a91b652caf478d12f4a5196a97d8af868c1b38e13046da5cc3575676f23a8da462a73958551929234969a4ee96306924e5494665293a564665b790fa2897e96886d5c49285695491d5347ca427095371152691423d30450a1b2fb7cf45f93630532304814f883dc4c14bd5e2ccbf5089395f57124915a55226492a9aa337d0746c469423d0735e8a36198e6915293b0494a471909941d966dcbedfd30cb26d4a26d7e344c1599074bcc1578b32fd421025b12457a45522fc9b2649f25eb30e669aa4af1293e54d3fd3bb88c3348a949d828c883b2d1b36e5fd314d9d939949213069293a5b790e152902429074bd1b509326087ca92a354cf6dfbf)))))))
(br 153
(br 28 (k 6 12 0x2a4a114254adaaf8e293b449c8e28cb047ca3a94c842f4fab3929598b350b84548d1909821647d152b315295344a170a24ad) (k 8 15 0xd1285211226890260942a9121a39613465e94c9c50a428d1927ca7694c642fccb5193e2a4d1b394731d29598b350b842a8dd549092a527508e2408f93746e99aa1908668fad31c4a968864c6527608ab2a49f1827d0a53258e4facc54a54d118e549926897aa170a24252a9324f9465223e519509394651d6091d4a6422a47149da2196a327d6718e94acca1708552a484952a11c47c9ba50c84698c638952d123254a3ac117959d5549d962a52a508df1bc65b1c9f59b85121b28e97a52192a1698e22f47d28552324f94ed298c84aa8c9f59ca398e94acca1708a91528eb4481284509a238a4f2123254a3ac10c95297a549a24a942e144894465224091960a422a527688b359dc2464a90fa54a4ed120468c842f632a69528eb044a54b2acc331d662ac9f2cd9668b85122f))
(br 163
(br 28 (k 7 11 0x92a651b116879a663b2c599430716650b0432cc193a362ae1e6998e3055e070d34f89e2f8c33789f26d8e41cc157860b1c3b98e4faccc318eab1969b20e60abc368918e5f8d331d5634d5731d3e57863accab27c83abd122f) (br 23 (k 7 15 0x182b30d15993e6097a559073055f6f1664f97a558ec510bd59907579578524a8da0e609f48d95e61afc25cafab8d32bed287aa4a584f19e36398cb8788db2cdb9386d43d21698a50e2609a6ad638599a3252b4c141d5e89) (br 18 (k 7 14 0x2364355f5734c57da460c8497a770f14260b1c30d3265a366098f971a260a42435c33d20e6098f5b11b384a1478cd4e51b4c9213860e2f4a92fc9f2acc765919384a96081c34caf31d66242d32bd1b43cc7b38949feb32acaf31f1641d1b2b470b06aa31df6868ab435631c24d9feafd2c5599a7343c6595660c9c6dc6c4ca9a3d98256a0e548e24dabc32e4287b4c599963895a60b1c0e89) (k 8 17 0x17a509827d0fa511f6294a13e99c6097a55e1414a42936d15993e6089b374b35e942284c155883a6cdb57890c9d5f186e134e7b6f2522863241d36708e2bf05996eae2495e32c852bd0748a1ea91565789120521284c1296322acc3238b39f72546d0732d3615a68996c716c68c3c83c85a630486abce218eb30e2bd30cc17082d893572bc57a4468c3d52891073055e116cb0e6c14864e11ecb36cab30e365a4a1485a625e9ea3cff2ad0d8791b32cc1638468e24dabc32d1e55a5286c9c559970f08f6595661c6c344da2d92990a1ed30b32ac6792a366595a60b1d121b))))
(br 23 (br 193 (k 7 11 0x18e6092e61acc42982ab21ea91f6af1be93a1e1cd8e1b4c743da63ed5e890c326cbf6f9a6878fb578e41f6f22ff16b39f62acc759a1a12260ab4dd2546898270acc6fa6d123ed0d2cc7d0c948b022a5a24658270a24735b) (br 203 (k 7 13 0xbf344609f39d1826e9a367156b325296a76fb1be8dc343b899304fa1f4d132f162149f26c833746fb4438b2df626ece2a4af8686fa44e1484c118e55a5c96d74c359dbc26c47b38c15991b2b61a4f54b4edf61565791b305073ede4949827f98e31d56b32a24d9528ca4efb0965793e4b90e379376715297a3656c36de89) (br 213 (k 7 14 0x12d1f21833952ef2d79f468e2c5e9826e9a3673ec4ac349c98261acc2a4f919261b848cb0546204d13689da5a97d5d2228cdf46d27146d3bd8d1246d2384d1324c1638f94661e2057330e436f0f9324a9408fb388c9489511c5272a5a22cdc24e582324569527118663992811929124e548d32a67284b445993e5594a5e952e11c238a4e8ca72c126e9ca3293c86de89) (br 223 (k 8 18 0x11b25255a1a7fa3757236869ff7b0e1519be60b1c59a1b0f17e3058611acb20cdd5e92e19261a8d364c83caf4dd254cd42499344c136d3e344c155865a8cd343d5226cdb578d130468954a48a4609529725b5d30d676f14b46d4619329434ff46eae434ffbd90d8785695e5293e5b52d2b46c93bec69aac9b36d8e0eea309130d9230d4ab3166bd17aab1c238a4ec11026993260ab451aae87aa4559366dabede891be8d89b2cd4628ef637cd13058e4361e1b49389b639be57bec549f44dd9d0d2ba61acede212549f281324711929119381152d13044db848da4e698fb36c9b32d8e6f8cb2cc9b20c774f8de26c8357dbd1239) (k 8 16 0xd11a2608f9ce8c1d79f43e9a38b17a609ba68d9c439a2419bafb0c1639567facc6fa370d0c9254dd264cd0faa92952215ec9424972a4993889ca12c93e527464a94087d204852449f254990fa4ca9465aa5c290852acc87aa4af2ada2196e123657a1ea94652760dbc869092a4f9325022f4a9388cd325220fad357c395b44dd448e954631c5272a5a22a4bd70893a3ac746d233fd8215e61a94910e168a64dd0d13ecc3104915989b36d0757b244b9a657a3638a0e6f932bd15e4f97acd17a57986a90a94085ebece22a522ad1238c95293b06de89))))) (k 7 14 0x23a97a72ff1466fca4519be60b1c7dace689ba50c6c30dbe8dc3426ca9304e1125fe328cd324ad86a362f4c136d56272ac99a50a8ca546cdf2b48e9fec136d8e8915d30dfe4a556284d137cc1638dd2863686864a44711f2a10a9518e2839be4cb44c10e268983811865497a60b851239))))))))))))))
(br 148
(br 88
(br 145
(k 6 13 0x296af2cc61ab42e55e599b6a48619674b19a5f9873b3ec5fb6e86126d1204db2f4bf16644b0d5236cb324e4e49dc2df28a5492128d4ba18df344cd93c44a283368b43ab84897a68d0e969a9c325)
(br 124
(k 6 14 0x14692b74ad13352c9b49d5a2b49b29e3629cad97b3442a965192e2b484a4f2f46d9ab92cc51ad45f4ff167476e99abd25e928a24cd514244ba96a8a133549d5a2b566c70c38d94b9295abf)
(br 110
(br 149 (k 4 6 0x992b4515214cd86df26654a42b3) (br 94 (k 6 11 0x494ad28654abedf1be37d533312e549be99d5c56845953876fa675126a54a86b895199d2c25d4b619526d97e30dbf1b15a8d9bf270c7d0c3b55d5951a3721) (br 127 (k 6 13 0xdf16722d86559b65fc6c9e8bed0d5fa2d5c8dd2c6fd4446d2f6197e64cb430cdb2ccb9344bf9aabe3177b666a252f0a54aaf33) (br 50 (k 6 12 0x24a308de599f65a897619928f031a75865793e399f6598b330d36df15e37d365a9665c897c6d336199254c9f2ceaea315226d8699) (k 6 19 0x1bf4315a552864f9b6649c490a34445bf5149ca90594fe8f558d64495a4d883578ab1bd466f8ad37d7e598a32cd725a8a32fcab2cda25649b235470dba2a5a99d455f6191b16654a8d9357)))))
(br 89 (k 7 15 0xa4ad24a1328d1752d4f49d6f888d5ca751b4451ae4bd054d15214cdbe68b0c56eae28ca8ccc226a34920d1a15b332748d20d2b9a8df4464e37c8f495c2c71be548bf2e64e4bb6c47a4a214a925d46c9) (br 166 (k 8 15 0x30c47b1cc93346da2252d2764d4c2be4e5499a8319a690ab32967436ae9594ed11865198e9393e5789b1564c9ad790ca4dd0cfb435a22f4cd31cd2970a95966631ea2a585696ac726ccd3464e8d9922cb1b55d510df4b09b6696a2695b4549d2e5f8d4a8a96a2a4e41885265a234868aa6df19a639b67f1a450da2478cd56cbd124318e4c9be6d99a6899213256a0cd14b9446199a63992435a22b4831a486b452e5f) (br 173 (k 8 19 0x2e4832b49515ea79be7096a5e8832558e6d9926b0cd324d6688445c90628d364a8e153d5a5918e5398668bec93a230d09129d57518a1b1cc3384db568bd24f3d0a749902accb5be344c93346f9ac598d95752c70ccd5192a228919a8689d435722f50d538df4d8418c6c728ca737c9b384db2f4c35697e350ee359066d8df434a34d85e8d4d13ed0d538db5684db7ca714f1b0854349968cbc5ea7b2519a6dab5114497e4309336cc72e4c32fdbe3353231ccd2fd5a869445e9926890637d0d4d92a26c8336cbd5686198e5eb7c5ea64669b62ca1aad445125f) (k 8 18 0x125444e11365a972df2f420c998da4a889bec332493906c70855fdbe4c95a2648d2b6362b4cd928ad888752548516a5c98e9d1a25c98e649345d19263a3488a8a92a86cd2366fcb46dab52e585434946897e8513e49512cd12e5fab4569a29d1a89b20c8f13a9699ab929cad10a8889a2e91a5694366a248618644b7c3aabe4b49d2b6cf1b0cd2b48d4bc94a24f52d33466ab48d9be4c95a972fda46f97a46cdf619926386898e9728688b3463a741c49b6d986ad0db6f95a8dcb42b636ab8d16fa4a5113a9686fb0d5a5fb4e4c2155a968df5848497aad0ad636d325445274ba5f85)))))))
(br 83
(br 124 (k 6 12 0x11b2bd252b4bf2a24d91d5353d549321fc8b2a248a8c975686f544a95eb2c55c7f22caf544c2518bca671b4891b4e642cd02a4b4ce55a599563997acb998cb90b8438447636515c99a2cd52d3) (br 89 (k 7 14 0xd322509196264b524d2e24ce1a3aa434c8b25d963d88d27dbe1524ea345d2454623a96b4ca94cb44db11e6894628e37b4d326f9b6b9146658991ecd638511264cba3837926cb4445d232991969d9fea34bb24bd0afa5a66c3) (br 75 (br 166 (k 5 10 0x3245cd449b156d35e4e122270d542f4a92e6a248a2270a3c545559cc34fb) (k 8 19 0xff4bc6496a5e9ac6d95a6696a649f45195a6fa230d3ecaba2e6d9474793944525a78fe29f112b5255791155d25af9257f9354657b3fd5f8d8b52e5bf691be97a5a8d853eceaac446fc25214b46fc6ed3cb0cd489574f54f4e6e243622909a2709114bc5a97a6b1927d25e88a730d3eeb7bd15f9d8ff2be8e4ed7ba78af16a8b6dd7b13c632ae96b6eb68bebc57939ab9be8d9351464cde58b26b6726b5525e88c34fbade846f871245213851e2bcdf358c93ea1a7d96f4bc6b1927d1bf0d3eeb79315a6495e275863856a37d72688c936cdf19261b4c4461ad1ade148b911484a5a771baf8de32c59d7ba5ab6a334e9e46ca37f8b52f46322dbf77)) (br 68 (k 8 17 0xad264af2e4b5324cd25a86b4442539b38e1bc911aaa1a7d8992d4bd34556325113ed0d3852b4d2221fc7334d965bd573fd5f8d8d132cb56f8214fe8f62d79554fb434ab2569baf125b791b4b552669be9c89cd9d8b5e5553ed0d254aba6e842d4fa649216691b96afa7d8df868e117a70aaa479f6869fc5e9a2ab2569b931c25c96a4e59268891324d1444e11a270aac95a6e145c9a26696a648869fcaba6ddc70a22193715449138511238df1be4291c9a88f5e52c8514735c5891384d1446f2324df334fa2e288aaaa8ce497cb61a324db37df75b) (k 8 17 0x5c99291095648c34cc4425a6fd9d79625a6afaa286b4461951668a3648c937dc2435a20d483193511524cc446fb846f935384d686b469a1be3520c35a1ad144499a72e110d4d517b0939b8a2237dc2435a35bde886b44e1116578bd6fd6f5e2727dccd1b37c9ca1a37d3654612384d19ad6f42146c9334db37c6fa1ad106a418c9a8a221ad79435a237dc34dc99510d686b451138428d926d9c2344bf6fd6f0a1fca32b6458fe1ada31b0bd2feb6dfbb8a8c446f93535a1ad1384a591651a366fd6ed27b)))))
(br 78
(br 89 (br 86 (k 4 7 0x49a12912a469922993e44e53e49986e1) (k 7 19 0x469375b6f90a5193255a5ed109b688d23c9f2dd1a2b929eb3aae4fa5ecb36c978d17f88ea655ed325e659b6bd0e14788690ad12fce131cdd88893b44b52e4dd36cbd4c869916ab8ce63a3d5f18e9c9bb2f27d97470a957d2149c8d4c90a2a4e1659726d9451b52169842b44b92ad8e5ea5c23d5f19642d5d2e9984ca229ab455e4458e133515535118d435526ec444bd239cb85bec3)) (br 110 (k 7 18 0x2229cd957d1a48d2e2aca4a1363da6aa32d492a224d546ab408af30c319363daacea112cb28cbf46b44794645595e5a88118479668ad2057ef923232c8123527465561fd2746493a32cd56888d0c8d4652728693b455e2871149cf95aa64139425616197e26d2723db63d93e710251864a20d44429bed1484ea37cad28838a32c349cd14c94552d39484d2b90cb5695e27c8d2ad7e68972a9) (br 124 (k 6 14 0x5c92a5f88f338922f4bf2ec6c1a6b9254bf2a636714e42e4a98da14122b94e58e5f8854e5a666a8c97a642369cb85862ea8106961902712458e322812459aad0b936cad3890231d2325) (br 145 (k 7 14 0x1696467284a4eb946456aa42fc8526cad549328ca0450d253234b5ca129119a6f9a634d96424c35a8ad1bea95fc441364696b45a195269a6a28a699369a91b9d4f4b59c8b92d64ed10b9ce90a68869b2cd14c8cbba8d19c8bead6232104d55a9eb0cb52f4cb3467232cd12d64ee1) (br 75 (k 8 17 0x5ab2c5cb1ccd34c5cb0c344e16590a4caac70ab42acfea91c24c90290af42bda24c8d15a95a1873937caf2b51b54865c8499345722faa8ae4a92d4ad70da42e4bd2a4ad3f8ad34f0e2b6e2264852b5568c9094845c952569fc5cdc43e9c23c9524493656aac88d1519b4ef4afa76556724e6aea884f98e7f2a48d84a4e44642384b3abeaac6d571328ca23455442657257c84569325cc26d3af1559da72a8a124e51193a424453955d51485092ae3dc6ed3a10c332cd3a38c7484b55c5192193955d51485273f96f53cdf3595f4acb8d1d4f55d4b5444c97345173211325cc26d3932769ca96a8a4e5f612909435552b51c70ce4255c24c95268d2d45545211a24dc26d38509b5492a186d126d5e335725696a6389b2657b5b) (k 8 19 0xad26d0d23630b44b908ddf50d68972df36c7f8fb20d5e6fb0c2a48d6892a5688cab532488991a572cd13e4daf43798646532468b516ad1296bf9becb334f62b4b5334a92f834532469c27f0e15c95a5a9a45499b19218d1099689c26f96ac336c61ab4b916a56b1c56a325497248b34bdad8d11ccdf16b1b2a4cd24a88d4446c25212233916a638b56892a34cc35c9114dd6f5e37d811cca9334bed4488c25214e4baa4a9c95a889335bd090931c70932b9132b52fad6a1ad111a8daa4cd0e1344b9be899669095961a8e97b5bc98d1234a9384be9394261a8ed6cbdc2870932b91c24cab4ab11a4cad4cd2a442932568d19ca4a2d4c72e4d126dbe88d6eee89))))))
(br 63
(br 73 (br 99 (k 4 7 0xb924466be46590a4f9723890697) (k 7 19 0x709524d932c325d27136df37456932a327c93aac146f948d966f8a96ead4af1ba4f98657b6c23af91ee3693946559ba375276d95eb9023e664ca4a91b2c9b2ad724b95a618b92055e519becd057946dd53493be5235ca222acaf488a32acb970afc4cca346cdf3d8bf30ccc8f6a322251986af37dba24eab30d2ed1)) (br 104 (k 6 13 0x1321e90e9b13232a6a43a8ccb08533546c30ca65a7ca905d65986ab156c71391cd274c90288abc4686ea8d56b5) (br 102 (k 5 12 0x2a4ad1b6469865797a4c952544997ca0457952511726397a57c8491) (k 8 19 0x25d5a4d94646b2c4092227d72df36c1f63ea1288902ad65a2e459b6ab0cb2348122cd356956c70da5590a1c238a14df1855a37ce14692ac32bc618c35c92add08148572990dd645024693210230d45f25d539264f9426423750d0ad658fa4698669c26221a522b513332c468ca409fe88936df6193e1867da12cb559ba6d96a102cb37cdb3757257aa42a5969295a265192a5911bb5140854dc5274cc54d44e222eb92a509488c5c94df1533354527708cb1c5894e49937e42bd))))
(br 58
(k 8 18 0x234cab32acaf68a44619a2991668d91e6d84890246abc6f23d1b4d9966398623ccb46d7e4a87b24546c9146465f24951b26438aa28c8f690a8dba494cb49e462bd66b912a5c996919f24b84bb2ca89c2489a2df4456612e5cb2cf91ec9551aa448881244d11c268a142bc8534491c49c48695196ce48cafb250d348986389a34d5c8146c738a42409a2b932c8d6e8850b96e8ca46b4532544e1125535464a932b91516e91aa68d129b11205519c94d93a5aaf24e9ca5ab36489f25499119235bea6a5eaf242a6922a330d9a46c8d94640ce49ea1a711a285236c0946389234d445524947115240a43395357a89)
(br 53
(br 68 (k 8 18 0x8ca2248b1c3e58edb08549902438a3568ab1bc876989f6f8696dae413ee123481272f94441e8f30956b2c368e15691a2152ac31028c87c8d2c08a32b50290b1d728891a425964ab74619961a661a05215c9ba990d34091a4c865946188c3517c8993e509908cb30c6586f37c8d69a662248ad438922909211c53215721245f28c8ab2ccad26dc2bd0af399113850a544e1a58bd1ba59a9a28d44811bb119c94d4e499968b92d636c90bd2b4dd264c93e5022b499288a337cad488b927cbd2be42cd01f9be9aa8c9b27d721214da4e69986994444d9a69a9394746da8a5ac92055e0c9429754d4f51d1f44ca22709926d1328d598df2ccd328c9b2bd6a27293cbc5f27cff2bc5d24e991ed56d1) (k 7 17 0x37c8f31ca308d3852726d6a42b44f906f8ce978f6b32bca32ada26d8689c2b32ac6f27ca365a44136b36898638a4e8ca645a9364f89b5792f1eccb59b2423299204f93255e4fb342648f1ee4a1c2ff2447b519964665e938dd25c7b8dae417d2f27d96579096f9ba30db630caf5c8912059aad))
(br 48
(br 73 (k 7 15 0x1116492a668813e495479beaf1924a9f26f9a2c32646387b688cb649f230d3270ad431d364f92e23d5e1ba66abccb30d32b90c32e4b61b8923e4dd999221ba91b2cc327cf95aaa408f2655f4722d926899611f25444cb6386492a5ca1463b2c526f8992bcc71528490a4c9badf6188d214994bacc6f85aacc7b25d236595e6e9b630d724cc6d2459a1236f9968db85092e57ead) (br 173 (k 5 10 0x54922689c2df2142d55238a325c92270ab45696a6e9a22ccc32d593111029996a3262299) (k 8 19 0x2bc1cc4b14d96418bd4d8d17d9b69716a57a042cdb665ab4639a657b0c4d93f1b15a4c8ad0cb5e95a54c8c4c95a54b7454be44ca226195ab315a2a5ba26525445667cefc9c8923890a9288d56a221c51148533ab1726195a5495e6e9f259e5ee255c91484b515a5a952dd196f9534a625cc7264b52bcf90874b93256986b3979495551b4b6324311157911485325e94d3755a344bd30cad5983891e1f43556a225b10256892a5a5b8d0dc915489b2f46eab45e9860986e48aa4b88ff23cd28c92ab3d58af2f463922ad11e4c95ab309248aa6de571967d9b625d86638f636c69b0cc72f4a94d9161964cc9cafd2d394856648cf9254b34653e52d394855f470a98c8ad2a499979114a951385f2264a96e8991664ca569b33)))
(br 43
(k 8 17 0xf67ca54af25c9b1a2b32ac5994655a44345666e9866f99651956991324d9862648d57b3425d1b28d92124a365895215867c8d12459aa918e2ccc34c8ab1ec975191e28d96b90cb45a4e6f9364b87b3fd465595e6d9665c922244df5f87d4348f66ab432430dfe479beb9518409a2194f990ae5320be47888ce5274db24912544c9be47ae468a42cd57890a657a12e61b2426da290a12990913692ab9242bd5984795eb926465af5561448d28c2486e999468117ae111ad12443451a3ea1b115489abe48d0dd32d524cb0a28c6d919f28115e2bcc32f5f62a702869c46999a9104cb0da66e9964258f110a36592734d725e8df28c8f61b855a89)
(br 38
(br 73 (k 8 16 0x5fa4446c556fb8425d6651956578c4a451b51c975ab4470b0c1eda2953e4dd0f628d6a4d93e5f9662732528d5ec9088b2d6a5796629a38a226491a9746da24ccaf46ca3618a327cab2bc689c238902c3459f2a90492ac816595e11ee1144ff20491425be6e9b6166e1424f95fab48d9965195a0f66ea8c38491a6b1a8ea1acb2b6a231ca695a9eb2df2b90dd4085c95a81464ba8888144491648b0a0521245f2cd) (br 153 (k 6 14 0xcd3245c96a5e99a64b4254a445193e2f4515495a7123a7c8ad175256ea044bcaf51996429bed109f5c9522a57a2e4bd30d5ae12ea8da726fc845a992548fa4258d4954d569bb11) (k 8 18 0x16a5e952146fb569c43497a5599291146559ba919f28111b519966fb445d5964295e519bf2115a3e63690a4ee11a264a4b111225694624e69ab4b324aaf15a8d8455190a65a236f15a495116e9667cefc51a3692a23ab19651a2292a37972225694669b8925444dd19246da446be43e91ea1a1bb30fb6e96f91a9bbf24e23d4343767ab15a4f94669298d114654b749ca12b31b6f9978b2aab275452d8c90c568df334db325221259aab2ad37ca3a8861a8cdf1ed0213e9795ea337c856885497a56c6d27708dd30cc98884d95a7121296a44810815190a6fb4454aa2a5a4ee118664c440e152569c46f95a81236910af519be42b445998e93b84649ba56c44875b081345113258e698ad444b53464e4e696446122d511908c3172ab1c2ad122a91a2b58d881244d14855f47)))
(br 33
(br 73 (k 7 15 0x28c8f32c9b27cbf11eb3123519367c95e31d669111e3251b4d9ba6d9be6598651a642fcc91663929647a18aaaf8df4d83c902df28c8f70ad426cd15793e488af5fb3412288ad5965796614657a5d1b688cb48c8921a46acc9b619f23259aa90fb5189728cc76594b1198e9ba66cccc7928dd1bb671baf917e47b3636b908112596578a926471204ff6f9ba2d4916d972444916689123d092e57ead) (br 173 (k 7 18 0x324bd2a4b517a1f686e04a913654ec4aae8502b9046dc502ad1464f95220c5f5690459cfb55503912e2512cc28c9f5ca4a4284fa055a4d966214c928d4424ac93355e6390d30cfb5c84da64a337d664696a54b4443a365e95a9113e489525e96656b84435923248d2d5a2548b56e95b11) (k 8 17 0xdb22caf31cd32bf1b49c8da766d91665dbca18459b76f49e4650df3bf1b6618dfab0f64d91665d1c65947330ad4b9224c85c966df4d899b7cff519a457952a3a665189b2b4a3348f470922888a9152d13869a32cb3385f22a4c9152d1445bb2f1a66faaeb18ad9685cb7d11909574be363e4b393856a3d4f10d5c9525e89156c8c5c95a54da44d5725e95a54b7490922f912290acede4ec7da7783146638c7c1a42dd12288a42b31b6f9df9752367dd0d2d2cea7cec93cf52f1633ee725689936d962e4a9425216f8455f4ad3ee3646e4a88a5f6fd585795a7d20c5193657d0c5494648bec56c3490acc37e86549a63ee4e8de0f2e2e4c317ab30f648ab4a91b6afa3dc430cdf56992548c337d7a669ba38666214bd2a4df336a2525374cd5151d55938b9374cd2a4c92665b19)))
(br 73 (br 86 (k 6 18 0x13c92408be9793e93a362452e48d46cb2bc4b95e385092649159891b856adf13254b7446cdf61b6c28d966e9b657ae4458f951a2238a12578598dadf48972bf0f93749b40a22cd) (br 102 (k 7 16 0x30cab31caf08d68a42488a337d11a88bf1ba2f8da4baacaf2a5022bd374309954a324d95e34521444bb9f2810f69ba1de420c9b5c9865f865548d4a8ac2908b9488914846b55095578914654625d567d1124ba470d0a3146f95dd2340a228f) (k 8 17 0x1ba448f6a326d272acaf051a35511be9b49da211a23b4527408f22349b49df21466fafc8f26c95146d111ec770ad42349b659be639f2708b528cab12eb32bda29105353d4b56b272aca33747126d9661a32990c31ec91519b6639364f889264d120c8f26d5e31c48a8c9b122af5f8a3a2ca391eaf31c289c263b0c9759b241c50a3c85a0696a4a8e136cbf3441c4d1a6df4ba4e468d345125d231e92f28c9192e59c9463a4ef99e8974bca305d448b54b96691d9c51d465a2bc9746c3d9fea3265ba4e52f86ae4a689748c7a6e81d8691a12e2d12e3d234659a30d376a212f1d12e3d4f50d0e240b746630cab36caf324cb11ab348c923446190edf374db324a8873129b6cb2f82f90297b2cab1be6eacc9f2bc97a366d93e5195ec90ee4492a37d66c34586e91a9eb2df2a9))) (br 153 (k 7 18 0x3e5092a4c90c77c9a65c96a5e99a32d922b4cd2f762548a9d0a44568a327c9504fb2cdf5eaa47dab6a2711be475f237d256ea045596a49cdf5784fa35872ad4730d6654b445343d5ab1a3e893ad4c96e8c724461a655a2b48154c44689726697a6e967210952cd521b45d5c9922cd7a2ccb9166bd1be59b0d5ae1) (br 163 (k 7 13 0x97aaed331c709a26593232cc788c9d4b157a89a24d623392232118e22c7331d56344fb4fc6c445a65798e1f6ad264d11a71125ecb9392532e9652cd30e2409a288b1ca5d5c88953699c8c72b49f2ac409c2bd2a4889b6b58d84ab2c6697a5ac6d119081c9c939b78c732ec64e55e544d318e69c26ae2af39a58a5ab4cb197112664e2aecb4464230cc71ec16a8f17d8e9b12e2f98eab15a54a7e362f) (br 173 (k 8 16 0xc92f4669b664a444e51b4254b334a951857a650a3d9bed1236a5a4ee10a9619a259993110e15695932535518ff6fa23511925497a28cdf4889715a6d192a32d46fb1caba729689b93ec49ca4eab9394f703a1645022bc4f95ea30d2851ecdf6885198f1b5d56958d5752d277088db0c8db2622324a92f46fa44ab98e5a95751a0412c9b52d1b5190a6fb44e119311b78db4d44bd46569bf3925e6fcb46fc9d11a88bcb490d34481193119c9434e4e1ab9352aab9ce6a237c7fa9f39a592f1029910263b7e5a18e6fa04d1385118d8af31e4e21c6713e55a2ca30da5196a48abcc70875795663d2ce115e5598f271332d1a288c6c3607) (k 7 17 0x264ad13268b7d2f1a34d09f2bcb52f4ad264f92a4e23e5024ed7b61c4b3ed2f2accb6890d53623390e215eb5408a9889a248c2442aea4c95e385be9ca23211b66999a30cab28dba1a2ab4be9a1fec332cc963ed22f75f55eef1b11756a2227d964bdf64da3727)))))))))))))))
(br 88
(br 153
(br 136 (k 7 15 0xa330464a9c30493a589d3feb695abc3591749a3695b1cbf18e5fa0c5194e5fa2c44ab24c8a13042b5f24cb759a5a97e1517ca9aad17c952fc45c8b5696ac163952153072246ea8da2ab316ceaf2b391a2ad175366a1baab2651726ea3a9f4da1952c31865692a274b55084793256b34b5564bf325ba29c8f284ad56cb5374c944b6c639be0ab639a2649749d374ad93855a9a852b49928cdf468a2a7552b3) (br 132 (k 6 10 0xc730c59b24cd0cd479f259c947cad2ad94b1b18e31df252966a3264939354959aad054aad9a2657a5f99307) (br 144 (k 7 13 0x13545c28d6626a70b1cdb7c8cd6ec94990e11e89a2eb265e9356e8a766b04374e6224c13e50a66c6c4d54745d2d6897a2aca36e85597b3545d9b071c2b288d376b2a18a79e46ed64519b659ae66a36e2edf1bf27) (k 8 17 0x4bc52c6d2541c1ff079a87fcd5bea194d4b69237d49a2a7a4c94349c5350a6f9475192b449ab042cc8941cad306b25488941cc1bc8ad276d231cc315a63a25891125995ac126a2fdfe8bda65a37d4321461ab45665ac141ea2182adcbc52b074d18256cd6923fd17183359e94915ab32b2b0aa2bc932c141e4ae11c29393b324a7664a3a97699a9433844e95a609926ecd6b2385270ad23d8e6d9ba6698335ae907b28cd3759d2b54341c66992c115ae1aa8c141ea22d231cb9585699aeed5124e31cb92a4dd324c33366a83a692715a2ad3b668ad5a527a6cd6921531b41cc124f25a292f41cc126aaea96a19c293c967af9))))
(br 158
(br 124 (k 6 9 0x638c733582334bf374db83c8436ccd2165e4c8db83c2429f21638e1ab8e142696ae8a59b69ba28c9214993064f25) (k 8 17 0x24b592151b26492a932d43446e8e83a46236cea4b695e445d4749686496be4eea2b914326d9a61a6527b882f5bb255a561214529bb1b2d2df48c335726d9665fc1e6a26acd2fc9daa67fada91a4e9ab7c4d54783ad31bb2c8417a3fa4e89266e25e5699ab0430499a3a0e7f9073066a868306be419724ca937711bc493251d174d5836948c51d172f33560973079088dda559183172b72f3fca5c8e5a1664a952c12664ee10cd46d272d2b1aa2a59829399b3510797a472d43692c90a98da6ea8a42535435a55b236a337cb32966a2b71b29a59a668e12edf2662e112df28c990db5096a2d5a225ea264d342a69a51933a114dabb0653a94a6932b39788d93590a4a97b34b32d4485be57a5ebf26a9ba2e97b260f09))
(br 173
(br 163 (k 5 10 0x5250993893be509aba9725514b4ac270a93354343264e4d5274be3711) (k 6 19 0x1493e47cd143264f1152c16f9aadac2a937d26b9157e5ea5a2e4d54b5251193a86a2a77090649bb2f5364a7ca770f14d584711028550ca4a2f252cea1c1da25698231c5195ab970cb50d))
(br 178 (k 6 10 0xf9386369795b35212a4a8a56c344269aa2a6b110715866a93a23211a2649f21f25499a64c9e2229b2f50d3b1bea6c9e12868c72fccd1125e9895851166b7c4ad9a5996a6d9725fc1e4351) (br 183 (k 8 17 0xa6a9657d3b9abe56912757e4b45564d10d13256931d632be6a19266c94db3464f4926e9d95d5255992aaa46c87c1cad9a907264ada2c242ae4ea59358dc4415b09344e14469aa2c349396150cc14466a585495664a3051141d35a2a1b210c9384c19a9f22acdb16656a0e9a8ad576930997860cd64e1566dcdd5355c41e8aae9bb2f0dd6dc9d4b8890f3852721e39946ab5ec5ae8aa4a5ec594955d2fbda2ca3a8693a6cfb19a6eadb4b929171bab08dd6f9825ecd54349c6097a50d456ec94a2a9292a876d2dab090a60cee425f5434ecb0cd459847b1275214a52b5825a9723048f2e58e2957ee10db978c19ab24536768b864ab34d2165e92a0ed196a1b51) (br 188 (k 7 15 0x28a6248558642a49c284b7c0ab9da6b2d4ada2709f290a13070dd90a5ac10609935349d2b385619aa8696a8a7fc94306560d63fcd64e5fd4f3fe871114d2cd23848dd90831d1f2755d4b7c9c2344e126a9d8c992a42f9316485b7775a4dd8d86399a68c9d0926a90a8693c6e222bc92c6d6343c66a160e435114c85e99325334dd19b214458347) (br 193 (k 7 15 0xaea771b2bd6355d275150f1434ae36a295e15b09445615164e87c94a2c349b90da19c293c8411796b7d076886f972619a2938c163cb496c3dc27c8dd28a5b5499da2edf49487c1e424bd25286599432718266c86224bc88c9d2128b2584a1b51) (br 198 (k 8 18 0x55d074bc9092f88d0c90a2284a5e93acc92a426ead2a1182fb4347fb3e50d4f4bdbeab98137d5d8794f43e964452f9392167d9326a92a2284b7c96d5ca795f4b256c09be4ee970f1f25e9a327d5a1a3fd2f67d9321288b7d5729e7fd2cc09bea5c3c5e9a327437a62869da6edf55d4b24a9aa5f0f43488c9f7e6b24a95a5a1badf2bd63908d1878df9395725eabd9c9dd0c909c288a847c982fbcb890a22a2a12df2bc609f2c755c6e9a30f1f327e9a1a20f354449da4f21287251a32d437567f1079aa9a495437fa5e7c9454ac66c9e2241c915b61286a4c90911425be1a32d3e511426ae5854d49511a58e1424c93461e86a9c6092752d357c9c268892be559a28a4c94b1c1cc19094d0c93351e29c94afa9a839c4ad8486eaac8dd346492659d7e2246e1b47) (br 203 (k 7 14 0x9ad849298268d754d5156956492ace59d24388ba53559428c7568c3565454cc2437556324bf4d98659c44a2c34a4a6a4d527a2a1b2114549da2609c228d077c9254d52f16655c9c55d2e2250d3b59c535be83a1f2f15b271535169ab4a0f25848cd2f488b2add26b7d6146ec94a2a929ddb6424d55914d496b2b49699ab45493044297e29cb36095ae13265a4461b51) (br 163 (k 7 15 0xb4c6d5d1a287845be6af2526b4b1a27ca77510639ba64c95f224ac1709a3270a598e36e4f257cd146499a6d893a46a2d3493e242cd8ea599266c951e1f291c9491cbd07388546ae87c9491429454c859a4ec756c242cd07344dd559614dcc5aef1ba690949d322acb3afc442b4d184ac246cc9a4a22a2aa30d26a17e68c6c991a307be982494c1669073057a4d54349d1b444c16ea1b21) (k 8 16 0x8b90945e4f35212609c3251666e94a7c98283c849aa5e95a4f110c1708b0b7d07689932d4344ad354ee42286d1524c118252b865a48525848d1878db9385f90768cb5274954526ea2a869dc8441e6a92a8b093e497a5693a8b11d5a1a20f211c2a4c949ba5e95a4f1124292a4f09061ab4b92fcc770a9250da32d437a67f12d49da26094349d25708b4cd5432db1790883cd5f250cdf182669932724a93d162241c92a8b6d1929184a1a0cd90ac68baa73514d1966b2724a86a4283d0d2d107329ff2f20e97caf56931f62a4709f288a1290a5eae44466b4b214255e26b21445096f9615352544492a7709a58bd2a4b93e50925ac92bad187a1aa7)))))))))))
(br 153
(br 78
(br 112 (k 8 15 0x53b4c8eb7cfb24c296ba3594223b5b61d2f68a8eb311d6894e4c9114bd075990aab13d4c8ce6faa42729f2329959ab4598a729451a1ca3acda649ae45190751d6628d72bd2866f86b53c4717ca7ad890a26ee36850e32ad29d397c96f0673d926df29d66c30b95289311aa351d662e4b37cb1c5594e237354455a5488cae4bd2ad4a2ee30f261fd3d6f1469f12adf59a5e2b42a5562a55a5e973351695566a9bce53d4860ecb) (br 136 (k 8 15 0x2b4a10dd34df256cf924add29d3254b0c2ad5f69a8693854a24add0c6d5dca524a9ab7586d1056a8e0e2843ea04a9264952b5562b5f21427cabdba29c8f254d1132dd61b342d4ad2a4a51b46f9eed20d64a88d448faab2d44cab5ba2aca92d60ecb1a214642aad171d5ba30eee528dd232467063f8e28bab5f2c728650e0e29716344b5296f2478a324cdf5093922e3ea448f6eafc2a4d169cea31cd30fc5f3fcbf27d56116d31a6b51a6a51a6a90d6df152db374295a646a4e54b4454b0d321a265a8b5d17e65d1c5fab6beb3) (br 124 (k 7 15 0x39a4e42c94428e666c6d3941c991525395a30d722e5a645cad6397a711a66397a26642510cd2d4bd31e5e908d327cb52f4c78d8b0ae47131cdd2f64a34cdd839845794e5a9a626aad2258e811a65e99a90a443ecdb102a397a724255a83d444655a6986d91ed350c935a9721ed7aa1) (br 142 (k 5 13 0x264a51ed5b8c8b356d69a88e248ae440aa4a108d2d67228c99ad966d11725096721) (br 94 (k 5 7 0x13514a59a0f090f64c87117e812454a244a159c645994234e0f21) (k 8 19 0x32d432251b2890248c653d4e4d1233212129ca428b8a94245ca12a495d5b672d11c82acdcad33b68ce55111b09464599bb21288b30b3689128ca34ba272a48a2d10a30946521273a15285c94b213488391252ce450aa2aac24dd4652140cd45095227335484695ce54a4a32849094654a26b094651a2e4ad34919345037d0dd07d5f95257c1cb3175a25c89ac254913d84ce4b92a240c643f9728ca132152d648ca929ea2e15b30c6509ac852b2cd33364248852c85a299))))))
(br 68
(br 83 (k 7 15 0x469be698fecb1a68b1be88b6c90bec11cb6a58a341c9db7d4b59a5634cc3478b323cf61bf51485b632521384c17dae4659be83847b2c8b3ecfe44485608c13e47d286324acdc4289e1b491215a634cd145939196853f8bd344e6ab212508d337e42272c9608afad4c130cc928622285a31b1827ca226483e9667db05c211a43acda2ff) (br 127 (k 5 10 0x870a3639be6d99a631433eda28895a47481609c4889f266aa466a346095a5c9a2e1) (k 8 19 0x2da7db042d4cd264e64bc8f5186b23e1e26a7cb3454b4445ea268b255e43d66485b661ae41c48d3aa2e439c2234550e12cd393aaf247ae4c12d5961c2a3304dfad8b3b7caf32a445c34f43e961c28b8e4659943a8c6439c28bdb465e0c7627caf458cb37d11285b632cc123caf43e56c70a93455e2790e2fa1e2cdc2479b643c5f23d964bccb214c143caf63aac23d525295a5a942518c14f9b632ce136cd15590f27d2f25e4fce4cd639bf1b)))
(br 63
(br 73 (k 8 14 0x28a8dafc689c21725a95acb17270afc8f3d8a1344e12fd34a4a329c919484a8a7b398e89ea731dac9394952d5269a2a4592a3355dc85142c78891d1853d4c856d9cfb15b551467d70b042a31d4d672474a91a559234998c9475651790897a8f4d84925485655648ccd4a1a6b4d4e55188b74669725a9c26d8ad608a1a9b0f27d9f5bc55a9aa1adf2f16a56d1d96508af63be418251aada26f88d9567723647ded175f9b62b4832fcb923d8646c8537c95a3d8ea50ab28da24f9c26f88b46d7e26a97d9d551f59707) (k 7 13 0x444d11be07cff6d9f6444e13469a445213470a30ccb59c8fbb8e1424d12375bb49ec37db61beb92b4af6990948511619a2a5042ae5a630db623c615a899156ad6597a444b91845cd45212459af90ab5b4a9669c2688b52bcb96988b213551f597070d1549be668cb68c6130d39334df168a9344cd184dfbb8733445594661b34df1866a3344cb2c8330cfb218993853d344df08e358fa47b2c4fbed0ac1))
(br 58
(br 83 (br 112 (k 6 12 0x51a1e6f8e6c1143070a34f582509a6f92728c86fb04f98e89a9e86faccfb9697ab92343ed824b59268bfd37) (br 105 (k 5 8 0x152508a95cbe45f172a5173070a521d7222d563251eb3) (k 8 19 0x91284d1172c91072ccc11ed92619a26d9be630df609f25291c21716b3b3a7d94221539284a343cdfa88c1142f941f824ed9545cbd1f651942879bf51d99072974a25b673ec7d2872e0f4c14e4cd214df172a2d471210a83abd1b1823da0e8b28cdfbdada306be7119215ec92adf2909325e94268a3488a12a68732bc8d11a7d0c24092260beca17c8a18398d1bca31926d986ff1ccb959aa48d95611e3e943352648baee2866ac90cd9aaee42c451d609354445ea3cb92ad6628a13d57aeb34a1116db19ac97c8b9b2cc91bcbd1c54b19))) (k 8 18 0x324911114258e5997e649b66fa848e9a256cdb46d4b88a42484d1304c917259a442fd82478bf51a866a284579b6b918e6faccbfbd84ab04814249113948582a1264c9b69355949915e6496711426be3249524451a84dfa898c485399eaca2e49f2726fa94a19a8a5264a1b6911af85c94a50d2c50ce4cd37ea27118250972409322e5921747d1c54a335f32713949cdf2646fc44f9608913e448cd59a1ba7cae4b3648ab23cb91c54a50c6430cb3648ab68864a428cafcb350a34408e6558c9444c1164fb4a9064451d688344c1a1cf52d335724f4ff2e4ab59942a911b5f95261966294a3284475be5faccf9639353e55f45c609671d4f459a2f2d5c8bf37c59b1dfee1))
(br 53
(br 73 (k 7 13 0x64abd1b11ec743cdf13da6a2e5351737ea253517b69327127a438b92451d55a2e214a1146b92b4c62b4a8d34a88c39545ce3350c12cc7b88a6a409214454a335f3270a1294b34392f63d6f37e2e3355645d5922e8ede464d9533190c71cd1b3fda2509227c8ad318b5284a72b62e3448791ecd55a34609f2838b5284475676fa8e37acd8e196bcc3c9f5c8b931cdf8d90f17d5612a56b04b9345fee1) (k 8 16 0x90cd47ca4284b4c5cb8413c837c88361d83191be43cdf468f9475111827d5652d45e324447d5652d698ab3fc7d45dc22f446cab1cc645191e6fb4c7f9728bb844b790a28b93b2f4ab45e6a1be8715aab2654d698a6a3a599f36f0a39b1fe7d26b5945dc22dead9664f4e4649ccdf8c89cc45094847cc754d17b350bd9aded6d1fe5cb8439aba9c9bf1912d94324c333517156322bd1b37c8b318c14d4e24651a10a65932f956d072ccc89a288d35a63fdc2611a639a1e6f8d343cdfcd94d2f488b4d192370a1c28cafab94dcff516b232521525199692f8bd44968cd37ca697a8b9c66a2a855cbd352a268d35a64dcab3fdc33d))
(br 48
(br 83 (k 7 19 0x43caf41ca5192b92b4b522cbf13256af449a1e578fb45b04e1070b04cd49b7cd1088be54d41d5246a3270b2c22339a694a2e4b532c8b7cb6c46cb6478479ec5b57b0c4f91e4592f2569aad82e4c36da3c852648b32df24ad1b12ccb22e0ed317aae9b6689be2d4c109953545a3b251e344c137cbd5c8e137cdb7f847abd86b3) (k 7 17 0x14588a6a8ec64d14850914a272c94745d444e2256c9186d14685991eaa942a928eae95b27139689f28d28d34598af7ca0e3ed2b50d2f41cdf46cada68b3d386fa3645e0cff4af2a2bc9f2cebe6312a5c9425a94a54a1c1cc91b09113245a942f9a29723052b63c5c584c157d11548e23e51d5963293a646591b5f98659839afdfe1825fad46facd8ee1))
(br 43
(br 83 (k 8 16 0x425192c28111e3995bb396711484c1156325fe5cb84d10df488ab2e5c290a222cda20a6e12a46d608911f455a3640a348d956a2c6457b4c68aa41f5fe55972e11c85cacc5f172a51b488be4548dac10c93e51a304b3296324e5a6345522e5c2390883355d37c7319142d32328eaa428dfe55972e112de48ea12908bd9a921bd935b69214d6be574df8c88b245c22845e942f95a54d2cd521a2888db5b0e152da488942f92234d41c7f97255acc7219647acc69b4a39aba66a7270be42be96399bea50ad6991a70c1c222e491222a5a72c933459aa4d126d94578cb37c2acff9aa12a2a42968d6aa14a83b4c45abd0f37d1e1ed69295073054255caf37df61568d1b567511427d87d204b799aa59be711566a10250be549167093455220e8119266a84d1485a637c4aa8cd31fe65a2dc33d) (br 158 (k 5 10 0x5347c94b84a7290d0d5f142318ab3519230ce260902509a2a90997c855a6c9c2f9be8d9fee1) (k 8 16 0x214a949ccd22e3455643b2c529725585f57952731f29aa9b4f2b6839f25a58b3ed55a6b84938a58c8c154881468b9294a97090f53d472135f4e46094a48a4240943192ba40c9c50aa48ba34ae986b68da408fa3e63ae11c84c943191325c98c559465c942e123a66aa44b791525c92270902909a26685699af937507da86fa72bf334c7ad919384a9bc8a119a54c448eb8441f0e336faafb445c99b211c9214e5691675b2229ca134d2128cb74a78be2b61e7f95e47be445c1c22324a92e45fab4cd26d94569525794217cbf43caf62d56304a12ad1e0e4653343995f8324468891649c250e645699ba70e1ae8a31ccc1244afa5a4e3259b7d17f8b5c90f1bd2f14650afcaf2ccdf638ad1f28cb348c9f32737e8a29ea5a1c87a8ee157dff51)))
(br 38
(k 8 16 0xf92cd070b388a42848ffa8a7a31d7c1cc8f55552388d13e51a31cbf2b4b9319094e464a3ad1444c116d3443ca365982639113059a2a48d68aac2b4e22aa4e54a32870609f281b08cd2fcd1559113e68a1564f9cc66a8caf5c88b334f963c5c609a25f8929e8c32b4a94088dafccb398ca146cb1468dafd72598a5304f92cd8e2fc5f43d562ccdf2b448525c691149521bcb05fee114a7c9823043553490a6ba121290a336515242cf456952369224688eaa294f93044f5c27ca4284d5716384a91f2a698247bc86d986196a969be47b06f699193891aa51926f99a5ec1c31a429b41f5557914e3254b051e32488a42409c22f4e242be46d1eca50ff4ddc254b04fa3e451b24cd11d4853d55dc22f5528cb05f6294b92f451d6f47972c930cc159897b0e5c8e655982a2acda2a7)
(br 158
(k 8 15 0x5351d3e47ca1252d9268cd455061be507388f95090740939609a2a90f950865be539408f9a89a290b4c1827ca04b93fd4627cff2ad162e5a66fb84324559a9a20c37ca0e71204c134552484d1698b51fea337cd3708bc8ba3aa68f91a3094e521a1921af87c8caa121466942b9294559a8f9334c91f26ea0e812847ca92c12a25099ad15493526af90ab4d93851ae4c72ad1b3fdc293055a2ec1285f2a48718493549ca96895f3fd6514b3549e42146b9256c72ad1b3fdc2284649a335154609a2a91a290b4c7c9569b9be7f972e1538e418d17536861f268c752d54a4e42430df34d9a9213febe31d1b3fdc228490a12688ab3507154481285f2a4951849a2a91424088f51537a89a290b4c3e65eaf93e5ca6e7fb854e43)
(br 168 (br 33 (k 7 14 0xd120ca106743f32b91075cdf45c9ccb08a12e6fa8f196ad9b695b1c4695f668f9939bf450dad28a6af9c23450eff1435352541c938e7615c927334dfa28db4ad8e21e97d34873855f7f8e4878a13ec4984ab90f8e619a6f9866994d65a2f614786fae47325a8b9728fbe8cb0e6a90e6cd37e8a1bf67285553ee6e37cd11b5d9694537f8a104f0d4d10fae45cdf4731bf451f7371664bcdf7dbfc72a7) (br 28 (k 7 14 0x41cf9374278be17ebe28d2722d7e57a1ec5aac2fc6f43cafa5919ae92d42552938c966ae40eecb36e86b394232d6632cdb6fb1c304a341cd15591134539a690eaf86d4b5c261bfc968ad669193e64e6fd141f9c28b95632cdf212a2a42968d6aa23446b34bd5092f13d5726e7fa8caf37df6192ff2e5452a566a7) (br 23 (k 7 15 0x1ccab1be15a54a1c84a44832146b551963d8df6d9568ba3c4692223552b3146579befb1925c8df49ce14a88149d6a3854a568dd2b552304839ba810c32b50ed28af2995559cb3d3a12c5ae47d97ba5a566dbfc6ea4e669bf450e121d1765ab63fe566db1c6094657a1e63aac2293) (k 8 18 0x13712473514b92ac7c8a52146a11d542a55d1b4cd1cdf230cab6087352a0e8f1a6519b6a11f255d825195e6fbec5cab2c28c996952b31f2839426e8cb3345f11651afd8b2bd0f558335925098361478207325093c57caca71929109e53923c33329594e48ed46e99ba71279797e57e2d7222ea3afc51b4f4f22ea6cbcaec3cdf638dd2e4db1babf182d1334c37f8dd49c8bb34dfa2a4c608d130439d858b558dd25b891ba7cd7447d1cc3638851c45798ec5cac915c927334dfa28f929436a5ae17f86c143352a8c9474a58c8912b4c6244b9294a12b4e23fccd374ad548812445d2952d1b4a12b5c2192849734b172689435d1423696a278b6399a73915a5eaa441d922e9f25eb349c9528cb7d4e25)))) (br 28 (br 198 (k 6 9 0x2227caac969528ea1c7ca2317127889834d23ae114d888e13466a8ea32908a69931142519476b7650fa3451a215a68c95270921344e11f283d8459c454d2b6caa7) (br 208 (k 6 14 0x1392b66a54a3293aacaeada36a3ae1222992435f45d4d125485395356d1b51d70939336325764e4b55246de4464e63e4d140921465724255646c838da529f260a0470bfcb0a6a84aac54ae6f2a7) (k 8 15 0x264a92e433622911617ca7283a04a1111a49119ca6a8eb4432cb52e4c3568daa6a3ae12da8e99b2118e6f8c988911688ad475c35b2228ea2e2866a43ef6326da2ccbf334b932509af95d204f993881445218c842aad17469525a45c8fb5d24b4d5b46d1671d70de48ea3259922152f941d4d2ce22508d333642186812acff2e5c22cccd285a21f4811a28d222d308b43cd3558c944636a2c6468aa4ae9725e8fa8eb86f2a7083983113e5568e8abaf90e2a53250d458b89cd746d5b51d70899324b90dd2ce22912228c9727ca8454a4ed115a36a3ae1486ca1565cacc908f92a4c959ec27d14a7ca8470a42fb06d2f48d2a56647542484e13e8c17dde54fb5))) (k 7 14 0x139284d114588a727ca432717252cd437d228890250a43191a26e99a56aa4466ba4871a8eadaa691d368df56b8488a9a8ea12908cd2f66a4845ecd6f64d6da48535af8649cd39574df8c8b92225097af9534b3345524756d53440af4ad70a9c4c9525c8c733522409192a54268a422b519708a545cbd11e5cb4c324e66fc642f5f2a696668aa47fb854e43))))))))))))
(br 83
(br 168
(k 7 15 0x9b36d6328a90a769592baf93957d5c8c92f4ee124de7290b4c494b9426429cd2c0ab8ec1cad20f255366a8c8ab24a8cb2d6b979072b6770f2f25a5a27c9613fd4d52d534dd2b4343fe9e95aa7259c95713545e9a3260e1a68f2ccfb7ccbc3266a5ea9b25848df4950720e92ae5a15a54942425eae57a1e69be642a2856e5f494e5212b6b4b865b3d)
(br 173 (k 7 12 0x15f571254d68a9cb4cab92e4bd3925692d149755d9a6893969c6c8ea727f91195d2c34e5e9dc3c3ee3692a0e6093568869abf2f4ed174d61223aa6a8ed31734352d97ded6d26e7255d713054543df24bcfb55437e5e8bcb5c33d) (br 178 (k 7 15 0x4e52b485092aa9da57571379c9399099b62d3b84b4c57caf34e4295d2c8ca1a145586bef95a66a8e91934e4252cd3465699c89aada8cdbcbf57e6e57d1995a5f1b1665866a2c33583a9a5694d97c3c688a6cbd174d6121a31d9c89b4d4d390957575454254d23aa9a57397c84d5be9cc85c33d) (br 183 (k 8 18 0x2ccdb22c05acb2424bb34db122c99a8bf304bd30cabb34dbb68f95dc971f64bb2cdb326320e69f25cdbafc6c9a952af93526ca93855f3fd2e384a920ebf3fd174b04f87b35464b5475251433b1f2a6cbe36aba96475574bc7f11e6595ab59c925345114e53b4dd354668ad31a2534ad84ac2709f2a2a3246e3a86830a973590886b2c3b916a9c6d6b2ae5e304ad2ce770f2d6335164d9452b5216dabc8ea6a8b8c94e5214d51d386d234d35369213853932d2f52890a5ae12a5354bd6624335324a95644d6421be92c8696e14e5825e45999260ce49a8e2b0c2422569424b99a93721055b049d2f2a4a72bd2d4b92fe42e18387dac371305573444c917b0935325a309136b8983393869a1c3571b6af1259c9714968ad325e90c3df33d) (br 188 (k 7 16 0x34c5a63684a42a291bb195e6988d99692c869646d5246c7f58caf5fcd413e6dafc50982ae99b5f3fe36534c141e1e4969653d2569cec57a96464a698292afe3646da7392aeaea96111429369aa975f8dcac4953545e1217a529033526cd39097b34e724854d305257c8a59be6997e8bc85c33d) (br 193 (k 7 13 0x4bcbf3fc9bb687dafc9ccbe322741b89e3fcdc4dcaebf1b236a291b979454dd1b9ca76d30d392a6e4265e95abc92a1a8ea42486770f21e6f9a227268c754543d2d29aaca2f0921287be5520b38ea8e92ce497c2484a3a92be52d485a6424d1484f94d8d34b5c33d) (br 198 (k 7 18 0x2568cd1569484c29262339b09e319b79312e95b0e8f0e61b9a627a7c279b695b4ac09febe54d871fd7e4d5fe4665f1b0b3adb358da8a9091b9bd8c84abc4953b8d93b84d5c3e4e19aa321c32f8ea1a475199d9359095d5d5355164b0f236549c26255990d2ca6982688509a2c9294bd20612624515c4812f64222f09485f224b21535c33d) (br 158 (k 7 14 0x12d24a83a6d3510f9a9f6c13442a45ead252993355084bd2564d34a54d4e2166c96889ac1ca540c24474ff5c5b95348eaaabd5487daa6da4bd4d69ce4698d14248bae4819a93526d7b211464e509485a65753927284aa6ae4251d4ad2187be4699356f8a33fcdf34e7232cdf2ab07495395369637d4b45cff4be5ae1) (k 8 16 0xcd474a6a9286a228ca429ba575f24287cd4e112f8dafa4866ed3064b05071bd25242bd8d9214255e28a90e14659f4a969921426964d5454650d475214eca2c961e29a8e9922134555d215e8d13264a25cdf1b212af30a3e952d32124ed21c2926435530fd089ca42d3242b4c6ca6a3ab4a8a9dae690a4b0f1a74be49d4aba964e5a61fcd316aabcbcb6bfc42a969ad7e36424abc650d495211fe86cee1e272d355c9c890cd49baf9fe4253597c6c8693684a4292969575219ac3f42890af22eae19666c84a2a6e9dce5a6159b4a0f5f3fd2f8d870a1269d7c83abcffa590d475211f3354961e3e57e9d)))))))))
(k 7 14 0x1238ea4b49091b463a2d31d5297b3917a23665a72c345c34a72b549572475324753568c845266a8ea0e175b4b42cb46d07908b0cd5234864e6a5712b683a471d56672e12c224e90d84714e6ca2f53229440a66b2204a51072cd5b92af66b0924291a3a476722e4bd144a128ce1978dd4c8265a6bd2fe0e30cb32fc1a77d1d5b94d642194e228ae250ae4285216997e61af64af9)))))))
  · exact (br 81
(br 140
(k 7 19 0x5957d55470cfc171649c25ead3315b525ab8539064d97e65b2432e6629c9bb5af6ab3b5245f9ae18298a9c771ac8326d8b5ccd7182cb9da9247d646591e5fa66b3a3e68cbf14c5f9ac8326d732aecb2631f9dd4c9ca92526ca5292fc4965be8c15c4a1ac93b4dd694e5c32324692a5e968aab2d1f9da6e60559092648ca63b0561a4be44c491386767d830cfb549f270d85599f8fb35d3330e9329)
(br 112
(k 8 17 0x57c92cfcbcad220eb29c8aedfc5cd913fa662b926951c6621769b30eb6182619fc4d15c3f9ac60aec930c9304fe499777f56e4a117649a28386afc97a9a8e96723c276fb79ac9799c824a52c9694a9a736923a5e9868d25e8ea7f9152c2bab8d9d7f9da3b2d989220fac1122bd3464a25e9ea5b595a42ee7697cc61acb0a1ae91796860a9b592f2b491d54d85399e8b11a52934539929595856986b5c23ba953552b4861d35254b5f26495752c64cbd174fe62089689874d45e2213ac33453349673372729993315f9293f99d64a6ce6763455d8e89f1375a46b9893f57eb249afc609a265b5c9d2c62f07)
(br 105
(k 6 12 0x84a3a814a440be47cd8429d2530d9284cc45494e2633b48e122f4ab2dca77ca8421d4e498a714f1f23d866b99632c9928556186a73fcd75b98e56c444dd1f35d296195614254a9c6b24d6e6598ed1)
(br 91
(br 175 (k 6 10 0x12fada9d1f26cbf3ec47ce6839f63ecbf7f9862fd378311fbdb1e4f9b7631364ee3e8389bad98753) (br 182 (k 5 8 0x6698e50be4b1162509bb0912f4c9025296284b449ca9230e6f11) (br 196 (k 6 16 0x48d3b68d53cfd9c96a7bbf0a7b39f66bdbcb39af8f0d64d9f6c79bd770d7b39f69f125a9ac66b8d75f94b55df6ff1fe1ff679dab7071311a2a6ce6767ca231f14e29c6b62c838f8c3ad939275af2f) (br 210 (k 6 11 0x445292529ea7683a6ebf1ae839f69ebfc61ad684cbc88c7c284639aec19c9624dd2f7c93b54d234be126891f88a537b) (br 217 (k 5 9 0xc35fcdc9b212d727688c7ca99ff073ec5f9367f92f6b8c736e3e7da0f97) (br 224 (k 6 12 0x41c619373f93abf3fd1f14f2f25e2fc8341cd73ecfe35d073ecd62653a2533f27694afcff4bc97d8d4e8f9277b) (k 7 19 0x1114a53b48cb3d4c59f3e56ea64a51148f7e55f1e48d3bb7a6ebf41c6b85bc7fa9d9d4e7da0eff1399d9f288c7c52d37d194be1ab62fca761aa691cbc4dd494e5599d9f288a5eada527d92926f3f276bf1ae7da7cff47c8fcbf4662cffe991f23f2f4ff864bd1fb192f3fcbf3ed8662c689ac8356c9b35c7fbecb39f693918a4c1ea77b)))))))
(br 84
(br 182 (k 6 13 0x14ad1234b108d58c242dec19874d52d495566e8f94947e6697c44658a7589825f9763351d619b6f9) (br 189 (k 7 12 0xc1244b1142102a724c890c937666399fd83392928eac258b4440b22488d75086e94ec9225a23348d2f563090a736cc39b8a71d56130d7e24596556b67d8db8fbe4224b1a6aae235bd1f4ad4755da48b124d39aaa5e8fc44555965f955ad9f729) (br 203 (k 6 12 0x2b6a4a9ea64362ec90c164b0cd11febea52dd23e4260edb162489a24cd3d8487da66c1205093467252c47d925eacb3b3fc4697ab2c5e6230ccb3465217f5547df25f5555762389) (br 210 (k 7 16 0x52561075649ae6199a32ac94a4e33110d2f54e559866d9096b9bab1075594a547662b09f25e672c123a94b451111a5f52d4750d649565e95a4b57614288b257e3ed822c5376187d8fb31425296e8a720ca5c7d076d97d285a35f) (br 217 (k 6 12 0x25291a5b4b0d7979fe8fce4556feb995783a1a4e55d8fcec1fe97b2559474b1989a284cf45fd7356eae83d24838a711cbf4dcfb41e7e47d07a99372250d8b9076d93f5f) (br 224 (k 7 13 0xb1186a72ec97a4c88c7c41d1e4f9fe978f95855d535118f98c6192f23c5e986bf47d4e449115d91c346aaaca7aaea22346723469a2c511a49fc4ed6f48cfe479172ed7e30dfe8fa6c9b93b4bd3725357b9a3e29cfb2fd1f25f62b4853dcdab24d1fe18bf36f0659cfb272aacdd1f998fb2fd875f) (k 8 18 0xfb43441edebf92e8f67c3f20e8693c9f3fc53976bf1ae5fcbc7ca231f1074793e162d7979fe12ac93fcf94463e6309f65a0e8f9862b6b7b3f2f5fc5e9f68f11a5eafc7ca231f5391247d31445764717a6493b4e5613e5823ec8e8fa5e9bac14252998847b248935cdd408d7324bd375622547d295a2889fc539a258986324bb35cc332d11344fe0776722d072b63fc5cbb5f91e7f89ccecf94463e9b1552848d2f54e5697e21c9f2127dafc9faae8b95767d49a99391ccff4ee66b1a9d924c4c12c58629cc32fda20caad8462ba9cbb2fdba2669ba9c832771f27658a2f0730db75f)))))))
(br 77
(br 182 (k 4 6 0x911f26eac4d10bf9b9fe8fa4711) (br 196 (k 5 8 0x12268a22bf23cff27288c7c444d19c868afcff1a2618ee7f9d8912c65b5f) (br 203 (k 5 11 0x1fcb3a769edbc648f2b0922509a288afcff47c344c363983b38bf3fcc3a99374a55352e2f5f) (k 8 19 0x56c6b29c619ae659fc1867f9f8bc30cd732cff6f0fe285113a8913454ebf08ea2f3759d7348ededfb3eb1aa6bfa3c4e5927ca22ff2231f031ac59256854cfe7fa3ec95d8c1ac68b850c955d45ea6c95f8bf23d9a6891f56c8f9fe5722450a22bb6388fac5312768fb45875f07db0cad32cbd3f87fbf8bd1fc6b29d7e149b7cdd635fd1e7fa3e2ec60cbb64afccd344c72f65da2f63162c3aff047da6e8394ba98c64dd4b8b8bb4ed8e4a52547d2d2228ecdc3457e7fa3f3b222509a3392133dbdecc648f244932b08d758942475a24dd1f8885eb248f2b4444a164afc5fa3e47b349db1c58ac298b0c8eb46bfa5))))
(br 175 (br 56 (k 6 11 0x3348114ebb2f4649424e97a52afcad3745697adb1f65f91ec708ba5a3da9c8f64825b169db257e689b67f) (br 49 (k 5 9 0x29b171f1875b18e61bec58c1c22ea9a9c8f6498630cfb2ada20b15ec1db67f) (br 42 (k 5 10 0x102c913964a8499245293e46395b110bd53ac42b686a9cb1b169dafd92618bf689b67f) (k 7 19 0xc32fc6197ed105f9f67306d53a1c6923ec3d2843a9cc317a52aff12c936c2769cb1242a4ac99889cb129290ac9b8ac2489324e509509f22b46697aa7588bb3167fafcc788a34648a7488c7375421e4735883494243b24dd36cfe1d1f6838a15f8508a15fb24d117ec336cfe3917a13e88aed926d98e205612658617e5390e34b2468b0cb190e61b74409f288b6cfe47)))) (k 5 8 0x48d3559494669b61c56165be484d253909f2fd6f9ba3e264a59ca5f11))))))))
(br 99
(br 105
(k 4 9 0xd1294cb2742554a4db0cab06b4d996bd314ad)
(br 97 (br 77 (k 4 10 0xa55b93a55976952f4ad15a30a1c5d95acd) (br 112 (k 3 5 0x137274ab2ecbd) (br 140 (k 1 1 0xc9) (k 7 19 0x2227cc7cdf3fc418f98f88f17c835bab62c65634a439fdf60789590a8f1f31f4dc563e4dd344c90e91f3ec723048e2c4ad2acab5f07720d6e7d858a549d2951e6ee245b8b7478af9feb77ddec84a2268db447a3e6311f3ed314a562889928d)))) (br 153 (k 6 14 0x14258b1465b85191068d0c5465963ba7eaf91e5b5197d93f23e577726e9f93747d2f43ecc8c896294ad659f78b13d8f9b67dbfc559b634596cbb1632d0631870aee3f3b) (br 73 (k 8 19 0x7711d7f14752d7b4d90624eab67cff10a50850e0dbe9bad8429be9b67cffdd92751d9f3ff5ebf0bb2dd366de2c7f850afcbb2acb752d376714752d368f1875dd1751d4b4d89645d2f43a4e2ecb7c58a52eefecb136afa7e97cac438c52b6b6a953651cff5dc7c5b8a5a6c8303f9ed367fd6c4db3e7feec93b3e7febd7e1765ba6cdbc5896a629e86fafcb79fa969bb38a3a969b4785b54a9b2ed2f8f94b49d2f65f0c6bd4b4dafe478a5a935b62d7e51cff4be3e52d2f65ecc4d9b67f8bb6584db7c5b98acbb385596e9b136bba4ecbada5614a9b36e3f5309b2857e588bf1429b4ad7660842982bf4ad562fc9f304c52ed9773) (br 49 (k 6 13 0x2ecb72ac9f1566d9773756c8f0ae9ba6c4dc7c9cabe9bbec6d89f6591e8f9f64de8c8f937930df11d2f65d7f6591e52d3d2c5f627abb25a9ea6e3f53) (k 8 18 0x2ac8f075192bb3157e4a99a385093267a9b0750babb1ad36372be9fa3e4b11e6d99695b3e45d2f57eb6d58f94f52f8fa1c7d9166dbfc4d88b21c9b8f91e65a572705fa6cab4beb656d964792f958cd4f5977d93d26cfb8f85fa6c37d773711697cac4466e3fd375fa56ab23c95b6c7ca227098268b2c98a6e9ca7afb2126f9f71fc182dd3655a5f5b2b6cb23c97cacfb27b1f22e3157b57d193850e2acfb938fb32f16bb8bf4f53647dfe9de0f863fd2f4ad7f32efb47c55a5e6d8db45e6e4be564793f45d2f6593d4e5377da3f83d195b4accbbec98a5f1f13745d1fcfaee2fd363368fa566d97f4d4fe4e7fa7697e0f268333e1ac7f56cbb47d365264e3ecdb7f840ad6aca227fa56ab1565e95a5da6c306b237b2caf98a8cb6d0773))))))
(br 72
(br 109 (k 7 15 0x18918a5884695aa91e57e2a4995b86ed253166c449395f31527988a929cb188b2419a5ee257b57cb7b3ae64c4c9658a92c4b749dae2de57290fa6e97a17e5edfcd747e4e2fcab292b12f6be234dd2c6da11ab12649d294cb2f56f091272a57e5b8b7659271ad92f9084d26e2aeb62969794ce525252dc8929b0a6319) (br 125 (k 7 13 0x14e62afc95252d10bd629aeb1284c1256aaae258860a9c49adccba49a2c91294fd7e2fd924b54966996f929aa489fafccb7c8346aab0a4a4ad1d4d52d3f94c248ba528ecc4324792568e4fd494ce4698854992bf2565319) (br 101 (k 7 14 0x15620d6e56982950863993123e6611aa92ac55ab4fe23c734cc7f2b4c235870a32a52dcad26c9f498ab16739a0f535cc434cc9353929345194eafc2e3558cac25551994a228493f4de632f25615594a66322b4ab2ddf260a624a531688469bb494a53188b340d6d145d2518ab6a9ce60de933389b2b44aadcb6a9cc5c692325c8be196f2da70afed225f235ceaf4b) (k 8 16 0x22e2146723ee69d8c53dafc5f9a2df17e2e962b70853a9328ba9c6888519270c1d7e2fcad6f91f2fd074acb15bd4c6698a689ae6f8cd5b92a2dcbda598c2c56e3f94e6f8f24a93b4c5374fd171ed7e830589fc6707f47a2d7e0eabf254c51aeb15bc8c6697a2c5ae22e5eafc5326cd71af2b07f29d7e689825edcce61ac5f96e5ea6c5394d2b56d0712f95a0e63a983e66e95d35254a5554b531116bd8c695d248bcec9dd4d06384d7304cd34666ab0d13254e24ac5a3e95b356e1d4df1cc7f384a5c5d7e2dcd10dd344e1ad846bf1ac57d273857f7320c37c53175172157eb9a6d071194bd9a709a23fcad5693))))
(br 153
(br 105 (k 7 13 0xacb23093e49cc648488194a3a4dccb7cd84a38accfc66d7e56314c9b38326929cb366e4ad614ddb68fa5f1111d3fd9219aa988911509298ca13310cb4dd1f21d765e9562adae9792a61b84294ab4bd8662861c44814a59ad1) (br 112 (k 7 15 0x1ae4fa5e58b14bd37c6bb04c93443151a589524388e8da851f48d4f9374955654cb12ac9f418c5284b10fe58aad16bf25451d7e9585295650962bf4ad769327e31e4192643a7c5594adf13f3fac843b1e9f17a1f53152956df4fe7a2ad2a234bd126a50d63ea7cab5fa5ecb1629b98a658458ce65aa5ae4e89ba3e58aa4c524d7e5e9764dcd74ad56c3) (br 140 (k 7 13 0x2936525a40d644c8e235cbd30d0329186528bd388c5254df29502f90ad19aa91f429e8e91a7699206b215a5eb2d4a23f3b4bd9255495b4665b16b993fadd645d957674bdf2c10fb6657a52aca649f2a10c953996abaa69f9675ceb21ba66aa65331) (br 98 (k 7 15 0x50c744ddb666a5e292cd5652f608db30cc1308db30d02257592ed2f50861d85590c34958be4c9099aaa920fba6ad2a9d6d674ad4958563290bbaf9be9f8c6e95915a4c9a48c8ada36cbfb4d356116da6d266e2bf4d8fc445f9624a5564a5f6d105d116b2ca8a13351a5e95d142c13463a476226b4cd4765331) (br 84 (br 182 (k 4 9 0x344b142415a66ad2d759e9295a3f11) (br 189 (k 7 13 0xdb32cc314e589262b25e8fa2c4ad8649956658cb4451f6d9fc6598630cc232cbf30c5fda44a47cbf24897b2cc319625398ab24ccb36cc3158cb30c479246592f47c9273218c332cdb1966d8cb30cf3093fdbc499866d8c324c9ea5e5fb2cdb3fcfc4ad865cdb63459667) (k 8 18 0x14929ccb5bc251964914e659ccdb91fb78e6cf90c4c93c65aec7fa5e3c8cb5d98f3fd1f4bf0e2c4659249796c65aef6e63d2f3fc7faeeae192db30c5fb2c011265889436c920090c2493ede344cb338ac6197e5d92f2229d29c892c2bbab8bf27c5b47d2fdb8c355c60aef3e2fcab30ede32493224bb3391c539b66197663043afca723ed75d926619562fc8f35d1f4adb62925fb048ecc5116587d689fc304bd335565392614288962c95d9674c53747d2b6d92b2771f61d7c65949556b651df64ecff5f60e4463e958fb4dc5391f2b47ebfb32e6b0ab69ba3e566aa30ede36d3e2c6765243359294cc42fcd72ad1eb0932b13448fc4713a50bf2f4cd5594e61858b25766d8d747d2b23ec33ec6baac29d926baec6898288b2f1397))) (k 7 15 0xad88a64a520466a846694956622b119a5e97e2ed92252b1264c96187d9bac12f43052f55b442957e4793e53b248f95995b0c5d97a6497edb3f82fd9266aec344feab17edb17ec31c8bb2fc5db24c31be5f9a255986979b67f238bf3248530c3e4dd6097a29d926891f618bf6d9fcaa1b72b23d734dc6dc7cfb318bf1925e9826e99abb1ba5691e6497a4f8b15fb6ce35f))))))
(br 171
(br 97
(br 63 (br 109 (k 4 8 0x131538a6239114c51f2b35ccb) (br 151 (k 5 8 0x2635b13d42517adafc8f2629ea9b2b23284a5737) (br 158 (k 4 5 0x2575923b311a34922f09) (k 7 19 0x25292a327d3ed313844ad17479ae1032b56cd74c5374ecffdd9094952d4a531d6bae23c8127895b5c5923cfbcfac44795a30499589e458a1c6b91e9b9f66590f832624389dc65316b9317d9492c4872935f4c4afd353f95d647093148d3b548cb4e937495474b53b4c4a6a4a9ba6391565164c53b4fc9e3eea64ed4d56e2ebf)))) (k 8 17 0x2475b3345754d4713732cd73eede2fd2fad8dba3911384f211e3c95c9599747669249b9ae4d99635c9b32f2e9584e962bf17e2193c5fafe5f3feb65fccb26d8b0ce279ff5b25e3cafe21cac37a389bafe8c9c24da568f3fcae8b0bf32d2b1ff5b0865f98a58d1ca38dc479fe57458944e912628a53c90a6689e6d14715d563ed6e528fb4ac60b5c6e971ae2dc7b5f9967d93d22e45c36bf26264a5284a332f2f69fbfeb61fe4db5c6f09e338de558f6bf32cfba393716e37936558f6bf32cae5b0cb629368c95213cc587e9bcbc6f2f66ddfd5f1a264962bf2da9c386569b8609c2079267e4fc9e379febb))
(br 145 (k 6 12 0x8497a70925609a2cb096a76a3a2c629967f4dafc5ec9f4fcff2d8ce314fe65b5c495175f87165a6e4a5116baeca4a327c9195ee7e2ee6e162f996bec84a2e86a4a445ae65a6edb) (br 65 (br 185 (k 6 9 0x14eb79593fcfeab0ff5597e6725c1ad5b4592e3fb2c62abe3f87f9fd52db26e9e95f5b5199f9febb) (br 169 (k 4 9 0xc1adecb2ecdb29c9ea5f2b3ec57e62a4a5707) (k 8 19 0x2fc2ada26da123fdf68b9fc5f8bf41d376d9567da9c9bd6c7dad67f97e8baec1ed7e5696e2dca90ae5b0d75492e4d95a4f9fc6b224c5275962bf7f35d074ddb67d95b087373ec5713e6d9fd5622c9bb6d174fd778312956e9298a5e9ea6e4de760f6bf2dc5fd162fef62793b4f93b8ba7ecb13fbf9ae83a6edb2be8baec83aacfbc1f0c2b84fb2cbf45cdb3f9494c53d4ed374446e2c53d2fd7b0ecdb45c8632cfb2793d4ed2e4dc8ba6ebf1f683bfd7632cfb1977f2da5e5ee7e1f68b9fc83a6e2fc7b5ad36559f6a71564d9f75b2eec7a3))) (k 7 14 0x11917f4291ebf0c1444ad5faecab36c5d8ae3e4db3fadea38c55b4e1b3a4ecb2feafa5f2b2da62abe70c1c7fbec978baa7aa5b2efe4f53f4c4ff7d8ab838db23d3d57cff16e649b64c597090cd65936d123a4debebf9fefb2767dc5ec6630cb41c9b36e1256ef27da2e4c59707f65dfc659766dace7d94c559b707a9e0ca4a7a9b89b36c8b136a725293a569eaec4d9565d90ea773))))
(br 63
(br 180
(k 8 16 0x2ab394c53722298d2450a633b27694ac292a929884eda6459f691adc5494298aec88ab6ce9512988a628489da2e94cc49cc4592274c9295a2137619a28baa46f9a28ba9468aadc24e5255753157d4754d232729350afc84a7214d2565691a53474e53b45dc24ae2225aaecee635925a2b6b3ac2566ab47948aad1e46928a3a0f2ba48bf2ecd72acc347e7615661cee6245c648d1424e1a3a229d95b4ed5f3862ec32b6aad8c55dcc2359270c8e6eb119254895be55942492ca562b0858cec8ece6625252388b6c495428e88ba24619969953461ce57922f61708385719cd1d174eda25c451cc93fe9ad1476924ed2b27717476623249dd3517566133d)
(br 189
(br 105 (k 6 10 0x19f12cc34ecff0e117aa1446b27912f5e94a55986870b730dc2b09a2a48a164561346133d0c9344e14a56e56a54db) (br 97 (k 8 15 0x9bafc9ba3c9f89eb150d5566e8326ea71ba4fd0623c839b93753e2c9f8b0a22b11e48725484cf66e53a6c62a1aaa8953453d0ad37d8a2ca1ab14d8c54347d5386f93ac511c7d5fd6c27692d653970a120a93857e58a2f3788a32d70aaa1b5b9f9ae2a4a72b6febb97d56ede4665e4f488cbe6ecb095ac94953460cfd2d4dd622c50e1973f45d7e21347475179ebec3851145eb2565174dd0e0e1aca22c1d1cc5b074945d3f0e4874dd62575394dc94d365e4e67b2b) (k 8 17 0x8f29d62978bd3caacd72b22dc9597b2c7b36c5b8bf1965fdcd563d8b1aadf613f2f51719afcab1174fd7e4a9ed3620e6ba3f736d9cc2fd56659f66de4c4bd964b8cb558f632cab399b78313d4bd963ed07558cb27cb741d1f1175f996fb20eab0ab65b6ce75327aac96256d075f89bcbc9523b3d2fd962c45297a58956bf255362dcbd1f36123e539aeb1445b62c53d7da0c252b1274a11be42a6cad5f84f64f8362cff54d6e1274bd163ba2ebf23cb9d9c609a26ebec97cad5610eab27c60ab4a9658bf32db693058b156e37c731ad7e6b8204a524d1e428f6bf27d3616288afc9727db723)))
(br 216
(br 198 (k 7 14 0xbb2b44a8bd3145d95a9569860d1d269185690e88956d348cd767142569824c54d4ed0e4a5314ec9e919474ed2335d646196e45926558b7658663592b2f1764d95657cc5434e161ae616e4fb5c8f3ec9b9189b23d2b41d26b125232cab4198b49c8ba6caaecca6dcd262eccb26e461625595a8b4fd86bf2c298a222f4dd43562db04cd65c298a133d) (br 105 (k 6 14 0x4ec4ed6e5d95a952133d2572f276db276a4a7b992766da5f931b697a7a4c52f4f6138726e98a92425319ee0429c616498a5e8b761a4a315a256cfc6295b2d) (br 97 (k 7 19 0x1294bd3d52565535375548ca475b306ada6f774ec9fb069dd7c9da7aa4e6457d7728aaa9de4c91aee4feb695a5eafa77872b6af870a329d304b6a3291abe37233559fe044fd2b9784655f54cfd7e9e9b73926e97989c794727abe9d9b64ee2f6f12badabe9da732d) (k 7 17 0x4d9973f4ed374f488a53492db4d5642bf839fa5e9bade5555f9d8bb26cfb2aeb64bd1715f49d6d466e73f25f5be991f49d7f45d774ad6f4dd2f2ad3b36f462fcdb4bf26830fb45e7e96ade9ca5e56d774bc9cd7cbe92bafcfd6fc196f57c9593f5bd98e15bd6709f36e7e95d7d274bee6932ce3ecdf45d7e17ebb24c9b58a7a978bf32db723))))
(br 225
(br 198 (k 7 15 0x48d2b28eafa57290b14a4d1a4ac32d0f93868e2eb4795a4694d64a4a4a4a56196abb5323f2f24f3129229ece659ae4c52d83a3f3b13b5cd5d57d67a4ab7370b761a461b6b72f4ad6996d2b261428cb3ed833f2622c2e1624d35b6b22c4bd564c1a4a133d25a2fcb0a532d45f2e1c2c92357d2532dc492552537af92d2fd1764c9354c9bc8e4f4d) (k 8 18 0x889175dafd1f4aca723c6b0d69f3ec88a5e93b2c2ed4e8f91e5f996db25e9baa61628bd8d763589ed8d7332df64f52f3d895cbcb1559476d98cada5ebb92b62cbf41ebe9ba7626cc132cfb9f9274fd1fd19374ec7dcff264bc9bab6a4dd4ade4d8726f8149d3fb992f4c53b4f53726f492575bb1a0c7daf28b8d14252f446da27f6d5b88f9975359d6356d2fc495330f474fd1770953938b9d9c8f41ebe9315a4f53b2777357d194deea4f5314ef0e0a16294a56a9d253467ed328ea4a6e9da7a52537c993d4ef0e4dd494f7024a54d1ff494dc70cf53b9688fcbc8724b3d147446a6bf23edb4ee7247d2b56d373ec609c3190c1386565fa6f5f9fb0c1f7474fd2db3a76bba7a4dd3d45ec627ebba2eb1a5f7f24a4ca2f6732c9fbeeb259d37a68cb59c9fa7afba992d534b3ce53d5dcff49d374beb723))
(br 234
(br 198 (k 8 18 0x56470cf494a4aa6a6e98a7a8529a98a929e8fb29cc345d255d9374c5494f5be2529ab6a6ea4a62b0a7a276a6a7adfcf9315856d4f54db19374c53dc09614c4d19685eb4c589c288aee7e790a561a464c54d4f7b619670a0c6d98d2330c98cb57615aa730d25345a6475254a54d4dd314f4a6a9297a629ea5c5367ea4a6e98a7a4964ebb1294c53d526f2929a2d3c08c4a9949535592b2a6a54a6cbd3d232dbb187093d93aec2b54e619c2929a2d39f8f9324e13446898a56b4e5a30cdb314cb2f4d11c28ca2cd326ea4ada9ea9b631f2649a32d1314457668cfcf2492629b931346929e93b4ad3127695a63494f70e644db4bd3d93961345194c4e196e6427ebe65992b698a68a22316624747d2f5c21c32d2b4dd2f632c112691aa64f53727b275658926c94d7d195b6c654d5f2dd195b67f09) (br 73 (k 7 13 0xadd4d2327a98a5f6f26297e4c56f06a9ae6c9c9c8f9493e5296f9314a5a24bf2abca2f632629793d93e04618fa7d9a28b8b72c4e149d6d248d33c8c55b4e127cb7344c332d833f0fb174c3496b22c7674fd535fa7a979b739163af9525b931c4953939a709) (br 145 (k 5 8 0x1093e49498949e12b11f28cb0493a324d9a6a12c6a6ae6b39ae9bb84b389fc24df9ba2f11) (br 105 (k 6 13 0x464e1494df30cd118668e1c4fe5eb39b69ee0453986929a3c92769ee642893d3eab24f4dbb789e9f47c98670d670e494b509) (br 97 (k 6 12 0x3851125e9db04a4a769ba7b632769ba929ee649ba5f932569ea2e9de1c9ba7b8104caa5c2688e160cb454d2b9790e9e98f54d7e6dce456d2b4debe306da8c9c33f) (br 65 (k 6 11 0x284e12764d956b16446b9a24793e4d996951764d956bf23aa9a2e9dcf45596e8f94f2f21264b22c090958a62db) (k 8 19 0x2fc6b29c8f27cfb1c288b2c6fb6c4bc8ba7a58aeec658cb17d8f61e4e11a46b26e95cbcb1559b663136659677da3e17efb117a9a6cab32d2f36ec636da74bc2fd3f4f5f692d4f7627a979b763958cb47cb3b2a68af24f9b68bd8e764ad1f167659ae97a6e8fd8f36254b14bc8f2fcb726ccb36f165648ba6ebf4bcdb2733b23f3fd998161d3f1b34ed5345d7e4656d3852a2ecfb2ad62979b763d184dd4d5f9b697d8c32cdbb1cb42c6c697b05274e53f6072613edf3451722f53c18b1b024a67e9caeccc9529ca6c709a2ab2b2cb36ee673)))))))
(br 198
(k 8 19 0x5597a95b4c931f72327753252a9a5aa4a62a6a762473f4a52d4c54d4ed0e2932b4b5294c53b27e94a5a98a9a9da1c4a4ec3b1ae709426097a629927919d6449a464a52d4c54d4ec5265696a5298a7679ac93c919a632c831cd1925a84b4cadc8eb26b0a195a7694a62708529424cb4cfb22c931babb23270996c1182adb3852adc4c479649babb2b6ea9509ddc51d988294a14c982b0a9ae1aca9245d4d566133d13756d2b5b97a11aa72b58a2a71f4ad3721d86459264ac88a628ccdd564656d34c60ab449a12ab1c24aadd972f1a2508a12b516294ab254c512691a84ad5d8a13450a1f28caacfb32d82bf0f940ac2988c937622db11a6e86ba56c33ecbbcb8db324dd3450daf8ad434bd4d86f90abf27cb7324d135cdb938bf36cd7304dd26f11346da3e53134437d1acac458a4c4f94a48d2f5c2b1)
(br 73
(k 7 16 0x1494e53d36c12aa9274c12fd965897369d79559a6d111e6597e61e3e47d2b6892b23d8b2ff7e2473f3fd6f58d5fbcb0c54c7736d7e51d5f34d535cece4799659cdb54d798fa0edf0e1326729892d6457d7ca5291c9496a4e959299fa62192bf21e724c67afb1ba4beda41cfb5b9114bebe2fccb36e4e69c245fd5f62d739fa0e95a9b17)
(br 105 (k 7 13 0x5649560ca4a133d346c7cbcdb2929e8a14c511344f22dcc329461af4ad30898a555936d2f4f613751b668cd1495792f249bab93932929da629e8a9e6c8c9f559249314f52f84e1c4bcdb33b0a524faac8952473d564db31e6dcbedf8115a284c2ab2c92b54e444e16193d2b64a1f5a33f0c9529566295b2d) (br 97 (k 7 14 0x2fd2f13d5336c97a3ec7aa66d9292c4c1205115491146e2458a6c689823448ec4552445364453946db47c9925889fcbcdb2fcb18889d68b144367e3bb1e4d9397d93f4bd179b9b62c4c1346575f2769ba72c89592f4a4ca4f9b095960c642fd3735cbcc7d0d5489d5b9594a5625d956e1) (br 145 (k 6 10 0x37c8723cbf0c57d92545d8f3fdae212a52a4950f2a15faec5e9c26293e315ae9b1be608df889c2cb1115f9764f996db) (br 65 (k 7 14 0x9ca7b2b47c8ba9b371b72f1b64dd4d8bcecaca9aafcfc5d9964d92b55d6c26eb7c5e7636ebe57e7e27d3f4beb7d323e93a6e2ae5e6d965525599da7fa31764feb22ad625f9b6256ab97e4c5fd7e4f96e559b64799645e564663e4e53d7dd4c18b3b5d8a53fd563255965895d7d195b5b773) (br 57 (br 185 (k 5 10 0xb1afcd70e14e5196fa4abb1368397eab23afb27aaca5ecb22edb) (br 193 (k 3 5 0x4fb7cd145c95a3f53) (k 8 19 0xdedf23d7ed7a6c559b79732c5d95665bed1f07b7d88bd4d364f53755996979b7631566da3e97894becbfa3f25a9eecafab2b68b14f52f36ec654f772b0b125536559b624b53658d636d53ddcec4f9b68b8bb36c92b2c8cabeb6bed2b47ea79b1629791e5f96e4d9966de2c6da2e3ecbecad1fa9ecc588cb4a98f1dd7e4de2e979b62fc5fa6cb723cab2ce97b2cb6a32fb4ad1f36ea7a31625f9b6979674ad1f49455b44fb45ea793))) (k 6 13 0x37d114dafd2b176a723c6b0df4d8d69f1766fbec3790e4fb2c84a4a6fb6c65a3e4bc79117aca7a58aeec632cff27b637d93d4bcf61ac6fa128bcbcb15592b35db663)))))))))))))
(br 54
(br 189 (k 7 11 0x294cd7ca042f4e28ca64116815397e2056e52b245297ab29f26489dd65254e632a10ad65866a656e6198a4494264c44979866492f11d9ca133d3356e628c95fb4434d7a4a9a2629924bc955b8bd618ab30d7ee1) (br 207 (k 7 13 0x2f4c510225299204c988a624654268b34308921872f4f487254dbcc8a1142d10c48894268e059a732b29e8bf4bd3d254db0c9555653d188f944519248bf2b4c285222989c2253114648ca85313c8f94449eb8702bb0d64392a6d84a97e62b44c917e4aa84ad428ad314a1344f223aa11328bb84d14e8a1253110a745d928ccc41975921cbf6f93261b857769) (br 216 (k 7 13 0x18662cbc87254db0ab30e5e439b64aa5c50b2252622989a24a5314f702324bf284ad2f4893164ecd0e14646e338c55b519386de464e130923246935ce4e3465a464e125e6dc9f025b444c9d1984a2ca4a5298a224f4bf70b324a489264f938450a233f24aec7094956d2aac8a13449d5f9316d89c912266b2e14267b69) (br 225 (k 8 14 0x564d1445294f53119349464708f9508ad224e1284c9889a2792b29e8bd2b52e37c43a5d274b5a63e519285313459a14ae146497459849ba7a385313465a5253d93e04938b7465be2dcc34b89ea9aacdd58169917090dbafa323c911385761365be2488db5194593d36da628450a22989c2bb344509c268a748517e3453a5b278af8f29330d2312334d0a4f0f8b3d7c6f27c6d9f2ff2729da4a98a7b1f4b85297e4ab85094442949570cc44aa7aa1345bf69) (br 180 (k 7 13 0x264c9212564958ca84a4aaa32553475b6aca3e918c92867294c4431592315428ccc414a50d64872545092a6297abf6f8c94c93d2fcc925499618cb324bf30e2ee10ff47c4ba556e2dc9b38586628f2324c55c4e19e8e14a4792757ed1) (k 8 15 0x16d555594f498a929ea5c5e99261a4a68b4c708a238a6288aec509a2cd0e2988f9508e1284c988911689e44aa7a1a2954f4509a2bf36d16385115d8d118a8ca2c50a22bb3c86498a327c9424f5c268864c4531384a1344f231142284c9889a2491195f92a9e9b61ac50afcdb45911385be4c4d1669313857619311464a125288b4531262a6b84923453d12a9e9b636d3d6f86470a22bb1a2509926295a5db4c9700850c451929ae14c4d13ce643456e509114c4d138586324e1528a12957e5e828622992f55a612be57f1215a39a4c89938d1b6a3249d6d464f21265e913276256d4651612e49adc68b0cad2f498a538117a56c9da709))))))
(br 45
(br 198 (br 180 (k 6 10 0xc35fcff47c2c6627c8c32acb170a328516249986918f2671c268898a76e146432848bf3450adf15f4192647d863fe4697222989c2688db338b72f4e6d3) (k 8 18 0x13b4dd494f497a6ea4a7a48c6f81186918d1314e1465be20d9354d2324e4e61246384d16f9375253ddb9494f70e552461968354c9348e4e30d236f92424e4e46a322fc6f0912f4de2294a32535374f79251d3b4f45396256cfc9d9069ea47b716268b7d272493b4dd3dcca144185761a4630d2630c83186931a3234299c61a4647cff1ba4e4a511464d1428c348dbe791be8c8f21a33b4dd3dcc8b1374a5324d1c09cc26f0e23e5fa6c713c91162a3224cc348dbe15a58a0d9324d5348e4e24c8ce047933871234c5464a9a463739b346d8a735cfb619264ed3d726c63ecd79193dcc92f4ed3d196831fec348c62970c57c9a2888e270a32c11b64a862932bd3c95a20511344df668c52b4ce2b50ad3)) (br 207 (k 8 17 0x2f4ad19c254db5b97e345193e489539565695f5b48d38562852b6a39268f88fd2d755653d1048f8debf91e952f261a2edb1864697a6eac48b88621c9b61afc3e30cab16255a7c49a3c6f15cff2fc5fc7c9e5e45fb44fb30d1733aa495a4a68a929ea7632cc31bcff232bf17f1f278cdab28b9269f1bcff1631f2fc6e30cce9d15627c9b5e96e568ce0fb499b6b727c5293ebf17ec51a2a72acad21a6b9f66d956b1428730cd5316e9348cc30ff619263fda6a9a46370717ca7284a2268a32df49c5893e6766830e2299464408e2b88c388be46da527ca22b114a58a3ad1186e14e8ff11749e6e34e0e0d9f695e0c48da22fe12c389bd7d2f3fd862fd074ac367dd6c849867dd1c95a4c5f9f71f0f94a519b0842b0d6224cff68a9d522dd192a6ab2c6cb05724e7e979fe6fb0d837b) (br 216 (k 8 15 0x11664a4c536cda330c6713e7fc8c919cc9e9b633b4c4a9625f94748ce6a917a48d090f516df27647cff36d1757d864989ed1d174ecff91a5c2fd367d996136b70c1c1936bf29cab36d264dcdb0bec19b73f30e3384daa67ebf2329ea6f2f27296a7e97bfc4d9964997edf6187f8f6d74bcc337cdb9189b1656147d3f24694a569ea5e439b6254879f8db0f8a730f6ea923e62926671fe97a3e494d19f8d11b837dba75a77b) (br 189 (k 8 18 0x41d3647adca732cab26e8fa0ea98bf35cdf29d367d953658df4fd1f4bf4626ca73eccb6dcdf19f268319620e5ba3e6fa6cdb32d27a9956732b657d2e8f8db198fb32cdb2191f41aa656d4747cb88729e90c1f306ada3ea3c9d53db92f65d4756d1f54c33c3d8c9c9067da769b82b6872f90c2f26e7d95d4729cdb9f89ca8e9dd7d370e1a3a6e6714e29d3b3f5f8d71c33d4de5e2fcd727efb7f8c52c5bec311e7f916979be4bd866dc8c178e1a393f218ab2dcad2b8b72b4c28f8d61569930cdf3458a1536119252b454e27cff4bd1f14e929a33f1a2371fe97a3e47cff1bedd3ad31366d89b48ece344712c4429fe4f9be9b1ac4fa5e830b12ad0a4e91660afeb62dc93aa6c9afc4f6a6a71fe5fb0df61c347445534bcaaa4b3f4f63e29d6315ad32ae5693) (k 8 15 0x47c539565b97e9330c36ebf5348c48dfe8fa2ca3a2eb395b23cbfbf869a7d671a670b675336dfe535474eebe34cc38f81c5f9563199649906d195f3fd86918ff47c68aa5a6671a691891b149b385190c92f6a661d7c54cc3af9feb723e7fb4c8bc38dc525474eebe41d17d79077f8d38f93c8f8a632d064991f36d5f45d8691a5c5e98a568b13453d42898a9288adab13e519196e134459d6e8cc251630c9348d2edf)))))
(br 78 (k 6 12 0x23e4f1063fe463858630ccb49dbc32d0636e46498e16199c4953d8f8e17f8a15faec9ca3e8ea4695a4aa48b136d679ba76385099eb7c88a3250899709a2d3) (br 84 (k 8 16 0x11f59da363c5fd4c9ecad1736c6db4c2fd8649a461f0db21c8faf8de30cd38f9fe5cc7fd4cc348d7e22ea3a6ebf3fc95a6f5f1865fc7ec64f2ced1b1e57cffa9a568b9b624ca747c3ee3e7f97ebb278862a71f5fc6f3fcbf0f8a75e4c3345a79f0b136ebe379fe2a6bb3ecd135c9b34e3e48cd13ecc35f99c234bd375629e90e4a87dc7c390bc4d15c61a9cc55f86f23cbf0f8b121c952fc562c4870b71c4ea2b94e62afc8630c55986659cca3e7c9e2c4872551f0c33a98abf339a76f) (k 8 15 0x44a94a70e1235867dac4a12ac5f9b62858a659a29eb7c192b144531344a14d8991313fd1f619267d9b6b15b833afd7f1ae5fa0f6f2631f162509a2df628892ac9330ccb708a18ca2c708c55b5193863e30e33afefe51d3b1b65f8dc4987c4f19ca98cf1faf8c55b4e17f8b74645897ae117ea113d7097e889b6c56faec4aa7a6d895a966b21c64a54db399312f4892b4992845294311050b7d765e99261b84d13c85d96e619b6a52546192a50b44c9156c52b50ad3)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, true), (143, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 144 = 0 := hmem (144, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, true), (143, false), (103, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 0 := hmem (104, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, true), (143, false), (103, false), (98, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 0 := hmem (99, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, true), (143, false), (103, false), (98, false)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 144 = 1 := hmem (144, 1) (by decide)
        simp [hcell]
      · have hcell : c 104 = 1 := hmem (104, 1) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, false), (141, true), (138, true)] hsym ((((closedAll).2).2).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 142 = 0 := hmem (142, 0) (by decide)
        simp [hcell]
      · have hcell : c 139 = 0 := hmem (139, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2.main
