import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4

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
    ClosedState 115 238 (0x20000000c0000000000000000000000000000, 0x2aa008700000000000000000000000000000) ∧
    ClosedState 115 238 (0x200c0000000000000000000000000000, 0x22aa008700000000000000000000000000000) ∧
    ClosedState 115 238 (0xc0000000000000000000000000000, 0x22aa028700000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 134
(br 103
(br 101 (k 6 12 0x90aee3293966a52b4b515b1337124251c65765f9292755a26479274ad62b85092b29e8995192a469095a88d5f98a4c50959b243854349d665a93f2cd86d1) (br 105 (k 5 7 0x24e8a8b5908a51d48d84a8447d665794528d2f568bb50b84315fa88946c9) (k 8 19 0x42d6c9d4ec849097e90a56d6b888fd47a2c20d7f17d49255165a84aa2c8547d09ad870a325f10a8fd3d6395b7c95a773f10e4a91622e12428de1bc8595abccf8a1cfd6fa79aeab9093f6b620ee1445193f466b7d1650d193f53f9da8c5795a12eb1344cd324a519abf1493990ab32b51551a6c7084ca823e96aa3a196b465433841296694a99224c98c96aa19c33f26ea19c32128633842d3d795acb5ab88bb6c9e22225091322653644ac458946c92d42650958946ad192bf111485322c5128ca55fa109bda6c2d643430714861244a6264bf60e284952b4b56faec4d8a089eb6a2aa31fd3b2864bcae7e4ad5e232449c3113f57609d5995a5d946e1425bec3)))
(br 138
(br 111 (k 6 13 0x1b6ad4a682409222af412458a52a6462aaab2c846288d1d632a11765796e5f8af2fcb304c9bc9d24566cb628b32fd42e10709666299699a08b32fd4d94a12d1) (br 151 (k 6 11 0x18d28d5d61d6b53c70891629a741192c498a69b444fd4fac899284c9a0c641a646dc581564a1a69196257b142d3a0c2446682d4b1226489334b1286b321) (br 101 (k 6 12 0x912a45a6b2a0b84d10ac9231948532505921fc9d16ec5709521d5a357109488a3d652970a437511e345214f9092baa484b8c2992a6b230dc31949e7f6b) (k 8 19 0xacb1a9686898a66a427136f622cca1484b1384c5344db4c8c536d5a324beacb295e581192bcdc4bdb23695b4265c250d649393fb6c2434e1349a68a6ae3295a4e1575194852d4f73a0d64e8fea351c669aebb36c4a9062fe6e93909b69414a6934dc992712d7d96d5248f2fece5051951d49ada5757c4989252aca9259d3784dec34e765d9096de7cb796da5da49095e4b8f6344d7518d12fc9d314d7598c535d76425216dd5efe46521385290bd947093156248942949c34dba96d5ed270d135d46939f6334d75dd5ed6b7))))
(br 143
(k 8 18 0x9953682549a6a7c44d13845b57b504d33852f624a988b7c69d8334ce188a87190b49334129eb2d152988ad644529a6929466873f0b8c453ba2a9a8ea7a94d8c4fe825897268943287455c52f8cd745054d554d4ad232499a0d16225c89b34d432feadc45a225e88d151d058d068b4d5553d7094d50e534b0bb648b1619a65a5716258a8c94570a7a2574d302b2d2d710e1a5cf4186a7b85c164696c0871b8da652fd1a25e5891a72f649650bb37cdb3a8c244a8424ee244a457918135d79a58d750e7e6dac4d1a684bd3256a9a336874b5ec5f99adf16e56cfc684ea2db4d206cad3a09418c8556969fd0d7528669b134d3f6530925e52d3f649a22aaa7a965c577556b7432c6b4bf6532d)
(br 148
(br 150 (k 7 12 0x28ac4bb2e25554956f62384a9c4868da571ce8c532451b4533430e12a686ad27e2ecc9384a92d4d1abb2c5796650d5a2ecb7132c55c9522ab433155768b7c384b1486b21625ccf6e2b48bc962c0ad2c938682fd) (br 126 (k 7 16 0x109244992d4b91c23c972bf146c934c649525c8b970aec64972708e12e499325266b0c92fcd39f9fe93957425215d9fc549224a8c94c9d4a0861b85714f499595725a9529d1a670972549928916526622244896493d1e5525c8912e642c509bc9d412ecaf5f8a0a6cb32d59252caf4fd216197225c7358c7f49d3f3ecc30b77dab64daaeaf629c2b1) (br 132 (k 6 14 0x14b34d374fc4fe86c4afe3f9a63ec9b35d764e84d9aebbbaadca6ab436c7f34d6f57286a09435da7eab89f97743624a949d3acb186668cd34527234a94e9262a576df) (br 144 (k 7 13 0x1431a234687b10b4ab34f30cacb46879d1575956268e245c9a23145ca6ed1a1a64a1dd452cd349d575c84da4d2755da2cb0b34c97d2346158a995a99a30d627093732da3111326683cb144c946bb5c8c533a936882dca61e8fec52e5c2df) (k 8 16 0xaabec9953cd11555a9a22aadb2ee9f111a2cb2b6a7866dd5936658daa86fb2b7c5bd22ba8d1bd95b54d555ad34acaca16359524912b2a4b84d1a185a8cbc6937bad654f2cea7d26226045a9f66f8b53ed9d37f037b286b2ae7c149e9b3f22214356b842ec7f95b0669c46b2446eaa3aa62d4fb37cd11a3437069aa0da430cb53454f8884ddb6a799a68c464e30cd15359664d11534a69b69e99b276fd8c36cbf2c56a36dbe36c8b34cb356e9e688bdb566f9969de0c5aa826faec5aa827f51e7f5714f889962cac3a9f112c4b492ac3adeb3a9ee1346865ecb4b52c0d0e9a1aea1ab6b561ca1862aae5aaceb6df166c6996d1222a1d3e4f4b)))))
(br 158
(k 7 13 0x193412e5490a1c757268c84265664d9025f8975c88957942e12c64c5faa28b958e425c499675753f54da58853f5215264e3f5219fac450ca341d4d64a3a534fd32c575457ea86a694d9fd65c23854d41cb1a486fb8465b24850a56852d52d923256298bf6820ea529fab918ae12867eac642bb11d908b1294fdac86260e60569556867ec855da09a29d)
(br 98
(br 173 (k 7 14 0x131111164e1a4a62a6cbc98ac4cd0a7c45414ed4d2e4c96d84cc453b17341669272bd0758d14444e1a4a9a3866229298b7d6f3fd4fa2d2c2ae5da96c95e682b4ab25c9598c854c44b198bf4565692b4c93468238692326632d) (br 183 (k 7 15 0x132a692f166797099254b2c909453f632b90fbb497244521c49c4a2ac6ae9fa57cdc172dcad359909458c8b19be99133c552d3f1628c996fd2b4b4ab28cc46828eaba192ccd04a95a589a68649528cd153b4866365) (br 188 (k 6 10 0x2c4a4a42b39629361450531c18fdca8cb41e775916268afca9176599f6446da445214b6920b330cdf70c84db2a5965050737d4d3f57347) (br 193 (k 7 14 0x525bea7c442659258d04b928a93c642dd324d9664495e2ecaf5086fa4e998c9415c96321242a0b443464e90cc431b455252d292a7997216f8db27cbf37eae2825ab2c732ccd137e7e4c6962aea7adaaed25b9938df11254afa5cacd5f47) (br 198 (k 6 9 0x2435934531324b128b1114b6553228b11344a5b24b1b897f5b490d24599365b95acb709215267747) (k 8 18 0x9fa4f954ed4d037e7e995754b3f527ca93f49db952d45439415a52752531a694bb8a4c5254556622a09728ca622651d2e3112e642bb2ba1bd575dc9b574fd52d271215152d6fa9693ee53248490ae519526e2242b1b7cbb1664d95e5dd5d5d2425fa5e58d1497a233f262b3d2caec9dc2445274c4b4d269a52d3f53e774713f48531d19b94ed59bb93f589912e4d125721a587d89dcc54f2fdfca0a236d26264952cb242b9196283855f55d429692cc64485636fcde8fab27ea2a76a69a329eacddcb1d5890aba939fb952d34d5c5264c444533215d896aec5de8a96b7c97949464e16154588aea7ea9a9dcfc90a3327a3e8434cdca32dfa285a68298a93955c4abac6699965fcee424851d525455353ba594d1a3319382ecdba09a27d967571855c6b2a4aa6b2aea2f777a29fab1aae3865adf24298acf4b2928cc9e8f97))))))
(br 93 (br 178 (k 6 12 0x1f6659bf3146432cdfc1a9a9dd154b0b1a0ab25c89b8cbf4a1a6293acf09286504b9525194242854a5cc8531ca9575b47e95b41b89214c67629311143094c69b47) (br 183 (k 6 10 0x505194c5591c2a6a774552c83996a793e6fc245899b270c92b68298cb4549722127ec1ca5add922fc772cdb6619076689dafd6752ccd4859747) (k 8 15 0x11147450973714ece128a9685cd2e828e9c35b1b66b99a3f52d426b6891525c9c22864213341234a184a74a195a7e94355cfd4c9094c69a888fd49c49cff7f262849faaf27cffad8d72fdc2b11218899658ccb7e97b8385cc85be163451bf091b67096266c9d2dade8490a5a93aae4f870d04fb15b095fa9e274db224c36f95729655cb72fd3c93a7c448a14e8eadf3feb7971214c962444b1b89579d9212c5c24456d554fd465594244c9c29dd1464cb51dade348395e959662dd112bd4f64a7e5f9c216288adc7b55d076b8a7c4488c1d9a16b3f65870972bf32dbe2dc4ca623e9167d90784abcaba9684a5a4f33e8395749efe7f24e9f10965b7cffade0c4b6829894549dc28ca1249e22193312e484c84a69fa61992b118664963110f22e4c95f8d730e4258b868f79))) (k 6 11 0x1af2f63d6f2fc6d8974d93e5fd5c7f2227e921688d15f9c26b99a1fb31484c96dc9c598fd7dcfc23d433f5865f9ae4993688a0eaf))))))))
(br 148
(br 136
(br 102
(k 7 15 0x9d132c5256b147cbf2b48faa4a592f4328a64c642dd43466b6465162a696a327e1499fa2b252a5093454693a6c49c9b2b56226d3a4fd27162df4cd8adb1525b9ae4cc99205092a55a2a4af62b4c53d093456e2dd52519192dd861e4812455a232289024c919a7aa41448154b0cb762b2c5190a26c419964d98a491ae6295c65a753226d62bb)
(br 166
(br 71 (k 5 11 0x4cca328ae106961c7f514d7cbb4c9ba3eb3967a5a56fd2924e65636c959ba8b7b50c659a727) (br 57 (k 6 11 0x9593651976e1137cbb4cb3aaa1a73f1fcdf9587f255394cd096066f7b1366e9094ccfe598bb33d2aa2bf459e7e69ade59d1fa595952e8b4314f50d4bb28d3b7ac727) (br 50 (k 7 12 0x950f2a92e6b3a564ce93970bf92a92aa906267495556637cd34e6563158b6066f7b1755f6b6a9ac6b7a7ebdc9c32b8d53d53303599fa8a93d0c3c8e24c91229ec3de58d5d5c16459236d4b564bf62862e4462cc552fd) (br 29 (k 7 13 0x7e927569ba994041855ae118652ca3659a66d9bea909e2fa3e3f99ec910e6db14acb4433dfa628b3bd89fcae86b10ad518c55d9bebf16a449a2588b5314d12c5323f59750d273452a5ecd3385435183d23498bf55249) (br 22 (k 7 14 0x7925469ade6f8bf9ca9632cd384a8a99e5cad9064fd675f96752d399598b6066f7b10925cc39f93fa5a8b431626da97271364c89b54851628995abf46b9366e9c20d4dd35d3228cb16888d2658a264d15a868deca2d0d274a8c92d44aa34510f498bf55249) (br 15 (k 7 13 0x1671be3f94628c8769a679726eb7957a995753e5653d379f97961d4fb3bf43158b6066e34d67959454fd6759dec9fadea293f59cafa5d0c6d962a5c9c8f97e6ba5665c9bdec8f97eada9efd50d8626cd72a8d32eca31324ab0cd659d494ae625ed2b4fc6eaecd359e8e22c95a2abb4cee649) (k 8 17 0x1255f9064fd6669d6367c6fe2e562678b9ba8b7b1463fa662cda7971864d97b5d8c34c573599a6fd16f2eca99fa8aa5d0c374c5344d62aa624fcd3a3c9cb39572734b30b0951533cb82fe8eb7d6c5fd9cbaaaab2ac6adaaeb38b3cfd57a5a732b2ce62933c5b0337bd861a9ea9acab3cfd6f06eb0d8b9fd2d45a18ba976b132cd316264b6d4b938911beb112ae10a358b749916a61a66a7b0ea2b2417c9b6598664aa42a475244532249964afa224714dccb5ab15fa570b1214c534536374c9344c54c8dd24eb53452a1343d235522939717e59deca2d0d461928d214dd4048911a234fd5a9ba9912b7e9aea1a4eb11464aab25897ed11b65fb143890a628ea1625fd1c554c4974689b2247a2fdd75bc8526dfaa9133cb87f2fef64fd4b5168693ab4ae11)))))))
(br 126 (k 8 17 0x54922c528e8c86fd2d0998a6e59e7f6923298d6456ca5b3aadd3d5395a322b393296acea48497e7529767a18c9ade938eab3b5343242b3cac56d6731696a1c7e720e241996b1ab74f9995b2a6abcccdf1965d9474f9bd9499a9642519a1a8e16a84cdd435e6b298e34ac9374ac64a568fce466ccba7aa73f326b3d0ecb852deb3aae90af69589ba9f5947e7e30f2b4cd59a58a5a9f59a184fd5759eb3434cef2566eab8880ab74b56418a65d2e574f17953e965fd5baba434329f37b4df48f95b32cdb52e9e1974f0d38fd6cd4d0d318494f18abfc7cb4a3248cc4b16f95b4c66745) (br 110 (k 7 14 0x4da8c52d094ceca5257db8ab247e725e468c849ba97091a26faf339aa89fd253392deca3a1290a73890b7cfc9fd2c8499268ce6ca31b3fbea4b4330a2eccb192db2b74bb2a6236ca9d2d21aa8db48673272cb19) (br 86 (k 8 13 0x5190e28a573c91e58a349d23236eaaaca2b951959fa4ea2b0e55d9399d949fa96b4969999794ce72655791a70949eaa162a5d3cb5424adcce8a5552b53e2a2b258d15315e57192eb4c6b2a28badc2a2a15258eb6ca12270963add48db28cb1c98b15b94992ef4a5a4e9c94f4268a52d4549d4faa93753d558ae7452d579f8d497bb4b1b3f4cecab88c8ab33f286c8decc8dc68a2ae93a66a7d1692514a5c26ab7d) (br 190 (br 62 (k 6 14 0x6da44891a46f85ab6d5928c956589d1fd7e5daa4aa975555695a93ae10b326caf4884cc8f8c8ca991d432852812d5b62e84096aa9438812ece15fb1433cc5a2862a3555b2a2ad1) (k 8 19 0x344c51321c8690e495549a2708ea5899569101549c27918a20479184210e4e12c46a4a8910716598a990e4d1384b132ad44a947191965f8ca4a81a5966ba24955a85aa750116a4f95259a25a24cc95b5cdf58887176bf08761ac58a8d095548872544c9c2b54e8b52024ea35a21668d58834709a254a323c8990e56a58b121a2709623568515b9899084549a4a1ac5862a4d1314b145437caf619a65f2cd1a1d0c234a2a3cad210235314951a56a8c8c52c45d67e84a8a90da42c559a2ace99a4e90e1454c551a2d152405a2588b162899a12a915e5f952d10864792e6792a689beb13153a3d0bca026892a9d5a8d12356228b692d34b2fcdb2c58a5d)) (k 8 17 0x11ab32fc1a32149eaa1665f9762a3468a23299346cac51363f8ea469be5bac44668aba9875c545466ca0b569554d15972a928ea24c7f2ecb32cea5964892666fa12448df4244f32aa4992746b9beb10bf4ea025890949c495552544ad4c3ae26baaa50d1fa2a4ad146881384b12325ad14d11636549432cbf548e14e8891fd925654568a422fd4535d628d2681866fa251a689b6b5244c93685ab84912649d0bf4854546a2ad107f5fb24fb8d)))))))
(br 140
(k 8 17 0x9da565dc554549ca297e193413862aacb2c5fa669fc04a993f54e9245549a786699741ad88aace66aeb41abab29a915b4a66a293f4cdf65a4bad654180c945052b66ab27084552756b1292afd7528298b34db7c85f98b1549c9fade8fdd589495f6df101b4a92ac90193aaa4fdf638531a2d0ca0a62404aca62872fc569225497295ab8beaeb4117280da67e2e2a0a036525531938db0a95f92a6db629130b315068afd)
(br 138
(br 146 (k 6 12 0xa352cdf095a096623cbf2d251add62166c937d222c481246127c9a37b14b2ecdf5b9ff89282c099a56a12264cd275a2d317a2c4bd3269a53495bcaea10ab12cf4d254c9ac94156672e1) (br 156 (k 6 11 0x2e6908c934521386ce385ff550893e521346f6548f9324a9345a6504d15358a2f4c5274a9345c3370a9689c32b) (k 8 19 0x6d8cd23e4e62ac4a929e849a25557959c8f53cb34ad324acd8d550a24eb12a5095694b26e5da7e95decd329e9bab72729e9fa569bb869a1a284d5468a12c096270d373a29b3753d2b3ef261fe5997f5b3ed6f4af1227f7b2c6b2ad2ada9695a8eb7e25972cab7a7f27152848af6186da5d3f22d661aeb1518a33f8d75dd5efe12195af2a4b0ca6af21634da4d05093eeeab70c52f5c268927314e128d894887f153891716495268aa690c9ca0a42c514fb3a429fab6a9a6e95b86aecb0bf3364e2fd274ac5257e6ebec8919e2aec35bacc8f58893cdd7956d4f8489097e66922b76886d9372fd2b618fb5254f23d2656d4f4ad4959ac58a698c3b3aa6d3c59d6c5793b374adc2df)))
(br 127
(k 6 9 0x27b392f61a7457e851ce4fdb194d4e5439697b28ad33843156aa78b14ad3161bf45c9a2709fb4d0809dc9b28268e3d4f69d0e971f)
(br 132 (br 86 (k 7 15 0xb9234236964aa649a8cd2ae51a8a14d54929fa93a72b5234ddb8a0452c95554cd4c8b9409f34108d499761868d23c812f4cd449f3310a32e49d658fe4497a6b8599264dd2ca32fd9e1e47f6992a9108d2ecb3a58b92052a5194b2659628c875e8a59469cc7caf32d862f57e1366590247d2c4e502a32f7592fd9e535bb01176283432dd356186fa66b32ec9b49d9e27e93d0cb72672555dae28d9ab1) (br 78 (k 8 16 0xd753d3705ddfd7e53d667d93549eb68f9579bb7c674859a95793880aab57c4b2c808aaacaa2e74ba6155513baa8d1b2a8b9d38858e746ed55454c9555e4dd6150b431416e99a344811e73a3443753240d06aa6768a2e4bd3366b3914125456c71254b958a83450cf23c7158912659525ccd69e1bb4f616025a4c0a83655168633cdd8f9694d5859bbf4abacea1ab6d285c9352977dabb06b140467ae6912869ab46d2052bcac46596b012fad1ac871345015e6722b3716843f4b735d62489bb913468b25) (br 102 (k 6 13 0x33a55f124c85d266cac68a3baa6b430b12ed6e4cd341329b26ab9589022e4b168c942e5912f68268ce447d7268926699865fb7c485724c952242b928ca930d124c576cb) (br 94 (k 8 19 0xa30ca2a84137502264da468993e8992d46d2347d2c899348cb36d22504992457228c87548469ba812e46d90ea9268d72dcdd07a6eb2cc22826ea04b90ca4391aa93ac04375b65c6963f45d2d26eb6e0232cdf989224c4b52a4f237d4390a242b6b37e848a8cb32249f26596296aba72a325caf4d93737d1fbda4e24ab369b3c226022649204159936658ca3ea64751e6823f642bb24a50d2556cb37e89391ab34ddbe37d7e166fd4d52737cbf679aeb1) (br 126 (k 7 13 0x224bb2fcc31226912a81202194511e4ea2dd0246aa413647966d330ccf5aa64549124a8ba468ea4cb74485a659539515026e97eb92965f9b633d0224ccf127356854d488c8d95455d682c914155c4b8522a88246acd922cc2450a4ab6d7e5c898d05574fd1f61854afc8f224b96f8b31749b2d59eb1) (br 110 (k 6 11 0x177250af4fcdf49a025dadc1a2a39c932659beab912a92ae485019f90157901505212d4b95d9bf431be9ca9b27) (k 8 19 0xa195375286990b154d57b4a6aa29a3250d15893254b7c4a8f28095212a42add2533c679a2df588d12a4ea1a24aa4c51ab6b133d92122699a280adcb3a96acb2b254e4df46d34346866f8d12e4a92b63fa1458ad452d6e9c9be8da6ef4648d2468df588f438864d0eea6fa4a1922c682b49d4b492a3fa14245266791258ad4244d3345015b901296d192a726fa344ab02a0a022ae8d49d622355234479605415a8b15c8b69bad028d6ed72fcdf33d62505012fcb15c8bb244cf24ab16484aa8cfb32da25d162689925344293235c915b9beb129ad14687b9d046a8d2a57844b02a09334d5a8bf345722729333d926d2025f8cf5896a68869c954d0d392a9ad12a454932df46df44a932549927d))))))) (k 8 14 0xa6b4c9aa9ab2a869ccfc28e724ad8c92a9a604dd535639cd2c36da65da7ea58bf36d4b9c8db2c4bb2ab4ba1cb45d56561ca1d3d254b5311a36155361d369609958ef292d2cbf9c8b54954f9fbf4a7a565554927aa4a6b8905197b6f33d879d21453cb7aaa7aaca66862d53d4ceea314d125a4f559a1a6499e74856245eb2a6e97249cc550d6a68dfc61a669edd59615528e665aaca9aaf42d70eaa9a33d37672273432eb374f44c8fa45de4a19969597ec317161eca4a8b55a5659ea5b4f4cdfb21))))))
(br 127
(br 143 (k 8 15 0x29aaea8b39277010addee7219b39b193158e8a2737b8a8c94c4c57eaec9898a314cd5d9ae22cade1c97dbc839824c9fa3d8dc4593c5b17e58a7a838f6bb59898aa480a83353f5464d4c53f587331167ea664542a48950d83391264e9624da87414c454936a1c05462632d51423a9b2fcb96497b4adae6199b3918ab6d34fd5dd2c173332d5354954228ee2265715353b0b72ce2a2dd7662b268219a9ece5a24f4792972f255c22245db24a9314d1989334b53950ca0a6aa3052d334d96a4aa1a5602d3) (br 131 (k 8 15 0x142a08b760ce4649befd242242d37087ea6aa14c452d9250d04b919ab79be5cc85762ecdf2fcdd49cf44b4e14c4fd4845dd2cdf9eac40d6af698bd254d75997e2fcd711e5c95a578d6d31a25c97e6f9aeb3498e128cdf24cd72fc6f916b3588909726fcd4c9262a93f4a0a4298b4d7733296bdab6304b92a4c924299be53123b5b5d8b94dd5b4d8a0a7b21177334b5f659b141c254b44c535e661163daf6b324c9eb56bdce54b2969ecb47c87f4cd7a9ac85a618b4595754d3762d214d8bda5b4cbf16edd1bac1519674f53952d214cc0d72d485324396e9a91a21c59c857ad32fc5bb042664296b157701) (br 162 (k 0 0 0x0) (br 142 (k 7 10 0x14b56c28666a4a82909a29d1825ba425053164a7a1fb5b1fab32dcd7699bebb0df90a4e7e87ea9b373e53199898972fd49eb637d434be7ac517a242999c9394854627e9cd24a0a733753d824e49ea72d1a6a5e304a79a69bb45bf15) (br 138 (k 8 18 0xc32fc3e4e1a0a42aca92a5a4e324a9565219d8e196a7e05fa149b64a9741344169a254d245197f01a6adc29a4cadce15185b952fb459263ecd75d8e10e126b3f5759859a7ea6adc7f618809625dadc7131527386d6c1101344f925eae12e9fa66c9234f9404d1bdb12142bd50549334c919ad1698c1334c9346da27af90d39dab6a7aa635e669ed64a6a7b4170c9493a6e35d7f59c8b53d37b58bf4def626693accd3ad869d3d5ba5cbc518c5525250c52c8bb5890a6ed3c7c969505c2525a35b598d13e4c34194f47849e82c127a90b445b9765e91af97db7c699a2525926e861a8caf4ccbb5f8c32a4ad3048537459ef6b78da3faae9b2feb614669a7f254ccc3345ae5ad9b2fc8322d5b1ae69ab69b17e56aec2f6aa479aec39b86490a4d9bab714290a3468aa5f739) (k 5 9 0xa7aecd36b9a2b728c9a9a2b5a4e62b046b9472f))))))
(br 92
(br 128 (br 132 (k 7 16 0x47e7239952a32bd3309ba5ac623d635192f54d4b58cb63396f54e7e9985e932a35bca0cfc4ccccfe4864ecb26a58aec9995e5da0e2f596bf1392a5463992e5db0c505193695a7e8928a99cb6ca35e8bd3a8ba932575655f4ba568db41555029094f102871e45ea8c2eb6d219ab4c4e8dad1) (br 131 (k 7 15 0x272cb26cdb28e9ea9ea6a6a2829296a7f23ca6a8eb1c7e72d31a69cadeaf0a34c8c25aaec266ba36ada568bf5ea9a2fe6ea98db2c4bf6d46ddbe5b57146ab899346f63156a55da75ed692d5539cd2c2bda64f97e34cbd304c559a7659c9f2ccc534d965dccc2c9662e33d2b2cace5654b54d20440cd451af5a65f98262bf44e52d4c8d32ee665a9a321) (k 8 16 0x504a0ad3252ae3135d135ae97b595a64a60a5f332ba5693a5756d4c94a0bfaeb5ab6a4b416857a3336d6055d9a8c3b2ce5270972ed2f30986c098259d594bcbf5e94afd0bd3e559a1a5696a7212e5da4ecb176db1fa9ab4e9e32c4e5594cb4ed62ae971cd4b2eca7b4d8614b5e94b592c4aaa7aa7cd4f999861982fd1b4f92956a68c854d0fe5b9765ec51cfd4b14f97a4b336d94b186bb4fcb72fdc21473f4cda2186b1a9e59d6c9b272a1a7e599373b2821ae734b1e49caca4ce824cd2d9a93940b6ca0aca409c28ca55a71f))) (br 132 (k 8 17 0x28626e4edb3449330cb31124e94f51d6f516ca2324d907a3a749aa8e28e84a3d96825e4752754237cad28d653f56290aec4ca9a196cd374eabc8a2ada9aa0f41244a13453a4854d34512274a6d05215d8bd2b5273f563330ea508db589a24bd920ea3faa6df4fd0725e49b4c9b13a3095d52d62ba96db2d0e8228a9faca999a741aa864ac471284d10b750d6250ecaaad069a4482950371644b293aa10adea5556d545b28a6b4cb7d08a54ed04d19c8c91124e962bd3e42dd634d4e64a3423a903412824e8ea44af42eecad0b26331f) (br 140 (k 7 12 0x26b390757daca6e93749410d9666bed3a2448130512272fb49ccc4e52655d2550c66bed774712165a8632cb3485824cd5b9789d24f1d1b4485f29ab34bd7db14979331353868aa3a7f395ad2f7dc7c325764e939305555163e3045d1e5592ea5ec858afd) (k 8 19 0x4eb859123e62dc5590accce9ea3a8695c84709f2a0a4227cb332cbf1673d5943466a929fa90a7469996610af499666585091e9369952751266981536756ede979f6931dc9f65a767f1c227cd332cb349a26664f44997e59ccd620389634196a6ec9514fd1354754250d354cd65a08a526583390b14f65a2a666f909bd0cd33f68e99c85762665a9332d23a36d755654b51d3d4bccdb891d2df2da0ce421c5da0a6ac117a52d438ea6a565414d4b12debdb29411d51d2c4a7af68e2f5352c667210a3acd5ba59be99b8433666504bb19a993ed332d6428ebe58a2d4c11a733514928d0dbd42c8b021a771605022976f4ce826094d51fa228541307862b76f58d3bda8b79be99d053d50d4b1369dd374e28240cd525a2ce45bd459cb449ca66e126a3356337d3396be63f07))))
(br 162
(br 132
(br 103 (k 7 15 0x5c58959458922689434d3242ec73a59575195e4ba7e5aca4d5d07536f62de65aec731fcaba8c97cb9575ef129b196998bf52d59ad8ad56e62a496f9bcd42748f599964d95a26cc323cbf11a28cad4e91eb3588ad4c9ba595792c592fd2ca648a15faeaaca43191324796a5095ad3) (k 8 17 0x870c2bcaca39d34991227c95250a2268a745993a7517e2a53a7f0a923d4b4fcaf5f9924ed37619ae2bd3f34536498df4fd6635c92ab6db99ac4346225057a35cdb4fc2ccbf23cad6197a688b76db7d330c9598d14ba8d6252d5b2fcdd35c58b4451a7e4bb25261b73f25d6f1866bccc5896e569ba4b9267d88b16c7b4ecdb61b7cfe2f4c32b4b525e9369c7cbaab21d4b199a7e56521a3850b6cbd30c5c51992a86d7374cb4e8c89d46dec49d50464cc5710db4d60ea1946619476f992b1484ca0cf4f4fc7b41c889fa3da0e4dc9b5b9bf47222a08a15e93235cbd36cc358c7ce6bb))
(br 140 (k 8 16 0xa0a8c33d92bf0cf5faf4133414c58adb282548c560d645658a185652744fd4f4cdb65fb144df1a4d93abbc1893274bb23ebf19ac518a5db6cea60c9d13abb3071f438db2fc9b0db6293b3309d26eb6bb0b328db64d869a649d4dd771fd3856adaaeafc9528dc2334a3176659bc2feae938af2b4c5b7a8eb2a6c37d4f66aea5fa7f1f67c447ea4a9ca6a17b7f32d4956d3f4cc6d840d6d7e66d1d8a51ca399443274a3aca6f26d355d870ce5753f63efb13a4cc88a669d1cd7632cc150c4cc458af9) (br 126 (k 6 11 0xe12a4679c254a669ecc5392aaa7a6253c67af737b297b6155d30acfad9875754f4de8e4e5594fc64a96c4d3c54cc667111c26298256c9737d3f0b1265926fa8cada969fb0c62b4c9b13a9baee231f) (br 125 (k 5 11 0x1532cdc2b6a6a4eccc2a4f99aa5ac51c2346631f1712f499275f2bb17721) (br 124 (k 7 12 0x27a9d1ae6d95e51a66b113756da6658cb4c566c51329d9252667a26487b798a5653928581506b699892a9f3d51d3321d3b39899e9cbf28e62acb714ecae4853abb13a15b4ca67831d58a60c75589331329d5d8c5274b12ed0e18a3149d69a4f3309921d3abbd3ae311) (br 143 (k 8 17 0x4bcdb9ace45b98a9a9a7312629ab84608db628cd174ad5883159e4391a3aa84913853a244bd8d14c6ba36ca243a7f83163c3a9e6256daedc4c2adaa1d344eb85525a5996245109d54a1c3aee4a1d34e12c94d3853119e43a9a2c49db6a8670da44399e70e24f21f4ad5c44cd25606a62daade470aae869cbd37496e2a0e645ecc534c4698a36abb6d38543398d34785691e5894671644d14eda53215ba6b15a11ad668e1304adce8c559541b6dec5b54dc39a3712b6bf93656da6a184ca7445b6d767258d3326669a3c3a98a589959311) (br 136 (k 8 18 0x599a6752f66159426ed329e9bc9f4e4dd4fc194f4dca170a74a786d99737127b59b7431934f4c7061b69b6354ba6870b2cbf35d774fc669b65fcdd074c54f9994f4c57126e83a96a7ccede4dca0d554fa398d1c37726c99dec4db1a40e1449d3a66a9f49adb14ad98656cad5996d62459b1453d67279989930e8eb129264865a7483996c515f43149325672734e9628cc334c861a68b29e93a874b286cb378bf30cb313264d9492d1d3650ca198a56accc92b63f9374fd3699a8d62cf13f31a6fded9e2c66649d4328292deeb6a387523437ccf4189f33d962bd66990cfa1ac42891a588ea1a4514e47567a8451a42e14e89b1366989bb7b3c9ba9f4718a379ae4956683a9e49d62a5ccce6bb) (k 7 11 0x9acc49aaa499565490bb23d7a4cce46793a62962d114967851d6549588a4b3cb131662292cf29f339ab84524bdacaa326c70b2cd36784c982cf5d8508b2bc9a3594e68e2929caf44c98a58dc44ca929cb867b21))))))))
(br 155
(br 78
(br 147 (k 6 13 0xfd9099a679be832fcd70cf4564233cbb5f888c559a9eb2c65a6c80a7a8ab4c8abec45533889fadb) (br 153 (k 7 15 0xc534cd11a67e99635cd134ccbc19073f4cb2ab83dca1c1fb01424a92948d47451a0e92be50f950b1c1b2a751f66594613e8f9bec53f6b62c521ce8c327ca33eccb3f86faeca332e3232d1d6ba64839be34cfb314db5097e6b996bd1098c8cb7e98a69b3c6798635d767d996e1) (br 159 (k 7 18 0x444cb3f455f2a119b8a1357c2911beaea928fba7ada4e6aa3e511a48df496bb152e23f92a4456d2c4d12a62a7c9f67ed94ae9093f535aac7c28dae2f8ee5f9064da5650d391bb11495765054f495b7011fb3d) (br 132 (k 6 11 0x9f33c658fd4d76e344c332c8bcf9154051f3fd8c679976f0d75d98651abc5da8e272aaac6a9a8cfb2ee3e176b74662adf1195195e1f36d2a519136af8aa0357) (k 8 18 0xdb3ec929c28c8bda831141cfb222acc04bda03199caec5262297a4a47c6190157880b0d253fdecb3acaa3ab36f9cb4c88912689f2444d1a4a3216bada9f414f555b78e14951d2a4d13e4fb1f307293199cb7c345be18b49556229785aa82b594970c44a916ad11418aa3ef93ec7d9769ec1caaa7b0146673631012ee0e8fa32232bab7c8ccbd258ad742ee22709f27da322da8eacb114951967a022725b98b112c4e1404a91675562268d24beaca70c6451be62b57202678fb578cf458386727ca32aaa9315594c5146cfab8cb0d2b892b113ec4cc1d014657633d192ee4dc54839973d40480d5d3569c844d6028ea22564cb8c854dbeb5a831141d01466722824ca73474f50146642fd)))))
(br 64
(br 128 (k 7 17 0x3f516ada76cf3849db5cd116a5b823d465ba857a5495a2d4ad4a9a262b4c22abd294ad2bcb16796e709ae6880af678f63fce51551a429eaf4a9314d169a6c9ca42b788fce4aca4343445a657870ab33944666c327234d57444b1315fa908bf9f9415651155d253f666db) (k 8 19 0x9ca67113ec448eb091a664982fd2829eab298a4260a3e37d3f47d332fcd326c5a96ecb888cb2bcd37c8df55cfd09f6595e4797f338382b53270c45864ccfd47df6c5084a8cd61ad061faa345a7695868a4b112430715e9f95a5fc25274d856c446fc1c5f96b09659391a3092131961b3c9991f51d33848c31d4cf88ac45696254a7e11e8b4fd2b578505214e632575c26b1398c9525ba2c3f9ec8ca433b5189cab6aea4a076cf1bc8f2fc632d73f54eaea31cc2a5192deae8b17e3eabd274d864a24c52c5b64bc30e725e952a312a3fadcad1c268a127cb7c4ce728ea42a0c45a642459d6d5761357147b698b39495f715))
(br 50
(br 88 (k 6 11 0x12f4f470a9a24e62b26829094d3e4dfa4c5498c7c2b2aedb5434d64a6f86b3ee5f0913349eb6242a349d36958631d462a65b7110bdaeca337e42aba6707) (br 93 (k 7 13 0x3051d28592a0a322fca9465c290c54a0a62609c290a7a8fbf430672a4a629995952643070a325521334ea4871a26850d64994d5128ac249e87ea7a99ac892af6e22669a1aebd376822a66a284db30cd7314dd132a9469c301) (br 128 (k 6 14 0xc52bcb72a4304a96b95e5a97e5e8b5678bd699a2a3051af4e133ca92bcc569a6c2a53328d7a5f8bf2dd8adb15e99a12c3) (br 103 (k 5 10 0xaf2b69d8c14ecb544a7a8aa8c2f5469b1824c9be5e98a5ab2cc3) (br 98 (k 6 12 0xb59c8d330ccb99921a3a3f110c12655257943152b29e922a0a6260a428ca3efd0a98abec90a6707) (k 8 19 0x7d936619a6752338d4f41c36d5f55d9993334cc38f85ba8caf26c57952fb111385524db0c61b4cfe4cc609871f1c2385523e922509fc4a28cbf26ca10d8af264a1178af2647d234a12a450982549fc7215e9da8cfb26cd3136c31f6699b634e8e28c52284a9ae8afb99867521864a44e1344579c2c11e48512268a228e9f270aa45492238a42709ba8d2689da8ccb36c54d754730c304a9575467d9a61c2a9619fcae2bc9f254d13045f55d3aa9a9d9c2a9264a13089126451b0469a84d71513388a127d9fa3247d304cb30c60aa62a89))))))
(br 71
(br 147 (k 5 10 0x8b1ed3d27a9b0bf4862a2d4bf1fd9e9eb2cb105b93665d5cdf534ad8a9fafb) (br 153 (k 6 10 0x69a2c47ccf8c88b2bcdf62888e2d6b69b0c619ec2f4a334c234d652b0e023f56237d1934cc335d8adb1a63f59e2a4b562b2cfb) (br 87 (k 5 10 0x6dc45079c8c33464284c048ecf43f8a6dbeda8c8c370c5461936c5) (br 111 (k 5 9 0x519966dc54fb41c8a9f2839f6456332119e8fbf44f986518f67d99709) (br 171 (k 6 13 0x5ad1932d092323f952709164d88bbd9f66dc543862a83a12b117b54d366dc0460c854be722ca2cce53533642848c353d09b789b4ad9ed3) (k 7 19 0x3fc550147c4d996b7b3c0cf97bd8fe1fec6c1833e5c7f60d63b289799692a7253546a08feb1abaa7c54fdb783fadcc32b4a922a9c9b690c068e07f5b9466195315485073f67a2de3fce4fd4858a1633f7168b19a9ea6c33adedb8f8bda6cbdd8dab4ac35a727edbd9ed3))))))
(br 36
(br 57 (k 8 19 0x8ca6a7096f3f37d3320e7b11533dbf3b083a859a2667f4fc5f2bd92709076789ea2ac908d58b7ccf3357e146771628098254afdba2671151d3d47d1d26667a3ea3c645ea3ea3a670912a54c55ae19a838f23da6489234b52bca962aec5f8b76499e2bca962a2c678a368d073f888a0283ce467c2521b781dd467f5bc8bb1884aed5e2dc80868ce55d4962a2a6b1dcc6b67e2245612a33f67e2de4e9b14d4962a4553347e2251cb14cd3d7e94f49533808a383b6c3d85f4d99e0f6bb294c53f90e4053d31462b3d5e284d15bb4c334dd315766d9ae41cd74d90957bec0f695cfc3da8333888d1374d70a94cb162a48533809f647d47455014ce12c3) (br 81 (k 6 12 0x9caae99a4301474809012c666b1aae225019c8bb90c4499a43073ec4499e9993980c243a91235c5f9529b32caa2fd0134cd63856d466ba1ac5fc7cd7618b1568b7235f715) (br 93 (k 7 19 0x4e5492b2a0a4a29f155bd394fd33cf9154e533619394ce624ce8f1127237547888c13858698c84649826f850b6c509c32188c7499a4e9f8e18ac644ad474c622908992a531284c58cbf460a4a9ca3216f9f4c4c388a430111590a6270bec9c9479096353e67070ea30cd7334cf4cd62335672fcb18aa0309) (k 6 15 0x58912df22d3321cd72bc25499224836f8ce9990e14a54b7d1657b0c9b10e5796ed3036e2a7eb7d6e57986fb24e9999ecb))))
(br 29
(br 57 (br 125 (k 4 7 0x83a86bb36cd72128aa8cc3) (br 97 (k 5 7 0xa54cc6b97eb51be99ac470a3269a545a87b99aa4689ae6797ea3) (br 105 (k 5 8 0x27ccf294a917b53d6f339be83aec3ba3e6b9a2b7) (br 109 (k 5 11 0xb741c4c9424494a4a97edf23ea31473326c9ea2b27) (k 7 19 0x99e2c9fb5c669ae09e5f99e43a0c771acaea6235b5d4631454946d71ae62a0d6e374c52fdbea18bde7d6353e0ebb1be83cac6fcec839127b06d6fa0e5ba2c3f9c74450742521b790745521cf85fa8ec6146cfababb9fa4e9b))))) (k 8 18 0x4bd4f4f4892c49dc7c5fa9e1871567d5cbd91a7e9f65199e5f817f67678eecb22cfb3fccc19ecf95a33d869b16c35d4f30ed66b36cfb51cfc5b8832b4c56197e6d88a98a7eaddf665b7c519861fc6199262b3d361a26595b154056ed31966d93d5ba0327141649624e5c2a486fded6f58c3162b5719e699c2a1adf3f26269ccc669b7278889c94661c55474c6422fd4f37cce9ae62a86315862fe8e98c463a51ca9ccd274fc4699270c5632165a99b6bda57114843a90e4c99f197e8bf5bd6353d5d24a8cabb3f2d73349c4cca39f99ea797f1526a61c8602243157d86fa875b14665ccc6fd1c648a35095258c546b94a6199e69c061208b4d8976f58cbf37c55d36cf53e0ebb))
(br 22
(br 57 (k 8 18 0x11f4ccdf2c5154ec7b1334f51564841afcbd6f99a678a1b2493b3ccd4a85aa54876e8872342fa3e41a64a962890a66a3c451f24f1d4648f99e99a8f09455aebb20e3b9072dcd619cb741ee62dd0695a2c2227ea3283ce4b5c85155d8b38eea3b184962a90a3a50ce1889faa39fa4e9b1218a89b2a5154cd1f889474ccb14f5fa838a35754f4953380b6c37d258a890aecb18391f45612fb0774acfb4a8bb37d0628d7e254a34cdae4cda217645a66978b5465be992bd8ac312a6b89b3449580a7a3f63e1769b35cd18a8872bcc327ca96289b3159ed3) (br 98 (k 5 10 0x709a2569629b08b5b9a66095a5a962990b5344b14d8b14caa44f4cd5d8df6d9f6a1) (k 8 19 0x2fc7d35cfb15a978a52b6aa34ece6b89b7d9fc548834c95a611823e97e6b13199a424450949cbdccd8d2b6c6a638329ea6909addbcea4cd211c888aa4c13849a59d093352121299a438da3860ce4792427d9fa994644cd4788aa6ca385211c355212d73ee2a2431541e7abb0c1519334fcfb26cd33f8d71f24e90a0e7e84c549dac450715f093a8d31345f95e619d6668f8c122260a4e90a65193f6ca304af2fca32b62a41cfd9eb3cada66a38c92a56735e2a1464dc55f24fd634cd318f9417d8bf26cdb7e86faec5699ea3286c3849094ce0eb106f21c7b6b8bb6087f2bd276785db5ccf419a2458cf2d4b724ed73453655d332bd8614a58aecc32fdb6136b52a4ad345a701)))
(br 15
(br 57 (br 204 (k 7 18 0xb3acb7330c5d9867daba2ecfb7ea128a91f455476f70c278d268a3e84a73b70fb41c7ddbd76b4aba7e96f90e7cbf99ec1a3e578a347d15b7e4c5b8f60ee6da6c533ed46458cf2231557d8c3f9fa908cf849254bcb78ab4c9c93d33d9390a128ab7c2fc9b35d766d9f7270a337d0768d763d91628db6315f622cdb5cd8733) (k 8 18 0x909faaea128aaec22b3b59cb75bd76a32f6b79fa33e128a85bc573e90b4c9ca125ee2a454cf47f26df2565d9f633c50d463f9be5aaeeba2f66da8c90a7abbb996f5953d314cf61cfc2dd764f5b67dc9c2fc99224d731576459f66d9873317e9d85ba4ad71dd070d7519be839ac9fa4f434ad761435fa0ebb11d2b14cf611c771ad2b45890a2abb14683d8c5b95388a4a7ecfd274d9154f50122b6f1bf474cca3c7db626cd12bc952949f20ea92dda628677314d12fd2b35d8628e99c1d1f23f09455f7b51ae9d8f62e6bf11c5ba4ad741c77146629be839ac9fd0d2b5d9162ba8aaed632867ecfd274d88ac44fd41cf9405216d89535c93b14d1699157d8df5bd635748aa327dcfd091c262ccd877d)) (br 204 (k 7 13 0x136a332c5d921699be526f6aba4e9984daeccb34ca32671fcf954456de699be2c501ab8bf99a4e1973334d5749f3e6b10742515b19155d939699094e5156fa4eab919404b199d74679125898a28cbb34d27808b1999338fcc418b6f699be2033932cdfb1aba3ed194054390aae1968b1de1234e66c3) (k 8 15 0x4f6729090184a2abb17b8a9fa18a68a137b9ca42d32f630c5f5b95edf19e7ea12c69621f6a337e2a34e035717647cbb33d863589b1ad2b2ef3f3f17667a029ec9c579ae6897e33d97330cf4587f19c6b1dc6f1f662a2c7b5d84aaed3337d7e2641fcdf5d8a6952347b27693a2d6e35cbf5787f55c2f0fc5f34c6dabc65b3c58d763fafc698ce50d773f47d360eab2b3d332253d2866bc0484ac43ed3b3f8d6679631f2025f8d653dae8f9f71551ed4629628f893a436556d3347e2249d217c93348527809f64847ecce0e24adac45214042c59a62be488aa4296829291b198a8a32d4af2dcbf23e6bb0c6b87758952bb19a619a2fb32e137d)))
(br 8
(br 57 (br 190 (k 7 13 0xaf35d3b1ae254d73590716ed7b993fa193f95aec2dcd6b9a568b0c57ea225bcaf84a2a50cfd9fa4e9b115889fa909f24860283b6c33d5e12adf41d761b6a13456ed32128abec2a4f94662a446428486b62e66c3) (br 204 (k 7 15 0x47d3d4043394f2fc676f95e64d391fda625f9f30d73b194d58d4fb7c545bcd35a62b5d1635bcd38aa7a34e032117658a028fa7a595014f642fd17b58e3e0cf7b2aaaed8d6f8a8d380c244f5766d9f7270839ac62ace8f9af735d8a37d9166d98733) (k 8 17 0xfb41e727e907ae9412f4cf47e128aaec90a2a61b3e3391f4e521456dea31c235cd19c8cf406122de2a90b4c9ea927c9f68c911484f91bb494662a466ba465fa33d158489f9cb7c8fa2a22b5d0aed6258b6bdb3e286aec051f4f5155d8bb4ada62ecdf28db62ecdb4ad86454fd7dcfc4553d5d9b67dc9c37d0768d7628df6459b61ad873327617c991be6b35c6b98ab71429898b0720f732de8fd0d769586fa0eb996e95aed1650c5dbf466adc3f5215dc1d362fefd49492adc4f95e5fb7d2f1bf076d8a1aecd736c9b7d8b12bcbf2545b982a1aa58650caca86a7e0c9ea3f6d23e58a029ed044daf4aea92a7c5547b5))) (br 204 (k 7 15 0x28ccb11a58884dc4ea1f9274cd0e26cd332d9e424fd496767086baecaf2fccb17e65a8c8f95e5a9a29bcf84aaecfb22c9b32c57b4f9655115b79a66f8b1406ae26e4e386661dc8722c43b6c93a6cd332f3e22c93a6cd332f966b1197e901466729390147e1258ca6ccd278ad74304e15d912225a12c59e6289b36cd380a3f31115b7939b1abaab90190858b3d1547d01848bf32e66c3) (br 190 (k 7 13 0x11f0d330d9e4cd5b5d927629638fc44f93ecaba6690a4f010bb909fb0719a468f22c8e17c912384f940532445521bb414948d8cc542d546578d34d97e21ca926576142cd2d4d17d94d22b11494df6199709) (k 8 15 0x99aae2d4a533d968b19632cfb4588b3b85f43aec7d8a6619b6658ce378d6256ab996c349d16b72fc455097d9a66b97eaf1a6aba4e55c5ddbd27678be378bb34cdb5797e187113f4b79fa3e9b05899ca92fe2a3ec6b2c63e4cd072c5094559e1967dc55760ce5fc54fd9e8d317f574fd3380a8c17c659fc770be875d83b916bb34d9e22c69a1d862ec6b32cdb34c30dbe69a4e8b5b87f5f88abecd31767d8d66db5c21d76298de35986bf578199a6939fc2f0fc5f13d4557693b3c22c635d9a66dabc5dafc9c9155be225b9fb3f47d360bf999d43908988a3283a12cf2c53d212c6a7a58c7cb2943a089e6998d576af0127eaba9e47682476ba35e927dc5547b5))))
(br 204 (br 57 (k 8 17 0xb7a32cf2331f4f469a7b0116e4e4676f85baec6717e33b7ef625e7f37c57b0d73b194d34d6353edf1523a8c88c9a76f58e2b5d222679f27da3237c3edbe97e7caf136d358d6f8a8db2ecd3808cfc1e7b2115d67962576028fa7a11962d94a7a6b014f642fd17b58e3e1be33decaaabb635be2a58caf3456f34e030905fc04cf4547ecf5764f5156d9f72705f85e239063b8d6a35ac5f9fa8cb7cbdada62c1d762e6bb11c533d91622c7b6187b28db645507425f733) (k 8 19 0x6d8a64da8c62b2cb2a3a19aa7d953d5256926759c19394251f456e22ce6ba86bb22d2b1155da4e9b34ccb6791549e76708254ee419aebb142bf2bc45576939a29b136d31ae425574da8caa9ae4498acbcf93d5058d615692729adb470d245d95ec5a562d90645936699979fe5954579be5954353ede424892c4adb1501ab852aecdb34ccb26e4e1d487264e19986faecaf2fc9b266ab9bea318ad332f3e033a84bf314d74190e458eebb15efb24e9b16ed332f966b20e8fa3280aae464f9404b199a4e4051f8496f31ab5d8ca6ccc9e9b7278ad7470875679121c333588cf466b61fb5b62857a4ecf2dcc135cc536cd3809338fcc447cc52c499c86228093334ca7aec51b7caf8a9f609c65a2c6f9de12c3)) (br 57 (br 232 (k 8 15 0x41d014445356553d47b49528cc548cd74386bafd23e455a6455be34edf091198f9255b55d5362a44515b2a7b3f19f53cd75d8f6458bb22c7b618d135df628db73314950d763e5b67dc9c4450154e7290a128a96750d4f575091b6a7bf515b79492728adbd463f480c24bdc85151fb9f27236a2b6f699474f4f93ed19293152935d3f50918b396f8ae9fb0110133e227ed943f6bab3acb1f4f4fb2bb159f851ad62fdbe83aec41d76299ec8b1163db0c629aefb1be51b6e66454892a6a4a86bb26cd33ee4fb5) (br 218 (k 8 19 0x8fa2b3f5ecdf4cd3b1ec8f97e6b86ba8cb70ee5fb7d07358335428face62afc62c1c3d946b596ed7b98b1af6b7a7e3ba8cdf0a36b98ab741d065bd3f35d27a18d795aec2f8b73586fafc471acb741ee62dd0695a2c3f509485155d909454a9c45253f67e22a7ea8c3157707b1a4e9b1258a9254be024ccb14051f45622474b1445fa37e0edb1322ed366790e314d74f86da6d0735d5e2bd4a4bcdf5e9075486da84d15bb4c33d8d51d1f2da679c23dcce222fcd147cc535e2a34d214ce023445d8f6d784b0c51d3383a3e47e124962afb) (k 8 14 0x4648cc54fd1f7331fb27484bd9336d946959f63f2665d9f65184c9991f4cdb67d9253f5075d8a45290e4596e3f49eadcdf41d762dd3337d076d9097d8b4a33153f45d9f66dccc8aa9a7d9fb3f49f3e6b11947cb1385fa3f53549e027d9254bd4d8aa0e40497ad31584d7427b3f4cd3b5ecd63d89ac6483d2499d646bc25762d51613d9fadeb1a8d364fd15485b773109455764252158d154d9b61aebb999f7471335952188a023e5198a9f634612c3))) (br 232 (k 8 17 0x10114d4452fbd8af34edf150d337ebafd2d251ef6566df212026290132cfb84884a339f23ac32335d8ad5c7e8ad67d47c19011f941ca8bf318fda68fb7099f332122cb114f5153ed0961915465093f73e45565aecfc534a95762a80a7b27045a5665c45074259e21261064b3e227da0f655d9625ecfd575092c68e31a611ba67d948999a7a12fae87d0f519426fa6ea3b415b42c5f2c0ad290cf4a916dabaa7391be56a72ba96d47623498a96f1215d9b651d5c8aa42d32f65d9a66dcfc7e9c33313d5dc9e0234cdf4cd4351e3fb5) (br 218 (k 8 17 0x35a2c8313256b15be9f88769b0caf2fcaba862d4cd2bca92b5a69b16e439365f9012c55edb0df5b893c550957986fb0df8aa8e9ea6667b2c68c9b29ea4b3c5667293a4b5b142989af3351e224cd274fc37d7e6da42fd8ca7a1fa92c4521808a095de0a8549242c524b6719692b5e2a243157d8b19bf39263214ce0e4444cd047eac4a0ab2c92033584aec88a0e1f7390e6b633eca0c335d76750e565998fd425129e9113f533267074850980909589114253d404b18f8a9404bf3166b0da5695346a84a7b5d1f16e46bee2aa3) (k 8 18 0x13241aecaf22d8b4ac5d9a29b1365796ed30fd4da8c62b2c315b6959963f15e26c53518834ac9b4257631596291095d883aed363e5b62dda6658a6aab15224b14f469c049fb151fcf9ac19f1947cb1385fa809f62d3415554d474dd8aa0e1bb1547d0184d742ca4496333889f6504e1555fa9292780a6a8fa0e4cd1f2245fac50184ab429b698a921405fa2ecfb848af99d1c5953348622484f92a5198a915486027d8b52b4cd37612c3))))))))))))))
(br 169
(br 64
(br 125 (k 6 14 0x56cb1425150c52c4ca93241dc29342515579b6425ae23d3e3150965ccc8f9578acfc589fa90a128f8b73162adf) (br 101 (k 8 19 0x274b52959522283a645f9524ea32e1152bd20ea78b18875de0e6dad76f2de9ccbcae95b36edf4f9992d2628ccceae15dab1ac934cc5b19e96143d59fc3fdbd339f9194bc9ca6b2152e4e2d4e12749b3449f2b4a92dda70117a49d4b2e73f34e034713949cd348602465fa272995c4e18888712d2f53c9f16c54b4d4b839bec52969fa4e2429cccc99d2c68b7e0e13abd344c92ce92ab493ad612272a38cb3c282b6ccc90b4c5fa6669d2e0f3d) (br 109 (k 7 13 0x2a4d32bcb7334c55f4c91154e622648b120ec93a8629d47f7111f4cc75888af2d5adc4ab26494a4551f324a5ca89cc44c9296e2871194b63e9e91141d8a1928cc7d2b8a8ad316029909cc06424c63e496326f95737d314953984901275332c5097e94b55cbf07f8093aada3ea337e0ebd) (k 8 19 0x51c7d0749c0cd8fa7a8acfd46146d759c8f27caf2fd07998a341eae07097abf2bcd727e66a30a3999feb6939ac04b8f9ac47cd6bf202d751814e0e47a8cb74b1460a31ad8629d2c33c6b6193ed18a73337e3e2f8a31bf1f5ed06ad8484f95053937d46abc5430c4b53d47014457e0cf51afc5f4988fafcdf33d4f2bc8783a2cb18afa59bf2b0a6a191f459091ae15acf2fcb783c043f60f3d119aba23150fd9fade3f6971f56d4693a6c8099e2dc9f222a19ae3e3456d68c45dfc7ea135b1465bc045ba543b2b6439165b97e0e41c96a3e8acad7b11595a3f4b2022fa4e37e9e83a2d1e2b67cc65094551f1419c8af47e1231643074453627293d6c9b4adaed3))))
(br 57
(br 131 (k 7 14 0x67c84648b32de4254b4c699f6af1bea30a0acc9b679ba629926d8c9698519b76f4be434b18a34e021a6a0d2d9f390b328d9e1fca337e3e19ea32dcdb34e030915e4f93a18ab7a3e2d99f4b17b678c3c058a8b13a62bed663ed0618a5fabcd727d265bccf5754733) (br 136 (k 7 16 0x4acb32ed6f35c98c7c6bccc5dade35e662db413f543464a5d563e09f37e8e9faecc55bd151af332867ea668ca4b1fdc96f4cc4ad43a3af28aade99ee796992da5b56f6293f8096753d494e62a8fdc447ca7ccdfa5bd3f69933b6af6a194393d345dade4ae2a99933495194c63ee1) (br 132 (k 7 14 0xb7cbc9cd1c92a8e99aaa34cfd98a32a0c7c999253f52f15ea32dd662f96f61c7f2bd1e47d376716b598b649946405b60a359906df2dd774f1339290151d339c85e926619ac8fb6cd397b5c1a298ccd5e5d9befb0d75da0228cdf4fd2f8f9f743) (k 8 16 0x1366e89164982cf3146d91ea7ccc978bf53d439f8db28d6b2ecd71774f99a4e52d2b0d3b3a9e95bf497adc5997e6ba56c10b35d93695d0c4feaa35d2bb29439ace643011355b4ae99996a6a8cbf4b73124ced325125a5a672f50e031f06b9a7019fa4e4cd3d979339c9339284cdae6dc95438fbe4df0932ccbb9998a8fbeca094f49e9249df2689c2484a7d0549bf8a4cad7b5ccfb59c70ccd6f0e134e831f2323ee833f23269a574f928e1314d35ed012cebdd2527a68a7be52b29e95c04459b695c64b3a9e95c865e51d2f1794cec6c0d9cbfad6b49194967e99a8e479befb4ae7315))))
(br 50
(k 8 18 0x49c7d9633313352d629ccf4fd2664cd47849facf0e2c5141849fa96c7c67a3f192da588aee9ca7d36660fda6cce3f1106ba0e4da3f4b19f57518459b6a3999333f8709f288ad4a332cd1314c32dca9698487168ca9ea1b2e4f012665496e4f9423f849accc34cd4f578cb6f9734654f9384aacca96989b464d307ea9519f7151fa9e8a4c45214f6fa58b124853d4e5f2464fda08f93a86898a7e99b113e4b10d119d894c9627ca35ad4d488a6a75d386295268a644cd649fa96a1a931122275212b10ebad2429291552e929ca36e2101344a94cd643452142533414d72a25e6fa72abc54fd3ec90a029c9fb072929cc451970909484e11c29ac644d64292a13073f59e2430137c549c2fd3ed1f242a0a6a929fa9cae6aec1caea822c4a1929fa9cc257a9d)
(br 43
(br 78 (br 103 (k 5 11 0x599ae4d9970938497a872147c4894270c644ca3e26d1f589c2fd1664d87e6995b07) (k 8 18 0x2bcbb0ba3aa6a5894b5d17e589766b0ba58ab4c3212689093454a5893d295f232c7e976220d668a94f922b11e2901484d12c4f90fd2ec442dd4a58a2256f145a2425899a68d04aec44ea2c423d1fcfc451a424d12c47ec44f919668a94688d12dd4a46521494cdc49621fa5d889f22d20238962489a24cd1f52d434fe237d122909a258afa2bcbb889d468d97720cd4f4fd2ed041fa5da08b4669a2b11a6659a2a52357d1a365e5a64689472a57626491284a92c4d14862a8f9fa2af1547c7ca7b21809590c547d334128497a4af98c92f4652149492a43434fd3947e237104e52580a6480dc4a9284d1ac866a0299484d128682273154951f23f09267077c83a8c7012ecc547e6b951333ed1f8c9be1a32f55ccaa7b398a95b4553347e227e85bb4cb132cd13160ee1)) (k 8 15 0x186a320e4f547875ec8f89683867b2cdb23e83d2d476f115b391195a0e20ecf2c4466cf1551d5c67a2a2fccb33c2321cc335e966710e5ed353f69a3199e19efd464632a5173319e499629ea2a8f8c318c2daf6839f69935ccf999fc659b61b7014f5150d28c8ff1f166cf4d87f67d572f92b25f0743867cac36d43b789f1f619336bb4c9c8c5384d38a91f7e9f621d6317d4f8394745612df2668ca7a2fca3acf2b53cfb8a98aaf034d664d8fd5496a5be2d96a18cf24266b2e9f27))
(br 36
(br 78 (br 103 (k 5 11 0x25ea49369ca4b093851f13238912509c3191328f96270bf4659c26894b4e4cd51e4307) (k 8 19 0x5da3f112c4509634114a46be465cd4464a523622e2846c44fd41ca946509644b1484a5ac88aa7aa527a75a088aa3e62c44b11154f54a3ad052125eada826bb47729914290a12264ad2a4a13462a21341495213f5625f48d1527580859533111a48d3e58a5063e9edc4424fd41e82b8a42549425c44c943414d475809a395122509073f4a14268242541589075251532d09908a32ec1fd3254b2cc30fdcf89ba3986d31a633a4e59976d707f4cb1602bd0ae98aa3a7b39272fd18a9ec860e4851f8893949d2147e3227b2f37d57444cace62ae1)) (k 8 15 0x1a6cf0d328d9e12669d2ccf22e6662c1c58be458beca5a5b1f1be9397a50493ac66641c28d174f35c5ab2d9e5063f0905364e9ca4365629a73154d9986fc24a6cce3f111664855d2a539518a3278619462189f4bb790714b678d6a3ab86191f51d2cce30cd141d4f2fcdb32c5ea8e66485094ccfe4b4b78d11e89f4b1c26896a3f96e6125a90e4c8528eb7afe67ce49ca5aa9698c5952cb50d4f93c042a51951af62ce8fd2d4f3eedec391f4accb338a3ab96753cfb998cb47c7dcccfe51d2f30d2b29a2b4c392a5f1f24aa6a5f4f698d3142c5256e16f9555e5495ccb5d3e4f15))
(br 29
(br 78 (k 8 18 0x2844be729fa4e372992c444a32b4a929ea72bd17b35132509629edc6430125e4bd33496326fbe42fd763fa7efb1f66f9fb1f24e4cc999f7674fe722429cccd4b4fc909a2d349c7f9794959cfb4aeae404a13e4b13464a384b1345bf1526ab29f2a09622668fd0465c046b95ab14c854b5ccd32cd1b8851acd1f35c9b32d9e4855d504a0bf480ae325203395ec248caceada868f833975c51fc618be8d11a2e94a871425b98c75d389cc549cb1492c051fb8939525c31102a5165f926cb20c67acca399aae19eb30d656abaa30bf519973336e961376f4bd4f47ccf699093f5bf07) (k 8 16 0x2f85f62c6767acc4b136bb91f24c6b259ae24d1fb1883b3c35c56aea30c38fa9e8397e4f99e17c67d3d967d8752c47ed34632f4cf51cccb19ae8f8cf999fcab8a5d9dbb41c45c7d2bb196fbbb160dba3acf7f22b6f20e95b3c3f8db37c7d36202cb4acdba7867cad4f47d865fd074bd4f6bb4c9e98a67a3e1963fb3e122b495b84c58ab7c212df1fd960cfc5b2e59b2c679674f458c5b2e964d880b2c9b52da727))
(br 22
(br 78 (k 8 18 0x2845262280aa4315878892a6ba829ab447cac42eb8a5ecdf27a5d27aa5a085d2b6baae68dac9010c471484d10ba46ac7124f5417c86ba94b11d490a4ab48c551e92aea7b7d6249e962c0a42f913d3f4ba1fd4b4159772991498891a809f2404848a2f9595590d35991e65a3f114c89cc4559505a246541509254853d1a290c5563711012a4a1346b2212909a2992868245525485397c91f9ae5423f010d7316032118b192422cc25324851f1af094654227a9ac04a1549093f562bd1a28a93258935849094e5fa28632cf09ece435a8eb9c860e37d2f55d398a949889212f632e1) (k 8 16 0xb32fd6753cfd46507282fb2c624e66a5a5b1f4f449c93cce12484fd53531b2857947214ce7a8f86dccd4788ac44e56529f3388a429ea3e4453d47df283b14459a659a6632e1226ccb7ea3e8cb3c18a9ab0c8fe2c8fa6c4b1268fa8e9633ca361c51dbd57b18db32c5497aa3998db4ccfe22c871d4458fa3a8da3fa64851c4509e451a7a4aa5ae1344a96981d4b7c5b2d431974f93c04368b68f856b14631c4fb2a6663f8b326c95966db3ed5e222979b57b23ea7ccc659fca7c85a6197675cd572cc4d9a71f2674f518e115a68b4cc56f9191977353e4f15))
(br 78 (br 103 (k 6 11 0x9cb8465a4e4dc251f1214c912509c31914126d25555222cd434ca3e2aa92acc9b47d6270bf4244a134612589c252d3933547909a707) (br 112 (k 6 11 0x97c06724ce6a5bcb13157351e4232cbd7ec1c32dbe97aae4ad3d9cc5422c95428f93ed369aa3f19242674fd57672a4a3f11) (br 94 (k 6 13 0x40491284a92c41969ca6602589f3213ecfd13380851c04a99c8c540465d1d7390c1ca0c7c4bca332d3292a722a4cb7ec648aabaa08a1245015c64a24adb12254b2dfa4067309) (k 8 19 0x89244d11d4b1162a09f2a5139889627ca3426e0e8fa3284cd4296023f50742521a09a258901345092c7422ba669fa5d7162221290d04d12c71234c9e975f237490962669a3412bb113a95511942591346b6bad64ace84b1624f946921424d1232909a2a51a290e24b1155574fd2eb8b111a64f4baf9242688dd23f1988a7a4f5217cdf49c8cd4853da08d1c4afa7c9d468d9772991f67ea4284a8256525525391f268943418a884d049fc95213f562139889f68d3e5655058a465215255d49484d0602287418f851a43153f67b712420bec84ad424dd52515495330120292a73712a4a1346b21fa36ca380a652120ed128682273154951f23f0918a8fc1df24055b2ecc547e6b95)))) (br 190 (k 7 15 0x222d32bcdf0aec054133e3222cfb8394d88ccc80a235720e47dfa29b3388d2c4cd6237d9e26669d2c6180a232111fa09413ee9ea595737e8e52d4f53656152a31fd219e88cc7cfb1f74f99c5499ad2b2933acaaa908acaab338c93340692524aca932537e8e454a5947012c6820a95ea83012c56533e6b090992a569808b8c55f2ac9f67ea9290cb4445154659632ee625ecb24d9b34d6ba7a8727) (br 204 (k 7 15 0xfd3ec4cc1d192227ca0ec510799ac45957984a667ea32cf14b67af6cb96750d4fb78a7dbd57b192626cfe424a952caece5214b5a62d645a976762d071b74f9985bb2cb393c046583f9a6cb2decfaceceb987f37e567d8b1b0ed32bcdf2836f2327dcce9e4654f5ce4f150df58d5d52cbd9f7338392f37c659f74f8acf42c70969af634e2a96861b16bda2cdb3ee660b7154b5331a641d36a3a58fd425bf1f) (k 8 17 0x121224b14b515059af44b30c631869933d1618ccf51ccca3861ac63e3091f4487ea8d9e49a674b0cb2dcd62dc862691f4f533454fe17c7147d1247d474f533498995348faf58a47d432d74f4ad9ed314f4acfb8aa3e7e845996cf45612264e188b7c9ea664998aaf1094459633da629ecb8ac9c28cd15e696999a69390119e3e67a62a032119e62ce4258d733839f6202649c2fd8f84864f014cd1f3e4fb8c8991665096a5697aa0b3c67ac42f5a63f893518bd5066693c0437d33a0acb1f848c54051f1015b58a8fe9d7123ee18899733d1907f55d3337caf4c9c267974889c3ad2827c9c3950a19eada34d5aa52723865a8d24aab8c56f93d97af4a7c9e2bb5)))))))))))
(br 78
(br 197
(br 183 (k 8 18 0x9f9972f57543496031925eb5a4afb474a789b32cdb9fc44404b1346829e9f292a227dc1c8eaaa9ea6a5553d4951183d2c29ef927e9da8f19345be5551947e5e504b13e4d19295b27f1f53e231527a7ca6a8ea8688c9c9aa4a8ea3e50525565278c95588bf45ed4349d332aafda095d5563216665d664a4fd2717a9dcce6b091194f5fa29f3351c12b8951aff4b25caf838ac9f63ee335552e5e1b74f41e224f55551e8721) (k 8 19 0x48452d7749d3f2fd252cacdad2aeac68ea4b4f99897a4ea7a8333ad94150d4b5b499c95658fc44284b12b2c4ad6f9345be908197194cd0491284a92c48ca57213465e505554ad1f889193464b1528295a8e9e9116985b53d8a9532f4945fa3ea7c46664454747d2f4d543a594319662c44d39389acbd4390c0499a4a3462a90bec40682aaab29e8d1928aed054f8893d51d5550e430727e27ea5a4f415952117b3515ae2d265e24f41555496f8b4abb35484df839194d64a47ccf88c242fd433168250952ac96280a0e8f89fd0555889c24cd0190a3a42470b3d6947e6a47d1d5053f4664afd))
(br 204
(br 183 (k 8 19 0x7ca8268865c04c570aca67ce4a08bd386727ccd53d20268c942ec9b6798aa1a7a564a7cd5718094f50d2f7cc8492bec4d49792ab8c86025895270bf42ab394960254962689c2496967d9fb1f47447d3d555599c93d52ca0c7e5e345be3464b150bb12e3fa4e5d952cb30cdd346022ed21334d158aca152cb30d25374d19989cd5493d3d25679414963e4cd698ac242db1f32d5b55caed0e72a788eed4a7ab7912eb79a09439094fac95d50e4b11133abac624b415a6b61c341aa9274251d5de8619a909f2b3d052557533a78bad051d5b569595259d92134d093e66b19) (k 8 18 0x2769ac053d13d838d15264a908f98ca3a1c34f6556d5651d49521506233309ac04f94cd3d90a4a8fa3a17956cc559cdda4a3e8ea4292ccd7188d2c3e6329aa3a266a1d2541486229ec9c2aaa4a4b355b51949d8d60d9ebc8a4cbd0744525999892649ac1d2f2ba9ac96028fc24a78d1425194865e29f41475594f5be2128caf4d1928a7d052188c542035749d33a090917b19386aa929795c5415a4e19a9014ce42fd))
(br 211
(br 183 (br 158 (k 5 15 0x125599b65191e4da9e65a43153ed1f4741a53361caf255631fd5590c1c83a3efd) (br 154 (k 6 12 0x1a35b2ef3350d4f16999d2c9999e7cc84709f2a7a7f1f2428fbf51d19719056b2cbb678db9985495acb3460309) (k 8 19 0x12555d0949d2f50d3b2da809c268915909153f468c45014c94358d5bdc8598fd9faceb8d3d632675bbc93355d6727ed1ace90d3d6312f8a9fb5b8c91141d211be88a5f15495f247d014cc93c5499bf613411675ad5d5ee82a595d4855b9d94b97831596ce94259d3d679fd64444df9fa96979194268620270943192d6add64908cf588a166c26835519e6884499f11504e119ad123241e2270907688eeb61a27ea128cd6c520bdd0577b6b0ab8b3aba9675d6775b55c55edb431324694a5e9c355388bb315331c31f4184cc457156499be5ba20e5f8fe97d54599275fa5f5b282baa7e506aaaec7d192bb43809013464b39))) (k 8 18 0x2770949ca0942549f2709a2909214960e8e9671675b29292d3c70c1e2333222b12229d9c219ba4a3aa0c455599a7e9a9f6839fac50b1cbe12179a1c44e13f535939252e6a7c44a7bf4889fa84aaa9aa430799b3c9a8aaaae6dabd4f4be6629ec7a5f33a594f55d3b4cd2f4649aa5e99c95498492f4ec69a3341425359392b5a5334d53b526430128241cfd8e93f50d693f6324cd4baa8fd9ac7c5655d3e67e99a969d96927e384d165d5c4cb12bab7cada96bdcbcaaa9f11a08ada83598e8a5d552b90919424b6ac4dd3464b15068b7d014bd254862a2c6aac860f3d))
(br 218
(br 183 (br 140 (k 6 11 0x19ebf47c7098ab319a9b19e66a8c495015991e4db4c31502889be4bd2142487335114c9c254b2c6299afb) (k 8 19 0xaea6a70ce42c6826892f7c91f9c8d192c54a1a5f2129f1d27265a4292beca0a8e9ea4a21ca9264cf1f665b847db4672504d120339a59574d54b504fb0699ad3ca3cf4a79f74390c1ca0a7290a3e8ebf452cb6d0d5b16da5a86146b6d2d6b5ceb71f9c89cc1d4f4feb2296add9ca1a2a93d753fa094f50e4292c4450eca10753ccb7e96ea1d9d3f5c58523f65a0a2a24f41456baac899d3c6896661c0480d0e6a2b3354e55d92a4309)) (k 8 18 0x4cd2748447d41b28ad97f4953d1f47525506665954193a431124e90bec88a5e5753593a968fa7a2eb594d53d90c04659012865e40471284f92c4dd3464a8e8264a138632bcb13571c2abb6262702a329e8fa4b6915b8ca3f33a0895d651159e42565412a4d1385219ec543e66a9e837d254f88a4a4cd3d4d642504d115262c449ea6721a5c1c11f406dac4adc1f72f5653250c6527a08b2a6680a6511a4a4227eb7625199299d2b5252ec5eccd7915aa4c045059e5ed966b092028f888ad28eb1284a3290a646d98a6ea8437602b1202e1a0a4afd))
(br 225
(br 183 (br 158 (k 5 8 0x1be47e5e504d165a4a90c5480a721c26961c9590c1cfd) (br 154 (k 6 11 0x659a2568cb5fe4aa782edb668c06870910e42480ce5215e865cccb1708bb67c1ca1a9e9f9fb1f474928fa849f319) (k 8 19 0x9fa87113e4bd143889f683a331d24a90915494fb3f507474b1444d1486f21fb01344c1c452122a7ea2290a66d24552548543445077c9154ccfd1fab6c842b62a7ea8c3ee9ea3cfc4c9fabd22a9fc963232ac199f6d29eadc54a19bd3f202bd286adb2afd84d0483a3ea1989484fb465092963860e7da4284be4c1c46da60d3b684bd2b6f95c73a50c67591aeae35bca9415c4d1385212ae226b60a3aed057a70c0519c2921385117e8dd287013ecadc4521466ea2b6bad04a0d8d3f0a34ce3f4b51e2a1c268a32384d114d6c8fb228c9c63a3e51d92ce445451c6569a094347e7290d94b399659c34d973f16765cee9e4e5335054b53e0e59d2f4cd4b5c53b53eb759))) (k 8 18 0x143bcc450722283d642ceadccc50a2299cfc7eced43acc6488a3a53d1f37c8cab2c4cbd118a865a5f15a58df32d4f4ad1f475119f91d465fa23e4ee9eb7171adbf46e94a2657a32d225099b19848ab96a7ed3e4e49d1fa1d04979fa2b74f998fda582fe0268d651d466763f6e2b692bb4a8650e7e1195e96268c54fda0c9456656405478ca86b2c844652553cfd99962141adaf3093f5216798a282caa7709624f946521809213e6ca3f63f35119484ca9c31124b09998aba4b0948490c1d1da392f4653549c4cc244ceeac4c86020bf99acb113ec88c05354758b490f9344e14862a28eb1c860f3d))
(br 183 (br 140 (k 7 16 0x66aec808a12a576bf19a5e98b1f23c679c262a6c2859e70897c0445a768362acc2556650d1f4d91ed3146aca422f4b37093f4bcbf5649cc853318525809524ce227e8cd5552127f59102a1d061217709494df9ab2c548912a5967092f59cbf628a93e59afb) (br 132 (k 7 12 0x2d6ab9072e3555b8bb40555a194393865c1d4f50d6517e6599f557ed0417b1f17b0133eda8a9410fe68d96aa40557aece4ae8f9346732513f4ceaaa1c842bc68b2caab0cbb6792553c65af53b998b741cbb15256b2c4cd96c33460335) (k 8 18 0x384658cb68ce525127a0a3a32d6756cb4ab34f47dc3152a48aa4ab1070b2d672feaaa78acac49932c65b84d1839394bd438ec845763ea7a4a385211a659cce0ef90e13467253d4390a4a3e5394862afb067c1dc244ab28f9224c95258bf42aaa1cd4e19c831591626ba9aa86baaaaa5ce52fa0a4a2aaacd5cad9558fce4aca7aaaa3f2f1a258c962a2b6a199f4cce15eeaaacce4376673d0bd99cd468c949c850672bd9aa4a4ad5c9caf69eaaaaca4a9ad2c52d555d6829ea4ac2a6afd8382f53b9ccd4f906598abd265835c6aa41e9f5990c0416db3aeab2c1c5760e65a5e9facf55167a5ac6b89065d56d556b6aea7f1f0dbc199aa5acf439c85b55dada0ea7a86566ab950bbca9d48fa9ec8aab832aa83a9ecfa0833d9765ace83d54aad3ca0aaaa3d0e4250d1f41c8fa0f918ea4b11))) (br 126 (k 6 15 0xb8af488a7f590cf4c976629425892729e65c252b809014cc99b3e2214b80d9e0f41384a3919999594ed6980c84acc7440ae28ea32a0c942b467ac481286128ea427091248501c497138552b4a3f35) (br 132 (k 7 18 0xcb49cacced474cc83aae1712f53fb6abb1f28f65454cb2af015b9474053393d0415a66a66824692f528a0a657b192ab2130280957e2941404b13e55a4ccb788d245656eaeb12b68bd37633250bd9994f525250c35f8fa49d6c929bf79679892e3252b602312ce957244bacf2f6cb35) (k 8 19 0x70ccd27484698a799f4950555629255563e708b3996566b7490e16f569a4abab1d3d1d1a72547d41998a1a9ecf292a7867d7581a1d6c56e925269ea0cce4e5554390c44496663153393a42fb2ae92a5e1525daba70d2541496224bcb150535938acaab1149535a5a7a1865fadcaca6acb2aa9acbe43012325551990ad21f6a789938567345974156d2b474a09ba65a8e95c8432e3254b1355ab85ec6411e8fa64a18c962c4d04acabaf9119aac84d19784cd05592b29ea3e4ab84b11599eacaaea3aa0be4d16f89fd552129eaad062234c55e82b4c645bac4dd3464b151765a66a9ea4a1c3495062226b012ab3d4ce424d53d293111a69ac945a73a13669a86cf3871288c869707)))))))))
(br 125 (k 5 9 0x752654d24ea6a4a5052d51d4da7c553d1334961290a7a5353d37d258aac4b184b99a5f1f) (br 101 (k 7 15 0x314df27299a4e29424a32bd2b23fa66430110e4da32f913349e029089f678b762c44709a6c4b2e4864eabaf2b695749ee62aea3d052f2af334e632928b8abac2a42b30f9485665b953a31be519a6b5a7e9e26c4b21d4fb3c5416ab1a5c6749d331fcd3809be4654f8a859a2cb525cdf1fd9f09) (br 109 (k 7 13 0x449631f21296a426ed1d3d0c352ca3a1a3e28e0e146bd598af58d6e112b312d4c912ad25422d7a57a66a1112a9698a7abca7ccd7f01133888699c60e8c8971cc7f1fa548a996b4d3380906c51393250926d11b3ae62fcdf8c8699474b37e3f15) (k 8 17 0x6f8ec4f23e6314d8f19e8fa128a9f22c4cf1c315928c131437b3e024aacc63d4693143b38a6d18eebd8df59b0c4659e1fd7e5782bc5415d272a62b3d4cd1f22449da26ec042bd274cd1f80906c511570a0284a329398acf59831533a7c54314b7a5c7cb5af71d23ea7c4509618679cd77296c349c5b9beabad74f2c6bb8e70769a2c37c679cd9fa5aee52e9e2028ad2d5e15f675ed8629eb3a3ec341d2745837e2b4f08ad2e9e52f376763c1cccdb0e971f31eb3d0c83a3f7b2f645915a7dada66b08fa2c2fccf3460241c97929bab3a588625cce33cdd398fe125574c983a228cb3d011a31f45441d43809628aad757518465735ae2aa3578518d6ac90f0120f3d24c80b1438b22928bdd2e031f14b8fa8f15698b9ace4e9b))))))))))))
  · exact (br 138
(br 148
(k 8 18 0x244bf91e51ac4994247c9a264952189315523e63268d86661522a57e68d84c94864e9db2c9097e176ba8ceb7ace6dded4b28ca598d31d6641ac727a692728dfe52d6395a76b72a252c1ac9d2b4e2408a9275a2a319254b6d219b8a09a2a331d69486761a2c52a66695ce416665a64c5909464ccc55f84ba6449946ad166c1927b10c554e6e58e4e316676126e95a679d2a65993b5ed3f5192625b274dec393276a3aa695933b0e244b8bf468bb2fd5ac69275edd49bd35622a7514e5274de120a356936c714993afc992f4cb7c891204bd5849d16e5d93a9931632df0dd2c2aca92a6a3562489322f5f2534bd648a6a8ea9cdd4b1bf3b4ad362675f4af1237c61aa6a5cdcff4ad6e17a6ea9a488bd2354d64cdc649232ba8a3325)
(br 142
(k 8 17 0xb7314a12769398b49565511465fa76132a341d3b2fd6ea88c72fd8b391894f5c96e5a924f794c94b27aa5c9ca6ced2b41e9227aa594699146a58872fc7993a8e83d26c226cc527a5fade722774923e9dce6a2d10f25f8a317e5194b39545a2a91521d53b284a9152b754583312c23c8a341d129c89dac3494e559608c55057d137a08a2b08f2beb448d4c851a669dce49bab30750c845b8c72f546a69334ed2b267373fcd287abe942c530cc7608c136cbf2649d2f5be4cd96f926693828c87509a260ce434546a597693d244e6be5b98a93d05319b937be96352c41cc35dd1c5d8bb338fe45c7d3349dfe2dd8ec9)
(br 160
(br 147 (k 8 15 0x1372c423c672cef652537376664658e06945977330c799ac69da0c5898a5daceae16757b58d1324a5bfcc72ac56cde9ac125ab78b12f69d8dbb1d5d064dd2d58e9a17b4eedea3d5d4d59926b718519cbf2cee6c9b061b47f48526242b355c28926968df83418aea76aaa9a2feaf49376662f699afec62af3358e6edf119528ab465374ca4215a992f6124b54d2dc3f93a9ba64796885f9b76f64b2ca5aa23249d192b12ed66c98db3270615fbd93e9de0d062c4f93252725) (br 153 (k 7 14 0xf932256acaaaa6f5727a56a124e9bb6111f4dd61669bb395344c83e99a7fa6e996084cb04b14097a204bd336423055718ecb7c8cb64a72c52a6336c24fcc965864b2eea2faaed844ce25756f84cb367319) (br 140 (k 5 9 0x16f14a6497ac717b531be92df4556730d14f56d834edbe9cc7d47) (br 98 (k 4 6 0x58c346fa0f3d2f4609f29c9931f18240a732d) (br 91 (br 131 (k 3 6 0x23ea392f4b2ecaf) (br 143 (k 6 11 0x23cff19c8b14d6194dc19062c49d59b1c22e96a7d4c63e4c31e4a31e737b18ebb18e31ea69b8b14e53adf) (k 6 19 0x18368cbf3feaea3196a6a7296e4c5b29c9d19c30d8e7f0b398aa6a8a7296a9a92a2c61a129758c90a7296a4aa8b7c54d9230d5317763909093254998cdca7abe7f93a53d2d47))) (k 7 16 0x1372c52152d2d1be56a731f029aff649f3259f907183259d8cd3767237cc1273259b8a9ad6b1cdd0752d4f1be9c9833b9089ca9a3fb1c63d2e3f5f04e6f69b8f8484fedf41d394951f9de244ddf21f2df324c1193071bb398f84dc3890a5d6d5756e937a697a9eb252156539929393e65b51))))))
(br 124 (br 166 (k 7 14 0xb18c79fc7c2858eb4ce4ab2a33b1461372561aa737061cdd6e56d794eea32d2763065a4f52d31d6123cab59b26398ab498ff5bd61b1c9c565633f84cb04a12c58a42449adf6193ccc6f95ebbaceafa9ed3b329baa72b) (k 8 16 0x46c953958cb1cdd4b53c9fa7ab191a5498b332672714b58d339ca4b1f24a968a8d5cb3ad3395acabad29fa969cc9418f5f314fa58c6b4ff37219ba32177574946097a5db7d4b9585baaa9ba5a95a9e5467edf27aa5a5a9fc963e2c67f464a915a65b1667532662932724e9fcf52d4ad374cdbe0c759c9d334aeae14260d8457d6260d242e91ad6944306c27512d4fe3e5ce4e9bdc499986bd2664a47d374ce7218a5eccd3f65d1cb2a9e31cb32f459a32c114a274ad6da8ebf6f8b5b1cab4dd962d2a4d7c8d312b8a4296a93274664a5c4813052125aa9a57519ccec4844b51a4da32a5c9676495390c7608c24094228481b0c649c8c165aa460a72c5998bfaeea3a9f535f65759)) (br 127 (k 7 16 0x2a2469659396e54ac431cc32349b2dd62305535927e9da4e9ba664ed270a354e96c3ade1c4859f95e99c1c5eb04b8951acc9662c91474ed6d4f46ecc5890ddb8a771f4cca5976a3a6698d959227e99b26b24ce9b3914d324c193a72326a232662d1276224c127e9da6539b88d123455692b4ac6ca2f4c14ec4cc95314e4839326097a62cceb321) (br 166 (k 6 17 0x1693249998e64a6e8690d346760c764a6f4760d2561564649833904c95b0d23cc71ce4eb1a7eb99868fa6e9ca664dd25166b1a6f274ce7709) (br 169 (k 7 12 0x13121260a62b126695d6483a7292afa41f06b89334cb244ce12608b7546626293347e32bd2de8f862adaafd5c6255262c1e6624a7f9f8b72b4acc94cb4e58e4c456563515249126462b05392a2acc2458b45bf3b) (k 8 16 0x2128ca72bf36d4b132569824c5be838ad9ccec575699290922549625272a66214942662df5844ecb798c1eca51d8226edf1334ddbf475844cecb07688df30525909095a484dc525584c1486fab11332ae92dbd562c58e2a5099b83996661a6709304b899b19a393b5756524b192125496265d44c1486fabd2aeb5a72a5a0e4ce6e28d279d89ccec9e97ac126e99a76bec958e2333b4dd2b232cb05bcee63070a352e769fa6e95ce61ac9262968a957cc5464c72da6e963612337d99864b1d0d958a34ccb8a92aeacf6f27284e648ca137d112849922b4c1544b75898ac7306132c942672545960a364cc50983c367759))))))))
(br 134
(br 148 (br 159 (k 8 16 0xff2fc68a82908d14ed47390c349c4b96ab3628b36888ca5caf6b82a54e5c97359b24bf276d135d46166d12fc2492293966c542cbc84a865c859b14b52e65e5fa724e5ae63ab4549725893aa39262a4b12bc9f16249ac6a712e57acd8a5f89b27c49a9cbf2cd2714e589125c97e59a8d922fdae5058efd0b4a42e110259b44a962946146d12656a27c8728d7221d215d97e63b7c29cbe50cf6465434b9be51857d4952d5b59551b9951a1b26932caa3a74bb938a92a65192ea728eb2a76761ee6ecb) (br 149 (k 5 10 0x25eb3abf4b2bcc737c2ee97630d1a68d1606d33909725eb35c9434bda258aef21) (k 8 17 0xc9205465694b5a5fa31cdb6f8fdbba24426dea5a723dd3437e13310bb344cba19fa58d431fa9c9be890db52efeaf9be7bad84b8df2b5123dd0c4495ac48f641e0c4a97e5d96363a682ee86b73f4b9a86a5976cb37e6227c5fa42df1316f8bb6595b4d196639b664bf4a8a433959c9c44a9a9882c4bfa1966b74e443a426db7e4eff1735864e29f26c19466faa60bf615cd4f14f93a586d2ccfd424848c557e723148911339426f614697cf86ba5c8b7ed2c344b99ca126d996df0b53f4b159851cb12faccd7d18c935f0616a7eacc689727099265deee6318b341889a1c9eb650c326f65a9fb271fa93c2468b0339a695f67c535225a9733f91327186fd98cbc599962de97d0d730cba4aaa31eb6a3ace4e31ccb2cc5699697b18b1a5f5b518a751e963f543bb87ed2e633b))) (br 98 (k 8 14 0x28a9db8470da45367f41324fd4e42dce12c692a89a228f4d9cc9c13257952535c258d24d14e64f2f048a668251d414ecada7b2f70a732d0fd97a562b6565475be7eb2cbdc2054a735b9797f272eca397f3f6492b2b6575475be7eb2cbe831909922592509525caa22b72f2fe3268852cc7adb44a12a5514f45da4e57b25199cc74c4ae29d82ada54b57285625193f682505494ee3a276e147437cbb4cd049398e5bac46fa6f7723a2bd8997c1ca4899286b33f23b69b2907287694fe7b21) (k 7 17 0xa0b44a91a261b85090bf30c8996a3a90a1212f5accb61926a99673f37e8e48519476a2a70b7159639725fbf50720eff9094138441e769fd65531c2ff9693b3f64e49d074ae5e4ed2f2a327ad8a59073f67e63cb4598b35b90a4c95a324e17ec9e8eb104c5922fc6b1e4a8d2cb170c9d374ad19a3ab251cb356d3fa992b49cdf7f8598e6b1a867fc9e9a286c954519233274863abb)))
(br 131
(br 142 (k 7 15 0x5cac27fa6ebb4c51f3445c952c505b9b665cdc6faaf47538b55a4df2bca1967572879910e57a5eb92ad37628ab1aeff1724ed0c51a7b375d8c3ced7b51c28ec34b58c5caec4d8a3b1dbc649b668bfe3f390c9504c14c5763263e3058afd02c2b93e58b43a8845d2d4397a6e50c51cde7b21) (br 144 (br 151 (k 7 12 0x544c1966a1a5c62a9c5996f24ca0ab3432cea2af06321ce1a5a8cac8599d48757ce1316a33f13567c522fcd6384f9408a322c4d59a42aacbf2cd624e4bf2e4b32d4d132d2619735544fd3854e05ea732c598aab962ccc5999a29cb72cd1619a4b20cbf2ce6616e7ed2c669ba68dbd471f) (br 127 (k 7 13 0xaf25cdf1530e36562cfc4fea2bb19a6897662cdc6f9359fa6f3d2a2344751fc8929c9d708b6a5b596285894e4eb84c52b351b28b1294bd37cc524af92e4e13466a4d44c9576d4b45fcf683330b39992eaf9464d5771f) (k 8 16 0x2869fa6eb1204c54241bb6f2deaba1a6f3d26e9ecd45ae969fa9eaaa8a4fd8b5ae6ab1c7c5d9262a8cb7e8fe17a9d13b372e5c2426a22e5376294f296a8ad37d2a2b4ae45dd729cd866b330bd2f33d7096e4f58a2ad377eaa217799ad75753d4b47d379ad949ea6a4d54f52d2ba8a3f5f0fd2fa9bd0c96b1666a282f6c333515379a935a8d64102c4db435dd470aeb559993352c4998adf9e89b52d3f1c262cce3e5442e5b919ba7384bd4093963d3f53cd65854fc4cccbca1270cf45a4b96fc7e6b531379e98a5bd3f27e9ba9c9fb16a62e49d29695a62b18bf9fd4e3e1625a9725e93ae123543282c2aaac59993d47d335449f9bea894f58c6fcfe3e274c55466753b28c528d1f2eebe0e1a19673d4dc9bd445c98a659c33329e4fd33a99c2afc7e6a18a3166a70ccc6698262d46b2f9))) (br 132 (k 7 12 0x19b53a8ccc5dcdc37ea6598cd374c999d1c2cd53a389d9ba66f927a99cec9ea6698abe9c81bea7b0a049d2e45e9a3459d8b192659b07615f54554e8e324dd57cb7a0c7c26f5158a7a585519989d90ea354c734cc975be3f2f) (br 143 (k 7 14 0x13f37d339aa9a4c94a60ce45bcff9c9399a8ff5db2414699afcb32de6ad125e9c9725e99237cbd3264a1933325c2e57e58a7adf9ab8470a66af96e5cd6119a9ed4c5d9c26e9be192a72ed9b339a84e99a9eac76123ca5a664cccd304935dbfe722c699b34bb3065af914b4fd634cc835fec21cd333f6a63468a5d899b24db345ff31) (k 8 19 0x284c149966df1fc59a5c1795655153b24bd1924c95a49b2ca497a8935dc2089aca76978bdb0b8551608ca957354ed59264659aee1306721965e912e1304fd988e17cccc6083c9124cb85391825fa6a4d96e6d9ba5ebe4385353f49b578fe4fcb351b254f3d17a5c9922f6624c4e15241fea659d1d5b4f67e96866cd41e4ff5f9829b972e11c27ecc4f999ac499ab29aa967e89fb26822b2c9505353067229b33989354f5474acab4cdf2bb13d4cdf29d)))))
(br 127
(br 159 (k 0 0 0x0) (br 144 (k 6 9 0x295a2989f2df14f5055799b044d66693ce4998f994a632f0e1344cd4f6724a9514cc63a6753928c1146f91665f947334c65f1f) (k 8 18 0xadca53d55c52e7aa3cdd432f6958a323c9937cd1146c14bcfe346da4a5313456d468bf37c991464a97ec12b69ecbd5235cd1027daea3608c15789f28d726d97e93276863466a25ec14a4df62ccc6f932272a08b394b44bf36d2631c4cb453a2965fadcdf0bf7ca92a0b058a2dcc12fd77271765052f998992a6521be5bca58b2d12d7c9c252d674f4cd2fd6e5192b4dc99d04a6cc5450c538531a6cb5823048f264a32b6d613a40912f9284b9384689869923c5f8fe66b04668d65fadc2a2f92e4153515c5417ca52c9388bf324cd50863be5024ccc7988992a4c9334c760a8e721477b27a56e8ab3a76a9dbd2d0bb36d6656cdb60ccd419272715b54c8d5ed357c8b1a8a72305c3339285ba4cc322c1f2b72a672a8a8294a62a2a8c30f515045b1cd4e5994151cce5f1f)))
(br 132
(br 143
(k 8 15 0x24298af4a55c49eb24dd0a79d87360cb30fd539133b277535e962df0b751d535e8b13353254cb330d3b64c94b79454dc334ff3b64ce46391eb093fa2a6e27b5114e449629ebf49ea6f279dd3463976938dd515754f54d266725685db24c336cc70a3a8cfe4a2c43d8a7368c359b24a8a7a98a42dd7e8c724c58b44db30659afdbf2914d5b939518c73355a29699d7d6d2dc31e9aa3c9e4a24c639729bd349ea9a92a6e98d4c2cd7e639b7290dba8a4f3b6fbe4619514654630cdd5694b18ea5a4f4d5b92717eb30bf59e4d8320c3fa325f876a31625996e5da4c5b8fe4d927536fd042cd161264bb3449966bf345be0bc836dd5b21d9f0bf616a2af95230d6e7ed2c2269ec58e77b51853b34c92ccbf346672f)
(br 140
(k 6 13 0x97cfc8b37c52a82a3a6a19a6b9cc5f99a6ba6aaf0f698966a353851b24cb35ccd3a8a0cfca0e1569295313f8d7334c7448528a52b4bda0a6acb334d74eccc99a6abb)
(br 144 (k 7 16 0x2f5412aaa1cd4f91537ca824c65ea1a7e939754d67628d3b265411672f3f6664fd2f3f533b2ac4a0a6aa9afa1faaaa87353e54199a4c9fa763f492cd666a70993f541999419baec4edf21fb3b4feca4cd434fc4cd8f271fb379a8a52cccd37481286f934259ac6833d0aaa8abaa764ba7aa32148f266864ecb35b93b5dd69615434f45a59737112dd7e8b327a3f94eb0cec68cddbe4de5f29) (br 147 (br 93 (k 6 11 0x31c4ca92fd32e7a99d0424ac7a18598faa1b1cdd2f5be2ad6f471922d6962f5419e97e2dc652f4d7325632913d52ec64192659a6735) (k 8 18 0x14132547192f90abc5cd44dcb3a0a929d97a7ca4a2f497b22f90dd294bd4c966ae8997cd067a1f3339a85e9f33d1a29bae335ad94124b33a88bd4d44c9fb4134533a3a742053356eca36cbfaaa6a9e9a20b37e9325bb244c8e64bb2cdf35c9eb45264bd3d344659b66f9a26ba4cae2ab47204972b4535925c95a93309551cc834cc5a97268a4cd616ec935cd12e4b2a7a9aa74ea5553d3452f2fc61d41556863e6664fee6933f85c696ddb3ec8aea4aa5e9eb2cdd17a5ab5c37db69eb1cd144ca450d733f8d64997d4dc9bcf7064d53bbc93b2149dc94992b49fbf6de2dcdf264fdb28c74dc56d46b614a4796655dbca1966b9166a1b1c498c75995bb1df68e29a469664eadc85264ad09ba18e659926df0b3638bf2f5b664bf652263252644d58e979aead3f666b1)) (br 151 (k 8 19 0x6fd4cb91936f4dca58fe9f8bf6fd1cab8b1519be9f93b3d162a4b2253545a88469f35f27551b0ccc49aa659859b06a9a87512629ea87450ada8a861f2932c56e54d2d5e2fcd122cfe50c5356a30cb97ea8a7cd2d2e2ea92a62a6e8cada62a6b6c8b2ccafe64e19facfe3c6e9677b162f951851cf4915142a54616561581496b698b0d3b3029cdcc53926add4cff5f14b92ab7512a2506caac965c284ba97515f64a98a7afd1a2659c52b7af2f58624ca36bd0e7e2829c8ada6acb5b1a2a0dcd672eb610d7468fe7ec943455e4fdaea7d0e66162d1286db166bf09d548fea1b2dbf29) (br 153 (k 7 13 0x52c852a4bb18e6eab43faea36cc91fe8613aaad857554a6acb0b33473a146ac9b755595baa6ce42867352d392eea22ce7b172dd2cec2a0962fd2be4e66a7e8a1be4892cd6227f352456d3f7225654d4ed4713f2ce525eab2a3bf56db08abd4ca69ba59ace9fca44797ea1a7f47a8c9457df29d9fa28c852b45697acb2a4659bafd94cc4a5) (br 152 (k 5 9 0x1beb798ea58dfa3a9e9fca42c492ac2aaa9a7ed2c64a8ec7dd65337) (br 155 (k 7 19 0x26a9d93b3d51c44a8ebb1a226aaa9a2a34f49540adea389f91ea35bcaf37d4e4fcdf2b8c7308a337c619724c96a5e922893589ea24ea56cac9613467b3f22d6f2bcc71a2df3f8b1a7e9aa8c619a34b254a09a33d4e84a9525cb7428ea2895d82b495639ae68a246fbe56329) (k 6 12 0x30d431beb7a973d27b611965bb2650d252dd621b665d0c7354c6d97eb36f85fabf632bf772ef872c79317eafb1c9cd3d4653d25a58b3ab2fd4e45f962a5c94cfafa5f94b92aa36126a9cd3e7f29)))))))))
(br 104
(k 0 0 0x0)
(br 88
(k 0 0 0x0)
(br 140
(br 143
(k 8 19 0x18ebf59ccd48458d332cd7e3147f24db65193566a4214693a437320d8358efe4fc4d5414766651706476e761d3983484cd26ac1ac6a8a8e94e448edb4b1b06aea8f7fce8bfd0571283653849dbe42a4812e490be4e1b0cd4bfa5b1d14729c98cd26259983452b68eaca7ca769aacf334b521c4b7c9d94a70a3a3065bae29d8c14cd048d3846dca460c75bf752421662ed46b96f85cb7ca33991e26b3f4eaa76b066a64a5a083ed04cd649c258cc72cc97224a55a53f9a8639bea317263afcdb8e8c336d4559ccda3ce42f58e62992ba92a28c952fd3194862ccd392a33b8e8a9b0649986bfa3bf4276f9224a53054e56c9d5f88f2756617e59982b9275be949332a2a9cec4b62edf2f)
(br 93
(br 147 (k 5 8 0xc11c2649f23e63a94afc7ec842653f54531a0992156c12ddf2cd) (k 8 19 0x1515051d4d47ed1d290c7aca5228b4118e2fec31d19298a567cca6be57e6a4d47ed3ea628ccd4844ae3aa9a6a94d3f4e515534a494b257d2726f29535cf85869ea8a8b592c3411673554f2e53c6f3f539182add0f1e4a535c39534a43355e2973eb19af5fb78a326a51c949ace4fd156259269ab7c7c94ac2982adb0743b386faacc754d6557c9d1564e99263d04324a55c98e55c7437df2adcd6ae50c6096698afca79ae6b19263a544ad9ccda3ccc948a0a8e7c866d4c9365d84a9a8ec11835716d9aa52a3c949ad0e673f))
(br 98
(br 151 (k 8 17 0x5f8ce57cccdf49cbd8adc9b4217291186b62a4ab12270ca516172419973351ca7122429fb6f684e62a448ae5be504df2b55eb30ab4a5a1418761bd355c99619d572bc59972df1565ce3450a1535ada24908daa8a8e9489ad5c499672737c5ca52fd2c339ada5cb0865ae6665868e2f561a8857ae6de28e992f571234e14d53a0be449fcafa98ad282fd384246c2b8a9270cb6533f1722e5324756ea08b97092755c8e9c29cccd56244b7266a6c115eab8506ea8ea64ad3046714e4d47b559267f182af9992e525415764e4cd754d642f9) (k 8 17 0x16f1fc5989f2b5f260b1c484bf598b3304e630686df19a9c8fdb3aae19b51204a1385214495936d212fd6619a99242e1475820cda78feb7abeabb2c6395b437cccc9c93531cdfadaa21b6fd31cad5d5672fcdf9486698e4a466d04e12cdbf611756fa64ad0e1b0b0460d5c27682a38db564bf94bf4386534399cfc2cd6350d33ad8c1a482249794abe9da8f5b1524bacc18f4eec32d5d54554652a0a8f3f3e5b6595331fa9faa3413e6423e48d66c9c6fa865b8fd2dcdf4e5b61be875fece3e535669333e6432b))
(br 148
(br 78 (k 5 9 0xa91664ba7f2f28c7c966bf25e5f946d727e57b0c5197e28cbf49df2c7) (br 83 (k 6 10 0x5f9926b9973354c99d1c4ba664cc59a8c7325d962cc5dc9e0db2dbf3f11e6f96f2b0fd2e4ad2f45e9932554e7e326a9cfcdf9696f37c87193a51b6672f) (k 8 19 0x68c8531eb6a3a6b3f17a2bd9238572638e15447a1fac92ac992b50a24531384bd265be11acb35d53331966198f2d03ea3a4d92ac72f499324cb6d9fa35cc997c9c17254cfd2d978af2e4ad15abf35e661b69797ecb3843856617efd5d67e98b24d7938a92fc59b84992ddbe93172102b935cc34492232cd730dc24c93316f276493349d7a570db384c324d727c93211a4ab2cc32fd5211657acd3f15e896498463a4e6b95e5f96e618812ac9fb6c9330d724fd272fcb735cc37085bb2cc34c839ccd275e93f0f698ccd45649ac36c792552f658b32a4b7649865f9c24b46d5c92f5e9d4638cb30c559b661a257232cd730dc215a46b2cd74c893912cb30cbf548894c5927f)))
(br 153 (br 78 (k 6 11 0x14a9092f70852a7f2f28d3254b2c29572569f2c71965fb5c46912c4932286822f4d731c932ac9928cad50df2cd) (br 99 (k 0 0 0x0) (br 68 (k 5 8 0x4d65e9ca9c2146f4d54e8f065982a7a9a0490982708c9384c153ae428c7f658a76097aab) (br 63 (k 6 10 0x32cdf334c92fc8718252a627c93f2719270abc5f996d71253f5926f95a5b53920c47b24abb858237cc6aa32f11f5749539669ae23c60952730e62328d96a7) (br 58 (k 7 16 0x6bcbc5f92a43b2c8f0c6b683e5b426119664d4e69c906df1be4f0df5caa65b19a3d9666dabc2ae36b04fd32d02a295647a2c1b4b330572478db1bd35a2a8c4bc9528cab32ce160966040d84ab8e94ac13857e20451a3d9232535668cb1f29ca6acd3257293) (br 53 (k 6 12 0x1426699251ca160de42ad825097e64973651c2c19843e5312851d235575125e4f91e1f25f91acd32cbd09924eda41a72c16f86dcbc3f28a7b23d5757852cbd575148f458b92bcd71cd4523d46a7) (k 8 16 0x13551d4f451c29a9f23385eb7c8b53aac6097a8117e1cd925c837cafab943611537715e6f14b35538bf324b90a1b0a8aa9972558e6a72185ea0457d4cab126b91cd944d4f919ca755a8a2f5021aeaf272a322cdf15e4bce655eba305bea7b295c325725951d3e6c211e732bea658525a298357c305f2ab498cb196cd122df21464ce48e9f23e50e55a4caf510511b6be438b92fcc155851b04a5324b9708bd32437eaec114a4f92249946b908755ec28f2ac6951e304f9559736f0f94c50e36d145f854b2cc123ce657d4d4e4d0af1ccdfaf8c615547204ad4cb062e5c23f4cb1ec43a3c1f90e70abc60906df0c140a8a47a2d4e61))))))) (k 5 9 0x18639ae659cfc54d865856f4bcbd2b22c1ce76c196697926df))))))
(k 8 17 0x25d3737c564a9609376482cd9265ce52109370b05724e53144ccc386669d2be57a8e32460a42b92ac9d99921938c74dd4795aecb4912599825492f285392d2bb8e73725f511833390937504b364b14599472dc815e8c516a910ba5137cbf16ec730c4b9666197ee12b25b922bd0c331eb6815c8c54c8539eca88a731eb6895a493a5697986b36489992f584af5dd3b4bd6c70a2461acd69548449265da5699aa663292a2449024c844b24c550952304df0bb4ae96c370843a5e5fb142cd46338fe5da4ec931e5226ee131e631f)))))))))
  · exact (br 127
(br 105
(br 157
(k 8 15 0x2dca32cea7ce44da9edf033b6d213344ea8e724e56e28ccd19b3957480c9c4c547331c2c2a632192889274c5979014d5511b6ba99b39a1890ce4912652925290ae451a7ac97ec7c649a25593a2cc6499a5597b254c821d6655a653735e5e1666b90c59ccd1f15d0119a9d1fd461dc31d2a830ee80906d125254b5c25d5d3a93ab35b82dd412f69b01568314d1c690a384d137acc6895a62a6dbf1513a2ae2a324e12e5fa3249d2a4b3284b52e56e1732931515569a30d)
(br 161
(k 8 18 0x13352541266d14c45049f92e935c97a26cd7274b35493d688b92f4d7344ff293246b9865a98e264e12a4c91acd13346899a75192689fe522d52512517d6656d07335453a3368f112626f92926541285317e82cd6a49d3261a7e23cb399b6c99a622ed6567266ad9f2988d75567ea5cbc266525064ecd88b1494a6a36d4b999334fcdb92a4f010c909d5c99a54b7c97b445991eb553d4127e7f0d15053647a4e5249cdf2b5453f52d62c34315474be229e8989fa96b163b070a99866b66b06978a34bcf69e803783bda8d3d4d825a249741c506d2c9a0ead84f7b06b12cefa316e4069ac9b0b8f15f6fd373d89618a80a6f4d56f1e4f16956cd62f8a34db1e964cd271012a65aa5a6693d3453cb7a9699d6d855de724a64e891b727ade445394b54193acc2d54b5ee72a2c1c2b4999ca95b71f)
(br 153 (br 131 (k 7 15 0x1a25c9265d993592725a9c264cf455a8ccd0775ed5322e965ec5cd2c939c99a17aa11c4892b299404b95dc849098b2f10190cb46290228d7aa09494c592284c5594a55064268845956b33249370c54a59595854966946344b5324284c921d76cd9289d24cc5978b324c5094a4e966bb314b59094b28e63111726294b22d465985e99cbd9fd771f) (br 143 (k 6 11 0xa34852f33429b01569219288f28c92aa6b38894d97b6c146bdade3dc94fd45e2c5367228e227ea5f4b0994448894db630cc7a599a24cc7384b397d6c41a422b525444f6bb) (k 8 17 0x9d4545195a7e9152ee4b3726e569fb8b08b2ee6e8312f4952747dcc7ea2a56d6c495415da62628a14c41573d6fa7298a4a51b84d11be4794656e2e2a56cbb0d14e98a5dc769eb3132569fa929a270b5c24b374e52f8a85dcdd0614f4be2a8fb9852525b9b1715599156bc841f29aa62df47a720d629cde2a11fa3cb915c593741ae6ad84c9be5694647c5566455af0124a80a621a3478ec1fd1e11e2c80976531865299211eab21caf629766b18a33576d7192619161c3215da0e6e2ec2acc3628ea3f93a8f09f55976d7b985b2acc337c30cbb6690e830ce66a5ed7ad85acab36cbba48939be4f98faf17c8f928db28e637314690e2c0be239ec9f18c776d95f69d2743aae21cd72bd4197d6d6711))) (br 165 (br 131 (k 7 14 0x97a6296e0c97b0698a5a932429ca6a98a5abb5e56f2429689b973215d93a4dd6d88d1d5b05c92b474de4286a625065b3d05cd064264a9a7ea3a1264e976b553c5c9c264d04d19c8b553d415767a48471256624e5314865b1f27216aa7af5359091f96a230129e688d1cfa8247d37476d226e4aa84e117a57c045ba8e62b4642ae856d3d5d5054715) (k 8 15 0x2528aa02629ac4390c559be5bd6c55d1c116675d85a8a1459a2674992f4b8bb5b89914701282a7a8461a24950c3a6ab6b90952e56ed1358a99161d99cc331cb7176378e6459ac8e0bebb1d461946891fa95344c5298b934480972ad1266192e54947112b698bf456cf62562a9893ab73bc7c18d7b218c537cc3574d64451d15eaec568e14c630ec775ec13d866b2028b11161b6e3e4550d1864996ecfc7ece454979b71f4de9e8f11d7e82d61a80ca5356f8619a3294844e976b5c446fa22aec04369119094668abb159b84fc8b36e228ea2b5b111ada2a995348f22aad9385c9c2ad08927672a318668a82aec442556f263875a986aebf63e9b1155b94616f3928e3e4565e47d152855a47d3f285fad7)) (br 169 (br 143 (k 7 19 0xb3485154b496e8dbb2427ea0e6be2d9b07e4a946484a33398e9b19a979fb5b0cd484ce5baec243152954f51d354b5453f52f41cce22b2551d3541d2f4b5453f98f7b242adb364d9214bd116d89b2cd762b615a5bcde2b2534595506f79f2629ea6a9792f969117edbc45507c5977631215b91f27) (k 7 16 0x3597737272d70df9bd1cb32b6a792518a5eb7cad2dca317c6b28e218d626cfe8f9bc54ad9ae2a2acc941f62b219b9213368f1124288a5b0d06dcfd2180a729a890c066e98a1a8889b99b216293f5253d4e49fcc451d166dab7378ac1c28eb7dad5b15adb8a89bb6d5b62cbc9096e9792f336b647859622c5485012431523e6f27)) (k 7 17 0x454372bc8ab7d635ac16ac520cbb88a4a8ea2b2711193a4a8ed5d47094a2a80a6e228ecfd4f1254a45a98aa89524ea532788a3a8aa8ea7acc455672f0c94064a1772588a1a8a91597c1c8893292a0e0bb5a99c9f5142159250a025c9fcc79caa218b012a62a16a63ce485272994964f1f))))))
(br 109
(br 142
(k 8 18 0xfd37ce275144691714a6c2a4ab2b90a325b395cd448a9ba29cc55ca04a692594d046f90a519fa24e2d67351205728916a5e94637ca35ca442ed4383a5e47946a11697ea5e479bf3114699a56266df2cd0724e97cad732106b93653b0cc72ed4614ac32fd1e274934544853195a96bb31dbe296adaecbf8390762be45d8b529c71629220f64faecc70715a95653b1542146a71bec50a35daccaf16629a7b19c7162ad4147334ad765a966d71664cee6a5a86bf1466f88f94481b888da6b0d522fca7285156ec4488925479fa838b6aa29faf693c44a0a729ba92fd41c93c969a0a78891e7eccc1ee2256dfa8391eb320d0e29699bf525948fd41d7a2731f4fd154a454aa3333f45396641aec7f518938d71f0bd4bb1686c9)
(br 134
(k 7 15 0x4bd2b50eb2bca92b1159525634114a3f515aca65390b3ad8a0a4efd546628aca54d0991d481296721bf299392f41e42b9093ce5434c84d8ff3950d464bc63a529ccad277e94b55cbb83b247ea4e4acadc9d216293950d27a89312732b50c7ecbd211665faf2c39bf27948bb1672731e3f11)
(br 131 (k 7 14 0x13f4e44fd766293980cad310c52f5be9ba5e459462ec5d96a5f972930634b8e645d8c29cd724ccd458e7530bb35e02a3a58a08a7b1aec5aa829761c39aa74b0bb59906a9b7e572119a5f9929789354ca0a8c8ba5862aa254cc498b2676adc5426abb2fcbd809015b62a9e8649ae4459b3f1cc8b37ea626cfd54ed65ccd724d53ad93d40457d519faee5725143324b9334d7518b98a751d2ca5af75b4ad771f) (br 138 (br 165 (k 6 12 0x9bc0559505292da6298b56ea293cbc97936a4a629497315f5b99a4e9face18a93dad339bc441a4a98f9aeb3a6e266abaa55fad8993e4c929830d46399271f4fd374d93756ea339) (k 8 16 0x1af3f27f474dd1f49c48a4e97a3eb32b6177579b937939372ce7e2ee3f530dfa99372cd6735e7e2af5b4de4e8fe0c28e6e8f8c9a5e6fb069326ec325e8faceb77b0832be6e2af37a9a8e3147f28ca997a3f7323e31d86b991f5993f4dc9b9672724eb7a5f1fa9dac3166e5997e9f86fcbd37ad9372fe4f632824fcc749e5e23ea3504999c8bb2b4a34fc9b31d2792858a4eb326c56d3762c05bf3b11128cdf538ee479ae5b47723c56a5e47afcd72aa5f9ae98cdca6c7ca69be326db970bb324bd59a624788f5f94d8f9af892e68f8dfad8b1326db7b468a49499ba628fc444c499ad9668fce52f5489bab63f94d8fa631131c2a4894c57697ab42c56647a6edf6293724a97afc5062292c7e4f33)) (br 143 (br 147 (k 6 11 0x48459a64929ec4ca53430b16299a1ecb12158e1ed7e4cd76256bb54d4359c445fa5614c63e9c63e4d6b9990624f0631c88daea621d6626c932ce86ad) (k 8 16 0x9b544888a6978f64c866987111f32f4951e4845ecd447d44adaa51622c9333ccc4783dc443dc952f539266b93e7f053a6da39c8c9d44a99786d334dd8887c9bb39516863744da9cd72185696a5ca9cd73d87c94b4311650d860da50d0f268f14a5a97a53139255114bf4619a5ac45254bee62c4b52f4a6a702bd0d736196ad71aeb399a8c5485097259ccd6b5ed4b51899a6b31505295141a5f2289325e9334ed2b9a8a29470146ce55a4ac57d6d2eeafcd69a4c55fa98a3a7ccc32b9f99adf510af9ec3da646769ca3998b3bdaa745484549422a4a1629315387b3e5a75fd2e221312cca3a9a7290abb5f5ec99d4428c7b99a73351354e4f999a778792aec908b52ec5f9ba5aa84b18889a98a97a87332864dd2ca193646ce458d155a4d49b20d46c7)) (br 136 (br 153 (k 8 16 0x30c15f7749c8e559435dd87cb8af30e6ea78c7324c33b8bb2fcaca78fa15297b24b55095f3f4c398836b7c434bc5b1be979fd8aa715e58992628994a462d344cefc9bd5d868f07ecc5210a768d1b250dfafa7f2b1beabd3c6f8a6d3ad6abc9d764c52b53c4c5be93d6d436288f37ca1abd86b31522d6ab946a95d9ba58858aed6611250962bb5a8b10bebb66897926479867319c33ad6abaed8ad71faae8be0c7b9abb311768092662d6d433d87b2bea4a9e7316d2750caf59845ac491325babf) (k 8 16 0xc935cbf31c9bd7cab2629095131d210c92a54da8cfe56a5931495219b821c9f25eb6b3166a89626b2fd3793adebb29a31cafaa2daa6f3f958b32fe4e2ed3729e96a193f515434dd274c7062969fcad3550d274c6f2b78a5bf43f55f9fa972b50d37132558ff2f13fbc8bb2cd6a2cdbf27adb145ecbb58c9ac947e9bb3114e20cc3335bf4f9f8a7cfe9629dab2ec619075b9b85997f5b4de4e515250b18b6832ccd7618b35aa4a2ce9f3f4dc2fcb34dd6b27a185254f7e9695cea2af983a1cfc538ee47d2c6699263ce466c8657292869595115aa6b14d731e7f01)) (k 5 6 0x999332f0fea8936a318e28c995e973251865c98e5b58adf)))))))
(br 97
(br 161 (k 8 16 0x132548d14e513291661665fca547689527ca74979332bd9a2bd7ec5059ccd4597a6e95829aaf3f256fd1fa99e153555545949334ad32b12e2a8a626896f4bd5f15268ca5472673d498d11a2a0cf53a1fcaf25e9ea5cdf62c744993a0cd4be7f2951c4297eaeade6696f5ad5b97cce232514b4be669cc04344688d1a8a5a8915268a76524bd375152d27e98cad6209b3fcfcaf37d8b0d09b5155b2b7636384b35c771ec9b12e22536c704b1ae7b4b93c0bf2b1dcc71ed2e7325e26d8e5b0934bade2784ea6c6b63a8e964ad6b5bc52926c716c2c53d959fc1de9652c8d63a8e671f) (br 165 (k 8 13 0x4741aca7c78454ce6b5bcdfbd98f4f116c7aa65d98e17a31d44fd35c7c2a6da6291fa8cdc22dae53894afcbb29e228f98e6fd6c88a3a9b8c58a8bb8f8bfbd98f7316e569822c4c10a994cc5fa31e5e1bf4d5fcfd4be3a4be021fb41173514c4d11317eac61a30458a725cbf4df14aa8a3e8098298cbe422a5011fa4c6669084dded513f67f2917653a667e8c190aac4853f4d9525b98a3153f7ea64bdaa22ed8e5a9bb69cdf998c529e7e7ed36232b) (br 153 (k 8 16 0x26adf4e4a7cbc2ee9eada7a304c59b8df3f6571d2b49a8d14c4f98ec945da5635ca72fc589a23e66a5498b4f17e539675b18b3718aa3b1ec3a9f2b5586eac4cd0b3be93a5699aa919ac511e5f94666a4335192fd948abaa49891e53a8d353149a98a54b34bfa68b3534a908f669621fe5ec529eada56fd4cc447e8b799a6b2fc7ea3d2f1527edacb5e6d1611663dacf62a72f1ecb319aafb1eb61eca35d88313c770ee6ba2cc727a7b19a45a3e571f17655ab61b9888eab13242ed6264d7d1a25e3392f5aef68b28c8f9ecab1aebb5483f95e5dc443f95f2f37d8b15) (k 7 15 0x98bf429b295667e98a8b2f176a899b3937c608c14c65e7e87eaecc596c744c65e2e5fa60a732112f9fabb2505daad472652990aba4bc59559bd8669bab1326a27eca4a396956652991fb4d9f84d59a97aaa90ca5519cc449787cab294a72df31d632632f90a4b010b39fc975bafeb587b2ec7328a90a5b6325fab22260e7d8f1f))))
(br 93
(br 157
(k 8 19 0x4d96e9ac9539314df0e11214c55babb5d3726690946bf2669ba9d8226d4f35ca75b8bd2c4a74dcbf099af9822fd3d70ada9396ec92b43854641a66d715a5b936c73364a14641ac699b5c5f94ba7ab6c916ecd166c79c88928453b053726c2c566c76fc546691551535485825b90118e66c8587574bdc546b98e6499b3319266c9e4a18c4da8c832969084f95a5366947331216b98e64ace72265292a42d5625cb1c70b0492a7ac9315fb1f064a7ab324e8fd6d31314d77e92752531a685097e98b24cd35e730d19235cdf988c599899ac48aab69ea66c9304cd37e4a9594b296c92c6c51519cb363e27296a7e8aa6e95a92c94c61b07)
(br 165 (k 8 14 0x569827e96e6fa9cae8c9306826f917070b7539ae29caf35e0e304a094efd0f9629826699307b985bdcd1d2c707c19cc4e4fd29863339115b9bf530c54d8fd4851d6b84dd055d1f4aeb5e0e930a3b0e7b18adf888df8e86298e6697ca38f9872bc45511648fd2431162911669ec8fae76b28c909825ea3adf538294a3648936299b1111f54a4e24ca37099a62b048898e668cd8fab493a5290a3a62bf57e29aa9ad651c7d292571d455ae2a2263a3628c56f9af210c613c7cbd9531513c14e2f8ce49dde22d3862c466ec3a3f2b26a6ba2e0f33) (br 169 (k 7 18 0x7ea4311222939926b99b0d14d93c7c6b98a6f8e15353709bcc57e4a96266a56908e1536d6530bf70a9aaf99c3e429e9f316b9926399a908c15fa6ea318a63b7c495316b97e59d5e225acdf19a6f98b3726e51afcb3146339bf4f8a96f3352731c5ea9a4c9752655f386223355a7e94c57e22315323355a18a93dad827e8fc495ae444fd589253f4c15fa429e99c569fa6497e6097a3059a63a8e3f33) (br 173 (k 8 19 0x47511314c749cdf2b29eace4450d41d9a58d8c609fa35ce13162292a3a35e0e931faaca722c6229297b58d272c63e8e9beb31faae8bdada7098a66c4470ce4991ae4a97e5899ac112a9ea6e58b7e2a1625f99b1137e520f962aee4a9af592c4c9b4eb59aecd95888ad6bf256cd4f64e22359222b10c1564fd6498ebf16b55cd788b353d928c3a7ed737cc93149a9fb250c954c560e14d505926b96baf87b5adc2bf31c535075adae6398b7515a4c915496d610e5ecd54d5ae0ecd8f83cb5c54622929fab5aae5d592952227eb14c72ba9494d57d29649ae63a6abf4f63b33) (br 177 (k 7 12 0x28d575ad824dd4f9c9bf152425adae538a737e9e35c839bc442fe9e37e6f1d2425ed8b5193db5c7c192a93162a264bd9094d8fc1c9c9be4a5398fa02838a4a52aca5464ac44d6668fa52a8a7e93b36222553d8e9755649ca678540441dae6298f893265bafe57cc12f4cd83dcc5c99ab597a5b9829c9ae63a5e432b) (br 153 (br 143 (k 7 14 0xa0c84b1135506425897e9e8872f5412654d838bdafcb14f6d615a635ac4f2cd46d720eba952444fd4c6423f67ac529a9c84ac44f69e94656b1c504aed7cb58c6ddd34e15fa7ac929a5e93218fbbaf85f90f273148db5915224c151853d0e5ecd4a8a734d5ae0ecd) (br 131 (k 6 11 0x19a6f993512a4c54d53126a559327e8c1404f92e58a54488b14bd17335669351325eb15bf210a6b26a2608c92c5fa9a8a6d4535669bf251be304c96289ea2cc93155315) (k 8 18 0xc54d5290e12c470b1c51962c9315664842c49d2d4ad59c9451d3c92b04a51faa7b36aecc45369298929a7e2d7e27e45b3462a9c628be9894abf9b84d55f4c54657cc54d77662d9babcfc12c53e6d461326312d9babacc29a6e33a2c1672551dec7c8e14fc8b98dadae53c58a423059a2ccd729c576b18e4a8c531e4229cb59ad9a7b055ad7592c5216b9066386b2db216299c305665390662b7e57111665fa6e4f6560a35496b112644ad5294bf525256a88a32fd527ea6ac16b9374c5610cf4f16757534fd262598a124d82bf4f58a262629314952b25566c16f98f1d0c518c3b4fc8b19aa79b8ad49418f7365f76c59eccd8c1c5d5c54a8d7e18264b8463a7a64c9ca92429eb143064a56946bf598588ff5f1824c50a9c95a29d46a91254dd825752188b8460b15af15))) (k 7 12 0x12537cc70cd888df8ea1a153513150183cfc86a3f452426f9629ebf48fc9c514cd31c88b167e47573938ad242c56f862cfc6292adfc9a0c314d718a9b60ca898b079f8c9a4ac1b5c9bbd89b93a4c23f6b1ecb58f683cfdae4fd2d2d5453f592444fd61d3d62911111c3bf4ad638629836b2429e9ee4e2648eb1cbd13258b05beb3)))))))
(br 149 (br 77 (k 6 11 0x50c41a86c711d4858a5e9ba63c9c5b97241b7c4295a5b91161cfd12ab72b58e4595e21ab14864e24283c04b12429e962adb15beb3) (br 73 (k 7 15 0x908e17e84c96ac5938c529cdd344cd19a68d0c66a3e666b88363c443f52f62899b14a7609ba639af1d0d74b95e9398f0d121999c20a74bc85114cd8a6bc1c2352724e54abda21521d4b74bcfd274cd8a6e8688f72720f33375160f711142fd24e92a428eb048fa7a4a962b7639aeb3) (br 69 (k 6 13 0x21a4ba9c63162cb9773f94e830c735e22222cd2f4d710f2583a3b3309d25a9098292a22b14058e2c41589e63c7d471fa532427b23d0799890b44dd304bd6f8b12aad1304bd3264eb3) (br 65 (k 6 13 0xc518a5b90e9718a4accc46abce115b4c9725296e4ab7cdd2f493a6657b2465d834ce22ad8b186a3a8fb1c34456b1488a42cd99921374bd21acd9385bb4486b35be0f66f8a71156d0d4758eab) (k 8 16 0x49d4b0fd6fc1cd70fd6fa9cad9ae4752153d8c434c737c8ec9f0641cfea3d0c4698a23ca914e90962c11bab50ad5888d53b349099a438fe5785a8a680abc7f4794ec535ca3b2ec3a9e14ceec788890a7ac50c16fa9e3a52d6b5dc6f90a66d1c629af41054cdd9a6b8a0cdd8a5055b5ac66d1c63cbb1e14f0f1129a9a8cd5ad4dbba8f2583ccc978c19092a304c931456911304ad629294f5fa5488ee0e8618aa7e0d5b5ba5c629ba20299304b74b9ce7e24a86ac53d18b212be4e30539494afabc951255deb30747d3d1fa9292583ac43f7265e8a740549629ae57a73211255895e8ea7a90c9e662227e95a5ba743f6228fac4a4972c51c293a4a90c058e304c731458a0224e54ac52f485a231d6e49d33484b1609212c58b112f4689826393a2f58b1d13a5e921628d1445624aa7b0713a62868a154e4ac35beb3))))) (br 157 (k 7 13 0x314a335c92982568e157ca9518c12f52757c3db1462a35be49cc724e1ed3dafb7eb62a4c53869e6bc546098a7e8fd1527ecbc531ed160f725304fd2b64e638c751c7c3f4e6459be1166fb8429cb164aa49eadac58a8d127a8b28e3f07) (br 85 (k 7 16 0x4c91ed12f4224b1709fac13742d68ab275f13d875bcb789f2fb9a9e3564f5be86162d12fcd710190a5a8ab14c3a9fab839cc45c9c9e9624891e5489329c8f2c493952a1cbd822429ea5ed15a8b1255ba5c97adf252469c262a9e17f251bf494c4468a67098b4f0a65ad0e223055b8e86fd3e42c7) (k 8 18 0x1beaea4f11147708f962a4f1547488d0c60932569fa31d471f1c27e96f57515629116fc1c28dc2a89fad712f31ca318a6886e279be5198f6b8a8d2dec6f946456d638529cdd249aa4e279466fc953188a3a314bf374d131c3713c2fed6af96c63a8c1ba8a9e8b79b8f91f40413c5b9795e5197f11a18c92e4bf152aea2a5cb159b28cdf838579466397f151be63c451d0a32fe234315e6fc1f167b115477165ec49c75214569e21c4b15159545c3adea0cbc7b23e3e1c2589327eb0438582bd1ec4c87b70b460e25a2a527a8aba9ca7aaa93da6a831f62c2c4fd6097a385512a5a307b5a2c2f4c54c8e122d5f49cc56095a24a1d8b6bf15dbecbc9533e15af693a2e22286c8cbd3d13dbea828b8e8b12fc7b4be3e19258b0460c7c94ab58e384c72f458b145ea344a9625cd412c53162c45bf5b))))))))
(br 131
(br 109
(br 149
(k 8 18 0x17d29c53ac74524263c574ff7f2c72f4fcaee34afafe9fde486cf497d6d8a314a75de8e1129ca6ab92dcbd44521808a9325218a85999c4f21aa2e1c26e979f17a399114ce4ca2cfe3ed32be978c5cbc6f23e9643545b188f11e55d7eae5167e970869736355d5f3f921242b951441b06b1cde7e14f21242b95150d8faec8fa769282ce829a9771f29515809524552558a628e8b167cbd0a12ccbd628872f57658d051d9089aa42bb32ccd474a9c7df24051f48458c549bcfe22df)
(br 157 (k 8 17 0x1022ecd72dd622cd532ad7a37cbb5cc0455e12aea96a2cf4a59452ed6747141495be2db252a264cd67e2a73d4969617aa6c2535544a59be92d068a080a8c8350d036113f52ec29d282a5d16731f4dc80a6e37d3f20d538fcc428e3eb1cbc2e602ada8f2d25e4952f4c551525414e4a917a5999709a9941be8a31cd9247c56562a4a83254e53a524a93266f1519253d4b2ecbf4c4b99694b9794b3263f0d2929ba1a14b4fe3eada8eb943672989694fd2d4ddf31d) (br 161 (k 7 18 0x28f3d5146989734c5caecc554682ac8b93746ed068f212821a66fa96576c3415163f39272a2a7a404b91be5c8df4f504a2972a3c264335203371379a9f3312023f98a69a8e34c7f8fcbc32469a97414e57237d1ea29474d45cd06432d1419ca8a172546daa4d055990a6e98862d04b196a5f0d2125da92a6a822ed3f9ca6a9b8bb47cc590a63110a7b4c9737d8a1565ead47d152df5d9394fe3f1d) (br 169 (k 8 19 0xa0a97252aa242b1b7d6fa5cf4a8a821a7555468e51e4a4055118a698d66fa8e5ec854d9ecfc3268e51d4190a133927a2a3731ae4224b951a66faf68f3505eb7d5758d3f34e8e2834792cc49c8f95cc6b504a5ac747908c598cdca3c344fe624de4311262283319b911406425dc9f9a6a8cc53718b5ddbe9f9a721a3c544262a62c5f1476335e960935bd467317d6335e7e1218aa7aa3d8d4f69cbc2d4c52f5361994e5bd6e5bda313c864989b1ccd7519474c52f4d497dec4f54733b661cc5f27a5f4b136bbdbd4f698c9a4c5ca0c5b5ec6497a6ba8c5356e4c8b72ccb521cb9519cc534994d8be39b66a7b4e7e152931cca7acc2e4a9b88b94572ac1a9abf26ad31021cca35898a56b345c95284af5bf1f) (br 177 (k 6 12 0x4365e9bc55110d32eca32d5724b54d7c93f536231d25e2be9fd1d4115fa8a02a3cbe424b44355d51b1a90cbd3f4de2a18a8aa032f4dc8aa9b31888549f25c9d4ada7aa8a2b715345caf63b4b) (br 181 (k 7 12 0x9bdccd75dcfc8b25a9bb7d5760c405114567e6fa5ed31be5d91623ebb26f3f25cdfb993f60c9b2986b92653a9f2f4f4bb1733f08f25c471bc772e536bbb7d66274b922b6f27a8acdc5bd1e6faef474bda74b) (br 185 (k 7 15 0xb095fb7af669ce4afa9b452deb08b9a2961516a33523e9aa2a8ecfd470875de4a62a2a86cdd2f202cba2aadb062ece629e7c9aea6ce53116f418f8a6ae4a6cde7e324b94053f28d6f454a7a9d5b126539471f08f97d15cf89656e9ed39788aa8eee475254fd2f0e69fc7c3709323d2e59b5cdf1be69dde8f4b) (br 189 (k 7 12 0x2df2f47ca38a753e5e9facc53a8e3994729d3665e4c9be0c62c9b21dbeafa9e9f8be4451d8fa5ed323e4b93526a8eb073f4dc27ed717a9e3fcbd4623a8acfc4de4a8eaeea7d1c9aa8e88a131f4bda75b) (k 8 16 0x21a4d7271f13551f269bb7c5bd154bd1d20d3aa292f475733f55c8ea2a0a39ce1d2d29a8ea5a9aa7e9b1095ca8a8697e3eab88e99284c7e9e0bb9fc75159b88e93f8fa6d4fa3a5ed305597d8b21cd7ad8a651d15659365342de82a6d7c324bd8f94e8aa032f1773711fb0cfd465351d66cdf09b5ddbe4bd1cb7a3e2dea39cf16cf9aea7cbc4cabeb791f4755d51d733f5988eade9d23ab92629f98719d6fa0941a69318ec7d7708f45716bf88f576ef372de16f8b8fa7e37c538ce6fc7d3f4d8df0bc3f13d3f1b8c5acf1f1cd6f4fc9637eef4723e8a9153989630f1f56e9f2f69d2cab8b99f82de7ed337c8ea8e6e4e4a0abe7ca9b2d51c34d11becfe3e24d6f23c23d0d2fb7cb794ebb9bed328288a3a243415351169a8e0bd6998b414751151dbf1f11d92a3e4945be828ea8f1f5ccfca79be92a9a7c8e6a3cde9783)))))))))
(br 105
(br 149
(br 162 (k 7 15 0x5c99a9e93b5934589544bd14b6253da3901a6ab2f91755660251d7667aa3411a32f0e198851e97415d53580c7c5c95117a679c34713752e8f657c868d1d51406b247e5e2f4c518b6d19f2d25b1f5468321282a691b0d) (br 134 (k 6 13 0x3f5394845957947d3d33d9298a42689c3412722ec793352fad9555453f3854d8f8abaa339324e167c4462a3e9ea431d) (br 155 (k 7 16 0x6699f17c7f33d0f3313366d4466cfc6fb3ebfa7f4b4bc5052f629765658d678b2aeb595268e19b11675753f6a25067a80c852d292525512932152e225ad5d97c553515d4b68e5d99eada7a8ac7464947575594759f2b54233a979beaf67d1e11d50abc8f67f5e33467a6da323b8d15e9fd2d35141484cd565425926aaea827d11190a5a99a2a67a3f1725) (br 92 (k 7 14 0x4e4a097a9ca6b0105ea64351249e9745edd539a0939a98be9595265a995d47097afd54e8e97c842425eaa7474d6020fe2f90e55a5e50cf4a3acd4e51d3f999474d464a84b35dc949e8b3285761fb2162b4e0df3dcca3f1d) (br 169 (k 6 13 0x101325334e437ccf70866e3ca5b3d7f57cdf7c86fcf5514ce8297c84ab947908a3b7e67110a0d2ccd37d6390a671f15db4aaaa594b5de6652ca3c84a5cce224ce9a4865f15) (k 8 18 0x15f10e4297639936df0a724d0e6ba3c90a228aabc2849d33642809474762acf24a29666c451f99835d321f24c8f92e80e9d8b90901267114be2a7e87ea5b5f63c29ca14398f66d152f8a74db7c4c91254abc90b3c7ecbd562f4cf1c2af8ea67a4c25ec62f95e630ad709a24b07faf9be3859e2a55e97aacc91d85498c909fa8adcc909fa6f9520fe2b891323a9c24bd7a6b292549f24860268d1cad23a2eccd9093388a2a3f65eab2488fa7a92cfc4b99a5dc849fa669ea8e97c54fd22a455333f88717dbe67a5eab2b85a9a25e92e5d99b214d48fccc99c54fd17aa69f29aa2297aacc9329252be439c32116b4b454fd0af9fcaf4be42a58a9969faab39888a7b3317a66c8499c54fd0cf406428e9338aaad0225e31ad649c84a3a5e88c54fd121809266798a53aad1f7d))))))
(br 161
(k 8 16 0x80a674b28ccd1695f5552f737a384e9c267a6ca3aaea6314bb33c5cccc5a573474de6a27ac2a6ab6ae46f99f7d2a3372d753a093351e232116b52d5b2ae669f9ae51c2cd4fa5cce4284a7b2f242ada9b0d2824d54190a9b2d2229aa8e4d52f51ef65ed4b2ec8f5bd0dd197b66c6b2ed5bc789e99abb52c9e51ccda6c5ba0288d2cbb599359f8a0a6ea71f25a908c52ecbca9e6fb3ca8a231f1beb5a9e27bd91f2ec9094677d185dc84fd4b71e47ccf2ecad8fd5de3c9e0aba4906cf47cbb172c5598484795cb151f4de7f1d)
(br 153
(br 143 (k 5 8 0x8f0cf9aa22c5a2c54e5e6685f29d735b28264aa6a6a234b172bb) (br 138 (k 7 15 0x1394c942909a3411a3650af2f537a0b84c912119e2da9e6b95f472a5565051e15b01384a94ed64b5996a596f2bcdf33d3fa0d4c55b16b0a6ea0d3415e9917687384cf4e8a92ccca17ccf1424498aaf35d562bc2322d6317cd747890b34a0b150311222a0941688aca72a134642156b32bcbd54c81709932f) (k 8 16 0x24c4e92a5cd64c91c2508e10aab9ac9937d15ecf9af6b296aca7b4d15a2b4d1335561746d2f4cd2b572344f933d3b351ae3857d3252a15f599b8a992aaf33d9f1e45db5e963259b4717d5558da5a72669372faa517280af440a6e5cbe4e1a38ab32c5eb3459996df1bf4ba985e98adf316d8a4abeac2cd0d1b0996a5ce4bb27266976b99a85caec6f99f4b4e68321172558c94999e4e8b08c55c96da9d2c5e98a5cb36432f1a298a027c897a829aae5614de432d2a4a599a29a84ad4bb2cd0e23c461bb3e17655d2d5928ccd578be6b95b50464ecc15659edc6743e7c3da82a5ab655abc5058ad72d6add8e5e4fcad0bbcbd745599e5db342cf2f4d98862cbccf37d3918acd2ee4311)))
(br 173
(k 7 16 0x579af2524a9aa72b7902b0cfc8e98aaacdd0927e4fe4b1127f0d21b2d1116295567cbcc685fbdad3152729684ea1b9f5a55f516825069a4fd8b58e222bb4535e8e97c7c27b3f4bc9fcde4a868a7cbd8d5a62a505354be3f53)
(br 177
(k 7 13 0x65a6233d8f53ccba3c850d44451e4286a2a4f66f3f0cbbdad69094788cbc9ea5f1f067abf4790a1a6354d51e2a21a4ecf51551e3a9687ca8eb5e8ca3a2c7ccfd539b864932a76ad835bcb0b0ab9ada9bd1c598f651ee6cf1895664315978626c2bea8b4713fa3acb8357c5168f4d54c9ca429fc4412d665156f43516a9cbe3f4b)
(br 181 (k 8 17 0x167334c9aaf210a3a7b8137ccd90cfc64d5790aba9fcdc546432f28e97c250d13162a031127e9b92f61d3f9092fbd890aeb37566d31524a1f298a431d4b67ab2921809214362a167575535ee8a7e8b99fc945bd7d92cd42bd4162509a297215edf4fea64fd31b0c846899290cb45a662bda5abeac290c54b0c768e1364399ebbdbc4f5fd532a6df53caf27a8acfe6e23a7ea5a625475464286b1488a424957bcf95ea7b3c4b6f621b5990c565f4b) (br 185 (k 8 16 0x25e67a3f7b61c6292f4de2a4fe02cb1154868e61e5eab2ca8ab06bb925456f6a98b354c4e4cd4755e6ba2a88dbc8a9ae8f3161b89557aee8ea2acf1214c51d57b7e8e4c5254550122b530a722a6f0fce647515579af479f89ac84c933f1133e57a4aa7b3cbd961c695924e431524a67a2a6bd1e5e0cf599264b96e7b1acbb25ec1e7cb3947a9af69f945406638b23aa3b5c2ce82beaca18ca924e5ec1d3e3f4b) (br 189 (k 7 18 0x26e9aa7347137a3c9490a8f3f4450d28ea6c54c3833c5547a795e6bcbc9aa2297c7cb2a2acf94f32c8ee4eee69f665954dc1aa618b53cdf9ec7468cd5114952d405159f93d5549caff3709b35cdf2bd3f809922bd4e5dc95114b45766e4867b1d2d29099e9fc568e5bc909466b921a7c548eade8aa6ea7b3d47979655f4c928b4754c708c951e731d1259fa7297c463f4b) (br 165 (br 143 (k 8 19 0x51d534bc5d95390922a2d051d183a09475eacaaf8b52e4b712d652f6a6a699224b4528b414853f88a3b8b2a61ace69788ca3a7ed1b36afaa6c18dc5db26d1b66978b34fc6bc1e7ca299f5a5215fcd9cff062ce59ae48f2745c9024edf412ee1b3b1745a3abe27a98b36e78bd3872ebfabe675bcdf4fea667d4551e9a21a6914c54a73455c6224353f22e3a9b33edd96722cd6a996717b3f22c51683535351d4d97c206824994aa68c5a754554e8e8eb5cbe81d8c935c8b35a4ccfb6690a8ac998e82b2b062cd67af84b22e5f4f) (br 151 (k 6 10 0x1535fcaf12c4d583909415162286ade5768ec50ab5994f1db763587321d4f45aa6cf13158511c692553d412c2afb464315) (br 155 (k 6 11 0xb7aba27b3c4da8e2bf4e28e4b1ec9fa35dc28f8b5bd575dd9e6fa9e8b22ab291d4954d3e7073f1156791e20321435256fa7f53) (k 8 19 0xbb616429ca6292d4429f0d8ea5b3d24a88c0496a3a47642c6c54a699a33c53976af835c04cd478cd6355767a6d9f1727eb3f3f1fa6ce8aabb3e2319e9fb3e3712e538de27abe67a7e33ce64b1533368a9ca7eaf15f4fe025db5e4a15992df492a72b90af5ddbebf93d595699fd4caaa4a595716067a4f67298d846f8ae388ee37d16a9a8345909451595c9894d559a2c865a4953127aa0abb618e969139a0c862b47)))) (k 6 12 0x4e68325157cd866d5f1665c84b4c54c5880a438baba1a88a2a51d5765cdc404507174766e428696f5454792a2b3f07659873c38a7e1d3f65cbc282a3a629ae2cca94137f173f4d89ae2d2fd5adf1f))))))))))
(br 101
(br 153
(br 138 (k 7 15 0x13d272bf52a964c94e1654b59b844465e9fa9ea9152c509162a12689525dd4b215c29d1c25998a549411c36bb1a9e385115053b6f0b3344a94fc2a5669d70af6b6911234a922254a758b6112290860b3c5f2fca09224e90adf0bf6f90c5b1be6719e5fa5e3b93ea327a369324693a4bd475e9fdc217c672fc9f28e1ce22499fd524bccf19e7f16c9f19d8aab1254c54988acaa689fb868337) (br 146 (k 7 12 0x4845697666c44c9089306224dcb964d4427ca7408ad304bd3355640462d565194e59b453a5c8ab204b92acd434444922bd2b5022f4a32fac8b0e7f558b3304c939893224b35c888ac27d4c66ee117d645c24699220460aac9d16664ae66afd) (br 132 (k 4 7 0x4842f499909fca94c4fd) (br 149 (k 4 9 0x8b444bb37c51dbeab4dcb926e6bcfd45) (br 150 (k 4 7 0x3f4a5a0935505f2ab58537) (br 152 (k 3 5 0xe13f45754d7098b11) (k 8 19 0xa99665594b3343f870ab65f46c7af6a9dbcb9ab6a4cfcb39ae628dc9f90c6289d549c24f0c24e9126794e5b0cfa28e121d3aa9a2cada922b48b2fc872aece0e6a9c59fc384aa1f94f264d6a38305464f94a88b3ca7404bf14ee114a489c2bd2643e54e4fb150217b01264d112f6898a5eb853a29caaacecf19f4f17cbf13d344bd70a6a7eb7c469faa304e17b565ab5b4e7b362ea619e7317cee4f9fd563847d3f45397a5d93e4e956c59b8ab2645913e6f976c52cd7321)))))))
(br 149 (k 7 15 0x1154045ee7ec7abe67aecd122c8aa22df14e21dbe4f515404dfb191621a5ca6ea2cfd8f132b1b7c5cd479bd7d764fd5fa59cc25479335214f5764be2a8084eaec8b2ad9e83147978a72e5479f99e33d762faab43437a6b4528b632c64b4edbeb31459799e33d761cda72ec4858a80976d3ae5459fa4c8a96321cd79794b20cb322a4570e7358c8acedbf53) (br 169 (k 7 14 0x13f15959cbf80a7a8a98357d3d456ae22adf65ef69fc942f6adcfe2b2f2630d00e70145676a3c95216786f0ce8ab3ede22bb751c59551b19015453b51e1c8a98a495093986e2db55b19af6f978cfaf9252dabdc553d9f819e9ba3a7e2f90e9dc950d0c533d3643c85bf4b) (br 173 (k 6 9 0x5f2fcdf9f886a2e5e9310d4452d405159f91529cbf33e5ea311d4fd1551ae62b240a6b256f91d4dd2f37d09456c73b) (k 8 16 0x4351d12f60c59d1e4a26296c362b3f0516032521a9bc554622aa364c86a2abb19e8b59d5c4fd4551cb38097667a7a4f63a84a6296859aad378ab7c51d012ecdf9f91d4542756f1770d45e8c67a5f7b0499576fa3d9c2ded631a773f17b978a3a4d3b5ae7e27a5cdfb989faec13c6f4b90d9fa4c4fe8edf5ef0657c446022430d2ae2a25cd771d8b67e8f2f2224eb3c4994e9e8934e8c5405733f0b94367ea299ebb13d475099da42df5987ccf5014542b3014d4c992a1a8acec90ade495094b521808b32acb9a8846c34ab8acbc33ef65cd169e93d9fcdd474b06e25a8aa2ede5fabe57d2e445be3e54d445154742ed1586cc67e09e3ca4c62a2a80acc4e8a3ace8a86a2c1596e70abf3f19ea39788aa2cbb4fe6e2a262a7b1d4c52f40509062aa3314b61a425419bc567763)))))
(br 149
(br 93 (k 7 15 0x67c453d4951d454fd099679ae4459b21404162d72f44192acd3155e50ebe23535083999267f67843ccc7350dbeab3241fc719093910e55c858a929ba47d25284b16492166ae43f95e6f91d9fa964753bb186fa846b6bd5541867c84548fa6299f11192aa98a809fb4199cdc9ca022829ac05318f8a8d05431274790d14889525c89fd0531445922229921dbe2c4c9679216b99b0d) (br 77 (k 5 8 0x20c4bd2c54d625c96adf16e2e488cfcaf629926789d2ad0d12180b14b52e5beb3) (br 73 (k 6 10 0x1252553acf4342553a5c84ad2c64cfe1a314e1304c921c9547abc056872bd7235d3a21cc92ba5c2e45cb14d733d5e0d69798a6babce6af8872bc5f35d5f4b85c98a6babc4ab3e66ab) (k 8 15 0x1826bc7d3f08721aa56897a172872358a6b88a9070d2e59212a9d4359eaf16e478a72dc832561a265725e98243457a3d926ba5c12d634ed622c4694ea8a869725e92a54c8f4359e23cbd2e582df02dd0d5e59859cbc8f50ca3843dfea667a86afa58871fc8aa5a28535608d14f56a5c88d4d59a7310143b26a98cd39a0ca3a028ea1b4319e64e76304e6b36f89c99a334c588a4a384c58aabc4195d215153fb3c40549a39f22caa197a7e9c3472867ed06424d458b04b52cc53b34cf888e18ab7e66ab0af21dbe29ccfa5b0e37ca7399060be9c31162a4a8aabc439067f18b4de221fe4a1aee13162acf99857d2d3337c53b14d704ca72e14d4c5679be9d18a67b66cfaee4ccc13995e8f18aa891a5b880a66e1544fd2de4a4ce3f4506b8461bb3c8fa5833e5719d9e5e9833b1cdbe99aac8a9628f9066798a6bc35668b))))
(br 153 (br 85 (k 8 18 0x66a966bd0c8b31418a6bdcc4194e6b143b796babace18b6fa78fe6a1fcc5888c51a9556e6314d78b5ae820bd7eaaa9a9a49d3149ace68e98c846d4b99aa824d4b9a3a632d0c12fc58972cd1825897ecf35e6a53535a89fb250992f58a53cc5375531503998a6708d39e1e5e29e6bb3cbf23c296b3e7d8b1553151d9e4f69e22252cbd475f94f4f9ce423146b98a73968678cf39b846310a8d3f64a08b3393260b845f982a791ea909f23e0253b162a28e49ab2e15445f99f353f42f4cf25b3e59ce64d69f210bf7091a54c44274c12f4bf70c55beb3) (br 81 (k 7 13 0x5c91eaf1cc9ad3cd70cf4791fa287eb3cd7234bd4e9724b15d2b4bd4e9727b0bd4e8e66b046b3c6f2fd3a47a2c192e13f53547ce624a8d3f4e14e972968e1194a98acec8889ad051128288c85154e8aea5ac9304cd37d215c83ea62a19524ec466ebb) (br 93 (k 7 15 0x1f3250cf5ed4b88c7c316823366a0e26691280aa2b0cd4f99286690f3550c8d2a4c5888599a462b5c7ea564227290b14a98aa741cc9d264cf18b6b5f5778897a48515b2814b51a3c852d2bb25ac9154b45462298c969a19e62c8515a0cdc3266a7e88098b412ce58a7a66cd63e2829ac7e5a1334710e14cd642b9) (k 8 19 0x1254846291b1547c62a3ea797e689ae678568b23e8a8af61d177b16c5565e8fd2c3162a849353f64b3b05b1ec265c27ea2d9e5f861c4e45a647b11f70952676888fa430129d8a33d21455251ed5e44515255be9d0d612d5318a5f91547d4ba99ace66f86299c8526470932344d733ea673458bd33c5789639cbc953d89292a9d4bd094b6776106b62ce614b266429d0d7155797b4251f4954b0bd2b5c29a98a548d18fa4a9d45dbc678ae20253b14d733ce6989be2d69dadae118c2c5c231e257b275513f64a9683daeea9c453537c88a826fd2c9acee3f450d147ccf53c96579214951f6f89d13c64abcdf24a96a3f453d84cb147e98acf45a3c52d8a689be9295e848b9a6aa3b14bd34642b9)))) (k 7 14 0x172b0c2484d05351733928e9ad1418aa3ae49d9c8a4a72b99fc75372124f592a08c98ea6f0d4c49b84f59341544b986a032d27e6fa02678c9514b78f94b4b5579e8a5d1ccf4055bb98a3c193f418cf35cc1324b959c942dd464183f873b4d8d4b5ed5709f6496ea32f6aba0e6e5993a282c94261b15))))))
(br 149
(br 143
(br 109
(k 8 19 0x14120426683212c458ca4c927e63a66b58a1a6b4531e724853b0b31ed5b4fd325894b41266a2a7298cd44fe9ac68fa4d53abeca5be242df31c94a873f5b890b7d4b97c0427e6ed16528693f49d6e505352f4c99ca5f1947450e669f98a9c96e4a48f54e3297be43e51d6f8c7434c9a6a73152962eccd24cc399861a1c7528290a655327f8b4e8d326753408649a73347939176872663749b5ad7c75638c70d3b2a9b3f4865224e63ce459c861b11)
(br 105
(k 8 14 0x94d2d2f4c42b5434be8250c3849154572fd9487eca52f29541908a9284a51a3419c894cbc70ad2fd64c34484c97ea869c8a8a429cbf5319799b190a654efe61db3b685354d4e43529ad953555411e4994e453907299089fa432913994abe67c355366863ce467c865f111538895397a9a9c939444ad63a1b1519b37aa62597d5055f54d0249945504a0abf39d994d5fcfda389cca4c7367538893b11b4d4a4fd50c94dd52a272a2ca64301)
(br 97
(br 153
(k 6 11 0x152a1c44a0abe9aa4301454fd05610e3fc44c13f51e23cb33f5156fd4c50d3533ce188a3a8ca2ac70c1a0a6a264c14d69a9ca3a7eae44e53550e0345)
(br 159
(k 7 15 0xfe6fb84c14c43f4df50e52386d2649a250d3b908b737e824ed4d9cc349ca86255217ec64a08b7242bb1c2732eead8cd2c6fea19fc70b7e1a21a90aec73d39194087358d4b0cd86a42bbc584358d4b1cca3a9639adcbbac74369cbb166419badf948fd1fc9b2dc4a69690d0d1912ae163c44f911963a1b15)
(br 111 (br 165 (k 5 11 0x139a0a9a7ca523e531409414b521a394152c04376524793a63a7290c44506b6a6b0b0d) (br 177 (k 4 7 0x13d21a9ece42c49580a1b4527a66a1b2d21b15) (br 213 (k 5 8 0xb14f48ca032157454d2180a3286cb494a3286ce44658ea9a1b15) (br 219 (br 93 (k 2 2 0x59d21) (k 6 19 0xa2a8f6762f679b69d8f4bda32cf835fccfa8f734ec7cd0d5325a8aa5e66896c051558a2cc19166cf16bfae69da862b25e43)) (br 225 (k 6 19 0x26a6b06c8b256cec196297c051d3e50d2731128b214542f9062c4a54589d359cc4050d4f68a8a9679ca42bb10d3353d9c90d96a2a5064226ab9a764868f014368a2c4cdad8b159c7ecf57787) (k 7 13 0x5894a8f14c5acc5d99dc8321c31d45599ec41888a649d599ac4b539486027ca3a8693988a2c598a2cbd2d335214f516430b12649d296028e8e186a228a858b1c5cd3580d150d243290fecbe8d17871f286a5a7eaa64a915589459ea42bb)))))) (k 8 15 0x2237f13948572a9dac66a7b431453f92eb722223c1f91f6b1ec158ff2f26d16405154457625e9ac051d1fa56c3511b18b73052f484809928ca3afd176aea43114575625e60c051d15b0d2c69ca43114573ec725ea28a29ec80a3f3e4a44aa2aadc3480d170e25e7e983013e4a29fa90c3494a1b114552e15bcfcbc2b1ec8f0fd2d65286972a2a5c8623afd4e4c14445718a64a3c478a66b9ec4351156d159787e344c547a2c9e1fa5353260c04f9252a9c44a1a9a52b0b0d454e62727e95b0d1297ea72569830125264901225759ca431106ea4d0188a5e9cc558e4e4c1444889827edfcbea223f2dc8ea52b2b1eafd0d774b))))
(br 77 (k 7 14 0x13b72c1b1be6321a404c96397229dac2b6720cf0d31d29889fa1925a97d6e931fa8896e0acb7b59bf631218895d5adfa33dbf531f288a0269db357e97432527cb0e7ea8a324c728a5a936da18ea2db4b11491544463a1cb1ad8c73252a4fc2c5212758adf06fca49d588d64aadcbb2f447b3c37e9690b1e023f4c72f4c934572b3) (br 73 (k 7 13 0x3f4b92dcd135ca2b0435ca3c9e1a49ea694a2c15b2e5ba4f6313a5ca8b3321a5ca8b3f0939ee221066ec45016088b58d6e2d48b7eb1c35e1a4e94b5c94f17287374d12b8ad15ec62e4c1324d7938c12dd8e9721a7ca2a5356e2de862730d2e55a4d51d7e98224264962316962c59b0d1baa998a9d121a796b290b75098a21d6641b1e22bb) (br 69 (k 8 17 0x2750d5dc94a8a86ad658c5f1ed8e7310d31ed631a0c7e98248622304fda587318c8aa1aa720dbf5307e9cea6a298f331be7e84e9be5ba43114bc5e9ae64bf493a6715464276227ea3265a98889fa979be9ed4d1e273154642270a53f3633c4467ac6939114d52f43c058e1af113e501466520de9a9753052fa39275bc068a2dc37e4297a96a9e14a5ae6a99bf9b192689f44ecbe4a99b31d06e1aa667252a94b61ab3) (br 65 (k 6 10 0x1826798f210ce439424b98eb121a9c9f27ecf45ec5eb0f4f2b7c70b6398de528f79f22b636fcbc3e5295049498f1190888a2b332656225263c44889925bc351566939304f93f67abb) (br 61 (k 7 14 0x48421d8a4a8be609116b98e7305f35c6ba5a429ed0c629fa6e97263a8b3321aa28a2a2a86b44b72e497a429eb14bd305be2e5459993d2228cca464c3464ae5455d8b927480a327ea225ba9446ab58eb3) (br 89 (br 93 (k 6 10 0x111304df1116b8892358a2358e147a9a64bd515827314a4e91a7717263a5c3f4c118f1133856c34b931ed687) (k 8 19 0x10d0b7629a2609cd9f2222e592bfa1cd70ee16e1bd4c9e92b6b18ce64f4861dc9e304871825b9ccd61ac362974f28b413449623c6892a6e9ae732d86bc35454bc9c8896e514964355393d8c86972a2835e228ca03292e4649af0d5152f3f039c449d2b488bf6a65ca8b3301cac52f486028e8a52de1a8a825ca92e43980a2a9eac41728aac5224eadc2da7a99629156e90d514478de9d6797a514b960b7c9c8df2b61a8c85ba556d376221c2872c4a524eb7808405624694adf2d5fac7)) (k 7 11 0xa294cb737c2dd4e2c6df2dc5318cfe444a735d0e7316e66889264a637cc66b8d643860b7d4f5323a889ae3185e9ccd71aea618d4e14e7331ca629c772e4c714ed73302f9ae6321a5331d6b4b8e6a99010d66354cff43))))))))))
(br 134
(k 6 12 0xb93f642a5b842aaa2c85c2991fab132450e634d296669396293a9096233521679894645499f39a88a592a90a24992a4a699ac94668f1124264a329ccec5454b36e2290a331d)
(br 138
(br 99 (k 6 12 0xd123ab6acb2129699c45014c43748d556225ea9a9d8aba9ad13063b4906da258588a02969499dde444566699b698b24649c319) (br 155 (k 5 14 0x2e66baab655dd5fa4b02a8a4b110a49ae22c091156aa2aed349094da4cec596431d) (br 169 (k 6 14 0xa4d5d25292df24270b06243b960ce1578af3fb3e525314cebe1baaad253151dbe4869f112974d15749692a6a5a90aa2f929a485bf3b) (k 7 19 0x37c80a3acb445252429892136e324c952a482debeabd254b53d335ac37692dcaaaa5983555214c953475f6227c9213e5112225b9bf498e979097bcbe5816248ea22609f3495469a33cc5b7e76293113e51d4ef6a069d7d5753e92a5a66c1afaa6ad7111be5bafb1d0ff3bd389095f5369298aa3112fb1d4ef32ab))))
(br 128
(k 7 14 0x37479be98f53d352bb4151cd6ab156689824c5493c9495f45d1e512c71316f8a0a937737d31af8d7534dc558e11e4bb29292a8698a258e609a29518e4e857575a49f26b1a38918aa0a1556498cf4d8c730576b1147a4aa22f45997b47b286f9fb655896b29492aca98a735324b477cc84a08c1888bd3e64319)
(br 158 (k 0 0 0x0) (br 136 (br 155 (k 6 12 0xcb31c508ce232a1c29526b8faaa86d99aa5a84d7556b6bb1966d93f6994b3046dbe6665453536d4badb142a5564d976b117618a3eaacd799856a0c8f1f6c64d9962b49b23d2152da6cf) (br 99 (k 7 12 0x119286c938450e922a289909b6668cd9ca32c5149326a2b1176a1ac6459364991e52d212c56669b3c669b618aa1304b1c283baacdbcd96b1ec59a3c3fb2d26484db52d4fa1ccc599365d9a6386a61a65daa7212c4cda48d364a3347) (br 169 (k 7 13 0x34c3fa9ecb64caf5ac52d566d8ab23c8359b4665b14bb94a6ea7457cdf6293b510fe579be37caf62d6c62d1c64868a3d563fabe6b8c5579be5b8ab4d8c96dac437e6637ea2a38abad6af15f8f67cabd7c7f37d562bc6f37d3abb) (br 71 (k 5 10 0x34c33495678fe4482cccea1b3cd7345625248362aaccb) (br 64 (k 5 11 0x1baa8d2d9eab56ca19a68c98b470cf664c555ccc62b2cdb0df34556b1) (k 8 19 0x8362abc53cd71ed5f3318aa3a667f37c4d83591d4f35c9b66943588b2d05559089353c9ba5b3cad8b32be66589a72cccb678db628c516669936cfc584cd51578fe6faec9d19a6bac43e55b54533a58c1669435889350e42cf1365990665b1556157a5a422ad9acf19e4ed6cb12862bd2667893588cf32d3b3319638b143e2d42a6b63fa3235152f9196dd0dd5d93a588cd286b14859e4cd211fcdf2d6a220ccb62aac5a0fe6faec999a665a746b936659a6cf19ac51d8af2dc6599b5d314629ac2c66635d761834b334b2c84b1678cd32cdb62aac9215b5da74699125999632d3b331962ccd358c90d0d56cf19a58b14af7d14f26cd720d9e5257f20d8a53cd71fc77998c509350d5669996cf1a66587e33ccd304b13155733be9944e826996ab628578feaf9beab9989552e8e73)))))) (k 5 10 0x48451d336d8a0b14b2cee4213392c846fa1cc53345d98adb7cc64b1)))))))
(br 143
(br 109
(br 136
(br 153
(k 8 16 0x23c69a74a8afa8ecdc93b1c9b95dbe88f4deeed9ad62b69ca6ea9a96f918a93cc435cfc62a4f152cf4e8723a54f36179ae286a79af6526f7713a63a8a9b87ca335d5eec2099436bd04c61fcb5b5d0f83282a295324ec75bca0cdf462fc8f28c5f94e51a1cc9b4eb5c9ca9a6e9caa2a2b5c23d2f28d8e93d3ca65454fb983f99a814dca324e5194ed32ec669a65fa76b65dd5b35e8624e9d23d675f0dd32aa1df5755b6828c8d35b527ae92734d439294b50d5d53e720e65693a479a6b32873fa2a645f81ed529ca13453299f4c4c324b451be51cdce60fe43a9cad28cb32fc43b2459a1243b0cd347862a6b4f0e26f8f656c9c28d2a56b0d8f4d)
(br 161 (k 7 14 0x4844e8562de4e7f0a9314b53f90c37484a4b3f61cff7b16aa2a423148f24c54afd87242c31af7b3f96c5f96649d2c4fcdd23d865b8b7245ae1b59aa312724d6a49d875ed4b23cbe192508da7cad4894d8f9404c92c586c70f627f4f2daa0c9c4b334c34e94149c3733410d3e5f27ec36394d2ce1abb06296f2718a44a6c9ca8ac3ad875bb9454269a132ad132a1186c59f93f253275dd66d3) (br 173 (k 8 19 0xa334cdf49c9fa969389919a751344cb15012c68a652a293a6a17b4d67ea5a12939f41fbe93128c489b59a49dba49d5a314a915298b34dd2b4b11695f49d350a33edf436b3493b747649d4b07b224fb7d334dd32ca44de7237c7f22d6fa284696ebb30d4630cb328e9630ca316ebb3143f9477b9f95309f5d98ab39385bc9c4c952c326da69d0b72d546338c5252bf335be1fd190ad4b5ec671868ca8e7e24c4318c839397762cc316f2726da681062a84cd1a693b26724e5414de8b0d) (br 181 (k 6 11 0xa718e9b2ec366735f94e1cd36a7dcc63976a318a54936c313a86acc9aa6e233414bd324fd4b555371baaea3331b88a0c9c9391e86d456d4d69b53) (br 185 (k 7 18 0x13751498aba848a6acd31a2b7c8aa5e4c68b6f03737ef68c8908f4bfb897f94919c194f37d51a6cfc9f8cadc5455054d2658628294ded51cf9452f6d2cff16262a2d35712f329a9a9e132c321d4fe589bdc56526498ca541df89cdc5954a7662de86ce498d142f97f37d38b31ccc728cd9b16d31be9f8bc4796e9f98e2cd47b72de9f93f6f98f7fc187ca6371374994a65f4b) (br 189 (k 6 14 0xc751a6cd313a94893a9f93a2a1ab31a78b28a8ca6e5055d52d374bc59d153226e993aa9e10f4152c7527f454df062a33f5754b4dcb4d16e2505354dd4553ebe19a56cfcb33765353) (br 193 (k 7 13 0x283274a4b78be939be49d674524f371414de4e2bb418ccfc519276993f49c73145b6a4e8b27e98a2ad3202a34d97f1f29fb7ca3118d313c5b28cc71d93149d214a53725298ad34524f3fc586190e939ec5390c6f98e5fd184da4ed327edf28d674b) (br 197 (k 6 11 0x14d9fa8a39a5f93366a2a5ec984e9fb0c3db66507269fb4c4bd316fa8a233714a4992a34d9f92f4dd0948498adb4518b3fa58ad31a5aa8a63a52b734c8a96e671365fb7e4f53) (k 8 18 0x14f1cc94a1aa2acc9b1874a4be97b46d98962ce4e2e2a6a8b675bd5f6cd36d32e2a0a6265d6da6a52435314df4e978a34fc31df28aecd362d566c313734e42aeaa24a52f84884a833126259b7e8a29b314a5414dd2115d98a9b45a58629d57726a8ca1c84ca450632995367e5e50929ad3ae2948831fd2126d4bafaee69966b70ac63d6f39967bb0feb794541b3ecb8fc848a6a52b7c794d21d29cf8b6a2aa0adede0a254e3d6fdd94c5769ab8a52df93d4c93a32b4a6a8a8939bf311be93ace8a21d9b1d54d265194a67e978dd5743998f4d43435dbb939465d9a75fa0817d2fcfb4c7328ca298e458e66994629b3151541a995559f1e34cb6d4efeafa6ca9afa49e5286e8c314c3398c34e8c39492786ace9793)))))))))
(br 134
(k 7 14 0x9da4e94c242e54a94a9a58966224a55345dacd46166a3478b752d274cd0c5c8a0ae438b248aa052129aa0a854622a52966a34786296ea1d04a0d2ca5d1c59ca54d0b348652a6c9d33390266b7295357250962ad0b750d4629ab9242a1186478f6c96995b4558f2f29a9c89784cd6d439cae4a124481a0a3a051d6cf659a9ab9948a99028ad0450d73299084c94643d6d2947632df)
(br 138
(k 8 15 0x4ca96849934128264c944b6823264af904093341809622a3417cb7c30cd751873638c317dbe1cda72f14669a6e63927192c7add3464a5e5b9bf1d0ad3754d9c88c9a693d05be9288f274c797a3b331be809f29090148672928912dc62be47ca12b13258e34c7cb7ca0c9449df280d366f3b0ad7c853be6a2a0a12649473254d0bd64d046397e2054164be64a061e2ca7c996e59a8ca5b1c64a6290b4c90cce5e2caa6c0551202bcd05312caa694da099a5ec2412249ac4a7274ad5f9665b8c72b5762dd86136b131cad49cb766be5bf53)
(br 132
(br 111 (k 8 17 0x28297ecd2728a94b4cb497f586829fa4f532a693b0fa312794a8e4fea697e6cbe94fa0a5e13751234a925ed346527ade4c22cbb61946699415a6a78b29a4fe822cb6d6259749ea783066ce53f5fe8234e8e5149fd06a697dec28b394c4bab12b0d4e824fe9a54e8e56e5f7325ea69314f52fa9dac25f9f51893936b324ca334ef64fd854c6424f5312b6b8ca6d253d396155b25258d3531a2d2c4953d596a65e8f956ca55c4bda08f9978b4d048f4969aa282f586a7a8f6929b550b9245f34194d0c2827c9745183db496644a9b3d1b443912bd1a65196ecd5c8b92827c99a80d850216636d05394953a274a91f45fa7e98af45c96e9294ecd948c317c6b2549b2fd8e0fa9cacca69b68b3b) (br 91 (k 6 14 0x1270bbb7a7e0b9a99fcbb93ad74d13a94a8a63ce469cbc639666997b34cbbb78504b6106f9bd9fcd31d4bb2759b4664e4a5199fd0c588338faa1a7e9d51a4e698a316c8b539774b) (k 8 17 0x13ab51b46993fa19fd45145a09f3330c7a0a8a66480a63459c89cafb5b1364aa95312cec24ed397c8cd5153d296639a613f654f67f4328775166a1d86521af7b31d3fa9a8c9492927ea5a674351d341296ea62529f2b09674b5356b5198e4e54d99aa68f17e4594e30c932fcfe334a94e54509e35cce11ea92373f4b0eedb88d4673e35ccf930a72cc8da5e1c3999a6bded4629cb3186a3052946c31cd4fa696698a3da620c53cc399ad630e868f63cbc938d3bf8d3a1ad69787c98e8d1767f2723999a63a6cd351859ac4d34047cc84810fe4d9a6a3338c94a4d31ba369397ca8ce22a29f90154687291a69fa4eddad6a1d1d2f4ccf6162575f2b90cd5cd8458a047ca74a1976a59a7294287c966a3166a1b4c2faf661aa6c74cd1f25)))
(br 142 (k 2 2 0x266df) (br 128 (br 153 (k 7 14 0x12f53427459a9a6ea64a5206720b34fd8a3fa32992c4a56f8a52ccdd5365ea1d04514c72b67228dc9486863754d978a521d3b27258d35be2e4b192cd4152df4e52529aa7d0d860996fa8692ae454a7576534ad4bd8a21cc325f4f4c58ef9) (br 165 (k 7 11 0xa2aecd32729f976272d363ab41a7414a672a327e63abe1724cca4bd6991aa8c94242c31774f49652a0d0c618d72ccb9518c563cbc4e69ab28a6a7e992c4a5a08486dabda6cbb50ca9235f23157b2fa96a9ad3316a7d0e52df) (br 157 (k 6 13 0x37cd32c25c892aaa9d2e529535be2cd4d4c5a73909db7ac35d24351058952df2b4a30872355abb599bb4513556961b6aba4a4f925335928dfb58586829aae5299c9355469b3f) (br 169 (k 7 15 0x13f0a6cb56b4d67f4314da0aaa9aa624d44c71269a6b4d584a7d0e5adf31ab48b196c949f93fa687c9672d4d4896fa623e4994fcd32f53592d745067e17254cb5be92a8751094d069aba929576864a64b450f94d5296f8bd92c844b5755ec96d45beb7a8b2f) (k 8 19 0x33259b2739634519a7870a331e7297dbc6f9a775272a3da49ca4aa3a9b5d29ab8abe9289bce68297d44535bec38dfb7d145fd25a0aca272df4966aa3cfca2a4230c61abb9317c9b505256392d25ea7d15396f94554459cb52169892cd46f9ae92a9f299fd0c535456fade31cdfa18ad9ed31225a65054726b439f8d34fe438b2726394daea8a34f0e5d5474967e28ca0dbcd314f94cfe87830992dda6176992b5264a5664d5464e55d2529ad15516f9712f44da4aa7ca463d1c6fabaa8d068697dec2737b63939605755c54367d7b699355054d2b698d15be14669ce4df4bca2d0ede51d4db48515674dd779ca634128b3557eba4e57550d47a88a7d052537d35252bba6b4351e7e2ecd34fcdf90dcc34ec5e7d5164dbe29aa32cede12d264bd51dbc9caa2bb5ee8626f7360cb3075534bd9ad0d479f95f51e436b))))) (k 5 13 0x99a8c949295cd655ad47a8a7690a5a5046690263cee66df1766fadc4ee672f)))))))
(br 105
(br 157
(br 128 (k 6 11 0x504fd5352917a948962e4bd67d02454975b8b39aa8c12e5dbf52528d395e9321beb2df54594c845e9465696167ad26fa2aa68e14a5212f68e4e5034b) (br 154 (k 0 0 0x0) (k 8 18 0x1390b94aa5ee13242e4c7b292f486a22d2a5535319e84da5d3194899234811215ca954e17c9b20c4094aa7268519dc9b10252a9cae56d31294a0992a6a9cc227a979469ca42a51ec97028ae54a4ba9cea12a66952731926514a64ae5762b4a52042f4c72b4a74094aa12529b90263b259e1fa92df4b3abab8acb471334d2fa5f69aa544c249792fbe95a669514c4584916494a5bd75a8a62a32625d1e4952ca4cc85fb1902f48984a066e5ed671925e9c3532ce5e474ca2f5534bc66adce6384a9345214e8b330cb72b58e1a3413846551cc931c9d928a09c264cdc64912689c2c7a68113093454690b1e73150692a4b93852a193412a5095185dadd7d326860a134706a5aeaa3335219c867acc324cf59a9cd72329093a20cfe2955b2cd4eb72728597939234a52134d3855a4f55d173290a584d34b0ae2c929e61b85fb0d)))
(br 153 (k 7 15 0x1064f8b95991f7767d2f26a9791f6325e5f26a4d71629b8359ccd48622575397eb362134f67cd797a2c30e2214e67b0c9f58c95b3884d844edbc84d4cb9186b1b1e5e1531125f1522d9b5b2129094337e82708adcbd432b4dfb2abea9a9a8e9fa62c4798a53b0cadaa690c9e22504e157cbd2226bd36034b11112adf203434e972bb) (br 161 (k 8 18 0x2e29fca494b5251a5e50b32bc993514e4294cf9c992186b919a51aa4d12b659976b7139519fac99493f545273454f506ca24341af8c953d41a9868d2ca34f541a68952729eadc33e72a38e94b56e5f0d12933c99294e154d41baa426695b4865f191369f8b36b9b761d862b73f6af1657492a728ecfd7b2d2c7aba26d2730eb6b68c34966e6b04b4d926264cf61ac6a3a58c0a724b96e62dec61e2c9fd2c70aee420c95da426d25c52d5a5db3d9a2976330d5b97c44b1ade44926598a0a2297a94b3bd97b4bccd28f75ad91125c890495264dad545a689b516b78f5ecb3a58df2b5292dcc927a66a4347445770917d3f54d94a8256c9b1ae61b1711519762b7292cd692cabaa4b3f57d4d0b32ecc3358c351abf11a5a6a19ebea8e5bca437d365dcd64301) (br 173 (k 8 16 0x13f88a9a9492953d45536ea9aa8c26c5f6f851a6edf67093cc53f8894d504812762a8ca1acd12d427264d6de5bca3539094b5155ecbe1b95d4b69e6bcbcb098653ee22f7614fca1605516487b0d6b75fd2f70a62ae8584c57e93fbaca55f2e2afce54d2829c9fb2f064a8e7293c761a12664a8f2914794a4ea2df49cdc428b3994d7c1fa66ca5459ca4f65129a3d349ca6341116264a7c7966bdcbe1213aa363486a4b6919270b1e2a3069324b410fd2f6536517594dc45d589949455854192df4bed7c94d34928c335dfa9c8ce6faff478081ba8d2f334bb17614eb52ccbb3587b198672e8cf5199a9b0f25d99a358672a493335365f0be28d36448bb4bd4e515696898ac310d5756aa2c9e234b) (br 177 (k 7 16 0x4d5fabf88a94aa35fe225b93d255bf8b4bcc4a6a37e8e888cf97dec5b9bebb29a648dfa394d5b9293855f534a2abf099c9315341669fe3d7d51e525ea9b017e9614e461d34a692ac986a2a192aebf5158e886ce5291be47ecc3d61d4513f14d4ed193980ada9ba8c48ad2c395da2b34bfa6eb696dcdc862257467a9a98c24528e1a6c345c55d988b367c4490c565f4b) (br 165 (br 136 (k 8 15 0x109484474be519ec66aec5d8be8e9ac5b9be1ccd611e733decc5392c5b95a628730965326267d154e31cb7478a329c6f8b16a48a8a638b5244c7514d62ccb72ec6631c8211e9bad4c7278b531d45344ba62a424859b270d62124c9ac5317d5a132ad4781badd2f28c33d465ba5e4b2ed4e4858ac327e28ccd4849fa1aae8661f4ba1d54666a42530df298665bc672ea426689f3a24a80a6eb6937d99e480952a32026b34880aba3d98b4d192b333c4965280a8262abb31a296d29c9b94eb6a02a3202b794633486e29b) (k 8 16 0x4ddc33927eb4d445c67e67ad2a6b0a4cca4b4aa29fb25315744ded267b0a4a662529922632992a72515372a298ac29baa65170b29a68b7172df2da66a9b39a08930e661b3c6dcc32673f4d0cf949133197c240c99fbf45992b619497157e724f43f54e3f52a1a5729bca69a4a541584519bf398e8c923aa5089618c5cfd365f0d27256a4a1af2f4e54d4754628298b1b2f494da27292a5ec93858e28f395852f90c54c7afa3f4969fb611fabaad37d94833e837d2fb5357c469c2939293f0a2e3f5a96adb415955f9c86bca494df463e5293a68c710a1734118f4d4a51e5355d3dc944c54d0ec67a9a9b478b4973295954d3d8cefd035ecf26515866ba4339099384bd929fa9ca437f0c54d921938569acc522c9b274b925ca961b7e8f01)) (k 8 16 0x49511212cd0fd4fe426b59c954f409daf33d364a5450a34d8f36711298a2aaea5aa2b344d5fa88c8445509929fa8888b3396e6bc988ab348897321939113f480a2a67b7e7f8b4bc84a8a9aa7e86a2a0c9a0c5509928b9d1d357e98318b21336222cc86b3d1535e5e19315225094a53f4d451a6afd24266c445748567a2a6bcbcd77b2524694a3f4398ca86a1280972df1c2b7908598662092a454f2df0ad6fb394d4fd159e9112dd9abb)))))))
(br 97
(br 153 (br 136 (k 8 18 0x1672873f2cc70b1c4313c5b37ca19fa4ca8c4c99e2a27ed349921ccf518a6a6a8f384cf6fc54f6e35e3f76d3b264565e535374e4cf98f5118a8ca6b412de6391ed62a36bcda2c478ee2c33f50d4d1c2c74ded67b25e33c529ed1e28cdf1ed7e53859cf69d5155314554ce65b22cc75996763ca3146d3edc4bb995115a53b84fd2ba7092cd62c2a2accc7a1d2c4190e598d733c875354628c1b12c979ecfe1fd7710ea30fd6b2dea9cbd175b1163354ba28dfa98e1116cf4e8ad3858ebb) (k 8 19 0xcd2829db7d4324a0e14aa965f96252b7c8ca8ca5d0e822653961452cde49941496faf92969a12537d0e58d9c45b16bf1766fabf219a985304dd5344e919a99724e48b63d6c90d2e5e5348129aa54d4b39676b9dc0453dbea1c74aea429f88ca432f37ea6232df28cad4e5254e8c14e52537e6e19319234e16388b52d1f150b3294d7304dd9a8b9585394c63a17d5ececc913a47c7632fd25ea989ecbcad496fa296a2a2a9eab72f4e543b293b4fe9a14b97a73510b9326731930a59d0e822a431c632ce8343495f309)) (br 165 (k 8 14 0x38571305514c4504bb1eca75b8a337d69486a2193855bca97e8486525ce8d6754ebf093e4708c79798231e9a31e731516e848b99c8aac5470d365e2733f535fb0d3164c98aaf8a3375154088d26d5f529a359cb357ed612e7b5fd6b1664db7e8f0115b5a53f193090cabebf4bd9486496e84ca69a2f4e159437903295355d808d3ad7692cc9c95aa6b1d01a09394a54d5a521243097c82e6724fd712f652fd3e63a0d7a316c273464f09733cee359cc3b8d64de3cb68b6a0936b30b12750d4a497c18a33f4caedcfc5c53f3e4da8eb1619a6d15d1d4d8f925ea0e2c7ec74d6c7332449ba6293631edaa0aee2343) (br 169 (k 7 12 0x5fca32a2a29fa84a6c41aec7e9834f5f29a82535b51b56638e78388cfc1ad8e6f8a34beb62da5ea8284a1ab5c84cd2133d5ddbc304b728c90a1286dbd764242de127edbd8e26b4d49490bf67e57551040b86fa5296f152bafd0baa6ea2202d2a6c735b8ad7e966a1c25bf3b) (br 173 (k 8 15 0x7b07d4d8d6a3139534fd2db7526f2fdb909534fdd19454dece4258f632ce25e66c54f9514fd4258f6f05bd8d6fba8518f65bd8ecebb13230697ce4a3aba9ad1551809f251498ae29cbf5192e297d4612326cfcdd6f2cc4d8dac78ab7c474a31c3672c5fa262b0bf5518496f8a8a899b3986cfc9fa8a88892c2551515392129ce8ca398cb32533fba9754457e4dc86b1e21a7cb1d478714564e525f593554f9b2ad612588a8cbf8ecff0618efd42496ac6df5be5f43) (br 157 (k 8 19 0x80a2c5bb4ebfd9c26f3e4df462fc530ec7e939515213f53629a5ea19290ff37d19dd4613629a8697b46a3304b74b8b726cd18ee535374da8c974582fc76b9936a3b3d8cb305dae4c92c5fa2da7e9729b1766b1f54660a2a29b0d3e425e3fb25395bc542e9026495a4556f09b785696e51c25193e45195b0db1b1c1675b9196870aae9192e8dd40a8e9ad142e49b5197e97ce55129ea8c86027c8a2a8eaabf429706a68f6a09295074ab72ba4bd3d48482158af5117b190b358d6e68ed64868f43848fd8e838519d191945cdc2dd6270b1e2adf2eab589528cb1485fa12958a6290bf551848a0aa268a4339242fd868c28a23eb1d6f4362b3f) (k 7 13 0xc712ede734fc1dd8e3797e4467e5b0bd33d8e259119fa8c62f1e12e67a8c5195a5b0bd9ea436364d8e5bd635991d4d5119f8557065ecfd63306970c72db6e60e7ed5856b1b7f369b13f3fac64b844cfcc71dd4615d4e6c6518e6d5b1c63a5c88a6a90cfed67b0b1a8abac3ac69ca8a9f99b6ac5ca1a7717727adf932df8f172c728294a8edf4fe4227f092529fc44a0c359a5753f28ea0c351d3f67abb))))))
(br 153 (br 81 (k 7 17 0x9d2e4c70cf2e4d14e98e7b0fd4e9523f4a94798e8b0cf2fcd135d3a3457263d6ccf8a298e46953114550960e9e6bd2c514e618d3a344a95c9094d58f3b11142501090c453524dae5f97a6699e6fd4ce619eb58f6a9b3e988d7114766e2cc7eb5cbf2f444b353a23309474398b3b195f534cfa790f11233154058e23254a8709474fd40572bb) (br 73 (k 7 12 0xd13d8d62da744aa026f8f68f2e437ca190b7b23e4ead8376234b4269eb190917ea5ab7273db1c88a3233cc52fd3a24eb1b058e8b0df1ed431968a8e8df1ec292229a8f6ad2228aa035d4e9015c814ed61c686598ce1ccf711222589127ca3a3e62a8cb7d8ebb) (br 69 (k 7 14 0x2f72f88a9aa0a6a9d8c13f433c4429d8a5f9ae67cbea6730e12151d7e8cf344c5386224bcfd495114c92f484953d95a9d222234a556982c72329a901628c5a58476f615b3cc1314c97e89954a3c504b1a4e3f51133d4c5ad3b9388e53222679ece6505351114d4ce19f113d9ce8a07104d5d679c24cc444cc943851d148d73587ec9bf4ad1ba7b4e83994a58ed652c875acce3dc4492a6a88ab58ebb) (k 8 15 0x6fc450906fc9e76158df358c5514dd2f4d13d8ad1acb69d0c12f60284ae45844ad4d450c66f96e4e2e54552cf68f0bf346a65c8a9304629ba5e9a29d1fa84ae488a13453d8306a65ca8b2776cb58c6274b9514f6344d79f2234f35e964550924a425736b1a25fa949ecd676731273db3625eb3a431142501b1a9e40509ad92714b0153e9614a64c55099db1c4954d14b3b04ea94b16f9334105fa94b1485be608c756cd6028e85ccd5192728ca631d7e94d494a69416fa4b372b4475be56a4a9d1be56b1e2a494ad192fd50c50d5b41849635454d1554b67c6b29a9fcc457ccf5f8cf58a9666d14a0ada5355f384a6282d7314ce6fd4c2c4872b443d2d212fd9e4858a2654366a743b9664187f20ca62c4bf4854b5acce52e864854b6f84fac6c93d94b56b1e22bb)))) (k 8 18 0x30ab8abb4b21c9559cb28bd5ba825285fd05af2f44d8a25fb3c5b8a2cd588df5ac59d1ca5448b1295725484db3cdf2dd321fa5ba9a92cf420b169eafcafd9c5cd2d930917a648baa8c951325cc85fb19141475474a466899a5b24ad9c854ce56e19a64a8c62adcada18cf384a727aa5b24d7315fb0d2861bec7317471be4ca94c984a3af91415b87328c5296f53166a98c651b1c5197e9d6f864b365f8fac726270cdc848fa9d92982192a319290c3673151be6282fcb7374c5a99cd454a46b98a9d2e6425acb71824c99ea314d6315f94972b3109b1d4ece3f467c94df1729b8a651dac4ea6e5ca969701)))))
(br 109
(br 138 (k 7 13 0x1630fe6f8c5324c749911a98dfb19a644484a327cb7cb74957f5b13b5bac656a4a6f8df42458a2298ccc5e9a6ab1229d436b6b3094d6c89888a52f4cd226122ac9d4a488a633354899a83294359221b631beb3bfb2c17e6b65c5faeccba992557463ada96576c6485a637cbf4945f9becb99cdc42563979969292642525ad92532e76293114bd2532e66d7) (br 134 (k 8 18 0x59c451d35c1395aa9e2cdbf5b5e4addbe220c9adadebcc44b9a68c99da3ac50b38894a9da9a2b71d5ca135115a5f9ae17e59a62c94858b4726290a133d2229d1fa4be429899256d5188ac437cb1444fd4d9ae242c5444ad324b15989b35d2f192b3d093726cd722256962b3c2832566418df20cb365a6e6bd6cadd0cf62d5090b734eb6a1d3c84a9fa1163854b84cad4ad12ea3b24b94244cd8444966b15469a2d4df465093266329) (br 132 (k 8 16 0x15b52c732b6b3283430d7adaaaa994151d875568625d662f4b91dd4f2ccd72a6a1b2d125555334c56d4daaa8343141a1aab3b358a5d3d3150ceb290cb35d1920c53ad89493da0b36c3a768650ea67f050d965997eb527a6b93a69aa4cd0b365ae65293262a1aaa262a1b2cb335d2632cd73f8ad8a5a1b2cd73e45fb3ea3acd3b332821fa929be5bcc4a1a4a88be47ea66a55f8bd14abf4d8df1fa929bebf2dcb9325662524eaddaeb12f67eaaa37e828c86fca56f54c731beb909d6fd3d66252fd44429529a1966df5f8889625bca45ba742dd5e5faadaebb) (br 158 (k 0 0 0x0) (br 136 (br 153 (k 7 12 0x5d8f6d3b3e9f0bb4f98e55d7d4f37c495755255d2895b3d9babf1625d93a4bd5f4c65218adf55e9e1329d31298ca4aba1acc5a91227cbf628ab1cd76d715a6e8df1cd66132dd2cd3a2cd1264829d34b327552cb) (k 8 15 0x35cbf2cc5997e9ba742a6bace5195089d549921675b54ca0d0d6351065d3d37b28a794da0d968628343bd855a5ea8d0ed64c44becb43b19432634f126cb4de9613e9f97f6b08b1fc9b27cbf4996669a6eb516635cbf1564494d165dd3c32cb3a293a54e6edfadb1456d7baa8d31ce6e52537b195b29a98a4cbba596155531534b1324a588152e868ca66f234d534582ecd33256ab3286adb5c58afc8bc39832f65dacc2cd6e31d9697d4c65a5e4bd57add8c59545536fa8caab430bb59a6e56d974ba78ad956cb53c26cbb2feb7830589aeb62d4b198acc4d966d30499a69bada9e15621d6d9659d8c6597e59d4dbf29)) (k 6 15 0x616c2c0902b8ca42cec2b8ce5412852109950459b258a2a42667e3692e59a8298b14599bac9226522cd21504dd4c5760bf31d2d5696f2916e2cdbebb1435696ec57cc64b1))))))
(br 105
(br 138 (k 8 16 0x32d9b530cba9cbd3d22265a5ea78f992d2c4de4a888a7d2d96345be14954e22929bf3756c889524489d68b2cd76693b4767a50488a838517327566d1996ada9f5d29f8f2b75397ccc196cd4bea61ae53d96cd4f4a7cbe665b15a65a22438cb9e9112b48f129709a2cb97b1c9794f6584ccbd414949bc4696505371794fd96a7a1a9bd2ed6444b74bec637d011c268a02cb2dcc5941658869f5674f16e659be80cdea64be7721) (br 128 (k 7 18 0xa0a53191bea19359293f19ebf9bf7319e57a7ea1d6c6fa7e47b2c67cdc6799647a6e25286bf8cf4feb69b8ccad88f4fd969b9044feb6b9a8647a6e4f13f568b5346ba5d1664793f23d962bccf9ba1e224ad2c4e45dadcdf4edf216f7353cd716e9c93f65af68e37cb79a8cb37e532126a94929594f94d53b4ce433d) (br 132 (k 7 17 0x29655d0d5b11ea7a5e4fb2cd72fa56e8e9a9218882b53d336624bb2c65a3cada6cd7498d715e6fd6c90d0c57cdcae5f5474d51116e56a4cc256cc2d2d43136419966bab693358f913288a24eb291964f931908d753c6f5bc9f5aaec5983ea52b3a5a760f72f1ac874454bad88f9b95352cb3244c748536cf) (k 8 19 0xcf4f45b8d1659376f8688cb64d2eb62d4b9384c93454fa1ca422c6f5d9126295a67cec4587d5998f1dc63cfe8647855b7c8f659299b86fca5471beafccccf3c8b34dccb2092928693314cf2787924aaaa65294dcc92e8d1244df0922d8da48b14314f698ccc9f92e9d13264aec47b3d9a54ccb19632ccf49d2d0e61cdf2862cccb4fe962d557adb144a6e641a86b5b26ada7450eb7330b6d2d6625286aceb6cf9795151c5992f29286bba6e92ccc59b3e43112522dd766294b2ecc5ad8c59d99e15ba498e86a6f4b292998f233e5f432672188c74a9a7666867ccc12959cceb6bfcbc4fb063baa69f9291673331e5f4388a431913b599ae5ad1e13b59cbdbe4bd219296e0a9a5a862d73351e5eb326d7f062ace5e66d6c484bfa7f4b628cd67cdc2ac89284a94858a5db5e22f9))))
(br 101
(br 161
(k 8 17 0x28264d2d2114b4f5c2a8a629ca4237c99484b93265209749a6264ca497b3da30d051d669899f2f6f92fae97e66a427ec645058a999760c64b89e4a45f2748f2ed66cf5fd4f252ad99e5dcfe9625299d2d7e5054f324b2aa2a79a32914a949baadccc9f92e3fb3e5e125b7b3cc5273332fa9caaaa29bb292535190c44a0a7e1322badc83444324bf1ba9e17ea7ad4df3f521a5aaa1beb34c6829307949a22899485569a649324bccd48652930dda092188a529d9993d4854b2fd77092aa57531a0a76505294c53f56cbaa5a5ad25ad98225d9e9fc665e50529a58dd4c52f4ec679ba9fca64217c8f5fd4f4fc6e9259fab698cbe2301)
(br 153
(br 128 (k 7 16 0x5eb7435c44a523d55305314950927715282949c2374c5ae6a7ab6afdb622a2a4a37529848aaaf51130aaad056d8acbc2ace157d3188a829495b30429622dd97a4a5e92f8a82f56d5265f4154d2984dd4a095594a6a2e6c7abf935dd312be5fa5e45d6d4f888bf2aa63cbd4f8ad2c264812e682708b39acf4afaa6978c127240b766a555353765321) (br 126 (k 6 16 0x375094ec56d554dd8567854956c7aa7494ddbeafa9f4b0ad304c92a4bb1529d88afd3d17a5c94918b6153e2298c852514d12e9eada4b1d1ba8488f4c5555f9412364319) (br 132 (k 7 17 0xdd4f4496a6a795234f535de9207e148d62ad26ca98a72244a9a8c442b4cd52e234d14a40a42bd2422956b56eca408b35553258551a6cec54ecabcaa2a6a72534819ba6229b7daaca4888ea5297a2f43f2b53233d7724ca54c502534b35cd04b987e2a902a9b243353d52d292eeb6324bd2b59e2a2a0cf4cdbba9b35) (br 92 (k 0 0 0x0) (k 8 19 0xa5d254a4ca6f412929bb2432537a0b84a38ab2a4b36893770993290c994a7b312b698a6e576c2275ba22529638988a52ecb32aeb69bb7c3c95622d1e9bb3d5f53ca7aa6960fe5d93b4953c5757754e92a79f525153a4a9f7914a6099254a3ca491552ea6aecc57e07f8aaac8aa64c13141f556628f69d13260ab45254f8aa62a92ed9a29e62b04a7b3c5999edd19e13b494a4c96ed8515272275532ae923fd6c33cd7a493264c965f1113b51d32bca921ba5fb465258d4b14bb2ac77319a6ea974f0cd5b57da4af2408a533d336129294a73372932588c84a68992a5393262252cbf5766e446b6929412a4c99ec7453d6647a62274a52b4a925270985a0c565e2aca52a49d5f854c4460d04bd669413864319)))))
(br 169 (br 167 (k 0 0 0x0) (k 8 19 0x4dcd72be6f9ae9b9354dd9e14a9a966cfcb973b7c842cce63f91617eb6b78b370c45dec7f2af2e6bcbc3262a8ca1abf3349f97e18f2f4058b37d3f2fe8e23cae1934fe02a8a8f1129292bf5292530d424479495fc552610d6f97d8b10e49afd5f5d8bdaaec58c95fc54fd2622ccab37f1623d2fddc259e64cc9d1d731ac8ab3c5d99e5f31667aff46424978c71522267a128ad248ac9452a2a97ae70dcb92517709435ae2fd3f2ecdf26acf14e6f4b)) (br 165 (br 89 (k 8 16 0x4d52908f5154731cbb13aa695a649a329498931ac94d6d4733cbb3e8d1304af99e70a8a791775568a47a64891becc9a3298087925553110a90f2449530128b5b292a6ac298b2a6fa9f2988a4afd152242a6e25792a549b092f29242b3d5650557486524a58f151114d53a45452a229ab3d56404bb5c8fd444bd19f35176c92de530917667a4aada8e1934f5262a4a4a7d6d257ec742dc97abe1dc5f5fdbe47a4e522be5f4bc8f22c499c254972df62898a432f4ed4723e2a37d770d) (br 177 (k 7 14 0x1e62280b1a8e84bca4bb3156d86ad486a1221b8d458b613c5d3352e9113f33c8b499772109522f1e33d5b27b6e9f8b62fd76fd0bb8892156e02c7045a4e422e48b2ac634897d4358f4fdfa430b731d760df949770d2b6a8a8e5dc443f52194c2488c052624e2a530c7635218884aa8f117e8a6a4c4992e5f93652956cf29a9faee124dd3d8e929314bb86897a7f212462a73) (k 8 18 0x5acab2d6978d731cb79f97f4765c5290e51e7ec7a9ebb131889fac2a028ea2acf094decb094f94cfc94b1e2232f298495b4963a1166fa1329868cf23d4f5fc9f97e63d6e2a22a8689f8f08b61cdf0ef4ea3b1f7b1c25492f51ec25c9474be1a283615955b4bd7753e533f1298892986a2ac7b989f956bd9165f0c7adb7cbf33c8f35c88a1a80a2b7f2d79719f61cdf253475dd6b9f90d4558e4bef773e988a93f67d3dc71a79faf66f98f5b0ee63a2adbe2d9710d4a4bfb166fcbd8f9faf6445152e50d4a58f73e18cf19f4f35c37ef663a2b5b65c4550d13f1e116a7d6ef663dcf6615f4e98e53d5f94a8eb5c4494c251d05698edf23e530d0da63c5451d354753a4792f4561a4450142515475213f652405724451563dcf4693))) (k 8 16 0x12f4fc4d4b73fade8b33c5855fb799f7b18b9f98ebb115dd8cf57cdf278d74a8a399fbb19e4f909154650d668cf4646fc55015f8869ae62d6d6f33e5e2028ea2bbb13c65d4733f7627c848aa1acd2b6b799f2f219551770d3148a956d72025fa5f7f4dca76316f908a399f21b190e107015f99b9321a8a8bf21aaacbefe4250d22a92a1280afc2a26b24a7d316028ea1286a2b2121286a2b2f0c78a99e6ecf6e60a3dcd8b9f901435153f9be67c848717355602bfc99cc849475fd970d621a8e5dac69f09fb793cdf0a54d54768f16b1b3e422e6c59aecf11542576b1a7c8eb7e7a5ed730e62189e63916b1dbc17c8bb99ae6fb3c4351540529459be63d6e5eb3)))))
(br 153
(br 85
(br 89 (br 132 (k 5 13 0xe38be47a9e2c4ad294a15f82fa9f2f4f4b12feb6cf17e5496ad72f4b9116d10a7cbcbf33d5ac7) (br 138 (k 7 15 0x9291d6fa5e9d92f31e965f27c97a229289e6fa3c438c74a91e9e921979212553dd5929a5d3c4aa7a4f52f12197d3ef69debc6095a888bd6f98f971a25e8c14785891ec131cbd6f9c712f338af4f1168f67e2c3177352d534ee9294a3254afc9494a37e22b5d6cd7) (br 128 (k 6 14 0x1826f98e47cbcd72fc2f8c76f93e4bd5b5f8ee1a25f9bf5b6af5e18edf27cbfcb84756c872fc9fc58d16b91e11f2f27e87114f4173353e529b9a8721) (br 158 (k 0 0 0x0) (br 136 (k 8 19 0xdd2c52106722d8a639ba6791e988c131d1d37531a7d2c929255252fb9afc34e47abb2f2fd47a4a3219e6098a5fcbcc72e6bea96df23e9f7b2336b08f61d57a7a320875b4df31d5d97d2437c8f33e92b1e3d5f4946798e5f8896f91f4fbdebc4bcb152d9e3151e4f890962cf08b6793add30437ccf49aaec2b1cc5a7861d4797d246ed3d7f8b1a22c58253d6d6298f9705aded6b0cf4b60d21679a260890d258a2d8a7af72f52cbf3458f43039b3cce459525a9a2d70cf5897e35cd11161586742b3c679c26e9ae6893c5b978c133cbf57e9608597a9658b3cc12fdbf5b) (k 4 6 0x4945292f21d21295f319)))))) (k 7 15 0x1fc4455bab8ce6fad65288898db731c77a1a0c5155f52d2154e228e9b703d94c7d88a129f31c5b62353ad8c7b989318cc714188a2b536f81993e4df6e4198ea9c4488c851d2a6a394b192324faa6fdab8bd93e63c44df42686bf19eb7a9e578bf2bd531dd7bb58bf17caf54c6bab97b53e86d7))
(br 73
(br 89 (br 107 (k 2 3 0x7ea7529) (br 161 (k 5 10 0x5743dab65d97e90c6427529a598eb59764beb7112430118f09) (br 167 (k 5 9 0x9789eb14d66731cdf12f4962a274609acc74762284d2c2b468e4e523453a63a2c474fd465bebb) (br 95 (k 3 6 0x88a12c74a46fa748f) (k 8 19 0xa599fadcbc4c9c256d7b4f5212559e5d9a22b72f344df94aa612a4396297c468a4bcd1425725f05cb14c13265e639196f93e7709e639be4f8bb344979a26fca5532e4bfa3094972344c1358b663cbc874f4b1ad86499e63ade57d6d16d595b5debc2b7291769d31e222b664ad65c9832f486328ea13970d133cc72bc874f6b65d8274b9338de609a263cbcd7abc0ca7b3397663a96cf27c8e2b71118263a431947509cb8c737d6f27cef8b19e5788ca2ac71744f2bcf68f))))) (k 5 8 0x172636dd8f1dc6fb1c284b1305be3d84ec451942686bf0ce29a86d7))
(br 89 (br 138 (k 6 14 0x7b22c6e91e6fa9292a2256a74384fa8097ec724a9ddbc5565f2928e97b564657bc19112ab2fa989497edf253575d91d4a45de0e974f14a8899294d6cd7) (br 142 (k 4 8 0x94aa32f252fd0cf1acc53453a63c453d) (br 140 (k 7 19 0x3254353c6789660a9eb9842541b2a4a9cadaa3abab1abf7b3d9611ad4335ed6222a9ad652b3c88ad6c5304c92e4c7ad8a55acc919e60b5e772f15b6299e5db06a7a1c9499e4798e4ea0284afc7c9417ea0321) (br 132 (k 6 13 0x5897ead4ea52a9ab6cf2e423d62c909d4ca22569474d652d713a47a22d112f56d4f50d5a22d1ec7) (k 8 19 0x4a463a537350c678960b098eaecbd473dd26f6d5819cc7edcf7490f6630f95de926798e4ba58c74a576b589d17ec723e4a52c8f58529988b0b0ea095e63ad72f16cb14842db939795e5f84ea522b8e6639ecab8f62198e8f2fd9f4b19ed793e274c75fa42bba197b60d7d2c6bdafb5316d5f5736f921a18c1abaec5956d57f267cb0698d2e9e2ed296b8318ae2e656b0b2f3daa7291432c49f2fc8b679a24bcbf62a76b711))))) (k 7 16 0x10947417d8e2752966a43110df0ad679be83a0866a9711484fd2e519b2862a4311afaa615a66a97114569a465a1444c99493d8ecdc67ab69283d9bea79cc3d9bac7276225ad5b53cdf8c86393b11486020f7112b4c137e2a31d6b8486393b11306baa431925309a1afc458ee9a94a889535ec77b584c95b29276ae18db71de86d7))))
(k 7 13 0x33c9fb5c3fabe67cdc92982bf16266a42c18ee465aea58c137d7f6326e6b97e4650d2ded721abfab8bf6fd4c4251d465be5ce4a22a62a1b7354c6fd8e6e7321231d298aa1a60867bf4ad17f3930484a2a8ea32dfb98c12c486cf4465be60afeb646515435aeb32128686fc25254051d9e8f24050d426421bf09435624250d66860acd531fc80aa6cf1323d9825ba7c8ca12df3586fa4a64c251d4357f43)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, false), (141, false), (135, false), (139, false), (145, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 146 = 0 := hmem (146, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, false), (141, false), (135, false), (139, false), (145, false), (125, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, false), (137, false), (141, false), (135, false), (139, false), (145, false), (125, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 146 = 1 := hmem (146, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 1 := hmem (126, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4.main
