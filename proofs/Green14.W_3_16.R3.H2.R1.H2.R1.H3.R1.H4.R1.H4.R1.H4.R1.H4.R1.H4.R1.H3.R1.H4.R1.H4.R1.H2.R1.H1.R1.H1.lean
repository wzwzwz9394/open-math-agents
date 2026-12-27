import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1` (p = 115).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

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
    ClosedState 115 238 (0x20000c0040000000000000000000000000, 0x8700000000000000000000000000000) ∧
    ClosedState 115 238 (0x20000c0000010000000000000000000000, 0x8700040000000000000000000000000) ∧
    ClosedState 115 238 (0x220000c0000000000000000000000000000, 0x8700040010000000000000000000000) ∧
    ClosedState 115 238 (0x20000c2000000000000000000000000000, 0x20008700040010000000000000000000000) ∧
    ClosedState 115 238 (0x20000c0000000200000000000000000000, 0x20008702040010000000000000000000000) ∧
    ClosedState 115 238 (0x20000c0000000000000000000000000000, 0x20008702040010200000000000000000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (br 136
(br 100
(br 110 (k 5 8 0x4d66e731945190a4c963293fc94c6c1bd334a94289922c7) (k 8 19 0x92af2b59168d1e48506a8a8f68399e6d93e5191541d6e99244a905124d32608b14891a41d0d23552a708557976548511b449a5d0733cc1539f484aae93a2a9fa362378b5e48dc7c9ca370d53a0c0bb214be36a2a83a643aa5d6e679b64f92524c992ed46146bb538a727cbb24d1b6098e2dca70e5a15452945552952caa8a2a589454356d13f6520e8d5f6be31d0dcaa6a20e60d7c5a24a8a98ee24d5515951509f31ecb5f288589944db1c539629cc359e5750d505792a686a369cd9492c5532a1))
(br 88
(k 8 18 0x374c141c1c485304f221dfe28d564e8d1638a13149b29c7235cc526cd129c92284d7314d10e2609e4b369083ace6bccd47504a2d0e4a9f95331d6f52e6e29d334550f958cf536468dd6499a6e1564edd682b6abacc833cc192ccd234feb22b2ce943258aa1a8d846e14c10a191a4a5593b6918a8dd668a54d995843c91a50d1449d43ccaac95d6495a3e4ae4e9fde51ba6a644949d47cc7678ab31d1b4b9750e68dd352591850acf3729cd78ac244895626c7a1a299a12acd3551694ca1c535304f246aa49f94e8a92e12e8d13614af2794c8d14294622a795692746d2529e6bc55bb29)
(br 96
(k 8 18 0x95284cb14f41e66a591f50e7e4fd4f44d3527ea5c7c89c8d25a289aa4b4552d15cc867ccc91a573f45716465354aefa47cd744ccbb79cc5b94665a8a54a042655e5b99e4cd4b538a712a509ac812b54628c9f49d962849514373132678a44fd1cad5dcdc2668b53893a4d6e29c935788a96ed724aa747c935d946ff2664cc5095b3741892a0d37a188ca8ac51346e9d5518992b454a2c960e13f3325d0f49d9620e65ccd5725c42a6b0f52d4eab26a9c9966b93335e869388ca2a9ccce6e13f49d43bc9534d465395163f1b)
(br 104
(k 8 19 0x9321c592544d9ae254522548b28a64439154ca844d9465946eca51511639906699d4289ba934c851ca4995a55d565255052ab71261a649946992556ea70f6389325a44943c7f24ca35baa48d9463fa1e1427b256a7a6e6bc549aa4b0757aac57a369384a9f8925671a2bd3fb48af09983aae66284da87b1493a3687899a4e9c9fd4f43c3fadd322ad264392a4d83fa653e4550d50c8db75074e8dd4e51b4550743d46264792349d434a35387d50d0d54b2c375155593e4298a4e9465095ec7)
(br 84
(k 7 12 0x439c48d1422ca1aa19367b136991b64d93342499499463f99169439115195f54ead09927c69205a53cafa8cb2c0fe7d50d0d659ae4253650aac41cd732cad274a7a79610ea3093aa8c66ba47d4384adc579562b47b459374acd741d131c4878e655b2e661ec514a2712b54e51494a8a51694a2c6532c5)
(br 72
(k 7 16 0x4cc50c9335936992527d282a6a8a5e4714544d274f2c48a219eab8c855c65b994ab4a10a34399e10f358ea4594d56c7252c504b8da8ad05a51448d4c8992ae321474f49652b70996296e264515689932ca322ab7232ad948ad24cf2a7)
(br 64
(k 7 16 0x72658c23a93a6294610d27707231b4975b956585798ad04456823aee448d15a0a53a508ad056e496525052956b74274c89b45d569e41654d516228cf378fb391a44e9e48ac2436a2a995681ca2a3ece44922b09025b2a2a992122ca755e4e4492658aa1)
(br 60
(k 7 13 0x4e9ec209064d8fa4a84a61a8d8e69b5d9ba185420fe4a4753692b4dd334960e3da2a4baed4e9929a16a3686979684c24e6ca31a92a8a86e45cd46652054350e25d0b53a1c5791f62a5e5654549d43c6d50ab4c7)
(br 56 (k 7 14 0x7b24c8718f0916429c4ec25764255e8d11b19176638bb629a48d88a9ccff46d0d5b91b4348498515508bb32d4616e51b2c834e8bb22a512747f93a7d24d4e504251847529a9ca83152730d3fc9d5794351541274294e5094655a25699a2a29e9b6911a50ce58a99) (br 52 (k 6 15 0x10f0971546d658fa6b88b4aadc65a7c208b23ea740a2cf4550755b142dd066b846a3329185154aaec27682d29ba4e632ad1765ba8c2b4aea8a8aa65765185195b155449d55822a1e992b58a2b58ea1) (br 76 (br 87 (k 6 12 0x2b633e6e928cf4ab5c1452b0744c3eb4aa091a8caf26ba1aa717918515a08614a63246a6c8cab40259bc8d274acab436ca4aca2aca27cdcff434c24acab3fe2aa1) (br 86 (k 6 12 0x4e420ac2436f2cc8c284d05b96943f92e3693add07f1b6723fd1b434c284a841747d4e98a9489f9168dc349d30a7319) (br 93 (k 7 13 0x12a410f606230a54a73692e8d19633d2a53a1a6469a8a929a29919c9446ba3e539794552a628c54dd041b44a8e6ca2e684a374d5750d4954530892a9c9b41d2b8a9154cc255054562a846591b4fcbe1d5ad1a923288bacfcda4fcd73d82d1ed2e26d9f19) (br 98 (k 5 8 0x33d1541ca2a1e970e68da1e43d2ea722c55a845068a24a1eb7) (k 6 19 0x936e9f44995645a544dd9f044fe308288be3092a7f1ec7d36926438ab4bb2c1cc8b5ba6ccf1364a83faad9667a7c1a87f25c872c875375193e9069d21e20c83a556e4da8c43c7f34ca35ba9ca1))))) (k 6 13 0x11a6786d19f19165093daec3698a2ca3284aacc721246a7214a323148d248469ec724248aaf1566710a628ab2c8cf071568d98e35a8c185b154632148b2ad))))))))))))
(br 132
(br 101 (k 7 18 0x2fab9272a9272bd264dd1325c97a1ba4ba7f294e5252f503611295497a2f5355c93f4d4bd40d445c879374b94e532409c42757aaa894956416a4948d35ad3336c9393a1f6106d28ae44ea2b19156310ae5c9764e8e687985329a84f57256a64e249cdd14343d732340d0415735534ea2ad02d1) (br 141 (k 6 12 0x27e43c9f1bd3618e9b5dcbe13f63a6cd63bd0c4fabe31d33266bb9fcdc878de4553e9f93f34d5bbfae627c6f28c99cfe6ea705b96c6d4fa6648d3387b5c2f542c893d4a56225d7bb09a31f) (br 86 (k 6 10 0x4e5254540bab6a749cc5445a0844ae4aba6a641e57d40932264815f683290b9284ab31e9aa19355349aa864ab1) (br 91 (k 7 19 0x9521e23eb96a49192e9fe446e92e8aa3f611af3950d19084312aea1a1e61a094159491a4a8cae49d38a64a0aaa48d3524739495728111f4dcfb5c891d0d254a875264572ec931853653b244a8c238902a912a548ba2eb294951a3753f455024a48143d23ac9239ab442e4d726e46538a78a89b4552eb1) (k 8 16 0xaf19c7b0a71ecfe33ad62ddec26e8229ce250d5cb0a873323e9b9336353f4f6529aa3252e464651348d1f1555050253ca4d19c899ca53d4644094e389a339ba92354d3711f5c9a339b58a19a3291a31543c9cc6467c7ec248d13102a0ca494a668b87b2255e639567d92389d0eae505293442c7122ad2eaed0e9aa3162539565d9726493729cfb069205126ed0ca6e1453a4c7d5183291ab132429cb958882375a23ea8cba2ec26d46b12f4ce27667cd4588a22e8d34d3888d1a45c98e4a97653b24bd3d85c93a71172468f2b114d5c956a1142aca053325)))))
(br 140
(br 148 (k 6 12 0x504ba8a0e7d3726d3254b2c1129165a8c2c24b922cb4cab496933b0ae24cd2da8a8343122b0912a897299c944fd154893f5154e4596192a671b) (br 100 (k 7 13 0x4dc5475224b90b92a2a0d0ce212f155854218eb9574a948a8c455424492aa09225c97150491585452e5322ed0b25122a0aa2546c225d234564a545799cadc43d5f65d7f5cd4e418136b38d225159b92558533a19618fc6c308ea29d3914e899f76139941565359b824c8bb3a6ea750c9ac7e36c1) (k 8 18 0x284b95447248af45848f9aea196165569629b95a71ac13a944585a111b2acb93a8721727528b066a50e2418471224910e66ad09745e9a446d729c87d224915e91543d1b50dc4274dd5c8c15e89d50d04286a346d7d50a3495272aa9454341065c95f232e97a6ea745c9ba752669c933c2aaa23e4d974aba7275a2a1ac528a9299e6e8dd24cb755a1b790499bac232d613753a2dc93559615561b15a0a6426696a773f454cf091a2a6165a4aa1d0467a2b710953092d0bb45628a72551b8a85d44b0462861454c522925ca8c546a85329aaa359)))
(br 148 (br 100 (k 6 9 0x48a6517505332565068650e9e34d7353adc4a94e4c87b2a21ca8e8a224995e4598ac944c891a7eb9224a9408a3390bb4968645a2e9994e4963f1b) (br 104 (k 7 17 0xaf2ad891564684b6269b9366babcac9267fa9ca929a49a2aab234c54cce44fca334d3249d0ac4851c8c4ad3262c56722af3f456ea4547b376c235c48e3e6ba9e959ad895ce9a1273fa1adc2e64659d4335e6616f67164d78ac9431e8655525538becfc63b763e6bc6c1fd6e4383fae53e1fd364e83fadc9b54946538b7274a363827d4f99a4edd46c2f93e8dc5556cb) (k 8 16 0x92408d25e956cb28c0fe612454eb713345d02ad13f48c8965a72245468d94329e659bd1b24733237171614cdba374f2a0c950222ecb28cb75e9514949f9473305137a2e9291f109022752530d04d2b91ba24b9f33f390a236864a1a2f3726c47d55a6996a1a4a61a09410892e8eb2d1454ce82b0d541ac620c8b730b75022874169425e7e99da499a86a2d54aac6c2e8eb2d4887f53d33075968a246a444d879568753e8ad1f5ba8154a64418ee5053626c9329ca3146b91763392e458ecab31c8ba824fe674356813c774caaf4126e8fd858723e9b9bc8b14645aaeb0d3c51a9ca7a83435b81765dc4a6453a8cc4aa2ad15a42a47331363396e28367568b26bc564a24b4322d174cca716ed7136374972254e92c7e36b1))) (br 156 (br 104 (k 6 12 0x5e5756b6824518a44e544e98a4b52325b15496825d594237152e8da429734d1412a62a639d45ba766f4c52e4513055647c790f4b8da5413acd42de6a4ca4a8d) (k 8 19 0xc10a4511824d9e49d1f41566594638d04722c8f226a86bed4f4cd255c93a811828953460af4a0a5a5061a29aa0cb5652831560a643e97a20e5c582bd5664a86844b066a40a8447cd71e43d4b569554a1182bd9aa2a4ca1aa92343eee29a9825e91a26682a8830422ab84a9998f511435e90b3d0de32aee2f5021bdfe8d98f150c1b2aa33543542284655bc29d2db8acb3746cc7434814489294e7ddc56125a28d44a8d0486a85720e2a19f6868fb4354531c637126acaab210acb610b63f98f5113242973411029ba1aa2a36638c75e97254a8536c9)) (k 8 18 0x49c928a335cab8396eb10c490aaaae5599a93592a1a8aa044494d5d55292a3406ac13c93a13e4992e4ab049b4097a305420c29eb046595b53ccb4dd8315053aac3e98aff30ab6d16f23153db4979205a32d1575ba870d4c822bad6564ac14d6b250c37533255e5591e418a9ade4f249543586b24b5154cb0562059d970f3ee86958818faa25a57d9eb0496aa20c20e503794f55160c94b1096a66a5d0d57585829296335434bd5cd049394e968488ca918f6b92f4691365ca04328aaa1254308958a8b92567a9921e9e9628522a4f5329a97ab792867c941bd464c96f2d4ce86284a72549594f2d45582c9))))))
  · exact (br 136
(br 99
(k 7 15 0xa633a36a194654ca336d1f371fe9f99e2dcc52b4ee2f9331cc94a4c9736d1f2b2ea628c65192650c7728cad5d9b71f266254ab24e4e49d2b4b8ad608a6ccd2724d1f52894a8d9f1315d214bb999495567e7e867cce268490944e3e5562a1fe89ccd093f65228444a530111e5ba4e4e1e45197455a3484a524490ead1569d92a1ab3)
(br 100
(k 8 14 0xff584a4ac2929753722b1b282fd43454d454dcff4370a2bcbb44c5da66578eede495414cc5ddae8618d0d574fd5488d3f50d1faa2a1b415dc7f83292aab7aceadaa287f8c6a2a375d674ba2ccbb6e91b7ea1a495495056d5155d2a29ba36b0a92a0a8a5d3f50d3ad7c44a2a599694d499d85855d5457e89a2344dc68538cb356358545499c95556e9495561b291374fc3292b296e9234d55147d297e9374a52b49e1acf)
(br 103
(br 134 (k 4 7 0x11f14e9b8b32d6568fcfc91d14b78cf27) (br 126 (k 5 7 0x51529253374d453966a1ccc9aa6f1f12980ade47ccf27) (k 8 17 0x50a149b1367115d25d164192759a3c4d51fae902a32e6ae91e4ba64149c4b7b2928bad16735312d6d65b523e59e7c7e4089b4b84d92a9d22a95a4e9aaac49527a485280d1561ae97449d562ec9b1aca3949336054b455271ad1e297331fcbb43ee623c95a4eab4b813656a085d93a6aab584aca1345ae83894a329745597651ad5412841a24eab4a45da1f73093aad615a4bb5d0e9454a5372ac55a6e9491e26dad32aaa28cbb2956a5d16884a2a93aacaca4f451765193729177371ed3425cbb3093224b09264a755ac214709564992ae8a28e6e29c3ca4a9d0f65228cb34788aa0e53a8c8326d02ad25614227d1e4194ea315d479422df071dece53a6e95a2c51916b32ba5693abb9992e2ecb39f84dd1e6b976899376f2929aa530124659a968999e4e14638932b7a761edd)))
(br 109 (k 6 13 0x11b2bc27d666b907a28fd948d79b95a47e3646d274ad292be1a1fa46a64509fa869d5297f91f41c83264af4eaeca0a6653a365a88aadca7459274ad3514e5aca4894b952c5) (br 93 (k 5 14 0x2ac0e24c9568925ca52cd1a0aaa392e55a374d2e87fa3655976ba2adba166ff2ad5a46e1ad7) (br 96 (k 6 15 0x49d569ba64892ea362909a652d4a0bf43d2b447a6e8d85062b3325cfd0994789744d5bbcc9d1b559015654326693bfc4fb128f1164baad6614e2f9d4552d4952056edd10e3fcad59a36d7) (br 110 (br 72 (k 0 0 0x0) (br 75 (k 0 0 0x0) (br 104 (k 6 19 0x16f2cd1e4f94e38947334fd1b1670f2668da7e879666715659b032726687b022ad467318457515519fc79146309563896eb51323891e9d) (k 0 0 0x0)))) (k 8 17 0x4ca5c56c550709139a1e0f50d5485ae8a99504a74b90f23d0d45acc455074594e29d2e54aac2150723d164d956af13651839917533fd66558650549b28426eb6b30735995e83946ab4e95f1d4ab675291e907146b3296da5756d268a32ccab08f1955e4d94628d5622ca3599769a41d2329451acd1a49d1b5061ad10af4494a838a7628d141d56b507545848acc9b22c854c87ea1a99a094e41d6a16652a0e8d574a0c35a2b711a1e8852ea1a569360ab26d5e3c9748d435a21757d28b0d5756a5989310f39acd6ed7))))))))
(br 132
(br 103 (k 7 15 0x2fead1c42b2ab4955a675ac49c7f157339298e8f046a7a569bc22eb2949749bc8e4a9911e63956159a2a6e55d2cb3a6e33ccc4f63e91a6a999570f92a8c539ae31d664d8c72cd5a4c89bd6425cc792c046745d47571294cd0f0c7289932514fb8a5292a7ac395631eb727598325674523d3d8fa6e24e8fa0c992bc8f4d8814cc3b2cca29cd3712e8f2ad4efd) (k 8 17 0x9989751a4f25051d0d1749d254d96653bf51b0fd59aec8d8a35eae4b714a599151269508f46a7a4eace4a11b15125506922cd3f43e66afd34899f65596757167435691f4dd354a55711f59c95155b89ba3c4ba9a9f94a93beca6a7e52c7c226eac5acdfa4dc2f94b1f8db1c2531b246caa53252eafa50c7ab6894a2a4b9672514b4346d1a1d436cea28943230a1214e61051e5c98eb314e599428d24628ad49aa82a57eb244d8979289b225325684bc941fefe8fa8b1b5d8855989b2acbb2256a17693a1e8dc8c39a52b35bb5c8aa4631d6623446acd3f13a46c8d152948a9665291b4d5185d454a528d231ae858d895294b522b3d04d94616a945f145552d69a0a34dae97443c5f28e466396652a356ed1))
(br 128
(br 146 (k 7 17 0x4b5270479576934a4e5651215a6f1749bc8c914c94515f4b94b3cb708143d2767af42ad7928a18d65296797ae12e412f454b5335d9335eb6c25e5617e3e479296785191f3315a1e51f5f59b1c4e91a1669d2d28d99842b02daabb692665a4b48d93b442b4bd639aec1) (br 148 (k 7 16 0x998cd7d25a99a8a491d53b0c531e8a22ca796a66ad49c344dd36cbb31e7e374db31cbb35eae18a5a98f43a28b393adc24d5959a460952b6fb4112e57a9d9e33d6a2bd6e2bd72504ab5d9415854d205355e95948dc2116c52dcbb6d88fc5cb5638a094ecf2ddbafd) (br 150 (k 7 16 0x264b515640b44b92ecdb31ca69b65d88963972ad1956253235cc73aa76bea6a34497374db35cbb31e9ab72669f92e578b94dcab205a26e9762bcbb679b66bc1c5995e9b956264a74dcab679025a8ab70945585372ac816e96e5c9766d8792d4892e58efd152a484798e55d36f2524a91ae8953855b14c735d4b9994d715ad685953f45d1faa6e25325a8a72a499d266ac1) (k 8 18 0xe10fd41e469da2693dc45b9827e9432dc63bf507bc8b21e4d241cfdc48c141cfd448d1315733526627f358ba26a5a1e26acf384db31cc57ed6417335315fa4c9354fd1347e0e5bd544ce5689887a969fde43f6f2691fb892249bac3591fab99ad34305239aa1e4f6569fa4f4912bac8eabea4eb886290758456b04679b663bf4f37916436cddbc9a4375918ba1e95d64b924f499ad143753f999592e66a177070a34ccaf36cb72f51e9b9024ebf53f9186bc8d3b4ce1e4cd43267071ba638c72d4f2fd958a2adc9fc1e3e26e6e98ec4bf64f41))))
(br 112
(br 148 (k 6 14 0x3445069a4cd2b0869be9b4145ca76797a5c88b62ab426a7a5ea6642933144b92f55b2508f20daf1b166578af4cc4d94f7d0a7be92c598975389f591169296a99c8d9e5c97afd) (br 126 (k 6 18 0x1252bca524a952b4ab1234c92352d3b4cd0f4b525ac891a2e93a5aac8e299b89894cd0f4951f5e469a8ac22aed2cf2d430532548e23b8d24493650aecbd2e42cd37ac972c7) (br 134 (k 5 7 0x31d1718a5cab4578a36797268a7f0718a63a931b) (br 138 (k 5 11 0x26429485ac91254cb4535123d2f45354118a6b9835999a570720f1b0baac9124697b25) (br 78 (k 0 0 0x0) (k 8 19 0x565454dcd72ecb90a6cad6b448b28f93314b7d95a48eba99d5caedfc479767fa6e638c7a6dae92dc82969abfd26d22af2b5b53715a5494b4956eb2133692a487d245998b592b6c2c11a25d98e2cd8256d0c6b98e28e6e2674952e868fc6c6885358279bc8bb17a0ea4d2d65a29b2d5f55ac10e649d1e55b3cd109347946c7a49890a3b04ea1696a41d1a2e8c12ed5aae97b49a88b6aba26a5acf2ccb535c51aec42b1c214b596b04adac83acb4ad2f5732514947d611e4b0da55960946ab8ad52e860c135cbb344c72d6923c90a216b25ccb45d14960972ad24ea498e5caf64b411492c2752d4c5295436094347e361a26798e3894683974c1112ac9346098e5caf64b3d))))))
(br 96
(k 8 16 0x1748d97928c932cd4e33e665acb412a2d5665a1d4912244d155596e96b251714edba2aa5a6794b352569ba4e918714f464566559ae2ecab6798e791231660eab93d43ec359061878a6becd7938ff91d24a28a77f91e5145aa3c6528cab6e8428ea2d6299e9911f5392aa19265d89521566c9968499772d4f4bd2b452d274cab2a4b745d956cf12ac70750a4409229529e5a12245906b37e8bb6eb264a2d26298e792469ea569292593d241662e5753d3f59f591ba2e27521566c99a8a7a46590b25692a6b8d7678968ba4895ab36398a254a51486b9d4a534d243fd376b949629e42e891e25ba5e99e990b3154956e8ba4deba96b262b41)
(br 104
(br 141 (k 6 12 0x132b096f57e9a536faa5cb4c929b3d0ea28d569da9b3518b554c535e9a64c54116c55391e2acc7a18dd8f9af2914d2665a9ea4a9f92394a1b59) (br 131 (k 6 11 0x57cb496d8c9282aa8d5796d2c52e6a8bb12a6a4a4d6833326a99a5696a2b3f0459fc1ad25536a240952a39692d9fd64958599af332bd8152e4a1756d3749d8aa7f49) (br 146 (k 7 14 0x6e91a89051974ddc4a6ac92e4b70e6aea968a8a6a6a5d1665196add2349d478a3388b95b94d4cd2439a6635e963095b5345cb7499a960ca2464a9a5c912852dea35922a9392308f31d0ab3247472065a49c9a455275b53a52d276ed0448f1ad6afa5469a28c71265ba194196fa9d63499b762b29) (k 7 19 0xa3252a0a1455652ac90da0a6427eb7acf4996a7a9aa1a456a2ac88a96f939ad7394d34456539d13527b294364e87e241ba83294a7458672d53621e8b31d664a5464b53d4d50d22b51564b9ca69b7f192b8a56a89ba4565222b295661b75173a6a6a4ad0f4d692ac88ad36a36b2828689faccdd94a1e5446269b298aa3f611412054796a92205334fe524a440abb3f868a5a66c4ae7294353343))))
(br 148 (br 141 (k 6 12 0x6b23d4e28d3f224b58fa86c91922fa3e3baec5391ea1a3ec51174ccb5a1a3edb12e569565a84ba9a91a65762d4a74556ed71254fe3e99a2ac7) (br 126 (k 8 17 0x12eaf2e421aa323caf55d2e52d1299a9c518ce39a7e45a4e42a66b3047c8d5e288fb2dd2e61d9156d1225d5626473504fb106aba2d3359847b4e57aae9753b145caec539022be467faf441a3e22ca34788fa2d8a26aacc5c6122d252b2994d88b2462eab2992af2529ea1ccd664cd3f0e68691ea32bc9753b3c9f9f691a4a4cd665381eb22a0a6ca70e699a4eb35e8891456a4a96e26e734cc8b62841acd76db1574b95225d3328ca9598732e4975d8755b8a313659d5cbe993411464ba9d9e25c731345f14e59954bb2d4b76db74126b9b48a3ad86291e892e69a9f99e5055f27695aaea5c9566c7) (br 146 (k 7 16 0xc905b91f456b9936f1662cccfa2b1c11a31064792452e324c730867ab4b728d762bcbb36cb731cc935e2b5726ea498d176dda2d44679ba6d9926b851916cf2bcb92ecb715ed7176db324c719e579ae6d98fc12ce8b8a9abeadc7d5759d17db95757f5341a2d2c5388b28ca72ccad678cf5a859a6e3bb3d765c9b62e4bd16667a2aad638bb2b5ae08151b74952159333) (k 8 19 0x26c971452faa0b3c9255aec5db7447956bd176db2e44bb14629368f93e539b65da2c99a6a45c8b61eb26db1c35d37a08629b66ea2cbb35cb3a796a53828b999388ea5a7e5155ec537457966d71665ab1e9a22a5995ed72e4c531f1216ac531d731535cd063164659d5efe2b6a2aaec50b3a693a9e9f65ab1c8a966d7326eab713556523679726d93536d8e16ac931d6ea30c72edb6499334b4a79a863c54a7ac93753ca718a5198f4d5bd8431d7233d365992d14b8bd1469c8953d76a5ccd5a25cb318e62ab50a3ecb5515332bd1e12edb4ecbb1064da76cf12e99976ad4c86399297374b34fc5a9722e4c5a7d156f43)))) (br 160 (k 8 15 0x10d091ae4ff12448d72bca1447a3f61969334b62a0932d4fd4b0a32ee5b6186c1c0752bc9a8f0e691a8c38972852d65a23ca325a47acd230af52e5b0714683a777d2e94b2ed2741dbb25102348e20be91127578975d9669b18e59a845db74a2a6e8690d1c65a1da9cea49d2311e63c5d5f24e63cec5994ecf528a75a95b1a41c65a91e84355a58a2e28f31c92a1e99a5693a46a126ec542bf43f4ddbe8dd1c885228851fcba4550d4ec95a3e2ccbb83aaf2d21a47d679689492a0e3b16741e5a8aaba86e146750cea146d3cb4838943b20f8519c2ce5b4312d92a0ea1cec86a1e92a2a93dc47eb7) (k 7 16 0x5acaafa752d65a3fd452e2a2a3dba3fcc71365796a3ca3d1a28ccf19edd4f457585c8df4af8a267e8412a873b25abee5428cf24a8c3592e8a7a868f3384a96b2d1348d38c9449a6ea1ab71b059c95332d65a9f895a6696e25718aa6a86c1c1f6712e2caa6adeafa28dbaaea7b250623eea6b5b2a5d3a88da4ea5c953543676b7)))))))))
  · exact (br 147
(br 136 (k 8 17 0x2955e378b52753e8f87547acc5a89116a994cc99ad7452a56653cb54cd5e2d4549673355b14598b5284a92cd8adb3742ad6a5ad5e4d8a79ad5d0adc994b578e67b5ac2acce1588639a3d66cf1575996ad10a7d253916b45868cf2cefa19eaf2ceda6eb2424d6a5784ba3d665586e94a67ad4af389390ab2cd13090a2912670156b1c122ab529a26498a5689f54839a3c39b3d6a2446d514b54b88f5fd6f2469f69852a7d8e24aad3448f0cfa89a24c8cf92ad4a93fb2c296b511391a6b3a648b5326fab6942545493244de72a4af22aa8f4d368beaa6a2d74fa0f25ace52518b492a55a0ab2d6f28926537325bac1) (br 96 (k 6 11 0x96c9535064a2d4f2da5e992a6cce6a1933592ce4326925265a4b5a153579b09259e8a9a6eb0cb6722a5513162ae110227240cb4a12d54ad11395866a0d19cac3355293301) (k 8 18 0x17a5a98e6ec24b90cf948fee11a628a55a655ea793331ca7d5cab98f7f0ab33d325d1584ca24971a72333c7e33c5cb1ca62ccdb31455b3c6890270942c919ead338d134cc733ce2172c53848fb4cc9132cf3d8c933d331fcc7428a296ad3384cf1425cb1cc947ce4324e1406fadf8dd24aa24549aabea4a8ea2a9a1ac3b93102648a5809c37d0c95997252956750c23256b51478a2915b0a9a9cd3cab9a663dfca4a8a34545a6d7cbe32454a0268972709d45494a569564cd456994f2ad235cd4758d5f4b8d16397c25d6634509a68c96e8c78ad453e4a4bd2123aa653938456c044ca464bae455972d12d4fe2b4529926297a731a29d29ab52569717a5696a7f67b2c2cccf4551e4c82b6fabd26571173352e2c9848bd26ac99c85cd44c925b7118e679561928f5a85d3257a56d24a9ce5c22ccab2d4649725ab2da325)))
(br 153
(br 103
(k 8 17 0xc10ee33b1caf0a16089f2555e6489cb04c9272b52f4a62d49cb04c94785098d1759c8723d4ea310a6094e09f6089f5a8c983a54710a689374a714e8f519cc304e63155e29d467b0a76098a4795a11e9f5ed1751a0c4a5193864a5bd4b2ce5395f5d888575433729cc59c8c5324e183b4c62982bda2e0d1446ce6293d175585a9c2ab214c9244ee5e90e294a74783b826ab1568f3f9152143391e9f12a5456a5e93caec5d46cb0709438f339a657b062b52b28b5daf8ad5ed35c3aee28665d3c170e67723ede639892b455b0f9f10c57596429464a5458895d626864f11ea1dbc5191e56a86c70c7b591ed3b397d58455946d1156e13260eb3)
(br 87
(k 7 13 0x1925e8f4b7abea7c64a3a9f452deae952568c79ce84950d131cc9888c9518abb1cb7a8ac992da42cc8f2554631cc98895aa50b92853949511698a115ab9639112aca3265a22ad8b4d15a62c5452a92808932acb3888a55648126454a731d1564094717d8e9bc45a25e97962cfb11e63acc3ea7aa1648750b52b4bb1126a8aa058ac11a25a972445825e94d234bd628c145d9307)
(br 127
(k 8 16 0xab095b44e155b04bd14341d56419f6c50e160850aacfb68a2c1ec8f45b24db13221d826e91e5e88f6491110e4fb0460c1d432bea1a8e7b23ce641d873248523cdd36cb92f4c527acc166a4956e16087723cc3a9d92a3172889925a911575350a3b7abeabb0ea292a8717c2783e15a69b7a8a772ae4aa8a8f598c7ae44ead4c511eb3558b35a5154fb4c294b9428a1aaea11428b3ec64acc4e54ba1a4d8216701222a11f659b04b95687d2ccc93ec378fa7d8bc5314a6ea2a599dd46c7)
(br 167 (k 8 18 0x32c2ac7d1aca7096b321d964f1966d94c3f0b3659bc9f0de5593f4304f659f64f9065989f6dade8f047b0489454609c3072cd8a305ba20ec12d4b3689926da2c4554341c609c2b3629ba20eb32d455b05a2648ab6599c50d5523c92e3d675ec5e9729f2cd96112b367d890fc9f23c811528aa9d920954f966cb324e129d82196ab2a4b9324c10fcb329da2a3059aa339478c3ce546ab8a5167bbad3612774d45596166aeda5155364a3849aa8a9ec060ed3) (br 175 (k 7 17 0xb336c3993ecb29c571965588f518a315dbc0609cc57b7a3d966d90c60a22b7a86518dd5733eab96d87196558d15187e6718a4994e3153e102aeb2cc9345464f08f59aee52d2b5769a52a2ad318a5e9b611f93575965754b455a65f1a66e9a216acaafab297a8ea22dd2de95abb4d6587d9c265aac8f27ca329d827f) (br 183 (br 55 (k 5 8 0xfecb3148b34c65a0e8a9ba64a8c27d96518dd5698a8ab1c64929294c7808c770942b3) (br 63 (k 6 12 0x22e6eb04e11296eaf420e8aaac8f24cee22a83d9d8f27860a2b6711c774dc434fb2c5c8ad1dc39b2d5632d0e47888ace1d8eead2cec114a8f4596723d1749b1c28d57a694a2f4cb83a2ad3222db) (br 39 (k 6 14 0x344508a347ce451876558a621966498ce6990147b2c456cea39612851f251966495262c448898a6e92707) (br 31 (k 6 14 0x314cb1ba50af48a9baad2d4515372056b458ce399f61d5464186765b04b30c92cd8e2b4b36d9962f4c92d4b3518cb559072cda68f) (k 8 18 0x64d56459ac832cca6a7608ec742693af0cbcbc5d470e615ac7459437d875519066d9a61566734d97370a310cb3439a611ca33591650ce7670b3659b6699dc24cfb63823876736583068e839ccad5990612639b2cfb19688b6d0728eae95ab320c5615ab320c8632ca92b4db20c63accce15a2b54ac741c64acd1620294a2246b1c5ab2cc9518c519ccb558308ea4ea942acb52f6022aca588993070db80acd1569a3c688ce62996459b669860a8cad34d57598314912e4b5698ce609baab36c932cccb1a65998265992a3166734787c22a9b9ad9655926319254ed674dc639d493519432ce49a8ce66982949f63b2ca3aba56acc8322259952db0ad6399cab10780a22d317a6999664a8d1e2f))))) (k 7 14 0x232a10c78c9359cb0451d074e66a94c0432cc55598e94c44cc961ae985252a2e4d15b394532743554639565ca5357c794525b572af8f838ab514466bac9a2b7d3ec50d07be8bda2e3e8e5955d5ed6751c306721a3571d539658a5376223768632e0f8f29aa38d0b04dd28f1541f1fbf9b8cb8b8c5915b3e3ca3af6cfcdd071528aa724a5154e6935745f5e9f)))))))
(br 105
(br 156 (br 171 (k 7 17 0x12929d0d4dd0931c41884924b528d1e6388323c47906a731c5f8f0c75797c16a51a3cc7c79bc214c75792e7f28e9f4ec9598e9d93e4266e2cd55b095d4b61b7f10d525714654559b1e6d883cdd255fc8351d23478db2cc598c6c79b66f1785691eb325d072ac7e2d53e21d6b20c6f5784f9972351d3b25cff6f1775a566ada9a28d2e5296f515375350183d3c6896617b01918d19495d9692351e4aff) (k 8 16 0x50a64649671129ecb494629726591f51ec661c6799ccbbd96c27ca7344cf32ef67f26ea3894accb9285323894e14cab1fd1e3fd1f4352b4b4a7ca55a9294f51d374b52b4960e53d96b50b3324ceb58f633d232cd1e51d3788a4a65a0f451092d56b2e55a429094788f2b64a4ad96c70aaaff655c54dadaee12e52d6ede5c4a55954da58aee1d45534bbd554b9d88f274ab2e545312e1b56ae92f69277550afbd989b4a8b4b58c385664b94a67e1e9e52d4f4eca7a46b37f8496debf9ff4b19f5b1698ea4b4f8397b68c4f31c68dbc34ae2a2a336b2d74f0672bef6b498ea2d2e6ea3)) (k 7 14 0xb5709732d53d0d4a491aa2586529dc25150b32f4a7649a25689eaa3292525c98ea794ba3cd61217291544a14643eadea5b268a384ad15b48d1f70ae455b451996c949da9252a329aa6e9185aabaa6a4b3b0ff3748e5aa39372134d494a3d862a202b353523a2b2c584d11a29a96b019692d4f68b072469a848d5b379482643d5699650993254d537a2a5711))
(br 99
(br 132 (k 6 10 0x51ca6a535750d1f5ecc3a6eab92e47e7255d8733d1f92a8c2ccc24b8a1465359ca2a2848192ab4a1a92a3a6a9c8cf3766e4de3f1127617b2920519296ae9b8a1cd62ecb) (br 138 (k 5 10 0x3fd4628ec9578e13449d558a15ec94324e12ce4a8f232374bd5364a7d9a2c11c268b2cad) (k 8 18 0xc9aaf2526b19146aba9a56997290cb3062e5ac0455d473264a8fa6a9bc44aca9aa4a235d15358d5595a76a19294654d4747fcec529822f8de59925304ab57caeae2d29da87254748ca3a9dd5ede11649966c123ccb1f7190cb24d8259860b1e57e1cadadc968e2b456d6c6095a53094b1eb2d6f0eb4aaaa323ca6dac60947630a3c3851e1cdbc9b36b1aab43059b05112b70f478f828da2bdd357717c8ca9418a8b32cab8ea0295a32c133e6f39202888609c2648c15ac7422c7d24ca38fa6fa361d790b328e3ad13ed3515a5eca44795e679298fc96734b0c0a055d688a5465f61514eda2b99c9394647da2e750b99ca3281172a538459a2e6eb2582293715f4599725596ae11a270d6410a47acc9f6496a8d11a3ad364a4a48d569174dd63182629725a8e158cde13d39214974f8e13fdbc3450a23c5f1fce69cdfd972d)))
(br 165
(br 87 (k 7 18 0x9d4b50d13249ca488a4a83ad44d51d1a259ca4b48b2d5d473feb6a2a667256d4592923476225c49956d1783b240ea999ca4a83a1223b394950764ae428e7292a0ebd2b42065a8a8fb2cca144592c11424a850aaaa709e83aa66b45d460c78f45d3628b4f41d66cf13983881609374a52351622c5) (k 8 18 0x8888f41c85649725e9ba2e582b31ec6ea6c23c5f45cff629baab0b530556cf0479fee1609891dc9723e5aa126b1bc8f1454dd0d0bc3f20e8fa792daf93941d117f939305118fa9d920cf1f21c9d15b534b33063ea72ac47d4e6f68896a2a52a5489374a1182ab23c13d8725d82a708f5aa2aad26c8b88f5a936c92022854d4051784af48fa8a099c3b6e1b8cebba9eb79ad892b6524e82b47acd9ea31fe30494a9c53ad71f5fd6f20e889bc444c159a3d8a5e847c44c111f47a9e7f83ea3c9388a9d92305116e89c8d299445073043063ea73fda21116497a6e9a2b34d83791e3fd4ec9374538ded1518c13444a5114794f51d7f2fb15568b))
(br 87
(br 177 (k 6 15 0x192c12b50709326ca341d92264c941d725692b4b4c96097a2df11305076299e2e4ad6dce483972649822ad9e6dd14545a2305928ca5315) (br 189 (k 6 14 0x119495692d69e7fa4617a64a2ca336e6f391b75104f50b396496a5c9825e9b6193393ed8a36f1b572ae5c9265398d4d58a6d99f450a3445926899f09) (br 195 (k 6 16 0x15345ca29b74f57c84a0eafb46c79b74329f471325289ea8a84a8699444a341d923256a26483b257241ca35e982444c162888b25b757) (br 201 (k 6 15 0x107256b31234dd2b51e721ff2d4764a888a356e0ec92121672d43592b915792a8651a0ebd166aba2a2cca764b046094588b141094c90b5744592db13659a2e4de46cf) (br 207 (k 6 16 0x2d44c91e45459b5645a6485ab89cd5cff57d3745d462df098895b83b244e54541d0964ae44564a51a0ebd22a25a216aeb329d92c120e5149cd5e22c524a13247a235764b6c2ce9e8babecf) (k 8 19 0x314cf34467c251536c16da7b5292ce55d0955142515b48c930507314dba289923cc15a8fe732224295a455456097a6d9116297fd39692d5450b892a22c936d1e83a2c17b396498296a2a4e49bc55a2a31321b43722424a8b2550c4368b1141d923456a22283b24b65683ed925b2b572495075e91d4441528b5994ec916d8208d454c945a158d26c4d96d8a111458b6c92e5b622a4656b56d299ca8ac92b4b5050aa33964ae48baf49cb05475716d60cff1fca3b496a22ec533cdba2911344dbae945a885a9925e983390fb20cab42b1a4db14dbab860ce5194a62a13288946c92f449471216ae88b6cad33e13ab))))))
(br 171 (br 69 (k 5 10 0x629ba559b74f1565f1666f27c649b6ff1662ad456097a2248f648d11fd4ea3) (br 63 (k 6 13 0x29c4eecebda56246e14052931ebd93f39253454548ac2546cb1965c982dd2724e59684a2a53b44db) (br 51 (k 6 16 0x1668f65c830c9599f641d3c0668f41e2e95966318f641d7c9b27cff1fedb182ab08f57c9f1bd966e89f57c6f688b32d4a922592a3) (br 45 (k 6 12 0x36c8311513e95ce5967d9064e5096dd3c4ad63659f6419568f12b65af64f88f6dd7cff035b2d3e1f8ae4babe2249d478de23c6f539fea3) (k 8 19 0x5318c7b6ad6320cab36c70cb314c631acfb20c86539b65589cb2cabb189f1ac6320ca73ecdbbdd3c6589cded666d9568f010d1eb3d58b30acde8b8834f9ab4b5b6558b318d1726c09a8edb2ac6596721d66558c629a7f2611eb311747b2ef76f0a79299741c8f326ae97e5a8aa135f015eac9dded93598434d956ff04543d3590e9f15c9757c228fa5aa3c10235ae4ea6f6584fb2ce160835a3d5f11137acc59a5c9f1fe3795c5993e89648445569f2755f15c129b7a9eb32d4d66f68845e9ec909ba3d63a7b2cd157ca7972689bd4ea3))))) (k 6 11 0x88ca51f48d3d05ab3e862cf435856b48d9683cb48f9a227d5353d9e559973914394a7a8ca3e91a730927a96a4715))))))))
  · exact (br 128
(br 92 (k 7 17 0x5f53d4b453576658369774d177959698a029a6d046523f55675191465da532d2e894a4b951753a2ed5a9915b3165a50865da465322b4d357d2752d949d420e92a47ad1145d0bb2d5f53da0891ab72d94a049688c9b45d5f49d4f52d3aa8335056c5d8e3f8a32b5175da941325395aa39f925579256998e247395bca945eaea8853ce69615eb72649c8e654a8c63946cb8489928ccb2b666bd) (br 94 (k 8 15 0x265172528ba5691b2c4cd0d071962bd2534cfe2ecaf3683f93a9929d2551ad263ce44de722833f94a5692a2f5708b465259cd4447d239cd2c8fa46282abd84a08521eca4c79c92347d195b8a1204c7928b34fca331d970913aaaa9a9ca6e5357d2b659afa312991c69b415a65229e5631ca1a829fad3294dd2b8b93731c94a24812664afd26e32e5631d374f62e50d398c94d2648192884a9f4d5a53f374d32ce5333) (k 8 19 0x1e5194c88fa65fe0ba994e8ae35d072cd3529ab2a64a695a8d5484eab4995088d14311175ba2b4973fd4abb2522669a8384ccfa53932a691ab3889292347fa6458d32b75688f09f2355ab329d5e0ba4c91aad5db4c14f3f5494a2a4a5598a356b2c112508d31113a4fe52888856e912815688bab4bb2dd4ac70ea46825c335995a5dd9c26ce6490fd5d9224b97c7509d23d2eb716e8b4c82e91abb0ead322c913485ba64e21666994e41d7645a644ca6a753c88ca347511148dfa22c8546a65422b42b4bca672d555194cca4534eb114d494a22695489faeec71194b98eb712e99916a712e83aa502c5)))
(br 136
(br 100 (br 148 (k 6 12 0x9722457d6cb306b46e7e4b8a928cafad9395164628a9729e6b59bf44ddfa26e34629b42d67293c34dd) (k 8 17 0x3f48a8d22d18a54cd4a7a669287141c8f28ccb116d1a66849eeca4cd259187d5bd431a6822474f2d4bea6b5d2729ac24a2aba6ec96e22875d4cd2548c92a6e4defa425259adc7724748aaa262df57116a99a1292a46496e28d2368a95b93a4a93d38a1ae67f2551956c3f92a8cab765505231666926a9ba4b71ca98c3e98a5a8dd4347d4972a18a7d0f4fd436fa2a450aa2b3a4a9f228fd434ba2eca9348af29ca92a2929514972a4352bbea4c54afa690c7b992e8da34c61525aa4c5d22a62a345a54525151456ba6ea1a5d28d7c1fe972156651842a84970eea3076a75d98e26c3ea84852355e2568da46fd12a3ca355275047a5c39922d3599463f91621a5f1f53746c839cd7653c8f29c86cac47cdd5e59c8b4956a236fd31a4aa355299)) (br 84 (k 7 15 0x29d094cc50d2a50a0e254a197c675984fd84265fe2b8a43e9439553aec8108d14ed35991eaf1665691e61d4e848952850929d76b70a759ad4a7a668a8872b48d44a0e2ed66234992dd6a4bb5c9b0b35aa66a793329cb528899df42d6344d14efd2751d408852325aab45a90a56d347d275323f43d1354d474eac509fa9a56ca49d4b8ce478a73f87f998b323d4649d614cc9fd0d194de36cb) (br 132 (k 6 10 0x25d96639a61fa4e9448d44892b2cc734d02b50498da4487f4953ab56597669a645d95e47c8f639a6a1) (k 8 19 0x13322d8e539266b9965bab42bc8929da649857a3f0d24a45bfc9d5d89d6585995acb6ea6425d276589337497638b329da621d120dea7897b396e3fa4acb0896b92a49566bb166d34cad4525611244116519288413a8bb29cad2d449c8ba7a66b59274ce825ad141d8be418bb244d353996531274ba6691a0ed709f4fc9d3fd2e2d487699175b465322d4ad09d1f4fd4372a22c5f468ba3aa64d21a4a71d45d8ea538a75b96a993884e89d5690725d6a53a65021365684959c8b5aa6512c50774ad072cca75a85adc55f5342bd5a53a649f235762656e3a84c95abb1d5ae2b58e2644ca66bb132b70b79b8e2b5132a762883aecd729cb52ccb7265baa1))))
(br 132
(br 160 (k 7 12 0x2ec2cabaa2a9913a26aa36d5e899ae8992869b392c64a53d455274d6ae17254542bd576722f49126452c8d150bd2d53329a6adc2749b2cca329d7a5293345d275a99249c8cb1ca35cb2c31e4e275a19194f2c2baa9b434f652fd) (br 80 (k 7 14 0x1795858124e8ba3652cf42f64a99a2e93d4492a2e0fac2c957a7e94b7d23646d618f851c7d3346d239c93d27ac9aaaa24e523a286157aaece63365236918dd4c94a8bd645196e122b72893d18489585323f428adca3264ea4e51a46d2352d34c8b422e64a31e4e8c8fd8ba3735) (br 72 (k 7 16 0x26acb535433f4232bd32646524c9938bd28afd94820b24cb46caf2dcc72e49d29a8caf4259adc4546925369e8fe844a51556d49ab94947e3605ec8e528ba4f4f555497ee442f54d326668f83caf47eb265361) (k 8 19 0x1fa64a2abaafaaaca54746464ce49491b2552423d524e9125ccd54d069ca5592355226ccb0caa69ba99132795e89952929234a531ce2167292f4beb12a55c93f25c54a4a8c976dd2942a4b92665293a368f95d9ca8a8c8b325cdd92984949655f55930884b492e6e96641648c94a4a55654d0a72bcb964932a694d4e54a469c4a3610515e94a5a89d23ca3548a9389292f451a957232ca33f47e98593510cb34d6a3f57a13a3aadcaf11b32ec2464792d6727eaf4d35484d90e4491ebd5c91a0ddb28f237479556c3290b54657a3adc5324cd2745d15595295f494a32a2a4a4b8a927c6b2bcb5254b99192954519495ba8adc49ca32a8e849ea328a8bd234fd9ce0429c519f8af4b92946d454652549dbb61648a90be9947d5496ac92345b96a99ac919555515654a81))))
(br 140
(k 8 12 0x1816445ed8436ad37121b411665c98e5d89717263a045cd0429d7a8691aa19ca8c5d98ea08a5506a22854199a5a0a1b2af44c973414d672ad27e96850ac36926b4531e72b70fe53c5c96656cfc3aaa36351853d4394cfd2e1bd3345d8ecb1666ba9e639474dd4f69859d44a199c94b5a4a314c7266b5a4a712eec5ac639b24b9b0899d957d1374fd32438b9296bf594a45ea5371408b2a529922c9aa52a726ea19af33488596729aa949748c99cfd431b)
(br 100 (br 148 (k 8 17 0x116bd43440a6f2d167610be0e8928691696d04246812cd0a549764b8710f64755144a468aa04979ca8c1465a8d73f1375798a5496b231028925d3647851cfcb8ac2a891369538a48be4194e912e6da92ea2883411224296b515983e92e4090aa9544896ebf416697ab9761a75b25cb348e723f6961fb415468a374b348e668ac94538b34fd2e338e667c47a6c73092a8d8d461cd4f9989724cb927cb393b2c9ea9292b02b09223fd81a1a3f1b) (br 164 (k 7 12 0xfb26b6b53c93c948695d46e4e1325c8eac6984959287f2563b6124612b71969619a8cb41e2a2f63a912be49ee2455273a88f28d7a3749541ccb3f4a249d1548d4422d2556ccaa5532b892732b25af9154957b41) (br 168 (k 6 10 0x24e92e0c4a96b95045654dd929fb5f1435c98e9ba8b171fa92af44dd6faca82b294717335594ea45527b88aacb55d234fdaf8a332c95bf57b39) (br 172 (k 6 9 0x15f5c496a4b6112b5c52531b2aaf932a112a5092d49492a2a4ae5532185b54f4c54562e24a616d4c525a99cf515296bf41) (k 8 18 0x23ea1dacfb2d54f494147072373f24a972cc5497241b8aca24abd8ed842654e6591d4d6c2512c222b6b5854f3a85145e042d45ad4f3ed255c98a549d42f98e8a98a7eaf47d96a929168db8915586ca12f618ea04516469594e9ba6627a0f57b71684b8e5449a364a18f1f49d1b8692b48eca36a44acafd5b4d6a3492af66a5941cb2251a7abd1463aa11fa5192b929964f57d3151522a1518b3522b65b885c96a61594c54572a4ad374cd1f49d150c29ea2b25af92b4dd3347d274549ea2b25122508bccb56f50cc24b47d9e98a8a8a72875b1fd45228fd456ca23f0d4554b830bcac30d4956530a2a4547d6292b950c20b52762b6a9e86d3762ab2dc53226d4b4ac17365316473549d1f0c262c745154b49cc3254f4b798f155e8c51768aa7e9bc1ccb22b2550e2f41))))) (br 148 (br 76 (k 7 15 0xad1fc5692b2d3743ed174ce5ab4aaa454973c9ba5a9c43f9fa5a89d376c25104b67e4ba2bad5958a2747f5e95e5b92d454793a96a8116e5a92d3e8968a25ab15fa5ea44599ba25aaa96b71374e232c368a2599bab70f6389bba959c6597d25a085797c6d2245e8eb233750221a56b2cc52f522b9) (k 8 16 0x177613088d985235c8cb246b93891b6e88daa58a7513a47823cf63190e7127425ec21ead275548388eaa92d6a2bd0b956a4a7e9233746e8fa8b8c57d96a99aa4e2166b9309a43096a4e8a238856ce5253489d5ed045c97a568929a4bda084785f54af451389e41e4dd5e94f4cd23659a614f3f25d234558a1c5795456a31caf49cd31965196e8dcfc5b95a479445195aa1a4a8d91e6d1465e9a662c8c4951b63b75728109a629ba8697a1c8a2348af2d57b314d30b55c53f9c9393aa4ab9408a6b2d4316b3928d253f6a2890cb46caf0f6a190a8db14d33a92d474ad0f691bf4b54097a18ecb28d1b2b45ba36bd2ae36a3691a057291)) (k 7 13 0x4ae1a4349d31533410c5cadc4a0a94750c550aa2a0899968eb4d594348de31496d45612b6c3d050e504a8944a15872a54440b2a3d967613a8b52e635a368718a812e68d8c5408b46591e510d33154e7da4a75b88b8a66a89d45da6c7434942624693a836a85695056d4b4adb8a9b352662bd2b53863946a11e569504a0e154392932bd)))))))
  · exact (br 158
(br 96 (k 7 17 0x2468ea3673294af2968f91f14e8f8d2c9374cb408a71a4b32c234b2cdd478cb52cdd558cb2cd1f24ccf63a6e375335cd04528ab4b5375e4b9a0ad2ac952475254b5350a965a6e7da9692d109bac28d96e50b44c732cc98e8bda931d3255992a5b39192a0a6e287338ba722cd374e43e8b2479f71750e5a50571684ac96a3edf4bd5364a4e53f8e89fae53791835a7c8f09945d973f8db8491a1e92a5b01) (br 104 (k 8 18 0x4cd014d50d474a0cb52948c8ba3a266b331e2a4cea36b12340894a3f751c56126455a5884a534bc4894b2caf25a948aab342952aed0c4fcd6498ab4d529abadc94880a930f4252da593352ce61330f42702324e15c535ae8b0a64e18ac9491a520b55ba4b292eaca4a56570886ad4b92a4992863a2048913757882399726d2a42ea1592474b752ce426535272e11f88bc553935d345587f22e734eefe4f8832b6a732e7e156adc261e153294e63f1b) (br 128 (k 6 15 0x65a6e5798e6999f090da6e99f4f50432e7ea595d32e73230b35ad4d4e5a665ccc67c3c2f61e132b92d44baf5a65d8b52f59e2e49d196bd63c9452a532d17a529334952965852a6d3732d8f17) (br 112 (k 8 17 0x23a92a84b529423d6a4194ad30b525592a72a41b489284a1a55925494a5a93ab32aca5a725a9665393952ca969ae49ca4aa1a36bb1525381d4faa12a4b969af4a4aa29493f53ca7cec8655c11cfc872fe7f23eee21c8aa533f63d7f57c4b9fc8fb08812547d12aa917659a94de1fc6f23d36cb22a8ea1a598b3166a1255923e8a11f5765593a4fd374553348c5dc5d4a2cca75ab3c2bc8b4d91e2e49d2956611ea52549d2f596c7) (k 8 16 0x5454d284bd31c1b46550ac22850224b715951d5868617265dc4a149807a75448da5adc65a4cc4de2a7ea67171695761eb1a67430d6454bb0a4e2ae8b52e5032d1328b9171094293a0837532928b940d05615c421672a1ac9155651d2d6a1aea929fa22abdc94fd50d0545a8b241169b2cca564996a90fd5d42552696893a09c561545921f6c954d248aa4a8f8bea9a5baf5351fa47f02c9509175f56556535c891723665df4a523e99a2f6514b59536c2495394ed3345d155f4a55654d4d6a2585395458127299a2f655346599f353893747d15a0c2423ca73759248d25658cb6998e678dd31c2f4b54089624a714e5724e54b5788925482c911b6599269aa6e22a44aad256c411cd2ec90bd2ed924e9435c952dd2cccfb0840c252d0cb96ae68329)))))
(br 165
(br 103
(k 8 15 0x1ce8a9b95645d23a98d131cbd1a26398264cec94d3e3e6b07a9493a554734ec39a7767346c1d3ca2aa707276a7c7cd626a96d145697b292aa55542b3a3f3717a9dada9ca188bd0ca198c8b2594f1198ecf86b31d9f398c7b188a8c642a874f25cc767f4643a3c839ba2b6d13246493a68cdd075794a212af31d5a538c911691264a12028bc257a9b21280a228f85da748f1ce9ead8991d463a8ac92f447d453991f6393a2f652290bd948a1a298e13c48d11a2709cc509948f31c4792563e7caa47c8894270a0345073689ba53c4b26caf4ec491cd92245015eca426c734eece8fb1cd61c29d24a7ea2280b1c84a029ad148fa5b53ae84e922e12855ab3)
(br 105 (k 8 14 0x22a8f21a7f3747c3b9570729a8aae24aa9c23e6e8f8b7236b91928983847ae4ad1c2b52dc875394c22b4f2bd1e15eb53fcb72f60e12f4f23caf53883d3e3e6b056dbd875791e9fabebb8226deac952b922a91c3468a741591633a3e9e2bd7724692d3efe5dd5f13b4f10e8fb38a1344509a33b67d014463eb320e29cb3439374548394ebc9255993e9e0d65fcf6b34dc4567ed1c1d5e06e7714ca703e58d23b7d3e3f5b) (br 104 (k 8 19 0x1334d52345d0d2669da6a8ba5a8fd444b5494950d4d6a38d2a37913b8f8dea791e579572920e7d93659c546088714a8f26d5e4688f4344790e5287ab959857a3c4395f0731d568916626cb35788d02b1ce3e87adc8f8dec729e83abcd6558e421d1e4d8b93756611b29434b954d1b5b88f1ad56430a52356657846acca7a3e27a1eb72bcd65593459907558ab6388d2ac9b010c9234e15a84deb6c95789932426d924c90f5b2b66ea0e530e1408f5722b6993848d5984ca521fcfc96c7d0f5b8811729ba369960a9c1ac7346d4e37a8610d839ac4750d5e2bd7f29ca1abb4f478438e6a72de3e22eaf7da4c70972294b95798e2b699235664a9569d) (br 99 (k 7 17 0x58d772bc6cd9f4eda34cedeafa1e9f977a1acccb95e1b8fa8b9169b143599254d9177f0898789e5786b43d168bd6c1cd9f21d7f4787d1163ea6d5e9fcdc4db6643a76325163062e3ec7c8ea3e998b9234a5274b32b4a19ca9224b414e489608c91ba8a95a4ba049d192b893a56a2464a4652fb) (br 112 (k 7 14 0x235364788d53abca511e59c7d56cfb5e54ec115125d655e52953a02b504bca44a94e8f64acc9d139495075792e5388f23aa72cd828dae4ab14e23a86325664daec5689b11eb30c18b92954a9cbb6493abd) (br 96 (k 5 8 0x812f48aaca9914e2ad1e59c450119d59cfb47d4e0fb5791744522a747825cea378d244a3d66c9) (br 100 (br 93 (k 6 9 0x25cc7a1a435153fe821d55145612a109e9f9fe37b3e13cff4b91f41e367126e8390d4dd1b8f9ff11) (k 8 19 0x12e29c7d073ec5cb748f925839f6a10992d5099fb1e2133fb3aa6138dd45a6c932528485493796ce55912e6ea2b09526e22b7295248ace56b41c9bc96a24fc546730711eddb08732d4bd12d4cd354760e92842b9a0896aae83a72a4dc4839bb6125aacd048224cbd2a48bab2b950894cb49320ea920eb74883daa622a717222ead84f0727e139ec8ba25364b5374cc499375565b3949511539112877109d1e48e8aaf22a9495253a122543756d4764a838ad934dd7e9299690da1a44a7a0894a470250cfd41ca74e6e215e53a4492a1a8489794a7275b088f4a4a7a89915c5120eab924b45434895095343529224a72a622b3)) (k 4 8 0x1723c8e32929ca92ed01))))))))
(br 186
(br 148 (br 104 (k 6 12 0x4fc7327f15425392229293747d639ca129996f454539f1528a8da9c835ce5574963a86853b511199a129ce244467e28688cfce68490d33e724962a8129a36a2b1b) (br 103 (k 6 14 0x3850115ecf8af4092ec92741c59f20c9723ca72cd9227e815f49180af434b0224a7291ab2409123c9228ca2a24612ad) (k 8 19 0x1c552a0a1280ad49d12e9fae446902ad15b23222b34545991546e3a224972cefa1ccb32a4977e888cfc88ce51586b245491a64a0288aec246464084bb2cb329cbb64af42cd5a4e9415c844a347d8f48e9748ee758d1b436bf50d648811665d94ec95eb851f10d9f86b434b7a0254acc8f31ea7b396757ca72bd3fad87fa726b23d554366e2de54ae4ad2f4b58fb4c59976499254ccfb425724e8974547d2ec8f32d7a2e55ac7))) (br 156 (k 7 17 0xe13244ee9e83a7e31d3f3fe862bafb3265bd0e6f1d42545099689930d4044ce3b11276a789daa34f9995b5049d96f4f50cfb9f88f50d0d9bc64a9ab616733a78cf90256aba8f3ee6e2836f4ce872513a5ca8a5ecd39b9fe50cb33ecb79fc8c6497a6998e47559535a24948b7088b88c6c5c9668ca02888b963982182994ec6321da210301264c13459f1f) (br 153 (k 8 18 0x1f683e243f91e41d5e879ac2e53b5559653a0e81125545c2649a232cd3496028486ec652341e82a68b93851b8e8c7326223248cae4d124aad22fa16343587e8d95a8929b01e4a147d82d0ff59b748bb1cd61f6c71bf125554341d022f6364448ca226b232888fcb3a9ea1a0e8146c9e4054d474d14951142dbca0857b24ad8c97954444aa3192c31d50582525416891980859d9c659674f41e235d0bd3fcc931ccfc48e140511ae9194955a8daec8c91946e3a53d6741cb388aa4879559f8a08a988d2519496ce43c21d3b3eade54d9d664745664aa6e7db523aaad74812b69e64d7d3266b22d2528292d9d9d5566e0d6ae903112c29baab41838475834146509345f715) (k 8 16 0x86d4487a0e9fa2b4127f191112e45cad31d9fa328485ca333f426831f0a4c24d1434e1466768ec6c27ea0d0ca0aa6a1d5d5d14b51287098c94d42465c662a5056b888a8c44fd4263e22268d655d504aec54a0bf63a21288b24e12128bb1ccb292d134643f4caf9165ba768ff0c23f8b5ac96cf90e9db4c8ca3b438dcdc434b9a6a1280a3a2b265aaa7dcfd1b4263215dabb2669c551b2ba59af2a789bc456a7dcfe9244509a291151519424304bb2b66e7fc54889729d0cb41d725b97a5d99e6ec06821799fa3719404879ba649828cd0464c2687230e14462a54569425fa8d868a0237585a8ad30f4251ba189d544fd42692464aeafa70d24fd426764049d0c93857a3693a6885ed5cc76e95b1522b5113aa8bf6822345e91146d444d4045ea768b25))))
(br 179
(br 103
(br 138 (k 6 15 0x29eb0accbd2ac22e911c48164942848b323ca72adc22ccab68c954d1234a56655c44ad1964ee6e4dd4ec1043d054f5554999a768ea5b07) (br 93 (k 5 13 0x44b242949d598e24495ae1304a12ba56cdd1f099274ad70a1250a6d07) (br 66 (k 5 9 0x1c248a02cb1114058e948552b51e344a12b53ab316650a9cab) (k 8 19 0x13365ced434dc99e7c59a6e8741c65917630b570a32445924fd2d688c7608692f5b741d49808cb47ca7304b3434c7182639668710192a3a8ba3f3b14f63278acb3680e2c8fd8c99a7f4f2033b15a5397a9b0f64591747e76b193c325a4595251914e359664f15d746e871224994a437c450142596359078f87f4792307e344aaaeccc94cfd6619270ad54e425194057a32c8b9174794e4fccd3f60846a023e92a52accc1638375123eb2c6b31d56732765145eca4ad2ad0d658812c67317b294354e31d1e2f53697))))
(br 96
(br 138 (k 6 11 0x29e8e9ba63d051b283232825bd0fa4949a7ccc7fa3691cfc31e82a4a333b1526487d324a94b69223e3337) (br 93 (k 5 8 0x8925d4e59b250111da0a02cb11d659663fd4ee1) (br 84 (k 5 9 0x12d344a89512265aa2b85011965b94e8396691a3f110a56495719) (br 75 (k 6 12 0xa753cfb50d072acb323c92a468ea228db2c408a72cd1ec9043c3d3b92a369f82ca255196a46e123e479f6c7) (k 8 16 0x45cc7276438972d58cb1bf41ad6645d2365c3d3f46c53949464ea10f11464e144aa22f60250ca2d8d571ff3f2228cc6c9e24ca716324d8e91aae0e6364f0389bccc8cc6c44926b0cfc9baae3fe7e466364f0cd74b0a92a188f41c6b0fe5a43d637ea7e8d89b9ff3f55d512869dc6c5258946512bcaa280cb6bba50ea4994e4b54529c53cfcb7926c71670f278ac32d1f23cb329d0ee3899d773ebb8466876f4fd1f48ec62cc8f29dff9322e8ea3e96a468da7e9b8b0cfcfd2871b5148d81c4de36a2866ba1d4931ac514ff9faf663d7457812a69da228f93b4ddab67d7b9693b48ec64947d3ec9358e8a14f1d46463c7d239f817926539bc7f0fecfa3dd314f6327c92a47b727e47b1ecf93eafe4e66444d146465b863673)))))
(br 104 (k 8 19 0x2869dccd63276a7d5d5116643c3c59cfc5bc6c46d0f5594e6498e598992ad6e2cc992dcab0cd74a48f221eab13ab931cb72cc9d9aca7278ac576c6cfaee2cd5d4393793092cb51b4249f810a6922b72cd519fa126393f23d9f57e6650ccb31cab8784fccd6326f511673f2470f21a9aa22949565bc6ede27cc723d5f29a88ad33f23e91a7f0f14b0946f6e48c92a828ba3b3358d5124683cb5091333f46f4a13e87aad0929cc92dcc72ceba2470f31d3726a8fa473f4251bc09cc23d3f1bc7f21d9646d8e0de639ac9d598e12cccb5389954484ca56e8523611add2947b3f966374b3538a523512a909fa9ea724d6e658505378894a49b2d56638c723ca72756715) (br 105 (k 7 17 0x89285114645eb248888892dc4b3f69112312a84b3fcd6445024ecff8d859c4501192a11921923288e6551424a7ae923c99374fd1b1435d29f024f050a6483a0483b851b237194257231cb3568cb52896926b912288acd928510953d251f50d658d6838c7598b92b54e47a5c5b888accb72959241ccb1f57a56c547085cacccb3a8cb47c8f4986491e5ca5c88acd4ea9) (br 99 (k 8 19 0x13f4cd2d47c4cd2d5c97a56ca4aca5b1514270a22494fb42533a18c91f6b9968fa75166558c95e8755095a3f5255bc975c8944b8e12aea23ed091f4ea2cc5c92add2f4ad94847937372ccfb8a8bc7095a88846acca52f59214c8cbed3342572508e44ccfb5749e26c649d52e3eccb8a90c848b32f5927084092329464e125d095c9347f9161bc4f57cff598ff7d9961176f4b63e5708b3ed9288a124393342572508a10f4b92155a55a24849729d192449422cccb26dc2bb0b399a864788f9b88b8fc045c8ab6591e93) (br 100 (k 8 14 0x3791e8507f8394a7312644a5c25e7e1fa1e4f91e374fea925244926b511e4f84ca04e13faf4204e123d2e3983a92a46a5c889fa7b375523847eaa5175e88da5d5749572a728a43d3f7f972948734a4ff2e53e2e52e25d1e4fc2e5293791f332b9333ec8b385112851243d574951153acc7e9416251b0ae9738846dba3da0e4b9c6c20ea5e95497a88fd46c8da2b095084ba46fd55c9192f2513f43136449431b70aec7d88e4d94e11535a647ea2341123a1c247f24cb529e7e172b30df3722a84bec7f0b1c54a99fa9ea7ab88ca12a114e7125d76176c785e7fa3e9b23ea741e36b7) (k 8 16 0x598fe53a64a12a4b90e25c9532929a87a66a1a0f0117a469320ea4cae49d2f4ad48ac21533524d59a885e94a9117b5184897224dd0892be91aaa9794a6a52c250221e8ba2b09a093350d3f5354917b84a8a9f943586672911e266532d132a6a470f25a7e94f63c9f99a1f2510799a53178089949421e134cad487acc54ab622cb1565988108996afaaaa823ca144c91249a545986d3c9d5724e81bc9f96a1ab92ccab23d4a17246a5244a144494e48a5c529121faec378d2a95691b4cd375ac4ec8c812957ae1)))))))
(br 200
(br 172
(br 125 (k 6 15 0x476a29c9194d5128a840bf56149652c924a60b742533f45d3721d7758f264a515be83a23281304e1a8a4acb22e9b976c722e53652d1) (br 155 (k 7 15 0x1721fa1c4b10647abd4f0b957a9e6b2679f46c5c5534790154542aaa1b3915ea7850a1a819c89cabcff358c1568ac868a7324d118e8f2848cc349f5d02dcd78b192c6c35552867e5555d1426f585099988933d8e275238d9cc30512a919e638cf31d4233cc786aaabb) (k 8 19 0x2c6c3aef3315533c6640486c65795b555324922cd5587aa33f26687a7f5757c5567eafaa68da469cdfc0cc495467fa365c524494a1598eea8ded5323a87aa2a522b8f0c98a9528b999334255143e6a8b85456650aaa5763ca52faa8b2e7e48e82455552ab339cd3c32cb73f51121a80ce67e1373f57c9f43e362733f43e9e91d6c19315545013f6669ca8a8685dccd395064a29b235166a8ea2e4cd359f8e18d8c13465b07)))
(br 139 (k 6 9 0x9fca52546c4a6828caa32d0af4b6de5d9075ae7e8dcdc8fa4a948cf31d293797947d2964d1457ad68da0f33) (br 150 (k 6 11 0x24b01545493448d2026888fc0533410c19c9495854168aa31d2a31911b689ba6397665ca424a812b51b9b96646d23ad9f6e1) (br 128 (k 5 9 0x84d05392669fa6f2943c99a6f190ad2ee6f2514d5ad079fa4aa087fb4cc133cc79ca6f1f) (br 84 (k 5 9 0x53c8c9f683ccca2a1a84aa28ccdc88a9b39102a8992699ba68a37290fd58652a68d19ca6f1f) (br 62 (k 6 10 0x11d585555252511d5569e7dccc384d1a4a3284cdc2f61260a23452bacea1a7eae2142d1305198e97b39040af4b56598e2dd1b4e5a329) (k 8 18 0xa78e66b2be8da3ca1434a7a469fa72b326d7f2470727231cd199beca0a731f2c6474a6a249d27ea7ca5519c9254cca8ce6ba2831f32d0753cfb4b8bd1baa15550d2b62a2cc9bbed0d5d891a368f2850d094d3e6691a7e9cacc9b5fc91c1cab91eceaaa46cad508b53461b371254e6662b4bb4e66efb0d331e72a0a6f1fb782ab6f61e9ec5a0f3343d1b2731f0c72bcfd4cd51516de8d8c74cd1b3997737e391525c2b66ea7a855b29e8ca0eadacca79152ee6e4bbec94c34a0a6e22672506bb1f266bda369193fc5b3a5fd074e5664951b5091b48e1a282a4ccc9c97656cddf6505378fdbf6225139a79f683afe4a52543d1b139a7a0f332ae8ab268d8e65dcdc5258b41e6687a3641e7e26db521a56c54732ed1b9bdbc4b9b)))))))
(br 207
(br 172 (br 125 (k 6 13 0x4953924a86a328ea2e8a8a8bf4b74956194b2460b7425299a473f5bd5758d024944bca5237088acfd5f27c9cd3c8f60b2c9992d86a468ba52d127e4793f9b976c7) (k 8 18 0x30a5bec23f99eaf94ea4ced1b43d2309da9e92808d7ccd5d426333f2c24ee928088f8cdfcc58a64551d4e61a142709ba5b9a69d1fa9cae50d598999179b43c8693ab33584ea85791f50d0fd4e5724ea1ab341899a4687e2c94a477913a5cacd9629ab795fae8c98accc7eaa287cd5414e51f4f1390b0c36528ea329aa9c94a6a8ea2a8cdfe7ebbade87a3691894cfd6f43d23a7d6c52666b1ab6af892a4733a791d4b5359f899c944ea1b159d8d134c68a1ae18d84368280d852553e2f070ab4b6ba31d0a39894a1260b2cdd2dcd331c8d93ad13e8cb2bd6f152d331d1b13ea998e4a65a345578b478b9374c12ec8eb24c7508a15049fa5ab7a36d1384bb20ed9aa691b2c42952d331e1b37)) (br 139 (k 5 8 0x11b50a1b3726e65d3c99a5a43464a868280c1c31d4f4b5459bbec83a4b1f) (br 128 (k 6 9 0x26f2543c4de4b33272a4a7e7f8d19bc8cada0e9bcb4c589b56ef232cc747ca4878b36997a609ba6793f4dd8f1f) (br 84 (k 7 14 0x21a7d91ecb47cb7212324872f54d38511269374cd1b466ca4cd374b6a294a9c4b50d64966284955b853b257a5c9561f50d083a7e66abbecb3658b332da67519659972709ba689828909b2cd921826f1fc9f659babb) (br 150 (k 7 14 0x23a529253ed1fa0b0441e9286ac2a888dc1e722cca0c36b69ba3ec911b22e3a5c672caafaa6aa24e5812151554682d126e7d96a569ba6598e525373ed1f68ca447d378e8c92b6e294c64bf91e23d0d9b9f6e1) (br 62 (k 7 13 0x92983411c3491823059663ce460a4a8d96e2dc9d294bb33dba6998f1914f41d1f6796e5d9c24cd2346d0f4959669c442748fa04ab679966998f090a7c755d4367242539a49234dd0f4cd1fa0b446598e2dda329) (k 8 18 0x123599334e51f4f26cfb2377f2370718f1f23e4ed254cc28622688f6ba18e50a333719667c8c9faf663a674127eb1aaf699c957544fd20f3f43d2e264c12843ed095090270af50d2b62a28491a32b3434fb5d8fb5fc87a474f18b434fb4f8c5a474d3ed57db91bbf8835dcdcbd9670721e8dc7ede2675d2c699c549b98ebb2be97246a0ce42cccba7b164d9f62ee6e839394de3f6fe384fb6e5dcdc65a1e8da4659dfc8799e575bab0d3cbd9670726f1f23e5151b5448fc3cb4aa2608f6de2831158549544e134492c64688f6ba2ccfb5d9234fd294b919544b695b091425eda62a19250cdd1911d649c26598f411425e9c2679a3699ce176226e41e7ea7ce47d94259a1b151664f98ebb1154e69ebf8c79b9cc94a5c4358b9b8b35ec8ba7949576fe83dbf3625)))))))
(br 214
(br 172 (k 8 18 0xe1345354251118268a2296a828491b3f5814b55d1c2bb214a9424724b4bb575092a454a1260a5a4d12de43ed43999339b9194d636424d18b860942cf0e6476512d4953b595a220942475234b58255d0f26eaacb50d709254cd2d8c88eccc9bc642ee669bc96223451184a246e919509195053970a12384a15c917475a29d1394949d285c21925db855224b41385821c260b2c9da5aa0c951b8ca1249623150c75bafa45a4a2a49d2e436a5a86b2492aaaada6ed315acf31dc232cdd34cc733ee224a9733c6e9a64b99e81b08708f2ad2d4992a622425392a448e7296a128146da329282535c228a99b8535282992364a28b25878a6a6ec0a82a2c96225fc99d3d5b4de324d4aec962e2b4b93465301) (br 148 (k 7 16 0x4042866b604e24b8b325ec21ac9748a363ec9fa6c7f11247abca74085dd0d6f2a622c90d64092e8db849f93f57c88a36b0df4924fd63c986f20443536b1a9ec910e4dc8cea5356156d8f1035f9293f9db2c3ed0945d724e4892ec9746d9256a22c7065dbca72a501a794f29eb64366e58501505118fb4c2a515da84ed4f48e735b45502457125352345636d1) (br 128 (k 6 11 0x34cc79fc7c34e3f3b28a8ccdc9bccc14cc156e728cc8caea8a2869aa09419cc944c84796a53c3cff4ddc25293f47e832d14b17) (br 136 (k 7 13 0x10747c2de7292a8a1065dcdccb27f0747ede0afb7cdd5bcd89453e72b0865ce6aa2744d68579a0a8a929f49c91b18f1f48eca5959e2dd7643cb726969555192324dc68dd32cbb2dcc74e89cc754d449335054592d0c29ecad097644a2aa9) (k 8 17 0x495454343ecea9bb432d0c7b8896dc5a1648c95497927565b0892a1a8aa3a54b2542112d0a2b1d535656084ea2b1d5c54d595a2142dcad25a9931d46c616f2d0c956515512953154b5c3393129c97656850ce4295825ba6447e5a48d1f86b2496985da8c5a76a7d5d0fa1a2eb93a881244c923a4b543bca2eb93449a4b47d34742b28a7aab6f183b145d2d8a89cb849923a8b95ab94ed047091aa088edbc8ee6c7d4b4a925aa0a3b7d408275c37d4748d264de2e2b2a828eecc9f9678b27f4f26ed645431e82609c2e2b43392735d28270d552d52869b84b9304a9918c131d6e2be9fafe9b94e58539a79cc2a517a78dc2e4c71bddc45eae63a36505179fa6d9319141346725da2a4e545494a55354134686374a2b24d1548a523f413ea2f09)))))
(br 221
(br 172
(br 128 (k 6 14 0x26e65adaa1ab7390c199b02abad24d4419ca123068b2527ea2a6a9da670f1434dd415164b1118265c649aa6e99c5cbe9722e4854e5024e55b29) (br 148 (k 6 12 0x4e52527292b4454c446789fa663cae50a31c891eccf48ce62773f33d239c8b934d528aa04549722d4b92eccf70ab4ada871b) (br 138 (k 6 10 0xb31ba6990d64d3c9ca3c9b11953d2570a1231cb323d8288b2c6095270941a493388c1ca0a728ca1263996fb) (k 8 16 0x14a88b04b90f27ea8288b02e1302aeb44a9424344492a4c1d288eccd254ed35aea5aa2a12304e14471a305d527692a6bb14b545424205713463a86a1288a6b8dda8635458ca4ac121ac6b84d1425414e7424d0b791a6a5150946e324d62e2728b5f4b78e887049659a2992ad3b45ce11c899c65094448cc6c447064392667c8c67a2f1d23a9dce42214a9cb05092a4a0b244cd458ca1a9cb841d3448dcec639a28b2dc9b65232548c7849254d4a927692ce48bc25a24248221ac92d4ad2a50919319508812649aa32c93441763a4b5921753339608aeaf6aaa2f335254d43d3f11afd11eaa966ad9f72d22e96c35c220f3327eb4b028d9fa84cdc65a3691ce49bc9622890dd4c88d50840c45394d48d2649fa1e99c745a9964c9672345d1b68852b44a15c8879968dc64fd0c78ca93114e5c29d))))
(br 135 (k 5 8 0x59d3c8f1668ba9e3b92347d0c31ce6bb8c743919476771f08ea04a7a94c99d8e6cb) (br 141 (k 6 14 0x57d7f4fd1f13f658eecb91e5393fada0e8fa1c28683cfd1f27f16d99cc27ecb3f9073791e8fa6c27efe41cb79f9194a49f5fe3f3b14e8f98eff) (br 153 (k 7 17 0x19f4f41cc765d3750d570b3ab98f5d57cababf8520f3f45c5bd5761d3fa7b8e4fc9fd3f1609da79bca71fc6e1bd3f33d0e28ac9344d30f645b3d5e53d073ee7629c812bcad2e4bd375fe8313a34cc72f4af2e4a93ab261dcb332cfb41e4a53d073ee7645a7c4fd57c58d331dfe9dedc6243f5769e41d4f627165683f93ecb33cc7438c90fcad31dfebb) (br 159 (k 7 15 0x57dfc47d43bb95e2ec569038b21c8fddcb79239cabf527f94356d0747f7e4953c919fe8893915e4f98e7321515359655b4bca528bcb48fd0454d150231d2e47d2353eba7527228654ce63a8b9372cc869fe9bd3e4621d4f8fa84324c134cd19198e8fa5a1a3b52828194adc7ea0e4654ad991f5fd5741d925b9ff3b) (k 8 19 0xbb9973b3fc5055f5754d555194a54f54d3b47e724a51f45e8a57d174ed5347e5a2aaa6cdd4f54d178adbc4eda68b97647d1723e7fced8f87057b4cc72ee6e8fa477b246948a7ab71d0818ecdca7a3a7fceca1c94446b6bbad2a6ca44daef239ca2e57446502568c7cdcdc204ad9be14a91393fcfacd9532345e2a41cc5a8b3718f3b1fea2aee27af72328b179689ba72a6993254449bca4bfaee2cd5da7c8d4345e1357))))))
(br 228
(br 172 (br 141 (k 6 10 0x10d43d17494bfb1ebb887b2e7e7fd0ca7087a6c879fd6c6891570a93072fe306de22f6f31c47dfc9f4fd12c68d131d3b37) (br 96 (k 6 13 0x1254b45263a9aa2e8cd9496a225ad3b4b63292d444767292a928ca9a10cdd31d25888d110cdd4c8368ca2ece5924b5194457731dc289102478dd559fe3ed8f1514b01) (k 8 18 0x4e5111a24c882889c2892c29cd958d4a49ac0488c54272a5274b52a5c2848e14e5091a51d325424b49a9324ec95a250d4f266a2c95398897d1a54d4d6035d27ebda1ea7870a032541d6128b11b7892a230f4252d4296d4352d9c8a5374c98a8dd1c284a9491a5a50e4ad11128ab26ba6b192455394b5c24d53b4cd094e5a24e517464694d4a5808a1a0f33505454e6238920e5bac27ea226793f658fb27f3733d8e41d9763d37d2855c1d6b2dc406a23cbf499c46de465110e5a16347ea232926b012750a2474341cfd446ba2e46397264c749f99e91ca4a8cb672325524e511374cf31e2a81052a04892a5156595e508cb5a8d32a5725d9ba13980a04e11028ba32a14559e10301284b963ab450e1e324a50654059653ae4ad9f96e0cacb5d9ba29c8f6795b53c7fceda645d8e97))) (br 141 (k 6 13 0x27ebb9ff4326c8f65c6593f3fd3647dfca70875853ba4aaaa29774fd3ba6cdc62e7e4fac6bba1f5b0aab2cd334672a4c1c41c96a9d92449824e9a23fda662d8f1f) (br 75 (k 6 13 0x1454b6c71f3fd0f23e65dbd175ac5be768bac687d3ca4a9f232524a63e658fd4e511adb1683cfc63a2e41d772534f3fe7e19ea79cd3b3fe1f43) (br 86 (k 6 15 0x5297b1924b490cf2256a5997233d7a24acf6093f53d25659296391f495290cce4599ba948896597263a1465982274ab6798e7faec494fa96a2e94c5427d966e9a6a9) (br 64 (k 7 17 0x223191114c8d250e3264a1240541287194446ea4729b791f4dd074a76e41cfd2669bc4529d2937c99234b529c093c8f8c72dd1f58d363b94eb0889294cf658c78883ecdca747d8240511839cc5c5015063e86a22998a09f54326f6f8e95b40543918a8dc5013854196896cfc65c8e53390d15c9ba0f28ea52b929d962947b2758e67857ca47533d9285182809a6304ea44aa41f52d9ca2315) (k 8 18 0x435195251d23a468fb392327ea1a88a2e3764a4e4a98e9414765a7525b8d0d191966369636eca488a825ec04639173f99f1527292a5a8913fda8ff266a8a8a9fd3c83a9e732c292a1e4468a5851d96ed6de53d0f1075367e425cb6394f879cf0250cada3e83cfd4f0a6e151db7b6ec9ccc94a5bb542867d0d372a6949fe29ed133ccbdacfc8fa6ec71fee5b4ca7a6f339c94f36b3f43c87cb5178a9ac48d4383907b7afe4e5095156330b3326723a7863adea1ce5454b63e4b5452675328a9da5b7187883ab6609128ab25298be242670758d534eedebf857a467fd0d6354d3329d3b8788ea4aa8a02a49f68ca46aaccc8cd1492cecaace69e0ff31e3b3921b2d29ebfc8e7e4b5258b8ff2828ca73656858d23284a245ea746098e5ec063f5d))))))
(br 172
(br 103 (k 8 17 0x25aa529cb534509404a1444255a255996639766e84494e4ab84d121a8aa84c7648cb4dca723d6a1f4a129c8f60954ada1a65a223268660887d0ca756c99b0284a734fc48fc9ba0e31d0f3992923cc729cab429234a67241e2a6b11ed19394b72e21eb1d0efe5389dc954950e0e1429d2669aa129ca2eab273534369e20270c8d33465254752d9bd744e5a25284a93635a0ed112aa55784ab454e20ca72859222292a5b5d25a929cd394558212d39aba9cb2c8f5a8ab63a04225c22e8d25292349507888aec950d445294b672224a13850a112e1305768aab44d84faf6cb26f2e4794e23cbb34e9e97) (br 99 (br 73 (k 3 6 0x609be7e87b2d5b) (k 8 19 0x1dc8f4dc21d1e4d966305f6304b9234ad295962153925eb689044a057256ca465c547d966658ee479394a66e4cd5d1ff3914a409cd1525d12250fb56c9fcdea22bc9f4fd0f3fd121feb92b65232e2a2f1fe598878de4f9ad96305f61aca127e7726e6e391667d89bb42b28f42b32eba19689595299c99723cfb4ba2a430894e5721dc42a25a229479324b9708fb32cb360899a7e94a73434de224d15e7f84bd0d664fd1757c4f3fc6f7d86b6595c495394a686bfab614a8f26e6f010ff4d91e659668aa7432cde27abe4f9febb)) (br 105 (k 7 15 0x4d5414e435a1a43cee4548e4798f22b41a7b464ef2ecb1123692ea713a358e1345412744652920929bc9ae9eb3043a14a9455965394f59dfc9faee87a46a78975393f48c56c3d675b22a9697f5dd49166299975758d5b53e46474ad4b5359fa3707081215124e94e3593b8d95a25a81434ad46e7223ca11930dae95337) (br 104 (k 8 17 0x58d0943cc6aa36f112a8e0444a523d21b390ac852a50111d5992d5ed638691ea716355f3296b62496a23ca12545254b509c08b0abe94c749fa2291db52d436722dca72750a811439fa2e87951222a6cfd0fb796f4b7022e4b7252b3428a1a5a91d5c91cfd339c9ac4767284a1a879398884ca75514250f929495e65b5d23a8ba1a9aa764ce4aa8a125bd5343673892b6a4a1a4cd3b4b6f224b49427425bca757485c68b94ea531b) (k 8 17 0x25e2280a653522a8ca228116a528ad11ab5246a580853d0f88a824a602b510f88a02a54c8b2ce5292734114a94933015c90946424915be937a8a1f11112539055213e55c442026f1fd5f24a9e4064a9da1e994d444af221c738c826acb6f25d5da0a72810de8793e478d68089f5da9582cb14a4e88925c4f926a95055a28296a2aa88595dd12cb11ea7608952b55e2a4c1599424b4892ccbca4aa8a5245c998096d1e541498a91cc968f28526d124eb2ca75c8a75a8a70b368c609729daa33f63cdea7abe2a49d278a924c8d3f93ecb28576e123a2546d1a4b8b72afa2e9da04a1386a2254af1a4a92953915eaf9259da2e812f24131aa8acae12688f292ff4351b21a96ce62a4e4a127351272c10c192a2a8ca1ae11773753560d25122dd7d22c7eb3a36b1a96a1ae121a3ba5b7112e6e9676113923d4340d4652c9)))))
(br 141
(k 7 18 0x1433fc57d6321d96771fe9b23c87e5c2baaacfd1757c9f43d9632cc73fd364953947dfcbfa9c65845dbd1757c8f4fcc74db8e1b89f9fc8f31c57d455567e5971e4f9cf1648cc5cfd0e5fca2cfeee42677370a743d0eb187f31cb74dd6c324cb9c93960939688cb1fed370c1c2850726c54a5aa76498229c9d6881f5073b699094b48b1f58f1f)
(br 74
(br 138 (k 5 12 0xa7afe3e91e86b2c5bc7d2a69eb326c31caf599375b266a6ad692bec8ea5b07282968c14095b37) (br 93 (k 5 15 0x1073ed8f5fcfe1f93e9faba4bb242648d3f93ecb31c4fd2d64a0250982cf18eff) (k 8 19 0x891a2699921b8992e5295791f7f8fd9d9ac38501294895c8b78c99294a0483a9e8fe2440512a48a526e321549b295921ff232671d45d1f2673b18264c94a0a3280cb49e4951d50480a828ca2f332032d03886b8541304a7ac64dc64a0b4501424320dc43c4f99a7f4f29280a133b212af15d7483a9e47d3348c60c654947480cb5290c960a223fda84fe86bc8fa86b2c9b47ca741d0231cb7a2eafb2ec5a9f3342712253b519653a3e83a0589db94f23294a5bb510da8aca812ca84e274a3054f3745994ec911e4d94ea7b44969822656a55b2c3bafec71a263c7eba7304cadda22ac815c95a224b3252b764a147e89fd063e514ff9194543cd392941544892e5194065a25ac93748b9f63ab1cd394a5c60932708f65b91a11a55b2cb92dcc934cea2647b234b7294fe4495aa9)))
(br 60
(br 75 (k 6 11 0x50c5d8ff87acc408abc28fbcca7cccb1c9de8cadaae3fe86a7e3ca1a9e9dd243f52d8fa477b1294669e2334fa192931e3e83cfc659926798f17) (br 64 (k 7 17 0x504d1404c924a4fe462c29bd94cf275a1b7a524cd3f4a6862c741474e168529968a5595114a60223f655e529274a733c6793a94d0cb6abb010cce45c93653a1a509cc29d7264a141359294a026989b284eaa917a609f715) (k 8 17 0x8fa952930aa4af7233fd1145c8897aa69234754d2a739b2912d090d56e2a948ab2e4c10993a93f43d4e32512730ea60a026e912a919288a72b6a82850b9304c73793e7faec3ed435d9fc3f91267c576a5251f21a5ca53231bc5d98f1113639b249fa92ff12564a52253855257b919157fe279655091a18bd50a3e3461a7d8bd21ac948cff4a48fc47123f13fa78c77f93f3fe764d8ff26d3b0c8a7ccc4f94f3f29ec9c3ce60deb329cab4286093e3bab6b31fe3eaf4ab45e2a6b1c2509a2272b0d3d075fd1fb793f2de83ccd3bcd91523e9da73653f57f3e93f212b0a734f0dc63a6c6ebfd3ba1899c75234251f46552465098b9413851996891c457d2229dd954124a8cb86035d0914454a1531134a52295233fd295e91aad)))
(br 46
(br 86 (k 5 10 0x8930453972708e144982971c2849125c97a63983390893fdc25c982bb18315) (br 75 (k 6 14 0x50c5ca7c11f85abb0e69a1eb331c87a77a32b6ab90fa1a9f8f29e4b4878fa477b176c9a76a78cf64d7b91d24ad86eacc94b2e9e538d333cc78fa0f3f0bd294a72d5965d9826798f17) (br 174 (k 6 12 0x24481112851071ed1564922bd0cb29c8964a6470a74bfab66389a193334b5236591e4da9464ad48e8fa918ff31d6644a3e45d1f53b0499a728090f969494552d4ed39929014963e4354991a12d1) (br 64 (k 7 13 0xafcfd7b19ec74cd6318283d84306325550d6488fa9edd48e5223c6491e304375c9d50118289274cf27dbc6998e608d353912478c933d360fb1d252a0cb5a2324cf86ce4344c737572679324686ea2e268eab92dd924ea145796e4e8c931cdd5e98315) (k 8 18 0x182a8dbc8518f3916663aed1516e709927fa23531236e93aa69fbb72de3754da1a3e96e644566687e8c91ab68fdec9697a4e9ba7ed244a5c2889a30d08564a531719e3aa029487a2347d30576345011f4b52e4c19c848ae4d14050a33e2a525395951224422592991f4d11bac1122bd2d712550a72091e3b8fa305124246ea15152465b91d43592d12b68fb0494a825ec045a99311c48fc33e9e31c8f7f9361836131f6a65d0753cb7ad6a490fb0a9fb5398a52748d2224354d689c26094d808a596ce47a0dec7234ab34ccb2dccf20e4fe868bb2455e5a9c92d5f6c3b542832e9e7da0e9bdbc609f47d91e83a6f2d45e2a2936f53d1f18e53d1fa9b82db91fccb4656ef686a2e8522e83a3ea79ccadc57126b)))))
(br 4
(br 32 (br 86 (k 4 9 0x304de7fb8463a3433dc2811febd10311222a5) (k 8 19 0x32c5c8a743434a1c1cad8cf2269e4a6fe4b60eb30eb1f2228f16647a3ea71fe5794933b454b76a3327e9934f24aaf3fd3b9c8af15e7fce5170c8ff4ec579fe9dce47a1374ee721eaefb5c993929ee38dd8b12949672af3fc579fe3dc0961424c747ce633c94b44dd4283d95e7d4b5178a9ac8c9a264a5231cc92bcb70ea528c744ae43ea9e7233c8923f071ed23398cb33c9d29d0a225523462a8111227d0f15c6f31d964794247c8f275a254c8f274ff53d744ee3a8aa2e1fe7dade83cec8394f3f45e5a1ba7518f012263e3fe46324bd2a65297)) (br 86 (k 4 7 0xcf27cab27254a2a8112e8aa025d912a50fabd) (br 75 (k 5 12 0x4b53b65cfb12948d966e94248d667dd3c6999f1f1fe5c9570718e8ba3c5c9fea7) (k 8 19 0x265113848ca5a70a22a51febd1324347db28bb1cca93a97a1d4bdc49544c8fa5e9112f7123f05e4784f8decb2e4a79fe8f2ca5ea9c63a6e7232d0747c639229b29ce62255233e2a8123e2234f4dd0747c8f1a26593663a3e73332b4a8a60aaea89fa3fd3b87a7e664c1408649ba3e8391e32cc747ce62b112459064791f31ce63db7883abd8b47c68d3cff11f8798e73c093f3f4c914ee398e3718e7327e9998f3b18e4794eff26e7222f071667d9974f1366ecde2a6b1427d8d1418d131c4d4786b23dba47c5dc95362468743c5727c6f23cc76587b3748f17a5ba750d3fd4f5d))))
(br 18 (br 75 (k 6 13 0xa7039c3d3f409394fcbb5293f43e464fe22cb16e5c9765e94add1222f4dd3a89a4a4733fcda5a94ac90751fc894c8893e8de53b4c304b5408e647956cf0fa7da2ec7) (br 86 (k 5 9 0x4e5152a5292725d952e107f2e4899ca2a22576a5102be9ba50972548a13e922bd) (br 174 (k 6 14 0x155504a0a928094584c8d19455172471d1199f9634fcc78f9453fe473920286a3a8ba2b3b1c250cfb8ca4629e3a8bccc70a224456a65848af44d47592465116e9a3252829c9c28ca032d) (br 53 (k 8 19 0x4fd0747d0f1a2699921b94f4dd1f9d8b341d5e47dfe23c40cdd0753d1f3988cb12649fab4983335445c983452ee7fa770f4fca8b3260a04321a664d3ca7a3f3b23eff27ea2abc375068f96a638c7508ca7315855732b4ccd2d193452767fc3c3f52dcc88f41d3747ed253ea2731edbc31d2db7b26bda12445075367e22ea9996a79ce1eabe04a7aee7f8cf4d853b44cf32e7e27e9b4ed773fd8e63c64d3e660dcff69ce47fa7ea78fb08199c1c5094a609966ecdede8794f4dd071394deca579f7363044c902bdc29293751915ec126ec996a2f15) (k 8 18 0xb5274325c294a228a952751936525a8f91fa993ea51297fd348f9528aa52bd45c5c9421727533c4d404890ea26a022bb788ea647d23292912a15d83abf50d4b51d9c90d375528a8c13f57a6156d10d508dd5c952752528eada86d947f96f4d1156496ebdc4867a7228576284e6549d447dfab6a1b65192919ff1d2467f96ebd19218ec92dcea326caa691545d1f4a4b75ee279655091454a9194b56491d3492d1ff1d4c8fd5e9654749496e7523a3ac44549224487a348924b51d2a89a3751d3296ac90a1245925baf7123f11e839f641889325296599e172833ec7713f43a9e32676cb23a3ea0296a9c63a6e722dca7324bd33c67a0ecb31ce611283b2cc9305522850756cfb1dc83a6e2a81))))) (br 86 (k 5 11 0x8153440c446399e8d1236595e5996a5d99e60b847faf488982a5) (br 75 (k 6 12 0x2cd0fa7ab67da0f3b10723eae6385991e7fcb52587d0cad929a79294b68683cfc50d5b23d07649a60dc876599f23192609a63ed8e67c7c659826399223d4b17) (k 8 18 0x1145496a8d222689125c8e25092254b244a51a8e867a34b5b2a6432d2d45d926e86d37572284c9375827528280a528aaf43269e524ced152dda93f47c5296e64d3c63bfc8387d4069e9d8c77fed6721074ee72bbed7260dd8b2529b9259cabcffc094341d4f22e3fea6a491f41ec2a7ed4e613252b44e1374a7b4ccf29e9d8e6cb429073ec60aca3d95e7d4b5178a9ac9fb26448f632d9e1de46838d14444ca4a8896f193244cd2d6e9129fca6de29c891a6b92dc52a46cb0a757b3c5c9a24e94267b1c8e8ca4694e5b96ac99c81fd96b923ca7274dd344cf2845c93a67b1caf2dd0a34c89548b72a62a811665494e5095e5a96e5d97a246cb29d1f285820812965a8b9d439685654548ba25922858e464a0c7d3b4952d6e84d4545ad95514049d29da35d)))))))))))))))))))
  · exact (br 74
(br 158
(br 148 (k 6 11 0x13f49c5d8dd54cb35bd5c68a82809c34d1926b9a22ed974310938961408b729c5a97255d2c5c96aa91af27688d335ca92accb70c6c24ee12256a32d723a952fd172648c9709a325) (br 132 (k 5 10 0x1154946e8a550902495a2496a2d0b2427f618dd94508f26ea02689964cd34659fb41) (br 128 (k 5 7 0x16120e45e9aa515d1a6bb4cd64374d12e533410b9a094a810a97e93233e0ee1) (k 8 19 0x342bea3a4762a0e77d4764ac118254ac2b2dc4929615ae3a9dafab8d441fa96d2429528724dc5d288c7474ea294f24093319e65a3c8124f374c9271276084220aa64098e2ddff2d4dc8792393c74aba0e7fa6e2dd8f150b09c48196c359224e5db2c93b257255d042a56e6598e6087a3c8b7665691a479a090264855e2a93d064a3051523687a4aaba7e3ee97498e865a862e5696096d5a64b4129371968aed04a9476b24756153543282c14b464ab2a68a4c9e3b25a8b445467e8d8a93051b939512a2a0d2c29ac1a4aa2a0c9c2ed764a2ccc92bcc71932511e408b323ccb63a6ec11831b8a8712654346e1a48ca4d2c3c92b48d1b529322056a50d742d6932718265aa5fae1))))
(br 179
(br 105 (k 8 17 0x15b9559602b5284424ad5b682a4acaacae4a93444068286a2a84a044c9025494240509595a28d12d534ad4c9011d5224e892d0501204752c2a0862b4a657223475264cb46d522374d5f465cb49d68ca496a8284a1aa523e2b2a8ad4a1344be9fa56ae64a1fab7ad485344ad32ca923f1b94a1a43c7f31e2ae121243509ab90f47ec21268d4b4424ea7d92891584e147d094a6362832d257154360ec927e47a5a848c94a64a29e3719) (br 89 (k 8 16 0x33cc952c5ed0f65843cea8f649ae971966b8c935ccb879cc439ae324b9404e1274dd122286b570a324e94acf35c23ede9fb04e632ccf3045621ecb324c11bccc25c8f2dd9230533708ff6b8444f62990a7ea0e4f5ec839017e91e42d5d6f43d9e8b04bb0507648c1425ae3049493a9f6599ebb064d043268a8aa134755c4d9febbd0c84cee4a193454ee3e15a7e96f1f4567e43d572023ea327dcfd45456561fa84ae4dd324ad948c91928ca02c19686792cbb12270972508e160a1c709825f1cc439567086f32e7e2b59f8b4ee66c7) (br 73 (k 7 15 0x22c20e8d9c48da84c164aec4453343c8b6096a5696ea724a4595a5ab84ab1723e90e4d96312c42666b1a474f26e1e2527f8d845ede6f5fd5f23c5c9fc2e4ff3f17255c3ce6504c91c4c11829f5db2c8d992659565b91627cb722cfed1094bfd7687b5c1ce3e3ba864ac39aef43478575a2b5274bb294b913ec1385962ecb74d956c7) (k 8 15 0x2ac46e2ab7b1c539574b0a564982678849fd96bb136679570f0c714a5a95213ca95394d9616b0f2e4cf31d56324cf35cab1f6c74587b32c64982678be6394d76043ac6c729ca929b2c679ae63a2c60a36bb11ccc6798e7d8fe0754d8ee10a4ba6cd647b1ccf0756399eab1076498263aeca74308da5cb713e5ba368788d96425191373fd925cd04a10b9a0a32c1405762de4fa1e19b2cb733c1f65ab25092a4e2bb4d8bb33d160b6b1a3699a1ecb22ccf29c8c6b99e21e67a6c8715297274a76594a133539525290e9f92ecb19e8b6080d68f609f68b32c9b27ca16384bb2c32499295969b27d72264c72148790f25d9ecb2e5562e4a0ac2a8b24a14644f8a52e6828cb045298263c057673))))
(br 186
(br 100 (k 8 19 0xff8e9bb4123260d7509515492922e8dacea8a1f4811746d43d1b8c91a46559ae927849595a5618ed94b2a928ea4b8d13341d2b49e3aa29432dd11576328492b45caca3a5d2364a31c388cadd1b44b51282d0a4a5063a464d141d49495114246da891a47509236da4652552509c6934a8a922354992a228916e5497641d2531df61ba46d4cc70d653bfd67151667d969684fa5a5a10e2328928d1371a369434951b8eca444433e22b89c323a4a328a91132d4345652ac888d968b0d) (br 96 (k 7 15 0xb918e9bc6421d7133d4d65429a4a3254863a1c930af6399e9ba8b19224bb1124a7ea8a8e88f91e92d4c459773722aff5162257487b74cf8c94d5151949602990a693341a49fa23cff0f28fb1e2231d0f4563246602a526e17247c76a2b0ab254692a2a825f47d4764a4cd0f516324762ae115e5396e0f28f6389f24ca750c8f35c7d6590681) (br 104 (k 7 13 0x274d31113d91e3749b4259683ad446d0732d5d5aa9ca52a467abc8d90965a22444fb5594a57b1c09941a2ccb1ecfe10a9fa0cd6a1894a126b13461405a614ad35384546da6b3a3eafb2947494952ab1ba9949adc53652a4907a0afa92a0284844c7509b693ab9) (br 103 (k 6 12 0x2256a2d6de3e844ad42cd0f5a90add4c85aa3a51174814ec445349988ca488a8a92a52be8ba34d021765a95e992055a2251952c046596628692a2247ca569564478e2839e430a656a445154654ae1) (k 8 18 0x1515049120499132409225c91b47d4b091328da0ea928a84a3692c644c96a5490740c0405194d44a526494a041448194d05724888d2649129552282a516da0ac23ea6481848b509b5aa64892742661a5991b47aa622cb1523f93a2751913e3fa1ecb5695e0fe972a49d20e7ea3692a665a532d35c8a8c951d237295ab84445222229152a020f2a487234ad5c24e832c8f5aa3292d449109350e5292d05094049296a9993ee12328ea944ce3aa094a815c8912e48a94a812355ac70b5294992262226f11296125482ce229116e226230163976dd112488b08e329264915494a2642ac8d54892ad532bb15259adcdd1665ba96220d340ad4a92960224aa0ab4af0fe53ad5c2d7)))))
(br 193
(br 165 (k 8 16 0x53c4591f58549639f65d95683d4c83d8c459762e4c755ccc57992638a631d3633c949fed731d762ecb931d567319e5c976608bb33d926313f4d8cf2bcbb45c8c11e8b11e5cc3c4ba9c892ed92578b923c7b325c2285112b4c125288add8e304a5182b76b899244a10a52bd324795ae13259eb321211f590ba67daca7a3e6f48c4b9429b94e5c976c99290932468a129924b492bd6e2d4c7294b92848fa470123f097e8af9c31f8d941266e123ed14060ed3) (br 100 (k 5 11 0xbb4c90ac4b2c5d96f431431b293072a244a528a9772511b8aa4aca9512265ac111db2a5361) (br 150 (k 5 10 0x8f3ed51081608d15cd042958234902b8aa246a3b19172549a329) (br 138 (k 5 11 0x25692a8240b0488a84a9256a0c646393a54982e124692c24549c329) (br 132 (k 5 10 0x54b4c2a5aebb294dd10f49622b8aa240a82cb31c32ca54469ab6aba9290ad1) (k 8 19 0x1414052933b251612dd438ca9a8094d2dd7f50e5286e342764aa0a3a3865280e64b9b6a5ad4d50da55bc6b25e7f6929aada0e99d8c4ae2286a328ba3a9d8506571145c50e231d4643869a8ec96675d16994a2e8ca3abd92534a214c7ae8c15d97492e556199d5c4665668a768b8d18e8d194845881624e79324a8cd7494aec94a32a999d441755d5f632574c117260d364a3861a49652495234a6234520218eb9264709baa9948bea8b29295413062e196e12e4c19284cca63afd1438ca56a6933535411fea9cfd45889fa91855d2b37aeeb0d1495d354f50d41929434fe3b0f0cb34cc78ca1a8e89bb2cd731e224753b495a21a34356c68c9561466531b))))))
(br 200
(br 165 (k 8 18 0x47467b1ea3a1eb7c952921226e9259ae6b6b5c38509495aeced846086798325b9c050d24aa4a1ab9dfc455234752d59b3a50a1acb90d3b9236b92953d6c6751e15ee128492b4cdd324c15993f4a53329ef255d2548cabccdaf4f1827ea4a8d864d15514fd414b4da4a53f24a84d0494cb5324a52d8e929506bf1f04ec968a8aa3622264c95412931545e665067e2e50d2cd0196c1c70a2a24f2541d9230509385ae325296390768bec558b941c1b8ab35ade5ca0f730ab35a3683973b30d68397393398cf3190923aa11095b976d72371f435a62bcc72acbb182d73ee6737) (br 138 (k 4 8 0x1111528cb046093a54a52e122292982a1424c9) (br 84 (k 5 9 0x1193f44ec4509222709a66e99268886d36a3291a28c9832d) (br 93 (k 5 9 0x222a0a024056a9924a8da12a12e4889bac12a244a52c9) (br 75 (k 4 6 0x13f45c3ee7ea4ca4535119f8c9a2cad2d) (k 8 17 0x27ed322d1b2ae7f95b4dda7776e49fad6889fa8de8c8d982405fb8d14a60d849b26ec742451da6b194f24a83d2517999479f8ab8d93c689825a93f4255e4dd8e32d073f4c146c9e191a6bbb72404d13071a306c263a1258c8b55c7f31d0f29ea4b1e8bccd3f1571b278ac2dcaf3051b274de16e60caccb4dcfb639194b5ba848cf32c80b4cd10b7959967da6ec76348096a68a6d093081a661405323c8d2649bc34992c725add424575d064accc12bd8d379113f58e3f50746d234d9114652d6ea1228ec39fe678b9afccc63d8c4acd64f8c983cfc638cb9f9fa84b4c959af0f21a45c6f2610183a232b49464c9bafcdc84d3fb6197253049bbf4c4c4469b1a4d9bb071831bdb96d3f52511b2d2128ca3692a5b5dd285c982fd25a94b2cb4a4660c946ea7e91c449fa5b0746ede73))))))
(br 207
(br 165 (k 8 18 0x1334a44952350c1d5b14e35a66a9cdc9b33a4995622a52b4c455a66eaae6e22cab24e0e8f0b52dcbb949722e4dd8499216ed329c9b2eccf4c8d348c5b18c7b1cc992ec822a649b1ccf48cae2ed230b97eb4e3a4b53b4fe0f1f246538bda3e9e3056b46d114945d99e69a64698e6919764115e3f7908daec49adcd3649c263c3433d6a569265d8bdaa6d12850948d6e24cbb60b5c454476832541d0d64933292c491fbcaa244c9515435c20ad7091b254b60228ac914564b84dd3044fe3ec7888b7494dd444c984acc41d922bd0d4a5c26b929639a2fb) (k 8 16 0x43d095354513f88a8a444c986cac95992a4a12a0c5443d965b94588ac31945c19ea6cfe571d22a34d5356c4ec8e8a8b87099345456572504ed14fd4264b3b2568ba9ea6a924655b53d2b3ee7f292f28a99244aa25c9525252558541689250cb9fa2f618c8d135cfb94cb4848d3426ae63923b7892a3291b4e8a2c2d331e5a2ec50b4ca9a0cfb0d3bfb16bbc8e7f372c2c3a569b9f619ec144467bf4aea2b2547892cad371822ce4a47b5c929a2fbc9860b5c59b8420489889c260b3cb9344c908558509929097e952d3ab8b9a2ed715f92a232bb58d74ec371ae5b1ae29cde1f99e214c1479cc429528ab4c53926479fc53c9e3f93e67aed96445613f48099244aa24ec95171c264c552d83ccc5255b29c456927d2337f0e6bfa3d0d65868cb50d6b89d635659ba0f1b))
(br 214
(k 8 17 0x1452756543422ab2b0532b4896a6569495a25e49d595724951d4556564d0449543a0925649522a51b172ad7091b495a3290a6ca4a7d05fa83899534894a64a60c044c942528895c52964941325ba27ecf7084cb24e133d822dcab26da223b1f4dd8f1123e9ba36929926e9416b9155752568c245694a34c88a0294b3c88a5242b2cdd2f220a0284ad53219684c45a11a66bc051218f11425195089488d2950f65c4552237194a44094aa0b2d720bb43d1b6599e6ba64a0a3a81534455963ed8e6ba947e9718a912b2c449294b01608a527459b32ad2a4459254a51b69952b510a54b2c4b93a5052569952b91724e8a0bf51b4456a50b1c57632a6a827e889535a16564a8ab05c24752524b2924b1b4b50968860ae270c64d142541282b89c284c548ad94891a270ca59359)
(br 221
(br 172 (k 8 18 0xa54751559432a67a76c15c561a4b2454844a2ac92ba96a9487a5b1d6088eb04b93250223ac150881b895d45545a0c643056196a8292b44508fda09a30925621f57585432671b8c94d5062a7e94d1746c6faaea9a611343055aa69faaea251592b84609fa8485dd0d791964d964679567faccd743512256aba835d2ba7ee9509664c2575a54249aa295d6c509099a7e8da475d8ca1a8ea12895176a31c54b44dd4e8e10c758666a5b3eca4cd1b48d254fd418ac445c8a9324cb16b1b6d45c952ad70856a2ae140881b88cb31c9d384a9889b54fd2d2871b68ca411e59ab49d284b5698b531dc26e8b7295ae14afd4fd9e424aea9a84c95a22645d2958301) (k 7 16 0x92ac2c15c492b44277498ea9aa28751345e566a19f74992a2ae116a20433ef2a4cb51d455656092d495a25c9794556564d0446d9232491548fd2a4c946cad7091b495a329049902a6a4729505fa8385cd05694a64a495695958301252a094a6e8a56899309093b25664b93625d6e21a9fa3e7fb2576579c2558b34cc47c8d9e2bcb733c9b2ada250d7f27f1f2a699cdd8f11))
(br 228
(br 165 (k 8 16 0x5445a9ba4a54d284a96998f0116652a362cd5a548af22cab14992a3a94b4c56566918a769b5d1b5a91b63b8416e92a36d39494a4cca2a5286b4dc2b92c2a89498ea2a2a28ad4cff31c81a0a02c104c902b52844cab4a53059e5482cd6a5794a4d95a60b3dc211294a3b1f4dd8f1108094e44b4d6a5d94a5c9ba88c242be2234c6129cb496a935b99e26d3747d8e46d2541d72525414550149492c44499ed827db444463eb5adaa19f626d2792a6e4451b305254b5324949bc451b8e88ea8b11368fb50e664950d4b5414460ec9) (br 67 (k 7 16 0x12530488911384a92e5fa5689f99e5dcaca72ccd760dac4dd8e689a6530d39f9ec6393b878fd9f8fd69dfc6392569a3c2e4812b4979f89f4fcbb25e2e4553f4ce9ecb1525153f889724fe0268c1c385966098f1b) (br 53 (k 8 18 0x1937d17426c68abe7e18eaf26cd7c791e6798d4049d8789b9a6af1ae95c3ccf26e95a868da8f3f3985f4253b35caf19e8794351e7e7327860b1c4e9649b4244c9028530e4c46b324ce827f8af425a622e362bc6591e83b4c65a0f3315e8b3051b278d322c83abc6388f57a66459824f46c3235c9fd3c59abd3b1588dadcfd23cc12827f8ca69a36611e8c11828f0fe67a7ecb18264c1d1b39880a65111a44c956e1204c942dbc15e53966c1324cb9996f638fd535a62d73351509bdb0e5356b0e699b1f43878659cc659a264cccd39f919446375d2469fae6a195e8d82facd8e4b5294fd4f4ada6970cf88a3232cc1275c294a1246d9315) (br 39 (k 7 13 0x57aee8399e7fb0ed311748d29a293ba89194a65a84dbc5365a8aa13630d14451e3dad633e86324b9838cf7e8cf1774f65ccc608a6a87694cc64d14fdae8c93052e2bcc14092b3ee8f3f1ae9593b48d6eb5895d75732059619eb319eab18e93a1c3c94907b795b50e1e62c5f5dd3b9f9ff1b) (k 8 16 0x34d3f1a2af22c47b1c83c6c428d7304d130c042bcc74995c25e86578cb325664752d6ba1a8910f41da64592e57a9c2667e32cc758c9b4f8c131cc97f8a52e4c157aec8393f2bc9743d0632519b68d231da2cf22246cd194a4a4a63a9d16553468b3c49976221a311348d117652284a92e4c133c8d9a65db2cdd1965c90aae952d14c863a24a7196b285a28a4c344c1455265d18c42aca168ba6f10f5fd3f499ec508ad1c8d12e8a225d1555b3c434e6429528aa65c21a32918311277412644ba2a808fe4e8b486a229689794a2a848e1306465d2e294c750224b512368ec5492ca4896494314399c651b4742e61e9fcac8dcec8c8c1a091268cb54a33)))))
(br 165
(br 105 (k 7 18 0xe14345fd66a78ee9b9ae8f94f47d3735d1e324d1338e223cf63250a2e50956c9484909928d123e57c269ab712548d1f5a94a1331f5c942174812648d1d54d80a12fd0e18f8d1385af1b282495157092d455a24b60307) (br 104 (k 6 12 0xc748c6b94e8d87fc7d8e930b78fa6e83847a2d4e530935799e6311f539ae6791f4dd8e731165b9726399e7b16a5c96e63aac3d90a4c8cf47e4a6b85329c57a4d6e9b15e4d96efb) (br 107 (k 5 12 0x50ce69196683ad4a52b4a112580a12bb2465d91d59a02c121254a52b7) (br 103 (k 6 15 0xb52b62252a448116a6e95a99132409224eca42cc5dc8e2292a8420e8b5a8a153a1e4b859ad58e5790723d565293656b848890a4788fa1a0ec913348d16c1) (k 8 19 0x11126481404459f6444a721493a3c479730f11e7d9cc478e6c150d0759841d1e42982b31ed2e2cc814d9073ed3f14f1f3fc839362cd4e5f166970f6429dd7648d4321e45a4c23d169fa1e1d4b94bacc59976b1ced6ec92bc25d66a1a0e8d847acd825c91d4555ee12ac87a52b782fa6e86d1843d6743cb892d0efe3b92943449d0c8b4789dacc4056aa08fa8b8e12364a6d24e43a762b166411264d9274ed675f28288a531d8f8709929b17c499dcab22c649c2b3ad8479827354d339b8c94a5f6c7)))))
(br 67 (k 7 14 0x69c048096a6e95a991325693a5ab845aa3663a84568fd41d1b25da65d881294995256150492b8596b92a40e65db2cdd35d1b4c8cb31cd7528cb35d02264a52045d2a292e56224ad371f5413f525455c2174a580b04ccad2ab8929cea287a5a84909ae907304c242952d1) (br 53 (k 8 19 0x64df44a65a70a227e97435ca7878be378d7c791626cfe478b72ac815799e28e83a6e69abc6ba570f33c9ba56a1a36a3cfce64ecd72bc67a1e4ad4351e7e73278cf384812643f58e2c936849ccc3930cf5798e1fcc7998d133d162ccff35c9fabd096988b8d8c71fc6591e83b4cc116e60a2c5c9571b278af18e6899e8b25ad346c638b723d5e99907459828d93c3235c59abc99a1f4f4ec56116b73f48f3046899e6388f41da68d9847a3046999e8f18267a7e59b2c599570746ce612650956e112da68ba992051d3250b6f1c22e8a137632a0a1a848d24352528286df50227f2327f2b212a293b2546e225448dc44fd4250d5284cb44c1465178e8929355122592525195065b5d12b304e631906968cb918b7234ab598a5424c9285a69714160942306323049d285c294a1241d2546d9315) (br 39 (k 8 18 0x2645d21468c44b0b044651799a868e9495154391a76152d2a2b335165696e242e90a436225858229ea4aa68bccca2a87234ec99a8b2b4b7123f1a64461e2bcd3548d330847511327273343d09428639bab0d149bd447f93ec7a93334254f5d887c5d2354d0db78dd2936d424fdd293b41d253062b7318e31dc231cab3eda24cdae1c28ec95073f5a623b25267075859347132266caa6afa4652349499349092e84cb44a12a5193063a18ec134509528c72d45798ecab05c22a2cb30499c1c8ec95935d039b2c832ae1e324852e66624d8e2acc724d5e172fd58507455a681246319062342b22cbb59907494c73f5a6970471dc7d435962f84e8e6cb4788f6cc5f1cd3b9b90d68d5b4dd4e304bb6b8e12ee0f1b) (br 25 (br 138 (k 5 12 0x56d25a0b0431d2588a84a9182508d2b8aa2a0903194252918e60b845260e8da4ac9) (br 93 (k 5 11 0x15260c45291746b9826799699112549fa969825ca0284a36a52a244a52c9) (br 183 (k 6 13 0x92a8296de48bd94a7a7f514a431dc24098288a240decb31d266118e6e9830108f35da64d98e7f1025ba742d4a5708d24c9426489732d82cf) (k 8 19 0x968d264df44a65a70a227e974539667f8be9d93645923b18d13055e8486b99eaf1263f99ec734c6bc3ca3cfc60c6ce63041c912854042bce6a72e656b3c9d0c8931fc578af5393a3f99e731588f14e67b047090264a147b9312634d02b9a361a29329ab7264cf4298495a5243d1b4255192a5a50cd311683c8cb3c98b31a72b50c69d3fb697222185322254a435c264888d952dd2aa4b58a2cfd414ce4641e368b88ccce3a4751945d1b9b95f3fd4f21a9b9ff3f22269a330f5165646d339d860b84692745d264c95348dc764a525195065b5d)))) (k 8 16 0xd264df44a65a7e97469a668d8ce639165793f46c8943d0129c65a74e79309947487902148aa2bee68d9cf266110d4493a34d4e4fd4f67a5c5b91b498d1305124eaa435c55acd0d448709568babc8b46c7fb1d2622c972bd4e58d3f10ad343cc718e9767892c451d4ed74689ae2bcc932cc734c8b46d2632d4f1dc9b4dcd743512385114753a26cb332d9f6f18e6b865d3d6326d3e324c12759e304c7325fe304cf57aec509115489d2a5c2445193858241d2546d9315)))))))))))))))
(br 158
(br 53
(br 96 (k 8 16 0xa52d4991ec4fb2c93224c7374b30b99aad21614c9725ac74a559452cd52da4ab2d122a4554f3f69620d433f5374d51dab8bd8b645a14a1a469745491a874b8787d19d2d2cc9348e4e24e9f24eaf196a6a56a1c3e67412e22676131c99a46accdd7146d3f8e9271069996691a8e49ae2a1c75599297196ce4a1a3647d2b283277e8759c87d1d43edf4bd5364a31d434cd3f46e3a11baca829cccc7f31e2ae126693a4a173891e5495666a16727495235ea5b01) (br 128 (k 7 15 0x81284cf17a2849b5a9c26e850ad5a6688d355cbd5ca6434cab2f4d733cc792a3c384992f4cf92d0c5c902294b56897a24ea52cd8e49dba294d16badc24d7259870ae4b5699ba6b859a949967bf41c2b52f5a65b9ba34cbd67c1c4961e639a69f95d99a723853f9689cae553918c7948d348d3368c87dcc9fd3e4ecb) (br 112 (k 7 14 0x4dd453dce575584324b92d64b6b24a86d345351533cc749e4a8f50c0ffa1aa69b47d3763956315af1b0b36494e5293a5596a34d7a2d5ae4ad234751b628d367c1c59845a66b327e4e666af64892a563d91e8db4d722d469a4ab92ac33acd8e2cc8f29cab2d59e6bbf46389927cbd17aa529e7e4797728abba5c6fa799ecb) (br 104 (k 8 16 0x2e4c708b3ab24b52742bc8334d72679664e83a8dec921c815094e85041a2ca14ccaca7294c956625b255c83fabca72e5256498a26739a1a644296a1bb41475594ca524fcc7564ab5943f98f2947455ad4a59c81c8d228a9541475292f6b48fe995669a15345ae68329a9f8f6d311663aceae29a948f65995e3fcfc2ace70f55c6393257d2e86b724634d4e29ee64191e4a49fce4832ae862dcb56b893ca5398fc6c16ea52749929e7e29cb73248da661e4fd5716b2716e539570fa787f4f99ecb) (k 8 14 0x2c31d534bd0b5216e2308bd296c25c559476a2c918a51432e369fdc5925c565b0a64265a65e98e294cf2f4928c78ddc5595944c99e86c7592a124ab091553cfb494ae95d4e64a8ed859214ac9a8d244b5a645d5d6051dab92da5891bf54312ea5c94cb8785ec94cb41e2a99d049c96e65b12a1a369289b1cd4b21434ccb9f91253d25919bab940840af44e54b92a2eb91ba1fd6964a66c232c3fe96fd49e83291322657d52ab24a4e22147d23ea5272716485297a9926a5e9a66eae426e7e6e99e8ab25022954d4d492a368aa768bb2447da6bd3742ad3b5356e3894d7eb1ccf5097d564529734d0c992a2f35a8887972b5b2c5b9434d50c94bf68309)))))
(br 67
(br 104 (k 6 14 0x9d25285094c9566495725498a990b592d3429c8f55a4631d261495e5695466aa09d469282555749959b0493a7eab8fe2d5a62949d26cab27d8ecb) (br 132 (k 5 11 0x4c90b2518e6b9a6fd16a528a54c972cb17a27eb4a9a6eae4a9b08e2c88d731d431b) (br 128 (k 6 12 0xd705ea9a996999e6390b252a6598b92d5a66e9ae2959efd095ccd4b4fd234b5a66e99f0713f545694cd395e8995a94a23d72cb2925485d2c25cd35324d5235e94ac1) (k 8 16 0x28561564cb31d4d142a52f4408b0c3cfd4b6d22048f4dd3249d334b57212691b329fc748ec952d9c9252ae5766687d06b2c111d5c54d182bd9cd445952d1532e5374ca6a3a97a5754b4160d244b582a9142474678fa50c953209325d7263956b302e29493a58de8fa9c40a6ed72ae63a3d82156b329c8f16649b1c95a4692b4c999a6d733dfa4556112e4551d69d2c92a1a8aa3a8bd5c4de2a2e64a91a2f331833f838cf23c2493a4c973612828ba6692b1c53897529bc9b658cb23c639361ccd3408969f133265964da0f3f18a63bfd1f8db843f51b5a93a6285aa2e539e49d2466ea05911037114f615057218ae15c512504dd4c91b384629c26ebf55329))))
(br 39
(br 60 (br 96 (k 7 14 0x9325c9f2ecb333cc71372e64e3f52e2acb9878ab2cd8e5dd0424e3a92afab2a5a9a899a0ad2acb44474fd54a8a2cd92639724ad25456b2584b0c56f2b48bb49ca5c5682e123a5665a8ace452afa48d25aca6b01) (k 8 17 0xad8fea2a72c935c5e932aca9b091925e933291295c93217a5cd85922a49f9bab926612810a7295925ca12710ada2acb26707166fd648fd534b950e134105eb5cc733e12a0a8432cb323cc5649255c8a6c54b0cb4fd16aaec96b24552d1faa1d5d1b0fa4ca4aaed8712514c724b59c09153f45c96b250c992972494fb57d9761bc9155842e6c2a1cb51d25aacbf6d2127b08de63b2d07142fda092548d2d31d1b0c77ea2a92cac92a5aacacb5d1fa8d9973f9c863a4ecb23d2546e52e11075a9522a4a514ab5658b32859e32d2541d7611ecb2ed7232c8f63c045396a55892a1ab3325322e4ab31cb565853b14c931e36d1)) (k 8 16 0x109273512128124e8aa3f4116a0cb31cd34b8cb9f9ba815057329172aca726293aa8a241f4a53095746d254e5094095947517a88b526451e5a8bae4af1a46594e6e972810843111e8f88b8b8fa71a0b245293a2f52d4c8e2265ba23ca51556a35ccb33cc73750226a40b4cbb2f447966c75cc0417cc922c7516a5cc95434c8f634cd731462b3c62a4e0e166c9274b51075ac8f69ae4ab192bb16647b1ccf1765996ad77e8c735cab8d93326693a36698a7264434e8ff7727eaf99f6114a6f31d96e107f458ea2acc92d434d665799299928ab95e992e43a8fe53a9449ad56e2147f073559729d1564eb1cb5658b724cc52ac8b27455b1e36d125a204994b5156884c8d264a045994eab31d3725a93a6ab9a0859d5d4346c2ad666b99653bf48dc74ab98f157091d50c2e5c264cb67248d59535352f602c1))
(br 32
(br 60 (k 8 13 0x2644c972bd2942e6524c961648b984a04265259497229672849c4494fd648c92e613410bd5649933e12a0a8450d2523a92d85922e5253f47ea2ea1d06f23f54d4747ed06d2585434b54d152aebf525ac88b1faa11d45c96a3ac9672534fd4e51b49652e114a2ed523856a63859b2cd35cc04264b565a3692b441d53f8ea4a264a92d4a54e59225a92a2b592e492a2a5ade496a968eda492ce5c2688a526602c1) (k 8 16 0x1a66ed054d1bb594e532408d32f4c75cc0420459c05415cca459a362cca75a87ea36a533d766399625a991ecab20437b2cc75c9594a539629294557ae106ea64895e89932cc7375722e56b090fd26652ac8b99c8cb50d0714a6290237532fd0fa40c96820c2bd272a52043db0852984579b4b515930ac299132408c44924b3970b24315163a85790a992d56b16b4d50d6e2d64a29c5c93a832ae361569d2d596d10fb539ba5985f6932d12f594751570aa29a9496885a9929fc752d9c959535352f602c1))
(br 25
(br 60 (br 96 (k 7 13 0x13f43d3b33c2ccb547839a9ca54088f33c7f55a6e63973410d267ab22ad5946d3240b448e93f5488f2cd925c8b0a372d45525ac8b0c56f2476d223ccf47e82e108f99f7b4fe3a5665a4755992ce4535654c94b01) (k 8 16 0xbd31cc51524c90a52b246494a5eae42ae524c8b513639972a731d922955b4fd1584a0464869aa4b994899849c44544ba8e71205922e6134111d649174cd725854d3f525ac8c7196bb46c4caba92d87124552d4744cc9702454fd4947ea4b61bc92d3f51d20e7e8fd4497359b4899b2d0716afda094d0c92e4ab35d52fd50d1b1fb259488b4945d9a66798e65dec8fa9e53ea7a32d22f8ea45a4b2b0b2bcac35d30ec18be3acfe72e1062a650d2725c98f253f492d65c2a088f966d335cc733e12a10bb6584cad5a632d7224cb52aca56389929d7d224a52859f01192558b3315322e4b32d4c7658c735c8aaae36d1)) (br 96 (k 7 16 0x96a2ad10d7194a7324c52e4b331d5e25cc718e7f0fcafaf865aacb931e1e4d63f4112b25d2731d4bab8d72e4b3b0a868d8cb29dfa49d3f46e3a264893262ae10c94fe3a384c996ce448eb2a68c75ea6b01) (k 8 14 0x1095448ea6a812867ed04308b91f4e219663ae4dd48d3f40ca49c98a4e909a8a241e857a647d294c22f46594e6eca49cd645ea536114e3ac25024e57d47549a88bd2d4a72943fa645796a53a04528842d502310fa8ba8671a0b242e53796a3a2d4b909b5a97299928f63fd1f4fe3629444af46997a62ae49cad2a894aa0ad60e125aca5a49ae45c9a626ca75d83d56d4559b245cb1c5ab3c5a99ed77e852cfc6f23c478df4f33d96e1065a7283a24e119e6ea657a1664d8aa9918e65a056a25a9925a895288f165552cc5db2d4329a5996ec75cc04458ea2649d2d45794e859284eaacb512655b1d9609d6393265ae45caac6b996b58d853a94812e4c516a5cca452d34458853f94e62a656ed1)))
(br 18
(br 60 (k 8 16 0x809a23685a5ea2ca117a649ba688d11fcd32acd731d1e2f4c931cbb338e235cdd31cf7251ae638e134532384d12e8a1344ce389394a46ba04711aee1212a13dc6c5a94a1c2b5678a163825dc2b3648d3374c95c8c95498afd0bd564c533dc216667b8592176c92e68228234b26922ecb980c1c4c9729c8932f49994854ca4b914a67c25024a53938840b24b9a08a92e44497292d64b09fa92de45c90db0da4b09363798f411f6a0a4b2924b3970863902a511eb914ab5808b92a4c72d5a2cb0933e8d252865aac3264eaba66acad3372e4a5b1e82475654b53522b415a559688a9224b9283795a44b91b8a94d92891aa5fb5970831d1b45a7f1d4b4752845263aacc9672294a6a6602c1) (br 96 (k 6 11 0xc7196559279b98e4d5734117648d1b4ba96939518e8993262ae10dd2d64ea5a5a5054d544898ab442a2b53263a3865b3929aaca6b01) (k 8 19 0x1095444e572810cb4c9fa40d0424b415c8659a691a82b940ca489109b2afa8eab29ca52628a55e972272a5108a232c5cce49cd8509409592b3394757d25aae8c2bed26a220e5e9f48b91e1d5965ea94456d2848c22e529c3861ada64528844c98a5e96a3120e91a2a81a0b245c93747cc934cbb35e3619244973252950d4560e20489274578895390229c815ab24b97e840af4c92e444a9453a7596292fd47515115b483230cec52712c8925392728e9d4a48e28b0c25a973254cb84136b512edd4c8a5348e20ca308a26eaf4b9a8ea5448b54084bb4cbb2f459b1d73011160af4caccc72e49d2d64a2d4c78d89ca6a516854156469126538fe57a647d204c9314b92d56e2d4c09cc6113a5ac9c4cc5596d1)))
(br 11
(br 60 (k 8 18 0x272948c7ada8ac9252a2ae44a5724c85ca8b61648c9164b9266128113284972a29c432c8798f5b2046964973411526297a63945649252ad724544ccb4fd496b22652528a63d87023f525266638a97e8fd6ba8b61bc90723c9932cfd1fa3f5125cd66d218e93a66cb41c2ad4a5abf68253454bf51b1fb25948cb23c9913a679765f18e7513238a2c5cc9672e111b4352531cfd24a63d65c23f68234cdd31ccf84a84495075a9522a4a52d59632c9767850a64a55d88ba958e08e47b2cd35cc04384814d4c98d8e246d0a2e4a72a4b53259611e7fa1aa6acd4333cc91a6cb4cb4423ca55398e54d6652c6719f271565cc3c7e972971266299ec7266bba08511a559204a6aca8eab29ba65a22e5411454cec2990e2c922492a9abea828ade4b09fb691fa928a58ad65c228431d1bbda7f1d2b32d23aacc9672564a54d602c1) (br 96 (k 6 11 0xb31024ca5a8ab443250243c34a7caf5598e49e6e14e5dcb5355cd04ab996a1a3632ca77e9274fd1b8e859d5d3331e2ae11692d4c98e8e13265b3922e48eb2a68c75e8b95666b01) (k 8 16 0x4255123a9aa04659fb4106997a6598e6ea4681505732918a4eaa2891fa65a36ce8892e672aca122b2614e449e12acb128e9444cca6c24e50907b6138a924e57d47549a88c51ba8a98430844210c43d14f5b14e1eab6711a682c916a649163a8b931e4a3d82255e5ab2429d4564956bb13a5a91ed316a47b1ca29563498eb916ad77e85c96ad32f499b145996a999a6c933e0e22cbb34cd72ae360be538df3f57d4f33d96e102ec3965a253941cb71c4a09ba993857a204710aa4da656a19e9928e89528bb13240b4cbd166478d2a2b1d73011163a8b9274ab1414b4dd4a5665c992992d64a14eb531cc91124eae4539c4858d862992851f43a94ea515e87a6452a9ab55b8b92ac1cd565ca7449d72c72d596d1)))
(br 60
(br 165 (k 7 14 0x2ac8ea1a84a5a94a022f4c9374d192a86991a64b8d134cab35cc792a3c54972c494aa684e97254ca454a676170942324a1426822e602fd212649a234692204719491f4e53f70c6c35ccf708b32ed924ccb94b682a4a030716623c8119eab31cb9a084cd05a2584a92e489325795a5c217348ef69fc74c95954d9ca02c1) (br 179 (k 8 17 0x3f492a3aaeb24aeee45dae4abac225d5d7ea1a2ed455764a585258ad649694f998292af618ae244564a31ec3812ae999617ea1a584b0ccc99967571b62a8ede4a2a5a8a9fa8eda4ab98e69823cd157e2a8ed855750d0799892e042058264c555d878b09935d215fb410cb29c932cd823f455a6e63b04b9a091d4b52519315575a3491524ba3e928995daba8a8fd508e249702a09a3091faa094192a1e4cd3f918bb55e2e96c049fa5aa2881212713863646d45929fb29) (br 193 (k 8 19 0x60652812649c8b22a739576c2c9252aed242e4856497a4c8853f49940c249c89994a2a2661271063a5d895cd5d205922e51f84d042a9394089fa9ecb23c9ca4eae952fd12f072668babb1b13a629528ea9a5ef54be32c8f46c62a64fd3a8b0b2d4d50c94c6d079d8b0b2c8f41efa18efd46d162ecbd32cd792b84434fd4955970a8231cbd84a842ac81326363890a5054d658c924eab8da87916b34cb4432d077085a9ba68d65414c925a68c79486b966cb41d4b011f66396624fa321e8526e93abb6147cc7a0863d05a24555d24695a2a92d648ade56912eaed05c228431d1bbda7f1d2b32d23a96a86acc967229602c1) (br 235 (br 207 (k 8 16 0xd1ab8d7338bd92a6493aa6b18b331cd792a3cb190fbf91f33ed654cb3ab8d72cd47204973389731d0f47b046798e43d3f34efe47c9fb596334eae56d632c75748cd35acf655d6334d0f47bf46791e2b695cfd2745d4753cbe5352927e9ba2fa929bd53a9334ac99cb529be86ba7c6bd3e4a12ecf51d4f9d90987b2c3254d9c9a64cca12e6822c2a0ccd3f7093f48d2d45e03070d74f8de479fe9fa3eb489f23c6f54cff47d3f9c8d1a48cb35e12586531b) (k 7 16 0x55d454cc689b47f2d49487f31cea2493f5fccfd48cf5fefa9da1ecb24e34d53ab98e87a3d430c9374d14c94f3ed97250e227f39575271aea9708c72e60231d35374d73154231682fd1331964dcfdc2a0a9235ccf8093952593071fe9fa3e2d533b493334672585911c4a13461258652a4c6c63a76678a9324b919ea7a7f5922b795a5c268833ef69fc752d496722ecb926737a094d4d602c1)) (br 207 (k 8 17 0x408e270942809a2344c92d4bd92a645992e34cc735e4a8f2722e6522e509409092e4e24268248d454cd2726f614b4a6ca539495c224ae153459a65a22cc8f35e02cb0a9295924e572388b32ac69ae4b51925596a5c9aea97085ab252942682508c71a6b980bf4b0933a094234d394fc95a4692a72a0ccdc233cd74952d45e03070b55497693925c093f47ef25acd12d517b4863a7d1f435534fe7223e6bd85911c4a134612424d1a49611c4e194c6c4c96a2cc933e8d25288f54cbb1356296121596ab4dcb92e6b1b1e822471d5f5654d4bca925cd0569565a223ac92e457667892568a94d92d6492a2b795a4264a52e6c22c8de63a3f417089ba3663a7f1d2b32d2b3259c94d594a54d602c1) (k 8 19 0x84a04710e2e128501266368fed12822e60254d1748d332e691a67bf2f94d346b9a4699efc4a5c280ea4ea16a3fa47275a52d4554529f33bea7625a8ad854d87b2d43156324dd345320bd87a9eb35e4d73ed972525238863a669fce55d49c6baa5c231cb98090142535374d7315422d4c5a0bf422aabb4d3f4cdc238592a0a92246d333e030717f1bc8f3fd3f47c5ada4aea673970863b85924e5a22faaca9b6164471284d18496194a931b0b27d96616691c9c9b97333266bba0941688a9324b926663a369fd6492a2b795a493a668fd05c216a8d98e9fc74accb5159c94d594a54d602c1))))))
(br 165 (k 8 14 0x4a4b2ce469b2224b29476721f7395e494d8592811234556922b871f6539a659d6c6964d045f5935114d2664a3d93f51533838b531c44a52c91a663ae5fa3fd1f4fe36e117a6b97214e679a6c94d5022e7225f6a2324b9a0c245e9ba6998e166aab4d73011163a8b528270a9a9499299928a5324aba1e992d44cb14ab8b687a9d6e2e45bad55731c47aad0f8db4458569525c2525a220457aacb931e8216a64a7f1d4b6724d602c1) (br 179 (k 8 18 0x6898341424b1aae4a5019f9018790f5451f84a361827ed0496a36e12c2a0c274a9709b14e8631d26919292f5a6599092131b2373f16a45c3c60956c739841da69f9cd1b274c12368b0e660b1c321a280a644c902b94a468c245620460a9484a74891e82e503295454127e8db84c122f0122e8fc252e5045ca83294050942e0416a6293b59585c2a8aca38682688e12f565504d160815532b52f4c180a6a282bd2de135d1722526164aba25aaea66c914509a0aa2374b52e6021565a9724ebf56155d43534a6a869917b2523f1b70896a3ae14d4afa9e8fd050160aec4dcc725a8bb268216e92d04c9545a2196ad94e92d64aca376924b51585c23461315) (br 193 (k 8 15 0x2ca5ece45c933290c7376525ea3a5d4458eb39585928116950c7d22e5852e456e6ae984aea1e99a4e8aa05934115947492d054964d444c93a38972ae8c92d49d224b9408812e682a8c24458ea2651d4a4c92d64a14e99314b52bab9a956e29b394249c95693ca636424855751565b44698ac8fa8ece54d50d323d8b32ac4daecb923ed3172c735dfa4dd5b50cff4fd1f8d8d31a68fcfc8accd1b83847ddc47a6d610fe6f156c765b844ce829fa3646dc26888bab341132e13262a0faaca7ea88eb1d50e7218f41345391167da3e59b865a2b2b0b8551133417eb041ba99272813857a11e99196815a84caccb731cb5688c7176cb5c8bd5f54d6092724f7325a91a5d4b01) (br 235 (br 207 (k 8 17 0x3090ac94a4374cf1a6495738194a0410730b32b4ced292f51722e7164d0445d935125a4a53b5ba2ea68b92dcb5928a6d0529659294e636d1166455a22053731c96a6ab9a0867c752d9cb048a88f928f634cc7166c90f647ae5fa18f6b5fd5719d8222ecf2fe9bcfd4f6595734d3f0c239a73338393f47c8f2ae36e117a4e972324852249d2e4b54d502535254a535688fda88c92e51fa0c244c96a609a24a52354c99a7d176b972247815753949d1e5043d5a57d2d4dd4b56701) (k 8 15 0x1291595255d4e52930b2416e5794e5a8b55ce065210a34d725ab253584a0422e976255d51c93a668164d04a6a4a8d94d50cb7495358493b45d4da0927948315163aa65259cb440c2cb41d7a5284dad4a5375324e4dd408b72d5a218e8f50d73012b280ac2bca522ba8ad6501525293094f116fd5352550d071fe8fc6d3fc09576951b4ccbb2375d2c28dc56d223c4ca0e8fa368b0cea18f647a0e5f1d45ec9672e11a331d795a51f5851d2b31570a6a6888126ab926737a092d49e022a68da2da9514969d672c1)) (br 207 (br 128 (k 6 10 0x992d4c13444b92b4dd07ce8cfd798e8f12d2d532384d22d502449a260b5c4e56928a822656a6e8a53065ab3) (k 8 19 0xbd5f4c2c9173290b7c0a4a9c8aba3781246b0ce5928104ce0e6ea2a456b661107494c3c908f264c2109247ea0f815a43123e8b95b5a4fa7164d045645ea2f4152593512d2968ab4a53b2725ad356e2dc4c93ab347cd72d64a1326497341565494a59624f2924e9fae69ba3f398db445992d455a22045994e62885659baab1233264f3731c99a5a9aae6821931d4b672c10b934493a3e4a3d8d331c538a559b246998eb97e88b22429dfc63dacbb98f5712e3f12e5594a6760869aa699a7e5f5fc6b9fc26e7e6f33c4b98e8f53d9623ed348c8aa7333838d734cc732cab8db845e93a5c89d17a42972c92d5354094d4d6a224f294d5a235cb947e8309)) (k 8 17 0x42529159475394a4c2c917a17a5396a494b55ce06524a57d564429725ab253584a04535433f6126285c9fe8aa1a9721ab0d75471ba8aa044294a211023122e3ea867164d044b64e8aaba535432dd2516f35849575751549d33a090949e520c5458ea991928e96b259cb44598812ac99cdcb9a092d099a0c55a20eb1d4b672c1030b2d071ba99272815e8398aa4da656a1335996e992d5a218eb317a6898e8f50d722f54d4d58249d4725d4b01352515163a8a520464a649d276b5276b97e8fda18b5204d726c892e4d12f64a57c3f1bc26cbe3acfd4f33d963f54d31c8ad5d4318ecb47945454a1d5d3f4ce0e35c5596a45a3c6f3fc3acfd1f8d8c70eb795a51f25b615043ace4a0c7463c5582e1))))))))))))))
(br 165
(br 60
(br 96 (k 8 19 0x46c9716c43a367fa2d2612d8fb0eab91e8b4fd0f18ea61fa2d87c2371f45a9eaf93d3f25ce611e8b29e739984f55d3f25df6a7014ea71f4591e4388f49b1c2b4a9a03274788f8784ca3d2e25cb51c29aa225e9ba64d1493a7e99d4ce624e23c1719d0ea1a4c43a84ad63972b32869b941a4a0223c6749d1b2b6a1c3da20e6a72cdc263aac29c99294ab21ce631ab6a1a46cf0fa599694e549505016b91d385354058a6e8b36499ebb) (br 136 (k 7 11 0x2b4ab27e2963eb314e55a864a4ad29566cf13f23d6629c52acd9e4db8447d07599372ad9ebb374515762a4bb5391e434b0a3cc68a7b2d143592f29599bac910d599360a6b356d4e21ea7a0e47acd56678b329ccf64b4447dbab4a7e50c8f47d37348b52ecad3268a27e92c7d43c388799eb34dd56c7) (br 86 (k 6 14 0x2349d2accf29d8a5a8994d48d33ca55d894a9aaca354124693a4a99205a66e8812cca563c045e96a5d9ba34d0f16c9726cbb67c245e9bab9) (br 131 (k 7 15 0x11d294812f41a65314a3d1a55ba08b356c69a4b242d6723fccf99a7e284ab2a4b545a36d10d35c9f64596a5e9a26293661c695156626dae3fd564551d67b843fe725264699a6e9aa5a8b8b525c70902b92ee4b01) (br 126 (k 7 16 0x409ba52ae4698dd5a4a64a6b6208a224b5ba4a8a40b246497238c2432612292c9536c25c8154975997a5ab24b994a442654d37612a11a604d4896a42accbd16a5ea9c53a959250d041cd66479125c9362cd5b47d3714a5aa9da60ceb323d8e2d59e166bd2a5592d4cf6bb845a855ad59e102b5294a1638e14d4812aca55c952126bea47295644ce52a0a058b01) (br 141 (k 6 11 0x8112545ec242ae5091925ca127119284a4484a844e63a9a8c7648e242932d1087d0d0d639325d8d38fa6e34cab478b52f5aee1) (k 7 19 0x17255b1c8d0ea34a74d7374d13248ea4696a029497a2f61256d45648d3325a2136b52f44a566c93745653a64b464a27e92aed0fa1a642ad163392347da64b87099248acc97264dd274a12e4d12f4a2b4c649a668a9c6497a691725097aab35e4a8f)))))))
(br 46
(br 67 (k 8 18 0x80aa2892024ead2590c2a8ab2691c561292912046998a8097a99292ac90234cdd4cd04274a52b4568eac57088fa4b014c8ad44ce4274ad315c2374c544922374c54cca48d95a23afd08f5994e59e6f2525a80c1c94c6da60cad35e9073f51b629bab91560974cb14ad2956644922265766e8c56989163c442457a5799e699730915657845922b32bcc54c8c72d459d6c2d566692ae220d2b52e4af83b445399e4dd5e638f635ca75d8734dd561614c8ea429cc6e9c2b923ec70be87aad66c1) (br 105 (k 7 13 0x2cc893145a8fa4499e6385ec945f5994ee10b52dcaf539124798ac907747cb3ad91f92829cfd1f53b442455a449ae68c2429cb35a83d956b36898e5e8993452762c04294b38ef4f47ab69f86f23caf53840adc3f1ec8f8f8fd47c3dadd66b9) (k 8 19 0xff43d6e8b1fec70ff41d16a72ac3049d5b90f5399e6395e45caf14e5b8c143d5e8b23ec7b988face83d4c47d1e1f8be6795e8bc9887dcc306a71f53d07c195631df67311f6395e609f65598c43d566081c83f3fca62f4ab31a6d8e67844a7e9b41d5e182631562594cf62ddf7430b92f4dd305566b887a2d4e3d98e7dccc324b9344c15b8f626d5e6bc8c29c8b1125cabd8a5b860abc9b2ac4596ab7688c12adba2dca5305ae2bc8f3045c9825bc7d8e93172609c268a664585f10c68982809ba671cc609732731c304b7458e65a83e3e25d1f1cc5ca4e39a76c74cc5e3046498263c7d331f8c141cb71ba6ba5c4db3e9db1ede0be9705e2fb1c3f9f8b935c5b96ad13051f4cd274fcc73786890a4499c514e622299214a794a2d3f15ac7678992245bb444ed56c12e45cb261e13a3161a6395b5b51494b5cc12e55eb3)))
(br 39
(br 67 (k 8 16 0xbb11e932acd183baee463d95623d1b31d263b2662ec5bd18f60b20e24cbb34d4e558d31ecab478d32adaf730429525a98ad3538a7b5ca7559266394c3454e5798e41c8da9cd731da633d1f1dcd791d6c879725d97a6e95b23da643dae63896cd51f44523e58a12a48f224a72ef6a264a799f1117ac121b0723ee61269911e3995663b04509c260bf447a1b072a8839af5322232d1487aaca4b1d0dae83f2143790a530ca55a1a6741d2eb327270a126b9a2fb) (br 105 (k 7 17 0x3456b1f48fa9d5153d250fa5e8ce2dd1635d3a2ad3f5791b494da2148924c6b9b46725c2623c8b1265599c919429d2bc839098da4a6d12da45599241c711aeb7368dc83ad6a7a4a41d3f27f1bb49074451b1be7c285255353229e2235d6e4951f53d3f4b60eb508f1ee4a5b91f88a3683d1414e49cfccf39896bb891adc8f19e9e7f9096bbf4579fea794f3fe0f3311e7f9273fe3ec7) (k 8 17 0x539ae67945579cc6348d331571ae878fd32264c729a862cea7d5c3f50c53889570fc6b94d437e88b4fcaf25c5383897274a52f42b8d71fa64ce3245cb14d7344c75b84b923452e4c760acc4ea1a5ca6663a1e7b18e398c635ea618a689ba29a3e861aea1c3c93b3d66ab0b795eb359c33d3d4314e8f14e5bc1d8a13f57c1c772aca747c41cc157916b3688d11ccff6e8a7a9d0720eaf0be41cc157a6645a1eb3236d98971f6484a64e7fc7d8e93062a4c4322d5e6b89310d435b98efb)))
(br 32
(br 53 (k 8 18 0x43cc716e6798e578b716f07e190715f73d98cf2bf2647d4fc19cc8398c41d4e11eaf6b98f3311e5b94f68d5b57c8c374b5314cf0de67a7e57a673921f434c8458e6c921e37b14d70b54cb3cc718a6ba15fa274c7569452e4c7324bd60846a5cc70de8b5b9452750d83acc5cd4341d5e99a1e2bd8e7b117398763b8af99877a18973198e43d66ab064a951533c9c9fa4564b4f05f5097262a1a5ed8f22e9f73115a7d9d1e33c8f2bc94a6692a2b4f53888abcabb3d3f59c4e5354cd1d7ed3d66475252445b966d116e57966c917a59b8491a4b018385ba3c5f16e59dbcaf3fdae3246b9a25bd72b733c2f89d80972b329e6ba9c7fb1e3ed30a7998c6a18e6fb) (k 7 15 0xc63986f2d4cf23da63da9c69a3e67a5c56d163d87647abc69ab6c70c76988394d73999732bce6ab10718d231cc6b94f531d8a747cd731ee6bb2828e9152731d4cd27b5899a4f6b1c92dd9a524a52d12eb21bafd41cc14e646305079a94a17d5b134dd09a539ba7d253012535988acc849a2fb))
(br 25
(br 53 (br 105 (k 6 15 0x29c848a645892dec2763c6322e9ea3ace53a3c3f4ad2de9ea38cfb3acc64892c4542324a72cdc23fda24b4b380c1c31d8719ce61789628b07a79fe2ccb72e64f1f16a3fcaf688b38083dacdc2d7) (br 89 (k 7 16 0xcf0d753d434c8cf29d4f8895a60a0eaf1565cc3c43d324891205f29d330d14c85649725b97a609ba6ba5c298dd3396e0fcad2dc6f2be522f53a86a2c2f8cf43ece2526d294b70ac5b95cc92225bc763e26c5f2be86c7) (k 8 19 0x5b91e8da0e7318c6795e2dd3f47e1e25d0c6795f231fe878679fed733f4729f0f10fb9ad6bdb0fd326e67a0fc315e7fecc6795f9360ce63186ba1eaf31e6626caf91a2c35ca7398c699a86fb067d0d7321e6295ec74da667b0c5294c9839326095a5c91e116c52d4b937445b04d15393614e992b4a1424b9304dd1325ab4468ca468d356e30509344b76b82b8dd50e3b1f63a4c2bd0f6297a29da26e8bd2ddae6798eab))) (k 7 13 0x2ec5cd4e3b976559f6731165315e5d9ba2edae6898e9319e3d98e35d075d97331d5631ca631df73309b5d8a63b91e2ce398f6498ec776b95f2324a60929434ab45a7e23cb9878b92b660b44cf578991d5090ce1f8f632ca50d18a429bab95d8aad9c52c7cfb63855b14dd35cabb1d2eb30a62ac5347853539ae41c57a9cd7ad9253f49921a5598f5d13237a223f25d66d3))
(br 18
(br 53 (br 105 (k 7 13 0x145579fe679254e51519e9e8f15ea7a9c57a7e33ece2b4b7a7acc598a9a9c892cd92508af53cff4fda2495114fd374351546d1d708a7c952d80c1c2dd1e116c7a3f3e1f8beb795e7fb5c2dcd129cb939896236b531c5cd164e2e5fe23b3928b07a789729c932ddaf1f) (br 89 (k 6 14 0x304b74b8e6494d12d58e64d6b41d16078c131c7f1f1431ee3e2de9e5f1824fd8e6f0c16398a5c9ae68a1231cb964c3c3998e1332931d16cf0d74c90d51499838bd56982af) (br 73 (k 6 10 0x2dd093743791ec914ed126c6496e569722e4c9609292e4c962abc19d8223da26eaac2bd82949a28496ed711e6097516f1d1b63ec7) (k 7 19 0xc73ed0735ca72ac29c9753d076489b689ae679074455e47d8e0998fa0f5307e2f99e57a2f2646d7335d4f41f063f5077d9567319e57a0e7d956630b741c992bccf2ace62ad4f298c733caf3189b17cff2bc33d364318e55896533d8b77dd0c878735588b156a198d5e3d8ab639f733136344c15b8f656c9b579af23)))) (k 7 14 0x2ac5797663176299f6559cc1cd4e4d95e5d9ba6b9a247d8e931766bb46218c74995623c7b24cc7298c77dccc1dc1db5c9b5d95f231323044cb4450b1cd71f87eb8454cd5292f449a64aa17707152fd12da9a8a99ae8449525cb04994b88f112ab434c756acc0ce5f1dc538397314d4e14ea798c5359c774788f6b8fd2525ca648894a37a3d66d3))
(br 11
(br 53
(br 172 (k 6 14 0x26e53b2e83a9e7d9cc6319e55a2e638a6319f7430c7559173348c54d1722d5e22d6e558c12ddae63a4c83a9e9b98e53ca7479aed30aaa770fb9b46a1ab6a38af33e0e2dd4341e7eb3) (br 186 (k 7 13 0x5395e639f6559cc6321e5599ebba9e579f7431563d95e639f7331af231162473f54d1722d5e535295b8c137556304b76b98e930afb788edcd6756d438794341e7e344dd304bd18244b5e3e2ad9eb31667f91e2b60e53863a8b2729e3e16f1f0fc5f23caf3fdae273a3267674fe9ed3) (br 200 (k 7 18 0x6b88b5798e7d9567318c5799eb7a1e43d0db99ae33ece304671ee3e33e0eb315e15ec9374d135cc7b9883abc8b31ea618e939af1fc9a4c22c7b2ad175798e43d6733166678b333d1657c8c23cb31ccab35c670c49d19e8b7e859a5c1319c8b2768a2248f22d2745455184670be7f91e732486ba4f1f3474f4fccf36a6647c3086e158aa459bc8f33d6a4cd5368cb34fd5e47d8ed3) (br 214 (k 8 17 0x1250afb8ac245565275c22375b1347129d256891d4b51529d25608895949d5cce44552560859b1ccf0c7adada92b4672b49795a5c212d57a0e999d44d1856524b1528ac5648b7304ad0ea30c95734126e92925bcad231515648dd4dd254494347ca1d3ca7a9d379cc4496b1247d1148e7224b395c512b4899344c13157301137478afa1a3619e971cc59b4c59abc5e46c4b8e62f0993323c91966af10d1b112971cc8fa6ed3258af33c9f99eb3166ab338c534489265016bca4679ae688d32acd733d3233cd32b8d135cab578d13266709) (k 7 14 0xd741d36639f6559cc63156638a6319f7430af18cc7559173316e3d95e6bc8c459363393f45c8b578c537556304b76b98e9309722c0f0fc1787ec78f8a1c7cbe19c3f2dc639727b50e1e37907578ab67acc25d7360d331db4629ccf4585ac7ca741c8b3191f29cab33ea61ae93c7c5f33d662cd5e29efd222a69b67e47d8ed3)))))
(br 172 (k 6 16 0x10768cd31dc5f23ca9a2ed74dc5d8f60b20e9b94cbdaa69b91e6ba2f731a691d6c9b26ec7080a1b73ababecbb469f8cf838cf5dd6f43eb6b31a2fb) (br 186 (k 6 14 0x11b474654c57088a8e9093451a26d024952946d1d252814991d52df4a4949a0a1245d25809a36b1398ea528dbfc31ccfb98af34ccf31c9b40aba26d2e8dc446e99e698498ecb36b95f23) (br 200 (k 6 12 0x33cbb2bcab1567d9cc57976b99ba689ae63a4c63976558a67dccc478ad23cc7b586bdad26474ad234bd9a8c531ccf8895d2b54ab3176609a26b99e57c8c1dc53838995989914d4e6b91ed3) (br 214 (k 7 19 0x2cdae63b0e7d8a6a2dacff48e72e1272c108123cc73052515672d1246ccaa699a5a92a6b0117a409a26085d966c12b5722d7012e4d130469a66ff4cd049195a9285cbf4adbea6a8dca460b02b89375e5694cb12304cf31e72264ad10268912c5948d32ecc154c446995e679a309) (k 7 16 0x1a699b85411d51d16699aa6698d333cd1b59bc559f64da0424a999037d65565708ea4ca529323a9ca947e95a60a9a9c91d83a37352ce698c69f98eff1ba6888f679a62ec9b34cb36b95f230b3628b3689ba2cda66798f11))))))
(br 53
(br 172
(k 8 15 0x31cab43c2ae6e8d8cf3fd0fb988b54d3f83887a2e9e7d9cc839f66311e2bcc3b1c9fa368792e6314d36838b77dd0c6490f558f6639f73319ea7ab615f4333d074d9af2308b112af6297211ea7649ba24aaf22d1b688af4d8c1374d1535295b8d13750f558c12ddae63a4cb792555523878b9d5d9ed190fada862dd439f8ad305790b7689c26798311a78a2abd3f33e0eb305f5dd6f33eb65e69e7f8a79b8cf24b4f29d1e324e134501838af3fdaed3)
(br 186
(br 105 (k 6 11 0xb34fc7759cff16e53d3d370ff33e6e4e69e8f14e6299268a03070b74787e2f95e4769e7fb5c5c8c763545938b329c932ddae4e69e2e5ff1f) (k 8 19 0x1f6c735ca72aca3aceb7b1ec38539ae5b95e8b45c8fb1ee614e6ba0ec3acf5319e57a2f2646cd71aea7b96c798e8bdcd07c19567d9cc8fa0e7d9566312e5599e24a9b6389b31d5e298cf2acc63fc4318e1795687896533d8b77dd0c2adae2bd4e3d98e7dccc5b8f64fd4f579af23094abd8a252c553a125c96e20e92abc47aacb496ab7689ba20eaf26c94add92305092ddae23c5bc7d8e930e65ba861a25a9825ba2c9714a4696e2fb1e3e1f86ba5d1f31cde276c71169998e6fb79114552948ca7c9e7e26691c450945446c951d276c98786743c4ca0e42a2cc7678ad304a7c4486c1d5eb3))
(br 200 (br 85 (k 5 8 0xc6af46cc726ead966a7c9c489c260a13150af5ba0e8d9cc69a2e638c64996697) (br 105 (k 7 13 0x29cc52522cd12348b74ccc54cb44910692648988ac2a0aa2a115a68a52b4af2448d22d532e10ad94837accbd4c8b32bcd7448d30119f2f89641d6f4fce64a48147d074dcb792633a3e9e7f9454955ec911e378a76795e1b63e8dc245b92347dfa56a36b9) (k 8 19 0x20eb729cc72ce2663e3fd3f46e0e45caf16e35d0f57a2cc7b99074dfa624a8aa528b31c8f9ae83d4f8641ca79fe8bd988fa0f5319e57a2f2647d975ccd753d07c19cc57a3e8398c0a56895a5e9928b274c15b94f4fd5e6bc8c5798f331ae26d0764ce6998c6fb1ec46d0f5394f3fd072dd163392e4d8b72e464b0448eb6d1578c1345092ddae23a2bc7d3363a4c404ce29aae55cb5aae677e8abd144b95f29274c79284b95ec93744eb44cf31e2228a7331cb96089d434c73055a2745cb14d7344c7304649828b5b8c71bccf4cc4cd8f0f0adad95bd185e56cad3072e6babcf618a67d149d4360eb3))) (br 214 (br 132 (k 6 11 0x143404a150453da6679ae495a2649b42cd9253a8a55893c7da62ad9e2dc936ba6468956495aeaf14f699ba6899333) (br 148 (k 7 14 0x14ec533cc73745c45356d4e2235b29d2550491599114955e16525a2b248d8b750d1146eb66ea4ad126e50eb63f5454e54d5864a8db842b6727ea36494ad50c4badd1bad8c729cd32cca6324c5a28971ccaf55ae45796631d332bc973d93f47c53c994f1331f478af3fd4553e8701) (k 8 17 0x12d2f226c94bc886c7d1548d2db8ac216e4ca375b1347123e8da9d25688a131d6124a8db45722244d1845ede5654558218f151a2639729d0c78fa376570ce4929154958286859b1c34d692d4c7adada92b46724e59949486de569708dd4949aa1a8ba3e3765a999d486934999856524b152b6a2b159223a6293ab723a9ab04ad0bd374ea30c95734126e929274cd25bcad224a9924ae133d716495b1c4dd4dd25449431a2709926099f5b182649347129ea72d6a7a67379cc445364a9692d307126254d495354cd2d445239c98924b395c5121078fa6e99ce517b48929fad3344c53057301))) (br 105 (k 6 10 0x5bd3f19eb7d9cff24b4f4dca7a3c5990d709422cd922d5a24b6030711ea787e2f95e7fb5c4e54140509445322dd25444da2ccb72f4c9838b94463b1f) (k 8 19 0x29cab22e9f847a9cd711eaf192b715fb34591f638674048f99e57a2f2646d7335d4f41f0629df6559cc839567d98c2dccf2bc5322e928a609846c718e2199e33cd15798d367dd0c6b94e3d98e7dccc5b9363d95e6bc8c132a7629425c84355e45a9d9224a60abda26e936314ad284b929a5cb04dd16ad15b8d137556345092ddae23d1f63a4c37a7e27e5f65cd709d4c8ae8ec7c60d3cce53d4759d3f1731fb586725c9fecd7753cafa189fb1d3311f50d8f0f15a8898217b2e6ba86af3d89d304609ba9731c608de8b5b89d28aaf4fd3325e0eb3))))))
(br 172 (k 7 12 0x1015850d43c478b3bf917d1917b9b5c698b3b58d72acd329886956b345eae25255acc5317cce2ccab34da31dd1747d3c21eb348cf629ca62cc9b3385792e9fa1eb31fed3c9a375b0dd5258217325435c24953f88860c951145d3f808579b45b68c1ca98cf2bc47b1da619d1b5d937371c2849a2fb) (br 186 (k 7 14 0x1a711112e1264bd0a78898224e4a83887dac69c44ff1fdcc374c718ec121566839ae7d93697292808a7a0f3388a8284d741edc23858a5ea0284972609ba6798ead126638be3b9ae6788b538e64cc735591141da64da045c9c255a4669939425ae6e98f1b) (br 200 (k 7 14 0x87aac3ec775d956c19cc6795e5d8e66315e5d9ba2edae6898e931766b9074995622cc7298c77dccc6797235c9b5d95f2315a31c96a6693ae50db58fd41d454a457a3cb94364641c2a4ea5eb04ad0ea8e95a469be6a344c73050723cad4994a15244b14dd15ed1126c733e22b305f1dc5383845d6d7314d4e31d1e23dae2e64bc444b29566d3) (k 8 15 0x2ac6b91e299567d9cc5d8e66315e5d9ba6b9a263a4c344cf838a62edae1eccf31d1e7dccc26d762991e6b95f231828386ba24bb29c7e1bc57c8c4c8ea930756091a5e953352a8c131d2518f013755a19d6b41d2eb30be2991b14d4e31d1e0fc7ea4a2f95497599aed31792a45991b6999e63ce49ca1b697086b99e63ce582182928ab39688e129b2559491b32a9a4b39312468a240a7335808bd20483b44c11264094a7f9a22cd82990dd838dd9291d3758256ae68218369605712669baf2b4a65891a25d99e6098f3905594499629c25d9a260aa62211254972fd1fb611fb571525cce4d126b252642beb631ca655a664ce8a92c4492c6e5215ed33742cdaecf34613ad))))))))))))
(br 67
(br 186
(br 172 (br 141 (k 5 9 0x1612a4549a65c8b92b58a5a98ee1424628d75d8e16598f11) (k 8 17 0x3444a676516569b93bc3aec94a929d8b7c8d174dd2b2be8a4ee2a84d5c9c9092d3395166e466764e54555e56d30ff95a2e172d354e6ec70c7234a595863cae3a25e5215a4bababb2bd064ac64d97294984ccacfd4ed1526f29465a6465294ed074e6a6575933ed4f157a7a827ddf45d8fb53d966e9a65f91cfc529695569a5b75aceafa444cb4951a314d74e97b585178e8e14244ec8b3f58a9913242b443e9fa8eb045d98a839fa60aa42a4c1be8c1c688db68c18eed47e5b54d474448d254a9a3f5328e8ff1241c9fe4c8ba7f6f29eb7ce5153583edf4d694a8a87a26db4639971d2aab7952fd409254245448570982bb23284e9494a4b6f24b39454a95691d4648095268a14809522d1ae4799e69996629bc9ca2a8ea23772569b9f6c7aeccca7a8a9f859dcd4f99941234a508f214696893260c454d95a770f)) (k 8 13 0x11b292a2c3cb998e4b865cdd3b8da1e734fc958cb29e7e43ea6496369327695aae5054d47549879194551d4ed29253a39facc5150d455199593f4de522d7374fe365251b929092a51934676d30c15dade698cb46426d6a54967113067e2d341196bd8e6599a73f7e9372ee1222260a125cd053f878bfadf372528ccfe372315148e3ab5a024750923b6123b6b65929475fa246e112691ca4a8c764a23a3f602498fb93183150cb63ac35d1576f18aa9889174552583883b851d19663c463733))
(br 193
(br 172 (br 141 (k 6 10 0x1b58aa741c83aec3fd8a3fd76d70d741d7655b044e5024cd17495c24e549465824fd5357d394cd37888b518612cb19647936c7) (k 8 17 0x2cc6b99667c8d1713748d96b5a0e2cca2a732354c919073745eae48c733ecb34af262af2345f0e35d074ad1754d23bdaec29e9b9172345eaeb7abcaba0e6e8835ec732cd964d99e101aba9acb0b551596679bb114e47fa6ec141d762f639b2d0726cfe33cd157cfc32cfb23c734aea64a47f8cb9faa72b4ed66c712b4fd2d4ed6633d0655c3c4e545aba9e2328ea529cb2c96aa7079f839b2d070a6419965510a1cf3e6b1237e99683a04a2dce6e87939535253f676d315659a567d89fd3d674dca9a12d724afbab8b3acc59b5c830ee539ae1faec6ba727eb4ed6176a720c33eceb3326b5a4a9ccacfb3d8c733c9ba9e6bb4c6998257aacfb45d1e166c12e455b14d733c7f172d33ec60972bb838b5294c12e4689724256a4691e4e94a559cc5c94a2bb4c5293a5593e4ae7ec70a72e4c7299a62b9fd9733)) (k 8 14 0xa2c6d0f13b47d378d92e63af6879cd3f0e63f98e1cc7f31c3fa7c33658a733cc7459f620e8da956b236b59bd773327653ccf31e66b7aae15ac713e7e18f111bca53fe1e4ed3343d161966f3fca55d887d5d0723f6b2af114baccaba9ea4a6e066cb5ecb31cc2cd9660aee7e1dcfb41cd7304b31cc7f22e6632cff35e3687c8c86a2a586525f496a6f231bcff9290928323434a0cb44b902919ff297e8d732ca74a5098d91b14e59ca5234962246d3f4b60ed3))
(br 200
(br 179 (br 105 (k 6 10 0x12942423d665598e4cd6b1116f5756a5d97b251ae425425c91e4554f1b13f8097248dc288a3707212b9a362aca5b789922509ae93f46ce62aca54b9095da2acb) (br 153 (k 7 19 0x8b31c59926559968d88f31c88a6a4898e52accfb24c87aac678de8bc9867cd483a36431bd0931f6e33cc52d48b31f4a7311e638a5599f64991620eaba4ab322ede6112665966464b4a33351664593a6f58465b1ce610c8ccd5611bcc7158cf22270a36cb31c9f5d2d2a4912948b6b06322f4d184c542e596424992e5fa9293fb58678ccb331eae13ecb29cd78da0ebb0b32edae5c887a2c71629a2a9) (k 7 17 0x12b53c32e6e94c6d0f27eafa4a8b8c72ee3e31d0f95ae6a793f41f669313f45f27a32de8d865c6ce612655c6d525dd4c305766899e326975bc8098284926bb24b1b65c8c257930bd7f9568b1cc978792b5bd1f5d896a8b2b5bda356d5355d8e1292e726970c7c99ff5d4543710ca93264f0cb4b9cc6095b0f14ad998283aec4657687e8c5dc8e7eb3))) (br 141 (k 5 9 0x5d98263cdc5d982a71175bcff6296f5d95b20d82d71826a55bc993f2fafa92b2d07) (br 135 (k 4 7 0x4cc678c1689a72b182d71a269d3d5b) (br 153 (k 8 17 0xa915232ccfc9924b7b26331766998e5f2335111e8398256a843fd1757d5595b2e2beb345ee63060e32ca9284bb5566e2ecafd15ae345197d89c8c2aea2ad32a4c116f33cdebb91d446c29aaec6898a7dabc286569b9f6c704ea430551286ba19673454d631cc132d0256a9429b7d17d512871a4552517ca15f6c22866a3ee126395cbe9422c31d4b4fd399a34d4c7ae8248be992e5515da728aa13410c55799e61cc75edfe293074dede41e9e8b) (k 8 16 0x20e7dae686ada8cd5c466af872af7720e65dbd5b2834f157344af31ca7b4d939c870d5cff9685759f5756cffa2cac212b5314cb2e55767ca9698a2c8d7320cd35d89cb4c732ed8e13ed322c771a6c7b7cdc4dea6b9c5c305765794e63833e4c4bb1c7da9e83aed6631ccf2ec7b2185999e63e4c4316c7f298c729c84accc631ca70bb2498e4baa250acce62bca723294acf464192d3f5354a53944507a98af182a69fb7d0cb3057657924659ba6897ca19185cb2d073f4598552049250a65a73f)))))
(br 207
(br 172 (br 153 (k 7 16 0x3ea9c55972b31674ed66499563ec3b20c8397cabd9d3b5d8a1579078d89f2cd6f1bc83952af45b14499565a90755c6743d6630e95a6eff17cb5d7d4f5db5c80a124de222e5159289fcde363860ed31665595e929724456a1cd5d4e4852a582d116a57966419a65db3c599124694a5c93a559011bd6a2d4a5224c12e49f5d8b5304af88c578d95d18a852ed156989f1324e9a25a9734115cfecb) (k 8 16 0xc761d1b43c878a72bcc79fa36a7a4c8da1e4fd6f53d26630a731e7ec3adea7e8caba3687a0c31c539da569b8cb2ac41aeeae5bd5e46465906579773715f5b53e7e29f253f51187884b2ca7272d78dd4c41d4f20cfb629ba46d0f6b9a218a8b2ecd15789b23d9e3269719ea793e2950d9fb0ebb1395ddbc5aa131b65c8c4e48aced76958c533cd1578d133cc52469da729aa3a5aaecbe923a2ac2869fe979f8af57cff256a9a5a9acfd3b638d14443f2467b2569de4c8f87acc4b5724256a34499535895ad614945ad151542596196428f73f4de2209995a6b3f4b51583852b854140511425fa424a13851141e36d3)) (k 8 17 0x1362a5170f1fd6f55c55c6ccb18e4baa6197534dd3b8da1e9f9cc29e7e8badea98c1374c735e1e4d53f8d91bb9a4c145d9cad5f4ed8ed1aa6c98bbb7aae2a2a6a8b2b53e1e21e9594963b179325b610994ba0e65ae45dbfc7fe8e7eb307eaeeaebd864d2e49b2d7b1ccb310165982bb9f888acccf87896b2e372313238949264a1292b9425297e8815750917325478f6246b32569ba8a8f1ee224ad5353d154253b4dc9bc944a67e84a2b230b970a532d6585a976a7222cb26a9ba8ad78d888cad4f48d1b83b4c55d1b55a0e479f646d07498ab6888db057741c68aac936b8495a25e907629ae7321e8b598730f695a0e59a2d9e24c2acb20b8b93790ab09cc88c6d9641ccf15659aa28524a8887a42a335d1671520ea9698525259194a49b2c33d976b0fc9f99e7b1af1b41d7733))
(br 214
(br 172 (k 8 18 0x549c26b9a256ce4689ba5598e5d8d1225092656a4b5455c95b252de16abb679ba14eb52eda62cd0943da217ca12d254ccd1525345629334fc479373763c445d9ba6998e628c53757254bf46295ab8902929454962294a72374a52b4296669ca66022661226684c444956a5694b014489f2aca716655a95251764b90aad7082fa7624cfc24a7692ce440a832d103455c939575574253368b2ca29c2409129c8c51fd42384dd549724e462ccd3f80892ccd2d68c1c456828ea9a4545ca8b194c8c735d4a5852d3f525455c2689333f54d2473f5162218515596725147e9ba99175352329ca9602c10c5538c55d8c52edae638e126f11424b9659194453960862b860f1b) (k 8 17 0x9da531b14e639324d9152a5570f0c718f09b992e54d374ee3687a7e7323631e7e35cc741ccb2ed1ba990f4ff66d191546ee69312b68d5b54c65ced8ec995341d3b53ede2124bceeae2832b4752d4d55753e1e1724650963e4c4bdec3710c4f1cc65a0ebb18256c3c5da1fa39facc5d860b2d7b1ccb32ee7e2cccf8793f4b637231264790a4a52525345455096594113280ca5097e92543c4a67f2b48e22445294263646e0ed321e9fabe29ecb20f0149455cdede26e92a376f30880da57918256c64d4a24a09128c986ba40459a65294250a29ecb6d5375b5258a88dca48946480b05095d894aab014dd5333))
(br 221
(br 172 (br 141 (k 6 10 0x5d98263cdc6297660a9c4cd17495c211f194e58248d394cd3788a12cb2a69ca761cd09b79fe87b5c3150d70a9307) (br 153 (k 8 16 0x5b468a8294a731d4b4bea5a7e94fa6a823496d3f6229a94d8ee2426455368ba2d4a94694dce8fa4e89d1968dbe9198edcca519643f264fd7341c3db794d474c29c8a13062a23b6f4e51545f126b1a26b8d727c836087320d9e638539727319c5393a499fcc765a04848b9092e1305762cc9f98283aeede5ed293f52548e725352d8a8b954ab4658d74e92b53ea65f5852038b6366e1bd8d4d68a32d373ed8f5d) (k 8 16 0x5f6593668a1e5395e63cfcb79765792639af632c9f196c733c9b2bc1cd9653a9e7d8bebb9f88f1ae9326e1f532a7a313f5da1e83065c6511475299f8c7514a2a533f1299fab79314a88c3dc354e5631c8b43e76b31459ba7687dcc33d9319ea29fea7aec7f9feae0c55997757578c13445d92ecb9f8b333c9b87c8c94a2a8e929475191c28ccb545455096589fcad2948c40aae35ae6a2a133788865ad496ae64a294c52e5fa24ae1247013460ed3))) (k 8 15 0x13b53d0f0a79f90795ae69368c35ccb31e3611eab14e6e9ae63a4c9b8797646eaf530a2c3c9731e3e2228ca53355154f504ab977539586b574d9a5da39fa76b312d455091833f5d8e64b839acc9b8784a5973f41c8f27cd73fd0f8dc8c4c8e23d92b4a525515152470965925435354b561524b931329247097e89fa6b2b54c5a95337167238892b53d2383884a22cb23c4eede7fa1ed725288a9d078db4cafa9e466aa2cb3f43d5fc98731fcc72f33f22292a370f57d4fae87341c3fa1e6b98e9313e3b98e8b2cede4a4c5a9e8ed846095a852528ea76c717b098a8b320e5eb4d52172cb5ac60d5c5c9832515aaebf51b41d7733))
(br 228
(br 172 (br 141 (k 5 10 0x63cdd3b0c12e5966998f3f23c18284db596629091956d6b93741da76f14e83bfd0f) (br 131 (k 6 11 0x26ea7b4c4dcbb53e72a8a8a96a2f6f26e495174b6de4f97728b67679535bdfe49515a7ccc384d159906456664cd154d52d69aa73f) (br 101 (k 6 10 0x52972558cf4256a3fccc4fafe53ede8b9339b8ad1567ebb02fe4ca2c8e7e9729eb7a6e2e67ed327695a6e2529bd4d3334e7ec7) (k 8 19 0x5840975c96ad333cdd345332531aa6967aea3a6e98f110e15c9524cbf44cd8a6e99e63972ad09353a6e5d9062a73f53d6f31d666bb049f8d133cc7928c52d4b331e222e4a918a5ca65fa266c5374cf43cc72e55a1726e419feb7a9e1cd6b5bd4f878fe4b859b14d133e7e3ec9fcad3763862a649bc44a7a6efd6994cbbb2e9ba7e1674f65c9fcded6672568ba763fe6e3ecfd2bab320d2334e7e48c8326cfb35d374ef9e7b27e2ba40cfd3788a9a214bda1e999293f43cc75689fa1eb34dca735d8231d0f1a6812778924a8bd75fb7f0ff33e66bd89bb4d17b78699a260cdd1729e9bdbd5e1a64dcdd8e34cd1374d731e1e8f)))) (k 8 15 0x13b246cb41ca9a569da6ec712b25d6649a477b282a29535aca2e4c88a4d73959738b94964c7b5ac93ad8b327ccf91a9f0f129516a63fe769b8cb5cd2691c6c46d768798e53863a0fb310c2b58f9313c60b6683aed0f598c70cb4babab3398cb2ed1b91cfc9ba4659a0e0e6cb24c24d967db1cb323683aee7e4787e8f683a2c48ade4794a3fb2c83aed9e444fd4947b5ad1b879614951141c8b43c8fa7ccc1c2a0a66d648ca497284dac84e9dfa496fe494d73d881575254796b5fc7b23e9a16a599fe63dac9bdfc99ade8f1666b9ee2248c68a233f24a8ad3c84a5b7f6592d48e0e176d72e48f097b7a7ecb252a741e36d3))
(br 172
(br 141 (k 6 12 0x18a559164d8c55d98263cdc5c9112858a5d982a713345d257086291f194e5824a54557d394cd3788a12cb272848e62a64b9cd09b79557fa1ed710d70a9307) (br 135 (k 6 11 0x5a95a374972b57263c9429caf31d263d90655966c113f689ae6e899accaf6999e11f3363c442cda65c98efd) (br 153 (k 8 19 0x176c522ccf344d71ae7eb4cc708b629a2639a66ba76a993735f663f222929fa5698e2b057c445a97325172fd698e63ed8e8f0b66098e22cc71feae5319e599f6202b3129a7abe9fcad373ecd7ab99c15fb9accafcad373eeae7b2be7f8fd49557b38ee4795733d3f3fe562ec8f9b9f61fc5999e670fd5723daf932bec3aee3fc7fa335f45e56166cf4ac8f57ece24a7eb4c831063baee6e2ec9334d096bdac344a16095a6b88b14e54912af628a5315a6304832ccad6789914ac12a576204ad5cc1c5291a4c95a31cfe31cc118ebb1febe0b339dbd5719cc74785ddbd3e13a5ad745a93e5ca04ad10262eba9dd04ae95aa59f8b52ccbb1fd9e176a515e9ecb) (k 8 17 0xa79ff234ed1712345d6f338b799c970b96f1f92b45d234dd9648cf68393b48d2b4df262ce41ced5f53d17c396f33c27d96959f72322b732a68ba0c7f99e4a676a7a56b3abaec1435762b0e29f234dede2ccbb678b51fd57425a2af09f16753e46976594e374c128288a7260c8d76578a748ce6092bb25c5f2850616acb33caf15a9b87eaea9e7daeea628a7ed74629ac7fab455c675ad07629ba4347365a5d673f0a68898226c536591e959874fce62bccf3fd5f15a3463f3fc5f4bcfd3b59865cfc32e7f2b49b1c80a5a94a2a8e8a50dea7ae455b4509212b56588aa46cb47891cfc9fad2abae6a8a8a84cdc264cb9fa2b2b88884a5ab527496b44b9929575bd7b257452824ca8a8ea6b3f45468cb60e204a53144bae5fad3))))
(br 60 (k 8 16 0xc743c8f90f958cb31ca79f93fd9a9e9368c32e36ab8c733c7326e1e5d90f2ec94a5b1b49d4c24cfb41d8a688936b93e11e559cc7f658cb23cfb638cb2b59e32d574951b41c935dccc305764d93e6899e1c260aed1b25d9723196838c722c857e89fb469d92599b1c99a2c92c3cbb48eba22260c3c879ccaeb1cbbc48c3ccd5722c84b1c92c3ee62ed5a2533f2ec8fb1d0f4bacc95a2a26b5d25e4a2e6c4aba40ad497123ae92eb331e224452b14f4acd74bca5fa4552383961244a13845a98f1141e36d3) (br 46 (k 8 15 0x9da8b1b1570f08f63a36878c743ea67315a5398e31c4254e5c98e73659f631c73558b95d88f31ccf3ec873323e3eca741e7e32c8f41e56494c72ec96c6ea62ed074ff661968394f3f45d53d191bb98d70fe8db2c8daecc799a4c305766899e1365a9267f3268da5c70a1280982bb65c8c5a9154ec67ccd8eab8c713cad9f8fd3047e982c71fa73879331328cc3d1617294cfc68e7e9da3ec743d2e264892e48ea02c15dacc4c9121c32d4353558492d0572265256894f22b615352518a4c972fd94a362941cd32b58885294eb93461244632d3) (br 4 (k 8 15 0x31d0f326bf99647a0e64e369368c5bd8e399152a4738789355d77530b64593f33cc7398c222ede3062a5496b08c8ea953524d77330d73057667870982bb2448da5d972308b878e69f8735bd152b58e32cc12b5762652eb31321c5fa8d871839074dcf62b6a2cfc6f27d96236731845ad74a947b4c639f66590f18e87dcce62accf31cfb0ab398b68db2c3784652aee6620ebb23c424c131576cb9185291663a1f731ac5dab422cde88a4697598b322c5c922849441966b39ae6408c22d6ba5d92f011c28c9a2849f4709a294a332d2a5a641) (br 18 (k 8 13 0x31d0f11f14e63cfc65a0f2bc993fd9a4cc9e8c24cc246e2a24d521571b39861454a91ce1e5bd575dd4c67abe4fd0733eba18ecb2ac8bb78ad2f4a4b062a2ad5218e84a94b59bd3520e935dccc35cc15d9a26787f07f70a1280982bb32624d768da5d97230615758e5493f43ce62ff0f31d1641ccb2b4c15d89922291d6c8b4bacc2f51114d328d871838ab89729a3683a65fa2367313a5ad7459a0ea94551e35cb926e91a3c9fa767eacd073d8308e76f1114493284d745ca5c84aec5297a62c5596d3) (k 7 15 0x33cc73eccb17631d0fb99cc5399e638c71fc5a972639cd967d90720454a95562946f5dccc46d07305762361bca51993ebb1768da5d9647860aed172314115d0f4fce65690f458a5284ad638cb2b4c141d764d45d9166f2531148d2eb3156599161a270da4b94a51954491424a24949289791b2c5ac4507808e128519345093e8e14a4d14665a23ca741d52d3)))))))))))))
(br 99 (k 7 13 0xff559264585cab51124cef2b0610f49714268a1636888c57e8812e55a9b1364989d14d5c96a9ba1a3c344a5286224791d445fa56813d264b91ee1126c960acc2ad29408ad27e2213eb9314c12ccbb709392251126a9cc05093054a46b2c6097246992305a284a52fb) (br 96 (k 8 17 0x112b324ca53162991e62c531ba9c3791ecb13eab33c598a733c49e4c4990c9e29c8324cb70f09f29d9615333559267f14f23c6d2854e0daa7264a12959e18b071ec8f5588f5986ba3c59ade679577f5ae1e8b196478932ad154e4feb791627ccf2acb5ade8b87d8c55847a7c47a9ca7ac69daacff2cd161fe8b3eccb2d8ce14ecb286ab192b387d5c4acfd598ff918ad23a88a46fd4e686172b32ae1e2aca1a470fb1a5c32c8324d4e878ce3fd2e32d3e6783593e9920ca12245ca5c4f0e66717233c3d673f089314735594a0fecb4992e4583591ecb4f9191614d692c9284c55389947481384a51edaf1b07d5386d1f5660da9927c4fa959656a3a0c299236a56b82ea658a2ad9e6e88928ab337592bb) (br 100 (k 6 14 0x9cc750d43d354b48eaf32545c59ca494a7292c248da4a8aa1a46e5a4b4fd4a525a287f584b99cb842d485294b9309c2da8a2a64852e4e162935b2a2b410ca6990a629725a99e811968390a92932d1) (br 98 (k 6 18 0x2872b4d415a86a5a992353565a3719145535352356d95ce51d0fd5357d80ca44ca3aa12242ed961b52e4591e11555ccc97838a12d636e11027eae44a51940942a90996993938636d1) (br 92 (k 6 13 0x141139a09024653980942a51a655902b0ca51d1fa8ca3692842bf44d1750d112a51b430a759612652b2d76e124a4090a34a6a8eb44dd) (k 8 18 0x1256bc457684909a08b380ab4811016994a890994d488a1280a9576a114e41c6bafa45c457650902a906bc45434943fdae3b936a1c6c445ae8d8b692a1576e113256850913254342a62280d254f13e35cdc56cac59a3ca769ad4dd143528e1839fa6e8d3132bb2055a1ba50a648f21280bf4ad5ab3c25a8aaacbb1f5394243ec044e915889154b6529c88ac4529849611bc9b4e4b6c26822760240ab53212e9d2b4816e8879852527491859a469992c04699768dca415b01205414cc256a2b446ad4a5448a50a75696a8127e55895d750953cbe23481be886ca54d516ce4652b87c45523ec8caec7d976a91529907d5294e5da7469a4696952295764bacdc2cb1520d74e9522ac7b23da6128cf3308f99a2c918999289d65c3c6d5985dcdd99a129ca7f110f6369131b0ab33e2234902a0b2d6ad1))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 115 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, true), (102, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 0 := hmem (103, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, true), (102, false), (88, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 0 := hmem (89, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, true), (102, false), (88, false), (137, true)] hsym (((closedAll).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, true), (102, false), (88, false), (137, false), (109, true)] hsym ((((closedAll).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 0 := hmem (110, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, true), (102, false), (88, false), (137, false), (109, false), (81, true)] hsym (((((closedAll).2).2).2).2).1 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 82 = 0 := hmem (82, 0) (by decide)
        simp [hcell]
    )
  · exact use [(114, true), (123, false), (115, true), (116, false), (117, false), (118, false), (133, true), (102, false), (88, false), (137, false), (109, false), (81, false)] hsym (((((closedAll).2).2).2).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 89 = 1 := hmem (89, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 82 = 1 := hmem (82, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1.main
