import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H1` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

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
    (hsym : ∀ z : ℕ, 112 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 112 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 112 238 f := by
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
  have hn : ¬ Goal 112 238 f := by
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
    ClosedState 112 238 (0x80008020000000000000000000000000, 0x22840282200000000000000000000000000) := by
  exact (br 112
(br 94
(br 134 (k 7 11 0x8d27c518a954491a974508651942a5cb5099ea7456897da50f28d2194aa2213452a4cd4843a95aa39ea9c27d2f54e6221ca3484ad5291a4253f4bc9bc85664bd824f48754d7712d9ecbe46bb126124931e490a4484a754a2749159890a35534be46c5) (k 8 14 0x15b4fcc12cc7725262b5d8709f2c52639a623155bb99470f095aca9627e7a28a9fa9b3d21ea2cd53a2d289292b34d46654ba3a533f4c65a2375b1359fa468da5b3d9093f43ca4cb545485826253553487a42a721eb166c64528a8c856f21f6528e4a27e9ac96520a1a8c95194a5622475b594a7a87292b62cea294c941e6ea4664a4288556cd58a10a4eade91b15499699a13a53aca236b34fd62a9d8cb2962a99274bf1abb050aeca72754a36b2454d7358e7e53512d79ec24878b3334a3109a292251a767a49451a43351528495d96a433d26a2ad457628a51a92aaa433d21f2513e2fcd65212641a7cb329c8ca5a9d0eea390e538ae46a8d8b11))
(br 134 (br 135 (k 6 10 0x2b73715ab0a334b26ea5a5f831cc6caa229531808a720c9f6299f430cf2ed2639dcc4aa3294929a5a5a66d8c6ba32295292a4eea894e25662a3) (br 147 (k 8 15 0x254cd246cda64c920a4a99aa51825da4d4b1639fa6229d4a609662cc599829306c49e6c4b2b8a35cc3a97641946c99142b883c9acc676514d36a62609091d5665ad231d480a4c3394eab18ac9bb85f2ccc1d6931192c148f361b2c920d29407126914d369454854a58d43609512aab1cf43bd6e4651d631459ea0a4addc60a0b6159a3449a8e314a324cbba6853d0ca324e6228c934147925521528b1ae663143468ee9360895414a3485669f0324db3f51ca398a53a94a2cc4c1a18bb2ac98a8d43b9851cbbb998c5393f6b12cab598576d6a1a6ab9cf45d9b35b91cbc53853d8cc6252c92455b918adb563f94f0127c3ba45661675b41845baeb9acd267b) (br 159 (k 8 18 0x232a292b3d564cd4bc90926add5c498635ad4632686b1d9c48d5e478b5dcc2f91f5358d2346576176a99ceb6359531a52605f23d7667d4ca348f0e8716364d43b3848d7687ab91c24e7aac99a4a449c86ce43b0e672c6a1ab6246c92acb36792633eaa58d2309ca35dcdc608e665d6351a462b4a9304ab49856a4c730c60d866219262fa8ede0da872a49322c8f5d8c9a4d5358eb6d71664f9524a89e99a90e24549264ab64813283c94a6699531b08318e618d77a9ac651b249f5544d4c9a2a62948af2ce5f013b892d0c4991b5358c6c9614867a94c8ca3569235ed4b28d6350c97ad6a585fa1ac73d192cf183292c6c3d6e32a726292a5e17d4b0fcb9a7c27d7649a1c3729d461bc9f2ec8b2f6a75985251a4fa832d4a466c96c62b32d5053154466c96a747) (k 7 16 0x1014dccf14697a972926e36aaf431671915a4a4ee58d0954d4b9e88095d6f51d29314a5ae651aeca716f29d4ba1aaeb9ddc2eeaebb9575dc77b9acc2eeb594f0120c9f599ec5d9b294b065f2d0d95452a5199a5be5e1af510ee439af3d4a65a1af510ee439af3d2a2ad99f09a2c8ca9b0e6baae48c366b6b2a52ad0c54a55a4893e4a565649dcd12b6a9a473d9ba962cf5b29cb399ad94a65f21)))) (br 98 (k 8 18 0x11b43d114951941493a4a28caf2449d528a5546b63d851cb449a872949c519269ac950112616c6f51c651b9fa7c21c8d52922579321cd4e498a706f52a8cb12e448abd2a0ca4dc571dcd737a4c6bd3f1eea66320c2bd4aa6a7ea34fc8458cbb9389f2ec92a322eee656cd61215b272a325808bda4b2782a222c72759d4f24e49d1e3613558e7aadaae9389327c6f58e8f1928f29213251265dc8c4bd8711d5751e3228d454d64e92c0428cee9bc4480976a3c6e7e4252d4050548c96a4a48a02404ef1ba98ad53d3d05c5d89cb8aaa27cad9b9dc41976d595c5692213aff8715abf9225dd5c8ca12596f2a89099ea5327232bf9764fa9e42b3) (br 102 (k 7 14 0x11943c59a129aa468d95296aa6244a58888ca5ab32a521424ad53cf43aa36908599a2ad9e9192a5514884d632b346cd1a3a1eb12422372143d195688787b8ca22955596254b6428f1b9f91146c14f25114755156b8c8a756d478894551e373f5993f1669fc6c6721d11a99195352f4155329a82c6d1143da301) (k 8 18 0x608a31469f84a468dcfc968f2122b128e128dacc4ed1b6791b9ec8484a4646451c9428e12b348d1b212a99f854b65294f42a4b34f5765891b67c9642ad2329089e858946b32a55a42c2421d5b390cf56a7b2192aa3352128ca22237214459ea3aa2952128da329d3449ba925ed499289dace1219c772ee28ab4a9257a3ace364dc5254eb391a329395d54427caf2eca98db654513a4a8956c95256ce428c8cda5579e99ea88b122caf2edb3094b66a042a94c11b4a92cd5a49512a4a628c860c9531a8aec53aa24c5655466ea5a36cf08d4a8e2256aa3e85d23632d9908bdc6c8da328899f4517667c242b5764dd1b67c85a305)))))
(br 113
(br 90
(br 144 (k 7 16 0x53db49b4c53745d5125645d3b304aed4aeb19050537bdc5d3b40d3626f123f9524ac95a07552e5798cc9423c47285a98ca62ba84788f1992af49b850cdd61b693b3fb1291aa2556028cc5448d174dd1a4dd371d20281a4a8c89ba648d33cab5c861c05b335) (br 138 (k 6 9 0x1374b55553d0d24aa1a3a29e464952d4762f592322b8732b6b3a6e9b2bcee2acbd2a38b1751d2bd4f2f11a3b8a73f84c9dca728536a3) (br 129 (k 6 11 0x14351c2c4a3a1a9d4f26b3108e286b1254a3538eeaba6f1914ec38a1a9d2b4de332512a5595360c7b23cab5888ccb54717) (br 156 (k 6 9 0x131494519622c58925537374bc4aa96518a94d65e2552f28c51a9d8795c3523162163534d89ba1819c77a1a769b4a9461365da54c717) (br 162 (k 6 10 0x51d174b49fa6e4b62e8ea8c80a1a9a9254365b5925a98a3a94a2f6752c296bac665a9a851e7f1967d5992a462333f4d4aaa969b8eac4a1a6295a524764a91a6f2f) (br 165 (k 5 9 0x4dd2d0ce978ae3174359cee4fe6f1d55c5dcce59ceeabc3523) (br 168 (k 5 10 0x2569fc748ea8294a6a96aae9bc8c4665b1712d4a9470d) (k 8 19 0x4bcb121a92a46436324ad234bcae338ee4bd294966e4d52f50d0db3858aa49b1479da7ea6c662f2d25a28cb18ea468bb64475176cdec5189e4b52a97846ac4a34be3a29e464950d4ed235054d4a51d2632d8b825b17589174a9473f4bc19ea74055b9fe1c91dde337516b50d2f96853cb4671dd778c91919c775de4a436462558359c96ac4a38bdbc29d474dd2345d673c853c3496c5d1d5185567e8cc95234d46ea6a8ca471d58da49aabe236861628d238fe08ebba9d874dd478c851a9d4786d8c28e9b89f3f4ec96c8c60e4a98a528e91996c5d6245ece4fd174ed464357759d474de5f5d25e4fd434ecee2ba6e918a337492a5298ac5592be8ccb62f57))))))))
(br 110 (br 132 (k 6 14 0x10e3faac9913256a7c10e7f55a8494a4a55a6ca31924cd44459464d89b55a944d89555a9ca1936529421fc9b55b0c4f51d529b227cab4dabc495519e8f2518ab2bca524c992b52aa9) (br 129 (k 6 13 0x54cc4645532d23416252d45815a522297434c67222eab29c45922b16c9312c53596c744e49eaa52d8ba6b2509ba4a95a6345488f24ac9ed1551548af24ab196c644d65aaeaa2545254893145db311) (k 8 17 0x9ac6486c952324a98a7aacc5c9515350e3a94aae919758cd4426c8d1c5358ea529193d2c4958bb6495aa643a8ea5a86aba5e147434d4389519a8fed90a3a1a163a92957918bd24ab18c89b2d3192d33512a509fc4d8b19a8fed98884ad624aaa5198bcb497a6a98a4a2a5513665a5446d26c9bd0d350e2850e258cb63a4ad2980a765d4a34f42552359214989632d8c86195635cf5594ec548e69eab26cac52d8bd1428ca721c43e1e5697853d5495594bd8ff5126c36657358892f94a4a9182c66e9fd0c4aa8643a5e9b5453507fa1aa29acb63a21cb11e4514a5588f22ac8f4aaa43c92a2d8b14dc95bd93f4f479a190e9da6e2f39))) (br 94 (k 8 16 0x12d1832b4951d48c95c3503125908a4cb53d3ca1a4750d60888a4686a3a2a8fa5ccb6be8d11a50ded1513e5d94a4ed2f3048bc8c4aecebbd2c8acdc5398d564c53711138cf41c67b156484890b3d5248912242ae4d14351b5114b2165a9c923284ab21d5759d371432d8a89b94f4530491c549ba4632ce4a2cb5478e92d4f414596d9d5519d7755a971d81969455372344aa7a58a73238bd0c1433710a58cb62e22ec99293d2c5219184b4c96767a98d14a54962225697a96c90c16491a50cb52386aa4b2982869529285893750d259ecfc1433d9f9b458aa54b3068a0899894e852c4a11112246525449216aa26285b2a4a792625ca9a88a4aa90a143896284e661a3ac1968952628524696d549f86d20d4d96d144ed2b40d1e26f3b554d7259093b65d0348d434fc519dc670a33b8ce55ddc34a9c58542428b2a1cde2b19) (br 134 (k 7 15 0x26ca5aac43a2a8d11a9512f28d3628d2f549414b455e5ac689ac1123495523f9370925e4bc7fc692f9ece4a1af68cc552a25ec12a44d8fe953e896aa479244bc89a80b0448d771546b24a58ab2a65e4a9432349b2a4c10eac6a7b090a12a67b39123a1c5592ad25a4998615a61d0c4aaa49b64853a5e43c8d4b5582554eaba2f232ad4b182305932d247154685691a8ac8d0ad92466491a428c92354ad1) (k 8 15 0xab609532d1454e5925c8ab608c196c5c4dcab54a6b091629ea5f2312d46891a1c9528d56122609c4438c18b9569b0c64b50e4b62e8d64c74a10c9136a1978c93c8c92e67a5184b4a54da6a38aac55b44c10c1a193d3894323a594db240fe60cde6a38a84618a150d3d4b57226f3d5345d68983194a89b13250aeca3123285769ba94a72acaf2442ed2a55b044deda9aa86504ab45e02d946c54549a24952d050e5b1d6ca06b10872549152962c13451a484439fc43a2ea3242912028b8b1485294063a8ab044dca721e3a8b9375552d48e2ad907f8ea6a4dd3548e2ad1558a90b184c9426e4a2632536553210a984a43232433d1b251853cb53940cfe10ad94d8c146a431d15526e594d8791b4d90fe97b4497b0497a3a96c06871564923484366865b4594698268af71513721d2d8aa469596268cd542ad)))))
(br 128
(br 141
(br 104
(br 130 (k 8 17 0x45d671564f94acd863cbd29497068325297a4a9d8ab20d51b3abe1649da5e9ed9cad93e679ac9399e7db9841b16b39648b8ae53a3c94a429d9f7269318f22d7b9389499c9ea7727b3824d6f56ecea55dccf3b8b163d8c515414ec9dabea0d3d252c8a3c9d3b4f4fa1bc60a9e63296931764fa0d1e19a90ac4c12ed3d20eab5313208f47276a3aa6a727b174689da36be2248ba4c498fac72529da7a92a3ab12b6cf13b8b98eab5495f11c9f2be5b28e4fa0cb1a5ea08a965d63a3a76ab9384999e4fe644f99e473f9731575b8cacc2d6a2b1a9619eadc5d7b1558e8d932569a2a3371574b8af6336bb41182ad99267d641b571b990753157479385296b6916b5d14b51153b494a8cb0452b364aa48b166ca757c4d86f2ad271751ca3b17279d93d2d25a99aa2dc4a2aeb8f2cf7b5265343) (br 110 (k 7 19 0x5068aaaaacc9166aaa2a5a85296a599531d0cc451a48d559922ccaf28aab324d616a8ad0c8aacc649566b2088aaaaa2aaca53249f3d047558a749c9eaaaa52e8a949d7356cd664cbc7915e19475295154e85324d195a9152d4c93c8a524d532cd52b11223ea224e8a9a9c2ac9c7112244aa54a1c5020714e4ce53d0c52aa5114652614a5391eab2a4c14691529494ae34524eb543d62cd) (k 8 17 0x2c4c91926793f33d62b54842acb5a0a1264854b250f588c990a941b254a86a508352566c2ab69faae8216741282a54445aac6be30aa54fcaba5854d14b6cf4b1166bda7d43878b32222cd634527c5051a889b4c18c8a5a3525554468675598e88c6553a6b34aaa8a5696320d4352817294cf52152982aa9745392644966cd57c286aacf4bacf2c56a2d4548b36154d4fd564fb342cd3f66a7a6b2c6822952125e909122252167ad5931d19a97838a22cd1e4b15a855d0c6b0fe4d8a6b124e53af72f6484e96ab153497b263315)))
(br 100
(k 8 15 0x49c7959c470f258a9d2f0c6a18e687286afaa2c28c2b749dab492bd8b1414b62e343545b2879252631d37492a770540905083938e28b5ed5f22a5aa34c536c5c468198c6c52d4ada988d419861868ea7a30e5a82906a513646ab51945c84454a5628a598ea2938b385eaf2147f15e55d451949c56d4d064654b28e26c8d3148660d4741c5c2964a8e98b2ba19154754b414c54849298b2b61a7c51c8ec5d5d4fe7a1259ec5d493589d1b47f2d5624a492a77178282958a468a726d6a56c84dd242a5cf45ce2e90c16a620a634ad53b1a5e19d171e52f2623154b211274962e90c15064148d082a2caf1bcfa558e24184320d36a523b310ca3aa4a82b0586a9)
(br 110 (br 99 (k 7 14 0x3154e771bca19668b26c82a3a1fc88a0a8ea0c4314ec644505296e61ac244d62dd6ca71bc8e9fd6623b3d29452a3acda1aac2bab6a19563fa1c1d6528892f4f497aa4cd8e8a98294326c3c93a48b14625313b9123c89b42aa54a931164d90f152a19bd2624d0e1531d1a4b192659cbc97aee22a3aa0aba8bc155699) (br 84 (k 7 14 0x1174fc8ea524c89585a4cc76ea47499a2cf52f0938ea52cd25e4cad4338932ce2f05156038ae106ab58cb5218614149d5985aa767751c5710b1749a949f929514990b38e9093491a4ca9a526525d9e8a5235293c93949d2982b3c5c4a7a28ab29d053696a3f8332329fcecab598b3b19614ad3da983f8592462ecbaee7751c8796a3f95c4e5898b8913586b9f99c5aa9d26b1) (k 8 17 0x11a93ab449d9a3cb0ccf2ca52a8ab112735d5b4c4ee2c4cf26482a06c256848a1e2af3ebab3462aa28ccbca2a2a9ca5305a4849e92849568cb370a2a6ada8e56e4ea8d267a50d19b882ad4ea39ae41091529294e53b4f527589dc46a8693ab6ce162a8d9d054f45d56282a7b53ae93d2ac2d55649b34af8b6558deb1162cf9f867a9c5714e7716266c9e56b313a4c90e419825795a12647ac4af6289320cc34d841ae75b1ae4e20aab30cb116256a3458b149b408ad2bc52d0c2bcad4695447624a1dec2356252d7c30d4a6095e6798c14d625288667a6c2bf5b51d8667c9d16414669719ea57430a2a348f58a0b5f19e23d572703ca448f58a0a41b156717))) (br 108 (k 8 16 0xa1c6443d055299e988b5285195067e4fea6a9061956ada7e8d6696a08196a8a54a958a4cab233c5493e56aac4c552b58e89318b5330c9da8b931263995661b04a3a8b5b33e0b21055a1ea52255b4fd9a2a56a3354562854aac33552b58ecac334ad4555614b2e90e66cf5155a95150c65e86b9b0a5f6c22a4779ec9c93ac25253d586873948439956a1cee0a5349da43053153187c5c56a2a4fd31454c12a4cd8e8c117d15829320439166508c33a988629cc143c3349c146f126a1aac0ea9362936a1a854ac7) (br 102 (br 97 (k 6 11 0x59d2d2bf2751c43e8e3ba4f4908cd157b2d68e2b8ee93cac24d5b338ae20cb53bc8457c5b52d6a49521828b32869f8795717) (br 88 (k 7 15 0x8d64d135b22e55b0455a333f454226b660a2bb314a4151749e92609178a94b4667e95d0c1135b1568ccfcc1455277314a60a568ad8c5aa0a968dea5d4c82a5a5a95622d2b46a32b194c2422d912b9c151a2bf052345b9388d558cbae63c9570554921968a750d770de55aa61e4149f6292b18e6ba56a18ccaeecc95e7e32b30ab5991643e2e73) (k 8 15 0x10f414a1063a6a7e8aa0c253192430543cc6464c529f36464a129d471bd0f9dacc1668d314a9828515669098e62c16aaa5921454c796d4ca98669d8a2b1ab345c6098a54c8462952c782854c84c796850d2744a52b345c3b8de43b1c449224788941aa56a1664351ca915cc727c830635998e2ba9e1ea522e638c1a580ae8d5995a54c152d464c73786d2a52131d06292c12ccc7878c515263c1463cb42a58e8ba430f02facc8f54942b552a4c528478dca391e4710f465224ad42a723290b5c6f598a50deb38b841922afa867105324d4f5353a5288a94b274898d196393f4543187921632478deb311a938c6834f8931d444632a0cfc1d67a8286f23e3295acc3a93a1214799cb331d26a530552ab))) (k 8 16 0x25b214a4b123211ab12965aad24edbabe4c94d4b459ab4a52a6162529dece43a364226ca909d2b672a6d0d5b1695455da1a7725139294ad36a22a895da2c9e2e54c378d65093a932cd8f050c782a5b150a596aaa8a821d572d4e894aab2131d1782c744f86d5248114d4a64235e932648363cb4a950897906b331c6193258c86324bc790a4a965a4c8cf30e532112b525413c942b116545c8d515412856325878a533c2a54aad98267c843f8b6a4a4241accbda1e90c5c09d52a04a9264b1a98a5305154996650906c782b143ca0a8a92122f056790e45c9f99ea913149b1d15588b133cc320b4b43ca988649a865583fa4d4358b1c31e0a90890b0d32b360ad42564a6432d629565a8a5568b5504b12ae3a31d178aa7ab9))))))
(br 149
(br 110
(br 163 (k 7 13 0x2cd433150d4d4a1cf4c9b0e4d6223353d938a33361a8ccb44450d93d748ea324659a232cd5664f511b25a98e86a3230ca329d5393d2c4d63a2cc66c364e8ba528cd152f10e3398e29d46d1853a8f0614ea3889875cc88e0cc759863ace333f) (br 99 (k 6 10 0x6f24ea715f45e4e8b2969b0c52badea321297a962951d66946ab0ae3fa1c4bd56a596b54cab29d463c90e9925e50d732a4c52ad06a9953434a60fa8322c8715d469f) (br 139 (k 7 17 0x28a5aa1255d0cb30b59e9599c8c95656733e4e436122ce5098ac350d53a59e467875154b5295359ca96504c354d27a28218be67acd4314545b0c9b27e1eb1062a4e9f15d6658a86618be33856c5f2d8aeb330cf6399274251616d5e55b3420cae87) (br 147 (k 8 16 0x58a648713d5a90aab0b1a98662acb14f573398a598caca973fa1854ac44f9e4cd59946a717343c51a96994ec4c43f589935f538bc2ad9a50d625190c58a7a29ebed393d2c5320cc8343eaca1a7e9aa7a2193d4c8a30cc83438cd28cb121c43a9c3f86c444a5669625190d5611c87d3e5c54d8743d3b52d5f538b5a648754f2e5721aa2a7a9ad6c6196228cb15993d2ccb168858c75094655221e55906a321e1acf) (br 179 (k 8 17 0x31a5b3f58c4f9170f57c8686387a136f21287d6c28d5316c3b4f87e5889620d867f0f22ccaf58a1acf1561fc3fa7e86198cda98319164f8ff0f475095985f1fcab398cf51a9c2dabe878cd2c4a3539631564fa9f06678b330eb6270fe0e72f1673d52ccd2aca353ab637052acc58a7cc3218b358c7312cc33f858acd0d67843d1d424f63f916b304c2f8cd5309f3ca5e6698c589cd4e4715222cab30c878ab61a7d9a30cf25899c434a353ab63f9431cc8396846a6aa71fe3a3161287) (k 7 17 0x86943630cf27e1e55a7eb3296a310db18ab26cb115c5f22c97b267f21c689025891673a192f15652b345161e96a7e88a3ab159aa61630f5cd4797058a5f0f66d5f2ac459ce8614acd23ab121e9ca7f2f5990f52d47c727e324b1af93f5ccb62beb350ca387858acd0d55edca2ab69fa128ea3218a50d8c8ea1239d4c4f99a55962b318a52d62a3538cf87))))))
(br 100 (br 98 (k 7 13 0x14e7b33c0e690946a71469f99f27146418e63a8ad274664254dbea1e1a6d0b794e3f99f6765e1a27f0d939dc8e93b0a790a1f4d36ab650ca79f909154d910e9d2ed4a3da7c19f272b8ad8ff671eccf3b8a353aa4a294552a3a92a9b17) (k 8 15 0x1530f14b21464152c133ece306864494243d1108349ca9b38c350c8460c5d4a0b11e52f8798551a953b251276890243d529f87d9081dc5729e4287a32a996ad433e86534ca9890954450d534525ec1364589532d4854a9289fd0d311164f8b154a950a194851b22c65a19e53d9e42a54951a0ff6727f4312f52a9b794c53a0cf9389b53aa450e7ed145cc15ac7443d2d2a8d9305955141b545909b260a34ca09f2f21c793e89fcb4d942493d148d3a9210f679424c19284393151d15254e89693b3d51436a8a871272a47796a12a32132f24e3b90e2b97653c854a27e3c947271214f4afd2e4e57146939dc51a9d170afd2d1a2a74b93a8650cde4da1d6b0d)) (br 104 (k 7 14 0x12742452a9aa2a6a167a39773f8e9324f99e8311d93a128bd0c58d4cb4ab6a688ea2253aaccf24aaea8b699391d23c97ac70d21ab39fd04b4ab650cc1a28cd2b459a949f166b115f59ac68f12f529834333e4a2945999f414a61a2c458b3cc19ac3c5888359935485452c56a33cb1162b58e8558caa296b1d444a590a5aa341572559a868eac59b19) (br 102 (k 8 14 0x49d3f43509212a1888a4a1e57ba3acca74fe4e22ea918252d4428cc3a38fe53c9c8bd0e9630d4312745d86a1d2ebeab24aa2a1a147a5cfe3a9096249c89484b361ad44851152a9a4f9861664450d609fc3a94aa95583f98e6cc450d3c818e8eb78feab418b32a4528ea62c4451c943054a55986bea3a58c851a23aa52c4c35acb49489f23cb528c8352841a7c27d66a1c5c5728d2729d1a31d271fca75581ec9f314f255942b3117a19cca35887f60d1715d2761c3c27d0f92a5a2cc6390ea6a8ec194eab2d63a1573f21e5228e4794e8bacc51cb92856610725449829f468c523ca0a729fa5223d29a2a5a28eab8eacc60a7f4328d6251c7716644582adc9d8719) (k 8 15 0x21a63ad4a106350c7343911294792d562234994754d90cb4979629093a2cd6a15a5aac65a4bd2186c3c495622b48f8e890acd6b1910d276121cd4330ca316251a928d0b123642849e483968a311b212849691a50ac490b3c5993e3ba2ec38c8c714a3c9424c91a45c5729d9e61a8c3b8ae539872f14ab8902679864ca53212829a917a286f968c1328b345d1a30d42b1878a928c5894643b3ca3a2ead966c35ab1490a324848d2b4514a34693b2d505198e849c7729d471d4650f4bc4c4818eab3211469cc5d6a1b4c125a51a958a163adb0653aac4c8794be6b0f27a90cb61ad9)))))
(br 157
(br 104 (br 89 (k 7 13 0xa293ecd19a9a9bc4f8f30f13a6694b1517657866a2a79145635888b58d4a21f4745cdf0525e82856e4f8724f634fd6228a84cf5292c59e21f7b10d3edd26a92a5290a823350521f2f4854ab503762cbe27efe27f472384f88f27c386ec9c93c1521b387b2323717f36932afa86c5e4c5aa0a7f19a3494a4316273538131ec2f9ce2eab) (k 8 14 0x24a979772751c93aaf7f22a84d9c49d57bf882c9d351bece08e358b32720b2548417e4e3b9f40eea71fcbb93abf67b99cc66976568c11e46f0df158292f4a5ba0b23edcd8b52cb1d7c90b3d6a2b65f5fccf23c2c8d647ace0f2634fc9b1da9c9face8711e4389290e5f5fee71755a4c3064eb7ac649d35aeaa24668a848b8c9c495358aa53670c193a8aa8a6b174e5095589aaaf154652945d093785059a5757b82c9c8bcd52f87abf4322eaf8472ae6f15790a4b5f828a6c169641682485112e690a5f15143c5abf25648b3ae6a1ab72745dbb53)) (br 89 (br 96 (k 7 14 0x10537a1f7b10cbb2322929a93a56c66be0ce0a57d876e91922e235af05116dd378a2d251726256a928ca873587ac4374de2c5192261e992d42425f0be4f1bafe4f91e1fc89243195385f0bead9ce2eab) (k 8 19 0xa52432d57c1988e51d1737c141be7e8ba431924e94a428bc3c4650fbd88651a7c94a7e21a424872639a2eab24e9aa6297a524d62228688c9d3113e58957358aa5a849355152d426e21732ae6b15426ce27b274c535ae915424b99aec5c667e49d5f24f11a99874fd092bc4ea129f95e7313537a1e8b8bb749e946979564850f45cab66ad450a1e5a91755ae433c30e8d4b58b5893e478c858c66be0f335524cd4852f878810f21e65ab12649f8288c8af58d2d82a1f4759cb39dc87a0b1737893aae8b9dc88a2f6122f196e96ac5)) (br 144 (k 8 16 0x2958a56db266a040ad35d3e4cb060a11b055885091ac12b4ab2c54a2bf05464ab928c12c4ab4662a3056a143054a41f51a50ac4ad1ae8794256a94295523e94240ad454aad9a27e52942a926287a043db3c8c9732ec98d2e0a8788d2e63bc3f269f62a4c82a2a4548aa6252c159211ac95a97245449d1eb39aea56684fd52b14bc8d1928c91a37a1e9f62a8c928a96299a162409329acb56a2049f2a44595252cc54f932c108d1cd82b12d45355bb0a9ecd2b6b0833a7b660a4f496987829bc39976519537320aa4a8a9ed2c3195739d7d9353) (k 8 17 0x29a58e7b0f4e50944450e1e8ca52b3c146ea961dcde1dc49e228cd2cab1bd465cc6f52ea614f96aba5255ba2a9b110929bab14bd4b4986f52d471954cfc8295a414632958a6c89f8c71949dba1276298237c154b296dd182569622358a6e95735cde29d5749e1e93327431ba21d272e5566bcde2e52787a8d3e22a92c149394e6bc3c6bc64b92d49694e29e3293853c650f4fb74cf3b893a22dd2e48cb650940887a7c37a968792d4c52754b74b910f4f99ed945cd47324a19e9b21cee6697f19a9eab66bc3d4b22a9e9152d4d93766a4fe624fe4b7317352e6a4164b834986ea2a628ad5860a9e99b0f10e66a1f9b24ea893527e1e84dcc6e99a19a67ded935493eaba19154648aa7f2523282a1ea5b148ab6493b354618c734f4678e651dcc8aaa29ca7e27ec94164a6f52ea717))))
(br 169
(br 165 (k 8 16 0x1312f78b22233e3b472428eb1c9aa6284a1b7710d264c35a91a2629fc3486a132d475926e89ad54b9a8296d842f3731dc8988cc60a27f615253155ebe292aac748b4152167c9c475874343da7eddb468eb1c82c9d4e10f73121c5d1c68a1b572e24c60b2723a4d6ae4164fbb2f849a1aa7086ad4c3326e229d7382c9c8ea4e58b1f5f2f2aa4fd4d90a92a28bcd8545a091d9ea731709ea631d9fa0a9ca124c53f9093d515414e62ed70c2a4cbb26a9685882cfe49986c15a496ad688cc4dd22e9aa4268b3e4ea3d9d7f) (k 8 16 0x19e22a9351ccfd58545ab68c1555426b6b5c9c16e0a1cd0e9e946262a0a8f5b62f26abc5c9695baacfc93a7ec5f5cbd841c3433d0649b44c79382af0559d0727425394c62e324b4a9c9333e7e0eeb326cc31059390e9f9274fe5e8323e6c84892ebd5766d1d4262e2ef554b67e6f115436de3247731ef6a2a12504c925e519629913e63a1c64a8284dc4d5a8e498bbb34c137566374c15dda30516658860b44812c4b339946cf938dd20c8aa1aa121ab53256f2ae93b3e7e304a898267b5628e8e20d272720aa8cc492cf53f4262f730dd4b4c98ea1a28298ce53f56e2f5f))
(br 173
(br 161 (br 135 (k 8 18 0x2662b4954505424b28b1acd146095a629594d846a7cab1fc9b20da220d5214ad1598acc14cd8698f2516955d636696a8aaa3411594157168992ae98e6cc4b24dcb17519b3f4717f8bae2b3d664f3d192b88c9574c792c6419255c9e1a292526ce19906770dda2435492b8b334567a3849ad6a52c4ab639af2f15f86a828aa928cce493a8eab9598baba0b532536acc5cb331f52365122e2aeb750d2e42595654b267b31) (k 8 15 0x9e952dd334c54d5194c4415419aa7a5564b1510d6e8dda2a6a45d6743696aaa7211727e7add4354b9895f5950d5564a27c63c9f6ae6a2eac1ac48d27cc94d64b170cdcda7b578ca2b3f0a0aaa6ec34b7cd62a526a225258adec7c667ea5cbc336322c60a31ce613717435864a4cda5eaab2464c6470e2eae9a259c15061cca530c4bd9245e0a83d791513f9eaba8aa1a84b74acae2376524bd93552ba97a2a929293659b191513062eb386ac86bdc5d5222eb8aceae90cc35ed3e598a8c5c275ec3facc1fc8641a7da30555894afaacd146ea133d2ca94ab30d21aae8bbcf50d515598bc169727)) (br 97 (k 7 13 0x1ba6c992b0cf45868aa8c162e2d5512e4a2aa2c536451ee7114266a2fe9ec14cd1ba6b584544cdb9ac31186c9c4164e9e866a7a54ad4c9416aea6c85392f6a4a6a5ed63d78869deee4d6aea385ac85af2f) (br 177 (k 5 7 0x4644367e446ce5851963c9c9388cc9cd79f98f2f24e8c893c365f0f) (k 8 19 0x9ec846095a5a90627ccf468c53350d4f54211b1731d5651d3d8cc9c94a628c92788ac290cfc45d5d4368a21b279ea828ca624c53d90c3c4a67220b214d4dd19990a6b0d4fc9ac265e51d7788862a1aafaf7294e5191615b61a68cbe1e13d49c3d354fd218be0c178ae5d99267860a132115751e4258c3c69d47bd98f2714793a83171218bcfc5fe4ea09ba45d4f87a7e9f33d261272726aa0c5c97cfc36485270a6c84ef0f049c9d0f4fb1e83126c724ea0c5f6649c8ca4f3f05f93a431755831d4790a7f2f4451725e5da2f0fc185eeaea3c8511082a3243a4cef2713e6789f49c3c21ac197e8e3b9ae5c4cf93cfc0ee9393a431719820a9393a7c53d3e68c3d8f1099aa83171ae8ba4f3f2184f98e27d2655c9d0924e64c3c93cfc344c71de4e9085e23c5ca773))))
(br 177
(br 161 (br 135 (k 7 17 0x20a45aeab3cb45992d4bdba5a97233caba8eb3629b33515759e5a29c7792a4e1dd2797c342d258a94c133e4aa8a92a29ba5a4dd9e9054f62a8c9154966a14eab08b53d1e5ed10571a4b3967a3cbca39ba55c9d4a1572f505322936930562c7) (k 8 18 0x96cd42ccc1969bb0d192d125b455454b03bd9d77156a76885390eab3254d86c54b58c7499194256ba5811a319ac86a3b4b53ddd9718e8710d96ad2a5d9c8ca4a8ab5d5621b29494afa5aa5c75155286b5dcd765ca7345922cebbaaf1d4951567cfc41519324c651c7f61867cfd0509308e5398c2713c94d9d3f32a7a56c3467a2a86ae2a488298d2f13ccf1cef60d982992366831d25264c34a0a5f1519ed589ece2ce7324e7ed1023ace7f2cea709e8f6884313d9724ccf23e7e22b5959ca5a4acc9692d5563a92849cfd498ca1ac7558c9425190ddc7b6e1ba4715d66458ef0d19e8a8d1cd8ee4595259d9c6e8d1599535d1596895259b174932e5299267cfccb926a3b1d06067e3ee2a485aaeb1db3b4424da28ccfc2ad73609ba9fc346e94a86b1e9727)) (k 8 18 0x9aabf114244d59bb393557eef1d2ef1931e63a7e2bb1d505091a311283bb28288e7593b391152519c497d18e9fd0559b08a0a7b8f22c68d9ca0abf3f1baafa0a8cb1c9fc3716b58b490d53976a525a688b3aacb19a986c10c7559622ad4e51b76ff2710d2c28ce2cc5b467e4592746573638b0cfd1e6bacf4718e45abe93a7a49e1a57c67c9da249d7744461b04cf5366a4d4d149e330f1194451d554d19f8c39a8c749d5518ed1a7f732e6d786a9f2f))
(br 181
(br 161 (br 139 (k 7 15 0x17766c14518a387b361573d2c57b22c559b2a32cea8a7b4b67b56465152cd3f0c582962cf359394f68f2718acb8dd4359e52d5fc1a8f290d7ae73f307068a94b938ae49f2e49e8f1d1ba8298a6a4895cd3da393d2b9052c4dd4f59f31) (k 8 18 0x5dd475bd4b86a3ab3cb51914186adf1522ae599e374c120b152d4c933c8ad054b426ce2ad4bbd909b89973448320a6eafaaaace26305324ddc78a34faacd58d667a8f730c15a531374a353931297574b86833e1ab3dcc0b7ab1cd7b5c56709da2ab598a086b51ce6bd946ab14fc35cc51d568314641d2d8f27129438ee8a92d938b1638b53752d05a98ca3a597326d4f96c7459cc78ed7c5699a4a5594f68a5a98b1912d8eab2a6a331553825b1d4bee64a6bf67c18a5c64d731d0d456de454b14659f3f10596a629ca3229c454dd53cbc9795db719c2b5675ce5aa6d1d3925eb98cf51ca7b3cc44c60ab894564ab327868a52655953460ac58e24f45504b3abaa4c55194e5a30f)) (k 7 17 0x29ccf19f2751c90c3d1724288a5a98a32678bb18e9f97c5dd9c7729ccf938d5976a394f714165e20b2f878193b49ba5f3064e9facf4733e2f7309fc650f45ee6d711d5ce7e5dca7484d197d3cab9829f8a5374c10a331ca7c3cfee66ba1e8be0c4352193b077f028d73bfd1e4e59d2790a9e51d4f978d74be92c3))
(br 185
(br 161
(br 139 (k 8 16 0x1ba648d667cfc2ada3150a3cd93f72d8b52d26305154ff560ab2bc8727dba9feacd608e79152599a262d445715634526672cecbabd3f11d4560aa5962c1678b4b0233b56334c5baaa26097c198d62f1062b8ce4f8d64391c304dd2cc66359477fa3c9c608dd50460d5c87956abe0426eea559477b8a9052ea6789de5b370faea961bb3d28d55119498d65599f4b9f9192ae133529a35667d64bad1e4e19ec1536ba33caca83695deae51dab43d7ba8869192ab3062a13db8abec4a6aa6c649eaeac99fc94293755b5598ab02524d9306d23051570d81ab8dd57cc9aeaa2454a92d5512e44fb24d912667b061e324dd84a7f31) (br 159 (k 7 16 0x6e8ee5a966688c4dd53d4bd4b8ca1286a4b35306b8b248aa1a64d9435cc78c91931d5534468b262a86d341bab13254d3363298a1b5f1062329393aae19c9b106936b8c9539575dcd749d970c931a9c37906934f88d2d459d57c190ecb94eafb3667b24ee24ca70d7c1b2e539269f408a733c538ee33e4eab90c830cf8c99721d576ea4da22c4cf2d46baac6698b2d14eaba4edd5995524edd29ac1d2e1b1d) (br 147 (br 99 (k 4 6 0x559269928ea0a940cd0e3a93233556b1) (k 7 19 0x1655146e98a66acc27ed26085dd4b31b3652d5639a9c457566b20aa5a4ece72dab598cda9687d9d9ea3810f3649e4d8b19e6ed2f1e2d267dc547bd8a8c750943d15a4b445454122a60c75710ad679096ead35968d742cd7b31b36619052651d56526396c5e5cfe3591d564498d72fd58874f5715dd596792508ebfa4a9f6dc8eab292dee8f0d)) (k 8 16 0x17b6897b8690506c98f955ed81b0acaa6dbe6b152134521aa4b16cfcb486a9a84d2c5352f70ca3968c133d2d2d4b9374d905bf56bdcbd25b39755bd7ba39154c4ddaba7e6a374b925e1dece1bb6ea3aaec5335662942e3ab64f2aaea4a9f19aa316666d1c570c1a7cc3b399c96a4b57868c119a8a8d25c4d5af659ade2d54f6751e5ea51479793e991152bf2d6293a5a97266ac58e18267c95152f611a4093263538ae2c58e22a9f31d7ba3cbda30f))))
(br 97 (k 6 12 0x306b7b5d875dd4719f5dceebf90d48577b389f49b46156bdc3521a399f2714d414b533552139278694749c93d9daf53d3f0f04d9464fc3e6aa094793a4317) (br 81 (k 7 13 0x2bc8698e475babba9b2d2429aa1b09121586e225a90a94c9a686394e6be1c4f9ae63ddd47c186b6792127c6e926c721d573f0c618e2f98e8e358fe5399e2949927ccf3352651ccf55c9c529ba679625a97260d9266c3c19b1d9ea8251ccf9394d33e6b17) (br 49 (k 7 12 0xcd34454b143babc8ca62b928e2ba94bb22e27ec708f2745cd63faac3b8bb15d4793a2ec91a39389b8bb3c628ad6086530479539760c193a2f0522eb52128bb7431d4729e5e9393d8bc3d4a314c1345320cf2729c96a42c74bc49d3f484beb3c5d5645c1646b93b459e93) (br 41 (k 7 14 0x4fe0c178ae7b1fcbb0eeb3a2ec902f9af3f68c9f59e8edf98e178c7c1aac2d4ee4fd27639a2119a6b733f43d2714d9fa1f8327e93a1e750c14c64e97c153e3062e3458321d3f1bb175884f31d5146463c9c93c5c8b9ae53a355693) (br 33 (k 7 12 0x9f45c51d3e7b2bcbb33cc7a7ea3a1e8b99f8303348e1b9af3fa38a8d1ece169a399f3f63c9f939215bccf8baac1d53e27860a6267c15192ae4e20a3ac9d67a384f93267c646b94eab374b59f866a7d0d87858c3d414fd211822425f20c4f55c9e2e93) (br 25 (k 7 17 0x2acc961e7e11d3e17d1d8324e49d3e27d1a649ac4f95cbb12768b3c2d4792848d46582c3890a7cc7968b0dc490a334d21e7e8486393f2f13f214661e2941e56952a630521e4e304ad8b86690e68c9d3f1bb175889399c1d90ea7093cfcce1d8a91b97c4d93d5621e8baa493b459e93) (k 8 16 0xd74f95e63d1c4f9ac572eccf0c73454a46490c3e9a1a34d1f8832952713e86c3cea4b427d822d6632713f0f828d14382961e5acd509484284b552c9e2e0ee54b0487942c522edd34532484d1424829a243933271ba4cc3cb8cfc232c14fcd19aa7a6ec5d624fd0f24f1724ed167a4c98a7a68a1a24e421a28698e1d8a11d4835dd3e9333e4e27cc71a24352134487a42c7529214fa4e5e43d4114a6099f274862fb326a98a128694d4d6422c3478cb1ebb82fd1ccf09e5de7e63a4e4e4fc6b0bd6f1fcc7af617a9e6ba4ca79784466b3f19e1061d97d2727127218baac4f98e90a1229e1213390e2b539ae23e1c88a5f779f8b6b473fa39194f5218780ad2667c3d3f4862f83))))))))
(br 161
(br 139
(br 163 (k 7 13 0x20aa0a33391a94f66294da45a6735d16955e4c8324a60d059cd5c8ad448c8a8abbab66ca30cd3c89f4e98257ded562f6abc5aae41c9c459716ac47926c1c98498e6b132e68c148cb36f64d7062bb3527aa8cc6cf0f2bab48dd4c6735f) (br 103 (k 7 16 0x4e4b128d5151451e6c3760a3ca7a51860aa257c159b1ac792a2c5cf4a3938d12ce2a23c479faac4e60a70e7a315468313649946183052d4ad375a2375024593d416722d4c51dc479fd2c2cc93192ab3c8833394ba88c92e4d94581dd264d9170552cb16095122d470f) (br 53 (k 7 14 0xd79670f6cc0be47efef651aac8357c4f5bab4a7f4b24e2aef645e2c57d4b4a53f568a8b169ac3c6ec9d3f11f572729fd7c9fd2e7a57c9f90a9ad2d0543cc968884a1edd2cd4d2aebdad33f8ceac26a8cce5ba649394156623a6293d6eac4a124ac99f827ab127e6a64b761e4d4aac962b83) (k 8 18 0x16b6514682c746ea0a87a7c8aa1e52a348e90f4fa64a595f52dba4e60a8790f4fac44564a94b24415411a5199c939aeaa255519a2a125567e2d505464528dd304a55acfd454245dd82b4a7f27a584f62ca355423c7d464ad6688ada527235625191582dec415494655593aa2a2dfc9c939a0afab49bb6705ee99af4b558379579f0a12d56235d56aacfcbb8b49b28f35c779fd2c9faab4518b52d5709af82c50552d3d6e966a6a126c9055154b60cd46cad22c57160c9ca69055358262c94449b22955a518abb767b3187868cf50521c3ca0a4a5355a48d6e98b4b41a4cc9946cf8b109f05bd8c7b3fbf5de9637b1652d8b41abe375194d44f5ba5c9b268ce44f44fb066ab491292c3c2ff0f9aa4b15c197b2f78b0a3416f79b64c60d8f5897b82b162c539416fe9e9470f386c5b0687a4ecda0c9ca8a4d61ecdd7f2e57))))
(br 135 (br 104 (k 7 12 0x1752ac9d3045993e649054d5475299e60a2b2524b390cf3066a163358a9159299b1915d52682506e241467a64c92c43318259d4b67ad2ab1ba5599e60e6eb266c414c639dee8f271161bcaac954a33512414a5265820c76749d4731dba127d5b37675ecb0acaa2cd62b2f) (k 8 17 0x25ecacb54519e4b69a6ea7298c14356bda7e8e3388aa4a6715296d853db386e44d4f99e57ab9ae1724154b4bd8253a7cb133cd73b896b74b52e4d940860b5e13ace3394e9f25a33aceab9aedd45cd41deceaba8e9392d27297c64ad4f4acc9dba5c94d077b095a8c96335608892b5154653949d9ab30c19a854d358325a988d35f27aa5cd425b2f3369acdabf495289aa932f5043c9469f4c852b35562ba8a95f96b14b917159a9252a2acd58b1c5291a82905609725a96930515669b2535924159e414218de84b254b2d4b920aa5b0497a96d91828ab355a19aa5324cf11533ca56496a5c905609b22959aadd4915534cf25a31d6797a4ead32893aaf0528c5654ea398e31edf2f52d3614622a77b3860a958e5a68f2f4e4b38ceab98f2d2b2a3c9ec24d50522a93a9a60d8b97b24cd52e7b0d)) (br 147 (k 8 17 0x1050fc86a7e4b21a63a8c4da3268b7ed58d6a38cc6898e7330cc994629d3e344735998e66d8ba485399f9b62e7e12f8e8b33462b4919a8ed748c965aacfd0d1123c95e5556186857b46bb05bd9491a21a3154752fa48d12b61b7ba388ca12d1524829a29ec36fe0ad5863a86cb4c934494da44558e5997568a4b4103388ed586e3598cd599e5789da2345023453e345522d2c11e56705b3aac66e1a63959a499b31c97ab266d243599f3fbb85050555986375313feac31f3797166cf086b4a0a93b3a0c4fc9ecc4dd94ab2304948d73f12d53b56dd0629a2b59f858986b560dc63a434ab5c55d524559bad18484753d9fdc6323745a5515845560a622a2acb45bb0d575198282bb6768d7b22e3ad123aaccfd9f4b) (br 159 (k 8 19 0xd7cb4b119a9aaad5f52c62b249e99a5899129e595754d67a4d5a267b746ba36962c41deee5594e439ae63d2ccf2cd6a10e689af4b6489ea6add16667ad4c9aa83355664ea49b14e6790e97e5c55b5ea5b374f96c7464a3b251a25999b4f992678b557c1cda2409921ad3eab13e68d2d4e13eab1175f2389f192559694fd2d8b33858a9eb79cc9f438ab14ec90c537486539269f22c5a97260acdae13d28d571d0c155a64669726098ab1638439924fe0c1bd624ca4ccfabc646e8dd2d6526494b3766252d55978c957ccd928b4aaf29594b2a535f25ea5cd65b0d24a5952f0a34f98f4d9692f2c4c90af9ad663315) (k 6 11 0x5454518329eeecba8f0d62d8f22aa289ac25454146ada2c5c55576f24a8c83455656737354362a526a24168b7b1a2639af4b)))))
(br 191 (k 6 12 0x989bb270609b33543519485260d93454a585194b58298a4e4f9326218c16499350a14658e45898c152d4f95693c9d1c9a9a2868b123643830d722e528c886b27ab13d22d7b86d1e4ec3) (br 167 (k 6 13 0x46521063a7a88a4ca59a9a224e43832528ea129089aacb1d4b49aa5296c4539487073f26a8ca424e5314a50910e6b98f1d4867ea30539aea91528325ac734460c87072f1216b92135e1ec3) (k 8 16 0x2ac344c755a9c0ce5390eab9f97c8f24eb6a7a4f51f1725a21e3a84a421dd095dc90a1a671a39b065829429f9391d4868e4f50d375098b93d27ac74d486cc52187d9c29cc72d831e8e4397d5651d772ad9b13f27b393f59f5e24367878bb224cf8b92729c8f2acc395687a2e13e6324d9b93d9f46a306291a931fd2162d17c98498afa4ecf931ee7e97b5c21d694c6ce17c688c59099c879f8ee639274f93f1dd9e4149fad519314dd8b8dd3361e4fcc727d176b8c999f671a3a3ade678feab51a0c20e421a36d868a72dabcadf4714f771394a6eed79f93f48419b1982a1b398ba1e242d717ca731d0d18e539af3f43d478310d29a44ac2abc86ce6b84361f294846ea1b3924228f5f9498a28f0d64cad2133d9ad9e2e4456121a54912909fcaba22b090c30bab52a6222582932429e916cf9386bc846bb0ebbc365ec3))))))))))))
(br 110
(br 138
(br 129
(br 146
(k 7 13 0x3ccc4d125ec952491ab3511925599e8b8c7430cf18d9284982c50ea9c992caafab2ab31909c912d132686a8982149479759f9a2b18c8c7411312c4d13f8b16293d247598caf4283435459262823e82b13256521f598ca3417a4dcdd3d50549a895187a7e8b99e0ba9f23497b24b121e9faf51733d8b11)
(br 140 (k 8 15 0x918c5be99b61d2345aa233e1e19c9baca9ab2a515bd2dc198348d41cfac425498ac68218acaada4fe62b12629910f58b066b7510fa3a82468b1345475e93128698ac450d3291162d99acf491ac29685998a2ae86b113261956c19a98b35d4f4f51b51d430d6aae8737a0b344e4d79ba7a9889bd8c8335d399a8d9344c9b8859a86c2cdc5168739b2ad61b36164d7f1695466266d0e8e56d4f8d99b545395153d2a29aa7b851b26399d6f91c14ae8c7a1a822f6d1d0e8e9f8a7cfe464fd234267a58d3f53cd750d0f9aa5b59) (br 134 (k 5 9 0xbda86c9315511956e4cfa1aa34123464a86609a246af46097b35) (br 158 (k 7 14 0x795ac5ea5ab0d6423d3662aa2994e44c8d2ccab2a4999d993743cc7a8863d4479c48b1b696f45c31d25891e66b110ad468aca82bca844fee68dab73113f58986d79a90533c8ea629caac5598e5aa0d0fa18c32d58ad926e4b51b4bd3762936b68bd2ae8baae870923a2fb1d51d2f54c8eac484c142acd98ea5e58d068650cb1446da47455aa743544122aba1a6536d1) (br 161 (k 8 16 0x324ab2f56720aa2a82b1334689926c94184cbd2d4d4589b2848589b2649324fc3caba78d94241fc6353953b799e55d3ee60bd574e25cd611cdac3f9e4a0a3ac8e053f1622c4f24aa5e5ae0a474d410ea341592489828498c8ea6a55569172ad052a69f93f2595647ac509095b9a9ec94d9414746488b8ea82a9ac41e48b545093fc14a3a1e64cbc8ea0a551324388745c963184392a82d1c43a9d6f55a6da331) (br 164 (k 6 13 0x19b30c63bdb129b5b4c528f3518a2af5b9ac5d1b2a33f1115051a45d2d4d853a6ef645d3151cb12aec94458a0f28bac4ab079274fac199a9924435d175898a61956d9162489b2a9cc466b066b37) (br 167 (k 6 17 0x5c5836acc951d5548cc1d8d8b97d449b222a2b14672232d141bc8516ccd436827c6330d370f2ac5398b2f4def615dacacb0f51d1b4dd2fa897956d05645594be6b31) (br 170 (k 6 12 0x11b25a98d4422ec921c9f2ad36ac9174bd1b48e0a8edb4bd9b2b6a3426c896497a324cf2ba992f662c5) (k 8 19 0x1dc97a2e9faae218b39af7b64d535457fa3a6c978c5b5f2fa8aa68d9fca2a7e5153f298ee5c51741536c506c947734168eac8d6d1d4597a7e8d829e8f2f46d7fa9cd4a288496260993976b4d1978c996a620d197ded57514aa1a260cbd314b4c6142156a70fb4798a2f7b4d8b11928889f58a6eda223512236d4685ed44cba5b11514d92a6a38a74dcc58a169334915055351c9b4cc44a3a7e58e82d927ea8aae51a5e82aa7319acdca0a2e14766a0b115066a1ed5320a64db4c32b28297ac554451d1b5453fbaa0aaccd6635b)))))))))
(br 141
(k 8 18 0x9350cb330d1d0451a51d5e88ea555767093ace33b98330fb0e53cd11fc9b5589b1fcde24ed145d53cf87753c9bc8ac4545275e9735599261cbc4457a64884af45eb44d9099989b2b11a25eb26e64fd1730c23a82a5b39b3aba9fd0c8d12f6898f5113b84a9298a832716968a22a4941525636ccd5562345e96663b146192d59c9c5a5a23ca92888a39ae95344c76ccd70e4e49aaa23c9b2a4a72d128662aa2c991cf453a8e28f354fd9f2769acf49acbd055e89aa446092258d1c7727f27162d7598a1a76a7a7e97b6ebba9d8727f27166a1d1da226529414bd63c646489898a93a32bd22e4da2c8c98ab323293b456217ac94267a4a519424d131d9b25)
(br 145
(br 140 (k 8 17 0x15725f4156529162564a34bcb159522848916489968582bd26e53c9ecdd731465aaf67f711414a58319d5950cd650d4e498aca7a91122b10d7acb057b492c66b8aca4f63093588bd60b5d39a4939c2858932acd26e23069ecdd8729d27212d79facc1b4cd388a2664b52b44796a9fce5622ae5aac4f22649c9aeb322c4caf4954882ceae539ae331af3719c28662d5d3e6bec4b560943182d73148b6ccd4938aea6b2f4f6f219d3f27c3b14493479354fc9fb2539a187729d2759b44b8a726b97ac72ea2657135cc9ac9414d53750e5e2e2995652935d9b0d) (k 8 15 0x50d514d47f31464a7245e12315b375175284c94a4b15e9669aa8c608bd949b268957344d99aa2e5457145e73050569b3299a8a4b32b8a7f29425664d62e1c52768b345e9a29acbc18a93a86bd506129483bd6466ca5b23152750d856492f68c344e62ea088baa6aeac2a0d0c629aea18af54e828b91649e933511da1a4e62b1db249c4cb123c993514d4d9524a1ce5a33d151649a2a0a522ab12588a0b048ba1ac96251a22e8697ac90895e993093058b25))
(br 169
(k 8 16 0x34456a9f8725f7326a8b9355391729d7a27cad2b857c1971ad91760d922c4c928d8367cdc64adaa88ad9a935b9cf49b9113050958ca4a2ec962853dcd3733e4f252824fd923352f68a1249c68868b254793a770528cb9ac4b993fb0a9f5928f2f9889b194d1869512126c9924e4d932562278cad0509544bb7526a7919e23a7324d620e695648c94d4f36715a5755155c93689665762e9ac14415b284a8c155a284986cd16998aa32f9b89fa2f734ee7b43)
(br 173
(k 8 18 0x13546424b1731d37b99cc18e8cecc9b49e4c87a2c22d675e93e9f92752525465a36311e938ee238d71dc8cade4726e3ec9ec61628d314c9c9c472184dc962b87e37ac4538deab398b109145d624749d16b322e8c98e1fc97a7e932ccbb98e8b9ae73324c313e4d863c9d3f5396a578e65993f6196c97a7e34561464b6330e64d9863f84f90cb647cd8af2f45e932d124e9fc64d915a6295ec920a8bb0c5853998b2e92ebd06565515053911a526d2bea83254d44fd3d649ae5ee8e9ccc4b092f50555335a30d082c9d2fb193f6492731e8e9ca77195589add59f15a449363c8a0aa29cac5a36727e868d79ab3459da258d479a9418bc1458e1a9acbe6e1194e563591195e91b65169566626ca72a4c144593e868738bb261f43)
(br 177
(k 8 17 0x5455d88a529ccd4545399aa5e4f54793b446898b554fc4466aa0ad60c69e9a2949b33527b279bd249b9574e5af9ab463044a56335bf859af3375fda29fc641665eaae4e8ca6e68c944de324e50925282c6494a0aba893d65058caf44a57b25a4937125a0dd41fc935fccf9bc1411c6fa0a129da72878a4ca467ddd475053b2eea0a77270ff2f9b9291552792d9c9da5e9ea4b5d688ba89314f2facc64aca3b3d1bd732eb379f8a4a5ed13046097a68ca44c90e9da0a29c875dcd74fe5eacc6468ac2a0cf66a17b610a0a64c9ac959bac644d5419789966b461b43)
(br 181 (k 7 15 0x64cab6bc8bcdc49d1939dcc9f98ea309f5a5618b97a2131d5a5754bd5d45ef6939619f8c717326e9263a7e33e2ead22eaed844752a3c8b35892745e0a5a65ed11599fadf4f98853a8e9ba0aa4af44bebad124e9b9ae9ccfe3225e8b99b6525e4659b291394a5368cd6497adf4186868d74c7356e1c5cbea5b3f093d9da26395d8b91d9fdce7b43) (br 185 (br 161 (k 8 16 0x49a7c57b653f98931a4a822444fac58f4fe3228e8eafe9f235833517528e8eabd3f6c9312559206a30a4f3160a13171594c8ab314a12bcc16490f3066b0d13215a9ecc5516493f5895d18296cd50d2a38f4fe3235d1d84af40f247a7ea4ac662137a3a1e6bd25354353f8c91d84acc4c8a13066a4257ac72fabba5e232b1326ca49d7751c98a92aac5c8ccbe0a17b4c963471314e922a8b2555a093b326ab8c1bdd1c5a6ff9b1626797a4e9830f9a9092a29fa5f3127e9acf63ad1) (br 81 (k 4 6 0xbd21298a333f13d88a326ccd46ca12c7) (k 7 19 0x4d519494525119a98a46a4e1b33509d4d9352ab62ceb12a898a1c4c5546ff3149a5e293754fd2f8c89b49cc5234aaa4ebd3264a016ac59f5650549cc52719b374952f298934452f16737494c931dec9aa7e1599a98a8ccc4aecdd25bd8c74fd36939471374953e4c9569331e4c82ae2bf9314bd2718b25aa849e2eb126ecf878b3a4ed145d9273))) (br 161 (br 155 (k 8 19 0x2bab4aab7b62d571474eef636569bbaae3323a52517252a8a333f58e0c8e97a4d51d45d3b1515567e8be0d624f232a8941615095b56955551466ea5d058a7f755688221a9fdd63222f83b09126b058c5eca9d90f5fe6a949e48c9311394a8f2d128264c6509baeb4ba9755b5455a5618b93b51d57aea1b9f09950535689426c992848131fc8b08b68a7e8b90c1fda24aa2e1b9cc568a768acd3b588b124c24d627f1b222d3b58b3c9e0fe4d541545094ab44ba28298962ad1048ba249fa5284d84d64ed7d584b0cd5293cd9c465299a9662b5195ea1acf857c1a8c27e5259d65555618e91a45c51a7d32232d103568cd492cfd17589354fd0d45d86cd1453064999f574eca2aaf4968951212baaaf495eaba4c56d58555524b0d155d8b86ba1f575766b0521a5166a5eebb2f) (br 135 (k 7 12 0xa78accd456c5cc0d2563311318baa2a4a1ac911d4d5325d55164864cc6f2546d219ea8a6498b06b1226c24950d4d672414b14ed2533692d1056c5e62638665633168a9286b644c935344ea9d99eb28c15e83394e6bcd45ed24d15899319) (k 8 17 0x4bc5866292a7f1722e97e5c8bddd1931c4f9463453f13d172584b0984b598e606c062f5174fc7f6186ba8ea4c64bdcbc3398f3f45cde15c5790e6b51c2357a58a9c51d498c86731e7e8b8d73265e6f198af162b31cccf26c7f1662196cc323e6c31b96258cf498d159d0d31c96aaa8ecfc9fb3f2f20b17cd84bda2c5afea7adf3119284c975e831094152d4fd5a4fe9e255054bc82886c9d1d1d4e5a22ced131c27347b3b2ec7a76c5a12bbc5c49d17e5a5b3f36e8ecd67a4a559504c70febd06368a2e5eb248d92864c9c51cc993d249dcd449eb2584d794a6a9ccfe323448c9a34713668a33395561aab))) (k 7 14 0x15a9cd9d4f5bc53e329294733e6f7b14e4324e389374692608e3bac5324dc8d67a2cbf845cde87dfe62aa89aa1f7f9ea4a4d57b26aaba78aeaaf3545e6e53d2517b4999e8bcdcc939e4ca7afe2a288cd56745e6e4de921b3354652d4be7a4664b832329e8c72f451cc643a7d67559498786ca23355266ea3))))))))))
(br 134
(br 103
(k 8 17 0x9b1072b40c27485284995796a5e8326a6b295c5a90a62aca690af22c8726e567b1b28d3c8969b2792ed64468f6439566b1022851a20d32275414e4d9648a9204c9366323646cc0e229527e9b8a8a533721c57ea32751e5610e93caec61276ca8298a132ba98a2a7296b24a3b65515bd29193ada18a521d2b51c87a9e0651c95c9ca1a9f3e256a1a4687a9d8755ca1aae570d951e5727c890354d3719240942a72126ca1d11c188754d474dc4dd0f95a9c53c0ecea32a223b434d50f6c91d51d0fa2aa6a09199c9314d5252851148e0705)
(br 108
(br 97 (br 90 (k 5 9 0xaf23d3249942cd0994d51d24d113b87735d02a30d720d3235eb2348d740e2295) (br 87 (k 6 14 0x17fa3c9d2f4dd1902bcdc6745f06b7a8e97cacc1ade95d8c8c8994a8a16692797d6c2ba8eadd4ca388b254ca51e3295d0c2aa64c9eb62badf23) (br 96 (k 3 6 0xa124681a2e50c1495) (k 7 19 0x119194d69d13e47932cd20705122428de47a541bc934f91e11a6b16c8b18d2b2547d26e919fc3f0fe4f17c8f6b84092a4c89595cdca1d1cae4bc5b48c4c92a4892737099246564fe479709b9fd6f95d9cee2ad232579751e4ea30a69593649d46a1)))) (br 100 (k 7 12 0x28aaa94349d194a92382a9c19475408b2195053689d4f8938cc75284a34aaac4ac9628d2f3ab0a22aca21d2fa29454bc6d328a148e0aaf0f2b084bec2210d49948891264950c6624fd6349d294b622508bea4e3aa448d136a157b1462946252c5979395852f328710f697a44a14aa0aa9) (br 76 (k 7 15 0x3149b344244711ac5d6290a82aa4a112d62a0aa305751c9b1acc6345112192723546af04a89e43a6c41a1ae6ad8a7a9a561a2a791a0650b049792649d2f45d47a1a4628d735854356d2332a0614e50b34ad94e9528e561ad350da468d75511446d14650fe41a46368e68198257c15a225457c1536ab) (br 73 (k 5 11 0x91b1c4091a82aa4a31224a942c12721af3f4dd17a591da8a8a84a5a26aa8a533f4b646ab) (k 8 19 0x428a92d47d9782ad22852d59a51c748e84da84d11453e34561304d240cdf05206a995e51841a74c1414955596b11071418d23c828c799aa75221069f4bc6926c51cd7978712759a51a22915589120c9b6390a1c49b09f4bd0388aacc74152a12a82aaca3508952458a28d6a750952854e548ea48d5e29d2b0c71ae4e95a0c7311d93a5b2325691c0d567b12a82a52509055494622e95a0c7323a9f8cd2561296d0c9389529e7e96c8c6ba5ea30ce2554f0355a0413a8323b2357a0618c82c8d4340d4e5184f9ad171cc5328c94a0a8e94e3f9472326297a470355a1c10d5e5189521d4e2bd525e5514a42f65d4729c47555a1943a386b21ca33f94f27286b1d1449d174a506298e75b13e63a2e1ac2f29d299fc8d2b22e0e68741495a194695ce44668e3f8d648d2bc192ba8c0d568d)))))
(br 98 (br 100 (k 7 15 0x26238a835d262aca328ea96a0c24b89675054baf97b2d14e438d6174713fd1446541ae8a5cc497d0525848952ce87a2d6c595254b51d849094b63288e0c4c541a29234dc98d2e1252e5b79103ae91956e8a297234655950525849835a65b6f12b98a82506ba274a92627996941a2d1caea1e1c49d28541848abd2d234465b29) (k 8 14 0x12d132988a348851cad430912f1a4415490226434aa523194448e8a92660aa08a92049925b4326c879472b2865220a5eaa469504911523a966810af2369643a5e66a0ac18c9415453110f5493a4c9423aca424a6b4c52250af41c551358aa2a475266531d84860d2c4fd354752581d45274b6229f22e8e97a2a3616743523a491472548941475320b2a92065226d422644ca744ccb622a5066a3b1949ea25a8cd10c9d4b49693a4f9665eab7194c92d4465212a51af44f9a5412944e94a6690f4dc3b95c1f49c5b51a6612565492652d17b094a542c3)) (br 73 (k 7 14 0x97a8a9ba5b4b17a52c3d532a24d5579bb4630d51b390fbf88bb449b585194b52f16a51a333fa18a19869b94697ce48c939a5a8f3f43ef6233370c14667f434bd0fb18abcfd0943eb628668c253f43e4729) (k 8 16 0x4c48cce55109b08d561999213e63aac862db37274b468aa2a0a7e9ba229a91198a5a41496b36330311919b8707c3318264a32ab19aa0a5f3781a4ea1cac95a869bd4c26ca9544c2cd44fd0f4ca3a57c660649d03a9d2c4b4a92f592a314326d231472b3448625f2b5bd23cb88cb34a1c1491a1eb6193193443464e96d0d2ba3879132cd063a1a1d052d25a98e0c6cd1e487b18a74b20a4396b2312d27592a353864a1e84a5b2312d8cd0c30e7284cacae30c474673254f4328650d4f6314e87d6c60aa2668a784a1e52d2f30e732b19a82c8cc231ca320cc31a21ba3263946464d14ed0c538b687c8cd61054ec64a14442948128487234995384f9329d16d5e09963a75563356a5eb4455d0f4e8f2c93a9674dca314c8330c4d8c929d3968ac251c9d3252d8cd0c3b9324ea332324a29e7287cacff29)))))
(br 132
(br 108 (k 8 19 0x1112225196721e56cbca352956c725e88a470345c49d4a88b44a5a3a94a2212aaed0cc58b9435255329255c6d8e2acaf14aad688a1c74a198b1b45d2f81cf494a8a33646294cf2b4ab305a218b234f6064755b4a457b162f3712764a3a57942252ad5198e27c956298218a952529f53864a9caf3d9021369394e4fab48eb14a31274fabcc14c8a19372f55450b344da8650e4e9528d5624eaf26c93aac7f18365e6e65d8750d7f2ba4ea361855a9d171424e9224f98627d5e4198351b144a4f20bc9e51a6c4f54eadc9d4a67cac304ad30ccf8e8c1314a32bc8bb0ccf8294545c5194b9ba3a82c0c97cad9319) (br 103 (k 8 19 0x344a28af62c65371162bcad688c51fd7a24c56c0d5258c8eaaa878bd4fec62190661d2c3da92a0cec8ba370335cf4689173453f5253b54d039e8a5c5c9ec9e5652e6e4ad37c192d4dc5dd535eaca64a233dba9652c622d874b54c9eced03b3a3259485315492ab3d466b279093a32af6898a29c8b1fd195e9191fe068723293a2e4c5374655d2629bd249bc5e4622e93cf5198d9170a798a4b2381c1452e4e9bace9193da994b4ec379f9535988ca969e9572726e3759ca795822a3abd438a714e43c8c2bcae06a3) (br 98 (br 100 (k 8 14 0x60d6525e489464e8f2a709238946a51292649d2465614643a1491579422bc9d2454a13a369232b53a7c28cd6b794ead9231323794a48a8c83958b8abe4ca772ba9aa45394629448a7c27cfea728ea64670abd95143d114b529466e21054f1dc65b381f852988aa52a8c910aa98a7e5646492843311044f94691aeaf492a6ea19ab2a4a12f4fe414bd122b4a8b5153897ab33f50d1923337cb897a0b2546488cdf1a09f538ae1e5af2b24a38a23372a248c670649488cdc48c66f24bd434ad19b7879494a1c16b70314330cd60f281abc81aa43c90abdad89dcf6de1e65317) (br 97 (k 7 14 0x95a8a3692f22e6b47522af14aaca52791554ad5ea12644c850a4e57141445654a4a2378f23a9fe564749ea3a9595c416a2889234c9fd6581a8c4a8ea2a90a988d23694a13d35a7c4453e41a5499488f249c7716d291e43ba4e9151847a4542bd12f22e9517a529e522b3) (br 94 (k 7 13 0x8527cd71521e90a990d23e8821047d252850f5333112b98894ae26bcc532264827916127b055c49ea6eb8c7532610c2890a72467f6bafe87863a1c839593e24c412252b5492b43d46a10da39946184a34c9131114626e6b88752942931fc124733b8feb321e95a8e5e28b194c5755951110e51c949ba9687cf53e13e4c942599ac79254873489387a6b13e4792643932549fe3a91) (k 8 16 0x1fc951c475475292144155e890af82a52a11061ac694f5174a63a284210d23e9c4c14a60aa924a518758ea4438a82224c28889b9519e9c426d126118f11c18c713e4d96641a1ea9ad84f98e4da26de2cb514a44a6569e9c5313c8c750888a3a951667928d2223c7b27c0e68ec44354aa454ea515e518610e6a11c4792454a2a6a1a4650a7d4e8712950834ca505549465993d495414c5110a94dd468b8f243a446393ea152a4c4c53a2d86b414714c552429225087d2454640d29608a3146915993d4b4418ea48d045751787c1460c935494648a6f1d11d63a2e54ca54a99)))) (br 83 (k 7 15 0x48c9d937250c74fca359e4b43246a1a7f3714648cb328cfe549372b1a2265666389d33431d2a4893ad1224a1558a30d2265118e937af9fc1e4fe550b3689121fc9f50947271a244c642150598942a95e850d374ed1b31b445313b689cc2839317c43a1ac654cac39cfc54866a18a75328d9211e50d8cb30c755843b4448a1e952f4c743049916c727485145a23c91264a6d4b3d) (k 8 17 0x284a90a9a08c20ea569af41184714c60a1b485116aaa2a642b4ab2be56244a18b84dabc8baada21b47f18d0f54b24a0a62504e24888768a944bd0529525526a31124e20c55acd5213a8330d3649c9b10659aa49a146add0ca2946a92864e98651a6c98a6f270c7a1ad6b1ab68d8a341647972185ea24c3152938c34dd6cc205f4314348d12a910e9bb794328631e4659946a9263272b831cbda1cf537153253584e947430d1574bd9ea632726cea1ae439559bcacb3256b397ac709f23d7a559520f6ab1529f4e966d13fca452a2227aa1a46c72869ea6ed12862973d4c537549373f0a298f439ea469bc5e5293)))))
(br 130
(br 141 (k 8 14 0x54ac56931457692152ab2958f292ba9d8bd9ca52c90c71fc6947569948b166982d10c754a929a8a09533511da0a73170c58e86730e72258a7315ae41c0c508e2c76c8bd2731764858aa45c549a2ca5411526d1e411246aaca52c63a0d2a0aad0687b65a226a4d98aa8b655d4e6233d059d1c77548a95e8cd19f4510650c83a39aed99a8c527256a9c871b2d70d76cabab4a8a2ccd750e729ed1e0640c66ab483325a21069c966569aeab3158f19) (br 129 (k 8 18 0x1314e51d4d498c445595d544a35166f1913992982a2a8268a6a4d49ccbe6227331346464c4cd8e86099b2f8889bd0545475394c4a2c8e322924d56d98c5c4c5354466ea7a872f0d154c749ca8a669395166a545395166f19a3ac42653a3c9865e912465695055d5144e49949632a9589424e4a154622162a968cf413191a3ac9a8892953518ca22ae851d624c9871966891a6a4de8e8ec644f9333160b142c4898ca2248d2550539246c92aea388b8b95f195488caa4c9444da04ecc672549a3193c8d142b3c2aa6bcd462aaa419596bcf42b252cdea25469254a6b3991a822c52351d2f8e854ac29ace49ad24c58b8289513ea7b2f8883466f1718b1da18d72c6a398a1ac411a5453159230daf370c566a8b4318a6b906a1cf42a702a28b1a1ce4324c19cc745151dbc9ae62c8e32d9) (br 135 (k 8 15 0x1395155149d2f1b29ca8a445274eaa34b12f91a237312991a23632728b8c73451791d6c3066aa49a22a260cd4346a3494e5179182a4c54e6474945d7b59eb73129268a2294a4e4a66a49e2e45c9ab053998cec8baa268a6a2e62c5459e98b175254f18258b466343147b9946c9b064d517524a334696b594934468a9297a4f3bb1ab6304d136535a1cdc2ae63d45529e825eb9a7b5154d259268868aa662ba9176099a525174d6720ada4aa5174c535304a899a60b468725) (k 8 16 0x52529063ca64a1b2b0982c0cd6333b1695eccf232d90a155d3a6ccf687174bc4f64a9ba32058e7ad93063abaabad117321a7a6798a6cc5e87270496ced193a929dd4419e6ccdc929b3271472c2d94f67317a1d4c6c8bfa7ad99aa3a13e68992c295b3750e5213d28efeb1d7632989194d48c912cf2845493a8bb24a7304326a6a4a2f3d31c15f3d3062e63a6a1f46128449b0f179bb649a98f299cc8c5753545e7a58d4728ec728f178ca622622a5618ca234931c306a1c65b2b7937465439ea8f1728ead99f359cd2c286d94f56f51e2eadaa69d831d496cc6531262a1a333d91a5e48d538ea525448bcc53728e52d478baf69dc664f45))))
(br 136
(br 141
(br 140 (k 6 13 0x98ad58519f750d73168e35c989aeb130db22c59e94cd41ae61b64cf4a66b6d26252e6b6514735e064c5a25e887a9d4735d662acc563cf429d2731d474a8f2439395467a30d9b4d0cd6192b58a5f2d) (br 152 (k 6 17 0x26a8ea5a2aa9da96a9cd4c557d4d4b6dec68bacd4a0d36b6255714d4b14becad922ec394e9390ea5b3c59ca420663b64bd628a6b32a9b649d276a9e05292f294d766b3d) (k 8 18 0x64c0cb32cea99665b6a2b11124c992c50cd4bca247712b78a3cb54d3e863aadae15e4da94c94bd8ad918651e06d798a59b3ca5a7ea6ca42c49d4686ba95b23f8336569fa550331cb31b4bd6286ba55032ccc727264d7464af6a22d479274bcd7463b535162459d73478d62acb16b863a958ad92bb299acf4a8a4e4e5293666a43ca09469a1a2d91665eb1495a735108b59cd16ca53359ed6c18655d2db267866628d9192c5b38d933c9e2ea52314cf4a50e5cd5307fa5b0e55a1ec327294acd6216264d1cd91926cb1462ca65e10397a76b897a8ed441a2b16c89d2d532aea53359ed54589551f4d76ca5231cb32f58a678639b287d445eb167b4f2525997521f2f18f4ba89293158249ccf9c8c52c59a1224c962c518f3529666d455d296a8ce67b49)))
(br 129
(br 103 (k 6 11 0x14f2a262a9c53e5c775dc5458b67232628c5b3cacadace988672d2969b35129335464c595d1c98ab692a570f272aaa5aa4a629298b17) (br 108 (k 7 18 0x54c28cd487cf42e24ca9c8326c4fd4aa3629920aea36198230ca75a95f265674f5624f54d06729d2a51d545955cac18940e74594d6a2aa93f4bcacc3d3952d519ec7452d3d9a98b172b6b7b32608aea7ebaa5f6f14421d626745e6a4d44da96da2969d19d693048bcfd8b310ab30c8b90e55ac455b066a15660962619929cde58b4c52a23cab2749b28c58a7cc91624ab04ea13e40a9d8a22eb12ad6b19) (k 8 18 0x12b4e52d474959ae9b19a8ea728d25a95cd49acc463a622f66ab296b19156a8a7226a9d4c89928d862656a09d9a936995297a275424e4a52d4bd6889d44cf44d56d98a729ba324665a166b3cad39526ba11b471fc6b24b195b4a4cd67a232b529525c68d196735f132b4dc8c91a57d36b6a6b3dc184fe6a4ac654917352e5b370b5496324dada2d66b3dbc89a942b3cad311195ab024659a96cf6de4ad31464b79174de32b6a6b3db289faba9ccd49a96a9ccf6b64fd0f0c127d2d5d4cd6b94262566626cf2b14a95a5a3264b3726a3f84ca452d2761ec6cf44fd2b92949b292b19a8ac4d2a8e5389e8f4623389ec3cc72a867c6889464b2b265a5445994e99324a54e8a1524810a6a2e91a4a943aa2eb11631914e1873d4ad4a58a659a22eb11864ea656a102cd1748929244a552f0893aa2eb11628d26582c5)))
(br 149
(br 147 (k 7 12 0x175aa89f31cb32f5ab629fc28c66acc5197a59b16a2a713159eba968b3b0d7558e7229c619469522c11ca7b3acea2cf0b12adab3f87328d4e10651a62953459ed916633ab221cb4a324cb3439b04b56284a97a45b0c4a962b3679592c74b186b1335b35b05f68d4618eab1477319bb35996b2ad7f65ca36185f29d4b14e62af6a747) (br 156 (k 7 15 0x26eb39424f9aea354c29942b317a4cb0c3f94e2d535534b6d955b6b93561475294b257d513e8b3d8d5330ca9cbd593074b15f14f6339986b128eaa54e62d90bd27d465755f4d6c62f517618b159ca46b966166b16243fd4ebe4c5595b53629cd714e4ea84ae98658accc0d56a33d07761ac659946538a34c50e5449b4666e30d192ce2ecf) (br 135 (k 6 11 0x7f29cc72f412ccf5398e18aa72f53f6313d58ab64f54e2f49f6289f35cb13f87729d1767acc2d491a8853a74cd9499ea322e63a0c4593ecb8cfc18ce2b8bd2cdae59ca5dbe2ec3) (k 8 17 0xcf1cc60866ca4c13651b5f0811655930d29264b1668a329c8131db26097ac518a33d5b59a631904598ec3a2eb3dbcac962334b1a9946a72ce66ab258e5c8ce349aa3262e0db214e8bdbc8bb659e28cb99675f16f59cd7b498e555b335263190b32c4c3d589f31cbd2cd46163535cca32f4b3c9b168e4c4d7284a98bd3f9675f0cd2d5594c9b2365176497ac59ecb46c932509920a731eced95196733c9e2e8cf3c8cf43850a2c5a9869527cb3588b11ae62b65196696d10ed297ac52d565496b236589564c91675d2f67a4bc21a8e5399ea374c27cc16296267accc314e30ac5554d72cf0260e77739fd4460cab51883b98afb1519b1877618c319e315319e967a3a8caca338d232b5131314ae59cee28d4e8bb6441b1e5b4b))))
(br 169 (k 5 8 0xadb07372a2a3a634b53d4927e57c8d8b875326769ccf525) (br 173 (k 6 11 0xafa324c66b3f5755124a9bc9c98ce42ab173466e2c7199aa5e15d49cfe629ca4e53d4927e5ecc53d4e5874b) (br 177 (k 6 14 0x4fc5be7f355fc4d551b9cec4655149e6a25a9f947595294fe3335346973755497b0e4d48ccfe6eb3d3c94a3b490d98ea6e36652b7a729692f5752d59e773d16735e7e9ba4f25) (br 181 (k 4 7 0x9ba8c9eacc8ba765cd7f8c97398a6e525874b) (br 185 (br 147 (k 4 5 0x1314dc8caaa9292552e8f3b) (k 7 19 0x2324febea6a9eb4a9335555374f49ea5f5d0b2d1e6a8e8b4a32b6c5cbd3453f4bc9a9a31d585599ba921924feded90d99a9a23658d26b751b31d9fd1e6221eaeaab355b4aec644fdb2aea77311b31d9ed2c8ed449d8a3c659757e7e51c64d2d5557e2e22e9fabb3b9888bd2d519b95117f475b2a798f4b5566b2d0cd4b68eaea7b25)) (k 7 16 0x1254f426f2d4f66a68abaa893153e7e93e4ca6a7a92a6f832ba96a7293893a5b476294767aa25467ab31394b67a8c848af4c712926296a533d53c94aa3374667e8b8c757519182bd45e1e93c9898a52a7cfd2d4651728d0627b3f5544b5199fa5e87d3d495fc6892d8bcdf0629e8ca7b3552498a329398abd26e43d8a4f66aa48591acc568e3293c5d874b)))))))))
(br 146
(br 140 (br 103 (k 7 15 0x17b512a2b54b4245694e847a46a215d48a75512a817a8f59a4672244c228a9d4e4da122b32728dc8c45ca74895f0354a5a122a3a3a8f5aac4192915489168a82151aeaea2f68a910b34895562545393084fc4d48ac4da49d51aca5a6b0b18197a28f4323da2871665e8da9696a1b49126d52a3) (br 148 (k 6 13 0x256a9304b5a2b2a8eac45589d688f2449820dca32d56261b34a1a772f2b73d28acaa7ac08b130d9b1b16266a6a35e570f) (br 98 (k 6 13 0x122bd204155591e6a25c4552cb51566ba2a4bd2346da28599442d27c578f3174ec87669035a94596ac4246068b833a36915e92f28d5245ca94ea5ac915166843d23654755151d62c1) (k 8 19 0x794bccd28ca2893d75394b686344b34d53f8d8b350e5627f1d505592b2a0cdc97a3a1570351527aca834323aa0949a1d8ca0a925c4b5335419fa8a1871d506732328e9391d26ca0a8f3f1e5ae0913a97a792833f59cac688cdb8c6ea21031672b48d440d64da89a2410b5a8c7469b293956545282a285c66ea0a870349d2bacd46b6b10506c6ab8b3b9cdcc3aae9bae6b794e8ba6b3f27f4f22e12e0622f712725aa8aa7aaea8c767e5753f9ad0c8b9864fd664d503a1d6c634b5ae91d9c8c6c0ea2574cd544a32d67e5668b23147b8aca9aa831b22e9aced6215647a3423aa3a3c4d21e3a9ac23a9eada189d2a566b12b62c49f2f686a76888b94568a74891a26ba925ea9d933d)))) (k 8 16 0x2725ad44c551c21e868d854d44b55956214a3a92339505591a454716b3d242a549588d689236939e85e91a3a96351163392d45696a8767b4434531152245a38d25e9e8f4588fe4498a67956a254531ba8912c4cf2573d345475068a19e44cf481b0a68ac67217ac5282a94c50ac90a952569324a8cc42a52ba8e349ce0c64d956262b048b81ac815499ab14c466b44c9305375467e152b10b12ad52cd4f6363349fda49fd44b3aaaacad2b1d165729))
(br 148
(br 140 (k 8 19 0x2bab518ec5163652933d16960696c88d99e99b3512faea3a9e94b60d594bd4d1639561491db4689633d151a18cf95c753b5a897ad62c5594bec64bd6badaae3355991a375d2a2234cfa1c753d628a1ab6a5a769f2c2364c32c6e2ad1625a93d2c5b26099ad751e6b3f2a2116a8d0d6b588c8b02a89834366b760d64994e67d0eb2ad959334b195a762ae98b034356e7a0a691ac48716261b353d8dd14a4852eeeafd268ab6aca5267a50cb2a8b498e82f6fe64c8c316969ea5f6330cb319297c6eba23a64a8f432cc27efe64c8e2f2725e9a81277f28c8354a6e4fcd4b19874931d17346962c64dd2eb630c8325eb34c656334d92b695aaf4526aa2a933d9dc3c9f93f9a98e62e2e13e45cfcb328abd31c5899aa2cd6864d63618a6b9662ce9ea1cd6772d) (k 7 13 0x2cf2d43c61860e1597a1cfc9faf4b31439ca5ed113f52e871718e9f95568822e2f27139365a2c08d9588d1a5cfe873d068b6551a1cc45891743a5e4c4b1524d15055516755561a1ac65158a6ce4e61d2d0f9ec6c2bea0cfdb21833fc098368d1bb4855a9d37b195f0c36696297c6ea251c35cc7a1ac661c6e965253d10ab4e4555504b3d2e8b2b))
(br 140
(br 103
(br 158 (k 7 13 0x5f22e9adfcb5a3797277370a93652a3ae2c8b93f27ea5ce646ad91762e06326369da3c4e6ba5d49d17a8b2be2e2af1d3257116b399f8a3c751b8191b43d475651d9aa5b430931e52a228aa5e8bdb29032469dc5d3f5a887d74d99aa8b3104ad654d4ca829a90f515514e52d588b15489fd0d238eacc0eb4743cc9475414c8babaa9ac5) (br 172 (k 7 13 0x5d4536ea3cd451d151aed942654da8aca8eb14a8da535047966914a8a8ac4c92a89962d148e88f50e8ab29455351d629699aaa44fe8a51e068799d5d4995bd3ba8ad4a3a769589dd1c9dd966240ea32d) (br 165 (k 7 17 0x9bd74752821622890268cd54d2ab022d3355d453e6a9ba4f5d2bb65488d256d174de8a5fd3723de45dd3745e72419735fd3762e8e4b53f5463a22f2328d928f28a0be47e3c8729d5f53c93ddc4751ea7a5b574deca4e50fadaa2b7d0c4d54543eb643ca2e1c9ad5d77b79452af35a3aa3311465e94147552475454b5622bd3f5452d27592c5) (br 88 (br 193 (k 6 10 0x514c55f4585915468b655c49da9e46d0f4ff2a2088f4fe8a51d454ac41b6cd4b6a86a2cb48ba7e9b95191a571d) (k 8 19 0x504bd28adab2a3a98b7d5c4a2db4a2d9487a7e43e8a2ee916a5459ccd49aaa2b2cb46ca5691c74be979a094165d95546e21025492a62cc595244269394c4b36891f45b2ada5c4a1ce52b32e68af30f9a9354c5715965a5955148d2b8edd4baa469d9372863753c2123a64a3c969e4a196681a46d1b289da929ca5a793453fb7896d0c59c6d3b4fc59a8b2ba3f5cbe995114752d4c5a097a4e447d16ca145a1ce49ccac3c9a30f9a9654d65a50d234ae3bc921e9ca5aa89234ae3bbb15b5e6ea5d4714e6ca5a98a51d0f4fcb6b53399aa5a48d2b8eeb4a1a8e95aa24ae4e87848d17a1a6259b456b23e8a969234ae3b9f)) (k 6 13 0x40c48a9c8716629e06102d91a48d2a49909b548549a47b55869364a956a5ac94752a244a308d324814ab652d3588d2a251a64f21924c98a5aa550f75)))))
(br 108
(br 100 (k 7 15 0x2a245c8d5b52c91cec48d164f8ee5351d4b48ea5ac50a3919629ed167e11d91cfc9e92a6320f1e20c952c418b2350d3b9fa5aa3c2aa414329e7e93a8d537b25a3154d5b52d9fdc428c8356d5218aa2cfe475d0d73153149d4635d43a59624765f2b30643891277315067a4c56d5052d283454747558c5c53986558a929cab60d2a4386ba6fab29d975bd6551c6b8d662e0d4632aa2cfd1d1356303) (br 88 (br 154 (k 8 19 0x9cd6d3b46c40cf2cb9a29f9979ca369789fb2eb68be551d4953593f1e4d1094b50884f8d279344461d4ab61d3b45d471a835c0d3b1ccc3239712768dcf51f7909165545a5a068d9174fd4746d1f9d1954888234ba2595478ea8a56d6f51d9a2b717a590f46c56cfc68c767a97d0c22ea91dc9f4f51e45d4b4bc5e51dd8ae38351d3d9f91d11a47e853d26b5c29c8deaeea517425c52bad9034ad1b45cd14fedea3a5e4ed032873f46e7b31) (k 7 12 0x2624e6a37515f2e88b4512b2a4954889cdd52f9886ba636b3448fa2d942d5a2a4a829fcf459692596069fdf52d03ab34910eb31ba92a43d39614b59e881cc51b5b6ca654b54c4cd5d56596dc49590345d494aeca22e6b0dc9fa28498dd6b1d)) (br 97 (k 5 10 0x91274c5304b51569794681091335275192a629824d55e8d1035189f559026096b1d) (k 8 18 0x18268d34584d13069a95066d35565498218268d36ea852a249e833d3125e6834504ea9d2251982c516d51696c1a7a9794649d943c99a4a9824898a15a23d314aa5e3512d562acc521d46106ad12a51aacc54996a0cd45d032a5565795a62a45a118a56d847113f6755647b445795643e5ec146cd42548712d5627d46978ab25428b14c12a4a34685f35c5598a6096a9521c55a8c9fa4f2fa0a049a90a20d8a26aa2a44c11223fa8aa92d48522556174515353467a5aaac4fb352f348a3947034acde4ad4b2466b4bcf62a24498acd2d52f28cea314c1182629532f2d4a340851b1d1718f2309f569825ac0d0e2a4a2aca62b1cd127e87cd51727e549a29ac8c62d565698262c0d2b46819d533f45cc74b45698a539829f18e4fd8c4fc8d271d))))
(br 98
(br 100 (k 7 18 0x518cb4d26458ab29ed14a2e048ea7a491595f68a1a8baa6a3a5518417a24d1565b086a2ea7a6d13da2dd42445120552578a3144815ea1424503ba89fa471a98823465108754ca4531ae95d9e89fa078d8e961615655d53d1e859a28cea656124849ca3a6aea912a8b8a5681aa4c22f49b0915193647902a9206af42d444fd5e54848a8c9581a2e9d0a4a0651a88c2409632d) (br 96 (k 6 11 0x8127e28b655644fae90343d454fe6a4d65ab125e66a2e5890e50c87a39271d19a2cd03255622069f5793a8d206a39664b55d5048196747588b32c5414d6f22c6de4d54d43eb699) (k 8 18 0x1a4208979ae3cd455d288d24bca348af49797a3ca048ba061e491599360beb34bccd4e87f17c7751835aa46927487282cd2069130c274a29895248a8c48a5ab34f89888234aa4495148125a790d6439468d8f2915ea64ae96a969414b46696b1da896528a96acaa8e1ca2aa24ce84a2a1ea8945b293c8d8f269b0819a8dcd57db4a3a51eba5a9354765a99e28a883e2a4b59fa36968f251535b7a64aea6aa2a1f5bd89455f51d4d4a8cb73a5155d4b43ca5a99c493f46c792b2a2d452dba84c6bb51334b54753515d40ea258d2b43e8a4d559505516696b750a0cf53551d1d6696bc526a4c97150559476a2a28aa308da45c991b47b548f25d56bb128abea3a9a9654d6eb9d1a9354745d5534517554d449aaa27928aa89518eb34bab1)))
(br 88
(br 168 (k 7 15 0x2442bacd24495b895da093f40d7b43eb207951d76db750914feba5656d4ae14206953452bbab4b1d4b4959a260860a4460d66ba9692d574bd4acd14ad941aea3d05594767e5e9652871da488eab33f65c4d95865184cd68895d6493a5a60a571d2ad145051d9fa76475a25bd314ee56b5) (br 173 (k 5 9 0x1652d4a1a3650e733515721d1e98d144d5652a6ba2a531a2945669315a844d96733d) (br 178 (k 6 11 0x1a2b5d14c2ab35d10398a8a8eab32d4e4b9b46c5a574b2868da572f16a4881a8d254d7481ad4a4d152dba8611e52d5688bd154937ab6a3b71344b8a068dcc6733d) (br 183 (k 6 14 0xb5276bbb2a2cccad0d313c9a29fcd54511b9ab0a549755a8aba9668a369fcd4652d59a334a92d585b495996a8a0ea5edc57d516733d) (br 188 (k 6 11 0x33468a7f3b5ced2aea5b3512d4fe069da374510f68dbd626069fa76b512d6552a2b30345d5da29754e5894ed6a3628d8a987d74ccad45494b4fd9a5ada66b3d) (br 193 (k 6 9 0x16646d2da193f6bcd45751bc5a86b527e6892b59d14336e28ea5a316a1ce52d4a89fa5a9dd0c8ea76d7a291d68d3b50d6a46c46d3f6696aaeb5c4fd9aaeace6b3d) (k 8 18 0x49a545a55d46d273510f47539499aeb55146b94598a861095a50e72a709cc0eba6555949e5a4ae3a27234a7a97d0cd74c496ae6b1a768da9646e7a8f3453f9a8a1a7ec5d749fcb52a46d2b3453fa2d1cae9a227296d0d1b58d2b52d2f27e54aaebaa1e8dcf66a2af5d43d1d17548aae87cf52d4a91b40d4335ca70331ed0f81a2e40e7e95d1d6bab11d969a29a86552fa19a29ecd6d24f4d14a9032373545eea29e959a347a2e84caa729692b5b51d5a8abd0d7346d634ad2f9a92ba298b5ac9c9596552a9691d5a93f45e8a5753f9ad0c97a831b24e50e8a50e73239ee5c9695d4b56a6749fb5d31a29174e52d25a9516b8eab34512a54aba9f97a34541ba959d1a76c49899cad67b8d)))))))
(br 83 (k 8 19 0x9ecd4811392077555c74514938ea6ac127a42aa44aa8a5051d214251146525a54966955167a1533d9a8ab2866b8c33dc189512a9f13eba9d6f29911a0c3415584fcd55929a8d5067b6f0b52684ab04ea448b51452d2a4899eaf428c8f4c68a3aa5e344bd5267ac912b9797368d2ba5868912bd292c99ed942a51a40cb324d325e9924d5414c45a91254af4c99ed6c2653e5ea8264a5a8e94b566caa2881d3541474bd3248ed167a2f56b51) (k 6 14 0x28a8d08aa4828cea32dd551a0ab250c8f35c2acc381a6f5d46d0f237699a96aa2a644d5454caa49ca8a5167ea492d5162ec9))))))
(br 158 (br 100 (k 6 14 0x2acbd15ea7134a1a465194ea909554891504ca6b1fc8912328d52b11522a4fe449840b154a567245d49a29b4526a22c68ac5149a8a8a85062cc45167f512c541549512c541a48dad9) (br 104 (k 7 12 0x58ab2a4b3457962a4d444c9620e49948ce42a291a553529562a904c536b11fe7228691ac552b511e2a46d2a2a0ad49958951aa8d6890ab8d91a9a93654844ad5629314a9aaeaaa848a542552375596722cf395268a4e47555541368b10ba4aaa4690b147aaaa0a256acf08d5545552551a2aca23c418d2a0d0d5513731529414c4c4d44a8dd66a1a4b10b1479c4a52256ad9) (k 8 14 0x2946d11b54af2b4ad429552ac96b510a9528bd5ace458a8a0a351505311514c67e54541a4a56ab11e98a8259d4935b3c9aa8a4fd2b5a867ce47b52ac5522a2a4cac95cd44d6a224e62a4cfca8a93454e4a1c3d3e11b98a72a0d0d6b54c50e72a0d2c8da632b8b848ce4615719cac59118a58d24a5967b1aaf410a5a19575a4abdd66a62cc43155255cd79a8b1a4d46060d64c98b594e48dad2a5aae93d0451535554c5295235115749e829c9844c98a52cc58ed9))) (br 155 (k 7 17 0x5898228ee21714fe15979ca633fa192d302b8d2e6a2b3395143091b3f49d4b4bda243d4b8b9274fc9fa4e97de6a652553162c199a68cfcacc9e4695b6451a920dd2368aa68b8d91b25aa72d110f4b68731b2b3c13e2dac5635ec6b334a319b499c93596a962f6669466c99f3964d4ba9a5747) (br 152 (k 8 17 0x15225a5aa6457d4ea9155609354cd253929e5aa56570a92049f4dac29ca4c6b58d444a94a20687a7e35d4430e8daa4fe850a4aa4fe53cb58ac934421ea296a722fa2fa93514e52d2d4ad5894b5d5592c4874e4b568b3c46eeab49439ca5a2929ad3c2c553730a35399f2b0aa5296ad1a892d26a68d47422a56d0b5549a2a4d441f491595175488ab8b171ad905aac6a2545925452d2d58a53d5f5ad5754c5cc67d3c4399e9bb38d74367d236455920649986a9a46a1cbc91a5aa36cde426cad9f9a24bcd15fe6a16221cb128da353a6c9aab4b9ad7611b267b44d721f4f5fe0640d3f45ea60b568ac25d6e7511568b8a387b22afce4a78639b367bacb686304b5146d916243da456549589926ccb4588ea6c99e62cfe5747) (k 7 14 0x25b470b1a8b440a72cd535168b3c2a52f2c6a2c5058d272251493d65a2608a3c48a3a4f59c09812c4c1b48b1b88b3a869197463a8e31cae2acfe6794e93a8c5786be0ca751d4a51cd71a24ca6aa7559475c535618d1c8899a4b342a4a24f91b49cd1aaac6a2d904d554d1588a92aab1649473258a315553459e0a7476341b68ecd2866b951aaac5b341))))))))))))
(br 108
(br 134
(br 103
(br 129 (k 6 12 0x98b24518a79ea8f1909caaeab20e529ac152109ed9c2f286a722cc311e8eabc3c19e8e5189ea424ac3d4f2b1514653553abe2aeaf23) (br 149 (k 7 14 0x1354b54521448d1a20cf6a99e42b2a11c4c1469354641ed0f26cc39ad65023488348d324e4591bc9b102696496330e229522e2b94e24e3724f1715c6491ea74a9274b453cfd5229d16a323a338ae4768e29d4621495619374b6a64de4721) (k 8 16 0x13f476bea718bc3dfd7345c11ca7afa2f271933b88ecd6ff571579f93f29d168bcdc262c92633513156937594aa3a102a8a346490656d943ab0d1d51923438a897720da3a3c9c9ca6b0f2ced1cb60a10c8b28ca89055c5315463a6195fbbf2e7b4326e9f90f2fe87a36be6190527a94ae282937ace244c4a1305616492d82a536522eb7a7e9b9164def77727a51b0e876b1159ba1e2528ad9cb3cf49ecfe4e55ca962d734dc6349cc5e3c9bae73f91d8c09f274fd394d529c493fb2aee618b19a4a1a8a9ba4e9aa34c3918f75b25a829594166eaf8bb3251d1559aa9a64a54298ca56a8c96cf4476be93aa3212430591d4d11)))
(br 100
(br 145 (k 8 17 0x27ac6c84a28a14a96b61121248a4d853d56cbeb89428785665b614a4a2a3b212c2ada6f09cb9094a766988427525f28aa68beabe4c52d4e619770fd2b144593e146459dc5fab845d5cabcb88e3394b4398356e2e4fd6f326a5ddd4e4a5154fe6f432629594682a6e4a53d9f89528d2f8492f4f62a41461a54b510e8d90c64438f61529f2d42fa8cab3f8a5ddd5325263da34fcbe879438b13d5e696d193f7f4dd4e1429f45d53ad854eb7614dc8bc653d5dc9c121348fa951ad4e4190e6188d30c5121d4612a8293a28aa4a32bc43ab516584351b451204914c4ea1ecc150852ecac4a3a11a9cc32ae1f5f) (br 138 (k 4 7 0x5b487a7ec54645696a4a9424888ba558343) (br 96 (k 6 11 0x12757c51e4eafd4c5a92ac32aa3c8aa98d0e5a92f49d174aa0b43147444938bb71535435952a534ab14d93abf5312ac39095350e5f2b13a8c88b2851a274992356a57c43c65434aa0b03) (br 61 (k 6 11 0x12b49cbd91616a45b5c77a5b0c49c7735c6761d6c2b9ae539cc9792b4e52f2be61cfd5ba5d8c93a7a2bf3161569536569fd4c255214155219d8620aa720c8730d6a2555703) (br 152 (k 7 12 0xc30ea3e93a5aaa45910f539867722c27c4fe54c34a8a1a0695b2b0a25ea6d0d4b40d8a10e312072112a4110e2c9c56a6d1654bd536155a297731cd5b15f5369753146c313e4e8da5095a4b553430f303628fa10e7718b032a56a51) (k 8 19 0x378ee45956a308c330d65da0cc356c3594f432528cc0ca993781a8684895d8c4f4d6c354c8cc0c9eadf439f830e7f2b27f43e584a8f284caf7a4e50350d3f5bf5e58c5327ec328f4354d0309d4fd2a27caf4254d374245dac6a99873f50d03c991d4b5214af0a1433f30c9fd0c9fd4d03bb896b14b5416d2127a5b0d6314c7354c9ba329fd0d03ad9b4465279592b1115867f6316a55b0c733684acdac358c531ceb625e4acfe061033f5c6864310362a56aa8ea3e95a5a8489425db15551d5051f4ad2d4da51))))))
(br 97
(br 145 (k 7 15 0x13e3d95627d0632b5c27a9f45eff271dc2353e378ee2f8f61ae9f1bd5615c5f1dd1797095a9b03425159b8cec38836b99793828ebed743d27d59fcb1a06bb8b1cdccec385fd1a1b905338579826b509063ba7d53939714ae2e2adaf5b0de2b8be3391d5549127cc128cee26529bba2e4850f28cc16ba4c4550f4fe2f6f) (k 8 17 0x50c22e9681b5c28cd75a91a772e6a1ab7170954856a60d9751d562654227a4d8eeb0d2c93dad6354c93a7ea5a13430fe2ba8f2ba689baca8d4d44a99b112d505ad9b44fe2e2ba4e3b9ae51d6fbf94728f4d9592745cd711166a421652ab52229aa5319416b627f4b4b6a613ab543d2f4fca3a7eab819ec8ca5a9794620d2d2bca36294208681a8c4cc856a10650a65114acc42963b9ad1a5a8888d727ad6421aeb51ae8d265114a84aad4652ac4fa855b15f530ab9ba5f0382b045366e5567e9788d2655919b29a189bab343adaa715))
(br 76
(br 85 (k 8 18 0x852d4959886d9f931284d18a88d274b560896cc5153044645531304e74326251e86454fec1a0c27f1d1a5793691d98a2a60a4ca31432865f9f8219a253cfcf60e649b45828ad8c1eec6c190f4158966c60a2b7722a8d18f2fa192f3993f45d275b173a69829fa6260d474b68628e63ac67b419472b0ad3464e5484aa2a828dacd2bc4e96a4a90a69c4827d062f8fe2b64eafe248a0d14fa56419af893d86b29c7f1465f2bcd72451a43cd712a9f0844f914689ec3c92a8d13e3ddc434485a58859e96a344a966ca4aaa1e6bc16ee56cc728649a9d3735d0597890a633d0c79e9a295d463b2306692a82d1c4f8bfab23b2e22b373f8ad35882d1c8a9fd8e19a911369f2b54f03) (k 6 13 0x90b148528a2a36983230d11b6463d82090a631a48d1bd2340d830509515a791be460f2ad314c12a6860f246ab4c181c3c368f660a06a10f635848435668fa43c8c45c555a5094683))
(br 73 (k 8 16 0x36a2a60a424a9468d41498a2a3d982a11e434936669151b55a8314241d4c1b4c1254a346a0a418f343122549a24752160d755cd090a735e6e51cc735ee73f20aa3d0cda284d12348291a850b2b511aad60852d5a2a56b1d10a5aca5119888d4a62a4bc337675cd3793adaaf929a1cfc4696a56b0494c56c652d55212909119f9b44695ac14c515ad9656b45d153292054d253892aa6b983050a79f9ae2f8fe63a2e8d27e63a6f2f08729e7e63c7646ab) (br 70 (k 8 18 0x1728118a61172d11275ca0a5194e62976568949d4a1688772b4d187a5a909449189541542534a9b08b947642889b43445a318ea8b83a98a6b0bd6f29c95aeca2285614851d22ea9c44db3f25a87905484672ff6f45d2d91ab69590548ea621ea2a72555cd3fa18a59ac794bc9521d0581b049692f4f4a340e329ca4218a9148491a85554b6b248e531518335a86538a5947198187928c8395860cd6a38fe8325e90c0c484a129d2b2b21e1aca79fd0cda50d7327f634ac531ceb610f45cd6831cc958a99786729e7f033d9371974fa2e27dae9b9ab40d1733885439ac338bc35a5e908913c8a18292a43a9c50ac23295a8ea1e959fc286fe8b89f4ae1ea2a435b918155178290e97ae69fd0d5b4ac530d643c8c7320a3c8ce4386735c0d8258450cd4c14844f98f2956cb1aaa6bc8e2aab) (br 67 (k 6 13 0x111304918d6444da3da0d0504ab060a40a849fb0627ec698a2a3d89f60c28d0d17358a7398a65188aa637329d67297432972f4160622e819ac828a681a9c4fa06519fe46ab) (br 64 (k 7 15 0x91a5ac5549164e9460ef2357a0c7928448d0650cfc3ca06419ec3c93ac109b1cd825194235c48d038c8a66b1e448d038c9431ed034dc14a34e88f28d6a106a19464de073f2c2584a9948d7c1ab63fc8d9a20c7340cc1ab653c8d2aab) (br 61 (k 7 15 0x91aa6819e4274ea3586692a75207114757257a0c82a84938fe6394e95a2a01f10c8eaba2e5cdae63d2c338bc1964e6ba1e8b9ad06399970cd3a90acb96b291fca712a538ff050d653c764613f4bc270de964fe3287a0b471ac87a7e35a466722282a928ea9e06ab) (br 58 (k 7 15 0xa38ca0d2f1355697679284568d6ad96aab54c9aa9a2bd0597882b44610f24c55a6692262942829453e028a8ccd41868922cd1ad564c461244f2829429f94883414c190a3f922ab8ec8c508209e4952853e28427cd6ab4888340c4fa5e66aacb5888b58e9113460a6d1465a88323d9a88a0a1473f4c45c8fe9126c8f8ea5e5f0a34f8a14a84fb4471254916696b15) (k 7 19 0x830c498335194854e8488ff351955aab05145c6d18a8aca50f2550629caf2e49d304f21225f1b448c543c885305154bc60c746d4894e518794dab4a90653f982368e64c4c1428f29d13a418f2b52555669117369825149aa8a34a744e982650cd34a55565ac444e94291819a9ea84713692a6293b231a4354f8a22f826c5d1cd0a4eaad8305)))))))))))
(br 149
(br 132 (k 7 14 0x1592c5210cfa0ab33d14a9ade418f0f1414aa0656a854a94a220c387942a54c90f46496a853e1ec1b52a56e2f3d12a8bcb592c514a9188caab2318abca2268aaaa59a8284abc2a945954b692253f9eb3429c6691e7f33d56334c58c93d27aa5315931d) (br 142 (k 7 13 0x13d3155233481234b168ad44bc752c5a2988d1554b14693a66aac989214bd8ac927e9199e444c910aaaad5620a74dd6b3f5152dba8ab20c40962b5214445622ea3696286b11177552d5a30d8a51e5e2c49f296939626d13e4696a8948d9b19) (k 8 16 0x33cc109528d1eb91275352a38cc467a62d115919eb95852a5493f9e893a54a998cb49e82251a4ca6261cf52f879512bea8cfc399870f648c927c6496b5320cc311a5aa8c4f0c92354a28d86b48a530e7e60e0c98ada4696b4b11b592629fcf65ac50c31722c87b165a2aba6a5ab492d9f93543cbc8ca6bcf456ca787b154acd0cf4ab066189d235625184a98298b253514639ac4324c34a8a8a228d5193158ad65a978aa95ba088199d17d6a5f4d0a1a6a46c34b43469a919873516f5fd3735e469f98729141674d7a6a5a61c449aa5ab16689691aa0a229528ca6a5a9a87b948c388b349fcbcc962c649e9520a3264c346cb45353f96b249e93260ad58a688b54dd0f4b59a192b52c40e68d30e8ac50a930e9a96962b8b363321)))
(br 140
(br 103
(k 8 16 0x1172a4ea41a1e5dd2c54a8c2c61e5ddd4a6c8446cf43267a328695b5093687b324ba2daa2a545d3a8a28d3391451a6727515e8324f551168daed1a324a3aab4514750e063262e5511e694253b0511aad13b9fabaa493b9091615b4b8bcb4ba92358a7a2d4a34f60640d4982850c8d03908b153529415a2064a858b55646a18a728e068da551715082d0e2ea4a6a50c6b21c2b487a1ac50568850ca34699241a751655441cd46d1d421ca3a1b16aa95a8d146588a343ad49496b05819054fd494d48b40e471d)
(br 100
(k 7 13 0x4752d091cf52d628adc6d3b8a83da5f3d18aa2a772d5485a93a62b0a91aa45395a5ad0c8b8ecfc848cbd353d574ada292f4ed1b968a298b4d5b60a28c8b1b455517238ac844f6464f53b48662ae94ba684e8daa6a7b232da893060a1834b968a1cfc6d305318ec5c51a4208d11495baa8cb52525aac49bc862a28c872c458ad498b163a13aa6cdd1d50c4eada8eca60b03)
(br 97
(k 8 19 0x2e7474de2e9ad3435d27d58d74df0635e8f3f16a82b045aa433122e3564592a66a2b3f4d46bc85173585895305162cd454b515282c75261af213fc8c12a8ab066b51e7e2c50590dac27c65d3f3f9189fc8d052473554d8c9fa4245c9f22f232259a45d6a5251782a2b5b04e60b172051d448be9890560a2a4a4815c4669565ac74b12535b9f89896260c54a910f54a8e459025f9ad0c9fa0a51d9761cd79aa431b0f6609294458a21e909ed3748c89668a69829198a8d2acb58e8ab8feadc8d4b53c91a9a6b9833746e0a4f4cd18a510d63b162669726299e2b03)
(br 88 (br 130 (k 6 11 0x16340c5753d272aaa768a18f3910a9f25236b5d9a334952761240e3a13ecdb0c8c1d43aa7d3966aba1b5392d67a18746dae9c976c72551b1512140d5d5b51a4ea3ac1) (k 8 18 0x5246d252c14c49fa2e4fc40e626d126819eca2a632312ac19aad40da57aae7aae85945d4d4753689b28c9124c56c5a92ab1936b6623a893b6a8a84a841b457c993f22c36c0cea7956a5a15ca0d24508af35484a0a551a1b53d2352d5ac544d696a18286b69326a9ea4287c0cf60d71af039a881ac335a1cfca18e7553698523456a7242539a19af352d457d5b4ed3d4a4b59ad542b653459183c91f354a5715249fa86949299ab1c49929a189391b44a3a8a1e48f50e6a2b561236530327681c862acd09189124d5b3515b452463d994388ca4d95a7515a855584ed0c4595281c8c9aacaaaa226d1ec31d5ac1469030db430854d503558eb2366849cfd173447b40d233056b1d)) (br 73 (k 7 18 0xc12129ca462f982449af0522e98cb40d158521244a1a6a6a8d13545d1e6bc4505368d11d465215552887114b9f89e31a46d1485172fb34ad20a46a420a4a42cd338fe2ca34913048911a952158f1513f305316893122552305052258e31ec631e471d2968d856976c54552128c62a549d3351a2ee0a08982a52cd2b4951d481508cd274f218a3ab35214144dab5069f) (br 70 (br 79 (k 8 19 0x3494434521aa89a8eab92bca2cd105484a2c52b4409a2a4a6a818cdc28ce415531d172514b94b58a254756685354962aab51184712063a8892140e0a89040d17508c2488a9b0a42cda6aca31555888b925487484910c1cfd5b819069da861d4a94f646cd9a93a9683159a666db4d5a42859b23829118e9b4c393a2752f489212754d5156d8295a28f8545d054be3a4765ac11ae538b93150526a48a42cd2884154256aaa62c0d3b252aa869246f32333891284c15949ad052918305a1a5b15) (k 7 15 0x591c4da20d033da46609af351ae50d0348e7a5a8c745d0e31e5e51c748e863ce417d424ed551d35e4640cf648512ad91d60c1446d8e285526889fd0c531ccc1ade4fe8e318fe8326a9ba43031114767e3c95f693689fa0c531cd17ad8254d1b198c7327f033d8bfa2ea150c40e8282a5355474d791b34345178e92a2565aad0ce53891504a4a84c118305638a6a82cd2e4b5368c71b642484712852b15)) (br 67 (k 6 13 0x102a115e3d8af2b4d62ba0c1ac7f29c50c153a96a2a222912149d2859a22e4c4893051781a471d2067556903485175a90520644a63114a8449429d4b4b525502ab) (br 64 (k 6 10 0x30441b1420d8ab69b49d4b441c74609231ecc12253a2756a414894aa5a29691a06829469d2d63aab) (k 8 18 0x17d4510b15274b53141b454c8d060918ff3d23e6aa29748510b2f2468198e54a8c3686b9a646cd1a2b555c7420d393348a4e49d224d2978898e9ae0a92bc89668af2ea844488950b14952744d95e4a93ac14fc140da4a9128362a5a8e85492a83669054b51d095414dacd0ca66945571109d1fd9a828cd4bd056891d8b83f91f3711f1719a678192d4c428e6b152252a10656a5e51cd4aa8919aa8a36912cd4b40ceb951c774a90a948ad5185692ab09233566c5441a0651a5e40d9a4ec446297666841c8c8951a5f1d13a509528185d474cd68c153e750a75589fb147545d29475052bc4459a8ea0aab1ae63e4d0619a5a98a750d72bd3f051565ac76463989d2a4791bca14144d62225291b34ea246cd2d63a8a91782aae0635cc52d427e0aa0a53231ce767b)))))))))
(k 8 19 0x1532a681c7497a42be8b3a7a9aab527a0897a7b4346c29682b6c0d5628eb8d04a14a9415a90349eaa0992c4f25a983431434d8feb6c0e1f1525288c252319a6284e54352a76ad983174bc8bc8c28cc557c8391a1f03247292b6574cd9192d60c860a415238e9294d45691717121b698a14ea52c429c7f509069f9a8a52c6870325290cec0aa849829f9a89ecd67e234c90834f94b3530e0645e87238a95224ca31625594717485531294858a4851527cb19e9730388864b1421d2981a7643cab294952d6864a51d628ab4ecb52770f9ac540e3355aabe62c4662d7))))
(br 130
(br 102
(br 134 (k 7 14 0xa32330354c49e3343093b0511264d12a943444c624cad549113a8930c193a5b4340c60953233f92340e3329060932ad10360c66529d0a9908ad926a92ce228c87f14aa1274548ad9493a8121c931e58215aa54c91128586c5) (br 146 (k 8 17 0x8bc650914a609354e52d918a9465631fe068da7c8ca826092368c743f91a4e52146e32d70b190aeaaeac6ab8a39ca5a3268ca4eb368d8358e36a99395455926a8ba4f1921ed1a188dc65114ed1c832869787f0c633a2455a9caeaae2b512142d4a7cd72b54a60cdc55cb59b98ba4c8cb4cbe062b2aaa9f35576762d491b1e3626b1b14f9ac8e1e29f35246c79cca443d1d5495a539465087d1828928691a041135b306069da861fc7b2252920646a10f684a462a51259a0d3e31d0e11224a2234a52c116690ac51a4252906f1828d4f9af3b13e41c6d23499212aa8e8a11e50f20eb7092122a4c1284ad81ca494a771152929143092372144586c5) (br 104 (k 6 10 0x14340d29246bd0ad24ea2a428da7d1d5989f675891c51d2b646b10a116293568ad4c906284c11d4b10c690a4641a653e20d7b15) (br 140 (br 138 (k 8 16 0xa0a52ada468dac451a846183f95ea111e3cac53e11a9f608ee27d17352aa143391a93244882246b122499388588d4585424e9366abd2361163896b23424bd9adc448e6a4d6764cb1ca09626095b5b54f283575c549515512c2a1983475366e17b432c24c93756ac49bd1cc1949431574753e3652428b0a4ccdc2b5623c8e24ccd4c191c0c4bd495169e27cb39b89ca3c6360676b58a898323ad8b8cdd475060721) (k 8 17 0x50af4c113e99166369a1475824caaca1a0651d3b46c46c8d49987214d503608c340cf6149a3a2eb7a7739515274842b66f0328ebbadf1b598b5166a2a374931ca1ae69bc5d2140e46121aaafe5d541b8a7c55e9339126b196649e865ae0747adac42a4c12b49d29281a24448f647a8450a0d3e27cc74385995ec12c51a56d27046a7eb69dc844fc6d2623681d6d41207434eede0a34f98e59c854313f1b17f5366e8da8703a384488d60a7d474c9174d52146c9bc0d86c5166a491260844cdc5f50ca1a8e5ed5b58d5d9bacc2ad624cda430cbd5bd354dd42288ad588992b55323147abad2c181891af64f29)) (k 6 9 0x454b091aa1a6aa7ca4b0a9e456429ca222071584d2445493264fead12122aa8c249094729147114f902c5)))))
(br 104
(br 134 (k 7 15 0x25f0350c57454a3a8cd4487b06864c53548d63a2951a99314de4224a8cd0d2381b3c67a1eae8cfa88f21fd5352d035acf42a66eaba5e4f64648e962d45a982a8b3e87291474752167a7a4c5231834394a4c58c6d9392124e872fe9097caf9182fc8c9b1ce1ebb) (br 146 (k 8 17 0x50cb523233d3d2ce63ca6d22c7031b55c9e91b21e91da653030cf4f6d3270b516b298daae4464e81d742a67a94a629a85249b67962a9a193d5348d12b1d143679625da5245e829a8cf4754da38cfc7ad6361073d51c43d9e58842b3d3d2c56b43938a72c6075128628e9ad4569464bb2d2aeca6362b6a3d0cbb4ee4e21e94a62cf81b048e91d3250f9e82a52658ab421c5f3fa6abd9483faf663ced235d92340d9f0915151e821625e8b1a3aecc99da0721) (br 155 (k 8 17 0xa393e47a4ca395eb358c534ad8aa134311545e8aa8aae5a957514b56164e2ce432316350e1290d2c3256303176a38cf242a2d1c525655854555d27a1943a987f81c548796a50d038aca55a29654646b2aec9324287a234733c4296b29166556a643d47a1a07151565a99267ef451e8a84a43ad28e949278a8b133d29beab4fa2875340c93a6a50d4b40cfe33e32690c6238b48ca4e918dc4552933c933190450c9340cfe5d96a4b0851862a949625d92367954a399e9493550d0349e2a7d09333cc62aa957a51e9a1578a952a5d0d2148e3b31) (br 158 (k 7 13 0xcf0f52cb52bc9aa075115191951a1c9c919438baa681d144a686a5aa681c2451d1d1170fa194356e6ab895750ea628aabd0d5181c54b8a362d54355d4bae91757549a8951818b540c57c5d49a296d18f23655454c5355253b50d038a9175255d40e1319) (br 161 (k 7 17 0x147151514c16796294c9c60c0d0915551d7a36a9a40d2756c542a3270b1a8c3d1d6795143ca749e8e47527948c943c2c263732439fcf25a853a6ca521d164658257ab57d06da388b514c1568348967f154a587992bd0b9db4bd5f68e2c4deaf57d879f4304b5a8aeb1d8a97107f2ac935fe2a157155894ead5450f5361331) (k 8 17 0x2e72724ea3a228eadf5343ca8a962c425ace8e88a522af53176a3957352db518a83face1f3b08eaa59e93893d457f5d8588fb271b42b59e58aa6b62a5275454994c8c8ea5e23acf29d292b55221e88d1c2f70f5468f1514bb3b172956c58c5d3703145526521675b9a87729d739794156d475164e53d4914d8acd4cf19f450aed6e8b272a2b8cc4a2aa2a4a6293ca64651551525358b8282cf5364e98a6a94a5e8da4d8302faeeb6b2aa249e532316363a58a6c55090ad8aa8e2f49f5d993210a78aaa2948ee639215468f49176a3c5e764a494c8c91c5e0719))))))
(br 96
(br 98 (k 8 17 0x54c7348c91c5c4f9114a49f52c0c39aa62b652c86469aa2e818849b47f2745b4fcc49884fcc50981a2f4310f51cda16a3a26c935691a13b40d2d90ad256e82a89e4a942481953295286d4244d10ead4a481889908aed6e12949bc90a528d4f9174850367c948e93545d2116981a42af11a8d8a781a869b13545d3191a86874f881ab51d67c64234485293c942a546526294a926f29466465a523a99292b5414651d2d23cc3e86474ad1194093a2a49d4651e4a871255429f2523ca328d81849c3d1d2ec599429f4c9212870f40d9f0d) (k 7 13 0x4c4a120661abaa9a2e9b1fc21f3181aba8bd0c153236797615ba1a46cf2ed118b93b30e4209c98d4da1b3e0613654c0e532511533e869189ba8e67d5c2554e6195e4dad49b939679b60619e6bc8d0330e42246cf2ee2f192daafa4e8c931584654668648d4312d24a1e5aa74919fe5211d87a4e9ca3294d0c29caba1a4703679231cd770d))
(br 94 (br 100 (k 8 14 0x10e9badb2346d3b27284a5233d0233d294266250d0c2b47d67a622ec9d52aa4a1a77270a78ee96a7b514eaba285110df315493133d0357612224cf90b1490884a42c50e2439433d4a6461525a93a84d9481a3777071a8c759e103429329ca9351104a125ea8c862a4eca289d58485a8a13035c484aa24fa5f2198c644f54e38a324c55529298d453d0ab4296b198a88128525263194e88aa9c47a74308da449311853a9f62b5c31529a1aa681896b153d4a646152bb1213c952c52754a28a87a5b4328691c0d9f0d) (k 8 17 0x13a5da24411e6a243e622370f2b51d588a52ed0f50c2487aaa8d9479dc84409424eca487aaa4267711132928b093256a85312262aae855908991e5254c52117630c874fa861208a9e6628dab456c251d58892a23515a55d2bb2746d211025466290b3a889542f95a8ea6267b0d531905092a5295b314de42949158ca224dc63cc40ca309fd423e92b231424a95a79848988c29f23d1209e95a51294f331113194c890a4a8ca8491a3688a428ca6576545151420a244cc533094eb5c545215493d4e84e8f259ac3514863252e230d)) (br 100 (br 134 (k 7 14 0x1272ba2be4296b144e54a3d95328e62b7acaadaec98ca451ab6a726243d6aae867c9e8a4f4cf29729968c533d2990c8c9ca5a13b2d5144c53b394667a4c49eadf3943d2d6792d4e6522628cad55d16f51e6294cb58b431199894a2eb31949314442b4a528cf23395f2157426eeac3ac657ad48894a509529d26291cb58a25a9ca3294a3b4348d9f03) (br 107 (k 7 15 0x51d2945491a769b9464fb1445c649dc94a8a52b695156d2991a8e14d8ab142758b5b4a54714790dec1fca35389d58d4491d7e6e1655ad5998a53152630f4751ba193135ac0cdd1b22a98aa3234a6320be16a8ccdcf652b152992c0c26d1958896aba90a12a3232b5629434eca193645cde2b17) (k 8 17 0x25a8ed45654a53954a369dd2456e772129eb2852d449b9c891a9ac59792f94c0c5453953d2522aadcbd4746c5a98a56cee4256d474e52529b3b8b88aa8e8bce4aba96a3ca60719246a689d4a4c552829ea250a955b53454652cf8188aa9a92c0e3227233d4d8cd448cd1c8ca12c54562f430a6d44b515b62c25392ba5695d2b54a2b647298195b33e4207b26a5231529919518a8c5a6c0c67c5c48d4bae95b218ccdc48e7227250aa51b4ee922ba48d4d9ca13178ccf4b7a8e516b69d8cf545292a284aaf4351c4575ac0a533714756d9e58c5e0618a4297667d3467a2aad908a8c3d2d1515a55721252aab6f16b5b628abd0cabc8d55679692d653034ec67ade5da76a3927adc5c4dd1756d8a679479dc864b31))) (br 134 (k 6 10 0x23ac309b4b4f69f0e2c4a4aa52929489b136a533cc354903234f3212a2a0854a949f90a6498a066789898181aa53e27d4226643192425aa5a2433735e0711) (k 8 16 0x1b4995249527d1d45e5a4a4798acc44a84aac6064dca32753e63c244dc898aa128dc449193e5289f8a8c311256a3ab127c50a650998c8451cf25a91d549174d52f4dc50a6b1b0d751d633b079569478da76a99093a1418da06a9274a1948989449e8ba2b662a9104295526390e6798521061485524990e79173224ad91a7635cad3cac431d264383fa7cc7255625299ea184827ca5549633754caacbd1724293a133b88c9459a42888ad47552508526a298a746104c8829da8a8298c2521444810f615f514864642521989514252137aa48aa122b6421b51aa14f9214550910956aa484c759e1ae36a233d0b44d0c784a621327942642ad1255496b1d2356319)))))))
(br 132
(br 102
(br 140 (k 8 15 0x2564f9af710d1aa8852e64b1d09f2249d4c94d27435494952255116636b45215e81d5a29d8e89a90f556768193b8dacc47559a1a36a58f33f24a8ea25633d1826190331c12a47aac79308826088350a7c8da06c34c8ab2c69c92f6ba8446d3ed13057a27c991ec9323c36b44b91353f8da7913e6baaa5b1322b4b93c9bc68a926513546d3e6b95aa158c5422a2a4f69f4d41ecc34fa846f43c794c8929e4654b551454638934fa85620a930ea2833063ac5) (br 135 (k 7 13 0x2a5270c11e4a19a9372952554a4e2cca5535112867a4f55f50eb69d222135a5c352594a4c4489f508f6499322854a0a51ed424ccf556a726e54a4e16652ab72b0a5a1a37259eac4284c152a3a3a8a53053248cb3618892e4a11e4992c491b0e56286a7a93654f46324729929aec5) (k 8 17 0x62c345458b250638c256a7cc36290f2b0d186a4b15162889024c9152a57a0a994a4c9d29c56932c5868a568852b14bd29c18f5b628fe4e94e94cd44a5652f5120c762a4f414a48929d4a4a4bd555669fcf4314a91fe7b2d9593d25253a2a25323589fd2725253aa427cc79490ec522a9395262e1d73123256bd3f88762da42c53d3f95262d7c8aa9a949035515262cb64aa1123869235564a2b4c728d2b35c31953250993d96652cf53a2b49bb44d7494509ae92849cdda33d53894cd4ad3452d04f91eb34fe573d1233f827e46599fea22cd3f9ea4e1455296c95620ea5297a2b53250d3581c34444fe93c962aab)))
(br 98
(br 134 (k 8 14 0xa2a42b0cf52910f9e86d45d59a0a8b5b12fb9ac66194636cfca2aa649d17618a751a53311061533d4a546cf12f56d6f4f5291465f988b8a5e8bcc4da21c9528d4a565418ad0cb2a529ba7e4ad294b53f4dcada2ab2d06b2515292872d4c537ba94127ea0d94a0c565e0a1a2a836556d294de432312350e82acafa15aa54c44858643c8c7b2425096414cee3f98c2894a3da7cbd948b095aa5282a9cc53f9e895a7a7158575b2d2c98a5e2cf4b15d8735e5619ea352d2f9f95719ca7a19312632925e4ac566f03) (br 149 (br 150 (k 5 11 0xcba625a4a54fd8352f0e4c53f33c87b39234fdae93d9487a42a290f48545988f6b49599f99f3d) (br 142 (k 5 8 0x45d762b8914854e40ed2a50a75e83fa8d5281b3ca8843e0d79c387b6ba6f23) (br 146 (k 6 9 0xbd5c55d485031524fa062a54b5b15f53a4e9b95d5a53d484f73f15158491ae93a5757a56c8c5392354a06cf) (br 170 (k 4 9 0xb11b44fcf521051a8aa528b3f4c67ab6a5503) (k 7 19 0x1644aa7494ab44a54a3699ebd2be87a42262a348491152908f5bd2754552921296a2cc55936890a954543eb60daaca7ed25a5215167e4849f5a4f62a4bd67cf41ee521fdb713e7b5a53f33e7b6d0874a4cfb6852a9d6735d7a2153a2d33112153a4ea51eccf9ed946753b94aca24298a9487d6d69169a0b126d1ed5928b3f0a3549655eb3e7b5d))))) (k 7 14 0x56cda96cc47b1378b97b1547454d17486633d0bd5f6b6a8aca45d3f9e9659695140d17296678f73d8e93b2f57117a9540e2b191465893b97a7a59d2f4f52a27e9895a67d4d1b27f2319e5eea223291b8ac217d152084fa8d2f59e635d5e8c327c455239ba869f94a67a8c4890a5493e4aac456e6ea1d64a8a2a5ea532f8193d5643993d319473b40e4325)))
(br 96 (k 6 10 0x2ac86a6e87a4a43e3b290928fe8caf50d50aec91a331523a4861a15a5297b254b4438a52ee5e90c365219e4ac341ce1abb0535d8a94654b67af6b6464929038caf51710397943b3c362ac9) (br 94 (k 8 14 0x15449562909153c92a7f296495629492240e2aab19e4c66a26a8bcac4c5499aced662c54b4ee4e23a890fe2aa62adac6870f1174dc97c3458a9a97cc5259a90d525434dd1d4564f231239286d25485051245061b4f2245429d1624f95a8ea4c27d42a79e91d4c492d6c9da373d5d8a127a90a0c79678a14d41b58b91a76a1cbc4d67681cf62b19063a18a9b686dafaa212f4594654a9d5b938a5a373f4c6321454e92a42cc4fe4f52d2625f2a32327a54a1aa55d886c9c7f48e52264ad28c476568691b92c9c1467f92a3b511212947d928b29882464aa340d425692340e1aa914b4f445b2aee8ec659e48c48da29e9ae62595596621fe6e96d0c26eac98d73a1dec5509eda64a9ba4627aacd0e1b270a1cfc98a375d4365e286b25353b9ec662ac9) (br 92 (k 7 15 0x43467a95151e4b109ea759e409631912a52aac45d2b9ea526789d2ec50d1b4ea628ca46d109d92a330345e2a13b3d4a425e9ea76865d6471533e1a2551d435254a4071a09a343869ae92ada4964e5054d8cc54cf5684ad7667c9c435031c59e5dd7c81a3a38a2b510a38aa5258d0d4ac9) (br 88 (k 7 13 0x4649516687a46d106d8c84ac0ca1a32136c595e9d92b451764c546790f9e923949234d5298aa3a0a728e4a9eb3c464cf9e9b467a471d12948d1d68919476068bc5592ad09b929421a23445da55521f4a91cc792ec9d28d372524a56a862872b9ea6f1d45592a5) (k 8 17 0x87943292eccf19e4fab45d99e8144455a1e4fa52166ab52d3743cbb4a4cf4ec74274795599e4eccf8ca471522a8503d912ab43cbb8ea2a952424a853c369667925918a733c95878569125526d422ac9524b238aa9467a523467a15233e0633e43254b5311c4a119e8e94ed15294d4c54512253a9448c55a689248e4aaa89b30ca952ca4464f6919272a52352aec9e8a948d4a81b3e1a1312ad4e3dc352508c9ed2386aec2a576a514b514a84954f3f28a42cc445a944352591a6252ca498a4a52a535b2429ea4ebca329495348d0386881c852928d3d5de4a495198eb3d5a15f032071935c4e9235d89b4655e42b45170fe344a140c9b255562754e49c9b579770d050482308e24bd3d689430d35c6894325a18d72869fc9523b6834531a1c352593850a630d345038cab44da4e4bc956884ed0ca19769b86a962ac9)))))))
(br 104
(br 138 (k 8 16 0x24c25e9dbd8fb0354c64a1e952068ead4b6c6c58d92988c99ba1f271c48da5f351575354559490b2632b0a8294ada3353da885ec6529545614f456e332f9a85de628ca46a69239a93145cbbc8e833d1555e932648a532682b0935594a52bb4132662554594b5b1cde532f1758cac29c87d122752d65213729cc755a2f4114155a4650ca53227d2f5957a133414a53952b3686324a8a5e49e4323a99214a4264bd32455585319784a52fa0aacbd43c7166a7b431295368643a8214153686ab4c99e649fc94a465e93790a7b19056cbd216493252a6e070d) (br 134 (br 103 (k 7 14 0x14a81d7452aab511b48795250a149a8599070f958556b2b3d0e4e50d634d6722ab274fea60ce2b94f2b819274fd0360e46790a92167a2a4bd306466b0a1ad6062d5450b3ad6833995a4e49d3f13b036493d8c951515273064687054ab33715c8ec9ca7598c9a985b22c4327f8755c536b7272d6abcde460af19e8e1bb2e2b9194394f2b55d5314ea9abeabc8e0721) (br 93 (k 6 12 0xc15152191a3497a470f284598be90a7a9792f2e90e30696166b5a98a9a5e8328a97a429947646bd15bb9ac64fd3da992948646c9) (br 148 (k 8 14 0x52ec659a06a1cbc2b6831ec811f55650b34a190350c36918c92ba1c60aa219255c0c5aa072343846a4e54c8c732ce42464632d4a966a9c81955326861964658d2350e6a3250f48e4a429ac1ac40cd75d28681cbd3a4386b21e722469d214bd13a4293e52a1ea205129606a1a46875a8ab2a428a1ea0a3232a759a750c1319065989d264852d55b1374e96aa8cc4bd2ce0619a4fa5eb3087a5a5ec1a19fc27f4b55855d2d1aa089acfe32334875a866cde7229555214b5908b52353f4864693) (br 73 (k 5 10 0x14114aa2a734b143a5a82978c9b0697d2e8e58d43afa6ea754c9895d5467ea2a4323) (br 63 (k 6 12 0x44450d5340d66bd0b35e848aae3a1e45d3a9022d4f6206ab43836ab659aad1aa72623d9829908ea9d53598b354d823da7c988a1aa7319e85aa9cf6c9) (k 8 18 0x1453242e90e66a944697a528a115d0eb514a50a145aa4f3529626d192a6063352f21e8614a5ec0d43308cd4874250d030c9444bd5a90a9a9e4514a1215325e93952b349a9767a2cd5327a2d4c98c9530348ef227ca1a0691a1d21152609745e94a5ab36de2b28cc848528a9d304a91925e9e450952cdb28a58b5594854d67a794bc91c8491a1c9aa3254b36b6a7206a589d4844ca225e9544fd9a93cd4859e9ac466064e686afa6e8788ca3a4c97a52c0e96514a1ce5111525a99b41139a1a479713f4193f4bd39a1a46475655049981c64918a2af4c98c94d4c561a5a5623b439cc9c4fed2446ea93cd67a75206b1a96a9a8621f355042ad3a5ac749aa8a11a3ca74ea3e89d6690a9914b35a624758954cbebd16a53a967b51)))))) (k 8 14 0x57c4a96a2ce8b190b58d8b543e96a99390b193a1e535532ce72b595824d4d67d2d2f2c497af4ae9533d8ccd4a0992908bb51e4e33d691673f2a4c119ea3c9c4199e59c865656c9ecaea64dc2854a5ea333d33e072504ab3d21959034bd53928cf28f2b8c9194952b485624c49395260a432b54d1b5d94740d1b4e521bc93546464a3339515219ec7426e5aa9d0f958bd28e2347b2848f22d66a714e9927a9f8c827d4f1949859a1f2b20627a92ced1b4ad67195894d4d42ce8a5ac648790f81a7649c9652cd)))
(br 138 (k 7 13 0x3fc8cc50714e57aa085595e6285156a7c9bb0cbd13e6189f1b542389224a523564c3a88ab30e83434c85787f31ca755a64559d4c30e290922bd81c64a0a5aa98c32f4999195640c5710f4cca44c8ef35157418cb04a0aa20eaad1de52242832848c95aab4c8a8c65294857ab9) (k 8 15 0xea991e5715043aa449fab68cc44a11518ca8288942b9111245355563252a1e222a93298227aa9244c11354c9526096719182ad558929a47b21c81166bd508c307722d867b0ab5494256a9450a32c11612843f9aead549828cc8c96a465082d4ee50a2e55aa5661dd4a60d0d27290a15e8ea3d8ad2f50e498a118cbd4c8bd25248a56a1918bd244a12661e24ea18e2a152824ea2aa2ada43234cc6481ab62073f56e964cc448cac256a564ac9ac64ad94af24a6caad8baa8b19a8b0556284a95aa9c5aa1e246998c8a950891a66421324e942579ec6d2ce222a52115259c44810a92b52123a61206469906326582369670f126819329190344481a658236a853e3c92b25288a844a479609424b4c190c3d4ac5))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(111, true), (126, false), (117, false), (115, false), (127, true), (131, false), (137, false), (105, false), (109, false), (133, false), (101, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1.main
