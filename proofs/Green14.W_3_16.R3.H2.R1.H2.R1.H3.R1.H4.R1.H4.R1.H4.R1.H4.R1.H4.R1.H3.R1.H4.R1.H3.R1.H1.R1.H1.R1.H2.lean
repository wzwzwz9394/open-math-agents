import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.R1.H1.R1.H2` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2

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
    (hsym : ∀ z : ℕ, 113 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 113 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 113 238 f := by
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
  have hn : ¬ Goal 113 238 f := by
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
    ClosedState 113 238 (0x40014000000000000000000000000000, 0x2a07a2800000000000000000000000000) ∧
    ClosedState 113 238 (0x200014000000000000000000000000000, 0xe07a0000000000000000000000000000) ∧
    ClosedState 113 238 (0x1100010420000000000000000000000000, 0x20504004000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 105
(br 131
(br 134
(br 135 (k 6 11 0x99a56b4a2b5123749564a988b5ac9b6193f4dcb795ca42cf5394d345468aa6a560e630d466a999574ce532314d94ab2508cf29d5b4a6932f) (br 72 (k 6 9 0x151484529565895e8929aa0a5e9a91f24d5142ee3490b23c9124e91f5893750ea242d49b8d64979178faa309) (br 149 (br 132 (k 4 5 0x286978c1286832928333) (k 7 20 0x12f45c57d045798616266e45674852fb195de88b6e45214bf8ede9335853553541d993f545414d54dd48cb284af55d1f4d73e4fd435f4596bb414d5615372a595572bca147f162a6a1b34a1d9ca8a8699a9aa0e4521c0953575372434153466942608f4a0a6a59bbca490a82a8a3e504b2a2a9a8849aa0c669427594da461a3626ca55f9462c49db3ae2b491f97a96454a549642b9)) (k 7 14 0x42d2953541484b5aa68b921456833317b47e2f4352c5095f2f0b10a4cd304391a6f2b49414d44d4f2750e449ac8c0ac6a2ccd5b544cf17f0ba494133e1228260de450983490cb28caf24d624ad64a099f092c85395ea12f2acac4ab304cf55))))
(br 104
(br 164 (k 6 11 0x14b46d21495273312199a745b959275864ad35a9a9a4d68e555474e484cad4b9784ecad4b8bc7c5f8cb8ba1e95a36a0c0453d5992a3e1cd4b576430b) (br 80 (k 7 12 0x592251f5e65f5150453ab631c3aa75693ca822c8750aba3a668f9551225533352a230a49d44616a249e653242ec32511f51cfe99a464bd4e1ccab5883aa8e391e53a45d2b48d3347cb149ce449a2f09) (k 8 15 0x1725ac5453a245ca750122a40c2c8da2e42459aa8bf25c8b1d4b73e85f2fc6f358a3afe864550b46d1e4144ce971722e82cad0942c2aeaa5c91e84c96ca930935894f2fe6643d1346d2b80844d06160faa1a4c9a42cb64cc90a4b0b404d242d0b57286aa8248e687c6cb92ad624789ca43334e899cad4e2666b28e9ad6c1a6d24ca7250cb75ccac2e656ab0b0b3b35a3a2ea0c6e2a45ca0a12a6c6c4ae7284939566832380abc2c48e09723ce4722aa79bc8922ab6934a12448909137924692a435926b690f22449339424d60e6a72bc8131cb714e85ab439a36b12c8ab2fcb73eb2c9fa5e958aaa1ea3de495da456aaa87d666a4ae9a14595cbe2a2e50b2669ad664a1d4acab4914ae42097accd50b809455352128b178495f4ac469625f8b9ac99aa28b158e97232474713a6394b4ad7317256a5cbe731f)))
(br 99
(br 135 (k 6 11 0x1592028f9835d55949d4cb733d1312b8f94e67c1433d5e6592b2fd058fc8c4549d29eca274a757a925259f2f) (br 128 (k 7 12 0x10a55936951e4c32fcb70734a97e8a90aaf10a4fe2651a16a584ae1691cf54b28d4e1fca3558952aca357a840afb39a52a2bca73c8aba591b45546204cb55e269d04ed9d094a8a4a6b3d3589aa3691cf4f2ba92347e964d46f23f2342d7e2848aa1626b5) (k 8 19 0x45d1f32d5b52d13121494f224a8244932545414971248471224c1ac89bc2e928491f4552544d0623e85a2aa1212b50992d4ab8fa2ac11e891a4a9a9068fb32b4a65591248f9a54942496132a4a12b528c8aa848f9468ab04b226caf2248d254a322aa1304a5a268333d549788f1429350e5212655a9b4b48e3e56c50d0d1314eb98a88f11e4da9456d4b2ad6a9523452d135aa64a58f657936b96789924c8d1bc2c31545d234a51f9a91f90a927522a94a3e89a464b4ece4a4923539234853d4bc2765ea113b6794891a5ec312361a5f8712f9cc5c2dd2397ace5fa43098f89ace52f25f51484b3ca62a13b551269faaf8b59c9f8a728e5ea127aa4a0a90c7e172b)))
(br 139
(br 64 (k 7 13 0x2d4a52e4428835c8b956897cac9b6189321645c7d821ac7d28596a70a79f92b8f9dc22b1f214b932d4e459bc2e48f8eec153926669fc5a93a4d8c35699a528ad5cb3c609324eafe6594252972196a7aaa0297252254993349d808b2a7b5559c6593395a971f2855a54c90b552930d2f3a8b1dbc070dd8725d06b7) (br 74 (k 8 19 0x15e35d9c7d0cd5792f430f68d850ac54933e7a4dd1b48d358088dabca132d598a92f858cb15e65d9c2b52646c9b57a9343196a19493f4d54915759e5665a9685d149599685a977d29685dbc2d57e2f8fe3b95e4bd4e3e730ea50d5a28465ce4721294e56e4989cadd62679863d8e2750718f8d6ad1135b95a5796301244d2101c7aeab72d4713c8b7305129d121224c1a48f24c8b133d0b406d20afb3a8650a3f4710aaecac6794e5f963019489926caf29612d52923b99657856a4cafa1852abc618a5b3d24cb3594905b1c50b9eb6a336028ad145295a6096a9aca4ba8f2808e244a749ab563e65) (br 151 (k 0 0 0x0) (br 54 (k 6 10 0x33cc30913593a8fabca115a95ae4c10f66589d24e5641adc4ad614a4d55893a216734a49d568834ac8fab4855c9428b) (br 49 (k 7 13 0xcd23e3355e3354e2bcb76192643cac60a265b1266190e1ad5e67c6c5790e5b88fabc3f4b9ec5c98667c2c29d5ecb0b72fccf4292b1ad261cc52ca4428cf9c8ce41a56a4ae461a763e29cbf658cb30c871fd428b) (br 44 (k 7 14 0x284b508795a26158b633c87859967307f508fa2bccf39c6c4c96a6099442ccb538fe4395c5a9626099610aa15bb5456a568d8f6b914a47c5f2fc6f33ce62c4b7214ad2d45b96aa5286520fe5399f1f1346912956838b5e43e2e7295a4c9ca8a8aa5285285495c8a7244b1294cb285aa8b) (br 39 (k 7 12 0xa79a862a124d2107b26d421ed1b4acd6af1018dac695a17490d6608fa23b2c24e5633c9785c7c4a6bab890b4ad4ba49494985a90b5c93aa730c7f15a53932bf0be61a5e3e47d9621c7f20c972b5428b) (k 8 16 0x1966b0e66ad54b950c57a84828b91cd7e4a50e668c31730556485a568723639b34ef490b94987d658a71fd424a4732e49d8f93913a94973331559eace82a8a66cac418af9595abbc6d133b89332d1f2841bcaf47e56275292e4cd99a268d9dc4f350894e9392b65224d726a84e9ab55292499966b1f485c7cef210b9498b71c49d42826457b8a934527282a429aa92b94a49d8f8b76594213a569064293250adc3e8461fccf48cd642e3e3347f50a9c359428fabcee3106b1f50b4ad262e494c8549257358f8b7658975250a4d549196a4a427d59c470fe679ac4acd6af14995a171f3b8ec9488e358fa4f45394b452744bca433ae63e2752914ad565854d72659aa94d1e922746591c57867a64511324e98489a49966b1625c9f4918c322c7f1726a93a45ade5685c7cee45))))))))
(br 144
(br 64 (k 6 9 0x2752911e4a6927727e678fe47885a3c7fb9a92931725b9093992fa58cf2dca52ad9a8a9472452f1f16ecb) (br 59 (k 6 11 0x1f46b23c4891eaf15eb99963ea3e410f284a3e479c59109734922669829ca13491564ea241aa595547d23eae4fd2ba49354f5294e52b4ce3e355968b) (br 54 (k 5 9 0xa191e8f9bca0a6661149348f2c31f50913542d298f89d499968b) (br 49 (k 6 12 0x9d1e58652e9e99a131f23e5b3168fa4c4e8f248abc538bf3ea3e84b2c17e35dcd264ad0b4d49aca63e355968b) (k 8 18 0xaf32c948e24a692c8a1244d4c2fc7f499153355e1f596273294150b8fcac2b6524e529524d2244f244cfc056d5c915f94e67d0d731223a9f46b499334ac5caa73527b0b0a5c29393356a9aca63e355968b16e16e69109a48e2318f91f2dcb630ccf2acb75792b67c7f2bc3a95b3f498932dd9617255a164e52b94c7c3a92256a4ccb458ec6696a4596e425491c5912244aea64d7162953594a2e3e212ad19c8322d9613a692c4c88e27942489579143a8ce568a71fc8f25e3e2248b112175171f4982d936475546b23c8dc7d49578ad19c8342d964f07d426a68d92b0b530e5656a72739489aa2b2926b1b4dcca2369fa4c5b1a4af478b72c4af6a8525aa948a4d1d72931355c91e4f6164d6531f2526ab2d1659)))))
(br 74 (br 159 (k 5 9 0xa0a5eaf32c9cd5d4928f1f44cb4ac2ac91fa7a2735) (br 164 (k 6 11 0x8b32c61aacd599a871f4a54b04eb0f02a0c6ca2a1e97aaa8582fcc23990a66a72c326b338f941406132b) (br 169 (k 7 16 0x26c4a55eab997230b75095e65c552f09953eb251d4f94ad31f10f94ad2a2aff1b23e65849ca449ce55d50533264894255e13aaf3b832adcfe8584ca1244abd0b0fe44a175732d0e5549ea2aa3d0c7d18699c7d7f2b) (k 8 17 0x26ccb12933542579296591b8f98c4e6468aa3e4a63632e26770ab4ce3e3353991a9689a2c42d475f96ec8a9643c7f25e3fdcd4258d4714d91a8e97d0c8ad544567a9799a51a845ba0a97a8f735792941494c8cab42eae26684d54a16589ad449e90a9799a2c47f304bfc39172912f4f6524ca02b51873925ea3c25338fcac33f294f6464a6d6af85fca69a4f54b4568e8291f978bf8588f11e8dabcc0ae6aba845aa66a7c7c3d956cb9adeca093d4549aa16a6a8399283694c92f45513ac8ab2827323e7284dc4272b1454752d699a829d2255e3fa16212af55ccb43842996733551b5f88aa36af129264895a55e6923699a9f1f0ab9ca52a128299a8e55b2e6b67123aca268dad25167248d0f4dd4746e5297894d5ca10ab2dd2fb9abc3e942cb2524a49942586a0e06575d)))) (k 6 13 0x12323f0b10b58a0aab10bab89e338d6162a124ccb3f957c78de2858f524cb9f96744d055261e872aac5ace43d3f8fadc264ca15a932449b29ce629c9b2dccb2c5aa52499c7d72bf)))))))
(br 133
(br 135
(br 139 (k 6 10 0x1454cc5656196cdd1528a97aae54e6f292529dd3cacb42968a159e52554a14be5749256197599ba5e4be9254d4f4bd3794c941976724c6b2865301) (br 104 (k 7 15 0x167576b2b0cdd334bc5452b4fe3e65a77312ea4be4b49179544b198c1501256979374bd3392c2495a3e0852d473184bb4ed56631126e958995f884912850f46151937979632d13b95a46999114eccb98a4b15) (k 8 20 0xb9304bb2c43387e51afc1cd37538c3305aa4e90e951463052a97a045f9866588fa6f29445334c52f66823e6f294beba14d1f39a2a19c51a0a589765f9dc5fa1c2068a12acd21cb1196bf4be524ea9c196a166aaa28ccbb3a5f3795a7c4bd054954e6196a102b894262d2abca92a72568fa645cc9453a4aa52fc94a92928bf1e636e4a5aa8ad44be56c3129b4a4a96aa3b7428a32fc9d90e6141473c083b91e2549f5fa1c5f4ec7330ede0fa47911b38bf98a944ee5ea11254457e95ad49596a47b0eba09da9e5e82cac8f2fccb16a94cdc65c962ac7)))
(br 99
(br 128 (k 6 11 0x9532c4aa9cc32fca32cc4292ad10872cc4397e8f4c9564f83f9e4bf539494aad40e64bcfd170767a51d1f44cee27ec0cf4a344e5644a8444cb3a598123e4b3092e0f251a9d0a9d) (br 79 (k 7 12 0xa5156509825296b1303cc7d135a8c15194a8f02751e5610b1f10b2b4a5154a827c7d2b908692660a23f7368d374ad8b0e62bdd4993ca9c4fd464ea2e539a25094acb0a5449152189a294c12d4ae4554e58d26bf) (br 149 (br 51 (k 6 10 0x7f5bd130feb789f4728ebf27ab7a27170d65dd235395d29ca35f93b598a744c872cce62fede4453b8acbc42adf1f) (br 37 (k 6 11 0x1fcfd1747c13d4e3f90f2f1452960a518c31cc7f6dc8797a268526e525299f8279cca39fd1321cb3978a34bccb5fd741fe8e57e6e2163e2274745d1f5fe04284a324d722fd3f17e9ec453245e5315) (br 30 (k 5 8 0x30c9921c509fc8927eb789e8f8fe5fa4c4c88959692304b5848c12d65275) (k 8 20 0x4843f9276f11a4590e498fe348f2949124c89322cb315d745990e3f897b02a72cccb378be730fe4391249a144ed815c999626229091294c545f8bf1333f4bc9f8aeba28c7f24ede2948b21c9330cc12d4e620aa72d4bf428994a62a7523e24c519d42bb78c11d43f14c3a94a5096a598ac99ae92f44d0a264894a4949d62a051292c8891d4598aede2fd3747f0227e9b97c6f196bf4bc37a5e2f97e2bae8b1a3e5328d2f278bf57d174bc9d9973f8a84c4c90e4493d2fd2651d372bab783e42a2a304bf3f2fd2f1871f3a884368a7224934c8732148fe06920de49986992ba42d24509b4ea2f)))) (k 8 17 0x44c4c7729ccb1135294653afca5c7c4951f44d321a53a4951f4bd135092f518a744d864dd494957347d135a8b55f8899963ba8c4cad4a508f47d3f9d86e47d86bba9c96a3e89aee43afe8e2431349444ae65fa7b1f2d71712545d234fd2f5397e4bd17486264ed4b242c344e3f47cd92127a5fc7c5ac5d2f08f1fd3f4bd4e5f8b9a973b8f8a189d1f1a23e89a6434a74978ee3f90e47926a130c9ead4a32fc9bab66597e29cbf92a262154b8fd1efe2649d292a128cb52fc2c33d5397e2d53b284bf8fa2747b89d4539124692a4e92f509968997e518cb44c97a971f17e65a268f9d68f63))))
(br 103
(br 89 (k 7 16 0xbb2045d1bd2314fab84aafac7a046f2ff592962e2d509495179b89f4054f1f22e43a6e2ec48b3515292b9921aba3e39ac9052048bc78a714e81be83391e8113843a049ba4b574b6d647c868872984ea2d649faaf8f5f44dd4faba5b6b25901274832b4bb3788d23cab2ecba4b51f919dc9ba3eab96b52d33335159f84894a56cfeba0ee53c7d1390a1b11) (k 8 17 0x317674dd4f2ae2997e47c7c47e6f131711325a93b4957427ac8bf29cde264b52e88fa9d014dc7b1fc9714abb1763f92f1340880a5c9120499274da252b0a8a4eb2a828751cd644edf4224bb1f513668f2810b68f8faa54f8619731f53cbf45c5c8fa9247eaeb594a27a52c7e2e9517ead877a78669764ba048b9b494a2c4a4d295252a9a7e3e22c9f928ac94b1f14f3b4b66227c9545d4f89c8428cab4a889aec792aca34e897a531f089aca533b11294cb56217ebb528a7274a514a55aed730d))
(br 139
(br 95 (k 7 13 0x6f51c378ba52a143784ba66b1a7f471be92772965da7e4b94b216b225cba3791b23695b0d63a394b2d21a19468ae6d61f495436360fb4f3da4c86a6e58d4f3db4e26f592965f1f1294347d214914f9a23451b4a9aa355621952946d5a2554acb) (br 83 (k 8 20 0x9f1867f47d6353c99cfc292a59cc4b30c0f8fa9e178c321cfe2d458ab4c1264b34fa7e3171f52cb35cc5899b2b1fd5c53f3e9f84acdf4f256969599ea8f1f15a599329f4feae2b13d4ed3f28b478f9479ba564cca7e7ca3a3eb1a9e7f23ea3cfefe2434f27a8299b2b101a2a5286c7eae532bebf94ba794fcf85624295d3d8f57eae26f4f4ba7f6b17729e25d5e3e2ccc34ccbe2ccde30cfe33e5f2cd4f4f8a3a971f30d2baf85f1bc59a7ed623ed543537bf99c3385e4f8672f843aecb1278414575d8be812552e5dd8b53c5d90a9f28aa7a92a3c7eae13dab945afa6ea3a771f0874eeae27a7f264ec504bf5f999292531f23f01435379fb2c27a86a5b49343294850212a4fa8440a154a58cb99cd37486d64a5454deb32f) (k 8 17 0x954bc7b25f134dc6b0815d95acb0abafa3f20256e4e3e15b1f53d96b316a5898627460cdd0d89853d9a8991382aec24d9a4a93aad2c596041cec3744d9625a5b59295669f093568b324cb130e0212b4dd136692aad2cc49ac4c34f97c8f8ad17cc16591f0bc5f32d662c40facd4857656962cb0b15066e86c4c408a1294ea26962b34f99c359961aacb598b123e86b0489aecb51964ea5ab34f9bc2b4be44ccb378cb9f8499875719c28576569627b8f8dda56659865a966cd4847919661a54498dea3ac45148966a423c92a5654758d9c9ba1b134f9dc14d6b46cee4a9022ed019b87728566283372750d089ab49366a0a3c829a26ad0fc6761976589dc2192e83142968eeb34f9fc5986093a44976810bb204a165d1c5d9425992c589765a8b642a953e87)))
(br 95 (k 8 15 0x9346ccb29215e5665ddc4f91e27d468d997671654b5494ae1a32c5328e52255aa5ca9c65ab689a5c0bb478ce3dddd1b3b8c34b868b2d4f1f12ba48994557544d3346eca34e8d90d4accf67166971965ca9e3f4f14629a3e4791b4ad2a6893f47028eceaacad3e0a64792a9f2628fa9c47a8cb12e4b3aab2b6889f2aaa4a4452aec949732b4061a4b523294c2a92869a31147d6737021e564ba7f291630d23d374f8aea57372c4b91630d46da207e18a271147d6611b6692f1f2152b2f) (br 75 (k 5 11 0x5c9864a996498ee459534a53f2109f4047e50a7ea9acc92916618890a597d3d4f0d) (br 71 (k 6 13 0x26f4b2143b9cc33a6eab8eebb16a5c9662cc82a7ce627a2991268a6ea3d2c9e2cc59d2cc22424f1665d1ad0dc090a2cc68906459665d43576a7) (br 63 (k 6 13 0x226cd1e459a2667176335051e5022592688a2619c4b446ce77157470e64fd0d89cdc354b95f456ca6422ec73214cd64e565f4b94dda225ad12254f4ac61a0d49868cb214cd52e7ea7) (br 59 (k 7 14 0xd182e044cb34852ec5f07316cb52755a388c3429769f19a2790a5d93e3f28e2f6a3edd3721a90e1c42a8f3f5386189637eec3319a5d90542a269fab94c4359a3990a18d76436c62ac73214bb59eae22357157c5a9e9deed7f44d3e670b15d9ed1b) (br 55 (k 5 10 0x1965999d471570b3aba7e27e4ce64ad0d2e4d16050a27c5d3450d5d90d3459aa7) (k 8 20 0xc344c65d1ca4925868b532e7f371726aa1a9b81f254b322c4f16c6317c31a7c4fc61e4eee7320ca657c9f51c559729ba1b7f1599361d37dd8bb52f4e3450d204b30373990623921414ae2d8409cc5b20ca69f17753d162b4c14f9265f19f53d169f9664193ea58feae1024a9cc851052053ebb658c3a7c6b1cc90a1a599a39f0e641d5e5ea7252494d1869562aad15266ea3824cca2b902424e6425a361d566acac2cc95949ab2111295c348688b55b454e67)))))))))))
(br 139
(br 137 (br 103 (k 7 15 0x30e3384e97acd0d21a13a9bd550d2984e4a9dc27e4a909a427cc7256724ce0a84a1a4364a852663023cae5995a66a2e49d30b3731e722ab474f6431127290a7ea1a8e4369e0d8c730c564e53d50d4f58ca7a1b9b62cf64ecb63593d49425cee4fce57618f394f525a5c7c91a3e998b8dbd33556765851f9e93b9f96f4f51fa793da093710236d86972d) (br 99 (k 6 10 0x9f27216e529725f92c6ba59fc9c8d24c906b18b54fa561ac9b20d2ba3a742228547d6a6191f5997f01) (br 95 (k 6 13 0x294b12251f4044cd96968b329576215112ce0232e3ed52037d12d3557644a02650bb32c8b8f88fa03379e9cc6aa22328d59e8bb998b380d844463e80c344589b2d4a55d85dc7d62b9) (br 91 (k 7 12 0x9cb55372e41fefec78a5a76be978d2a767f331aa53d594e53a57d390f69f99a5ebb0a1254896a9721d4ad27d3a10232cdc9d355773d14b51d9f2967f4fe6e26739225096a87f2249d5c91186c7c13f39a851147d3b9b89d25591576c24d57d40844a849d6a9354461b01) (k 8 16 0x588c661c7c5898665cfc47e1a9ba7b2f11f2d4a52cd3a25a90a7b0913a691ab395d832c69458f6bb2c24eab51227b355ac65d64a5435629f0f23489f588d604a9069f9c91634a763e2b51227cc32b4b58097c30c2252f11ac19b9aa86a7d761aa39a1a9f588298d24aa7e02670b98f8d24299612e5d90a9d1624e90a449765ab545d9630d4f9bc2c63e2e50d204de19c7b319860e6b10f71f1376694758aed3e7712f435371ed7655c7ba587bb588512f1ee6eab9aa86aec4ea1ab10ad30cbb88aae42c04435375d9171f4f9fc25d624489ea7c7f1bd2f5d8bb2d60287))))) (br 128 (k 7 15 0x13545461861cac8b5399e2d57665d9c5a8772dca74a8ba4dcbb3592343997591895662a21a9b93b595e66a28a99cad379492909f65d9d839cac4284a4c35795fd73555673ba9ea182c4ad9ba9e94a569f21c94b3d364dca2a930d25691ca54e27cb765b34a493348d2b32d1bb391b4ac8b236d131cd654d33aa89aa8a8aac61abf) (k 8 18 0x2fccb1739fca49ca1a96a1288a5228a96d95bfac8d12555d2c3454feee5cc31d7e6b07697aec4a5394b4f65d59f1fafe97a6ea64b496a8b33b1896d1cacd95159d9354fd0d4452d8dcdc2ed3b46e6f4f25216ebf274cb2ca0fa86afc6bbb92b3799a8e4dd9bb18a396594cdea64bd059dd249c8a4cd55942539a3868ce5119985cd84a2ce62a0954bc9da49733312facc561b432ce55d2da796753d962fe8aafcacac696cdea617263d1cacc568633d298dc9433479c889fcf92a5148982ace2fccd4154e4153a4e5622e58904ad5543828a129ecbb3a5f3916f5a4815c6aab0aba9ac462a28429d42cd28a9ba932f2fc594cb63c9d58e8a9baa646ccba7d9ca7c36532b)))
(br 141
(k 7 14 0x30c203412834d4d53b2ed475bcdc2c5152ed6f2f1214d44fc772acad68d1d011a2bb5bc7c48a9aa3a6a2b4bb405662cc854a8b34061acf0855b956584b98a8b96784c9d53a958cf30d1f51e02c70c38fa6647d3332e5233d534ccc321223c815cc8c5ca933b4be1a18682a5e959592330cbf0c266898a649558a025dadda247c89b3d0125292b1a4a52518792494f296edd5119e80e044a60267d758f0f)
(br 143
(br 137 (br 144 (k 6 10 0x16a53d2530e6acf14f9a911acddc3567a62cd51a3379ad7caa8cf30c9759cc79ad34849866886ad6c5caac9caec6ab2e6b470b327cb7559726a8acace9f2456d5361a2b30961e6e33c9d2258f3b) (k 8 17 0x2644f96eab0bf9c8e62dc9cd1d3ed50774f92e5fdbc4f96facad28109f5acdc55a2cb90a5c294b4bd3bb99124be9e16f61a0cbf1ac6193e91a2c92cecab32e6a4bd23bd8651dd3d2fc9ca7b4f0fe67c9509b8b1c2cecf2fc971aab731c4ed6b379aacc65859d9e88a8e9daad4b32d6f4dd3e13eab2e5162d58749445956a5b0ccf1572324b3b639234ec4ed33392e5673f07f2544fe769794758e6aab1355ed3f4baceabdbc4ee6abda7f374f8bb2249d899535599aa7f3710a4b912b95b8b95f89ad1c3fc1444ced234bd8ed12869b8a513e679e4ac89a50a02891a4b95a66a1a261a4b59176b926667aa3099d92522aabd665e17333346230d)) (k 8 18 0x32c91858a7c81129d5aa65cd3c4fb0eb530cbbcce76359434ec4f2c4bf5d93b2dd232053353d25658a9c55392ecb945cd414ea3a6f3b4cc5d9169dd4d3e26b5328aa99729bced6e29c5caa6b7918bb14ea3aa73b61b444595350d76658c4986b11e49533ec490261d650119b09918a7cd53f2ae9bd4e52334a79825398695252b19dc34a9a724a45396a6187318539849a33b19e3dd6c3d93ecb4a88b32d5b35ace4fc53e92849a33b29e68d4e0a1172351c9f5fb1c2de76a9a4630e520d61ad06b705aca5454fa1a579dc57d454f9a286a9d9a63891e449f16e53a86c31294456e3ba8663d4d7e5349dad33116eaf94f9daa7494260acf8659764597e63c8d5330ecf2b))
(br 145 (k 8 15 0x14745432d1155cfe4351e2ce9e9f97f3722b2f0aba5b3f2fd4f4de024fca7a6f3b4be2ac713f2cd6e63a6e31d3fa392f2cd0d8890d4fd0a48480b1e5acf13ba797ea19968988719c2e6265fa0ab72ce5fa0aa722a19767949123553284a5481959251399593b32e271509ca870298a22969970124a57567989674ee572928689b3d8e077478b15f92f30d4e5baec1c57665962274b198a274715e54686bc92b50e7265a7688a27152a631d539ca124ee2a18e4ece62296c042766292ccda232d5713f276a267a2abca02890a55d93a2259e808cb2762a31235902892495b33d153cd641865da5e66a9d772de668099f0915d0d15794ebba895b50d132fd9e2bc899633b8aa66276bb33d3398ae4ab853ced3354d4dad91e29cafa3e9e5f89fd9c5be2d962a3572ae65a9b354fd3b95ca61b0f) (br 135 (br 134 (k 7 13 0x99d448a99f692277924aafaae9ba9e98d242b72b44d724b612a4cec2e698cee2a9b8a7a133b96a4b591595a5795266a99a5692d4c95d342de9eb38b729e6624a84d4cb79b996ad9532e657b0cc8ade5630c9be0c2769e658b14266f592561dc6154e9e4266ecd9dca45b8a730d2514b0967962535534b54914e61cee524a457a269dd662a13b5396f494a6672f) (br 104 (k 7 14 0x80cac8ad0c61ccc404bb89a66b71378aa0295a5a99cec4566a998b74ee5692d4c49686998638de40b2cb989898c4d2d9dd1c9d8bb28d0196a66a484ecce6226ecd59e57112869da2695a6644d514cc9d977318a963052ba54d452b7372869dab6a72dd7615e50cad2550d135cc9bced313329b9554e6a7118a84d8c73716f31e6226c8f9bd0d13a3a672f) (br 99 (k 7 13 0x4bd3b2d665ab69da725547d14eadcbd672fe560ea44a849aabaac9133b32e264ad5b44c95a6a28d26aececcb98a4b150939284e94e29e632f2fc939583ccc4a14bd2b9dca44d906222a4cc52d4945bed6cdab63dcbe8650e764ed2d89b3c4552d19667c4c96d4e6a44d532fc932de5626cbf4ae5301) (br 149 (k 8 18 0x4e499424225aa4bd67949154a4e75d26628e7244915b4832cc48928653351296690e51a5e82d244a586a9a6e40457c550e5b82c662359432940482ccdaa196b72b6a74ea549789da9c85618655b8988e244c5488c05330b14ee63294f9146190e57c89add3720a899469bcec8a97694cbd534f97e4f0b6ca5aa39844a1299b54730a72fe5eb3ca497cdc5bd4d3e5c9645ba0aa98af5265e20c672bd774de765aca32dd374ec8a8a4a9e525dcbd534f98c5b9572753726250adc874f9b4126d54152914682d4d3e334a3254bf4444fc15135b8669769f09f6695f9f415139d9dc9789ac05332d31518698ace4394697ca53e2523c9294acbd0553a044f899a2b0526b135b882add4e20aa730c82adc56cbb5bc4e768b) (k 8 17 0x15325f434dd1315f99a26cb29e89cec97a66898cbb39294cd2fa988f073a9a6c272bfa1aec4968ecb22a94a5b3b17692ccc6594247a6f134f93b284113435da668993744d3353e769f276cb2787b44d3b32c32e8620ea64de764de269f2c89ba273b13b4b6273354cc644ccb08f1cd294d976658cb286264a67699a7cda53d4940453e7665a5b13494032aa9769f4ea9294a4a5cccc53e2a9989bad65292d4cee32c29e5296a5f37196a1cc4acad25cc4d024a52d287310a34f973134951735))))) (br 103 (k 7 14 0x484c719c63d1c90a1a4e67e97a822429fcdc9cb1cb72d18e86831cd5a3a9e86a6f3b909a49a98e86a7e9996b9b90d2cd2105b478562990d5bcfcc718e5f5675a6434724263cde76829dc9b93b9f92fae93f4dd6616b2f2129fcb58e4cc5c98f472673790a1b1116a5f89dcbd114dd310dab8cb58e4a9374fd4d1772f4461a85) (k 8 19 0x2b6b74cd4730d15222256cb4468e4f5512ec57e5686a7f33273154c521256b2a2a809773510b594b45ae5698a6b4d09f9a9a24ac34541b4cd59642d1c2ae02484d14352b5dc4429b0ec19550a655cad7623e8f3b5bcdc4ad0d5da2a1765992ad50b1205152ee564f5152fda259cdc8ac356f2f0993a93e4185f9072f4158b0fe2ba8e51c7f10c57a089fce4b93593a44a8428f354954282e044ded253d2f9c94f4beb25c8b72e4ab44cec274ab304bfa3a9e9fb2e2a0feab25698d1ca3cfe02c7)))))))))
(br 131
(br 103
(br 101
(br 87 (k 8 20 0x22f4759d4f10d45f262d916d5b37572ce45a1b2728f0f0952a53a3995615661d9d6f0d1b3c8d772390952491a1f294dcb22a4b128c4fa8f218688b4352330ebbc5e3f3309eab81387767156a6a8e86a829ba7c2ca3e86c5e6687e0caaa1a8fdec8b9294dcb22a4b1564a3868d7732ce45a2e45c9f152688b14f91ca496749652b7a6e591571f99dac90a9aa3a1a948b3b1e45c85711ab5d10a1ea4e549930d91d8c9aa8226b55325718b86b59c8b47c41a1ea395264c34aea4e22d866acd4d59063257199aaf1791d6c82b0e13a23a0d373548aa4aabaa93761cb22c4a38690d45cab8f85924e6b0ea4e9575547caaa8e649530d91d4c3452a08348cf3598689560cd61a295b384a9524593f352537b5c5531530d588731a29d1630d51a7a5550d47c6b8bcec28c489466b11ef2484c9868ab43e3f1b) (br 81 (k 7 16 0xad2949487d8d81f6374154c799aaa48b0ccc9d0f455254a66a9f09d22d759aa0a0fa9d2064684a1641523878a0cd6262762a106472246b1664a2027d8db444e89d20464a9654a12ab4dd292129495379238859cd29204b249c94917633585491779326372116227d5284884a749561956234751c4812aca5275930d) (k 8 17 0x4d5494850d0ab99a2691aa4549865f92a439067908d49d9256a0226e418ad325573312a9e9628bced134e8a912a5d50954cce967321a10990aa495344324834ec5d0d39a145b95a2ac0f29b234936495a33ccc9f5484993ea9ab9090fa9da59fc0fabf0de80a4c24d9221a8e3baac5597e6754819c77404fa35b16a9434ff1b0a73466a24648f0e4ea37355488daa6922fe1a434d159c13b354a5255895a9f3f8a94350b0f0849d56e404731bc7b27c0c7473392358d0d87a024fac41cc6324d6348e1e80add5261a2c2555a4e4795894a558a2a7c6358d2329c33a127309f24cce849fd0f1261fc6755a3f1b162175aa40a2d5291)))
(br 137 (k 7 13 0x7726e91b1c9f11b48cfa35b449c98f1709d51897ce493d052546d8e26c9aa9a82b1c99a4ad149893334c730e2f652663ba362cf2f1518acd52546d8e1699aa9a849339ca827d23699a1faf50d67688a5b1e2f3b) (br 133 (k 7 14 0x4f525485231362a556242b5274a927c914585aa2ca933ccc26c8b999fc5f9865589b344ab568d18085255286a769b64c6c5248b47e422e4c98699a20291a2d532713a3d9361564d84716cb961a044b2953e25f294f60229ca1a7639aad2364b1ca8880aa495344c7436364593a3450d0a76493ec79d91b22c9d0b1869a23247563cec9a14ac708592a1a8ab46caa3) (br 97 (br 141 (k 5 10 0x794a4a48a3414b15793ad108f50e92578ad2463f2105b5a93a57c5c2ac9b264a380972c721f0d) (br 145 (k 6 11 0x156c745cd122e564cd45d3d2dcec34676690b522d8e51a4c2e58e489dc31c6d1dd17434b612a48a76775acd612a8340491558354734a9ac8321a7745abc8b9a2868ab638c0a728b4ee1f1f) (k 8 18 0x10f45d2918e31ede93946ab26c425454e63e97a522aaafcd4c74364e19a58c7ca1c9d294be1e4a525346ae8bcecab90f5789aa1b274a52f45e777b12747d5645d27bd92918e86acf1f45d2f4945258e9a89f86c9e77732de879214351f9392723e87b4549434496aabf9294be1ec79ddac4bef631c8797e8bb59362528fd9c34932849730d24f4922a92a5ed118f179dd8c4ed5e2d89dc9d164ed4657c45d25aa8b33b0599dce451c058f5b1575ed8e31d0db79465ac8b2064e4be1e35463a1a8b9748fe3c2e4ab63a1a8ba0486a2a3ba3e92cd487a4e77530e6106568de2dcec4b1ecab578d125e9f879362bcbf4584f92a45b54ab242829164a9629d4889f22d272bd0f668950af459568fc844ed16bdab657c5d6a1a286cec5694eaf1739da42ada4d4733))) (k 8 15 0x24c4152f57857ac53ad12ae3f916a5a4ea9127238d6abc8419c7fa399293c348493b47e7223f39b888fd4d2f5059280b1c3254719d01548af6888fddcaf908c9868ee246c96390f0ada48ee9daa45495a58a44428eecd0854ed92258ea80b1c54d9d4ed524a98e45d0f31e8643cc986abd36245010c7878c7808af48a6d1615f5317e8b1dcc70ab8f69db2552489174355e20ac91d50f63a6d271b11ec598e8689491aa0d250d42aca0d14ec675359490a1a7b17e8d0c9a098c8b202c74983595ad126c4db1c4a68646a5464a1f0d578c7245414353504f18ca786a4213c6354d2f689161164da374108e2cd4d2f63abc3450da0b361991a9790d9da1431d53b988bc7a762bd3b46a4e46a3)))))
(br 97
(br 99 (br 128 (k 7 19 0xf28dabd4907995a268d92e4ac89a2a6b42d464ad2346c8f22d5e558754549a28cab2b8a34990b2ad4ea1212349353cb440d653abca14ab345d5553aa2a544af1f66ac912b46d5e0f285a85464ad0b216495391328c6d498d530a64284af978a716d57284930693a906af4a8af3c8af52493518a155e269d0b39e495a26c0a166b275424ad3d336924e5154d63e4bccd254a19ad5e2aa91cf48dc4d26b5) (br 133 (k 7 13 0x34a74a4ad4a128c2526b274a74093b0d6a10811e54e518ea5aa14de47c3792e55a16b227f2147d2549a7c5f48b27c2f93f6baf9260ee45ad4b92425265ea72929d8ee49a8cde2d4a323929265564bd1f91cac25d23479363b8339327724c6947c9d5393d2750533494a9257c8fc0a8d4228c42946930ca8aa757229d8211f429ac42a7556c9) (br 83 (k 8 18 0x135496b29c8c90b6a69925d1dc9fa9e438f8c9a7f1f4bea20b70f2744ece466b265247d715fd559ecec234814f89647d06274a164aac9d94394a7a9b2822b266c5497d4676504a4cee7a19ac950d2194dac21aa1cee5219a97a7b3b62e3f63058c439d95625c7c9dc56aa47c50e528fced9224e94ced3d9cd6cb0a424d486a9a64cbccd21b21948854bd214163e23e83135af8cc9aa866f0e6ab9ecac8ba1a4a8a16692b90895abcafa9e95cee7a2727b2c72b2bf3b2ae3f23) (br 138 (k 7 14 0x51b242849b649d449c9d9da275525f2b192324ea959343e8c9236959d542349573b87723d5e4304ea855795a876f1594e44aa767655a568dc7c2533b5b8955196a4849512aa34e95cb288515e762d4ee8f98464a7287869182c9192948d29d9d894a74c94865614164a84505259cab33b899ac9aa3e8ba5228c9b1dc5d9d82d94645cd5218989ca75514a52195894b263693) (k 8 14 0x7d1955098275214952469d939a1af33d1735913e9c993212429e92b4f4d64844bcf5265b50d50d2b46c28543938934ba733dc191b48d13bc81ad0a49ab2a32872f24e5552e9ccf6ca24249e7b2b43c9ec8d13b79392ce41a4297cac51a5e90b2428592aa9499ca573dad96f25d390a2cad23b7b024b9359cca6a29d1399e89f256b248d2b82894cae4243c4995e1e51e50b2445a7c2572a8313e20d2aab4e841a7449ad4ab308af27c4f90643c8395a74498bb432acd625c9f2843c91e90ad42d4a14ad2346c862dca12bc52caa74eb1f))))) (k 8 14 0x734cd3f17c9f8be8b25639a1b0f19c2b61e45a7c2d8e69189548d2b4161ea70de2f89d1024eb45212522047764a130d5389390a9d13a648b31510f4ea4d011d53e122d127c8b254ad5fa8c3b90a4f9a24a94243c9f28e8793e9512aab28443d2a68a9d3a970751e6162ad2145c4a9230d156869dc9f539172b4a18088da1cb758b34398ce939465581bd469521b0f45d4e1469d24d152ac2da9d3e12a85a9c9d27cab22d2ec11424291a649823285a6a83992e142794189143a544a90e51a2ad10861c4832551f436669f4e8d51172596e9d22f233589f0ab28d228d99a64b445190e959a29d8089cab2948b29513a5192ad112a519228b09594c356224f3f4850d13c99c5c2557ec3ae687cac95a4f230de868f646a2e2fd875cd0f9598cbcaaa6aa1a35646959dd4eaf))
(br 95
(br 101 (k 8 19 0x24d2342c46c6545c5d0d26ca72ac87a7c1848929e6641abe89a462acbbcac4f54cbbabe55c9cb74fcfe2ad172dc3246f3ea1a9b62c5bd8d2744e362dd2326691ca50d46d164fd1b07b99a7e8dc5c80906569014494ab73992941486a372351c9f87aa444d3e4d94e0d2b72948d1ed0b27d529715648d1b1524a93f294489f2dcab8a855ccc6358c45c8d4e46c54ca52380868c9d3325d1b85b3412639a554e255a224c6b47d3d2830111f91a9c95a030b5288d2ad822949f54b1c5dc9ee3c9e8d54698e6f0fc4b08b53a025898c86a3687919234cc7ba991b27a344f7338b899a4a68ac5011226b18e4aa2556af0898e6bb95691ccd3d49a02156891fc751bc2ad8264a4e2a48d4e344a52a42549f9392349f16bba26ab0be4da2654e36571274fa5680b1e16a3) (k 7 15 0x94a02af214afaee97b26a995f499464f50115f1f91a9647d1524e86ab10147ea6af9018b96343d014f6471b1562862ea6cab06b6059295a024fa8d2342ae623691d054552c21ac207d24a4a964b23621d94b9e2c6494995a03770da46e929b4981744b10d6f49d8c40526548dd272ae3f0b24280a7a07d50e6a92a82932cb0b4be2a456af13))
(br 91
(br 101 (br 87 (k 7 13 0x12126691d9c299178b2844a9531573348d1248c86269170e73b48cd624689354eb1f0ea50992214a1255524cc4fa1e95aa4c928513150a15567a2949f6690f010a51d6522a4498691510f4a8f25293ea96a87611f448eaa51fc872849b39ac414e46398399ad0d47d230891d435a3e7f2c53e224a11e4754a8ee8694c37998b3a5487193214f6129d) (br 99 (k 6 10 0xb3a7c46d26a993bb1a471f050cac9f43d124f4a14989f43d3b2912b49a3646d2ba98a0a24a989c5449d1748e2648cd1ac99b01) (br 102 (k 6 10 0x27d2b43d791f44493e3a94b1f177998c6b1a46a71a212e4191f44a955554c044a8aaa55131523621e1a294a920c8726ce6878feb1) (k 8 18 0x29213ca79aa1a09e951b93324c80c4d231065b5492941513428870f21a8fa1e4f44986b44ab44494217d265927e878dec906f43d1258a0d52730752b52a29e1a4d529266a58b741424a74f8952270910c6495a9d13a84d2c5dc832fa4e39abecfa3e48e9f1b1234a6570f26689a9687a7c40515a0a526a96244d3e4d7728fa933f549fc84a524050f3096243d0127c9096cd243d122a73348c4369a4eced7723eb3af2aa849354b223d8d4f13e2c88223c4c8f9628684f9ad0f20cd22323e2c8d2868b49493a6aa1a3710d2c9134fa02419f45e51b1f50d58a7a8fa0227d3aa523e1f95a418de7354a2c8fa268a8652b45d499138089fa1a90a8e4ec9b8bccc309278303592a82a7cc9406665324e49dcc4589f404a75315240916730a7a7f3359d274faa627cad909338bc4d3a97)))) (k 7 10 0x51a5687ca428d931510f54d470147c3992624d4628e362568924d0647c8fc6e02ab12f2bc935189355a7a28cab9d893275018fc8c31647cd46493ac7a85054bcadb064191662d2655cee2a48ca32ac559165189fc5d27651564592b46d2349dce0313))
(br 87
(br 101 (br 145 (k 7 16 0x8b344c72529ea028f98ca311a4e5626489c50a1a21aa731e3c29e1a4ea5668d1c54936638b6d591615d29f262741f13c772ddbc8b46cc71710d31eee236638ba8e33212688d13d94e3f912808fc344a74cf1e3447ea3a2e4b0a747d0146882a9d016a84f552d5589bc47d0132a3629cb1868a72153949d3a8708f90ed14e91228e1eaa5274e4914ad6231e02ab) (k 8 18 0x5cd1f28282a5250505368ee4accc43c6fb18c74346b47d06434d199868ac5012251f55cec998d68f89ca563f10d64ddc6896244e3d5753029c850d99933105b39431b12244cad0d4851f688b12251f92d1ca384ec854d254b133450ca454ab280d1e664ad47bb8c64cd46b19294f51f51c6a9274250d4e905589058f95922d9194ccea62a6999468921a559aab11aa558c651c049fa1a4552b47da2b5a9ea089528e129d9da7c1072ba395346ca355a1c5cede9f8d7b3f4728f6f55d5b5cc878d82c473b7ae6c3a6f2b1631ba9854d064ba6e3b8e645a949b11f4348b468a11ad1f9e90d3b9bc4a9a24b1124dd7959d0d47c834ea7e6717)) (k 6 13 0xf6a74a4890a7468663da4c3da5f0120247d013f86f4eaee499464a44a99b0147e4623f2ba9880cbd1f24c49a3f23a18a1a751f48c939daac55864d4d3b45e2a80a3f1b))
(br 101 (br 99 (k 8 15 0x10f27cd116348e7a48e9682a8442d1f918a639b349d13f47d264d92947d154189723e939c9294561e24e0227e86a3e9326d0185829867532768322a80c4c4da4d3ea914e4ea022a526a98932a501858934fa8c8093a4f84ea7d0185a7a8f885a4c24e17630de8fa9e4a5013561f2353a945bc85ad73f2a71f959152731f1bd065ad5f22635942669fc9f9bd1f808530cc9da0ca5c4c44a8d3eab10651a1e17c9b212a322d3e43c9f53837a3e44cac53a7d56c1) (br 75 (k 8 14 0x399ac3d8834fa747f06a12aaa8287a9291a20d4a9306f4686511f8d917054993e24c691ed0b0d29f254874e894a6e89a7c876684fa4c874050b51ab46492651a9c4592a8586f15a4e8ba9315a1ad3a2259a9f54849a7c6f21c4fc2d462829312b0b53b0413a4986935cfd522028da669dcfda21ac5e4a8a3146c914e9186848992a91b47720448c34fe15235a1b3f146869dcde15a80d4c9f8df338f90b0be2d6a99ae4e9d8891a5274a99b33112331123fa02a313f9993f8aa0285c4d3eab) (br 67 (k 6 12 0x424c1898c649a467f0ab3f9cc55c6c0d32324d625294e2749b27ca760a2ca992746e4639906cd0732043e8de50aada2252b1869471bc37a9f2345849696bdac74744c5742d3ea3) (k 8 17 0x1ab3b54a570f21ea3063a78b13561e21e634ce3f2314628d33919bc398cd4593a7b14622a90a8d279fa9e8fc2ca59232deb99bc45cfe671724e60aac2acc108d7715660cec339995f898752c4324b12a4d62c4a9238b22c61a5315654962d110255ac66f2030904ecfc6761c40d2d27559f5461bc931d4a715328d27869aa1a4a920d3ab1102518a33065209c931553aad4584566a94ccc9aa4b131464cd4f588cd28d5a2533353d0960cec44c58a268b9d8cd948c1334862ddac51a275f87a7c11687a4f233193f28c6348cde22cf65593318d132428aa7e89a4ea7a3f532028fd7c9fa569992a12d462729fa1e99c4c9b53e6b4712b9bac2a29aa12549e674f47ea655913afc1429e4d95733a384fe6e41b23335a573a9abf2919253922589564cca7608a94e8c112d7d204c99388924e5512c7d51c2d3e7f)))) (br 137 (k 7 13 0x17254a848bd5c4fa573b08dd0526506aeb285c94660952935966a2a4b913749ad4499be7612b27e773f5bd56142ab4ec9b97c5455d3b9e8559372f4ae2a2829f63d2b5bd2f4ee4a2564ad1655d5e430b216519568a87f2650924655a4d0b15691a2e85a2ca3b9855cd427285425572f45d0bb2854c2eaf01) (br 133 (k 8 14 0x2d49d26c41526a114266a8c318e64ee86316cfafe7322e9484390d8cb0ced264ed254bc92a5f4b4dd36286811bd561d490a4d469f0bbd0ca6399431cd369197f4fd1f48cc5aaa8fc145cd23b1b66c59365beef21498671037d27c93295235187324ca348ca1aa651a7d572b22e929811fc9d5498253a462be9f93e29a3f5325e9ea4266d0d235591f1573d17347f2a21957210a59ea1a94a42792e29fad2a893da4a2a90c15264ad5358c8511e9f93e9307761c93539a223cb1cbc9f92cec19d4324d4e479525ca8546c913766a5e5192f2caa3a0941a2852b02a12a449d5ca9946b3d267b01) (k 7 18 0x53a9f3b21e14e6f50850aa70f23d2729404a5a7ac9a8649946a28cf9cca326e5224ca3bba9a27d1fa98b2cf49394701a0a0a2ef655251f97837a7aa11fd574bc6a939407164e50139c7e462b69fa2a50d5348c734fe3e2be97d0d23539272b9daac51887ca6468ba2a48ca380a3e4fc3fc549dc7d7115f2f8de3fa3e91c05571b)))))))))
(br 133
(br 99
(br 101
(br 135 (k 8 18 0x2468d354549aabaa4d050669aab1a4c93a872353a54415528f0a949a5c11e93549a246a6c49a744993a4aa7c14e932059a82a8459d0535489234935088d6899a215012248d3549f24d524553aa318b52612988a4a53594164a8b9275744c4e649a469528a9893b4fe52cd4154ea524a39b069188924c8daa48d24a84a949d5199abb2522ee5762d750c49496449509b1a8651d254a14b0945d2a212a529d176a9a224a8ba94691ec4dd2b5185f0dc9ba18a69f54afc4091f4ae125252b92a2ec1) (br 128 (k 6 12 0x2ac2257e9e9274fe12436824f62ea52128babad52123cb448ba12a0b345f99a24e91b35134f4ca27c84cfd1f51c6f1f49e97e89c5d4aaa837a2f1342aa466ace89917b98752945254ed59e936a1) (br 93 (k 8 14 0x23c9b2242157e2788551a7c4f9ec198e6518a747d27b1a368d22e8fa129322e3ea12538a329d3e45c9e2f843c247d5aca78fa742048d53a3624e125ad174eb5429ae213a8d226279469f06f92a7619a4d52d122a46c8ba3f4924e4fc260a1fd1f23c8d09e9f89946a11124290222a3fa4289125691a52946b348f8cd44c8495238afc5fa5644c7c448a34153e278be51d7e524a98f8f73a2a48913f171755f93f3747f0e2fd2747c8fcac44953470a78fd8e8aa5) (br 149 (k 7 17 0x3fd1d1f49c5cef6ab9311cc5ad7e53b2eabd8c539a284ddd3b9f9091a33b8f8b39396b5f62e12751e8d4348e8f5f1475fa2e2fc963456b0970945e3e4253b2773745d472132714647cbf498fe448f6be24d1328c938ad3fa1112495414c552284955446122433a74599d6126d06f2ac9f9f8aaae709575414964224ea311a6890a52a4d7e275638288bc7e7b49) (k 8 20 0x1a4b3164792861e5669d26c891264b902429124db34426bea493644a845099a4ea8cbf0815398245d252ae53a2b214c44fe261b8a54d8beafd05520de6a95652902a9ac8ab3548121c522765586e3e94a2faa472153235cc23d531350c16e26b1abf6911729d528aaf759248ab8caa90cac10aea73c89da4ca1274c12fca7224d21276312743152a3a4815cf2a489234a9c2493a34b04ea14e690d6539461fd266a8de28d0252aa49634419d4ea5284c108f9052652aa4b3471a23f9095053a0cd29d4c58c5f3593b4313a274da1bcaf132c68992e1a4de1b936935489d33449aa54658c4493b9d2764dac78728f45528790ae16512951453ca940dc9ba1aa61e489518ae29a26a95f89b28e40a244494cb1b1a49ae30927e84a6e6f06f12c935fc5d822761b93647ec69313f47ec62dd0d4e9f)))))
(br 79 (k 6 12 0x6534461932b9254891768f0e631840a234347d863d916a7111296869b2a650ca194c631925c94b534d88f5dcdc2249555976215114dc4c2d94a8898644626a3) (br 135 (k 6 14 0x1315249184dc45494b6634312d538b725262a1843a6e5a29d469dd6c9d89fabaa4a5a9da8d4e529535c96a4ed115dcdc405365d9539b9dc539863d95221ccd25d771f) (br 93 (k 7 15 0x2872d4451f03da74a92963e5f0e691a4247d3a4391721c9da190923ea9324b98996a44d432d52e4dd2759d1351a3c116ab21ce62ac8711cc691a764b98648e6e4792d44421ab38e6ab23e5f3b54cb1c7e267724634491d05254266e4355d21337898a5c4d57525438ba6c47c9a11a479364ecdd1f3b8a329622b3) (k 8 18 0xcd2349561a86318d6398f62751633546a709a4699a4aacc29e7a22c9d68ad46a92a4588b2644ab455666986254cd4b54605988a924ca556650c9b1794c912a0a12ab28c5bd81334eeb352896c4c9547c42a5a9b08f5292ab328d52264226774c84c9dcd14392ab31663ba2c3bb0d6b0110a1567747d324491a4e8854444bd367747d4a0ee892a49d156a54b8398a69b3f8995c92304ccbc534d9127319d4e08154a0b4914a3ca22994789b3d81e51246a9c9d264a514e3baad1611588a9cab51819c4f1e5134c93f5251a459dc479163ba2693c7c1d555455321dd5d52c4566c9)))))
(br 103
(br 90
(k 8 14 0x4049f43c21d7e47aecab29e5fa8c1fd3e14f0143c5fa7d165253b444955191f2fd1361cfc4e88f4f92a2c693a0c8da444191e5fa7d1627c4193f3d1dc4092aad55889c45460a656c7c2b4778fa0d4324ebf0a98fa4f135dc844f962569524897e48d1e23c772fc6a89f5ca9d160cea98ee93a2d060e6a9a471f50d3744d562132d4ed4913729cf2a4c4546d117653a6e4a4809746f24f230bb2e91b2ecde91c7c46e3f3b2688095a184bba48c44c8f35d21230972408f2d10bb49e3e89c842373d406ae4fd3346d499b94e3f888479064893abb266ab9fc8b09f3f9173f101ab8bbbb8732ee6f1b3bacc2c6999de26a1877345064bd1e4cd4f2fd432a6bea531f459591063ba2647a05862669faae7747d6717)
(br 102
(k 7 15 0x29c6b20d3744d2132699ac69fa368794f2cd5b166a9cdeae55d132af3743f0226e4deaf0d2371743ee62af17137abcfc4c9130db29dc29d134de766922698aae30d578b82057653956a52561a44cbf90a14459864fd66212a7d4d1b4a6421873f49c22d4abb46e1a1868b296b315a59aee2f1f13155a529b946294ad255664a51590894e54948e23ca94c92661b11)
(br 81
(br 101 (k 8 16 0x2662a49f54d49b1d9c3450d27c2ac9e434c2399528a99c39a2a4391ecf3f10f77056cfd524a93e86a5c544754c50d4067ea70bf92a029e8331d53b9f92a2029ed9c89a025f4ec55aa68dc95a24f54914f52541a9c953190884c953144c89ebc3320c98c8d01598a786c9c6495a4cd7f4f893a367f0f4535ed7613359c6e92554a91d49f13e3ab267e4cc505a2a4c9c3aaa33fa98d126e1b3718f02749e6f676892a3453e4dc9727e7f0f) (k 7 14 0xb8a1a90c94569d441a1ed521b4527ead94e87a4e27cad9b893a6f0d17192b45219693753d0f487025b1aa868c9a99a21274de1a68cb4b7650450d475534d510dada6e5b96d248793e8692d27e909a2869ab2729c975957e112d1434b390ea911e5fa7c635d89b9275fb448b0bf93aa52125d928508b132d15f94e5684a95ad14850d61868a7d7612a4054a6a8c46aa6e538fd6711))
(br 93 (br 139 (k 7 14 0x11325e479435f8bfa795350c9d23e6e2d9660bf99aa73730d4f3bd24a1a6e59921496273b28620d67571674f57e2b2a9ced3d52d418985facd3b2f6a9a97139bcb45286f56441a95624cd435f91b2ee3991b4dcdd2549e0a496424b5215bd2549e26cb06713d065f833a3c56a0c33ace9620294a6f4bc394330d53286c3d8eae53d3b44c9dd8ef71f) (br 144 (k 6 12 0x8d8cf1f286a5a66b7977afb4e9721c4a5969da3f67246a5a4a50d4f4f5298fd5c47ece27d2e21b4f47eaf2f2229d96348d53275096596658cc32ce3e27acb4462727) (k 8 17 0x7a299573fa033747c65a02aba768fc9c46e6e4bcee47cce0f6bf4be4e4384690ea924511122a52229b275660cb59986871254cc47c25525592e5d23e4f408b321c167271dc8754afd054588713754afc87c153f490b144ece53cb30d596a929dd9d1b9798719d1b52e3e87888a932f296a9c7d0f4392f43c9ea4688a5aa192f43c7eae4b55713acb4ecc5c7ca0a6299a77532775d17e2acb32ed264e5450909f21d96aba863d92d348632cd133f90f9795767091cbcabb3dec3f95697d243d90e595491932d424fe204d29192744d0155d4e6ed10feb88a91e96153e8a32f3ec88cbc1aea2cc4b95252937bd9665d26ea196687979112673753d1f23e96c9e261164d92e4fae44dcca1a92d46c8b42a2aa92229b911a7a3e93a957e0b34deae7749ca1a6e93cb444952b8a0294c7c11f2747d5294b2d630d))) (br 75 (k 7 15 0xab2e455b244f8894aab50f02e9a47d4b4a564a0225a694ee1e3255a07d34a5ac92b47e172569cc56ccd133b90f11f49d6f46d3fa990d4f66610c9e9ce864cd3f89b243d91a1ad1337992ad658478fa8f8eec91964ac049f2c4b9558324a68f0fc7714e734cc8793e80d0d16a9) (br 72 (k 7 15 0x12743c4aaacad2941249e8287f46d273c92ab3324b112717f1b47a1e4cd0f5393e287331438ba6e3bc6ca1a030f4d818cce196271bce7274cd1b11e4dd5c3724e99a373724e575591f077328fa52a2ac92acbf45826c7c45a36770ad4064e254fe8db2d66a9) (br 69 (k 6 15 0x93a0c58a7d0f3244ec77a78869a5231dd2d538a7a1831a3ca71dd238f84f8ce8f117648531b8ee43d4d432373323f235f88f1dc48e4e3bafd5614b0127d6247c9f5c9012027713566a9) (k 8 17 0x48ecea1a273f27f7727a9fd5c1dd6665a8632e27170c90f536558ea4fcdc6589627c8f29c4fa26c33384fb0cea345171129556890a0aab2e59221241a92cb2b5662ac2263c9cd1e5f93e23d56c92b42359280acd532711716d5a32cbf24e599562b85fc5cb6c922e3b8f65f8a54049d255664399c5987316cbf65ab5531b13747da28b89f12a9ba36bf14e9d90e1ccee6583e32c771b90110e91cc4b69b54c3c2cccb1dd3e49ccb4193711f134c465a264796727569928790f20287cb43250127ce62997f491271dd374fd0f46d1a4a8571dd364fd0f4f8c947b2c49c999dd923393eab096b24ee8090165acd527f21e254770e641a7cd15689f55992529720a18b70f1fd1b4d91ec913e5387f10e53c3c9f4d89b1bcf6bf13187ae429327485924faad5285))))))))
(br 135 (k 8 16 0x1992444292646a9c47a6e2532560a1223636bf414519624797e334b128d3e27d49292415d4c627cda27d4926639947373b8a9335033f252a1a2a4c549548a4aa63e950a927562489865ed761464a99a58cdc4b57681274d553858a7458cdd3e1434fd529ba3ca33346546cd55fb44a2a5aa482ed1ed7942aaa4d8312d4552928536bb8bb39cce6e584a48e6c1a7709454acc9686526031709599902549338ba9224c7baf8bb2c4a34f882ab451b0c5193ebb334ae19a9f1e4b128cbe45d5f186575245199a58a7cce2c4549ab052ec20aa93454ea3378589f44715a669635514f313b8a96fc6f57d4913766a0a4dd4658a7cfe59d1f2ee8bca4498c651aab3712a5d9628bb557f2b) (br 95 (k 8 18 0xf469304faaacad5324a53c344b56fc3b4419f4faed362ef16a7a27331521523692a9b62d4f44e667f21a97136a7a1a51d7b1dd4f68c6c2ad534a4528f61f4a764852a0c912130132557495488929c55a53214f84c5524aaacd595947524565134ae8e5cd5590a62a4a6f251622a4c91dc95558bb1d4b14fccc99a4651a9cc38684fa8c51aec4692b404c95593ea909f25552b168c9c898fe8d8d1112ab14a8f262245a290a1a52b5546254ad27d2e11e95608334ff130429a44f4b4ff2354d434cc1fc895594e47a8c91a6ea3a4f1b11a5293e9754cfc4350611393aa4c13f8a94b8b1a8625ea6a9346362a6a94ac4dd529494f0d13e5494ed15dc7c4a509266a930435992448ea4393314d134f95a539872746d2e18296d4d0960c8344c4252d25d3635627330a3b44a94da9e43c6c8da2699c9d7717) (br 139 (k 8 16 0xb30609cebe3787e278b73323e16e8693af699aec2a5224191e37a02145416be4d89b4791b44d27a79139faa59223696a9e3267ea910e9d5684f23d86166c909354d1c5992aad60889dbc89a8659d3c599068f5d86090c56aaa809cc569865b1122a49556a039311256e1c6095b7b0c39fdbcabb0ebd8da86aee3e9726612baf9228a90b3323b36b98b61dc6b09d2992641ab44a9225694264acc6492644b0424cc959b0d2e295252662a76f55d339d92589936938b7a3f371bc2f0548486a5284b3494ac44dc975994331a1d769f) (k 8 17 0x49557132cc4dd9a42952156c32ccb124492b04a9939fc599259098686909525751f4c39fa5c90a9295a1a4dd0d68aec868afaae4ba6e95b0eb348d7661c2a4e75f48ec6304a92cd2315259a5cba9044bd267e18cab12c95a1d4724286af62ecc929301598732ac9b9567f9592b2570d176d12e62ba46b1aa43e0ee7f17d7c9592baf8fc30c632ac95a1cfe4f1495993759e563552590d3c1a43b2ada24a9664f525908d186a3c568ea5890e3250118cab21d2b59856a8f5f15fe1cad86182ab57ec626e4126f5f91cfcc3abe64c972eda359895d7cab3345b25d871f0fe61ec6998ab64f36b98c30794eacebe1fcb34cc9e4a5732ad9a4cc95dcc639b95230cb65da7e4ea7))))))
(br 101 (br 139 (k 7 15 0x4f9aa5295abf28699a6e86ac49bc14436369d90d2369dcdcc9a18a6496462550549884a52bf2c49cac2948d584a7e2c65a8dcde66a926e56d3346c44d0d2526737589292868da67374a899cdd2382abc398254b1398962195f33b3873aa933298c6498b1a18b7254548d294ac61a9d) (br 134 (k 7 13 0xd1494c30b1689864ac4c61c6c589a955552248bf28d92a4aa33316e51aea424c913ab730e264a9312bb5958cec4e976348d5274589465fa265dd84275622b9ab594055284880a359323091aa4bb2756251861d1d2d4d53fac8a393315e46a925cbb5f8ae98684d667729) (k 8 19 0x9d2bd434ed13296579310cd3724e6647d432c4d544e464c51f44e7658ca34fc9d1375fa964accd1b13350e3e98a7292c15471473ba4aa4286a5a46a953827cd53ea869d1bd1b47e6615c7b2c49f928899463cd94898f2829ec9295a53a7cd5409861255253147e52a2a366aaa49d459291e5491aaa4aa461a665697f1f0de61c4c53cdd2b352129ca5a44e7ea48b12748916480aa44e91f54913690a5a762680a8a92ce45153e2fcf6c92ee61d266a4ec9ca5b13496ca47d0126b13496be13358d4369d378fcd509405310d52dd1f49d379a84ecd5379ca13132772d496b24e52d5155d46d375244c6d25484cc634ec4d45405259c89f64a9335a38234954c5465d952d52042a53598a269d46e4649d354c523143579473720498aba8ab5491c6e0a25413ea4912955795a5d93151a7622d1))) (br 137 (k 8 15 0x1aa4ece65e92b453f109a6ab292c341ec4f9537113e7f61c4f9869509f3d93631e96324a95da379d13e3de3c436a22a8ce8de066a4fe469313330e1a4c58e68aa62a4c931cc3848aea7f313453748d338a863a62a187d4c4eed154d3f9c97165d4761cc74dc61a669318e4d26646d764d9de6b3b056e12999873b868849873ba990d50c6a96b3b276c312292a6da214661cee7e4fe9a18f6754c3453649aa49dc353f91868a36a31518697557ecea1aec9312651ad4808b649b0c326c2accce6b2d16e435674d52e50d3e4fd0d13f35498b8a1a4acd454e6ad1414f631d06434d131d871f) (br 97 (k 8 17 0x4cd4b0ca689362d4b14e4992b44ca6c5e17265344bb2234b2b496a229bb38438ced1136c745d01436fe2b4889269b2382f11c2b5fcbb12c569469b2984595e6512c532ec58a6cad2f85d994d12b4639469b358af3348127cc704ec448525c692bda24092f4ec2b52c96a6c6b638c72b49d4fcc5252d2a49730d53d0c9d9760f2949325ccd44a9735352453cfd0d328639ac5d94c2c676a5a9da2176d127d5b1f12946d0d518a1a7d6abf) (k 8 17 0x25ac7c3445a76a5d0ca5d9cad93150e5a9da229b2fc54a6a8b839b1693c3531998a2cd5495350d444868b19a98f238f89aa8b1f31649cb748c838fccea618f2322ebfad89aa2f33a59174d4c74c48bccc2c49695e49c8eb70d4053645c274552be2f0552cb128c44612a8a5abf04fd255382c7e6e59d975fc4717c6b2fc63c7c4dd1724d36938be41a3f33a18b68caabc35311a24596a8bd0c849438b83465e58d4c933bcdc5899b1f9daec1f57933a45cd131ec61f52699cdc18f29bc923c5c0449a6691cc4589494c65e17339cbe6f0d4d866a0b6554c57a5ab1a18a18e691aa4a9a2e1de1abb24d7e15350e0aa597ed131d0d8f9112a76d18ea99ec9115e88d0c54aa645afd471b)))))))
  · exact (br 151
(br 109
(br 87
(br 143 (k 8 18 0x33cc33ba6e639ec3b9569bae6379a26b0923a87146d372758622a77224a128a9b8caa7648558e6a6d149167867dcc8953c31a6e619124a8751b5427763a640c7852ecab1cf161d8c7359235af76a193712363b0e8ba6ea3ad7856eca650c53cb94b1875f2ed232ae9e2ecb130ccd3b94729d174dda28f10d23d452254f5386f8b8615a41f0c2b4a24afb0e4fa9655d3d8ecb09d11a4919a478de8a23c9d369371c49d4883b8de2394e8ba9639d1666ad) (br 101 (k 8 19 0x1675ac48ece994cd4150caaa622c745335096dda78691e5cf0e266b7abe23a1f0d5558723f2e1094c8b14891b0d1cc4355599ad6a096f68a129d10a4491aab0d68f46ecea79dc236d11bd09b396799a9e2f6b9a86d122a91a374153e8e570912cf152868a478b0aab335453a28a991bcd130c8f879152462233f1628a84a74a6a448d09b4e91ac925a84a94a18683995c9127eaf99e84a826b296a0d1e369714648c4725d0912f114e8aca9ad15845312ecb9dc9b868c911e66a97154b509052a5ece50c368aa721e246c3abe23d9d5108f4ca12239d50f4e99a508772248aa3b6b555565fd4f4f8224f64c50d3b91f2346d0f52b1c334af99a87a969d32e73a284cca74e9aec21ad6f29d1e8d98f17) (k 8 14 0x6399a46cad61d1c5715abb1766198e6b09d514c708963cdd321ac532ed0a0ec91cdd4631ca34dc59c5f4cc550945d1db994556a9c5da8e31c86a128ba22992ec31e22852468ea22a32b54f4f0d61d92e0533d8c651a9c53a2e5e95c17cabc594e3d8a6bb11714ca73d9561ec5f48d865e98e6b9b891b2edd92353a8e2b976530a3538a33f9562be8c48d0945d4e2ad778ba7a3c25cab5dadea398e584ad09d5195a47e1cc4a6256d2c28e2a8edcc4ea5d4e13268c54ad0ad539a3110d7179bd0c478be8b891d1d17a789745f2e1ad6fc5891d3efe334bd31d4e2b6e619a6495c4cd1c8ba4698a1aa71ae6e9b)))
(br 99 (br 85 (k 7 19 0x214e49e8823b8d42131348c3bc7ea20de418fe8fa741f10ece50a642762a62a6a44d090ca44c7d234c924284cd848a7969325d0ee53936670fa0cca14c9c42a499968a694a994e89b33a1432e9eb58cb37a124dd1f4cc6c99932196230dc9b53c44a094e1bca71c4994e9512194129cce47d1d48e130720ea3) (br 93 (k 6 14 0x11311353d5229e44aa502678f64b93e1ed3a08c37538448a64f8f69d284bd61a3c1869d4790653d334f94f0dcc353c445cc37538b9d3e8630c8f3b83da8647d3d06a3) (br 97 (k 6 14 0x1372168f41c19341ca614cf635a3c3ca8d3a0d68f28c5d4a83f23c5313f7308d3241c44a8c99648298c635a3c9950a9c4446153946bd) (br 83 (k 8 20 0xbd1429921491a964bb2c32d73b19067b0f231ad647a8c41ccb91a3a4e4cd889618b820cb61d996518f6244a68f2ca42a6bad29659ccd238cd51551a1d544c98c91a2ea5a793348d4b247312228bdcc2449d215420bece66d8f8e50d731dc4097b070de8f99e178c60bd074794b4fd997f27c336aa3c94a47d8f162302f3caaa5288390a4f9e49cace61c1f55294a5dae9f772861799e4f866c4507133c3a971d14b96a8b0d48cb9a4709a79074248ea728fa234fcf8cb05b214cf0bee665c8d0b1970d446c63717a5499a1787564ca922351334f22228aa835110d3c9221793e75336aa45d4a9b) (k 7 12 0xa7b2c7741c3ca12339329b1328f27c4c961226b1cf489c1c5a63e2647b67889e35a73fd3c8947837d3d33424a7c1c67a653e2944f94a8f2143f8862badf072a20ea1e994daa465a869b91e8393333d52a311e2aa52b2d070e6359128f5492a4d85298a4ac25072a4715090b5bc4dccd46bd))))) (br 81 (k 6 12 0x28f430ad4ba8ecb18a86902a71526694b47adea28e6558c929cc52f4b114e47adec38a8ad2f4c3888549025691e67d4539426470712e8399e4789741c994d8a9a3d071dc9f2666f0f) (k 8 16 0x27f071674793e53a1e43d96b113655b44ad26e1fc7b55d17678cb2b5074dd4ec913622e8f47d5333eabcdd4e87af441d094cd0f4f89f1fd865588f2a48519c2250aad0fe9b855c74bcc568b0728ad7ae69bc5d4e45d0927c16d0a54a9d9ecd1626895a5e84319c790ab539a261c1d1743c83a1e61a7c2ad4e8bb3d9a9108146d92212cb15122a8ed9d96cf5594122a32a6aa74dc9bc5d1b43d7a14ecf46d072f56297136539562ada2479620ad61a9c48a8b070a92b54f1713f0f66a74344c32254f0ce2a65a4eab54e8d89d204a798628a9dd3d4344c9ccdd2e8f4451b8b9170fa849a28bc4c25e268bdfd7311f6712e8bd0c8bc7d9e23c9f44e1ebb))))
(br 103
(br 84 (k 8 18 0x7d424d10b13e92a990b589a9e8fc6c41d093e8771acaf4c96a850fa91a6a44d1f50d075aa3c5696a29a86b397325cab4ee2629a64c4cd61ae5612ea7a870b4ed2b5392343c689325aa12ab4ad3b83a8c639625790746d929a864a6a40a9d131929ac1d467b1020fa434ba46b129dc54a2d5495aab350f23989143a94953269d92bb3ad53216c330b7732ce95c8d4b518919a298a8f6747c2acef13478408f6b5154954d55ab30b3a3992919024b66a4351b23cab1233262a45d4a9aea4be54cb32bcafd1491c6c8f20e4b893d168e918a3515419aaaea21677357c294732059256a5d2309796963218779f848912295a26b57aaece46c84aac8f435422d68b9a345169bcad668c361ecb0b39390e638b332cad1029aa3cb632d5f23d351991f4accb9183ba3d568790f46e2ebb) (br 90 (br 132 (k 7 14 0x14111e50ace59cf48396695d152d12ba29419ea5a3914b4eca159d5f5ce8a47d1396883966b98fc5929e7a81050d1549506565169652e364ad1333557472e6afa82505c136862b89024acd15251f45e8a4e42c902a4a667b5914650455c7d1b45e8a28e5aa5256a794f9684cd263b23) (k 8 16 0xa4a47a125ad0a9455d1c9ea5aaac44b1956578c729d1f96a7f35342a3aca889b1685619a9a22cd0b21659a3e95c6c59abd3fa491115e96a7f3524688b449aa825d54196d273229f2d14996a2b39c4989595ad6851128e88d26d249068d8caf2573f9cd64968969748dd1caaa7aa5354aaa8e96d0452a8f651ab359c8430c4552bccd26b75ac9642ae722ad5e554a5156afa28832ccab2beea09e2d95eb34aca344e7e2c2506629ec557547452a8e50a77458d8ccd851115558733711668fa9f491673996a6429779585719aa625e5354768a2973551511aca7a668345aa46eeab0cf51112aa28da9ec76d210f59222356b271106598e29914b2bd3f4ecbb2ba37798a96114646e22a394b699685da969da56d522e919ab5311e87d143d94f95976c71668f8f6a5a767346e7279)) (br 102 (k 7 13 0x2aca128cb124652992224c93ed0485a564448f3d96648c491642cd64c955a9ca28914b54520ea3a236934911bc8b21562458ea9a1a59ac87555545154954488f4451b3cb0c5298a509123d88f428a1314a58d93d8388510b2d4f49ea955b092365da1f17) (br 99 (k 8 17 0x53aacbb2928d8a290a8d95e9914ad49e49aa2442a8b49a888e9542666a8ed173213351c691d446d291099b1851a88c313375133bd344f246d6743e8a314955171a18a4aabd1b14a228b2689e47a248a2a44c226aa1314d14f4da2eca0d354542ce44c8a531546324f61ec62264911ec7a1d4c524852da4c92a8a1344c536853aacbb42cb448902428922c8594a98a0b257a84c5ac851d45874b51b156af4c89927ca145caf29cbb64c541c62aa28ab2bdaa3a93208151a0e4cc554550891629452659248d5f25c50aac1f4d63b96650aed4b09) (br 93 (k 7 14 0x32496a728a9f411e408f6a32bcab4891a5886956b4462d1347d2b509aa1228f5892d56b0c122835068a284d52c4c98a93987c5c342aca9a46d151540a4632ca352945435aa23e50a94b328a96a7a8124f23568972248d1755948da2234652959309) (br 75 (k 7 15 0x2ac194ee1d986219563d8e643b2c6892a14a48a2ad161d4142517659ac0f655b454f50517658a7430d506c7b65a3e39a1a8329c226b3a16c3314ad478d6418c9294c52b596324c52b686434cb2054ea3) (k 8 14 0x28659a64a10ea62a8c519123459229e8fa5651b555310f1b23e727914e46939145658f6399e4b3166614c8994a85e58653a84b4ac4953441b49f254813c86d248c29914e68b25471507f29d3229c8d56912508ab20d4a3246895b455942ad4268c546195e56b5442d1a3e932c528a96a7a4f52d3ca95470920e3455a5390729d8a32c659cc7b15ca31969d8f70d035a64c52859639946d511765c6c28a6b28c954c83194a6b28e12ab57a1434495265865394a23c4922452c255a236d1284ad598a75898a4d4a520c9d8771fcb10968765834b448d2c50651b54572cc47d23a3a4e8bc6c29535254e22549f4d69ab1aad5e91)))))))
(br 99
(br 135
(k 8 17 0x4f90e6b4ac4c94e95a261ad0b62d7f44d1e83a6c13eaf999672bd4ea5a56555312648f14e99c1d2b4d9ec4c95e26d6b59d1342e666297a1ed0b08c3da6d2753a8c4c9371ed1e132b529c85a8d3613951a225a9ac88a9e564d51559c9994e9b2922ddacb3cae0e28c8f21d0726cbd29b2b89b0c4fa2e266b5a949f13a9945d5220496a62348ea4cc2d1713a6691e7b0a908699399bc02c7b41e4e9f538224de47a9437a64436664c9ec53c5c83a7d5e5eb2ca6a8a5a8a6ce49c99a6922a89324a94e813ecb44d37aace53150d4d434ccda4cd0d126d96a1a6e95d14f212b26d466ab0d3328ad1a8893d0d3711f1326f1107b27e6668b2e5abb)
(br 168
(br 154 (k 7 15 0x6aa4e89a7499d351511347d114e90730a8a166a31bd22275312862a25693a269d51448c56b2990da5eab22a8a31bc518de995653aa28612762b7913753d074ad3149d1f4ea8a96d2417ac353aee4ac7e585494ad1f35a8f392c2a689d8889d4c8993ca8a1369996b24a486a5d5b12e86493ea74cec229d479ca9a51d310de8128d32a9) (br 158 (k 7 18 0x6b1fc89cccbb42c312b0c5555249091a84aaa532a69aa534d59ca926f29a4c915c4a7245555516d66a9744a8c4e3c998aa8a5d454a6f89aa9aaa6a0442e4e8d93989a942a4b5ac2bab06afade83c9c1fca74cd3d31c49aa294d5a49894ce7323132624929c92342513a690b167234e5156aa8b5909930cb357d3750eb213a66d3c44b0d39c495f4de9311) (br 162 (k 7 16 0x2e3554dd412aaa0de44cd52aa9a2475313cda49ba3ecda3ac8a83092828fa92989493449b53e1283a1695a4ea51aab09414ced247531bc94f5c495cdd91506134723adcad284a168daea52a4ecd99ba0a5a58549afdacb091ba69413453342859a956b55532c91694ac95a0eb4d063e8aa4f59) (br 138 (k 8 15 0x5a46f4dd2d2c24c9aa9cc8d5913311324618fabc94e688953453212a50933235a56584889a6511648aab0ec3654ac93264a734f28e64c24b4a7221592d1e188c23fa330ecaacb672ab71a796d2e34f4d8c962547444bfada89d670a255855c4a983911616c22649d204c4a3ab2b25a375109a1a6ec595e345094deee27caf62d4e344b35858652caaa97434dd1f2d6c588527d7655a9caaa9691b2e9e53d393173783e3c89a8eaa8a1a3f4f4c8fa336c9b1691d54bb5388148c91a5aaad1d396892357e12572865e4d54e569a78b2d3d9dd49235acb5d3ca7da71651f2a29f2351cc95ae1228c9941c65a37472376b8985551cb5d9d7950eb341) (k 8 15 0x12b26eb6a5689a8c95dfd53137132c989a363263e6ab1e55d6d4ad6391d0461cc44c852344bd248b26690742c70d37c4c8d1f54af2137073359247c58f13239ca92224c95249913ac336b3988891a72b2d3e63550894a942628d1167495e4cc91279265222f4cd344990ba4ca55a5095a3e57c8d7a4a932d531a2a99ac5594a69935f84841eea850924c90ba52caafa47951148391255156b2a5462575a7841a9ec2999a24c88a4ad55531d29e4c94e6891d46d1f51c93a836b32511b2941344aa594ea5044ca82a6a72d1189505329ca234f352b6d941324da851fa79135b6824e54d68e154a169324c3c49235dd3288a729bd3c324554e57a4cd5361147a7987852c28ea72d1aa8792656b4cd8b2d)))))
(br 58
(br 156 (k 7 20 0x57e9e98ab28f14b5a55fa7a6295ac36b16a5ec4cd113bbd246aceb4b0ad22849dbae959d16357da1ba89ba9d474ceb246ed2b0cf4ac9aa8895944599164d18aa836d26eb4abe2d4d1244952f62b6508fdacd6332b0dacf629723454c1a9e53c45134d8d1165492f59755222378b52c94747dc136884e0d471646929ca147d7a47d09a4cb40eecbaaac28384ba9c8bddcc351e9e32e268f9655865735) (k 8 18 0x13d474a4932099accd51d4f4f2b510da4a829e8995aa7498a824c63a9e89eab242a22989e56b6916a348b2122bd29c85294cd44844d3a49226b51b4329369ea262ea453216a4dd8453a662156a61da4893c83c892a3444710f299215932d05aab24913a6a984bcab2914cad209688da4d22f4a717a66942cc932af448491364cabcbd2224c86e68a9c4aacd93151835bf0ad69473255f50eca51f2a12424d1c21189bab0a626dad6b2a5d2ca52a8e710bd2754aa3d04baa644cd64565475ed867a1ab855956d8684930a5d264d5a489b42c519ec85a64b59495294991b2e5a50d472be9693349147b4cf63b09))
(br 102
(k 8 19 0x41aed0b152509224e844a849d2a9151286ab2a8a2252a13ab32548926d4a6287b514953154ea3106629565791347c838d94e852925263a8aa7a1e4c996c444f90251a5622a88dcc2920556624814d8a71373347d87070a9244893794eac8a7314a32be8e889491a4912742bcfe4eaa50955891224f61525559465214c54084494684a74a12bcb343899af2795242750e40c248f8b2892a54acb059b2ca70895087e59aecde29d1b2ecf624e89896bb18ca320d4b29e9ba0e7b1cc9b4f94710d1f2244eaed0e2d644a9c9babe91aed4b07e9b1763c9124ec6d868f)
(br 80
(br 156 (k 7 12 0x9b2f451a1c9f212ab0d6a3a3e28d76c31661dd3d41ca6cacd62ad8a16a42a94ab30d76592222aa6b9aa462ad234e89b294c32ac9f5d8cb3f94f26e8e41d45536677708727cd61ae3e26d333f9cc6591e599325e86b1cd3e2658641ccb26556a7) (k 8 18 0x23d079aa3a794f549264a91635d6829e9274752b4353d4c4f23489144932a499219286a3a8510e559925d53553452923250a1078ed554d4c5410d53d115852eaa6d143490e47a55521ad8ea7a792a56b69055248854453a578624884299c88c6cafb4af20cbbaa226a92257a37693488d95ea327437a2e8564887236a325421c9522a3a852ea8d975524cc54244a51564fa1453d3d26d0226d3e438b5619e6d22c829cc547da4d22154d06aa288a5053329d0aa6da5892d5521f541146a74ccc32d69206aa30fa8564888925151b4794ccb4838bb42c8a98acb19c9ec6c21caa1286a4a98aa323a9ec1cba283755e7621416862b754356d474a0cf559524c52482551e5199652cf4629472d477120ba52d15ad4552d2b33d0a59ea5b89388658ce47992a52569a1b54d1e53309))
(br 179 (br 36 (k 7 15 0x5058508121cc92aa8f551942c68f215524f636578f24cab2b52745e840aa49d324bd42885228ca326ca2656a5258b2d0a72747141c995a946475aa62c24a7a8e5ad2351c5eb24a3993692d6a3d96828e941624c944465da6aa53e7a2a51b314b527662acc54958b2aaa912149d2d4c55589d29a993d84cad488a9a9d4385984a9d2d4c5265aa32c8f29d7a3558739) (br 14 (k 8 16 0x186bb0c3448c33b88aaad2a62cac2d6ab9591d4f50c559771f0b54b556619762acc325c8f1306ab44636ed56cd857ccd47b5837a8c4f5d96f1a2b5d1c6aaed39958bb18c96aae26152998fa0c61b16b5857c5527514b50a38a96a9d55c1c54a664ea82122448f2a53149d2a4af8488aaac55a94a968844abcab2a532cb1224eb5a548da1170a27495314bbb085e264d5294a1a74bb9e8b5d151d535159585d274b5354a5265a2b31392bcf61bcaf10a1ec6ea78e68110a4aaf4c35190b4acab4c87b2ac6f47c4f2bd96a7) (br 25 (k 8 17 0x2decb2ec8d96b4acb33585197a6294f4d15e451c4b36589d28cd5294c95d9bc5395e294a92f4cda9c53a747165a568d8af5dd2712d6629d2b46d4632c8f28d767b068a3c8535899216562ccf639946354a321451a3d76212a09a2a53549714aa32129d2de47a3e3da644caccbd65a1cb18b1ad28aa452d274a96889d4b6664ac44b2d1320d072cd3216459a64a941d6a13a9932d4eab11e3592e3f94546ca2cb56962d0e1b8ab3992d5151b4ceee212cb23c425595a67a4f68ab393ac70b1aa2eca7849326497a237455d53a254991aa9d2f67296883a3d6ac3) (k 8 16 0x4acab30c8fa0cb314e618795256b112225d11b54855b452a6493a20c9529d7a44c4893ab3528a52ad8aa31068d877224f60fd13123549468730d761dcd1196168f0c611e44a951514ac5378918de4ba94f60ba51aa44ea2a895582aa45151569d438895eb2c3c95e23d4a5596a2d66f42cc32ac30caba2a9b912a68595661d7c61cdc30e1244d04d61665054b091e484a22baa74b529b3910255913152890b2aede2d6aad50a7254873bb56cd8ca449155ac389666f1ec918de59a1d961532d0c3279469d2bd5616a849dd3d194d18590b13d9ca5a8ae26369919651b562bf7b35b16b5a5628c976186aa54c3104b5264a316a9ca755707)))) (br 36 (br 223 (k 7 13 0x214b4b12a0a92326ca9a98b2d2b22766a4d4c596a7b3913a648aa62c2498a7a4c682b68855bd07b4853a76b315146329752bd1b1e56a4e8a3a4688a747946caf16455a9e7229cb3032aa455ba99cb6aaad594e9d2a71b8a84ec545513ad523ab53161393) (k 8 17 0x15e8519420e42aa499b195e3c93d8db1ab5292c4a7a9d22291a3e2dabaccd836866aa3883a5735b2a3646e9a17a53ad4d59ece45491229d1f23cbb5ad2b152c58ab750c9566ea99eac54a7264932ace64ce28695d649cd3d5355d6d175d6d553a51d6d4f5538dc54ac8b522499274bd154659ea922754986a3a246d5a6c244c541429591174ad134451f4e88fa0ea5a758a22688a3e9d4888728d525ecd53d9c8a72acc92f45e90288993651325e9933513299b165a21559224c50a341d526498a4c91248899567326714fa0a7a8ea631b13223d135e98a64cb498a82133355051162595b090d506b29d8a891204993249d154598815e93ad531613a9)) (k 7 13 0x216ab30c5597651a9c6194e6b146831763d94612ebba7a3c8d89f294a75d8bb42c9946d871f14e51a1a9b88f4b88712caf5ff36a68af30c4b9044bb463eb30d523d76265095594f30e3713106598a7a0d3729cb355a1743212b1a3644d1bcd939a6cacaf84f98b091fcaf55a5707))))))))
(br 93
(br 97 (k 7 12 0x8f26a64a2214d8b59d1f26d134bc5c5644495b134788f4f80dc879ba3d7328cad4da570f167c589ba3ca623d0f35ae62d68f2b51b8f86a9dc6721e56af04893ad10d69f2f51e18a85ace95c3d46103454d55aa7) (k 8 17 0x5554128a4edcc47e1c4e91eb7a1b2321a3da5c4194e469625144e9423f8a75291b0d23cb13d843522a28ff09246d129d0e05f52962912348926c9711b4352253d4a4ba1c4b8972b94f43e1c8ea1aa7379091aa6f4fabc2cd09246d14386a94286957a9a5d3e1024ea1b9b54c8691f871574cea7230f64eaa69753c7c5fcd5455759a8571ec6312e7723640a266f14aa9a364093a8715e8f0dea7b390923ca72bc9d12f1b508a746d9b1707b4b89749d232230b0be3bb0e93a7e6624e9f34557b586f18c9f0f68580cd3b73113434fc9c85b0e4350b93e7ca88dc8693a9b0f6434deaf538a189b2bd1f450a532535a2a744c68a815bc9cb562f0f))
(br 89
(k 7 17 0x9d92e8dc5ccd0959a24ba750d4c89d4dcd15683f92abd9ac3b11a4acad3b6a91e0ec7f47e36af11e4b8954ca9c156a2c9c7353a2e09db394266d141d5324193e6291a508832353a6d0470f28d25c834e89920ca5234a13361a34483235ab3309f4e9fc0fe4f9ac7725d868b8f643a3691099295a28f5791b08f2747b8bac61ee4ea729437abd5221c3b94e15c7f29d0e2646f4fabd46cb)
(br 87
(br 101 (br 84 (k 8 19 0x652168e91a6aab45c4289a4c9bc379567b0f61f8962b8de8bb2443d3a2855686a7c1b89f48a1ea509f1be8a2469db09423988d2949f2861a47a36791233d8de4d46f5589d2ad0d4f89143d4a171924f94a28e91a6aab45c6f1ec4ea7c25ad230b24a292287a94d6250ae479424494e2364524687d349aa8e9194a9d0a741cf642906c9358cc214a5b39330dc6d0e933077522ac371b4661ccab46ea2248c5b3a6b16449ca7a2d0d311cc68c361e41099ad2454df4748ca5b38a6d149d4361eb10caa686aaa8aa91a2a5295acd) (br 104 (k 8 18 0xa514d64a2252a749ea5aa689d264b12151f611324b922528be324a58799a51cc90f631a954d4e89d168afd450f1d9473249d248a528e9d2b893a1f5951ca547d14455222286d4c962454ca992a6d153a2454a66aac4e50a4e91f4e53d45d1d43e8a2d6a3a46991646924688ce5698a94d2b485274a584b541e4a53268a3265a66ad219b45aca125a69b0d14a3f8ab20d4ba3835d9c52922ab4ba4e6192767d4791a2f1b) (br 79 (k 7 14 0x11f45d092be30d1715e1e669434528a517162b888914754573a22e84a74572c58a51e864d6ab61115554a143d4d07e72b48912aa95c3d49a284ea9a990da79a88a584b540774c85284a74c5a888d244be5099aab0de2f250a83454b532284cd61a130d) (br 54 (k 8 16 0x284b1228eac504c9144ca35565bd3a51e361d4b8a36c31508f3add447a93652d2d6a92c2acb3d06b51e3647c745050f5c51d545c16b62ad508390e8ba4f6b258994cc9cb0c87a384521cde23565475924e5090f2c9ea87121287e08c9a4d1458e1e132d8a82584d529a76a2546ea544911d4c52846294248aa3593262a35487a2ece98a47d844ae1f459c83cb253996cd43368265c8f6193f1e66626491274a149e130d) (br 44 (k 6 12 0x2cebfa928f89929ee6cb99451e36479aa55d3d2b0c532956425ab070b3a1e6698a6523e8a33556455752832d14a648eb093361a122a52c4cd8d885244b38fe62c24b3c547543daa77) (k 8 18 0xc6bc9e569424c914a6a8989dc3a14a479433d5153a1463fa1c321548514e7714a88a74764249dd28acc2539a6945476f25349d189934914e2b90ecba8e28a99424793282b8fe87b9882426564d8a7504c342533282454cd9984b20e1261dcc29d0f972666194d5161266dfc51515476132b3bc340f661a2f0f4cd3a13a635468a43c1e51fbcab2a4913511aa4790f47e8a55ce5220ca275633aa6479225393265a1a448a644ae1a47a62629de2b35156379062c4ad296d21fef620ca11fc37a1a9a9245f3368a1bc47b0d17878669fcaaa6a3361b3306f294d63c86f2ac835899a2fd143d91e37a1a6ac3cee4503bd6486a94c94d68a564959361866b3bc3496a728aa8b354883b95ca7518ab32e4dc36664f)))))) (br 83 (k 6 8 0x9d23d1f13ab59ec1933735ae62f69f4b086c466e25ecea7cec9b8e64d46f444d12553a2654d4461b2b) (k 8 18 0x4dc46b7a3c9b8ec3f94c3261da471b084a46219de6f7b5ad4bd180fe8f9bc6d6b29d1d7313188896aca4610d889933b2ad233b88fa39ad330f647843a2e6b32523a58c948c3590eabc583dddd6751ed606fdd9371bf46a59574762cc98dc7c55896919370ec7b218fe1dc56ace3ba1c91d1c318f2a3cdcd65dd970631e4d63fcdc3bd1ca61133705c3f99c218fe772f9451ecad46ca8ad3470276a8f656a36878fcac3591ed18a8ad284a2a59ec21bd23b791543e8a6b0e647a8a5368ed622a87b54ab10fb5d1537dd9414f54522a37a6a649338893391aaf1611eabbd848edf7b4cd1f28acba668f92368edf6b3d8a0a93836fd4533a51716b398b6f65ca0a6e91d1c6a89a99b73a2c7e561499bc44c5a8b6b564c96fd9722264cce7707)))
(br 85 (k 6 14 0xcb2d442546198a32f94206b18aa4852444318a8fc249d4b862c259a25c912750e23c9109f51a749713ab561c1cb4949344922c84890a33966b232e126496aa7) (br 97 (k 8 16 0x274738f94247a7c8ea8b070688ce9d1ce0e869454349d65931568878de91b2c7b47a9c83883d15374348f2b54eb12169589b25c4b8d68f59d1347e2e9393b42cad44c4792e9b4ae1e49d0f2233b4ac39899526d62589ec5a768f14747a6c5149d16e124c8f21e656c59368713684a769783ad43592354d96a7945b9835a173751d6749ccb102478d1206c298a1a3473b3474b42e6e274592f4814dee62247b42ece5150d95a9c42e6e95a268710b9bae6b3a26978782391247b2c1ad0b9b90f2b4f84b94e43a056f2ea84d1431656c59369dcdc9da8ebda6e958811e4953454e43a749da3e0ea3) (k 7 18 0x7b234811a249d1f0bc3f1bd4e1bca143e2e25c6f83b2486a36bd2c41e4b12aa42c2c3f1bd4e12e7b15c6f839fc3ca0c838f258a6c5855a43c5f12c4e902ad359510d65386e3fc3cf25e88693b0f58a7c8b94e878539a28bc3d628f10e08f37a9c85896978793e20462a760ea322e439468384ea7c4894639a1ab15390729a9f595232955247d1743c4ea9d6146d5acd)))))))))
(br 156
(br 154
(br 109
(k 8 17 0x146579a6914b46192a579a65d9e467946a90a3a7ecb56d4347cd757952585116991343d6128d115d8a362a748984ea8ca96b81e51e8aa46a32a60e2a4ad34cbb67d4ca18af23cbb314cb8f9ae6791f87a0e518cb33cc52eca314654c1e2a23caf34cbb8cd14a394e8f865aa4d383aac0eea720c67aa44fb1448ea6a0a9454ca53ca85322acaf30cbb2f4e229ca52a4539526197b073d8a126ca9295074791f45ca707c7754d964ccaf13a8caecab2f6221e4af4552d48d46c7)
(br 137
(k 8 20 0x51c2b59ea3c9ca3c3c69c1d1716149d1111e3f90e939aec5a8d86599522b57641d7b43da61aec365a746197a2c4bd69996549766522e4fd9e7307b4f90e5195230e47c1d2735d865d8c35ed9628cad30c9395a52d1e83ad4bb67d4c1dd1f2ccbb34d3e43cbb34e4e8b89f94b4ee8e23e2e93ad49115abb21ea39752d53f93a8d9e09928516b51469d069b08ca8cae6bb6bb5423d8669848a5aa334ca967c41da696ad59e8faac54cb9936b0a32cfd1d3e196add1dae196a5d1d1e25727678a191956e8e9f34d55147aec9e9e2ecc334c244d726ca12f586a30c35199c254bd619c46aa3ca599e95a64cb8794b4ad4353d5d60ca7b0c5599e21aa353838651dd4f23ccb8f8a7d2cbfa6ca7a3ecb2ee2ec7)
(br 165
(k 7 17 0x45d4741cd734c43d9e0b3cf92e65ae6a7c4483a9e59b3e2e9194f445176195ba3b1c2334f67a7699a8e35ccb34e7e638cf88865d3d5550e1e19669c44610a5264958c95acf8b95b91a56d508cb3d3330e9ea388cd1d33839499d8a7b0ccb16b8cb3e1e30cc732c50e32c29ae55e0ea7b3e2e41e574513b48e0ea3a7eab11943d2d6b846515afde5335060e4fcc743d49b9aab53)
(br 172 (k 7 15 0x16da7b3c61d9e4da9f0f4cd3b4fd5b18b675434ec62d436ab3e1ea0cac282c357cd733cd331e2b0729e66585676562acd30f255b1c5155329d865890e55abe9da760f2715b54cbfd864e5561e958ab282c754e0e9fc8c504c34ccbb0c3a1e8755c9767a4e6bad45ab4daa2d49d10762d8653d0767a467913265a1d8e5053343e8b1f1968399e26d6b2eccb21d8e5068b17) (br 88 (br 207 (k 6 11 0x23d532b4a32a65595257b3ca995623d5ec523e95b54bd2cc23cad67aec28cf6124a143d36ad824b5576d7) (br 214 (k 6 10 0xbb34c47b3cab24695a3253d438bd74ae947b50fc2ad9e5997669a0e972b412d2728d3a43d4f49ea628d56c3) (br 221 (k 6 13 0x2d49d2f4a923e878de3da468bb2cab2cc48d176b956bb0798385ec3d465db0c4e8e6a9956514ab4fe0e5691743d536ab4ca1891aeb614783ca8c9134ca1a56b56a8b51fd7b28d56cf) (br 228 (k 6 11 0x1073bb2c65a74b522ebb20e47d173bb0c3ba8a1dcb56ab5c579a66a97559976355076b887a752d65c9c8789d2ad458393b6ba8c9d879244b56a86aa5ab528aa3478b54b483a4556cf) (k 8 17 0x514ab28ca291ecf14565946a9156b511f5799e5ab543ca2a4b96ac52f4b322ea9a3e354ab2b59ebb13a4789d518ad957072649b47d6a5db0c5d8a3265195aa5a8a95351552d72d62761e27541a295235ca741d6ad318a679965694620e8fb0cc52bcbd2ccbb35ca2b2d1e146c320ebf8ee48d46cb15ad34e849b5d2b47cb313b6ba56bb0b9a9317578af67946cb13687996d36a88fa5683b3ca72cc83b4c8fb2cbb55893a8e9dc1d334b50f456a7831ae65891a2ecb146c319656b4d3a19ecb23cad28e8a176d72cd2b47c48d155793a51b2c59b4daa49d074fcbb5590735d0fa997b43c45d9628d8643cb569a74519764596628d9643cb569b546b8d787d4c8faac5055f8fa1e5062e116791b4b58cd16ebd7))))) (br 81 (k 8 17 0x13b1ae57ccc53a0e51ccf65c3c679573f18f2d063d4e4faee43b0ccf8793b83cacad9ae2ac8f33cd731d41838a7cae1f271ae6399e9fc8ca18cf56e0e53d6d56e22282b5d1d3f0c351ec2b5d3c2a69f6d56e2a2d665a8667c3c55cfe322b6b5c9d6d5dd0f4fe477528e6bd8f9393b51d4387aae2ac7b10f49cd75cd3aa295663b0d41a7a7fc903594e4da56c38784eb0cbd23c61aad45838b529c87a46c332ca92cc61aedae54c87a4e91a56d520ea1a56ab6788ca56919e495aa51524e95a3291a7487a569199ca7cb58fbb25653ccb4ad438798356cadaab2393847956c32bcd721ea1a5691b1ca7b2e0e33d2741cd79feb4a9a8a41ca74e95633d5e0e2c354d45274ab2bd8a6a97a51d6633d7616ad5246c52cc4e91696b0cbb6b90f4552b48d870f28ca477528f2d20e8aa3291abd8f9f) (k 6 13 0x2ce8aa99564458a5ead41667b56c9b3cb1c31d32d70d5599868394e18e55a64464614ca3cad5ab4d150d226ca72bcc52ccd534cf29d1666b9076795aa9)))))))
(br 139
(br 138
(k 8 15 0x6db7eaf18f5f126b5d3ccf0b55989d619a2629b66784d9a29521cdb63a646289b8da142d5866299e36d8e1b7434f5312ccb18dbafcdca59629ed3d678da3c679a65d8db33d1e4f48da54db638d12553a236c72ecc3a9c445e98e619b634cd131458b3cc30de9eb1c54b6e3630cdb23cc78f8c799c1c1956523d31a28a3941a2abe3611bd69b5c1236a2b4599162a94eaa6275535151b5d94543da621c5eb6d8ecb02ea4785664a7964d12f69633d4717523588bea22d126e68964a7af67ad5)
(br 162
(br 172 (k 5 10 0x1271b6a5cdd1f286a985798ed1576663463ecb16a62996852be8fa6e8f15e47da707) (br 160 (k 6 12 0x11b26e8e52afa4eece9528ebe9475f4d633cc72554a31cbb4b11e659a223cd1715b367d75378c32e92652ac40deaf659ae679866998e46d76db) (br 190 (k 7 13 0x34cd130c4e9a668b2c699a25a93a35d5233c498bac3b38c3236c7cf8d32a4d52b51bc1a5455d6b4cc6bb02c68b753a4865d9553549575ad53c29b16158d68cf45995254d8e354ad2cda6354ad3448f9af47618a7c6d9e152a55ad974b067abcd331cc52ec5a4cfba8cc57bb8bb3151a31cbb316ca31ca12ecad31586db) (k 8 16 0x33cb321e4ba8ec3236d31666b9b6a9236bb14287b1ca5a7a6d8b52756218baa27f8236c454f55327cb1a48cb2ecc7548992b52aa52be292c29aca1d74ad46c5db594b5ec9ba1f857059926f5da393d2c46297663965c1163492554ad52ceb4a6e878c3344c52ccbb35ccf31d2612acf314a9344bb152cb31d4a4ecb0ad2b6af2bdd2c5ee973da39434ec69d9c32ecebac3c699968d98f4bb5857a1ecb33cd330cc515abb32687b1db7651776d8b130cba5dc9f2c5492554a12aa56a842b82951b4bdaf35d2a68e13f9b5dd1b12aaeb56d636e765acafa1e9bd9c5aecf832beb4a6e355378796bc1ac44a8daa4ad65298e54d2c5498e5db6c68569bdb62c1adabacf6cbc51696da7a0e68db4ca915abb31cba36c5aac495528950de52ac4c2cf5aa2556b17bb3d1c54ac58326e87b6c8cabe9bcf6cbb9))))
(br 158 (k 8 14 0x33cd331c56a74698bd1958e5d82cd8e699d53a2a6c72b4b32c553750a92ee36a98d32ed599b847996a93458e2a4152c7369948a2f4b12b4eb651662553a13265b1da23455e5e9762cd5254d37444ab551ae32cdb2b576679532eb6527c4e93e752858ea526ea1a9e678c72743dcdd1b8888dc44ba31cc333c21d765798e5994f6199f1b4783db1c8db0ca7b4ccf26e5d12351c8b46d866999e718389f34c69abc61acc8d9376993a52b5cba9a65797b21cf6b599f57d4fa593153e36c714f8d88f1cd1b35ea6cf4c8c32ecd1236cf56ad4c6aba438b69b8912c4ad0eaa12941065921d22651132c4b2aea656a0c62c9a22d90e9ba44aa13252ad4c216b54d4748d11ae9145b5655aaea68511ae964d115e52a54f2189b5aa6a38c791a235d5f4489323486958d246598ed115a58a553ad5) (br 178 (k 6 11 0x8fa1e93b1d612fea191e564c336e0f3726ea5a26d50d336cbb9b8624b15a9777559cdb8d899226acad58e4ddab5d) (br 182 (k 5 10 0x36c7944d590ea5e95a58ac3752d4c51623ca26d50529529dbe94b44dab55) (br 186 (k 8 15 0x274ad2c41b4614c95ab518a679a636cc3314b344d8e44c872c56a750956396612a9d57857a74da2a95a5d8af2ed8a8488d9368395aa1445495adf446d61429075aaf4274d34aa2629f4750562d50c336d079b829532689e46120e5dad6b5098a652a5289250aa58e3144994ab52653a20ec72750a26cd12be9ba3f07478a509952d8e2f5493466eb5024ab2daeec69c1e6e47aa685292688af2ccdb4aa762226636cd32ee1e9d5a499d4c899b6c76585ed2cae97b130f2428af4ea55ab55) (br 190 (k 7 13 0xd32f5131866b9374ce26d51136a88255067ad6267504a20e146a9e45d96ac509b93ac35a97a8999e274d56998e950c74dc8f5ad644e98adb0b536d079b8c336cbb4e88399edb6387726cd118f074788f31c58d6adecdc688d1314db4aa762215e5d98a52a9254a745d9535313aaeb1d9617b132544e96a5ed2dab55) (k 8 15 0x113254bbb129ba27a51a54cac5591b689962daab2c50ad5ccd0d854fb393789b544691ea086194e67ad4cb2965e996d32eea630cd336cbb41e6e36c664bdaca266d95924efc65932cb8a9d2cdb83936a1196a5c3d8e25488d2c4dac3136ad5489962ac88997ba15658a4474a1a65e98667977534dc2d3073477e50a1ec72c24d9a247e0e8f2a6cb0b56d58e4e9979bc46ab9d36a89962ac97a6291a2e7235051144daa17669d4c9d12a89b546d9aa87b1eab8d14fb3a2626e5ee85b651cdba0a22ac8c3574839965dd4cc735465f7665efe36e0f3716b89865d4d61acc9c9bc7eab85))))))))
(br 136
(br 99 (k 8 15 0x3db6c9f51c2ad4225445528ab629669930a8a9226294a244792952a4e89d4f69255445124851b69d596ba5ea9c4c6b29ea264f55944c8a2b251e275d45732a58ab28f132575952caecf4aca7b15368871aca3c4d195e94b1753da489ea331b27c47abc9d155499e52ab52aaba87a8a915114da07f4c9424515d52d3d3c9426d15e8d88cd75553ca54a58ba9ed256a2baaaa5515285aa2fa6aaab5d1aa38e6432d244f5aabaaaa5d69a8aa32954e891164a71c4611942bd1b465225aa557ac30933c855924a39e53a24ccf1650a0f6794a8a32ccab4c94a15523c7b29cf24ca5586d126e8389d264d11d4bd21495a7a89b54aca7a89ad6ba1b7876f4b6e6442dd49d8a81a2791852a42aa7753169b33) (k 8 15 0x15561a5aaf2d4bb2b289b4cac89da974f26c4dcdd2b355861594793695b0d7653c6193268a67376d8a3a7d4b36d970f1472ad6a2bc9f29c5353b48d3b7d09dbea2a8f18a9eaaa8acdc48d1e4cd3e87afe69d4d8607351d4d96246a3455b707047b0cc55a8b55d85acf5a627ab532851a6c7b36c18d866daee6e48d3b24ea7b0c57b6e3621cbd255131761e56b3d16a5ec549da4689d55aad720e93a7ea38cb35c9f93f255133baaea7a7b2b0912b6ba4aab2898d1ba84ad74adb2c9d196a8a6a9e91a1ca7a5c4ca9ed757c5a8d5519a74714689c9e36cf))
(br 157
(k 8 18 0x5854553d2d4c52b48c14dbca8e25d8b1367d4ba7947a19671b0cf8d8b5a6715575aab095ba281467b5da8e315b6a5c6ca4c669ed711ba7a566bd7c2c32353d194c5136bd5c29c8cd859e19e69c8cabcadaa466a60996db5e373f035d4657b0cbb36cd32b53a4b533a99434ae8a44cb15354552d234cd2b6ac3c84b0e15d89a96a2ad4ad2c63691a565488caaca7a871b5791b4ac5864699812e3b51e3d7f57caf8da57672475905a8deab61c978d8ab23c974ec4d8619e61c6d33237236b8a7afe9f9ae67c6ca91531543c9d44caeaab236dc1c11b51a46a3d742ae0f550af5aece8dd159e33d76146a2a366f1566aa5a8dc8d476191b6995d0d346ecf455884ac972a59e53d9c61accbbcf95b50cd741d45576b327)
(br 163
(br 160
(br 150
(k 4 8 0xa336d4b0c2dd69eadb06a5c6ca7ab753)
(br 174
(k 5 12 0x36d83137bab071b2ca16a69ad263b3d3f8da6f134cc42559479a29fc8c6bd69a1ab327)
(br 182 (k 4 7 0x3831f2cf07424d146533) (br 178 (k 6 13 0x15b236bbb26adae6bdafb1f4245dd5fb0b0aada861a2b9c4d09564b9afb458fc542cec9917996d59d5f68a164bd6757d84ac689c6527) (br 162 (br 147 (k 3 3 0x5ccabc7d59) (br 153 (k 2 2 0x46507) (br 140 (k 5 12 0x714458d3666cea9aaeb5e15b96d59d58460f32ceb0b7d) (br 138 (k 4 8 0xc2b6a68c7d69584c2e757d) (k 7 20 0x19f4f56c56d7bb38d3b1e65af3675ed83a5a9eb9aaeaf91b32ed20cbb3abea52ced5ba95b5cdb52ef9d5a575ac865d9d4f5e6fb1f11ec98ba9b6c735e37373566d8d3b67675655757e96ad96156d7d8da6f0723eb0afb09))))) (k 6 12 0x5cd534dc83d9d6118e6aed42d2abab31f4dd4fd48d15676a2a71b48d19b0df444efa47ccf23ed1bb891b3ec79d27e8fa3247eee5a51ba7865aae83c7eb385))))))
(k 7 17 0x175be9aab1ada93a3c4d1aab1aee939e4589b6d14fccf88f6a8c7b1a4ebbe855918a34e6e57d3f4dccf8d98e35c51b3cd319ea5946c743dab4d0d532ca36185cf0f595b4a35a9615f59d5b61268a671520e9886aaa633caf61d6d734dccb22ca7c39a231d2770d89566bb3d2a68da9b2d))
(br 166
(k 8 17 0xd52bead979176db2c483ead5ba7c6c8d8c383a133720e4f9ae9f86ab0aaad3d4b35d674fd9f1315f83cad334b427ebe2fa8db2cd32f48d93ebb0eeb4b1db628a2a58edb15263c4cb16b4d128a2a90a9567868d145e943751552d275871f18ea9967153519a630d8ecf19f9f55c7f0c3baaaa62d7c5598e8dabc55aa77f838355534f58f5f5fc4c84324cc51fd3363abca718e699b7079b8c512299aac6bb546bcdc629aa10e7b504c3354ee3559ec78f88db5d5729d534dc6aa6f1f9f82af2bacb02d554e1f23)
(br 169
(k 8 15 0x11b4fd5f55d3735433c7f53e3616383c6ebeaba7e9bc55332b32714ab5ab2179a7abf7567d838da2aa5ab699d14564954ccacc1d6735612aa567c4e4e8a9b75519e9f8a1a964e8acb42aa9ecdc93d7c566aa96a7b3f55dae262afcdd27638d72ce96c9cc755d9e2eaac95d4ceaa96b5c4b6ce56a9e1e15b478f3753442d4be9e6ebad5645fd0f33d2a43d4643db66fd7f4cd0faca9755175c7afeafabaacaaa99cf60f23)
(br 172 (k 8 18 0x2aa67abe57e0ea2c9c9fa6eafa8b2b1960eea7e64d16aafa9b8cb197773444ab3cdb20edaad2c6d7e8a6657d4dcce88b5d78345b2adb1f0a12c4b519e6d9b4456b4952f63f150d587a0e9ba624dd0743cc72fa9b9aa28ee64fd37b093618f094ce0e9512a310ea4e882289320c74eb54951aa3d3c8aa2ed0a5ab446aa6e4df824df0a5f51f43ee64a93783964428aa5aaf6aa5cd072fa6a8a3b9ac243d3683a54312f55dba8d513f6897b55586da1ae9bd7c9394f7f33c6bcfd079e8658d72f5aa63c7ca30d76aac33f0c32f5aa99c3e2b23) (br 160 (br 109 (k 6 11 0x196618cb639771f23eaf97d2866f1b23f330c732d1b8fa6e9f89fc6c63c7e0f150c78fa6e8aa2699d548daea4feca48eaaa2d7414b6bc6cc78fa7f2d) (br 145 (k 6 13 0x83d5449d5e67a7e2aaafbba8caaa7e8fdb467a3eb1c548fcb44cd3726f0751dd4614d52c283d557db390733d3f47eea8aa5433eba8aac54b) (br 103 (br 82 (k 4 7 0x11f20f1315246d19518a95892b453332d) (k 8 20 0x95a86a7aaaa2b072752cd761c95a8a8ca2b6757d3f1138a8d5aac7d5710793a8695a5a8aa3e4b51546d464b4b394345588a7c6d074fcaaa8b1fba9510b0daeceb1a875d5554f35c8aaaa95c1d1f4fe2641d4f28d3f24ea7a7e95a5a8a9458fd9ca7a566bab65755583a3e9fc4f8a6f27e1196aa8b6b2aece22b675888398eab30c30b5d5564e49ece6ba3f6b69e264fd575169620f1b22a46aacc755545c18516d6b152ebe2712a58a965d48fd156d11393a375d555aa5d463c556d16b5d5575a284b56b59d11b5d6d75d5b456cb5553a8e48faeaa594f29ec1c6d1f52d578a92706f93d9d4355eba2cf1f50d1524f13aadf48fa7e47d074fe9651955576262c6b5d3d5f4fd4557636958a7c6e5a93)) (k 6 11 0x47cb329cbb23ea7b1c34e0e5d8b5a554b6394b4fd7caa8899469f2bc6ba4f4f16289c7cde44d4b59d5753cd711ab4c7d2646c93d9cb152ebe2128da272722a25513aac7ed6c3)))) (br 190 (k 7 14 0x18a6ad9cb5b3269a12bbd5cabb6c5ae677526eb1abe6dd44838ab344d526d074a87741c839af334dcc0d5d46c1883a74c72ac83cddb62c30f47d07a5d546296a6adb46a8c73563e2c34b57d8154557878c79bc54b3adab58c735eaaa8863c9d6daf94967a964ce0f3d) (k 8 18 0x952c26a99683d55572ee55557b5a8c87ad6abac42c2c34ceaadb52c17a6ad7c57d0faeddd6baadd4aac54a5cb4aea6653b360cb29ebac0ac6b0aaacf5fed659c61b5ca732d33c7a0e9b8b0a92aac9ebf3d20e8f91f52c952baa5c1ccf49c3d986a34f58e2dabaa8cb152c55d4658c5431ccf244cb93cf5aa35c32e7a96c9d078d8ba9a26d8d1b3d54519626dd74afcf66f893125ad9f60d3318e9b9ab89312b5b06a336eaa1ab55b69551516d962546eb898a98924f6b9eee42bb774cc6dd7cb0a3f6baaa5a5755b5ad8f41d372aaa4abab1d7e7a8a90747c51b1caaa2a9eb5433e7f1b2aa254a32c4dbae95f9ecdf13ad)))))))))))
(br 86
(br 103
(br 106 (k 6 8 0x4d545146891a457a7a58a269914628a6d2044b9c63228aaed2c48cf4aea37134cad41772b49d0e48d2751a2709) (br 141 (k 8 20 0x84a3d1332ca128eb350cd78d3c58b2afaa994b4144517a1943ad95f0bf7316a55d0d662c596292a09931d5745aca51ae82a1cf60e2e69eaca529934189c9c516920a35aa3e7a2954211fa35e441c4bc5d1f8ba7a862c56653c5ac1e273b15d1de9eb9ab62a4b52867a254b52956665c8c5154259a86bfaee9fa9eababe2d4a5102b350e8ea6a232b08bd1551548a9668a2aa489a7a995acc4295666591e89840956b332d432868fa394750ebe24e8f44ccb12e9388749d1e959974319731a7cb4334a5524c92c4dba0a961626da974124ea5a135fa2aa624466d149755d07a68b552ca5d168f1f) (br 85 (k 6 14 0x1351149514348d14a32150924e838ee594a52cec3a3f4da084a89e31a445b12249464c95398684b34429228492e2832725cd1a1a22bb13f29c978c93212719265098392d26622b5) (br 71 (k 7 16 0x29d5791d3c4267691d1d5b2cd1326a5a5194268b1f13f335514ed478e866589a7c754796a62276a9a8f1d9389751d27899318593524f458f8b5335538bd0cada8a6d9459da4e8f927918a99a94736d232d6bdc9c34d6a54cd6df071619699abe92d2ecd24c91311) (br 64 (k 6 11 0x14f0b45d474d4539314d68b4d119a2a135726b071465db2d1119a4b535a191948d35a69092147528d9761) (br 176 (k 4 7 0x50ccb25659d9d5e5964ed2745d35a1d14b3) (k 8 20 0x246bca7693a6b0720f1f55d3126a9d8f685d0c2a546cb0ca27b1d4c52b43cafaa71f1932724e0993dacccb20d0f98a3f1712d93abe87cec87a2f35a19274ad1f22e5f2cccbab90f42c2e71f9fa6287a6b7912a22a6aaec6509a68a0a771d14b274d49ade493d0c9ac7c938b59aa3e73838a32ec2d54f5e63a4f51f8ba6b4325a87a3295a629ad348f8e693a2e9ac1c3e12a659b6a92eca31844ad31a6a0ecd13251ad5091688ba4f4306994a93a9c64a0c54b2e866513545e877528698a1250d5cb4af285a3284d34504a593a6a9593d4ad2745e87071d86529224471234738c99245ed3432d2858cd8ca134d09d994deb5a8e9a9b651c1c9345)))))))
(br 109 (k 8 17 0x2ec5d9629110b5368a9b88755b34478c940aa4439869d09ad368a9b8e61234d4eabc479564e95f6b10229b414d53a61d5c558a6d147357b2c2d2a3abf459bc6c22d3355d9a3353a5895e699862bd969f14e324c3579a6196699a264abcbb4e86992e25d974546d5209da29029bd0d574451b66c5c9da32274a99aa4659535888af25d970f0254654790ec332cbd4891111e37962d34e8cb344d32f55245d4d444286a727d532ae7b1d46c2e7458ec7c29ca52867a9dc8d9b07) (br 105 (k 8 18 0x4fc9f156a3a7684d0d11061b34559314ad86954d4b1a6a863354735b0b4d54b44cb14fc7c9e92a899622656921469224a9424cd09da1a54b14f8b147c9f1264fd0d1153c5c2d4c33363ebc96252ccd2c6864451b49d2328a8493ac31864f091559324f5869534567147499574b0b52249d4258713212bd0c38e93791b351e44cbd24cb14bc1c5a97a41d9a22e88b353e29d624ee270f2768ba4630cbdba93e2231741e9609d30cd54dcd7171473594747942a1c1e7a2251122e9314244a7d9aaf) (k 8 17 0x45e8a83a6b3d27a9f09d5853f1308b96244d15612753e879452754ecd09f48e1e27e0ea314e2228c912a727c9a92aa2c1d3a96863d4547c1e126145a51947a633d2371d11d83a377519244d9412b191a48983d159a47c40922388921546d1c82051f3d5161213747a9f3d44d32204a12653f0709dc6499839ab0f5ab0c3d8a5a6b1748d0e4f84e91b27612989531751d23247079e89f2752346d9a2346f43c9f51865a62444d72723c8891ea711e4464f3709ba468f8dac2889113599653c5c6aa8a53437a1f4512a43b551bb3af216a8499b2318b9eb0666cdd0f4784ecf4a3335430714d3551b4391b2d59a20f4545d1d4aa6b1f61abc3360e59ca725d9623d0746c5394acb8f96aab08da232723688c5d5e0e66aabca90cd579531765acc275138b8a33349d5388ba1ccd5789e99aaf29d86bb))))
(br 131
(br 90
(br 107 (k 8 15 0x53c5195ecf28e8891b16c548bf1e30c9728c9f33d0e5d4994474a15345456771d13e9d9473f2bea993d524b5d05865a5835767688c9c35676a3aa627cc726cc38ba23330c399c7c52e2ea2858b54c75849ed7429651e6502309637529658d16325d471354a2a64b228ccca04912c4a2a643913259bc8d30922cdd6921245d265533518e28c81244b18c91d5555d624521caf25749528cb230c9521ca34c8f231d52297414ce1323) (br 105 (k 8 20 0x2e33d4ac95d040934794f3d8e8a728ab4a1254b3e4f6b0ab56e4e8da92a59269fa3f8312bb590249ddc4767a8f88f31c8193d7ca4837857e1c9db5c9c93a0a3e95b0c61cdca1a7e8ca928f85d2064e9bd4c12a5e89954a933d8ea328f92b9bd1c93c44356aac5a86538af29e6e8fc5c504a0c76ea3137508f59eeb192eab0a226ad24999e859d4ba08714467b195e421e7a4aa6479ae94151d4b28266a4f1d84c8c2c458903196a889abb198883cdd439514ba0e43c872d516361447324f48151491248492c8c0c4c4927ea5c648ca553d2c4a5d153222a5d302a2924995484792a88dd69335) (br 99 (k 7 15 0x21ec0c65694249aaa4aa91e5091b23aa9a83092e91b4acab198821ed2b27cf45491b4648dc5d5311b479ab1d4d5119e9ac9a919233091558eda67a792d6bbabe67aa68895d4264648cf36723a8f849cd51f4cd378b888a3a79274af4f857cd51b47d2b678952f2799182766a99c5c5748c9f4d9574b13d8ea2e1e622cd0c3a092b6791ba99378b8549333d8e8d4b2687c651513a992a66b13) (br 87 (k 6 11 0x1ec852649328ccd88eb9a463d9271b0711ee32a4932ab17958cb121d3d418ee2d27926542d513a1acab0f24c9566d0d688a2cbd4781e51e35232849c5112ce51962994a935125754650962b0c9b) (br 103 (k 8 18 0x585694796950a873d5255d33eabd14559aa1536946454c267a2c73ba49634251b2933da293da18ab4ec89a7a9371547a0c7446cd59ea32a288cafaa4d756942555514a5a0aa6354a4df63a5257588c9caea8a292a2df58f8e941a386ac25639da232b282506568bc7c4457946479ae89eaa479ba8a5d061323054d2d814f516ab83cde5194f6ba5e454a92bcd2e8a1d449204b131e43927514a2d2ef2790ba24aa549ba81e4b128472188c3750a7ba9246a9640618cd2eeb8129630319ba893452a4ab35) (k 8 20 0x58d3b46d2717a4ca9335af9274d4662c53d1e499334a0a76a4c26460fc590f68da04bd276739b9568f2ce2d28f5899b1f26aa285e94643cd63259e930f2be27a3e555495151f4ad2387851d0f35926592744c9025e9d44b4797c4a84e9264588a2497a40c64254bd8c8e45926aaaa8a9e945cc93b47d11b49e49da468fc251e6f0d528cdea791748d358f93528ec1d5d2714193a268ba22a3a6e91a6b6f135af8de9b957cf11651efc22cab26ede2ad3b3596f13e8e49ebc9b91b49d234d537afe7c9d947458795193b27d3c9a99b1f479dc44c3731445a364ea3c8dc7e32124a31c4b222d1b2753244d270ea4ea3d7f47e12970794248edd5462bb35475150aec651549e6a8e9e56913a994262622c790d70924c47a767a22e88a3d9a9f))))))
(br 84
(br 99 (k 8 14 0x12b47d4b227332569ea6f5f13355d3446e12a4a4e9ba675321295a3e5153d93b3c15553c9f84d0d138ea3edb067a84b622ac2454924cb4a1b7155253d283459b89f63c9eabe668fc5c55425613751b7675b48da8d4ba082652a42d04cd8e951295559ec8c29d33a88c9b52be94250577a88d6ea48ca9d859d4770236d3d2a3133241f541a8a8d49248a0ac2d3545812c2546f375524ba5ccd3274af15535d1fb992f510da4ea3b814c977a68b0a1e8aa3adb28d4b5368b35) (k 8 19 0x454a09274d53da28a0a8b3b4ad1f4d62acf1354544342556425158d829e469ba268ba3eb4d049daea91c75150498acd5b6c90db1151529562cd23a9ba7a4751b47d358a9234f612bd12621556af14545453b3d622bd9a2d22daaabda1f154d57ad3081275152ea52a2b1b6491e589a622a9da4693a3c654248554d1b5eb5c47d2bafaa64ac8aa5733a392b47c64903276791f6d9454751b4f62e2ab414753d9189d2f6998deab2bc2656155c541ad1f35d495894b57d166acb))
(br 102 (k 8 17 0x2baaba134d5248cccd51555274ac588a7232acaacaf4a9331c54aaacf4215511146d254d12068aa48ab2bc8ca13855c4815267a0c0c65494aaab3d918a73449ec24c99583450965aacc92c4af34e7f1d095a9d333458e33d9233d5e0e33349d2b26695cf51d26e9ed95156194d47519628c733d4b11162162c308f5396243b6c57b4e6e9fa3e232a4ab33d918c730e67170ab28ca5628a753d17588a31a29193748d0f51a3c849165450947aac2463de3cab479155161e67a9c325465087353a7d8646c4cd0fa686a464c9474e224a22c3578539565291558a3c53962cf27db73b) (br 105 (k 8 15 0x28e11e9d6d8ce95936c312a5088490a95454488fe42a858e1194aa266d932c721d3aab08aa3a9544d5622a89aad86d111563863c4cdb25556cf0a121cd110e9ea268fa7556cb1324a95d2550991923558a8ad2a2a128ad64a0a57670794653ab4a2aa2a133d6186f1ec4e90e84c8c9eaad962548aa128d956a167abc4286a92b0922a32a6a6d212aeace45a155612aa6c25421416a90aab28522bd29a4c9aa65846545a0cdd3d4ac116b29ba33354762a0e24cb0cd14ea46b1) (br 99 (br 132 (k 7 14 0x25563ba8bab09333d14e5d4b5cf4a7c4ca355847eaa47a54a344d8612aab296be44d9e285b7412674d2c24c95e2bea9cf55944e6e4f55944e668fc5ca0a926a98a2ce51d04d54ce9a2b2b38a72adb7414dc79aa851d063b23) (k 8 19 0x51d04db45c2bd1b36e828b857d64db9a899a4f115254514dac9121ab234452747ef2a4cd4b1a9b1d312a6ad2bc93341a8a440a72bcf235d64ab24687a2295a8d4b1868fa1e88b6ca9c4e6ab694b50d3344d1faa9351139a9a2995b54da09595267a1191acd4951d453555215193ca7a4a86f5048f5189aa92a0c8d116da9c4f9b6c509a99295939466d92b5353d505791a6260d6a1abe4acd585314858ca3628e46ab11143d1946d864f461a8c44a5646232a0d2d3d2562eafae8aca967928cdb4f45393d5794317a2a740999aa3737283334ad464ae269e93343d5747d2bac89ecd6d613264cd59e17b3546d1f565b609d55cd6be0ab29d3b354f4a0ccd1f0993266b5146ea61aea1b32266f3354ce2209964af3351424ccf63a17b4b5653d27a8d97453b6e2f15)) (br 78 (k 8 19 0x29e4ac9b8788ad5493de4c51123ca322662a7d4f89d89e65d3c32d2b31c3c3ca04d1538918964da367926a8ac648923693a470947b0ca50994253e18a4492a9f61aac619a2b110e9a9622c487a39094f95d4d4455d46d34509919352969e9633348e2e22a6d44447a9211f35455453689ea3146d10f24b8ea469128f98a9f21e518da4fa1c444f24651b48d47750db6711eb3a8aaa93f3d08f389aa8488acec88a2b2b46c91c24f2424713493547ca344a543891e6892ab161abc49d3e47927878814264628d3d32c95578c52054a58b5c0de87b0d0929646559620c32c51e64cee36db) (br 75 (k 6 11 0x489029f0d1a88794ec9bd462a8da12c309ad1d0e3d93e5589b9575912b674f449a1c4c9612662ab161abc6196246d5ed7047957354751b8a915344cba290a2f4649864fcee12db) (br 72 (k 7 18 0x25475425454551e39a364251b62932455a2c332ca51864faac9fa368aac40d655a3e124f996bd111359128d8ea2499e2545652b45454ac8ea8ec25aa4c90927d4a0924cd14d5588425aa8b46ca314658b0d8a35559254a312aab2871b10e1c45323d2a51a2ac3688c54557a4753545c4d4f249d0e9e9455256948d62d51469e852b449f43962ab24e91c6d960f29e92a58b548ba471b23daeaf) (k 8 17 0x19e52a32af0cfa0b44c515ed736c5890f53c3ca7c8b23d1b618c32155646d2b23695b14d1324b1678ab46d966b85091a34a324c926d51cca3256b9c6c4696242aac8d919226c2889594f5326a8c2c308722eb14f5aa33ce6162439b4c52348555a36cb0b16aa3647992d757c54509232ad9632daa688214652948755a6eaf6485159ea344c956297a21c4dcda53666954f455891e3d1e1568fcfafe2f53e3459ea312a43a7a1568f27d468b619234cc64abcbd6b8bd30ccf17a61ceca0c8db709)))))))))
(br 106
(br 132
(k 8 18 0x13f2546b99ea30b5a3863b5c6ba8e677505ab5ccb99d2c12a47b0d4b28d5e5d99618493a6759186a3d9c4fa3ea7c4c5791ea7a8d8e46d1d0a361ccd276b85a94b2b08955cb2a4aba8ec9d9f4122a0af3d92661b5c4dd915d5556269e47b1c2ccd72d682116b323c899fa56cf5186393f4ad9ea32e823caf6b996a333cd64dd5b59c832cd2b49c8f4fc4ec7c93b4c5997ad74a8a0a7ed7a5c8c48d27aca964a824f6f47c8f599565ea54516328da568ea4e8728d8e16a8ecfd4552d9f0b0d48eac72744f9865eb4d2a2f457b0ccb33cd3a59712555d466271722e12361d46b31dc8323c47d3d4b44d9f3b)
(br 138
(br 140 (k 7 16 0x2bcc337162acc7ccf2eaab947256c332e1e16a58d1c4e9665e96ac36b8b18f8579467916a4b9565198e57a641e56a8131453cf218ac59f3513d585414d5ae699474d5414f59e15e8da8d8f2309f28d6a6898a5e89f25d665593a5789f2bd769b94f46d372bd86698c333cd35161f3b) (k 8 18 0x16b35514678a363a2f4111328e6a68e0420475162b5214336110e51d442c6468fb32244610d1c0a667a122c0ac2998e8bd14643a7a99a889d2f4ab2c4a8aca9ea64938906131e82c08a0922c0a656d24695d7565c49642667a690cf47d1750c8bd866a91a3aa89e414f4ad5732e6ac31439accd474ed2387a7e0a1d2d73a78c35761f3551d1150465a1ea7c8d9e44437a7aa0c8c5789d44cd5ae30ca7b3cab173b5a67531759aa8699d054748e3f5926a26a8da6e8ba3a871539ba3a9da7e67a8c8799e9da3b134c92347c4b89787a3e43e6f3523f450afa5c5d1d3c91d44cd37911163a2e87845e6f3d27b334ad514446b840cf5338bc74f2ac863cf5334ad110cf9ec74d369))
(br 90
(br 180 (k 6 13 0x4edad5946b9371d0d14de2e4ee3699a5649d1b20d334ae165f49322e93a046d8e9e411d6795ea3a4a271127a8ead7412235919e8ba7614a99a6f175654742e7a2e3755ad455263b19) (br 174 (k 7 14 0x4ac91cd5451279aa8e4f64685a8a4ad99a0a235926aaca7ba9123c0ac24ad1724c9ec8e8233341ac8c0cf6aa88e2491a237927a17667cf467a8c5dac4922c4725ac6316243a45320d730ccfa098f232232bcc86b9a66798f2345f03490b12285fe4e95c8d131379588f4f54f2ce4e91cd545ac9234ce221139ad65815851bd4af279) (br 192 (k 7 15 0x47cb88a51648f8776798e799a9a31906192f3547e3293d958911328c9b3ca7b6114b26c4f4d6194f251c648fe666a0978ca3e93cd50bb28794f6c2995544fd332330f44d27316509571f9aa8e85a235926a48d330b3354c93593a168f824a6632aad242446d0b248a6692dc9353caf2ac8a590e35ccf51cd4a594799093493463345) (br 198 (k 5 8 0x11d6668b4928ab2aaa9e8c248a64124b16668a30aca102491a2a29867b19) (br 204 (k 6 12 0x164d12f443c6389f6bc4c6ba8cb18c91f23e91a3b795c5614c8b128e9235250c7d0f44eb335132aca935511942d0f46d1f2832ba58a4cacd72ecd35892b42d1b43d4642eb345) (br 164 (k 4 8 0x1628fcd42c91954d3b2ab1d4d48fd649345) (k 8 20 0x32cd447d234de6a689e5651642c4a35563a87a374550426b75a0ac20d6a5c3c5f22c52ca30c66ae09a3452c62965194a16cd4d1a2d942c771bacf4f214b5c61f352e2c8cf4c2a6a21f35476969ea8345308c8cd53d3234528b6d087cd4d1c8868e468b6526a8fa4fa12484ecf3451251dd2c640611e66a8edc57926a8fa4f658cea49d9a2077409624c97b7523e0c387a7f1947d2718f232bc9fa1e89a4653e4ecfba91347f4a799aa22a0aaa2d6b8a870b4ae7a42d23590d12f67ab6acaaaab389)))))))
(br 78 (k 8 17 0x31c3a68e0455a249392791a27591172c48bb0b0235c53d433c9130fac8a5c5d23bccd491a574d16b91a669596b8da7618e69224498bd2424e49226929fa6a5e4898ba1f11123ce90a5ac930926391f23a4ab245d1341256bc9598f8b152e2e266c70a35654b618d751e66b5917351a73b12a58afb178c861254b134463933992444912a890953092379566824ed274acc0b23191274cd3f85a57599ed1431cc327cd75190e8f8a39aa8a44545a4891a653f35e7a43d1f21ef24d53dac888a16b3a7a6b88fa57354453d4fa1c4f9aea3284a523691a3eab44847d8eab4a9594fcacc3c30d2354eb31f4f49ec448f9ae8dde4f351) (k 7 15 0x14167abcd715ed32828b89955b1c4655957b14a09a28eaec2ee3a888679aea352c95a49496f43d9e93550d4d4453dacaf21865595ea34f4874c8628f41ea94bb102689542ee6a8e9b4f24d4b12a69d8935ae3a9ad2443d4b28e6a8ede48fa7a85d668a2828ea253d1134522289d649e91da2962792168e9a6d225549685955654143caccd45e9762553da49354f4f213647abc9f314ab4cd46ba91)))))
(br 136
(br 90
(br 76 (br 150 (k 6 13 0xa5d753d18e309ae8795d61535c0d9489946a5d849eec49eac3a11ae6798f712ba40a26519474fd37a5e6444f33b92e252d1328f33a9) (br 138 (k 4 6 0x12b61c3cc5236cf1594392ac7) (br 192 (k 5 9 0x54c6b94634ccf35c8be66eb35153586bb3d55493aab1d) (k 7 20 0x11314689b235d5653d4744da6aaaa3a19e63cd467b4ad0cf632dc848d2b51d8e9e94657966618c76b99f5d556b279262aaa3a2e2d0cf632dcb53b123ab2935ae8639ae67cd51d556f24f4cab0abcd76926127a4f6b221e9291067d3e6251e5635e66186cdaa731227174ae6a4ad3746eca8ee644fd4b28eba9ea3b8d)))) (k 8 18 0x1dc9baeaea8ecc4a59468acd414766a26c718e8db3cd7968750b43119a89a96451b4b9a5681153aea2a95989718eda4aeafaba94f54cbb44d374fcc335e5a18f69595618e9159ae6449d5353d374fc9f8f78516b57d3b4fd9e63c4d750c721471ae8851c6e268b345859e6ba8ca3a6e9fd2e5a2e2296eaae93a79032dd55d3c92a391043c93a4912d309756952d3ca04aea4431cc333cd7ba97444d4f50d8e679c4a39e8ab54d13254b8cf4678c789a7a4a90f2ec59b1ccf3cdd433e2631cbd33e9633d439e9c489cb46b88f2ad9ea39ac6454c52d8ea9d74a7a7f752baa9a6f6509fdd54b26d73b888a8a92b55989155767a08f1ed8eb79274f533a9d7633592bacc9994a99ab49694894b296aadd421ebb594f4a5aeb6902a95ec3aea3acd248cd5a4ba33cd70926b92b5d5550a2570f2c23995657a36cf2eaaeb5d4749))
(br 102 (k 8 19 0xa4ab28ca5ac50ab53d94a50a3146af27d2a969491a5194b58ac315ed311e57ace5bca9946a3a7ca3abe66bc933b5965ae8a56883d91b4753147a55156189ba3c9fab8232a5525a337af853b6cab48c539a35313d4aa2ac308332c8f378cb28c8f539a24558747a796b2332d574aea3b33344655855951d4ab0e4ec7057d345dba9a65242469b19628ea302a72bcdb4a899b1cd152864cb6ca5d56530c23d4e579b695ae92d624c9585598ac3c938478ee63aac52aecafa78c52ccfa0db63a148ca8c730c742aacb0ab28c98e559668f53827f2b5849fc653d51d6657a5422d2a3eaeaa1ae85993e5595e38946950d262a851561b3c21549bab0ab29338c95d12452c65496367a2553d15331e6291d64693262b17) (br 138 (k 7 14 0x13a8db2cbb07f57b6c29c993faf6b4b4c5e98a26ea727c8f26eaf4ad86564db5d8c30a326a98b6d3aaf2f4bb6586197b5936da70f14b2653d8d956629a22acbb64b3c34ace9e912ac8895e98a2668da8c9764b5c509a22a242a541d54642a7430d465a4e2a164917344aaa5a29c6f216a2c926696da5122cd554c43093b992449aaaa8e8db25663794c895cf54b50d334c6b2c7) (br 150 (k 7 13 0xbd2949d30c9a8916294a6890f49d3b19116246325918a2454a688a344d3b9923236d8a509a2690c7529a27908917522898d16d86395ec5344d215e85294d13cda442aaa6d9a621555688af50867abd4a2155613aa55996555586332912758a991465e8fa508a13aaca2858a13268b1c3458e39a36cf15ed742829d3265966751f48515e5da94f252c9acdc6dc3c89c9d3ac9) (k 8 16 0x5348584561acf554f5434d4a7cad1b0a3193139aaab274fc53d2b52cdb9aaab0f29264af298852e32cc993174fd0f49cbc8922bd7d4fd0f8c8d66a4f53526c27eeaaf554c934443cc73455edb34c63accea31cc936d0a0896254946586a3186af0894658e57a7eab36c3c9b6d1053c3c9b61a2e42b2463946b34ad7406a2ade4892962aa7e878eb199a8a31a4af2acb336d2a2ce6db144aaaa9a98a4f559528c31f57a5910d5258a528a4b3a96acde4214b25e8e4528a336d8a9914a4a8a54e91d30d7aaca2413b3526c750b34ea5499194a5bc9124f4d7614cf29565ac9e6a29116736d8a266a54489514ea51b4f369)))))
(br 141
(br 107
(br 81 (k 7 12 0x13d36cc30c398d04b5aa6a69872d4fc5059eb59060cc83a9c9d371525a86d9874196a7e9b89720e4f470ab83b11e9f4b25c96e1d9e318a7b3cf623c5f33d873b054984528a4370c253a08a910a5298b2d4c85da149bc54953161221cb0a9e8ca7acf1ecc55a89ea7698a5b7f25aa88f24892a5aa2a9dd3c4ab3d8723) (br 66 (k 7 17 0x1a663c2c7b15e3db3c5a93a26ccf22d5245d76871425e95e9528a3ca124b912529324a93a48d96224a16498a25aaf5e8298cabb22496af4cb3255228e9bd0517474a0aae8ba6f2363b6c4b51d6d99e33e7713) (br 101 (k 6 10 0x2c6825db3c2bcbd2c4c7a0b6c96a130b30c5a5096262a2a5159890993c5c5453d4b62a62863cb54b23) (br 76 (k 7 14 0x2cc5898e4aabca298658aca3292ad31625984db1d2a244c752aa4b0858a97414ed1d52519a2a26152186612a6921e6337509194b75a49758c9238d9e88be6549227410c2488f33d24719ae89bd2ca3a9e9bcf4a48b236952b144e5a2165263a9bcf49bd1612b5) (br 56 (k 5 9 0x4b463c549d4248aa468ea5a8ca12b5162329362949d2c6322c8d244a128f) (br 51 (k 5 13 0x14f5bd1f33c589b6af04de62bfd5d8d12f45594c55d8a92954f638c36995e8f) (br 46 (k 6 10 0x2ed092d4c716a2f12e4d9fc5f1b71f0915a92acf0c50799ead542424694a8bd315362348744c40ad443b1ca0a2abd5485e92ab5115515763992e4daa5622d54a8f) (k 8 20 0x1769d254b32f4b1212b50ee4d912a932442d3b48d762d8c6399a661949424a93b85aaa45495e4ec24ca2bca58c86122e7916b6104aa833d44d4393a3e9ba47092469dc64276eb49324f65cc9dc673a2c309524591a4c9061586122ca925847754a328fc48d45293a2133d0a269d3d19478af1fccf0bb33cb55498a4e93636d5e1d5628fb094c4d93a508b5588b124667a266d91a58a7715515525787926e6da47092245096b492469dc64c93d8790de409b691c2489277191234ee2aa2aa4c9d88a92c4af33d6f1124da32504bd474f775ce827576599626496f33c63c5c6122d531511e28440aa67a1ec81a5a2620962b5162c5c49241f48b4e8c31f48b4894522d52848db2c448d9447a94c5298c92c4a9314934d))))))))
(br 103 (br 143 (k 7 17 0x96d941d5954294a5ab62ceb122d74f52eea55d4b2c4cd324dba28b5aaf3f29f2d8a8cd4acb136e1b410cd52c5254a49ad66d9934196a575f28a9686dd14c91931543683530cbbb92eab831e9ebba8b4196a6295d34ba8add150d4553238855b1ca5abcb5428af25d9747) (br 149 (k 6 13 0x29682b28beb59414febf2753c7729eafb1d5729eabd34a5a262cd433156a14ba09ac532cd4621289a826b17c77428d153d412a59747) (br 137 (k 6 12 0x54c324d11930da088fd798b2d4fc3794a649439e8af9bd7daec9d4d13d93aa3470a934d3f10da79dc6b1935f23d2e15da7abe97c385190a54da59f2d68f3b) (br 101 (k 6 10 0xa29163fac4589b6a5aac8aa96b3123a3a2e93abc9e93149d5e9725a91931ab8a0cb53f48e8e0f2ab95284dd53d93a8c1bc8148ca59e93d4392d48d62bb) (k 8 17 0x1473bcf45f5fd4b2c493afe48e8e9da8c45d4193a767b18642cd14664e9f94b8b86336c9334c69b0cc72ec45e46a3a8a9da5a28e4e0a9178d458956692478798975868ab25cc728d8ba3162669b69d97536e1a9e85ac8cba94a9734e6231d5f25d8a5328a9fa5a16b45244a9589454c53f505176690b45e96163bab4ab5295452d3319ed6cc38c74fd17918b5a8cbb34e4e5054b1a5a161e622bb4b34c529b69745e778ba7a3c51a7ea394757d3f45c8e22eaf9ec5e45d47bf816741a3cb5572a6a6cc434eaea3cecbc9a25957d296822eb415f53d8ec9d0b4fc6bd7d5a58736cde4ba97174792d55d3142d3b0a5a0a772718b1728e8ba96b32f84bced2d4c4518970cc9eaacd347c9d5f4fcd743))))) (br 99 (br 143 (k 7 13 0x12b55dac66a975f157a29691de5a53e62db066d04b5424c3a294b96a4e5ce630b043a9e5a4c9899b661cb6825064f531b6898b399b09344c385889a8b419694f98a574d0c33465aa19134b68293a5747) (k 8 17 0x16750d2d2ce65c8ca1c9cb3a869598b4ad6793a475f2165a447cb55f49d2ba3dfc26c8550ccb504a090e61cad27a384d9974791abcaf9414f646504b3cac61a2727282a1acf3d21a434c559e5a334a3938c9e25a359e7b23a3d3c26f1e4f69e456be3349110d4ac24b5455862bc77cdaee2264cd1cdb17560d3da388f24d866dabc7f13da393d36e46bbd3c618a2abb75a397723c59c188f6dd7e8228e98856e83451479ec253128327c790e8f11e5994528a86e7d2a26f062159a6dd7e173717553e82cfb066da9229eb9b34db98a9636c998e9414c64623c256ea68acccb938994dcc78c0b2aa2ebd8b9b95b599961078f61d4b5a6868f15e6f1fc65e7c30d274dd1f7f2869b8d36583356a2a4994aacb8947d3e7b17)) (k 7 13 0x13b15b59a6f230b7a8f235053b4786f51d6695b0cbb087a3986282a3244c54f4a591b2c1429b578a1abd06618265864aabd6634d7618666cddb6166af15f310a53255f2748d96162c329419a4b9b85acdd5f499159193d2953148d96af0b14baec28b375d9375e98a4550961898abd965159adb47c5ca38f628e49a3c7b6197652cc36583465b471dd3116957e8a98cddb71f))))
(br 101
(br 166
(k 8 19 0xc30de2b26d86f4f30f4ea70cd2ecd353ddc33557871566d9860de47670732635753957c38c353c89b3a3c47535a2a1b472a64f8ab275452059a8722643a5c8ca8a8ea5a4b4f28490a28ab0c750d47d474d50b48d522c5a625a84c8d76d710d9186b4c49730c8694e6ba672351c3268b1d28a99cd63eaf084a7b4f91a8689a1614ab5abf4156444a32db0a54ac8166ab26da630b14b36e5a29485a0a6698c8d358f91925a99a631d4f485a3b2323ea4a3335a3b1c4d4bcd15524292344d1f4f6122ac9a90239956a3488a94b88f15c91a6a814357648c51d35a2c7c734355ecf28a31c9d5854596a3231c606c263cb50d918618c3a8aea9d0c38ca6295d148ca932d2ee9696252cb1a2aa66b0f)
(br 176
(br 139 (k 7 14 0x1778f2bd7f47aa7155144f55944cb14f863d16be36cb164c58a7a9d31d5e87ccc4e8e6a99033f4644267a8ead24f485a29455551321553272aa5493331e2a9ec8c64a7a565798a8acc552254822d3ab121c63b6e8b35) (br 135 (k 6 14 0x454a4aaab8a7f2d2b260d5944d9e2c55991899a7ea7aaeb1324c531ca96d8db1754ea8a49e5a8aa8d873511949c58c4e6b4714314e61d146dd965b0b) (k 8 16 0x324d310e61a8ca2a6a8ea133d564b10c591b3427545315156189d5156247523598898f251b24b114f8eb6c6f08f205b637c8c9e9630b5489d13ebd0e6a2ac5a614654a7a58c8d76d722a8ea8e4fd5f435471ec6f9191d464c95644f63b474d470cab5193dc68c31a2ab99c8e4eaf13262a2a8492b4b55548ca2cd496a8a9a9549f923a3a9e55c55521275498aab4284d5275494eab30c455355148b15552b1315221355490aab30cc54b94712254cd451922a7a8f235782054689aa4c907d22d1e86ac576cf26685a329aa4644d5545457e671d4f4a1a565be269ecd45568295b1eb7abf23a39234cc9594191d1e9e27aa4945c7afb0b2be5d54d5927a8cd1c4f6d6aca8f41282a3ab29ec8caccd49ac4e4ec7)))
(br 181
(br 76 (k 7 18 0x10d44c1948b9149fa2824b3d0f45e2a45ac4479aeb30eeab068c359e4f83bc35ae878cf35d0f39956a322e538b36b89f13e42d4f0f51a74528d745c5466ac2aaa9ea128a94b7d4e9514b58d5ed3343cca36d1733ce68e9310c34ecd5414768a1632747d56af15e2faa2a2a9d1cd621fea655b4c2a64c6164fd652d52cf242c9f2ad46274a3a3aab45e2651d4f43d1f42d176d83fabd0ec7) (br 186 (br 66 (k 6 12 0x11f46493a668c933b9a8aaed0531226b7a8a85d1c4e98e55a1b2322a98c5c548bb44a125794266a322ad931d) (br 46 (k 6 10 0x334a910b54b5c434a9539771f152849a666c5c204ab28d521d5426290b1ec791f4a121d4ac710d5894252c3c42d5242d46cf) (k 8 19 0x224a10f4bd1191a53a649625e8a4d45523c8c754d4745d1d8a8893249d2f559aa9953451d1e509a29542a4d1284c93e87aa293a251563c88f1a4831f4a298e55a248b54869514b14e9922a5095e994868b11a4795653a3e8c340992448a35e9d45f55965451cd53a5893550b145881f5625e9568f548a9344c93150215266a3d4a14e3eaa4c5324bd2945498a814f88499aa5156b1438379862f08763a8a3994d4243d1747c528c240aa57956440945346b230cd1bc9e487a2e68b24619a3194e8d45e8fa1e87d1293ab287d2766aa28791a451274c93289d284bd628a51a29ea328f0a91953d4666a2a53dca8cd514d14654a9d22aa298a52a7aa11a83458902325124f542308f252a8a2957d21e8bc6452a24694e83ca9489848a2956af31d9a71))) (br 196 (k 8 17 0x12d4e97ac754d0d13a6497a751148fa7e87a8e8b8c78ec544562e85d942c646a3a3a8bb1431d0e6694621a89a3f555753145682a38a3564cd36e16282c74363a8ba144490f51d174762ab288d1d4b162896b1c48ebb6f0d254c350a2123a8b90f51d174762a2137353d3d34445456aa476ca4c51551d4147517428d44c52b8aad28e9554f51d849414765a25a98b1d0f669c496a1217ac7434ab0d4451d6aa35cc743d4745d1d8a951335095298a5d) (k 8 15 0x504afa272710d669524ad8f1f45c20512b9a32d70d147a1a63c3c454a99aa468b976cf09d295694b54533632466f251569336b2649458488ba24790a527682b8b03095e43368a30d3a55c6457976c9d882761244d048fa6317475235e5351565db2455c64bc9458499226a40d14ab8ce778a7128e9199e21a91d651393947205314ad198f90b51e1e4751f48d318b9494c45265ac722a63a7446616a39318ba3b4518e9199eab29284a3b0de292d425152049d282a3aad1d22e31e3aa0d1498c348c9278e886d1c67dce825cc819191548e2e4ada998e77b22166b232a2d7cb9d4c8f98f1d2ce66a972345c8bd74969278ea468ba04334a6208ee95cc76285))))
(br 186 (k 8 14 0x14123a89a3e9fb6d5f56467abe8fa7e9ed4c9699e93a3a8f93da9ade86a1f471196792d4c61e1a32d8fc2c4b54567abea398e51e3e87cd48ea3e53e629ea6a27b1557569be88c9a33349d3d4d531a2867c9d1fa9c5c23d6954a122469fa3e8f43d9a2d2a921ecd4095550519263154f48a952a898735131ae953990c38b9b685e2c8aa7b534e94119b1d42461cd53d29e9eae731a29312631d42d358691353c51c352667b1d4651f23a47487a39095749d514b9b355944e2f2713d8b91fa3a3b3115da0a6323159a8a8a8acd58f57) (br 191 (k 7 13 0x4fd5f49c4f68a4f51336d8f172628fd6496d4c968c754e2f4712d336ca4b58a566ab0b14ba28e251464af3b1676ba5265b3519e63898a7ac75bc9ed162e4c51f4feb24cea630ccf2669eb0e9f9a717a391d4642e932a9cf61654d194753191836d3a8a915548b358d8e69a64a29c66b57) (br 196 (k 6 12 0x4f444e4e51d2757d4f9ea5645662c722a9edbc8aaba93d4c48e8289a928ea4e95a630d10996a629eaaa4b56d43515556822bea3a3e93b1d7d4363a05d63aa7274fd3147e2f43) (br 206 (k 7 12 0x12d49d3523a8a94545e6a9691d93c648ea2e98a4f732b2899334d62e42e1e9b24e99b4431e8e5161667a4e87cac4e992b4a2a848c76685051563a635524e95a13454d4ba43ccf4550908742d665194e4fb1c8a94aa9212d34c8a3232449463ca26bb1b6a93245db1484af50b57) (br 76 (k 8 17 0x33d0b51ca8aaa8ad048aa8b350db59d3d4c68a84c5c4e90a84a2a2ccb154821a7b5145491ae709638a944cb169d5c9a89ea63174d51da2b024d53d549475051d9694733d3f43ca298f178a91747612274854251528a84aa42172747d2b4752384b1c54962d3abf146b90b8799e4c57951581425515486da9689aa4c5284a32a284a948facd8e2cca92c5a7bb19ea991f43e6a5768e22aa8abb475dd5315e54b3e822968ca1e69d14c754e2e28cb14f61633d2743c2c68ac0a12a8aa452ca3539095491f59b1c58b4eafa70d731d1f43e6a27acf8e8a9455098b93d2c6164fcd743c9d0db44d9258aa4a8af28cb02206128aabac715289962d3abec447cc743e6aa38cf8e91f8586da7a58a6345315354555d8b89aa2edb44d674f7622cc22f8a8aac467a1ea30a3548db28d4e59b1c58b4eaf93) (k 7 14 0x13d2328aa3e98c5caad051d4d44563264ad28499b570aca46cd3449d5d9455a5514254a44cdb548bb648a362951575095e8cf27edb5655316f436834710f66ab30b13349e8a98aa717a1a14a0a3a9a8c95a509336ae25c815753115d4558ea2f1447e16a995d4b50da39478e8a2ccd2754d318bd0d0b93)))))))))
(k 8 19 0x4ac87a9695a4c7b1324ae8e9f03458b539372d4ad3187aae09b294d196a8aacc3d0d4c66f0b24e9fa2652c8c8e2a6a2d0b0f242e32c547866a9d1314a8aac45394ac58689d8f685ad5021ac43d4e7b42d8ecf29e4392e04eaa284b1e2623d1d3e53d1317d8f0ce2b93563b3c51d8e9f21d064786b2956f47445aa296992cf93a7e9baac4ac345069baac9ba38c70b523a1ea28ce438e663a0c8698ea767abc4744790263d1d4b23a9acfd9eb3135464a6cb52b25a9aa771317d3263b2727685a3293a5659d5c8ea6b3f6789f1ed0b2ae6e33d3b8794ebb08b49a8e2048f27e762328acd5272968f1cd9ed711da793e5792d4f5354c50b25a66c651567898b3eae9b88f9f8c7504a0a77154245789f2bd8e40c75aedb)))))))))
  · exact (br 105
(br 86 (k 7 18 0x1031220ac351d0daaeaea17ac63fcd959cd5450a75890d5f8a72fe2666a4a3d0e2122539024d9320fa7b45c8d5b17b072cc81a5c7ba500f567354747f9664bc368391246a2a9a7fa068390d898a47f92e43d3b3fe9a8e8ff1ae8b6905395f355b525476463fed243d1f29d03a69038392e6522687a0653497a19275994d43e3f19) (k 8 17 0x651845910a328da14851d0451194c27d10742cff4390a2ba8ba7d7326c6b8997e8911925d468396e598ca810859b4314d58e2147d5ea1a0b33ea1aff29b0f4f95e31d0d27d56062a4a6a551244fa150d5389196644bfd132468c89f44c3d4647d074dac49a8ab26c9f0a50d0d47d28e8212ea32fc87166fab487a5551f12b26ca791ab6a68ff839f481a1a5e8da1e8d48193e2068dc8d73869956238a441c49723f191566526b4118e59a8281d34da40c7a0d5855b48f0f59149479ae8369b22490b410b11058e3b8fea59fe4392e3d091215624b9765599463a2e4f94659976793e90721d0b2fca38ea64184fa2c93647c933fd0f41d624089f41ca726d0324c46d3eb98d64092e4daf512cd))
(br 95 (br 131 (k 5 9 0x11706d4890a2694ad109fb391b49e3e29533aa8d6c711240841a7d4a56b3429d3222d5a898b2d9) (k 7 20 0x4c95abb36424eabaf32386abaa695a3990d45cd127d7615a53abd462575d264a5246449234d0a591c358e25f0d5752b1b44fab5b22b52b056d054952a2b0d6689f2c4912b4a35ebfd13475332aa7e89fa927ea949fa2ecd2448ea658e31e562c444aacaf28ca56889b2c48f24497232a32b57b0b)) (br 135 (k 8 20 0x26a95a7cd12f49a95d91ace2576b48e265354597b1c31cd13ca5e3f54d58abc63a56cd18e95b645794e4b8da5152928b3f45c596735d6382ae8ac79589d1f56714b253f5a2534fd5ec2c13258c348b162d11269f5d92f52ca313eb121a589469914658a4451a3ead5790d44db2cf03364651a86c7ac70d5154da0868c8d2549eaa4d5455342e99b558c92f18e4e95eb13347a1196393a57ac4cd4bc8e29466ac4bd0a36395e6c90d66a0ca231c36abcd93342658e5baaea5a2e832d8af31cbd174b124aa0a1aa6b34ca21a9320c9f2747f23ca333c1fd0b3d89d5299eaf0a342d1b27c6b63a2ebb15e6c99aa694a4eadcf2ff04ea2e7fa8c4eabca713b2f44d8e13a1dc410da89aeb1d62283611dc48d1b3b8f6678dab1868912dcab22c97275133f57ad7) (br 85 (k 8 19 0x12e93abc91a32505238fb1c2f54d4a63e8c91f31d9ab715548e3e589473f0be669274f9238f83ca74ad5bcbc8faa74b10e5885e4da711951d5545916252b44774ac7e93a9f57919282aaa46b1119999ac91a4a8ccbd8e52519475554a459a0695c8d9b072061b5a252a1a2b5554654b6c92f49d467eb3c31e82a584fd4fa0a5297a46c73360e67c4c4f9234bd136394631d5ed70a2c652f63891b1ca78f99e938c73f5ae0cd5467ec761c68a9d4f49ccf35eab0b) (br 75 (k 7 13 0x14b0b730e5e4bd5e35a2e2bd53a58c351c8c5251766a5e4bc8722ecd8c82ce46cd21eaa294a7246af2f4fda58919e52f21e830714b28e46cf0cf30e06d70a528d8e274ad5993f49c8735d2f5ea2e28cc32bd172ceab0b) (br 65 (k 8 19 0x3344d50d21bb97fa3e67a2e6b93583a16790d7aeaee1e6b240d0b66895bfd0342d477d0a39a89abfd0ba18ff46d1f45e779115e15f5960d3a3fd0745d8e6c895bfd0335cbaa3a99c5d4609d63976ff33d0b41e5e41cc74952b4750b40d9b1928a25eff41d03a68476920fe9b2f216b7a0e8bccd2914d7fa17434ee47690775a4cf5890335d07978ff41d0b6689d13a56abd2f364cd8cd7cba99a274992947fa0e85ac42edfe85a8c86a0685b3647550d70fe6bc8dfe8f8d135cfd6791748ccf35d2f8192306a5292367abcd93f60f4b06b95f2357c48e3eb7247174be060a33664703678aaa74ad3354d22e5988dac52f28ccd63c8dfe6182ce46af25ec73660f41) (k 7 12 0x2c4d131c893645158e2074d455456882f8ee4d10545408409b2a5bfd1744c57c1e6a9d16231d3a26a9d1363bac55e529b26d1866c94a5d09a388da2e2870ff40cb28b1b4935294d4546d448594ac454293acd)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, false), (126, true), (129, false), (109, false), (107, false)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, false), (126, false), (129, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 0 := hmem (111, 0) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, false), (128, true), (132, true), (98, false), (101, true), (106, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 111 = 1 := hmem (111, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
      · have hcell : c 107 = 0 := hmem (107, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2.main
