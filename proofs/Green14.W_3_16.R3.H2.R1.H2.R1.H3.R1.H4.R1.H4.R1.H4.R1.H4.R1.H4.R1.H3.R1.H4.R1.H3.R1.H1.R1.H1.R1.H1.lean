import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H3.R1.H1.R1.H1.R1.H1` (p = 113).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1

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
    ClosedState 113 238 (0x240014000100000000000000000000000, 0xa07a0000000000000000000000000000) ∧
    ClosedState 113 238 (0x240014000000000000000000000000000, 0xa07a0000100000000000000000000000) ∧
    ClosedState 113 238 (0x40014800000000000000000000000000, 0x2a07a2000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 107
(br 157 (k 8 19 0x1310d38ba0e95a368a933a8a6216b5f4de224b5494cd354c5274ad0711e5799f1b2e849932af2089d14e5799e5d27cf449d1b4dd3330e9bc5e7a6b26286a0e4d5334c52d4567a2ed2ca79855d51544933524618d38ba9f6952d2d9e88ba9f694b6864cd4f55e6257caf34e5653d172d4a727e6f210c32d62a20e9f43e6630cb54cd175d89724cb32eca967c4c4e8a727ca12bc892429d8a89327e8e30d5f43caf5d9314861705087a36bb40847b0d65116548eed554d263194f29c8ac3caf3d88b1f430e2a4552799a7420e7d8a91399a4d3ea3) (br 133 (k 8 18 0x87a373145d2b4dc10fa794f586871598a2e4c5375865a939435ad5799d642a3595865a8a85317487d854f21ea3ab66299d2c5263e8da2a888d52965a98a5622e9b8f69f23c88a2a95a66a8d7c8dc7c54aa2cf35852aa46d2664451633ece24aa26b12895a4e9bd7c8f117a4c7d4f33d3319895a4e99d7d8f33ca4c7d4f2089f47ccf2aea7a3e67a1c9e1ab711b58518252aa4f257d1f33c619325f111a4f5436952ea9244c94a54d9ca12ecf4ac8274d38fa9f3d45d1b50d37a4a2a665ad5c495d26630506ab17a15c51146c8dd1ca7a66a4d4e7a4ce1a15a9ed1ca8d3d2723e54567a7d666217661a9f4734c526aea1d7e5721) (br 139 (k 8 15 0x1211454e60aa5a4315176a5a37474cc8a9a64999e49ed612567286961ecb3d6cb3d2cd60ce47a96ad9ad0525a871ab214589d456364dd330f66a99e529249b9a7672be419a68b0baa15dcf42ec6b22e7a22d5b3cb0627ba7272acdad43a593d4554b4fd37829394f445afb4325b935fc6a99e431f13d1dcad8f91222d7d49a8e11635a7cc399890a731f26e41a3d760934e9ec6b2a4bb67c4c639a618649c851321d16485393da3707) (br 130 (k 7 13 0x2923ea9f1f4452127a09d9acad3d46d314862a0af3529e9ed649e8ad4ed2495c863ec318630e3e9e94e29f1fa9a7c57abaa7849c7d3223f77538a74fd1c30ca72629ea2c4f0f69f11b48516774e846a2d5ecf) (k 8 17 0x116448d7154cc35a571f24c45a2b1117653a7a4f62a11b83a6228e565a8c9409431529c8995f52e56aba0f3315757d0746e424fd1b89c7c4c93a13e2be2d6146d165a57352f1e2ff8b5bd61af95957cbe24ca7275433d9ab0c4f5135a95e41d314b48d91b438bb3d52c8da662673d6a86b4f987212faa8a1e13ac324d2e5d953139ab3c44d4b4859e186a7c84b991256c4e3e2a31f41d2146e7a4f6664cc9f88d4c51a96228bb29f1f4cea652d3db28bb47c4ca4daa15a50aec519431523e47a4c3591e4393249a748fa9d862a31352d3d67841d171321c9ea8c2631589a1a96d2d7b2972b4f8bb224991069ba9c1fcaf998af4594e4ca4c23d769f94e8ab0c9594e9f15e8db3e2347)))))
(br 103
(br 131 (k 7 15 0x13d45a9655963394850d0b143513b895a096499ed8b2ac8b2474b9c88b44d4b8788729caf2ad93351794ce728693d44d7d5cd0f52e6b4712669849ce5633d867296b9a7cb145a37170a1a1a8ad65674f4f28989f30caf58cec1755e5a9a62d4d3a598621a839d8d32a5572f) (br 137 (k 8 18 0xa8ad68dd3d3f43424aa33d2d66a8ba53d4a64ce4a8aab3124e639632b4bb29eb0abab4a9739176c92489cd3d3fbe88715b5ad4ba7a5e9fa5c61b4cc7a88a8a867b286bb52e1f352a28794f4fc8fadf0f18f519ad4c9caaa86a629e951b5a365cc490933952d311335dab6b5a977d23655976aea9e99d445acd6a5c3e6b470a559a1a4f49aa7b5f0b32ee9e9f89d93cb5550772631c52cf69db393f53efa2374f25ec325a63a64a3acf33a8c444e53d6191ba78b32a4ab27abb9993d68c14cb8bea3787a78a191eaad3ebe9fa1e4bc0a6974fd3d3f1acb3bb898cbd3fb391b4c4c9cce8e23d8334c8dd3c419a72f1a70f63cec52c4f9ecb4aec924b496a754b6ad3f2ded39d8174f669ce45767240ae3555645e66a9da67111a321be8174f7394151108f4193299cb6cf17) (br 143 (br 145 (k 7 16 0x5453351505151acb5b2d0c92ed5b53eb2aaafb354f454576879939115196a2a82a7b89162a2a1a8aa0a9aa67811512b66a5467b791519ea1a82a6b711335d97328f4f4f5063461e21cb156cc46991568ae6345719e95b39) (br 139 (k 6 10 0x12d4d4c5adb3d18b4f5454589fe653d62f524f547b3afb590d397a8e9fa5a4be6a2ed4b2b5479ed242cc6b0ee965ad3524cf659d2d5557d5d9734f51739) (k 8 19 0x56c87224aa8bb4f15f4c54f4e4ee43c822ed1256ac457d55a78c35695544c841565da7c5714eb130f166aa36aacf44e4bbac9921a261a66bb0aebaa8a7b12e33899579a653aac4d57664c6c30d7655ad68dcb42af32a2d548dd2ea22a21b8af571525aa1c55a9cbe1339a94a64aec358bf6b29eb19931bc9854aecad0d14ccb530d7759176a5176c90bb5ed39ac8ab649ec53f3257f1686daecf2f2e6a797f569925653daaa1e2ae99d445f1592957656992b5d9e5f5308b29cc39091b4c67a035b448f4b8b64196abb30cd316b2d4a730ece2f8afa8aad1b52e5f472c64e96a05f97aac9d2c45a916a55d8b52953e4c61e204a55692164c2c9989f54cc39a8cb95aa7cd53fa493530cd108f459a261d267a4f62a20c56a8f671a2491a37d0eea7a7a68a2c56a6668c3e6222ca7a9cc3292acb464305))) (br 134 (k 6 11 0x45a174f5cc429aa8ab445d8529334f4193e8f11f5b09398ed1419326b1dc87893a0c55b250f10664a1e89b392115687b4686484872c54710ec927e9ea724e4852f5d9922bd3eb3) (br 161 (k 8 17 0x16153c9f4e44ed1142da2b09054b5274450ba7a0c58ab48593b4bd2d43d2744443c2d065314e2e8bba7ac25697c6895a24e88a16d1584ad419acbea0a96a4e88a36b9a16b09474e5a22c55a8f0bb4fa72b309922d0b2c8bb27c93a2e830a44d224ad4791749c45a2e5aa3c4622e2cd9c2cd3c5d91256a3c7628e5dd9c4192497a4e4ca2f3b5448e0794790e8b2aea3a5e8ba4eacced512991749d2121d0b1164ca3cbe2428dc5d5f13285a2f2f4fd27358aba2e93aec41d5493a7c82ce56658c545075524ead51ca3ce54f3d) (k 8 14 0x87906d10bc4ea1617dcc41d845461ea39945290254ab48b8aba387b166722d4812a55b3d24627a8351cc32b64e9fa2e1ee1e64d6c56ab6bf945415a2b9893a43679ed2422f16d3a8a42c8bb38bb2a4b50da5a9525d974418ce4f9e485a370513ab147890ce458ab43d9269f2ec4f95a5d97c4f8ad27d1e77085a9cf229d0e2bcba58a0e634f25e9383d8a2d2e2e48d1145e7e93ce445ecebb2a29f9e85dae629cbd27117418ce5d8832ee4e9f93f3daa8aa88f41c9d3f326b64bd173121a78b5156f9ed544be7b390ba4388758aec4c676858fe579769f3269e4855146c24c8d1b49d5d9211b6724fcf692b3))))))
(br 105 (k 8 17 0xab07b2b53659a64b510ea709955926a796a2ae15a5ea1cacabade97a86ad3161dd8603e9aeea15a9257cbcc6bb1234999c97a0d4f1f12f2aab3ade50d3d4e2ed0b51e6e59885a963f0ac2b8fe671772f1867b8f8bb51d1f1ee861fd3f4bc3d916a5c7e2629d3750d1343835a9caa95aa3cdc3449b15c9317e7a53d0c5dacc1c4573dc7d5f172468fa164550b47d864997913112db5a4629cae162172b979628745c859629329e95a1a8fb0d4e2d4a3a1d1724d5f0f27a8f92f47c8f136a7619264acad5590fa992b47cc311f3395aab2268f98687cbe8e4f49e8d14d6731f9188d93747116bd8933d9373923ead8bc1c8fa564193741ca89431f43d2622641a3f4758c3ea3f2b23f0f4483da0e8ba3e8320a89a3f0f4e8979ac49a6c61cad0f25e835389311e24e568fc3e16c7) (br 93 (br 87 (k 0 0 0x0) (br 99 (k 8 18 0x23c6d0bc3f13c29cf69f1119e8a51860a8987d2942494246c54b48933d22461ba9544145b20cb54391a4f9260d72f11730c9e554832113745cd64792b1acee45d068709f47d4e8bc14f60d682ab69e9eca61a2194fa30a2e8711a52b2a28f398ac850531641c4d0a13e689864693c529ac4fc4ce227c49b44498f6c329d469d17361c8357d23a393d10d4f8f6a79b850cf62eb28a127497b44a730d178a849b449f29cbe943178f99c4569e246874ed0b10b439ec935a8936884da5d5f48d864dd4f50e2f1b185194ba14ea50b4adcd53a29d173451216aa28ca5d0b46556a29a2ea59e89cced67b2cb491a5e4bc9351d3b48e9e4f498a1e43e5f1310f26d2397cad5b13f1f6192110b30cbb3d13c6b0f6a30f69f538a354c97b0c4ea5a8725f4724c4353142aeab2a2a32c2c234932cd0e5f5462ec8da351) (k 7 11 0x1ac8f13e42d4748d058f8276e65452d305565cd2e91c7e5ea710eb396225e9dd1c9aa5f154ce2653868a3c9f29e3e25e8293ea72c6570f03f86d47c4d494b83b9a2971ae3e25e3fa5d369192353a1f17))) (br 99 (br 133 (k 6 13 0x61cbd6f57c5f2be918b71f068a2e53cde5eaf8a2a932f95a868fb248f09945d364ac5326d8651a7c52489265174d8a327d4e49a86344b524e5628aa4cac8f61a3f0f) (k 8 15 0x2ee935952f1369f45cada56c30aea3a56265064aca31ed3e4e52b0f6830f64da7d4e106a73091730cd10f69ba4e8ba9cd616453acc833f89a8ca35a0d1225629d314fceca1545273d10e4f8b320c9f2189f45c9b13695b0e8e45cc3ad89f11e8bb0cb320cfe2bc439363d98630d4659a74ae0a3a8d0f514849acc47f308d12d53b27cafb0c26c8f61c3d3728717358c309f51e5698a6f0510761a2e4f13e56d868b9ac3e90231a8d4e22e478fa87192631368b8d63ea7c419ec4393ea34495327d390feaf87e2355e478509f4b54fd1c98a6e4ee5691c3c4e67b171469ea568da428bc1d2715126399a248d6551c9f4bcb645ca7344d645eb629c9348e568d8992d4a716a4ca0a53a7d171ac892468ba4cf613e479ac1ad92879ec41d92a3d6c9aa8e29e5f2b46d8613b2f1873521c931268290f2309635992adc5d671f)) (k 8 15 0x9323e11e56c4d2b06b438ae28f6b9391f1f2cd3e0d685c7d1343e2e9d07921e91a7a874e89d4f88f2b5630709b328654c90f3e95a2b43e91e468f29f0f2d12cd3a27cd12ccfe42a9c45ca39270714ec908b8394e8fa161371323d0b47cdb0f23e83a7d3a9704ae6aa9a8e8ba5f1f4f897a671347d2b8793d4844fa760eb511e89a564ac2069eb988195c3d4e42d2b4f843ac443d6256a3c24d1e9d2468791ea727e0ea3))))))
  · exact (br 84
(br 107
(br 133 (k 8 20 0x11757d0f47ccf093236479bd3716d762cca16591f6389b2848b5a98231cad2be8fb2cc106f5995a65b3cd614a4cc6c528d55a86f23d7656a2c9d22ac1128bb24d154ac5d9fc8ba828f176599974f06b52b3c661167f53d1f132449964b94ecf1828f8cb679ac833d0cf24cc131e7a32cc19893d808c1a3f3d28a9da5b0d4c557456b27921e8da2a26f1543d1b9885a6ae4894f3d4dd0d405318f95f4f6568712e4c91a256936389923ec15995a31daa29c892959611b47cde19acd9e5aa54176639825ac9d3314a5a93e67cb4a7c6e7a4de2a197270cba7a6f1b16a67a1f159891780b6ca09274ce9e27c9da2e99ad221c93d3b5463e2cbca935310e67c6e7a5e6862a68dd3d279895f27d4f9591711b45d3e3f21) (br 139 (br 143 (k 6 11 0x4f9aabb9ad1321c90a2793272a49394de429adf46594e59926a597ca59965da844a8ad324bba2aa68b) (br 137 (k 5 9 0x6395a23d96649669d26e21c8d24d1eb78febb176659664f95349b3c9c93731e6b01) (br 128 (k 6 11 0x4dc4d5963393254cbb3d1765996aa599267d9c4e48d54e7a79282bb852926a1aecc99b8af4de362ee66db0bb2ccb59b8c727e6a64a1c4d51b49d8e5996a95) (k 8 18 0x13ecb24c9b282908fe449273310ebb28a9aa8290c549b8935065a93945bc941455794d6e25053f02d6cb81b0d2d5fd494b57d45b489bd1d2726ea5d15539c8a3d9d5f273539089ba8a9a8bb2296a43d94579326796a6090e9f26a99a6f4154eb33d22a23d7699a361a9b2a6a9daa7615c446acb692768db1341137b2b12a9a83599ed6c5862a2ed9636d59486fe26a4a96aa70e44aa4515313419ed545daca8a8354b555712add05152ce50a2b7911590a6b714fc4dd1ba0da49fa2b592e3399ed3c469764e666b28a0acc8f27caf0464889ab5682bb0d5255594d6829d24c9a92a5aa9e7b492665ce2a5d9275a48daa7214e4b0a8aa9d667b430c12bcc913ec74e8c744926324cb2d66632cc924ccdb0e49abd9f07)))) (br 157 (k 7 17 0x11349d0f46aecad2bca5264c122a53b2445a8e9ea02184b3326664552d43d2153898c55074ac99c849fc4e824ca4cb511529d826a95a5798e5aa7c1215051e3e9b64a94e8b5a84851653ad4d62547d324895195a4984a91253a2c935786b49ca34352166d5f44d0f5d9314b5274346aa832144d66cf) (br 163 (k 8 16 0x12b46c438de4999e4849928cad23c56b04cf2bcb54f8936aa2c36d214f53e2936b2d5a35e533b28992d533a98b56a97c6d8de44d4b4853d4f99e27f364f54f2d533a99aa491aa4fa8446d074694a4c895d7d4f0c2419465d9325a94e8f4fd0e2ea41a26afaed0129c971765696a649429b22cde27a8686f1f62a9d1825698e3ea2493a5a5ac0486a9d3e24e90a1a6b2551321c47b6c46e7a86a26bb28d9e4fd3326e45c8464c1c98c352d4ac27c8f609766798f132852741) (k 8 18 0x3247999a7501257150d695c7c80a3e4cd0f44d0147cbb31d27531330cc1b12c8798cae2be4ba968b2428fdf50fa988b4cc59a6447ad5aa2d4af4f8a7c6c98cfd3941d332370d4b48da1a99c84254a38da4327236a9a7e83c4e82cf2268d91549d2d267134f93f44c4c62b374e4a2ccd4f41c4fd4f989159bc6d2d2368993d17e6e99c849e97653a6727a091b4cc89c9c9aa7299c550fb289bccd015bd0717d9ac54c9916bec850faf9374b54f49d074850fac8cf59490a5b3d20e87c0533a98a0c6c67976ada6653c9d072672143e9adb)))))
(br 109
(br 131 (k 7 14 0x16a2750f51e6aa2b3c51e6ab10d15895a5a9933908b67d6c255624996a4e95559ca16589d46d8e60cf451d393266a29c9ba8b415a463ce65e4dd5954ca0d1d350be66cbe4232637150a7648c729d4f33cd1334b12b65e324b119e6895a64cbc23d2f6395a6899a58cde2e8795552caace463cd49ccf6460cf3356264cec29495a0c8e3701) (br 137 (k 7 12 0x589825aa7ccb2ec7f21c8f2361f4895590227cab2f89f24c8729893a8e9aaac3ea7d9614c6f2651ecf12f25e939bccfa08669432f33c8099f4f3e849a0c53d9e498fe0ea3c329f49b4c96ac70bb27a9ac058e2044b51e4992ec75bd9f17) (br 155 (k 8 16 0xd12d464982af21c9f0d64991243d4f2bd3ac709cd054f63842e02c78b9565695e5888b912298fa9691ba7b1caf22f0f5d9012c59a17658abc66c3cab68a3c43d151bc894ba4e2c432a8a9ed472948d2c53d8ba752757899a5a9ac3d414f89d53d8ecb0afa3a7a23d4f2be464865e96a662ecc93349d93a57b1e2a85a7e2024895acd2d458b2c1ec9320602c727ea795e97b244788f3255e43aee2e4f4b15953342e4ea7) (k 8 16 0x4c417658b3caf27c46c855d93ec743d1e4f5074f24e9fa5e638bb0cd8b99e8f2049d1763393ec79e9234fc639024ea8a96cbd0b48517b98c751431ccf91a4331a792f4b53148692a714e1ac471568f678af3048d90250ab4838b98e19f2342d1b4548dcfc27d3a4091f0f31e62cb26696a5e46e4e33d1749e422a72f42d3349eb29c84559f4742c8acbd3f4b51b49e634314e4da9e48c91b2d9e2872f29e67896d3c9b97c8d8e8584798f414fd3d4e41245f2858e5696231d9e31d925dcd4a19064dafe53ee6b3adf2f1964094f338b85db3caf085a7b1d6719e8bb2c63a0e3645c8bd3d672464ce2e63b2e1f01))))
(br 103
(br 131 (k 8 15 0x11b1358da96acdf45f23686a723550d91a673b14e99a9689c3c5899a1f592244c7404c98d889578c927d3aab19256b322c4c93c901244ad32636a30a55847b27d1e23c7d40a366a80be02174510ba6f488ce8f43ca711253a7d6229480ad59a05e33a3c891dd561aa55a1a95224a757a2c5cc7d2b66686a2693a3621a6495b4151429cd68faaa5595b3d405399185397c869257d43ca3a364e9028b9a8a746c8b2364eabe2ecb) (br 137 (k 8 18 0x24e9fa1eb519a87dac5cdab5accb52cbe66d3cb9a4e5690f4bccc4cd531974f24893926be52d7331ca9c9c46e4e3bd7cbe08727668356ca99c9ece1564933464d9e7f41132a7921998bb11e64d535d95649236c997c2aca32ee676713d55b3683471663d92e28c978d8b505a9dece46d9a2f91f7311e99ea49ce153d28e64b448955899ea44398f9313355abf6743d772f29e21a6aaa6b7cbd3fb3a1e2ac934b93912f4f43d8e53d33a3cec224ad18e8d912a79f4989be825051f4c5a25bc59b5667050c7355664f92e2664bceccd498930b111c3396e6c4b5331be76b3e1d7717) (br 143 (k 8 18 0x2247d2b448da23e96a8ba3c4795b7d04b49d1e4395e1bc7d45cd767087688fa5aa665f43c404de2da46a599920a9ac6c90a9280c3421c8f5db575245d4d27eafc2c80c8d352169aa2e2da460729646a2e91a165fbe88f1bc4146b248be5bc98a5b1d451235db56ce2b59ab30b168b2ec295a3554552d5f435535354730eafc2d23b389ac846493f0522e3e94e6b1a253ac4922378757d2352cbe51481434d587b2c4c60a918bb52d1b2f99a87a4c82a169785a9ad0516ab1d489792a58de53d25e4153191a8e64b4491cccb5b3882a16d12d533be99aab28a4f6928aa42156bb43e6213e2bc9c93e1d770dc588f6b293e3599c9712eafaa62b9dc8721aa79a94510d58aa64fcd68e23653cc5432a72d4f5458585da8eb12350b1762ca1f3126b014e646247535162e8b) (br 101 (k 7 12 0x2c95b2326b1542d3f0d12b53a40c3c56c6c2456647a6250ca394eaba4e33c991755d5f49d4714fa92f848a725d95ad11aa55ac2a29bca7b3857966914e423e4637923afaec9f45cf487945455359e8f248d354550f51845d4a8f14a8ac6cab58c044c5a22c54e99832a9d339aa162c495486830d) (br 83 (k 6 9 0x43cad4f44793a8b12264acc56d1e59a4c87a724f95a4bd0b4b5274867b430b5408cab78932cd1e25aa324d8f011923244fac51643d5b49901255670d) (br 161 (k 7 17 0x1ec8da1a8ba7e6bd3b939bd5f22e6390f4b24eab1158da1626b4158457e8e4994a9ada5594e67a4ed474bd3f42d2d49d1b988c72ccbb86a3c8d8f6276c5d3d1757d762ed564351b4fd27297175991c858a324e51a5eb39d88f21c92668a324cb3cd86655d47af88daccbbb991619cc72b52e8794c1bcab22d764c98e46d6a8b8c755d27203175997c49c874ee8e97a7e22c7b2ee2e49cc3ae6a5c5d666b) (k 8 15 0x5ad052d4553518e91a4e9f94b5662e24e97c8ca2c5c97a6715486ce4bcc745d5746d21bfcf499a5e82a169689ecbd338a8b998b85a473d93a435515eaaa4eac9229c91742d2d46e029fd6c4e5018ba5a4063690d248095a85a36908b0aed5558d014e55b9391b9fcc431c68a9299c9ee65dc34aa947556826a591346e246c2ef1721bc852d06d2aca722ecad18c931162b1764f95c4f95a999890b48531a484a94ab11234556aa3334ad31c7b1a356e46bb08d91a2a8ba4e0231d631ec935549f1153556243aee1a6344e917b8a62bb22ebb98f7f1768bd8c56d553928a91324648c7bfac6aac35661624a99b0119c9ea4497a424bd8b56d1b43aec630f65da4c0bb3d4bcb121d769c9226492f21cc986accef4f)))))))
(br 93
(br 99 (br 141 (k 6 15 0x832035f4bc919261666f2865ea9a774f14f4bd3ba0914978f6a9a165311e97a9e7d29f6b47c27489468835587f47d26d10a1978a19ea264f48590ad4a7a5ea1a0317) (br 150 (k 6 13 0x21691a8c85a6f2144d3d14748d316894f4be8229555214fa26c435a94f6745c2ea4e35a2e89a5f3b146b3a5e89c3c27d0a9e96aa1) (br 78 (k 7 11 0x17c4bd27a09a28b84d9431747ca73467a6b0a7a3c83378479245f43cfa113150a285355a220c9b8ba1c21d1e4993e43c9327c41a766f5ce9e2ac9368a2f1313e4ad3d378c211f3b26d4e27650cf62f05) (k 8 17 0x4ad232271f25e8287b2acd68987d45c46df45f43c5482a264bc9f57d1f53d1743d5d6f2268281be348ba830b5e452cf4899094f5e56b14ca73451747c898d643e1c53e82b0a3eac94f98f6c1a8fa46ef62a4f5174351fa2dd4afa9e8fa2e4bc98d3d795ac5347c8fa9c8fb451706a3e91bbdba9b50d2cec55792253d1138190a8bab1019cadeb4959415138a80a86a6a8ca46c56eb9905d378a63d9962ce19a1c89a4d1e29d171f847925672863e1ad0521d3e1ad0528e8fa9e53d9ca794e8b8cc30aca82a037d2853b3390120c1ed0e2394e4bcde4110b8fd2485a3e8bd7c89a169f0d653ca7b386641501be9429d99c3e4f46b22f051264fc4c6363)))) (k 7 12 0xa79053061e3790f54d16a0a7d230a127a4dc1422daf89a4e6b13ab14fc5c8b93e24f0b4550f48d1726e0a4351f90946a7117828961166312d626483b8ae4291317528829054851a649631743cde4dd1f0d65693d4551f829379089d58c5c4de2f533d847e2f0526f212c53eaf))
(br 89 (k 7 11 0x2c72345d2714e37a5c37abcab08acac97a2e8356d3a499150af8acbd1724d4e1847f0fe39cbc872ac931932859b32e7264c5e3e4dc2bcae3dc5c9347cab0ae15c86284d645cd13f8d145e3e53cbe0222b3747d2d09b4a9175292d5ac043065e1fe4e8fcae16c7) (br 99 (br 128 (k 8 17 0x16aa0a37532d654e4e8faaca796a539154b49b996959571b49c499564fc4e834724e40a36262b0a2a9ca7a50a54cd28f1233487a8eee264d125a8dad6a620e659bc3f127669fc6690e51a3cafa0c8c1ac8919a50a1e9b1cd0e1ad6b29cb52653e3786b53c5715ea747c2e99a87a6cf61123e8922e90a5a87d20c954cd9c4e9138d93e57e4ccd28556236611aca751cbc61d4e26ca7bc93749e8224ea4a82854f49568887a6cab5ac2ca58d68d88126447b1a8715e9f4da1626ce64d52310e833d98152d3d335134993d174cd0df132059717) (br 133 (k 6 12 0x9b2df7717c874ed1f117265365391765a3e9f23e9d8cb47d3e4b0a34f9644fabeaba4e1323b96aab978ab8fcac9b95b53a864852d456568fb24b0a9295a3e514a52d66282a2b0f) (br 143 (k 6 10 0x91a649f11a50c5c8ba46a713e7f22e892464ac9f66917225422d61e930a48814494e9f20d398b93991b2c1053a4a923689265a912ab) (k 8 19 0x12f41c159a1a0cde50e2e68933471595050755287391a24ccac478828f2cb1ed3b1bc938b843a0d329f0cb918af23d0f4992743d054fa2e4849345c49a5f4711a49ce491a4f2b25a958b590a7e7a13932a0a4696a66cf52b436ca4e51710f49a2f47ada9c91a6e9595951662b093156517d2959c9959bd8b0c3d2b27cc9b792b27c6493f4b19d93909231924fd0455a64a720f17de8a71ec6b32cab1178791e4fa4c23d4fa5ace26c879ea5e26d6f21e4289a0a43ccb24c8224cab4aa770e24c891594392a4c52b5660a50e2620b41b7a77324144ec9b32cab33d1c4b28e59242438874ea7ca0ab2c9ba835b2c4392a21cfe4488f4dd0749b4426e0e9b9971713a9911a4c83599c431cd26a757893282611f4409264fa9c5195649a649ba7b17608a1a7a64d052b4c63715)))) (br 85 (k 5 9 0x9d3ea4e8fa0a85a7c8f2428da462c5014550568a3eaf) (br 133 (k 5 13 0x588f6478ae4fa3ea713e378e63d9063ba024d9624791f4dd4f170c1988c12b4b196a2b0f) (k 8 16 0x1011f4404b1879398fa7e9bccd4109f5795a2b48b0f29f23c898f81926b1e53e878c9083358f29f3455e9d9989f1846b354c98a88f2749f1054855a8123ec953847e72af29c6a93a9f22b0f58827c7b554852962658a748123d1b80c5c4551349e0e82822e0b331f54f8f8ad47c14a9d57ccc44c550113eb18bd4c4dd1f4048957a0e4dc8f204b1538a54b8808c634abc9647d0f4153308f435627d16282a9c2c4a383d04aaa864791353e3e99a2a44ccd23e0249c9b5392713a6a8e4a558c5d3e44d0f47c609378fa028d9026a91e3551b23d6208d5793631cdc8123d4f1737d1c29d0d4055e29e7e40440962a787a6e2bd0f0b157cde2e13a58a1a40a9c4354e8b20e3e2c43da3e808a7404deaf8388b1bc868f64096237a9cfe20286a3eb145c458b12250168abc48a9d1f23)))))))))
(br 100
(br 143
(br 107 (k 6 14 0x1354dc9aa7e9bd260a96a264153590a72ad2941ec835388d45d66c712685882b1d374354e4b55ac122e264a745e0aaf) (br 101 (k 6 12 0x14b48505044cd6424860a41626ad28421c8141d4e999a2ab2944f9179091729d853452b46e0a45e26bb11722d3e87a0e4dd0d53b0486a029c9394b62e9a88b45e4229453cdc8b94e9d46c68aae0aaf) (k 8 17 0x35a16a710b539eca514ec112f8999a8284c9432f42d056885f49d4eab107284854e89724c9d20a66a855e1054e8c7205453c9224ba64cd2bc469354bd054e92e579ed4e13a20a9d63a1aa72bc716088ba4e9d41cc10814e99aa70f645a36af56b0c25f1b578415233a926992844c926a514e49a351742d8eb325e918599432f24d0b415a258c9d4b62e19b6353d2753863a2e60a749f2bc668d6b3a2682a8482942285052e982a761aec3da4e498d6858979ed1b5794a4347b5ad1b4581a299cbc9e3462682a7482a42344d641abc53b355620a43a2c9aa5a9c9567d13b1729f331564291a21d131f53ad15d85293ebb31d1b2ac811569111b5565e91a2e8595e45922995985390e49a7485156972bd5acf)))
(br 131
(br 128 (k 7 15 0x15a4e9d44519485594a512f6199e658c36d92e1274e932c35194a48d2b49c9728d5629d4332ccf1fc975686b21d2b45d2f57cd415f234ad139ad348dacaaa897c9d2b45e6b4912b63a3657850a56c74dd4e13a6798650cbc97cdd2b4cc50cd55715) (k 8 17 0x4d642c3246ab186af0ab90a2edb09b27e5e2249b28466a655d25e95a7290b45561bc996085c4f64f85d274cd55cbc9318b97a573b538933062e21a55a9c5393e55a6c56e6a8ba3695a72a16185f4ec4c9a253aac53b0cae8c351b05b629f214fd39143351431765813b354851b61a8caf6bc5427e8ea9a2e9182b55e9d07d3595a9f1424861a336c255a9c51a4289a4d8612136a74186a32b66a8143457943156bccc9393991a2e0d459436428a8d62651b1354553912453b2c856d90d90a749110638a664c899449a2a3335561cc931ac8a935909ec35d3a86b2c2448968932ab19b1b5784d6429d1179ad248d956287354e90a57d044d53a55ce55acf))
(br 103
(br 137 (k 7 16 0x11714f3e8ee20c53cfa7799a2e455a2194454151220c7d2050a13e409a27d1dd1765a741f4ee37ac244851d3a93d840c74749d3b7311238a5ccd999220fa772253213a9fc550568aac379a220ccb1c666584d155a8c46cfa37a2e436661dca1ccd56a50d151a2e4893e55917528651dc914cacc688de40a66558a3a4e4ba2f431328bb5d3a45d9aad) (k 7 20 0x294ab1dc2258e55902a735cb30c75395ead9ae31c8b28d669922a8d1465999aad0f2908519263da5edb14a8b5389d688d63892f3b87b1ac8b14690b5d064ed5b51c8b1b645a9c6ba1853a74a0a35960994182bcea3da25464f92e498fa515654551a28d3aa72958e49c4e99aa732d5614643a74811f48d29490a1ecb1ac775d84f92641d3c4593f7325e90a347d2043590e4594f345469959c3539))
(br 107 (k 8 18 0x60c5d0f49d1125aa0a229094a609670d50c26aa0a429ca748156982529671310d4851161cac50521294b386a229ba2e7f12b57837a748156a24888a3ab30d93a0a87827e8f37909478b82bdbf21c9f90a2f4749d0fa194b414414afa3c853b43e561474ee6f214150fa8a9c5053311aa75794229d4628c8ba9d825994714ba8a73354ee5609d90a37415a53527ea3d661a186a32ce27151822ccad4166ea1829ca54e98f2195c2c8ba4e49c93a8289a228d90f46e2aa36194a5989a9354ed378ba5a32e36db49c96a4e8da8d5f01) (br 101 (k 7 13 0x2ecacc0427cee329a22ae561b65593f332830b9b89aa8e02a7051a973545513415862973541461c4e8e405156d89ba872d445154ae164ad4515e609770d91c3c8795a4f94a1354e93339ac291b6d1b5792346d7627c5793e6094127d4f3306b1655e4f94259c548a93e27d538294f27e42bb42e6e05694a9f4eccc4ec062717) (br 109 (k 8 18 0x10f4fd1711551c7527532ae947689760af8aa645795ad14b533878af21c9f42e4e11597a36af2ec878b8a11f496a361662a85a651763cdc2b6028584d926af21e8baed3342e6f4f22a9998e1332866ea2abc8731ca58bd0c1354e8cb159b84e89232cdd4f919159093750d4f5252da281965f0142c5568eadc841369d95f2f4d66f1526ab084dac6a78f72f17caf9bc8d8e9f856a74c7204336a3a82af5fd0ba18532b4bb42e5f378b93342e4e09757cbc15f155352d5251197d9d5713548e8e4871ac1af2b7aca99a174f56ca39218a8abc8d2d484a09412764315639573713750e6650d5ba39375855b53e172786a9c4be86ad8a74441ed4f234851b3069e28e55a9c9f42e4e31e2e8327296a028a90e25aab25eb08531845da7986bb15661c558e4e4c7938c12b62f13) (br 93 (br 87 (k 3 6 0x21a489825093aa7) (br 99 (k 8 20 0x346a29594eb2a167d14e4d86b24c9b22b2f3350595a8453de45cda2a0a56418438c7374d8c5cdd4f6726e4ad67a392d41617610a08fb2f4eac696a4e18b1ac9b9793f7525a4e90468a2f5f9bd54499154694ab315f9ba1f5b24251c7d9787d2841551a40942b30b3439264fa6c4fa9e6f4f25a8ba364451ba895195aca5990548616add244bc9f539662cf4749ca8ac72f95d0c8798614f176932f1125293b59112469355094aa3142cd14b21a38959664dcbc5f19a7f27e162749f13b594862b0d04da24812141ed0e4d90a9d22a52915294ba42a865e294851746bac8831028aa74891064da14a551852d05114559b0117326d2b9792f0de4b60d5321b3b08326e8ea9a1e931369fa7850cbd6f43d534ecab24da212645502a12143ba358651d2d56e2f13) (k 5 9 0x226970fe53e564f88aa56b3c361e49cab9788799aa180a9c2762717))) (br 99 (k 8 17 0x2ad4f56c2be1a82a4e4bd052964291cac938a54d64287a2f4312f5192148d573714b4bc289a22356ea2554b390a7259e1e06b49a9caa8d650a6cc11423589953aac4c8fe5091ab39b855a9cd12cc9aa8aa8a7287cae86ac8a79672f4d429cb350e5e4bd673366f411464495e609415b53b5653b218684bd86a309997a6e2f93e49aacb389c544192624da24ca2e132529ec9f24c20cf649c8d175388da2a919151f52346e6e9392f89d0489dac4cd745562a2668ad11159799aa75584e90295acea72acaf2561dcab89936a16189b25e1d55e99132499368ba9567010d11a27750c4bd054c8fa6893e9b55827d0f49d4660cad8625619cc1559634ac7f3d86f1ed464ad872f2569f25aa2a0a8ac3d4e0d129e6ea1a5680cbc3a8d65397c469fc25cea538fe5ce5f2745d670b) (k 6 13 0x29c2164cc7badacf0d5393f2745c9b12386a0a28ccd2bc99a4e8ac369f0f14e242a79381f53a6099aa749c870a7336030d10d53abe1f2b21f13)))))))))
(br 76
(br 107
(br 103 (k 7 13 0x79458c33b95a22c9f4a8398fe9f22c97419535bd1b6dad41ac7921d166da94a722608b0e4de238e73d44d4b8d9170f69da37134eacc43d1b4456a5396644a8c838db1b7731b6398f63ca5e3687a3e28adb25b9b61d0f8ba22af) (k 8 16 0x9f42d1f09d85a9c4e92b0122ea39174c52b4453e8f88f8584dc5c4fced471138ba1f3347d0b6aad45148f46d1356842a04db03dc7d2745d1b8292b89acd071b643a2612698c7d0b829312629ccd44532ab53a25a8f9026a87f47e37014cc8d9ab0b10e5991e9d5a89d29d46c31174194a49946619664483d9371743d4e43d07505130db5651352e6aa0a7a52d1336e731749c6da2f1b809471053dc5e3e12a8285724c7b36d4a4d87b4ea9c284fe36cea4ead425c4b97c871dd2b8fade2d4871747e279275bcdeb385b1c2373d11345e7a47ad489a368bacd3a4350f09b9ea67175384e91253cd5178f89ea9298a5a8896f35acc9b1aa82a4c59a7435a1a1acc75a93a9f224254732628123c7d196eac2aca4c5418293a86a9e16c1))
(br 109
(br 96 (k 5 11 0x20d1723c4fa0e87a2e26d5f150b19268f27e0e9388f4361e8bac457ccd0b) (br 99 (k 7 14 0xcf24c3e83f89e4150c7d41a7448d1145cce428f24ec7513f2720c41c7f418ce809053aa709d53a8c4f50153a16a113780a86839360792149d80c8d1719e8bce52753a1ea509347a2aa199e22f3d454286633a94649d1ca3a2e6713a52c054e28536af22a8383f93ea72024fa3c714e84793ea726d42067538e29d1dca157a26c3089a7a831dd076788aa0d313f92650c874e93650a16b5) (k 8 17 0x2030d1152755e14eaf3a90729c4e5319a84ac2aeaa293d4c49cd0e2a9d2bd9e33d2a29c89a0e53b3da6b11074c59e8589ba871533d5e15aaf41d4e4cca72bd5627cad43c545699acc44193e48a1f152628795a2521a09b35456627558b344f8932755e4b811d063ba7489aad1b0474ea370767ad41628f25e1e06b22c9125c955894249a3c9f8389d13a66cf44e9028ac1d3128abea0f2707f27e4f0d5389309d8ba4e86a9d5ec3)))
(br 105
(br 89 (k 7 12 0x4ad011d50529d0b4f95f1f23e4051f42cb14f90e46c6b4051f5794b1ad1f42d4f172b61ecab8f8ab5388f90f2b85a02c713a8d96f62c91d151b9e89ea8b3927d012991148d1b55d172168bc7cee45d3b156a293a9109e43a269f3291755c589dd5acf) (br 96 (k 6 10 0x47b1c8726d1741c9f10f41d1f9b88327d3a2b6a0cac4fc2c4fa6d8e41d17bea9c4d9868789d4f8834b94eb120eab) (br 88 (k 6 12 0x26cd522ea19371dca3a6e5345e3e224d18390745d0f4dabc10136c5475415a29726e5589b5aa7c25c8b358bca468596a8bc7d4f3b84a8f6af0ad4aaac8b8389f25506cf12a9b91f33c9724556a7) (k 8 16 0x950da4eab49f2368f9dca711f23d1b5788fabca14988f27caf6789322c9b52a16137569cc57a3d4e23ecf4dca714f071266793eaf55b346786693a89a5e8f8383ba5e8bc7c80a36679264ec1c8da768f57825e3ecf4bcaf4ac9b12f4e59e4b93b075590541c329174bd073993d234cf4ed14328e6244ad2049f4edbc56cd685a3c4f465204ad245018fa0eab53b0c22b354ac80c8e0e97a168fa2e27a4399a772555e47d0b11e9d4f91b2ae2ba0e9ca022c87741d164392a4fa3c44ceeaba2e2548183ab441d1e49a0d9eb510e21d1e1dc9da3d5e11eb54d847936b54f90121d0b216932254244c8da1633a3cd11f49b2749f12657a858621e43a3caf26d4a4dc58c771fc9d619264fcac47d0f20eb69596c3c92a43d2f6894a4053b0b1864fa6d4e14e67a3e83a266726c23f0729c9b4a8cf47e270127d56c7))))
(br 103
(br 137 (k 7 14 0xd6839f495115519aa4aac427c8330d3a4890a4baacad2942b456d9c56a372714a6aadf174e8aa94a8aa7522b30f25d563a9a7e23c6254e5a1e4314fd2d6a95610647cee47cd4b32b2814e90151cad8dad42ce9625a37ad4a52ce761739799c33c7d0749c11b4711b31205064fa7497a3f2d558ab2ce36c7077105075594a1e51b5a89f1646d58847cceab46d5acd) (br 131 (k 7 13 0x41986b124c41aaca52b4434d68d858a553d225163d93d49842a548927c9155abc68906538d120d565291529d62a30435469d5395e528672bca320c9f275568db1c50f32bc8a322cab29445956af2c6b245551b488dcd52f45d3da4b34237354be9248d2726b1ba09895a62a61caf58ca4a744593aab31e72b5) (br 143 (k 7 17 0x45d5b52d0b46cf2b3294ab2b4870d50e915357125cd474c4ad4fac446d2a569665384a912ab978ab22e468babc20d62438a757a5c85a46293851077353caca933d21e952b6a64d6fa2028129280acdaa8dad4478c35393e5794a4f50112f51696adce5662d49f29d0625f014f49ece48327d56c722e859454549a8fb31b98b9cc54920841a1a771070a54c4f9238b2934546e7a42d1ba7912525694c55acd) (k 8 17 0x7b42c6b13a56922ab1566695a57d540d7231ed0b446635b056c2e634915f010cd2c556adc342453a4f91b4c4f24a99a52848a72b54349d27cad618b52b5260b6159473b52d0b1867b0f6935384890eb5334a529ca30a63354e51b1cad41d3c13e459569d28d6223cacaf29ccf58511722d064b92651d3c55a36951065592ead5a845556832958e5783d92655a16c72c4af53d0c53abe4bd23ab98e93a2e49c9ece51728a912b6ce445271176a8b3a7293e2d1763a8ab7cf6aa2168da232745eb624c45d0b4edbc85a2f4513e9cb544eeaa9cb1d1ba791145c56c6e924552f42d2d49c63c5d1ba1893b54ab46c48d156aa36af1a22228a8f76750e5e8bb1c938a668a8e0213b550ef011622794657a7e1ab3))))
(br 89 (k 8 16 0x12e9d04fc7d3a20a9d4892ea712e4ad3b25d1b97a7e21a95a228dc053329d1f93abc4e92e22d1b5793e52d0b8fa27170834e52b919568b88b946979ec8f9274b46d3b0938fcac8f99c47e5e8b91e378be3ea0d3a1d55b23f4b1393da963d137444f68f99d3b2ac91a4e48cab8fcac45e3e835391f0613395f392763d956a722651a748ba0c1d56f15ea7979354163f2b8a847c8c932ac57c5c95a468bc7c5bcae3452b8f94b4ad4f2f8084c4f2d124e8fcf49b1595165eafadeab84f6849d5ccd193a2e8fc04b9a3eaba2f71053e1d513049d9784ed7e4e515498fcae16c7) (br 87 (k 8 20 0x13b2b41c91a8e1da9c9da561ed4e930f64fa0227d124987b24d1753a6c4483fc04673b9014daac9d91628f2325e3603b8e29390e6b24daab793a639176b25e3d91e48aac55c6e3e45cc7091a2e8f45a371f10ebbb0e23a468b8f66bad83a92a21d422755a6b06b809623f95a779585189eb554516a4aaacd70109143ea625449a29562561a8dac41ad1b4795a9d05891f2323a1e4ba4e0e04743e8a43e1a1951118d3a6b088a5f2b4ee1e3b26a68a224983c99a51b1c779183bc8ee67b25d4ec3) (br 85 (k 8 16 0x958ad8f848c7d054e92e60a9c11f44cfa9f4e88525c9d53c1c4bd234163e5cd4344c89c7c44d3b8a9278f93b53a0c20d4e14e6744cfe2fa6e8e13d97a9c418be3fabf15091cbc5f53c2d1f958a74551f9c84f51552656bfa9d1f24c8fa2a834e47a041a0f2f63cff1514741d2b3f89d418c31f24c9609d538a767c371cd2741a0e4d9432f0674b51b3fa826ad8323641d1e5e4be3f1306124cce0ce3698485a8a369525e41a0e2f926a3808518fa8341c518d23e92a891fc2860a4a99aa714e44a6d3ec7) (br 83 (k 8 19 0x2050d15b0ef0b30e9683bb1cad8616d062167949b1c858de1bd0b2fa0225683a1a1e5053199cbe82a86a46750ea82a44b98d695a0e9f0ce1e4ea1050a4ba05860f64141a749b2163d8338c29525c851e50549a94215158684090a672444564640afa869d53a19498a3f750931fcc34aa8a32d8c19d2a2e8ca8089cb0c8ba1a9b3a906790bb2d20a97946b18833c8a396a141d4833ca7a491862f9469d63b448ba0e9e93f19d518694b1ed1e4c52f4445947ca48b32b20c4d8f641a7c43c9f4d8f623e67499064ad0f51e1c4c53d4dd4d25e4fa1f0b47ccf7508bd1c49c2d1f33d8c8aababaa7a8f91fb189f20ea21ecc23990c26e8e24e5642d1f8793e419e58ecd07527c814e915194958692b42ca322a8fc3c61a5649d1ca383e2f90b0861e9b0de3da0c4d8f64193a9f63b04304958691eb106110e3d994754153aad) (k 8 19 0x11b4b49f1fe0246c8bc7d2646e2a2263c88212e8dc7c8f1e48143a0d3a1d50f4ae1615b3c8ba17549859d47f25623e029345536b5044d1c572762a4552685a8c4786066a96a3622c0536a50914784d88a9aa8b2060e8f5a811c798396a8f4e822d6a8f5084f48f4ec1ccd5688f10747ad4a12f84ea3ca1304ce1f49b518b10b124d235cd1eb5304a33b8fe23e95a2683a7422d2d8089b4acfe85885a3d3ab516aa128d3e0148e30714cd14e8ba8f28444c5893b0743d1eb515b46e0ea34b88da564da027542c932744050747d0b27d1e04696a3647c05154dad4878e249a161e49342d155aa858ec3)))))))))
(br 156
(br 60
(br 99 (k 8 16 0x36c9f20aa2cc5432465994a2d4c327ca32947e45cd146a864c52d4ad2741d2111e41c8d4e0ead4a74a1545273d061abc19cd7618ea4fa9c1d586b34e8572b649acc9f1a261a2eaf6a89542857b0d171f4b31864f90aa7508539267b24698a5b4b1234195e83a6c97cac91d6d6a1b6a72ccb552c044ad86a38b491a25d2c4bb36b59ec53b2e2e52cb594b2b978a5256a59973d1dc5794a8d91c7c1066da9caf10625acd3a0934aacc972149f2bdaa0a668b36839ec2ba0f4b56d3b36d6a14e59a74d1468a72969dacca336d4acf) (br 97 (br 106 (k 6 12 0x27ccf11e50936b508f4e90e4f9364689f4a9424592eb30ee45cd6ad893cf5964d5174be3e47c871dd1524e56af) (br 162 (k 6 12 0x2154e49a8441d4f4c52bcc95e2b9a636ac425445c2895cc92bb895b4ad1f9a92b4053b245a29d0a719c9127cd74e89d2456665) (k 8 20 0x9aad49512a4291a58b44a1107404db8ba8e8a971615ad9198582851d5189e757956c89d3d552cc49d17ceaf259c04aa9672b9a86b9671359c68d554f11749e6a68c046bcac87a7ea39ae93a433126a32e2f1fbe91353c9ac1d2b24ea3cc4b5a571f13d8ba8e8a955456464ae0a4cc6791eb12cd014ae6b61e197125689cd49aa634741482c8c83a8e9fa4e41d9e6ba3f7dda9654ed0510a329118a9215c56ab292182df74e20e95a3f355c44dc8447d4f44e2e88b44d691349ccf9a89a9a30144e2e82d873244d4f4fca7a271735ccf4c51f2769193b4acb3a7b23839ae4f62f61c5a744d9268a86311e3f99e6ba8c83a7d3a688931ae4ba754212347c1ccf08aa3c8733e0f0f58823ca14ec1d31578af344ca2aab3ab7074f53135ce753))) (br 101 (br 89 (k 5 13 0x14a6aa024d4a50969aa22528be3aafa9f4e9631708fabe2f231314e9164889d3455ecf) (k 7 20 0x13e9d021c7f689d49f415011b4db5090a46848936d52347311a8f5892a13d4a90ad5234b1678cf1ec359ae8f89eea5074051f2286b284362549f36c531710e3d93f88b453aaf1a2122cf41d62a31a610e378e6285aab11d5010529d57a94234b114a3d92146a743d9948ba9a9aa227323d5ea7)) (k 8 18 0x9d07d1ad0723d4645883698d50f63ba755e5288f2bc952949d53b3c2566e47907a9ac24d47725411e8b1dc9583a7a98a8628e275313e318ee9d6789b0f69315e53ac420c934eb3da21270f2271747c0ee831053389a3ecf6aad427caf29e2e48d178f84f95e5191a4a962d514a46962489a2479474523e89a62ad91729e969da759eb3091a2a2a8ead10a768b4d6227c4893e4ea9d3313acf5ab6c13b59a7457b548f67911242ae8b2d5534d34ed6ad7))))
(br 44
(br 99 (k 7 11 0xa30bb61849538579b4a737a841f50a1e836d4e5d99c5770ab2a835112f5056553b4cc2a5202b2a7a48c8facaaccbc80a57414eda61c48f2946da855e2029ea847196ad457a5a538e24b89321d423e91ad1) (k 8 18 0x184b334c488c2ad34425586429225694a689b66b99624ec336cd75185a95e688972bda630db70732c5ac4c67a02d7a99cc699b66894a22691ad59e1135ab3cdb8a8ad28c9f284d15d8bb578b18aa9fc1c9343c9f2a296a1ea33444f60e98abc57d2367a1e57aec5d95edb58996048ac4d12b55ec329eada868faecb335ccb18645d76659af6322ad3a2a3c34d6a5192b5792b56d6615c8f0b5538d132a261431727d0f47b6d7616256d1d33454455338ba1ebb47d9620a52942bb2ccb56bcdc30cd157962598d35d8b30b12148d4f9a2bb28c5890a202915291a5092aaf6591332cb32265a94c5896a4123e899dc1dd223a91a4a9673d15e5991a58b459e33cb3284c314650ad42666152aedaed5))
(br 52
(br 99 (k 7 16 0x4ef1e93a3c7126e2e3e93750d2b4068227a9f242216928d33d4e27a4d8ca8f136710d726eee4161e7d11133cf6484921d4a641d1e36ccea76188f47c8d11aa71bc47b0d5e41c9b13e67a3ea719f4155a7420a9d9aae21eaba17657c145d8ba57c54da2749329d2aa112a1c4a12555e1dc950fa4d91f4f45b4a9ec3e93650b553a12a44d2b9ac5498b3c91c7da630a454d65ab5) (br 90 (k 7 15 0x1072bd4326cd335c838a189a6236cd72eccfbe90744d3123e20a9298df47e292091149225467d4ca62faad5349b1f4bea5461cd4e24cd7d2469a9c7169d2fa1869d2291336c89b5cbb9ad8420d0729d4347d9e33db60d6912b49b618a75daac909152ed6556d1f699af370636b9a61f59ed5) (br 93 (k 8 15 0x1373a8fa8f2ac4794e0db134ac9b29d8622627a7cb113e7b21c53a1f2365843a3c7123e7d6797d5ac932433520a2aa6a6d6b815d8f1c62e4590f4bd86a0a3c9b93e97a9e98a029aa9db69d07711661a3c9b4e89ea3c631dc9b2c43519522082958cf3b8c69d2ac9b3e90a23d1ad526293a465958555535114aa954854e89ea02c345d33a993d4c52b48d1fa2823e2e93a1edb20a31b5ccb9b96118d53242a4cdc22d14ca2268fb3d56ad27a4d46b9b53a415154d6a61b5494d4d336e8a13a919b66b9b5499b956a1) (k 8 18 0x11f4f9371718422d3eb111f4f89f8381cc43238ce37c1c7f11e98a3e9758b0c0c247e4e9ea55116191a222c31cc7b4f8ee45a9c30e0e222cb53aaca9a6e558fe45ca714e508cb23c854a8da4fb0d3a23e8f29c398954795630d174eb2d6212343a9d0113d4168a47ac2a9b0d5aaf0469431727d0f29ead9014c54ec34e84393e9d20ea713e57a6653b0d5a25e8ba3c7f2bc8b93e8394ecb58956db0a122c1d5869524d5e11f8baa6a390e55abd62d5061ccd3d47d5a6a8a99ec9f57b5c11a8894e9d54d862bd566a90124697c7d5a54c9d20e8fb2d62d30775594514e5586d30a8b9269561a7488a5d5a12a488faab54c41d1ea18fa8f905516629d5882c68a42a548d0a7988ee839ae8fa7441916ab5784aabc8d2744aa02c32adaacf))))
(br 20
(br 28 (k 8 16 0x18ea76186d36d765986712c955585b06f6793eb312a36abc30e6a368fabb176ab38a74274e2538b313c6327c4d3e82fb9d2ad3a714aad42292a1ec3307d5d96735254c2a50951b53a5589d13a9530ab44d53a3eaba166579563aa752a5295a20a9d3686396a559669d2544aa9447ab531404c25103ba1c618ea559c53a04f28cb5479669d288870ea8f5685ac3cbeab44e84a1e9d4a72faa69852ad122a3a8d132c7d29c5d94e3eb0cab20a51acd3a274af186a72ac55acd2a12b611865dd4c69cdc61aacdb5a85a9573507495528829ed2f0e2c30e24b12a368ee5118c479bd372944e9768f94eab5689d15ed134c4eaecab29468ad5aa910751c43b9b69d0ea3d2c2bea0a919a8bb31eba1569d156599a65a98e2e89d3aa9c3a957154a86a9d491175a2a1) (k 8 20 0xea710b33d95606a3aaeca74389f30c5995e7b2ac310f66d13e5695e7538a749a8da0b475389f422b214e85d96653a74c28d26a80b549e8ea4e9859a8db23ec730a941ab134bcdb9a889a96979b73518f5d38ad42d67a2a6559ab13156db4bc0b34ec4d432ad07b0aa6a29aa52d64599566994a95c166a41425e82aecc34ecd4d52b462354b5ae84ad494edf5531a7370eed590a44194b52cd3a4d9560b38a8b33a96a6aa74c22e8512acb3368618f63aa74e21d5152d4d51ab21075b29aaa6cf522554b516a7556b4435505188b09aab49f4711766a11e55aecd531ca7ae81aebb31e7a61a670515715369a2a1))
(br 12
(br 36 (k 8 17 0x41692e0b0a6b5051066a9d09ad04614ea42ae9c4524ad1b52130aba8506d4c4711153a8d0639b7494295a3aa6aae84cd1f454bb33cdb3a8a33538ad446b544d966478ca56895a3ec2cd4e2a505d5a95a529aa0ba6dad5052b6c22234b1a72f36c6acf45d416921aab5aea429130a3086d5ad19e93df6c341186699b6b51866a09d569b48d6141d22a6233cb5356ba90ac4aea924291a574daa115e30cc26a8aa35522354414f4da274e21869d26ca74288f244712156a21491508c35955a2d5450f445134552b4d50cf25d3a6a936579b4a117562d1) (br 88 (k 7 13 0xa711e2bcb555a8a4e94ec31b65793ebb2cc4789ec54a528659a3f354153a255352d5055589da768acf0da1a222a743d1b4614a90148b2c2466e12a731c68a285561c4914eb4c6591e689425996a5d8b3285a6d5) (k 8 20 0xe92ab50eaa516a9d134ad059b0d3a569b419432a57ad4153d27a354e9225052a2adaa0ee59994955284eaa6c314eab24ca5568428ea9f8aa96ad44aa94ad8098441545555494e92b3116a568ab2ccc3254b52b692276624113a528955a89a274ab568529aa9513a5a874ad14a56c053130944559862ccab30c619a8b32ac9ab0f32c2832a8a82b0cda1665d9ae639b7354856a27a8fb0cc732c61196b32ac13ed380a2a23cab678632ad4d4ead52a1771713b33242b552861a5e1bcb54fa75371864faad5a71055454d5308ca3549d2ac6129d2a254e213a715a85d25447ad465b55225f44556b4452a0a9ea920c533ae82aefa6aa0ac329acb0a74e90ac72d52a294b50f4411346391e30d534bd3a7512a559a9a2a1)))
(br 4
(br 36 (k 8 18 0xab4dc8f2bc1b765115555153541692165a4994a4a1515d4955456024154522a82c84559863e8c33538a74104db5d99e6391e5989ab1cb33e95a98965185355747d4cc9d38a945594ad51014dce26aaba1c4a59a8438ee6da745d2b4852967da4ad49a94a5a861294d50ba9e9aab513a7da48a7ae890abaa4a577d1a65296aaecdcd5d493513a9bad45ab549a91aad576020db4147d4ecd55db0a442266dd9545329aa2a855594d50f46a995222e88aa74e21569d26cb33e85f545554d5144715da74a7428a70d548a1ecf0cf4e8aa45aec9ea3e8a97653b4cdb5a843957655f55ad104d68230915535a2714e89b29c8f5a9aa52857914d32752146867a74af4dcd5368a0aba5acd46148522b1) (k 8 19 0x710654ad7630d4e559662155a22b375f75224cab30cad2cc822cc5f0ca8290ac30ca8a90a61256839f4e29d07d15a614ea5418ea29ec99d4c6d92a4795a59cbcc2a509eb4c388829d2bd2d6389ea3ea631d9954c63df495ced561ae6dd9c6bc3e6eb507723d3a4a96a80b54194b52acb30fa618da714e89d094851b44e9852a1855a13b2f27d4a275aa5105596a5994e3b9853a2e81ee2a5aa74e20ab0143c3d4a8712555ad10f64f89f36ca3294cb2bcbb16a3e9a29da98618bb2ccfa53a74d1b0830a74d1a28d72ccd132e6e0d35987d415769d4dc9bad4ae14e5ac1d2b20e8f94ead294beacad1558d125468926af2aca52d5aa9109524c8727caf29d5625421e0e4f9f43ea3e7704d6792eb34e85693e9d196910b34e922970db9aa0abb2bcb547847d9e7d2544f92e57b4daab1))
(br 36
(br 99 (k 7 15 0x4f4cebb2821ad21414fa36a7425e6da74af4b66aaead41887d414a51766aae885454daa1262388b330ca52ac3d91e41a9d3a26aa51b4fa2750a20a8ac855d5446d468ab2948d6a89aa7a22a74d35a9841064798d1bcc32ad0e9d30843a5e20a2690a74ca2e8414f4da15661a74e204a37a8e91a748f26cfa1134eaecaf29d0a2ad3d1b542d1) (br 105 (k 7 12 0x7d9ba8a710d554cc20ba9136cad0eab18088ba445d1947db08979f4b150cd44dd2f8ba6296a564161e50a3f492fa4f6a64566e47d3d529aa4f4d5489054d4d558c8414eb52ecb34389d1cd535158647d5614e5a9d45d28562d1) (br 90 (k 7 14 0x177534dcd51aa6119e33c67ac6fa1671328467a8650ac6c2286cf2acafa99aa58c89a0245b3d762c239aa66ac4ca9d2dae35d5b53ca1555432adb7350cfa5a5e6da7a4dd3530d242ecab38a6e6a8619365d9b69b9c475174d558914539561169d29c45a3c4e8faab3559e23c873556613a47d16cf29d76d1) (br 93 (k 7 14 0xb12853e3791e594509a2a7cf50157c5ca71453562e91c7c45c9f58a270f11347e1e9591f0ee6acad5e23e712853e5652153b0c91a2a898a753c2bd1e53cdd138b88ba673711f1387b6c1c4d1113389a37d525314f53a2748d1f4852444e90a38ab4d1b089da284e9164f92280ac48d295aa1a293c4c9ac7d56cf0908da9a9845291a714e8916a95a36d3d29542d7) (k 8 17 0x23d62508fe2852ec31863ea7ca520eab18650a9c11748596b126ea7ae9232466d486820716583ab122abc1629f8b94e30d5eb316658b545593d2855e30cab56861a3c9b2acaf29c97588af2c566d113e5294e5585383aa8a48c5d214d5628791748d112ae02cb5784bd17478fe98ac44be02af61b6c20ab36195a29d5ed714a688d1558a52cdaa28245545688fa71282688fa9115a52931515666113547ce29e88a1c4a2a7a552fa75355a2114d14f6c298ac53acf)))))
(br 88 (k 8 20 0xcb24cd32ecc33e966a1a57350b45ad9467c144ed4152d9e5057641cc25a93b48cb515565255a265931284b361df41f59e344db2ee8616a51b3cbb30e26244d32ed171222babc9f65d4c174974a8da309225191720f6719661c3d3b2853a2bcd136ccb2ecd32bd1452d3b619263b9464f94e30c9328c9f29d6a28c972d4a768871578cf5984fb3d761869d2bcd12edb624448a547d65a3c133a3a5e93c4c4895ecb2cd9e30c972bc4a92ed10a157b2cdb246bca4268b4c69ad60e53923544a18faac27ca7244a3659665a8db5d8659cc2d0ec4ba74ab69cdc579792f268c7cbcd0c4892b014f59e244b519e7d185a6d5) (br 80 (k 7 16 0x274c730c4ead40d0fabea0a45ca74cc388eac30e2268354120a7db88c4216021d4915d94e156bb18d74414932744e87a75618c36a9ae6d87f29cab65853a743e94e8a8f58e27cc735cdb30d6a9522a998ab4553389828d2f619a66595e55c546b96b3383856eb46ad74a1ed4bcd154953551675551225ae14a5df6022b52f8fcd41cc9531c3d2d4d53a97d13522a68c736cbb2e8fad1) (br 72 (br 106 (k 5 10 0x4ad5e2d87d4eb0c28d96d10c3485590cd054eaec32da24fa56ab2946893eb5) (k 8 20 0x954d43bc8420e9e3b95a68c4ca49a32b029e0ea4a569ea74b52aa8ab458622f1307d6196a53c1eee275594f505b291341c67a0e95a76822569d4f45653a9e8b53f610c34e9a66894a2755a65861a755e2b4d140577530c3504a7185795253a5296568d146b966688d12b597370b329caf2d4db34c29a56bb4e8956894a34ca516a52aecafa985da74a5a28a52d4953466e5712f4dd1f29da295891b3d1f568d10dcc329cd336c9ab2cad294619b64fad60eab07d23ca74e8c3414d1558d15992b3448099e8fb4d2d03f679a64ad869d5a94a73)) (br 104 (k 7 19 0x4796a59a74930b310632cee5990430c414f6cadca9a23efa516e2354e9844d030a1d130c2db4e9945d1215d956599310db694ea6aa3cb3194a26d02cceacf106ab1669330d3a7110e51a423887131cd35a843a749318ea3289f44ac83579b60ea2b9063790eaf6592e69865abd8e40483558d336c835a94e2aca72d4c2950c236830df52a59461194ea1869d2ace2ad) (br 40 (k 7 15 0x7106d9952b5d96a55966455459886f1567d2d4c31b4e29d0759096a36a146999e23e9eaccaf2faa6ad4ab4e8ab10115efa4ead4c2952429a92a1949530a942546d4e8b5558169314ea8acf262d730ab44e96ad5) (k 8 18 0x539665d98445d96639662acb317cde23e95cd5052427550586294a78a7c2ae695aecab11e21d4ec304f4991e51accc29d018b1cb3308a4a62c754c36cdc4ad0710483a3f5952d2f9aa0a30cab41e42414da714e9f45d95e08a55642bb294ab0fac307d10576528c357956714ea1425ca354cc228e470cc5b4f44f9aeb322e37abcab06f0faa761966559853a951564f6a69b8d30f69d6393713d69b1e0208f63abcd736c57b0d3f08f8c301454cf4a94ad32ec9e8830ec632cc1d899466d99d5f4154454d4aa7436e6b2d388a31462ac634e92a7120ad4214a728e8f9c586b2979a090e44ca34f89d0c34e9868a0b589a629ea76c20c29da98bb2cccb9b8c32d45f5535159e539855627436aecb52cd1ead088de53a4292a31d6a1a6952d602d5)))))))))))))
(br 164
(br 68
(br 99 (k 8 19 0x32a8a1846f0bf4129e6a4a90a9d2828b8fad524236d2a4da36cd11143541aab4ac284f902a79aa8a429aaa10d52153a3a94212642a849d4b54ea32421be9e43521a083fa1ed70fe87a6d1f8b890a6a97a568f99c856644851f3390b8723e5d643510cb2ed5143c9e4be3e36c85c39549092a6d90ad32432d04190a754ea515d506026787b8f86da9495274a1538a168abc43521a09413085da56a5254a15388fc046a8cabb285a2ab07b27cab5383aa9d65354ab858a72ae3ec1) (br 96 (k 6 13 0x10b4cc47e6e4eac2869210e68693a956ba9ca32ac53abc878871aca3485aebb135a3aa6a093747cb291f3d8b9755961655b2c4cd0d5da1615f179ea0edb) (br 93 (k 8 15 0xab51d4f1f10e47d3e53c5c8290f0f14e578cf91e5655ea7d1d0b26696a6b1f15e4f9453563e3351e415433d4062e414a387b2c4dd6756d431ac8393823d3357cdd5b50c2bc879ba9c838ba1edb15a4f9aa6893a86a8653d331ab173463e1aa6895b1f40596cf0771b48b47a3e959022428fa5705092348db22cd46d90246954854e89d33c8524c75488a799f1722cdb06f3b9169d4348591a5690b0ccce4146b36cf651a054a2949326693b6ca35096954491274a09264b9363ea1d0528daad7) (k 7 15 0x4f99e9d12a48a5cd30a7438de3d843e2e9d4f95623f4546d0d2ac8ba759e202cb6d87b1bc45d514ea7c29d3acf6b88f90e80c5ccf29da622c9f509171568d93acf36cd368abc22c8f88b184d650a7445ca74eabd960d6519422cb2db614e43926859cc4590e37a748123dae0c63d9052553e55b2da6ad2665194e47ca7236cf5785793e83a1a87c053315aa76d89f23ca740596cd))))
(br 44
(br 96 (k 7 15 0xd72ccdb12b45c91598b34f9462cad725b0f56c2c4f95a2ccaf31cd349c7c6b9961264f90ed31eca32ccaf32e6e1274fad47d27a9563a1aa723626b3d6341d43d3367a26a1a32d9555409aa368a73e93d3555513522bb) (br 80 (k 7 16 0x2148d0772b51fbc91f5a9d453cb51dd2b3a92a1e90a66c040aab8a6a8299a81514d59e93553541bc88ba1e95a3f354b50d80e0420a7525732175a0a6a66e66024371a31cd3334d55167a3111f42d41bc8953360241482d14d59ea445a9aa354b5808d32d4cd354505765696adb0dac79e92416342d8e57966a70c736d0d53ad78717659a2c4a8eac326f33148a2a6e63c7d1b446f22fb85416bb51) (br 52 (k 6 14 0x42a0a9131c63a549090aaf06799a8f4dd1b0b4653aaca254911c8679ae90aec488dac33367aad09a5e4ea17481244752b5359e82b67a91216cab509ea548d57976d5) (br 48 (k 7 15 0xa291a1b68d63a9c13d63a6ea2a354e67aecb3117499b64ecd743d2b6985f4ac6399e2b9dc31cee95b2c651ac699b623e8d25d8e53e1aa75d88fac68ba02c732c5d98e51b5c8d98ecf59a9411e90aedae02da3daebb6d847aed4e839666591b4c5076782491ebb2cd2e35cb332c83b3d4626ea733d9aad1464b93524ca562d7d47880a7e8fb5c9aaca80b3d078d8d7254a336ccd9b8a525c852558eb5) (k 8 16 0x4045999a9529c4299622ca7214c7a8b0214642aec322a93d2499a2a2808f4ae9544959a94338e62eccb30d165950a518cf2ed9aad12d80a2e9aaca40535594b2ab29acf49222e93a5696cf70222eb7926969ab8990ad420ca75d8bb658d333d661aebb25c61abc11f375d92653a0edb20a909b64ab4cb306f29e7a8fafaa9b3ccb568a70d555515354149520a5da8ca519eb319e53ab59a07b9a8962e8dea38d352a3c4d52d9eaca815f44f6ca9ac6c1ada66d99b375a84399e8328cd332c8f15952c83358ba90ad4116cf5794665a55aa91)))))
(br 28
(br 52 (k 8 18 0x9108136cc235c9f188db249854164248b0d4e9d34411e33b0c7b124d3539a2a108292a428faa76187f50b340d73089241642a74e9a26684d47f1d4d52a87b6912542c70c329c8f0ee4789f328c4494e89d4886d9a665a45a2049618f663a9c6d9ae6998e24a75015089533c8566abc133504921892b309230511f2f30abaaab2110b4ce6ea1b6d3a275aa669352747541542bb0cc92230a75961172853acb6d865a749323dae699a220a6d81aa089223cc29d23e83a142553a910a14e93d47d1e8dabd8618667cbcba882db23e95a6218569bcc15764cd3d404cf065b292a9a99f114148da5655d059aad0c335c2e47c8f9433d3d90720cd71593d5946a4f488a7a96ab47e4d5114f4921d48327a8f9eca65e58d12250cf4ba485414b50a12283285aab5) (k 8 17 0xa745d3abb2ccc308736d214153a7d09e52986d5574cd10a829762959aaeab40752b8893a96a7a1ac851a92d2ec9d2155ab50750753a6695a0744f0d48136c832cc4b50242ab56a0ee59b34d52b6ba2ccab4146da0a9d354668ba6dad4fa9109d3e83a2952250481568ad15a3ea446b174db4f56a5114e41d3d4b890a0a2048712db6bb14ec326661aac6dad4b34e935414b54880d47d53a459a1674f6153d4ad0711e22966655292f262db4f461c144794ecd569841d4d5488ca368ad408fa25c7d2456a28b3152d3d0eac29ab2127a83b6d3ad116a6a93551435b545d214918085da0a7d346a229c5d9e88521d3d0fa42b6c3ec153aa1))
(br 20
(br 52 (br 96 (k 5 11 0x30cdd3126a2edaa5acf46b95f3326b1f035d36bb2adab0b06198e9d134ca1288aaa8aa31d6aa7) (br 90 (k 6 14 0x2048f956170bb29e7a34e169990767a3e7b2668599e8f8ac33e6283a669e9768f93735d1f568fc4f6ca351023a9352052d3d94c20642b499ed50fa4a9425d) (br 80 (k 6 13 0x36c4eb5cd33448094e55b1c6d8ba08100a760abb0752760a4a9b43d3341d50535d5e6a9a6559a2569055d99a9113d9a8ba954bb695351b4ea4a9ab69) (k 8 20 0x14e8799ebb31cab24e97a1e102a71dc339f49b6389b2aa82aed216b88f6999e26abb204db05dd1c8136e0b216594b12d53b6d050ea82c8586102bb30c595b6259d54501d916438dac33acd41ec875d8d6459963b954c220a2a99c7b55a7436d1147a4220a90b6da15f46ddac2991e6192c6f4eabc479ae698f66799629c6f579562ad9a9114e4f8ea36c8119ccb09f658ceab4e89d29c6f4445d57a545148b5398e2ac9b2bd22122a733c752bd2ad110e4d91e3095632d5550db647cbeb5a3aa0b21185ae405a611e9d0f59e3f8c32acdb35cd333d226892e2748fb3d5e2f24ec144110548ad28720a3ac8443ccf56d1eaa8816ba8680b6d762048729c594ca82a443aa559aad04157d5ae42bb4d53a2746f2345d4455e13aaf4aad2d5)))) (br 96 (k 6 11 0x3353d9a8ca35d3d27d2f2bdaabb15f330cd9ac7c4ea7ab28d731dab0b1551847d1096a228ba1744548502a7) (br 80 (k 6 15 0x5dd4431cfe26e95a6697a3f055d4a54d4b55d94f3d12283a8a9a8814d4915a9ab0126a11a3d9b47d24481829aa2456a9d) (br 104 (k 6 17 0x5699eb29aa75a389e6da7421cdb594eaa2a0a610909d4d54168eb59b5111741d52d3553a81334409a66d8ca5692d4ead43567a96a421b616abd0b33e0a91) (k 8 18 0x8f1d421d3d4be6a2ccea2eccf31cab828cb2ccab52a748d0d75d93e69a0e6798e6194ad514e559762edb65989d29d9e4d54561921415a6ad1015694acd1114b5355652f336024c52d3371a404dbb284ba3cad9e87b2b53a26b3dc0ad409e7721ccf23d76242bb6595633cc313c9f5784f598651555a19ebb30caf6a835e7a206ce27a966d956cb23cad2cd4a297351872f13c6b89f3d36d6a34c80b2cad15b3f20a6746d9a910ab2cd3a11e65936bb2bcb3176a51365794ad54889d13a43a444dcf4db1756a33c9d2d433cb59e93a9156944908979b6144ca0a8829ecd54555436c6da5f35555766188f30d559095a599d53a08f4e91abb30c3bb1c9126cab828a72b59a3348f31cb32b45995b354354a42c9e9b6439ec268744b94e4d94a5d2b56a61)))))
(br 12
(br 52 (k 8 17 0x4d5051226a9b4829aaa12345696a60886a23556171a611424ab4a5a9aa0939bd1d0b4cccf26b1f41d0d356f27515a22e95ccd5b42ccf88a8247e6a19a91234d586d9406b8ba4e41b6ccb16a6ab5c9f16ac75d92f4cd2d4ad274854e1aac128461ad460b1e162a69bd1c8d98f6b17649cd63e2b49527ca731ccd354569aab567cf43a8af4d52a10abb34ccd569aa1aa65abcab2b4cd2ed43010a723e36d1153a3c9b0c285618222a74793650b0da6181228cf29cc2c35685694233936c336d5630cd76a895186538c2ad28461a2ea093d4148a21adb53abcab6586b9aa67cf46194ea0c1467cbc45cc35051e509054c51153b6d76333415e4a0e046192a2695661639656144cd5a55cd40e95b553558210e4f53141db64f52aad3556a9d) (k 8 20 0x14116541682a5354ad202b288f1767a4e88f3aad45696b5d04391abb30cab2cd3a18655a750a274ab2cd2217436c8a851d49d5a8b318c429054a29c6f122c32aca51b68d569845291a4284e995226a8912156a2744694a615694408abb2acc71a85d99e8532cab196c32cd3a2cd5d6a81ac04db0d380a569a89e6dd94478ba6dcf4751669d5a99a061576ea75215555148d2945999a5d8cd659b62cf23650a59ea43ad5f44be7a438614f59b35267055685390a5595a5293ab557482810d5488da4089d2bd0a6682023540a3c651749136c40a156a4155ad1053d04d12d53a2346d9e95d4d6a226a812146d80a8459a6655848ad42b502909d4d5858978ab43a763e13a5691a451ae610ea4e9ae0ed05760ea9d244ad2eab296a2e8aa0ea054ec1))
(br 52
(br 96 (k 7 15 0x56b5c8f07590aca9aa5e66883cd4b59ea9c358ba5595e669b6658c32bcd753ccc4dd1b56d2b3ab4a32b0a4ce6a4ad41b285062e97a4e88aca751558522e6bcd67a35cd36aaec9eaca26f3d9a8bb31e5f1f0db5692113abca3f754f56ac282056a32cf541436ca0d74bd36bb34cc72adab0b) (br 90 (k 8 19 0x90a753d0616999e6b85c1ae69cc52b858d725f07678c34ae662552f4d4878faca59c9b8e66392a40b5d1f2867a7b09d2acfa68906508cf24d2a4d8cf1865793669976d7568ac4b4c222b4aba94d9e836e7a26a447d506ca3526e838d79e9358f898a0e8fa748123eab5846bcdd5a3f29633c872b65e26b3141db63448fb3cc79e99a490934e9028dac29b8689a695c2ccf41c6b9433d4cd1f3d94c2acbb30ccf9e8bb34ccf978751f4810fa9d90b544892d30b8d30861bc8611289117631d4e24922a12567a5d2aabc84129cad3aaca85) (br 93 (br 80 (k 5 7 0x1352753d13d2ad145546db4922750ad2487d5053a275223aaf305) (br 102 (k 5 11 0x24282a8aa743ccf24cae8ca3ea7caf11f6795653ab445a3691) (k 8 20 0x2ac8290527aad22a822664ce3e95c149ba1699a5a93b6f024146d1dc9b22c9318826ca70e95a2688b0508b1dcab21c8b3506f1dc9321d1e6589356954c21339ba3e95c16429d11e328978c427a879a896499b78120a19877105b64398430a8288aaa4dd1f6b52b2f37d82c853a7525e665b6141b1a639982895c17023024da56c2c14c22eabcc152d61488a9b55909f482899c141167b354e8aa32a046d8ea8092f0c30536cc2a0b214ea14428ee23ccb3289a1948f2ac4f242189dc81568fa8d03aa421d1951e4d92165842acfad4f5212829ec155a910c72bd3622d1e22e4522cee209214d4cf3eb54414d5488db24c9b11e32ab4ea40880ab50a3e848a9d0f15acf31d1ad1))) (br 99 (k 7 14 0x9ea9c7513665893b6c812026b8ea610ea1d71aa294b36d05c08c410a7535c639925e49d116da7a492563a9ae9ec854e9d10a30ca71bd3a46abc30cab1f53ad503aa547d2154e0ea954f89557b34154cd2754e5789a8673a92aa72accd1b6d25a73229c92a1) (k 8 20 0x12f1718483b0c4089eae7351bc37a229512f49d61436226312e46a058645a9c8784062ea741d0f61b6c538c246d5341c90cf51f0c293a7a46a9d86d720247c8f0a727e3e80ab586d314e8b8c20da40a7429c9323c9f4e8da2750a950954e93e9122c9761b3cd510725d864db440ce911253a30c7534d5a68a84428fa41c618f69f20cb0a6ea734c53b6d5a29d016591a50b3441d863359e6d90733d964b847d57568f633a9c9726ca0b2c4351b4858707354d336c53a0e2b49f24596cf4eaac8094e27d2610e46c5ca70da32c854a8934794ec34e8751fc9d508931015162ea7056cf62e87a02cb6d9016b9011354458637a749335daa22f1f405a629c4a90b0124da229cd336c889966d862c0c046da4d9a1d44f50148a5485234cd0d78da8aad0de6187b53a759eaf)))))
(br 96 (k 7 13 0xb322e90b5c4853d6b93e9792f8789a9ab3d8baec6a9ae4eccc9e99a2ecaf16ac797890a762f1f25ea5a7a13a7d2a99a2e8811555a1f4554884bd214edbc65cdd6131cea13a451f45d244ca31cd75aa9c5f56d57662d0a7a2753d0ca56aa290a3eb085ae25419e9d6eac283296b3d5050db286ba6cc72adab0b) (br 80 (k 7 15 0x2d4d52161416b9226dc1575282a54d4b55d89aa05452354f3d13d53a6685935414db4f5775113541485354fa4d44f62ebac14853568255545355a21aa56a046b90e6a9f56a9d20e25e7d4f66aa290a4d57d1664b9753d334a72ecd335d6a1574b4f45d15e3fcbdab01) (br 104 (k 7 15 0x33d3a87aec204ea205aa21d65614ca61b1c63a6c24e8f92e6b13c8f33d3ab308755481244ea2e8caa2a9c6d8db51585594ca1946f36c5d4893d484daaf0909b6bb4e89157a14cd0a251d6b36d86186659b69d22c9b439560b5224b53d414cf41d02ad067cbe22a0a6219f11a588fa8e88b3e7a2632f19f3d5d99a0f6876993d41db6b5) (br 48 (k 8 20 0x2828b8de53902c71054d435035439147520576d734c5db3c21ccf5db2c4788720edb4854ec31416399eab11f6ba5687820a9c650d732e9e32a567d18e87833b1e5e9b5d8639a667aed56a519e639364792f33d214eacc29d8e699ae678bb36d9661956598d743c328fabb2cd4a8d0b33aa0a52a44879960a76da048d6b880aed9e41482c841b690a04915391e67a758659ab45969e4da0e2368fb1c5da58ab2cca72ec9a9354eb1cd397846eeb3141db6236979a683b6c2eb1e7ab51014f48baed1f28a9ab3ec617687a94b52b6ea41c90a1acf698b330d1f21acf9f852b1c56b3e36cd) (br 40 (k 7 13 0xab07d26d76558639accf59a74c68bb2ad3a1d13e3a94a9e86d9f53a0ead46199e1864543d76ae869cbd3d36d6aad0c32acb34e861d043a27a6b23cb3ae85da3cb313cc335c5d36c2ed36478756a282177655acf43795640a755a0d75d99e65a74b32acfa91) (k 8 16 0xab23cb3176599144191e3e966750cb414b352986a28874bc55966a5176598627526a550ea52957053e90a1ae828836d8fabb33c1ad4e4d8fac32cc8a9d082aec9f6b9a68399e638b36181a882bb0fa4d9669d31d4ad5029c8a9d658456b9661bca76784853a80915864f5014c6ba1b690a0a4569ab49ea024d8755291a3eb344c742569114b53510f591872f33602334dbb2897a96ad25e7b26256a0edb6053a354a71748f10e1e9b6351aa411b66bab67ab51aa274ad5285f42d1d53b3521565414beaca82a944eb54cda08bb2cccf17633a36cd0553367a80ab45db56ba29cab404204cb5d96655a745db54fa1d49d0ad9e90e4f5072eb3c4db54bb33447e7a2b2bb9666b9791b47d9ad3135a584f2b44d1d45d9eb5c9eb6d6a91))))))))))))
(br 172
(br 68
(br 99 (k 8 20 0x328ce870b4a53344eabc4e94aab3042aea8a5a8a86da09374551347e429d2437923f6b13ad5575764699a609f4419ae4f99e1ed564082149f5d8e63d93655cbc9ea5a9a9e42be1a83c844d4bb91a42db5294628b1f48428c79868a5909029d469011e43d1564fa752a1d53524e8f8af90a948d66885a4c9f2ad82a72266b849d4a76879212054e4288fb5c9f4049e8853aa76bb43d4a27ccf234a71bc8099e8fa955e0afc08f265a94974a89526c9f43d0121ea52ed9a47c9ea0e8fa9d8317121032a88f3455d56528a809949ea223cb54854e8af28cab43d2ad1) (br 107 (k 7 14 0x8ba7ca723421687a5a93cdc9edbc51e6f1f5393723d5ec114ecf09b4090508b351334848b1507b2291a234da45994854eaec4d9964f92ad513a10b0d0ee45a74d513a4587a815d9a62044d52129d3a47abd96a5) (br 103 (k 7 12 0x2748340445a1e998d56894e2ac5b699355145566ac42c61a809174d5332ab21a18c5a8a8b1f4a2ccc4e962d145e3e1ac529631f163016584e91a7d2443712e559bc4ec5cd11aa52ac626bb047d4a369a265a29411b63da9cd18690d4e882b453322d56af) (k 8 16 0x25c6592e1023b89143d973727b6160a9c47a1a040b2e6eb0a9d826a92e9f27423d966aa9483a8c29d1f6690f4042c5018b94e871a2459ec9b8e6919bc47e6e2226b47d3a9f65abc2bca70de57a3e9f20d96ab12d48e1e27cd12bc4195ea78f89d14e818b94f42d47082a713a47abc9b845a95020fa8f9169f4e95f2bd1e2748f5381ad1f22d3e4090e9d244d14bc5c9ba270f65aec4dd5b50d3d5d96229d33344c127a86c9d5e11a3d90e23d5e9d29423d5e4db344ea6ecb097478e6b115ec18b8b134cd14344466e41aec68997133061e1f46692e69996b13060edb))))
(br 36
(br 60 (br 96 (k 4 6 0xea9f26caf0c75a8fa48a9c619a6399aab1) (k 8 20 0x135194822f8fa1368a89a4288b314d51f15533e6b076144fc85869d0228531729c6f0decf14e3891ec34e916af06f29d331ae8fa023293ec322e9994e26d86450650bd3e7d4eacc202751953a34ccf35d664b95e911863eb540eecf0351359f3d13567994329d53e1a76136c4f5a7370574fb1d4e29d3613e358e221daa26d8643d9e6dcd429882438ee53a053ab50cb539166d99a13a2c8723aaca9ea9d8e1c47d26d6a10d4e8723ab424da7ad715d22e7a4dd8d66a521a29c8f11eb52759e599aa21e4fa9c8b4cd532674721f1742c9d65890c5c868e6a714eb56989d23f451cd86b1)) (k 7 12 0x91122b331c712bc3a84b9171526b011164bcf502174811b73748ad444c6b4fb542088be055d4d67a838299d5074f4e219a59a165dcf522a50b32bcbb30ccb479074f68a32c28aaf3349147b0c66922a7868a72cccb9b8cb294b36aac43a8fa1067522c8f1f4915a89bad4c75395e0ea5a9228f4dc6d35562c1))
(br 28
(br 44 (k 7 15 0x29496a7ab521a4a8dab134419a1e6685996b3f26e86abcd34b69e28cb1154d514ea53b881514d59e8a3294d52be0e355a2910cd489022696a16b7968a2a12a8f4dc4ac3483b5563210bb2cd2257867a447d5287d0faa51b44f4e62b91e95589a3511530de8ba062a24d375a9222bc912d63e35d71126b5244a38584b9d49ba3e83a7a952d46598691538d50ea538ca815d88f35562c1) (br 88 (k 6 10 0xb54190723ca751b3cc113ab310714ccd3e94e3350f8b9a2cb07da799d4d62e5396a6893db2862d328a43c914e96ac3) (k 8 19 0x51cd7208fa23c7535c584654f5073a91f8793d6ba9c41cdb32a7d869d0479ad866584f9266d99f1729c6f11f3a8ce4fb0d3aaf0fa30cd5186cb34c618fa5391548616a687d9d93d8bb5c67847995869f0cf34c9f538fa834eacc519060aaa0eb2a7a7553b0d3a0d54a9d44ac3c53a0d0157830cd33aa8b5559b4441cd70a62b9b683a0aa74e93e13d44d8668a75664b9a612a829b69d10e8f4355e09561abc531f457996d16aa444a886a454e1663da553e32c9f5790acd13d4862e245013346793dd093e27f16ba8776da0ec7538d79988085317114b2a5e3da9d5ea50936790e52880ac29e9aa834f913519614dccd5395e2c26ab3d6620c358f685a7c4d63e9ba8e85a230f2b659e7a88c058e2668fcf5154852d6b8650b39aa230113e4a91f3d619136dad42ccd5204b58aa3e2cca3858cc907beac29524498a054ec1)))
(br 20
(br 60 (br 88 (k 6 13 0x11e53ad4972bc68a8c7b24685a2e22a6a93647c8c9f578533453acb19eb319e5793a4b96a4359a2d50168b6cb08d1a289f53cd1869aa1c53ad3185346c2a28972bcd12cd3ac3) (k 8 18 0x86b3c45c3b89e4aa9d969d0cb4eb4c67a02ae84d8be8127c3d89b298baa50752953a8d0a627d3a9553b1c45b544ea0233c912555ed10c74693e3e90232c7152922cd1016692e5189158c9f4053a295aa6889f19c914550169901638538fa999134062e9d355aeb304531cd10de6d86da0e80a7ab29d5a2a70339148a9044d53a0429e0e32a7c8f9228093eb323e9ea0ec290790898a0e80a7ab29d5a2af4e80de6da9c328a6af2ccea4f8121c46d19442114532cc7b105029d06b93f314142ce668fcd5454ee75114a89b27c4f51157a5480acdaa11aa712aaf66b0c34d3e23c7b5395e29d464d84fa3e48a02cf598d528c9b23e90b4dae254479aa3b9469f26caf6189f2949529c4392ab326d8e44c51cddb6b5)) (k 7 16 0x59a448103d408cb29c8f2cd22a514e52966951223a89152a42d519d4084094a16abe57a3c535f5371c48ab55221031513642b511e50531bea6e2568a26a0c86275294712443e8f61a28cbb2cc23c951f522cb6aac431d4e599052ccaf15ed54893d4c5215a87523562d1))
(br 12
(br 60 (br 90 (k 6 14 0xa6a6b0f45c6a89f274954789d5392613aa751b3c4dabccd8cfb3a66b309f2bd1e59936c327689a2a96a4223d533553749d2d486224862ed712624c9f2b86b13b3b26d0626d5e536bec713a63a6edb) (k 8 20 0xaf29465ac46bacc2166b8d69d25d6613a4892aaf658595454140d114828127c8792747e024fa944ea344ea558e27aa5234916684b6ca8aa048aa7a95608cf2cccb3042b8e6d358a9c599b613e528af53a75960414093ea7121538e2a52cc8d13a95638b32bd9a42c455024aa9d821cc67a3c9d58c5c304b1659aa669015988594ec129459a75ae13e9d2949113a6a9b6af334b167ccc4f5215794606325a22cb4ecdb0e229882114ca4dacc26c8f8a89b1c45113522a30411944d0241db886f4a8450ea8a9046726283a1502a74e863a9caf6691f42cb098ea7608bea3c69d145989a38a7562c31228389d2448353865244cd2555e2448d5992d35562d1)) (k 8 15 0x1768129c59a440f54e28d6627a808a6b3488bb4cce2a515e598ea167331154ad5052a3cee9b8e625473299aa9e896cf51526253e02b2a2b99485024544d12d2bd1e298e33d4dcd548ad4122a2b0cb51225aaecb30a69ea0ecf0c33baa6a2b2d1e36ccf12269b2ce6504a786865a76af2ccbb34c452d5aab1047ad5024b859ad52628d0b24d2a48835a1665a042069e208ca83a2a9ea544f44d9b99661a454e3545194e815d82453d6187765a3c7335562c11011353d28d052ccaf27ad54889ea62815a962d1))
(br 60 (br 88 (k 8 17 0x11e6aad49714eaf0fa68a74379ec68a0e3451e3454553a8c4348f2759ea991529486d15373549111ecd3049d918cd3061615e8f1ccc12762ecb19a4f916488cf27d466092eb319e32d5e1bd3a4b92349d174559a5a8b56887360b6c9ea6a4f5359bafab0873a28a51d535868714e87d2d48b6a88b86b3528e3e8e268c844ea1b31ce853c9b87ac280ac7354f6cad32022440c66ab29d5152d53a21f355342ce6b154b531b0afa2449da28b529a98a8b0143ce6c3) (br 96 (k 6 11 0xd736c48d65b08cb34ea66ac546395e65c7c498ea35c9f599470b27a8384096a699ae4acf507b0881102cb34e6e2544c4ae83a058ea7) (br 90 (k 8 19 0x834793acf22ca5113b989d23e9e44ec29b99a6a9614dccd3567a42c6b3ba7c9b24ea304fb3ec234d3a1066ea723e29d9eaf13d13f6113e4d602d510227e629d67acc4793645d1347d0620e8e1ac7b42c9b4f88fcc44ed351123e4dcd61e4bd0b09b31b363ecd5110c649f36b3cf602c704f99453478ee27cc7899012449f59936c324249d3d26d2d4851585896cf56515398c0498a431588847cf52d4862ed70d74e9026383db3d158990b4ce6edb) (br 97 (k 8 20 0x2028fabc9b1ae4facc6798e1363ecedae17983a3e98a0218851a04db208ca75098a046f47c9ac1ceb0f2424c48511502671026db5c3289a915389090f53c1c654f85114c9b1048ba3e89b5c23cd79e9370111e53a443887532a7d6610198a9c711946b202a78cab323c3d92a3594e445973d04b65c7c23cd63d9970757a7409ea046f36d07405213aa9d3a27a80a0ea3275221d447d07484ea9d4044f4ea915793d67521405451949159b444a98e1145d5147d31c852354e1c422a75478e2952155ecd) (k 8 17 0x26e808e686a9ca2a1acf0a1a3e47837176580828d3189ecb2554e37a744e81ec9153a2e37a759edb21a22e53b2d3ad70cb53865a75378bb4c18c6f2944692acb8baba0852089a812622c89b8091f42dae32c9326e1e26d074fa941ae414ea3426e023aa7a1ec7e1eca64f5960828127d3a9553b1c4cd9e6998e24d1545b544e90a2759e6d8cf4a9a624c8733c40926a714ea32358ed127a4690618e8d2155e13d53a2ec752922cd0a2a1acf6692e5184fa9c531f4134651054e3e8decf4e9aa13167a74972bccd6888b94e3ea743d99e9535457b444fac6a569820a749513a45d4b010d129c7d4e99a836388b93e538fa1bc7d67a748b25ca30a74eb4c25acb1f62e9db1c63a164eb55aeb3))))) (br 96 (k 7 13 0x2c4b52260b1244ee8fa989129e0f9914e5d9945a94653a0e22a85a8cb5a9a0449cb11dd5398a8683df427da635c93599465790b47d966d84d1b4711d47d5d9633715e59a3e8587d5d96269b5430d4145e2a24c955a89528cfa27a3da5465a047d539734f616c7) (k 8 14 0x2029ea94a8a42598cf31c31ea2553348507b2152a045d94633d6633c5388180a7abb0a72eda667acd4a9112229e32acca52bca766a542029132d5e598ea17665a454ad527a8ab3a9685711e774dc5313e52b553d1886aa6f3508f408cd9b9ab3d15e6ac549ba7a4d48820663151224d90ad496902204719ea42186a741ccf25cb32bc9eb5426ad52228a63a9c53acc59a451ad1186a1a26658d12eccb9b84a8e273a2917122bea8ac32cc61a8abb3449bafaa99134c4ee68b2c66afacf053cc9a25395e5dafa9bad51e20e9086315062752947112a6d1155392a388f452a2a4aa44d1868256421dd22cf15e68c1c67acc116953690748b2daab1))))))))
(br 180
(br 68
(br 96 (k 6 11 0x24f3d2acaf156cb0af9b9214167ad74348b853a1c90a0a89c5dae35c9f4bd0f26e89c5db621d3718d531ec9f65aec595055394655c2c358fa47a1e5797622e3ecd4956dac44bd4ea795331e2f1f) (br 99 (k 7 14 0x11515490a9ca32bc9ea825750daab0aa28a745d5b4f51f9a89f1bc979462499aa78a89f36c6f29d5e25e8f8febb29ccb27d5642a84d510da095f684de25b218b92144455666ba4852f334409119090452d0f499366995d7524edb538a747d015786da9d0157556a522e1b64759d0d214cb47d4e518405ae86a3ea75289347d0710e49abc57a8da206d80a3ed127d561a30127daa95) (k 8 17 0x50e2a8688bb351b8090153abc80a3e14e1cc9368cdc39d4c8fa0e95c6d62d315e24902ad1a641aacd512d4be1e1ac9ed0c8329d0144e2e4063e344a749d13097478af19c8b20465295015390689c5c89a9f0f6daeca2ac2a990220e3ba3f1b2028f24236b35625591b11d0d53c7725e8bc7ca75784d51eb12b4a54347706fa08a5334fa3562e68c4c8b9a31f5db3c29e1e8387323d9a29da6115508d68fcdc39d4c6512741ccfa3a0295a3f1b10e25aa63d9b68f578a2a36a5354d11aa8f91eb10a540a36a15d91741ccf47c579464594e7314e81568af55b2c4d47727d0d1b456a54a1579a66a88f2348124286885c6d0d458ee1ec90c2c8d40a9418e6a86902d51b651a8576d7)))
(br 36
(k 8 17 0x11f4f46990b0133c29d5e971314051e558872ad2e4daecae8ab0ad47d2e53b3da22b4a79a89727d554d53d0e56518502b53542429aa3d5a4fb344848156a1a6aa341a67f18ea722c9735cc31419799abb2d62a22a85d845ad067a2ba86c54d580a842624c55d90a5adb186669a7353a8715a9aa2e875568d513ead368b0a628fa7b35345152d4d550ac430cab0da30a34811f5768f94e27b356146ac846d58b045390227a61cd485455426a9a2544752148b25ccd0291c59eaf52868cdc67b546da3c27d0169a5c4051ecd5888fb4cc32168fb1c47935574814fb3c3ab5c14281344c335e5aae8cf51cd335e7a98c056a27a8facab51f48d1866dac58279)
(br 28
(k 8 17 0x258ea37abc9f2ac61882a3cab29d762ed2e08a6523d5e22f4147d1166ab4d5047b34fa25d2ab10869555e3f81d49553902559558e0ba589b735205764d50d2049566a845d9629ea5a2269ecd5558a93d4b49ecd6824ad138883e92b79104579564a9c642b509747d3d5694e3a96a58b042158e65883b0cdb35ccb51836ccb4ab1d9a4ac9f186a15789f4052b1a65199a6b98e33586a1598b325c9f1668aa84d321433cc324d2aaf6a821e9327cdb6399ea706db1d4e67b2c971b68bb34a307b53abd4a354af36c23e2ecb11ec326e4051ecd588b28ea6e5114f52aa70955953e29d470b2c58233cb14b5151b629d8e6b85f5f53b4fa5629c9ede4413ac8489a57110b2b5b5d6e585255719ea2230cd796c056a79)
(br 20
(br 60 (k 8 18 0x2226da9c4f91535cb0afaa292e1d5451547d2558ea761a84d512acd0c327d42679aa68acc8a9aa0eac3284d527d2aaf0af11e63a9d9a6aa346793e8ba020f62e9b6c7538a745c8bc055ea51b623ca56795d4845194a81255ae1d44ab3d0b258a795867cf56547ca74f8b8b5a206ca52cf5111866bcb45d4afb8abb3180ad43448299d2b27e8a1364fb34b332e6e1d50158d2b8d8cf4050f19a9f25ca39b6af13e57ad51e2cccb6aac48784aa04b5538a78f92b43d62c1) (k 8 18 0xcf27c90916a7055639166695527b354546dd1435cd16191b1b13e4d8fe3e91ac70f48ab341aa057647d011771535556a114547a421748d1768fa026d9b475509aaaf19e11e5091ad729ccf5d8e615632aed2e23c650f55e23e446028f29ca166ab43092e4599a35c7533cd55786395e6727d562bd5a9513e1b6751744fa555e2ecd54b8c2254d512a6a9543169880a1e8f2b4752c27d22a80a859ab113e6b88b27ca111b6d896889ecea1424dc6d2f1ed761367533ca714f35344951089b2aca125481158bb1a89f29c952044d94ed713e53aec7e28481254a614e67aec33d2a40942d72e8ab285aa33d1f56ad41ab3d13427e7a55aca811844692e30ab47d5d82d67a8389ab2a054e29d2b43c9f2b562c1))
(br 12
(br 60 (k 7 17 0x11e756392e429a231d9622ac336cd732cd151a84d53344d4936a9a230cd129d42af1aa15ec30ea6694616a9d4268acc669a28d22eae8c234c40579284ae6db1caf53a9468af23a88fa6e6bc549ade463a6b3d9890b1ae8bc5498b3e221d53d456c218e53d734ad02e088aae97d4acc5611866bcb468917b8cf602b513ea28cb9b8d128cb332cdb25ccf8d8cd1d53525caf2d51e33daab1) (k 8 15 0xd11c44686599a57c54da4f66a0db61aeca73aa84d52144053d1b55e0cb6391e86abd9a6a8931d46d5090130c68a4ca719a4b9aa6155a5467aca80821d1e46b3c408c2d729d76156bb4b82858668c6d3723d5e4453566ab421e3a87ac307ad1354bb1865db6ccf57855aecd54b811602568ea7315c6794eab0c4d50ea616983aa3d9ab113b8aaca3a8b12acd126c8a902a1254e24c5611d4588ea712984ba04851066b962952e8755953d56881285aab5))
(br 60 (br 88 (k 6 12 0x4041894268d14669a26096665cdc61966659b6202d328cc32ccc14b99f1b15ea299a43d1f45caf659825a96613ea3334976790109a59942751a30f61a3c5aa1e23c7d6796620aaf34d96d5) (br 96 (k 4 6 0xb516a51c2c8889ecc5023e8d75856aa7) (br 90 (k 7 15 0xb390a2298e6cd0a226da8f671366308f2059e668cf6a91f26d0b618755958e6da7c18e9f67a164b1614f4d5678cf83a3e578b09aacf47d6622b6153883b3c4f9aa97cf5652631f638c76da0c4f5656390b61cac5e6624c67a33d4e28e9bcc62a8fb5c2aabadc4457049557662b0869b44955744be364be2a8bdc44bf43ad0d731b37659e85391651a04b35c4af344c335e5b01) (k 8 18 0x8f0619d44d338fa1d4ba2050ac722c25507639066db441b6a11ed8ecb33c4283aa7a9563b346188092b85a2ac3344db35c61b2d424051533daaa31011a4211d586085264f89aa22869aecf24daa1870108761a9d42af22e88917ce8d328ccd35cc323e1d616c75090110288c2c930ea3fa1649a85aa18e4b9111eda67520da2b30e28095e2bc9f11ea76680827519d0763a9cb368a3435d1f29ccf6994619e9da2e4f579407424bc3f24ccf27f1615c3f0f65332c5dba9016da9d8e24d5d29d171168bc055ea5)))) (br 96 (k 6 13 0x20406275329561b521468fa1ae4f94e908e33d1856540aec2ad1b0cb9aa0a8f3568eb286d36cbb20acb3567ab1102469630b27a163354f6f2208b54d6631f) (br 90 (k 7 15 0x2844f986429aa7508326cab2858e4f8a12b49b6baec9ba2e1424db1c9f5da4c5d9ae3988bcf5156391534d56a705d8d73750ca74ac9f6389f29ca1255ae8bc2c9593e6a9762ed86b109f254ad89840a0cad255319e895b38ad22c95ad84a95a4fc4d31a789527cee0af4ac6cd56b8c72b456aad4e4853d095569af1b49d3b5860ecf27a1d4e21c75212a56cd50b4f6f26893526f474be631f) (br 99 (k 7 12 0x1966115480a56878eaa7202538a721846a9eea0672154e61ac6954fb3447ca714f011d52aaf2ecd506b36c6da554e4051f1fca75782ec54404ba551a2358827536d7608d2aa9c1a07f9acf5011135dc546d9d4952bcda0aa559865395f152559aa1) (k 8 16 0x19eaf0834049357aac6791f1870111fa2a36cf5786791eaf4bab4d513d1fd1f4055e3695656a8433a1e8093e12acb368c33a86d186751e833a54a120c3d1d5a2405aa30db627ca7679534dc67aac30d5e67c6cd5185a61b4cf3541299e309aad312a3aa1ec34bac433d2b20d564f92129c538ce29d276d99e65a5485578538da45b0c8fabd4233d1f22e95a2687a3e88c055a23e8aa0a67aac56d144f887509266dcdc579456d99e8f58b342c298a021bc97234ee8f0aa42994679ae53a04ab5690f11f5953d4051e3290255ab5a26a8154ea568fa188c28f0fa56aacd5588b14f443d628f86bc6d1f9ecd4217619e99a80d541748d2a91f43cda1e9966bc5429cd1479d542bb))))))))))
(br 188
(br 52
(br 60 (k 8 14 0x6b55d93a6641c4e96acf31e473d2269396331e7a4f54344cdb99cd441d5e6096b1518258a6b0d19e29c8513e95619a230ccf34c9d5889f51c5d5a935414b5608c16bcc430ccb4e89d63891215a214e832449f35d6a29c7d608619a67526a6aa449f58c843555e4f8af5099a3e90a32cd327c6f31d3a4893135d136186bcdcd51ae61cf5135a8a72d47d60c44669a24292214ec74e848a968992a6acd44acc58613a6a9a7354c56301) (k 8 17 0x2ac9d254a9ab4b11761d5824e95a1571f0eabb4ce6a4de0b5525e85a4656a0b6d058cdd154ce6a4575ac4a0a89a1b5d08b9a875455ad15a55cd45a08b4faa735254cd32cf4a3942142cb33e9eb3935255ae12f6dc5c4faaacb49c284d133576c713a9a92a50b5e6e46d214d54d4546b8c2a9a4f37a18af34cd733cc73460e2ac0da4faecc14eb1ccf254cd344a119eb1898c733cd786d048689d3366a5688ba3685a4666cf49a963130ab9aa1691acb154370244ccd1626a8d533c6d5d9a266cf4839ae66957154352228eb2a8653a0e99cd50d26aaac5414e999d48b3366a36cf58361050c55479aa9a51d33908659aa68977171426ab5c50b1ccf9e8a189a1b11))
(br 44
(br 68 (k 7 15 0xa9a6e4ce268dcd49998e31c5a329853468b3d0cf3344d9ab72c4c346b98f150d51b576869a24a8a5254a15786b98ea321aaf21aa760848b3ccb1aa86aed622549acf55b412ea9e89ea94d12c4956745d5546098e4ac56826755112268c54855b5554f72a244b160457675b51825d9966b85a39cdc16b6b1b1966a5546bcde0b2109b93f1542c63a1aa76088f31d76305aa688bb5091b4dd5b11) (k 8 15 0x58c34507a39221dd3f5d35c3551b9adc482db4354c744d375a915154d54892b551234d44d6a8624d4c132cf4609a22c4af6596622690a3d3d27b4546d862951b4359e6b8529833d4358f5118e4dd0d31ccfa387331c6528b3d4f85a94c6798e771945ab461e13d5a9830b6bcc49792a5aa4626e34ca36aac4b32542bdaa9b966a51465395e9b9aa598d561ad66a334c78690d21a63d3c97a6b970744296a7716a42996630119a31c53abcc3508fa429222bccd34cc752849a558311))
(br 28
(br 60 (br 152 (k 6 12 0xc31a665a844e861a750a4aabc2753e6ba02b315e5089561966d107b4f9423e96642b3431d4e9995ea513a9194f29cc32866a12aea2a8c38294ab10d753962c1) (k 8 17 0x28e53aca44eb699a869bcd49aaaa91c5444d27a3927516aa20f2341535b19af3d22a29e6b0d1a20f6698c341d96adc7c8faaab1a6f2346e6a27c89d54d79e88dcd50b86861abcb3304d78ad448993586a364364614f4be3f352671350c4faaa295af3d19a35d6660c549aaa685c36a371113a393749d75b19ae4bd33b893735eda2ccd130c97a16b514e44b06aa11f56e9ecfb2abba4f4766c3aafa30c3d56d13a8d8ca7a0f7109d6196641d6a60863559a89d31d3746c9ad4c32d1b4ed1c2758658c8d0b246a396351e6a89b5451e6a659ec8435e2a638d1556169989f26ea7d1d55266d70a70f59e6bd8e7a2ccc186866b3cd731c49d2f67a66b5306271115e598956899a42857cd5152cd4229ca3334b352832d5e6d9664b9a661cd5620c331ec22bcd534cc332a0f3535d6b01)) (k 8 17 0x2c52335415151633d0b133d339a94e68a0e5bcd586883a7b3534515435234113329e6a4d46d43682a6a7ac11472b66a828d733d0da0aba226cf32cd79984353abb31ccd29486ac4fa18f154353d6893d14d9ec7d0b43d0d53d44569351b55d435766898e29d1327a89c5d831113d228af0be12aecab9a935456aa15737829354148aa0a4d608754891f4352a688a32bccf31c956685509505255624cd3d44d0d2449534622528a0a949520aaaa750b21))
(br 20
(br 68 (k 8 18 0x594878c12b62e8da473511748e6b5512346e6a85d35451830526a99a466a9571513329d2346e6aa2a2a85c3420e9bc8c66c7c99c4c9ba7a8fc6e6ac486bcd69a4d54d2860a23e9ba37354f585a28d52ae2a19e6b98f3542d8986d448a8a3a4f3722ad75855b22e9399e6ba2b4f50c679af1341d559a8bacd78246d23455134a84fb1c30b3cd786d040ad31d3a3c962459a8ad2c50d31cea32955304911d4cd8a8d72ab1f8281571522845aecab9aa744d48a1292a3aab4b1c091522a82a6a5458232d5a66963372a2b6c7d0dcec846798e608cab08ab6a890a9c7d10f5da423562b174ce6e8685294290aee2711) (k 8 19 0xaf0a727d861864fa9db66b9aa679a6658cf10e4fb2c4ab0d5e45d3548d669d04a95ec332c26a9d3a59a444d44553d3a93a859b495618c321c9f59a8427ca12cd2a48b3427d966da0e445015789140566a5061c8511aa9556a91129d0b47d3e444d505b614884acc51187921255ae09f28d4b6194e5999e69cd4bea6aaecc602b50d32d4b320e43ea2cf21e8fb0e6a5450da2a0a33ca3b0e7a1866993a5acd60221e67cd487d742294a3a8a70d988910db3551e599d4659b69f90ac42442d1754e1659aa1a6ac3d62c1))
(br 12
(br 68 (k 8 17 0x53a9b813352aae891688956155d29cd1a8cf499a4629cd1a8c54a8a5f0d24e8aa5e36cd7998c215a7517ca143e2f350ba58889a5e99a4f4758d5519a619a82f8eb35228751849122e9f181544619aa0b473689bd0c89a6e6b22655d552a2dec7226cf3561a455132a250cd50d6bd04a0a0aae8ad2c66a156c14d4d12c4ad2694a2baa5254d12b50a2c4ad162569d45f28367c0c8426aaac54cf8b91736a42aea665754e24299aecab899338690f285a311) (k 8 17 0x14793a6658d4591cf467a869b9279e89333cdb99cd41825ac1d174f5379aa471526b0d28629b1f4bd13091aac8e7a19e87a6f238a933868db29eadaaa8fa7ac3184679b7339ad4433e4686a268f8cf32cdb31d0614e9d334a12d4c10ee369a2b18789aa16aeae2b529d3e42daf3116234cc72cc6109151962c34cc639465796652d9e69ad66a1626396735a292f54d23143352d62a2bcb33349aac4b8aba31e6ab598c048ba665390127d134f58629a9edc41c662aaa7b5d187355a8b56a8b530c936888f1c59a2d4c33350a30ccd3549a9aab5489351b4d15081167a80dc55d435514d54a11535435831114627a3314e5f08f3569e4da0e9e935329d49ed9d6a1227524ca712695609a21676acf5355454a2946da0c619d45a94a6aa4438a7d6321))
(br 60 (br 144 (k 8 19 0x227350caa99ab3d16a6a98264d7d22d9641db644d8e2868fcd53121664c8b8ba0f3db89374c53de29354bd375d5275b5314f76e4dd311aabea6ea5cd53dd48755f48b547369f0af23d9e5a966609b66598e14e3e9875122d3e1a261d456722c9631c7a55c61d441d59cce13acf2ccb530427ca79ea16c7182db30cea4dc9bcd485a233d48d8c83a6e29d3716260c36ba47c2c4c131ca59ac4d0db88cb36ccf31d9518f7730c52c4ea21945466ac74dd0d0c79aa6e86dd66219e6598653a745a98265222d59ed1c34ccb2cc26cb3255134f4ea4fb0d3a44865b441d4711353ac34889f2bc4d28c8505d57a45aa4dcd52fa2fa0c2fa7c8b18e689b636b4324da6619aa755a861a9c8960d5499aa285a4e54d471ab0b9ea62d7) (br 136 (k 7 15 0x36c831966a9ae6d9a625493688912750d14a48a9cd7678a52859aaf22e294d5554a32628da7491679a233da6334a12958e6bacc24f019aaaaa6a7a8586393a8dcc451e633d26713679374bd3d44da627d0f4dd136d971255aeb513d4c62a63a1626a69cdd0d31d4ec106ba02951b55d346622034f56e6aa8aaa14e9127cd79e8cf4ce26c3) (br 128 (k 7 18 0x12f09799f4f29ea5abb075855b4de4648e6632ccf13a5094ac78ba1a30c65ac52f8f8cf294c71a6b52ce2613ac32ccc732e4f3525e2969bc5d0d15b61966679969bc9c65a5f1f9ad1491a5e9a88fcd5231872fb9861c8d0b1872fa78b53292f35d373112f5955f54d1748d866a9a23459e285536692f59861cd52f35d6b15) (k 8 19 0x29eb131c91ad4af2cd9e53867c4eb645ccd1ab139991ba1a6f351475fe4ea28a2c5d0b49d3e26f2346d1341ec612695575af3d26e89a7a82a3628aa1a6f0f58e6a91c542ccc131d239aa268da2a85c344dd2a68831cc38290f55722baa5f1f267130b18faaab1a6f2346e6a48caaa8e6dccd1346d0b86897a6e9f13548d0b4bd870f25f558a93541497a6689a7c97a168aa27559e82546d8fcf50d4553f4cdaf5126a9e93553505456264561a58e364f64614f3052f8fcd499c4d4314e8399e63aaa4f8d5244c1295336bcf45794e32ccf44cd7599831511f9aa170da8dc414ec733e4685a2619e3e28ecf2bcc12cccb36c49b1d0629e9e8ef1f26a9ba5e85c553e14e9d334a113a66942af25e619a26391e9bad46896a6998667ac44ab3a8689a58b061e54d151830b51daf31)))) (br 136 (k 6 14 0x19f4f18e50b2c90a66d718e32cd72854e3e84f66ac118295585552ab218b9514866668cdc8d95390a669792154533534d19ba4f431aa699a23458e67c3445cd5344a15d9ae6398313) (br 176 (k 6 12 0x1354f55d3450d254cd2b41a31746c67c8e7a334d183917504ab8990735ccd2ae2a86a4453d1b9aa164f64635d2342e67511514cc58c4e6a4dd078a93318f278689994f356b54d5944d9e802c1) (br 144 (k 8 18 0x5898e0be45aa29d1b4b122cd47536a650d7a0b8a4f7122a82aa766aaec54305ae26f558fc14cdaa65889bdd5132ea998ea9ba27954558da0a1a0450772ad0a95ad61515117352ead6b0a54d639aa2a2d26ad699a659e8a0dd515b689526a0872a45a745d99a3aab6aa4d4dad1d2342dc56b50daee049aa2a19b152c53351c58a2a2fcd49ab12caadb519b941869515b63f9d030ed54a6893a82a1ad2835f2a9d8ab0a15e55b4282a743aab6aa14a66c35ad416ba85) (k 8 16 0x2744ea54b1335ad1626692a6d3446bc34ad0ad2ed132c515335459a8b13352a68a1a910ad2766a68a1a4dccd4349534523991139a89ab5b811367a41cc7368c786b046095a33c2fb1ccd9a860a2b352285db1cad33d07368bb869842c52a689230cd678a7699ae63c7d1346e6a2c7356254d04d284d18fc150b0cf8fa0e8589b2f1a31b18e68963139e89ba5f1b4cd0b0cf41e7b23a084de46538cd8fa37351abb926bad42d892aa99a274186887a3ebb20ecb2fe87aaac735e2b51))))))))))
(br 136 (k 7 12 0x5da94c12b46b502614b235d2a35ccf4b61a5453d90a9c86859255214354f6b182568aab1cab585014354f5d0c1294a12bcad32dae878ab67a2c3049d284ad9e9856b65a15b3d908bb89a03170c23ca42d1) (br 144 (k 7 15 0x9bb2a8552b0a12ac12c62a82d757510d4bd9e8aa176d47c6762a8694ada897d74d1c2b1a82aeb5110d42b2a2774f3470abaa0b4d16268982639671651f35d2a1ae68dd74a228ca35f0a18f6741d8b47cc0b5e2a59c5694f33926d762d1f6d5a55295d26cf4505824356225e30d3d6b22c4f68e97d054a2a2a6a82a52b50b2d) (br 128 (k 7 20 0xc7356ba4a8b3a55a38106112469bad04254d14be82c0d5427b0752d5f55d474ed3f918a0b1cd79b93d97a2687a568fd44a7955a0a3f4d2ba4592f35e82679a2669630d087b6cd74e85554122a758e659aa66883e054158c54659ae63a832d) (k 8 16 0x67889b3da220e9fc8cd72de83c9d4e61457585919ae8fa9c6ab1a4beaa95b46a33d27e4ae8a26e8fa5745a8a5f0d246126b5b2b514f54553aba2a295a7ab1122bb20ecb12ac768c5497916308c2a1b5153cb425491a6e8dd746aeb458b467a2cec59af3d0d19bd55078aa5b1722695882aaa0b222a9466d550524ac2285ab5d28ec6917aaa56d114bad9e81b75551d638b9af3726e9ea272f15534cbb8b8bb63c8e2a246a7a2695a5ec741c91a2697b3cd7869134f65b41))))))))))))
  · exact (br 133
(br 149
(br 135
(k 7 20 0x55c63986cb1364b586871164a89334d8e54afcb28bb254c7092a7a769213abb2fd632b45ad7745575575555353c2b57660d0d3784a4aa6a2a2649dae54998c142a46393a9ba1863b189b2ec63a9d8618e318a54aa9cbf2eda72f)
(br 105
(br 151 (k 6 12 0x284a516a5caacbf2ec19e2e8685315c4b16c6b1cc4293239e4d1563a9c204992aca521d422ed1588acc4e885279121f475226ba27489b7a2a9f) (br 95 (k 4 6 0x2de2b0b563d74bb19c5295b07) (br 143 (k 5 6 0x53d09535312765d8e7212a69490930d17399773d) (br 167 (k 3 3 0x5cc1465a8f21) (k 7 20 0x10510e82a144f19f44eaeb3a2e732671520a16a50b1d534dd0d2aeba5745620e7f3990542859d5da75ad768a90727a8290b570f8952aea3c85674145e254ae9768ac845d95a59c147e1666195a60d74446ba73214abaed152f8535ad31215810a6c09cd154fd7c4f8ad294bb2acb327d318293751d3b4c6276f)))))
(br 99 (br 95 (k 5 12 0x4b51f22cbb0ee96ade93accaeade1e52d16c8b4150a8a8a55d91f184bbb187bbda4c97a0f13) (br 151 (k 7 15 0x6b599525393e4d9567316ca893aabaec89987ab0735090a546228fe7c5ad574ed1147d66c1a265ce87930af9dd7355d3b4451f59a264f8ab505732d75f61dec29556222528daab6bd365ad11618a6aae2763) (k 8 19 0x2c69354cc32ccaba4e83c84a3a6f6726e22e9899c57264de83c4c2275750d07378bc50cc32ccde4f10e9b8cb5597cabb0eb3a8e8ba0e55d1545d272389344e6e24cc344ede1cd7b58c61dbf5e9f2c693a2a102a5116850fe89276420e6b322c7f3c8d6286b1aa2a6a7a6f51d174dd0e09d908f243eac732ec486ae8bd8d271f9271124e867211e46b18690af6872f87330ccb0f66b21d3e276a6d5d070fe65d1c54a4e8acf42152745af6b1b5a0f24391187d58e6b1a4e3f1969f17d2a44521c189918253a4c37a0ec354cb32c6a99661f176539663f18652966a997c29d8665a7e0a30d5361d43b3d7cc09095d9529389e61c6ac2483b0e4211c5b3c8332425b2650e4253d4a9635bd7b49d45c194715749535314860b1f))) (k 8 16 0x90a276f1526096a4dc952ac6b4fd7c47c6f599865f8bf558c132cc315665a9c4f2d71f1725a8f6cda6e559529f398b7270c12a4b55997e29cb92d4bf6199b5cd371965496b5f10790a276f53cbf999fc19d7eafa9e2aca72ccd530cbf2a6b52762fe3e14c6788b064e14e5597f27b185594e2f93f5f47d4f05f27c954f6bea7cceae8b1114c62626f178295749cab908599374a4de55d6343cf437925576ae32e8f2124eb7a6e2a596d3892aa6af1306a9bd168b9670515244d663f0879e95732e262ce0a2aeb94a6427faf8a72d5954244f30d17292a6a630514784987218f84456709222c11675155c5cc8236abf639789bcbc9996351d7b4cebe2dc869e1435ca52558ce6a96a4da2c489824dc3494acc4395652aa57ebb))))
(br 134
(br 84 (k 8 16 0x3243ba5ccf042cccfe3392e31afc39b1c2357e898bf4d8814794e44d0ebb0976097e44c332fc8729418d4a855da0c324c72fe368f843aecc710abf47cce14a42d0430c965a214c72653aab0aaccd410c28ac94a7908aba5cc71fc3ba7cbb2828f8992acb17353cbf8f85599c99354ee2c2c2c4d2125596b324a226c92e4bf3b8a4c9545554a52563e0ca2e9572533c32afcb955515354953489f14c872acd52e4cf2fcb610ebb29c9b33c9f17667a028a912bf42a2c598976499652c8fbd86f266deb19211746b11313256665f51f2653b2428fc958e53d1f23f1321d7693) (br 93 (k 7 17 0x5fa4a61aaca712f166b397e43a26613b847e4289984bf4984d98481564b918913658438775fae45598e8942821d1345902852266396ccb24a941f5174cc8b528cb24c975994e4db5444a44499222254e22536c123e45d333b9292e6422e4894393330e269d) (k 8 18 0x13219c9964996ab294499271fd1b65acc44c874588599a36b903a9269926c7f5994e558a74484db0c93132b313644a9d3a264a72fc24d32b36a84eaaccb29c49cee65a96b30a0a4abf29d0a1fc8f2fcc29352852a4c7312622a649d29c4ca0e3b94ec32cd72c713222d72658992e586538cb5986192659a749f29cbf17e53b54929865994eb9096afd265599653936a563a5c529669129eb09124d99631c9b53c8b25d2612132a9f1f444cb14ba793690a26935988b24c25cc749acd7e1322254ed514f25242a2a6234c5572c1166619561674f2ac7741d722e475449222cd2a5f844a9e40ae4ab098a5a8547d1124d8e4aafccb2cd4a1124892aa7274b925ab599688acd82d3)))
(br 139
(br 150 (k 8 16 0x14148545199b2d64237731679323753296932b2a0ccd525856928aca8ea5ad66e22caa2ca5695c70a57d5b52e433d2422a5854867b550c2585713a8732a4bb31c5a9ab332be324a5b398fb9ab74b16a6a98659c9e7b490bf6993649aa65d873184bb5985fb4d334f899a6d5332cb32969354cdc2a69b9949158552ccb0a566e25c6d254c368eb3d8494b4ce4254c3055361a0c4c5484994252d2d664a54519d160f697d2cbfd8d7b5bd8e24cacad290a946f51da71f) (br 80 (k 7 16 0x1a74f09b8debb2263684a3c69c7c2d4a92ba93953614067a46cd316a54d2e528a894d2d71928b930ccbb39e41534950d0794a829b9962bf875ecafd2d1b9ea3e8711f53d66548539533d659865aa544693246cd32cac4c245a8eab2ca5154948aa4bb340869accad2e4bbb582eaed4a64cbc6391687a4e4888d91b43d16b1d242ce6e93a3f092e57705137a0ac28293347d2f84a4b13) (br 143 (k 7 19 0x1374ed3d4952940ae2306422289e2c8da29c915485267a92d149ea763ed4c2d5959ea4ab2ab2a4893a2ca5174b2769ba8b6f2529d92914e3bcbd3b5d894a4aa2aec933392f398ff6305fd16529d9454a64a0c1accc30a46ba4d2d7b9e9295552f51d3b4f64258d7b5be12c72528294b9ea022973d4a612564a9cf52f4a642d3) (br 101 (k 6 12 0x23c9396f2ccde278b330c8326d9e479cc359065690e6196660c6c20289dbd4f379136791ebb166af89e126a913abb29c9b47889aa4a74fb1ca7853d3c9e294852b53ed324a2e73782a030f) (br 157 (k 7 18 0x3a8c3251a65da6f1524b2105aa6c7b20e369398e618a7698892d4ad26c8f16441aa4c75d96c5664a8aa421656918679176a918ec92d8c4205593265e49d3e67a9e3f22aa0a2690a022d4ad19e4694e359064f916a9324b64d1a620ad0cf5254550140921be96f53e8e1728b31d92690c38da4e20d0144d875d9a67716f27d8e6996f53d7699a4d0f) (br 164 (k 8 18 0xbea048dac699dad47324398f60ba812a5764592569eac878a92550649cbbb1925619a78f27a266a9cf501458f62373d4050641d8669dcc34cbb30e1283a0a90854917ab63cd392a1435495415024953741495406fa27a99a2cd32eed64f68e6486395269c95094dd014288c414952ff1e204ba20b6124492a0a94976d6485054f68e41592176549a725425374050a3121e8d8a76389f2fda61523698e69c953d5d986598fc27ad549502b5992495214f68e4884094f252e92582921152649a725425371764ea8301429342ecd392a1280a6e12a82a045d8f621916699bc5497492a0a9ed1c54b24d25b24aa2a029e853d2d6f34e5252c3dafe33aded39b85fca61e43cbf99a4c948c397941515294be4a49cbb34cb9aa6a2cce7a34e0e77) (k 6 12 0x4dd334549bac2b88a95c6832518e94a7a4f547405a622a2fe1c63ded6f52e6e2fe7f27d6f2fe66878a1ae32550501425454f44de9635a7a5fca49e97e89cceca93)))))))
(br 99
(br 144
(k 8 18 0x4f53b444a1a7a988b99a693a969f236bf1976f2b84fdfc44dbcbf15865ade7f2fc8227665cf54325a65c97162fc0bb75a0cf56f50d31a4d1c65a62618b3214c34464e9da96a98c349d53929635be875f0ee4d8a59a7491e4478df7f2feaaa8e2223325cd3478c324c3e34cc324cb31f8fe37d7c158cb14c87afa929f9e85ccd347b177f2e644dbc9f0fe4189d5c5f8772969b2fe4a88cbc84a4abc9255e4a3c245a9925c926c33b92d50d7949d2f4c47125eb3276619dca191698af284996e6296548a95a917875245297254de46ab0c5a93a64953092e3259e8b92cca934cab27c9322c954257e254c12a42949527d26319a7871825f97654c25131f077a49414bd0a0a9a0987430aba0a7b4b4989ea5e52ad5258f99707)
(br 179 (k 8 19 0x11197a9682dcc93a76a3d8497a96a3a6cbf1654b4566e71197aa6505879da96af86aa853b4b4cb93a8f3d16393a2a69aa6a393b32e6249d0f96d5497a5aa0abe5050993a222fd4798d24978bf87aaf43296236c331f6354c632deb3166bf93a862e6b1aa659c9d1bab830cbb3bdcc58e4e8da233d22459afe5ea3c044da36658bf5da965842ad965ddcce643d4b4c527a9860972891564fdcc2ad4265cf56114a35afda65bd1157caf9114b65f3d2226599497ade9b222aea82bf59cdc848a132d36614ee26f2e1730521d4bb084f8824da847732e7a1dd6334d431a6855fc94a39123b93722527b78c7dcd612251e32c894f9110bbb99dc8997c4c2864ea5a2a89a362865e9296354cd344d1b3b92746d0a24a8db0d5350d139d99707) (br 164 (k 8 20 0x829dc9b585071599ba36b1a4e26ec8abea5c7d114bc5292aa2c9e7a566022cab527a97a9e5247d0f4de0a5cc9b2ea82a8aa6afe637909ba3661aa6c595332ec6acc7e7aa196d5653d4165ea282554d5f6aea8ad47d0bab0a9cc39486aa8b3d645755650f2e68fa7b2f0d345afe5a5cc9b0934c916bf98dac57cbf93a5e25f3d41d379493d50e2206b97ab2a5dcc5992645afe6243e0b5d04bb025d9533d8fa8647d5927b111a6618ef0f978baacb3d27a59cbcbf9392f49cbf4f65b0925e9da0e9886916d374eccb17f655564e49d4d4c65a52e5341055e968751d363ba0e14e932ccc34b5532975734d4125aa093c879e93d41cd350e5e1375350c4fb4c3bacc3d9a6a0a4d7e164b3284508e5092649eacab93260b25) (br 184 (k 5 9 0x10950d131598fcf54128ab0a7aa0c953b16a92a82afcc44f507979614264a4ed5f32e635d) (br 189 (k 7 15 0x55d2722234d3752e7a2acd33b912426e71f5bc93a96425258fd7c89a3693a3c47d2749726a0b4e47d274dd13b5afe47a36bf2770743c32e4e8892f8991180a0e9b861cbd0f8d8bf20e5fa7b595456192969265b944579566635d) (br 194 (k 7 12 0x47d2725a34e536b1f493a765a65a94ad42c6aacf56f5163e94a5a93c2452ea263cbf5fd0facac241e53250accf5115354593a6e4465e0a9605269d997594256192836abf375845fa5f254045fc1e535d) (br 199 (k 7 15 0xa0afd071054f6d6308fa2e64a849b44f50544ed6849571ee4a44f328126ec3ae6af95687a968997ea9252939165a8d32cd2e658fa9527a5456192a1e98a224de528d8afca54349531a58aba233d6a4772257341e5e25e93cf56156d5550c538fe499973122301237074a9074bd15445314962641c83c6cb0c960a25289a629328eafc457f5d) (br 204 (k 6 15 0xcbae6b0a0ea092b5925a94898976ac9532d4a4954456aa0a4abf24ea0a0e9bc4ca0a8a32e630514593a864dd435164a55e5e2fe5232e62286a9cc5514a6235d) (k 8 19 0x4f52920e9ead47d253092af251595a91f4ed3746d274c8fa4a6825bd2784a544994296ae6659092d4acac294c96ae27d6f57cbfa0909c1aa467cbf9ea9aa28bfcf4b7a6d07544b7a77612fe4a534bf4956f50d3b4de26879258aa2256d3b43d250a136abf3741e52143374ed1149e622233d645834154b41d0f2fe360a5326e683a84a0b6664ab33b22692d5c2b3739eaaaa8a8ea1a271197d74b58fa9293d306124f531253572be5fd05835489ec7d3b505274a5314a9294c44a6af25408854c498a4a4a6aec0a845665eb7a1f3b20eb792750ebe87b2c92a02a6a2aa0a0e9da1ea1a2698a4c5465eaba4f11aeeb498a5292a122536b4252540a824a5274a97341c5fabf4160d5241c416e6a124a94d9494b2c50e5e87a273b446bba3)))))))))
(br 144
(br 84 (k 8 18 0x57d2f1254d94e4997e599fc54e66a794983a3e54cd526656ca6ae8b33e32cfe24541b797e2673d266a0adebed544a67b435249ec96ae2a64994aa3cf525a79254a65e53d0927b258faec83a5e1479ea3ed55f52954eae2fa7321296ccf6e266cb2ae979cd2d24d1f22f3e2124965a60d5f262a64f95367d5d4f41c94c7f0e2cc6ab2c93bd839906cb2cc5c98284a4ede1024f956649a44d96c60a4e9697153a48bf428738f91f9d8bf305064c51f094cf2af130ccbf10aa55d847aacbb29c4ba7d960de774bccb59c9c408a09dd2d19e47b2d4a6494f2fe8e2ac77214cb8393b4254f4b63e53d2f988a0cf64b1b) (br 93 (br 89 (k 5 12 0x416363996a60d24d52756914e5293ab92fa889270911f5284b93b1f5aa2b29) (k 8 20 0x13d13d92a66a7d4ca9e3c495960d2279d9051751342d9c2949d3550a1132090e5fa152d4448fa9e5f8fe935c85214eb524447a744eae4d22875346cd58491f4f51247e528b0d297913ab8898f97d26e2229491305962fd4f14e41c7d11295164f252479aa5c92660887414135723991e8da528b568b910e8b4a54e5912649e7a2ab4f4263e9284292692d3c1a6eaa49071f49d166306956a526a972355054e9b4274a520a262949e5f8ba4389d2d4b91564d9224497252afa4f41494a5e870975a90a6a90e449264d9750277)) (br 105 (k 6 13 0x8b2cc53926568b34e8b35c94a9711b9ea9292a6283a8289a5e732a653d2f2fcb38da535d0b3a995654c6d2cd728d840ab31f24ca594d2c9da5265a2315) (k 8 17 0x84a055647d4e32c7759a748f2244fabe9788fa764e4b493a59cc9393e8514a5c9662cc9b5a8b349e967f09d2acbf26d6a275671b1725688da52ad26d865990710a4967688c9c8aaba4a55393d5cbe885a9a534b10a39c6d6a8b08b325565295a59859c9c7f0f28b2123cc6d6a911966a99e5694a539074f49b23ea7618998d28b24c771b57232cb95997b59d530951fc75619dc938ea5398c3b9cc6b1ec4e8fe8327c529023a8d62053a53a2c9b2b23ba5a88acd6a9714ea996a5693e4a8cb5984b927534a483df4be96e96296d5296aea2b293388f25b4b24aa5c7d2f3991f53d472a694afb4b3f89f24ccb2cede5f6c6454599964092a9716c6717e2da96ae9118aa2c4fabe979ce66149459a43f4ecb344453b2e4e254cb2fc4eae488ace36c1))))
(br 89
(br 174
(k 6 10 0x1314dd5f55c46cef2f2be98a8680c444a97f2725eaa97f251a70526669925aba2644e4e226cb4ec89a4e6f53)
(br 179 (k 6 13 0x4cd4b0773d8cf27d968dc9c196c1404d32753e67d5c99a4e88d3cac99225eaf93f3d20a92d3c82a6cad50a7646d331318dcbd5f55c2e8c33597f273b894a5505658becccd349e2349) (br 184 (k 6 11 0x12527aa2a8696a7692a131f4cc4163684a674f0d34263e34e5e9692d2fd4f4f696aba6653ca5a0a8120a6f32482dbcb79024052d47ed664cbd578d89ec6d3355e2349) (br 189 (k 7 15 0x50b4eb5aae65c9c47d01aba96971098f89e67a9e5faeca7ccc8f97ebfad6a7aaed3054ede3e4bade80a4eabc6c2365dcbd5757c3597f273b9279d8bb5bd5749d1b34c5d8e64592eaba4e699dc5a9aa3bab2dc925b292a828c63e3245d21c951768dc154212734d333590f3d255056582fd771f4b48fa2d574cd2634c97ad29da6698aec97c9e2349) (br 194 (k 7 17 0x3f92e5d9a6abc7d6f57d4f4dd272769ec0496d54416de28b1f4150950d0116b8fcdd3b0ab8f927254bc94cb6965ad794256f4ecc4afaa6aca9dcdc94a96bea0a9bd3c96a0b258d88fcf51150d2d4955923669cbc88a56ae4f52f254bf93d2515) (br 199 (k 6 12 0x975fc278fe4bc6d6f2ec9ea5a9db4c4aa275725aa5aaf3720a4ac9c93d3ca78ee4d8bb5bca0a5f1b14f5067b4b2e8d364cad32ca14449b24d2a2de9ba5e4bc6c49d2cd35f8d34960b49) (br 204 (k 6 13 0x698934a90f590ee88926bf41493c4cab9a624b5715ab9a9f1b4cd2734e5e126ad5849b4a877444935f91b82d2515) (br 209 (k 6 11 0x1258fa4ea7a045092688a5499a3693aa44dede13a5597ea7c7e9652d052ca82a83378d937496661524bc6d33222d3978951dc8d9aabf20292cbe4f49) (k 8 19 0x1275bccf12784a4b1f0936096a69a548dadeaf865a7645b3e4e142bec24b55ad258fa9e5faa488a9e4d96f56d4f3b88d9dc9b53cc1236b4a5aa2941495695152d5d8a7c6d2599a4f3d12d3067b590a124c92ca5419ed2cba0a59ec9d1f5bcd307334c9797c6c0fe3e47d274b3581de5e9eaec8fa9e7f22c8f8bb499434b29e4b541978a7afa56c7ca1296971b25ea78eed34393d2b494a36cb2851126c934a84d44434cae77354ab24d7e21253aed414ed2f34d314960b49092a62899fd1bbf99e5fadeaf89ea5b094956b8fa9e1dd11939274cd31125aba66a7a4ea926289a4e95c691f8091b49d2d4444b65e9e97ed51aa952d634b3d3b8d294b3d5f5414a54288a5ab51313b9964990188dd494a6e8f9693567b650568ee9ea371f4391f35a5e2ad7f2523e97a62929a705a4a2bad)))))))))
(k 7 15 0x13b49d1b296b1aae938c687d4c3592a609721478d93e8b2e57f330a622c8631d0c67897c94856497273192214214c98d93e47a2d7e5ca0c4792a6a89d1ad9219c679128b5f91b4952d22d72ab09b5cce6296a69984dccc8350e5e20c44ac343438b5a3e22c94504915591a18d0143a14b512d42a957ebb24a529aa23eab3052acb1339e845aec9743cc14392a93)))))))
(br 131
(br 149 (k 8 19 0x34cc3135b2b1ec0aae9dc4c57a7f1b1869dc9d212d65ae9a126af27cbf43ea617f355ad5353586302b2a9341a396f2bcbf8bccc6594631c45a66a9558b716e439575d1cda60734aa1a4098f6f13f8126a99a43392a53a2744e4a94ea844fb2d3b2b94909e37a1ecb4ecc21123c8f645abd3b358d31cc2bede22c9f39a74ea1ec9f45cfe0c78793ec32ac67d3969986bf0d392ad28ba833d32a30d091970a6ac85272926625284a969cc5ca9a42a6cccb54bda68d8b525ea3c24934cd561847357d3949c4e9ab210b7a74d3a4c14bf4bd871f1a6659862aea9352b99a8b982897ae497a2492b26a22ad3b186a318630e772f2fe524a52f9084d53b4a52f4e8d6c31971749461a2f331fe7315) (br 105 (k 8 18 0x27a82c6d6347d3344c186a7d4ca9cce3ea5a368aa8297a26515292031b11f5b9966096a57a762e9523ea5a3689a2a978498f62da36b70a55b982cb30c9b8ba044e63ea5a2a89933145a5972a9c7d2517e4d99699ca62e8b14130d2f998c0ab29ccd4a5973174be3e09ca7587352378511640a944ead65213a4b9571f2bccb8ac843f9365f8a53d8c623f5b32c285018baef4b49917b59290ae5f926a1c5ebe3795f47d560ab46d3b1f1ac8da3f0124d864a457c5455a971f97b1c8ba8247e5e1e5592e62a26a99a74b9296530d) (br 137 (k 7 17 0x4fa7ea9485172b2a6a769792fa0a129f8accd53f45e7a4cd179089fa5f33486a204b95227a7d3f5be6b3354d2f13599c8517a3a74348b2ac91213b7d584d54f8a3b2d574ed2f5489aa373b2772f6395732e431513554d274bd3e5bd5349d1b26ac94bcb52fd524bd8e31cbf2d4c34be2f0102755651b2c935493e4cd4790a2ecf) (br 97 (k 8 19 0x4591f4bd8eb79469fa1f8b28e67dec18f1f51d3a28d9eab24e4f62a8f88aa4e8fcfd574f88fa4e9d24ccf869154940b6268d3834eca46b0b52ad3b1f0a394a7a92a3e9363a2f3b12e55d3e4ec9363a1b6b22e47d0d23ec745e776327e51a4e21497c7c9363a2e49ca355c27f154e926c70a34e92667c35179dd6c0d249cee5256cab24f3b8fa8e4ed178099f530a39aa1a8bb2c5062a92a3e28d1f4bcbf0a1306522c8d24ca566a19f355c5595355351c67d5456eae56e9233d97414be42099519729d1154bd465cb061a1212553a8b2fcc18bccc24e47a1f495052908fe04974599642903212b68a90a242978fb1d0d1062f91e23c5d3a48517434a367a031b) (k 8 17 0x20c734cd539eace90a0aa597f170ee50a1c4eadc5b97e43d5ecf16e5f992638b732441a86c74ea2a17ea5aa445aa650667214359e4ecc780aac579424e8b75dc8d8a8c7809013d90e276852bd9ea321e92a4e8f8c78b8ac9469eca451a832729f1f12667c946395f179d91f45c18f1749d3b8f99e80d2ea615b57c5d0914194a020a9559227322caf67d4c8aa0267dcc2a6a5b3e428698f63090a6aa94349522d9e43a8e3615acf19e6f14154aa613a951e55eb709567a3e57946ab115519419e92a3ca7ca396e4555347d254f53f3f152848ab24d46ba91fa5c345554b08367a7f414a6a60d5aaa1aa4d052958d4fa3c846092a35441d4e4261e7a22cc1a5c5e66cb)))))
(br 135
(br 139 (k 8 15 0x12f4dd434142ed9ea18a4aee4a4bd3b22e0214ba9aee531b044602dd95b2f14a678d23aafd76a18bb9bccc9488725e5fa0a6325eb714d434cd772b14a4d9494e535494cf8290e930a15a9766382553a4896b3944449ca494aec2dd43a597f339584a94e5ca74c7126bb869294564ac327288ab24de764dd252ce1774997cad1b948a4a5284c35431432dd7f2b9995921d672fca180b4c4dd5599a8661a4a294ad13320d6e56aa48ab1cbb3069622a67ddc7b66cd530d43060cce96ada2b2b4a8274a1304c995a86acc55494942ecaf9bb3e0acb) (br 99 (k 7 14 0x14b50c69a971f405131765391352d2b8f9134ad6547d118a85d94f1f0b95a4c995a271582857ee6b28b929e22b3a932b46c59573525468dd2d5994b0c49a3e5d91f2ee9e29729ae894a5a9347d2b2ed4e4c96a2ed1337826e628991395a4f1517653a9e95c7c5dc5795a1a47eb2a5ca5873b0959bc89c252530d7669912252c334d4e1dc61ced112be2a2ec379871b44e032f) (br 84 (k 7 13 0x5657624c7727f614e5011768dc7d1589899a4b1352c5ae9652d2b2965adc4cd0d65a3644c44eca6ab2e6acf05752667a674b65a564d9762eeb246c5566aae9614c61b332644994667abb6b2d52b89cec2d60244a669493a418a4c252d4a5314d4525094a52d86a4b3350ca9abb3b5d821ea6a1aec53a76a34565633c9aa56bb20e272f) (br 134 (k 7 14 0x4ccbb1a4579777735480a67531a665d7c69915519155c94e4b576c30bb89b3c2a2ada2ab9202c952559518c3294995753389951585312baa7d648fd26965652b3b10e67a761724e92aa4a4d1f4b428e96ac92b3b61825546c317657add9632c4a94b592fd6769ca42249125c9b2665a3495e428b72fcc12bd2a3185d972851a50233c84a66bb1335dced2b44cef2f) (br 74 (br 159 (k 4 8 0xd332c8aa52c34bc94ae2afa9a829139da5f2b) (k 7 20 0x1ec8724c8d95c1eda6519975f33cd509d9cad235569349322628b47e52c32272f047d7355d3abbb0e525a829aa5dcc3f15fb78a2cb94b0d4616ac35fa2611551b0d5f889154260a2524cb0c9c9330544e764565f2b1294058667d9c4ed4b50d86658bf2d6268d860d676196e69a5e5f95f292d51595d740a32fcc134caf499132995a868f99e274d380a27531a699a3647d3365894d2d054ed2f4ce5749)) (k 6 14 0x226b74448d97653a2b052925f86aa7230a8cc1276525d8b52fe3e1464d997292fd138a91547cbb59e22274d313a4d9431515a4daee0ac31865386aa8b1528b1f8286ac56273b))))))
(br 141
(br 139
(br 128
(k 7 20 0x2d2baaca61cbc9516665986a38b35ccd39d83d922b32ecc353d5397a6615243da4c9c893b4cf0e4ee964ce6f3d1aaba865966a9b2c3426f2f4f693110cb1a489b49924bd6154c542ccc397a762ccd31a7959b8a132c97ced71a5909bed144f52f579754dd8321d3d52d2fa492fb292f2554b9d93d21d97410cb594599962e9a7735067a2cca14452a324a95f949137739785da8461b2e9729)
(br 103
(br 134 (k 4 6 0x9b5497661cbc5d96688986bf) (k 7 20 0x54c843996661afd052bc1164c8f64893b2d04daa49d2dced112e61ed3b66cdeaf5988b244af296599cd962fd2f5d84c92a32c61c7745ced522553a2763d8677366d5eb32ef26c1864dccbf0b365d2ea65245fd04aea2a65dce6652c5b2fd112ed873d14930cb35f85998656976cb4467a5cd2557d0c548af4ed761e4bf99a863d8af2fd2a26c4a93a3ca0a90a5eaf1332d445660deaf1ccbb50cb323d9737))
(br 138 (k 6 11 0x17ea5a9ea1a1b450c365ae73d4945f95b2bb814ee7aa7a864bcbf86a4b410c92e67b112e6978cba5a4b29) (br 93 (br 153 (k 4 6 0x25a1be6e5053757cf41dd4abf3366997f2f) (br 148 (k 6 13 0xbf30ea583da0cbf2934152ea654cbfd9987444a154d4bc188169911285873d1652fcaf4467b432965095e2bd7f25) (br 163 (k 5 9 0xa998c5497250490a13539e8bf52e1a8329e5fd0c5fa4243902d311e4e942c3) (br 178 (k 5 8 0xc3cad2550d3716f47a9e5787f23caf35937979112957f3d) (k 8 20 0x6d525524a488144712b489ad2589485112c972446122047769859a4288d24a5aa4b9426a6a18a161cf49093d9791e5788f2bf569d0a9cf4d34defed7b3e2a73d9793d5797fa116b4ec7b30ea0a975314a5b902d350c88b0e7a2a64a86e5c15356e83490d2a19136913a57ae5099ea1a27b4992e3463d1ecf89bcf65e50d2b4353734d5e4457f830af2a67720aa115ea7aa6cb4467a2bca132e4a86de490a5ea5a6e08141a97536ccd31a6c99492c952a9a12b330e7b6f))))) (k 7 20 0x41b26a9cf44dd0c2bd4a4d942a1b4c20a2a54296a762e55eb360d5350c5996e57ccc6395e47a0c59a2c4094f5b90ecb0e653cc2a5b4c22cd35b9921fd02c39e92f868a187f6194b69cf5374368e4bca98b71bd665bc7352da65952d106cb61cf49595ea4d0e529d)))))
(k 8 16 0xd34252132c478a14ed2d978a132e7e4fcb931c952a50d485098fa74a98f625aa5a0b1f619fc55d3b30d6f2771f4bd3a3fccc28eb9225094de4250492986b916465c261a25f8312d5315d3b13a51b0c5faad8e16a84a66a0cbd665042868284cbc97cec4265e8fadc96a6a8fa1d52bb0cb9aa7630cb5978890f7734f44299261afe824bc9aa7e5fd066228e61d05355aec315282274d53261aae84b531979419dc355251d3b4be7e51c6f141559665d8df2f30d8f0113b25c197414bd1f24b3b9f93baeaad5319696a8cbb5492f28282a7697a233f1465da5f711975d20a1f8ee9da5e8fd4d66324a50e650596585925faa4b90eeb097eb330c96a2265a8c4cd255491284aee1a4ed2d4454127688d1ca0cde42cf))
(br 143
(br 137
(br 154 (k 8 18 0xa92fd56658ff3313f61d3a0c227a2a9fa75728698227d52bd84fccec6a9a2c1f8ce6584faaccf30d2f99a5c339525b93e4cc9149492aa49722d564cd962748b3058727272bda4e8a893a2b6b69d3b1f8ab0ca8aa2d1730ca62728aa2d3ba193b45cce494c35ee5e65b1c98a429c834d948ba4b2f54cd530c8b9166188f324948b45c55a773330c9e2a52221b2561cc345c45d73795a422e4269225393d8c74ccc38aaec5f95a8bab2294a12757245d122a29da67810d68ba776f4c85daad6f31cb9172ad2fe72d3) (k 8 19 0x67986a9c8469cfc30ea6546d6c72670d05c96f3f3556f619a65d8be972b7c84d599a4a2258eb58b92976b4cd2586aa73b0c39098b56ccb9fa1a30d0d4956b9dd1c24aab30d3b638b35d94d4cd114b52586cbc93976424d34967e16b4267a30c99988a5cf64a5fd4d8f051555d98e5567e99a764856f34cacccd3f2a690d2e7a8694b4dcaacf53f4849fa7b715a45acb7a5a5e99a7e2a5719ed665a0ee95594cc92a6d1a65dcdcaadbc5a9769e8a6aaae65fb1c52d4750c5f9763bde4a5b2a5a9e96aaaae4619965db567225aaace64b17))
(br 105
(br 149 (k 6 12 0xc354c9eae288a2a52e727904530c69644af5b8ce6b21a8a9499ea7295186a996ebf06f0fd9f13cc75395e1136f0dcaf2fcc74fcbc14a2dd3b49a29094bd439ea6a88a2b05) (br 157 (k 6 11 0x1254d53d20a4ad245260a4552b8127aa4dc48ada5112a64f525a59534dd762e5378ac85011722e64297a8a53d8f39) (br 153 (k 5 8 0x13916ea1a429797ebb121455395b937a189f97d2c525094e67a4855acb) (br 161 (k 6 11 0x2f6b1a7e2d9cc851422e4b52fef71517e31ef7391295f5025292509661a2eb26047d49d2c579666093956b2c1ed163685d40aa649986bb) (br 177 (k 5 13 0x17f4bc03fc9942a524c81564f62a68b254b327c7b2ed6e338c329c9f97d2d7b) (br 185 (k 5 8 0x16f9c94f4a44291759249554f53914c6764f034b) (k 8 20 0x16e73c9ade42b2c4f5024994a216b20764189535916599fc5155366ebe3729ecdcfc254d64186b598776f5b8832cc5f8ec9f9ac96880afc89c095f5d529248fa7bc989fadeb7158b32be6b14a2ccc7409267b1f84a5025968e52e4c4495a4c93e52942b7298499ec3589e82d948d3389d13e890d6a797853d3ab72849ea9eb308b2552648495539664fab44994e59b05974b12fa2a5a9089ba5e811868b142b3a5aec1cc61215965d9373da5e1713d96f893129ba7c56a0a5fd9490e6c56976295593d96f531594fcbe977b)))))))
(br 101 (k 8 16 0x14a5b94e9d0815694e2e94a4f2caa9ad66796e27aa43990664ccb97d6661a863718259a1a67256af8b313ea9152c14b696c7186c5982868a1a56a927a95acd8f872a695dbc0a524d0e53d2d669584389e48d2c2dd5fa5caea610637a6f7b1715af3621eca6a99e49d2e86bb0812a4b694830c9f2353b7d4369653cb350d8e15263882bad2ea618f4b9dcfc60d069ba7ea193b4fd5fa996f5ee56af1593c9024aa422dc59aec9f2caa9a2caf30e7a26ea9cf4609774b4855a52e5733) (k 8 13 0x90a244194c7765cad296b32429326ea5d4cb1a6ec3d0c3aafa5bab654c574596b54c9312c2dea68ba58af9d92f2dc9325e90a24205b52ea4213a45adcd73d06f2dd4b35852d4d2f90ab43587e2e4d5a1a5ebf5dcccb7a0ab197e294c9a58bdd7c5b166a1e1cbdafc204f6a987b52a8e5bd2d762ed4b9983d96ea9d2caf4cc2a57e2dd33a5aed1652d635bd332bc8295341696438a55faed272b182958123434e96b4b33eb74584acb5296ada569d5bcccfe0fea7284419428b434959dd762fd4b4ec7f9f9434b42ec4f4ec9fa1d3c2ee862f2973d14c52e8697cad8ec3))))
(br 137
(br 128
(k 8 17 0x32c34d6e275865f9395e5595a90225d933513e4ee7e8b1425ad74324bf24ccb9f89f45d4cbb2c23253a4c6a69b8cf2be67cfd472049694213f3322d965da7496a63535bd379a9332ee762832d2a69dcfe5ea927aaea6e4ed114d5374bd27a99271769fcbf0a4cd111375499335b08ab5facc26495282a52a54625e4aaa4e63f8a933ccb4292725a9aa4ea9458bf2ccc348909152c9224bf2ccc34b8b728c969339daac9393349d6e27e4fccd2755a12cb196b324ec34e9a626645a4eaeaa5095dc3424ea624eae13f5393865cc45599727a392d1775761896aac30e5a889ac61a12bb97b1c9c9aa2853b9b89eb2c859393b97844a8559594cb848b52ecd388a1a24c99b2d3ba089d2ec9c91227cc754992cb27aa114750e7264913114ee6b17)
(br 103
(k 8 17 0x49a429aaac9120cb344424d6ecb166658f627ea3b2d527f10d55839a3c2053a5291ab327ca9a6a829fc3fa45962cc9f50459aa65a88c9c4f92a868e63d9062b5266194a5c8771419fa8ea5a4e505251be6a56b2c3b912569729354a5c4f92a13e54cfc54ccc4452f2113d96c9d5649c5b1fc774ed66b51962b43ea128927ebf12d9fa77851865fdec56a5f7159c529325ad744990b534f8b749465a5b354bc4567e9bced525053b187114b6422dcc313349c7b5ba24bf86865cf4a993aad296bf59a8c548ee2a51193a5e354b92d41bc833b8669d1026a9726d0cb4ed2d2fd1e3f926a98b9094cc4e92646c5d6757c65a23274bd6610259c2449a76505334c65aa922ed512d54a94929868bae61abb)
(br 138
(k 8 15 0x595571415967eabb0cb7aaf6b2aeb29424fe6b5f2d6afd6463a7eb5886e3d715753fabb0221b334e53749eca13f215753f43533659424e4a0b0e5aa66b5dcc9cac286b0b652829ca666198264b2e6b472ba9293d4c6ae4cd574f8a334d3355ede61d6f4ac92a665da5757af8aee14aea67734ac649d4899f9419bceca0986ae966276a0cd5279f8c3576570521a9fa564353f4aeae3249d22492aed339d92b18e59aec75225432f)
(br 93 (br 95 (k 5 9 0x18e9596686cbc44557532ae0ef574388b88d1c45892a958e59a4c4b55a5295317) (br 151 (k 7 16 0x42484a74849d484a2454d2b639669a97b49e2f3d26a8ba1b9715359d2b639664ee2e86e349de0c5a9868ba1292dbc88aaf792aebaac6849a62569a90959ed4975367b650aba7509639574461a95d1c213414461a8b9673312d9aaa6424894ad8f51) (k 8 15 0x12699d1d2721ab730c4cd27a38932deb7171861267b8b8a1d1cada8f1718e3ba1ac3378a92cc3e22e559866f17856e2ea1aae5598655e8e6f27dbc618b71ecc33f97c499868b884d1d534eca3c5ede51eb78f1128493b5492149cc3459092e489868a3a4e41b0c285866f21d8e1bc1f326b18ccb7a7b3752c4b55250b0a29a0e2e2a48b43449d8643b1c1bc334dd4b36c5c6394b8be2c938a16162e29a0f9e1575be43474dc41c5f7e0ad40c5c1273d2262ea91119eae644b1cb99130dd790d2a461b1f3e4f49b82b48754cde2e8695c8b9b455d279eae632a0c96d948b906abd6f1e8f2125c8fe51d331595c912576d33b1ab41909379a8d54dca3a6f352eea08ff2b54c26637c86ae9bced521dc9332cc98d55b8ce3d9fc88a86658bc284a53f8fc1272d5491651d533ba3e2e19350d7254c5d3b17d675f))) (br 78 (br 163 (k 6 14 0x4fca331c9726a54b02a125ea0a4357282618c734e2ecb256abcec13eb3b2ca19aa76297414ee1a8ba5630293a973545d3baf8a1cd517b789de4d174d455aa56f9fa5f33) (br 168 (k 4 6 0x13b9fccd354149aa672f) (br 173 (k 5 8 0x45c8ba832d60493283574ec8ba76ab93b45e7e4d50d45e5f33) (k 8 20 0x32d3b27eaf869c5d4196b029d9ac9a8c38b9fc55ebe9aa7e4fe2e93065a7e2e93aae21b4152d434853d55d31af8a5c5d57ac90da68afb2c50997179a9179d8a932664d2b61b374114164ab254ced179f9354365f3319693b02ab9269d95f55d3f5649fd3465a7f354ed2f99e0c32e2e98a4ec08cb22f3f9990a4cd424cd05aba5f790c749cd38ba9a97a6a9d89fced172b250a729daaf2f99dbc4fd439aa7616e649aabecfe821870d4ee9a4d541ac89fd0559536120cbb7c5d2b9c886966ab5ed3b9791720424e2ea6a7697aa4aca77851614e62f7122f5322ea6a5f3f24e9fa76a5cd67b65)))) (k 6 9 0xf4611fc730deb788b4f94145cfea91723f93e569666493760a5c88a824ac86d045ba72b6b0f11a385ccfe76505214fe6ea3))))))
(br 105
(br 128 (k 6 14 0x4e53a4291230d1a7952c911745aa1cbf07b2153a9518e4ea641767a9a8b34dd532dd0e22d3b1dd2aa1) (br 138 (k 6 11 0x197370b5b4972aca733b28a5c8812e66f332c2a28b52fcc12e53b9bd0c579969dc946595e5ca770d0692d6d2284bf2bd721144ea5535164b92867221c65d2cbf4be5227aa1306232b) (br 153 (k 6 10 0x2729d20496a9690ae424d96a5977371215ca6f5514b4eaa6a29722bd4b27c952fe6f4926f4304fabf6b2dd439e95f13c9fa58b950cb75fcac5292a4bc794e9730d) (k 8 18 0x14352c8292aa5cac65a5aa9a7e4ae72a592b5bce62dec7abe4465e1cd5f2b25a206bb3b2929da5b4b538cb172a730865a746597f4b3595d4b490cecb0d2d431329d3a827a754b3f9454b49b8b630a5a90cec5cd0c96a7e908c29d09f659425fd2d1215a9f1bcaf0f265a75273d08b5c93a40a6e25e49e4c684f65ba5e65d4d8760d7b08d57abe5fa5e22c81a9dac5091640d0caea5a90cec3f97f4b9eaec96b0ea096fb99479b9395bece4fec25956b106afa7ecb2432d5cc96997372be5f8d265d9cb2a6f61a58b2e4d3f0da9c8a132d2d9ed2e9e5145aaca9a94564d6b5867b4ba48752546052627d974b868659274b92850d2d49496c616f27d0e1973d51cf2a7d742bf3daea55451459ece59158c5bb264994f65d2c57a9288cbc5d8fea396e97afe56485454fc658cb49d2c2e5264ece4279119797e57aee8729))))
(br 101 (br 153 (k 7 14 0x33c30cb72b50d6783c8ba9097ebe255213790a2b4c32cd227313d434794853e2e73d4367e173549873d67a2c1a48322cde9f93ec119e4e94e22a9c8cc232cc739ba869585993e278ba35cdeb20b74adcc8312b5f282b2ad7371529c9013cb55454ecafd4e7a2826aaa73790abc0d6af13c528aacf9e93735642bb) (k 8 20 0x274cf404b7a02b322c20b6f59aec33d01b988f27326bd9214157645a4d3f30c92a6e252954858e14e27cc761d273d4dd0133c5393e4ea0267abe7e145cd89f8cc8351ccfb9b0f3d19b61c5d13e7b0193d0c15eb324c59aeede6197330c4793a7e2bec74fc9fc9e875b26e2e76f31e7a4fd27a1a03531664191e2a48730c24d522dd5f4fea653a864895a2dca16182059ea959cf433d662990649c940a65b9acc326c874f91eafc35161ec832dc10249aa4c32dd9e8b0a949cbf5f5bc45869234935492a8f398a720cb327c29e7a49ab68a8a7a3a1a8b6084f89f49aa439a9c49a9443a7ea7acd8e286a9a3c469222782356621aa4d68295a1064f4eb3d774b29ec78a3d2c61deebe1bc870de93b781673d37b1d153989f56d4f4564e166a9dbd7b28f27578b359d432bd4f52d772b)) (br 97 (k 7 14 0x25290a5e92b1c4467b3f15b29d475090a88c9ca4a22bb13a33c9f5fd4f58d1660a7e08352d1ea7a5f3d43447d1d8e20ccf2434f2972f5dcec4044b53b2867a9d5b8afa7f3d3387397a8619d434bd824bd435d8674bcbb2fe1b3329eada8e5ce2a0feaf9ed43638a4a763b9433d4564e14b2d4fe4fadd439987f5d94b9797f2b) (br 149 (k 7 15 0x1ec9d57dbc8b2de57b5e5aebe5fc9c4f97f4b24c57cbf638af4eede2e51193a971512fb18afb7863a4e9729027545a1abc5b8ce57dbd5f9e96fa597f330b34cd5357e7a4f4d61653d9bc4999cb751ca987e5bac6a1d7e0a278599bd4716d3706f9ea8e2da6f0513c528f65b9ad5ea784396ec9a9e7fa583f21c5ca4ca53541cc8b26d1a4394a31d27431ed7e2be5fd8c59aa76f52e5ebb) (k 8 19 0x40acd5350c505554b506598b3198cdd8d432ccded7831d8d432ce6ea5cbc1c5069b92f5993720ec620cb3a59ac4b4c23aa9612659d6d539ba2aa3a8624cb354d439ec842bd2f9e92f2be6f050af244a924d7e17eaf4b4b719c932225095e8b1454596c2d8de5fa6c1f8d55b96f49e5f5b1434b0b9579173b9e8106d52e6e63565aa5cf4bfa4857aca49a233da189d9372f25f4b2fe1a28467143432dc35ace2e86b4a97f6b2875b12650d2e6e15b2116649afc9b8deb7abe57888a6f9f204ba57c5babcd65055f9783a94cd50fd2f5fcf44467b4325e5fc04292b8a8288a5b9752e5e4dd7f5ad2f5fc357733)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 113 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, false), (126, true), (129, true), (92, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 0 := hmem (93, 0) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, false), (126, true), (129, true), (92, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 130 = 0 := hmem (130, 0) (by decide)
        simp [hcell]
      · have hcell : c 93 = 1 := hmem (93, 1) (by decide)
        simp [hcell]
    )
  · exact use [(112, true), (125, false), (118, false), (116, false), (110, true), (117, false), (115, false), (113, false), (127, false), (126, true), (129, false), (109, false), (107, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 108 = 0 := hmem (108, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1.main
