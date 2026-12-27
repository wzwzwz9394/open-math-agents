import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R1.H4.R1.H1` (p = 112).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1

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
    ClosedState 112 238 (0x800008000000000000000000000000000, 0xa00c06e2002000000000000000000000000) := by
  exact (br 112
(br 133
(br 144
(br 102 (k 8 16 0x4e579365191b4772d456aa4bd14e2bd2a14e8b62936659460f6af32ca3b79a27328a328e2322b6d151dbc9123e8b2d4d7347cbd32e6215e4b97e65d4e4a32c9b264ad2d58a810fa192a733d2a2a4694e4c992a32544c147cb122d5a1fcb168aac2bc85594d9233715689fab6fe2324cabca915ad92ac56afc9eb2c912f525aa8496aa32abd112f45698ad99594f52d3150e3a1365f94eaf44457a7ed92f5930d) (br 146 (k 8 16 0x54d395454d5253d2ce34d59abd14ac8c92b469b5ca9a938d98aaa292acd568a34d6f514a2ab3539c9456067b4b1314e4b5be97ad3b162beace4cd35ce8a32c9328c8360d5657d712b3454ae1b270af2d6fa3cb22aa888db47d5653e14a952a688a9abd27d56534262ace66a6af15357ef452ea6c16ad514094b2f43194a3cd4d49535515c8aaaa36d2a7316045d4ada9aa3775c45c9a6a8d361b330aad4d5955ca9a22aaab371a2aa2a68c1d054d56e4e5169664a922aab89935349e629e8d352e731f) (br 130 (k 8 18 0x19e8b1dd3f067dbe62a0a723467e3153152432d1f98aaa62a92950d7579a665b4499a7e9f3989f2928f248733449f35c8b5dd4f2b8b133cc10cb689164f9cccb5319e2ab3352d3f4e45b555568fa10a4daf6af52ccb5963aa6cc549a9a0459e8699a3e9f97927ed12da8ea9b31526a612a9f97d9327c67a2f860d265a3ead1f45a9974d4776a47d274ff4e5348d23e26cd75dea6ad2629ca8293c77322ef332673156ca4ace4f95f4349d1f1a260cfefa15a4fccc98c9d414e53f2a6c1c7f16ab23e48d39659b21966ca66da6796a6093927d5535cd333ccb364b58ca9217eb2a3e65ab54d52663451524995a2ca46c74ad5c5826c9ae15a51952932bc776991d688ad678a5262ad64854e62a4a9b335154156ca2a9a98c9d9655d7311264abcd932d8b0d) (br 134 (br 98 (k 6 11 0x232a72e44b93e4d947931965c93e6797e4d93f1e547670baa22af648c18e9ae5f129344a56a55e3c93d516ea222c92b52b9f9d44a5274fd2655d655ccd9ac8651e48d52a224752b2b6468b) (br 94 (k 7 14 0x1552caa52554528ad9075baaca46541a296baa8aab64790ea1aaa772431579ea92a6aa654d4d94a62a788b64e861d4a599843abc60aac87770251554a4fd3d636aa5c58db296b29511a2d2c8e8d73442fafca732eaa4a84f9ae8ea4d6bb28791454a0cba5555195068a85) (k 8 18 0x1966c8c12657146469a7ec99e93f65d124c5274cd3fba845abca728cab13eb9156c9b2a55851826b9a6679966c895a35195cd14578cb54899649a3550950652bd2aa95f94e6999e6884ca22953657275055b24c12e52a328bf344b93a9f4609ae474d76599e6c91d12c831d4d75c9a2850c16059e6897e13ecf28c8b344d730451afc3ab255e152951514ab04d1032abd2abf4984ab24ee20cc1324b92fdb24f5311a651cfd5328a98c8c4aa633365ab424d7e5695e6b9162fcad699112b44995ebf688af2a4ad26d9e24c254a918c9f22d26d71929b4acad1924fa9c56b3d8244549325721279fa469333d96a5))) (k 8 18 0x63445ddcb147c2b59254af2a4d4c44a32a4d14a48aa90c2d47cb15692b3897747cb144ca412b45abd1147ccb2f65213f47f2645a96930b54e52643196632aa4f8accfee26ba7293a56731ae9ca57a315954e723995993a5773272afa9a606523794aacad629c954dd0c252af264a525495a9ccf45853a2cf665c8c958e6a32566b8d727e9a5eae68ac525252eca2c54b14b2a8ea54ab6aa30aa6a96ad5955517b315250a196ad305490bdbcae68a515652e485172af32c559025ca8abd4a953515292e42bc67306863064693a977d256a9aaea6a9e54cb9a1a9693a7aa2a53511a25cd9c989a227d115c9d56a4f5392054516d29e8665ca4445164d99651ae58b1d)))))
(br 156
(k 6 12 0x4945152a2760ac08b95ac75111435bcd354e0b3f0ab3356131498a97531754a97e1656a62ac35d296c2aca5fac3498eaaad11536691e94aaab79732b)
(br 147 (k 8 18 0x27aa6a8a31545a0cac32cb52f4d54a973490d5a88ad355525a99ad11aab2a8aa79455feaa5ad2318d5dd6165b02abcf54ba886597351a69511b954ad25cd152b8e95759569604b8b1a95aab450b9cae8b5128b3f53d4b536b25954d12a6a94b3d32669a669194aacd1428d92aaac669922a6cfe930d2ea528d32f5a5194a1568c14f94b5653d2fdae2f4d92b37395854dd5a5364c1334a4a9f6529593311a22a2b4aa498a7ed915151a74aecf49ea9ec186ca4bea82a497a52d4d1b349ae652ab34519aa6952a2ccd2b86c949893e545591a65c59b6097f454cd3f0bfb994d65cc61a505a305) (br 142 (k 0 0 0x0) (br 162 (k 7 16 0x1474f4214cd306ca3b95e51d7a5adb2abcfc526a6bd8ef230d5334c54ecea869224f831c3477262a7a7b5359c58e47494fc9f99c445ca9248d555c4baaaaa8d1d4d86a572527eaaca4595414a447e7a66cfd7a1ae4893eaaa7ebda4865d554fe8ea0ccd235661b190278c63bc8e1a4f96a2b6a4c7d3327e7f05) (br 165 (k 6 12 0x88a9256c353d41498a331f15386a7a6a8a8b06bbacaaab02a6c364a828a3a830d14786d749f3463333) (br 168 (k 6 12 0x286355814f55530268aab2399c351f27e91cc428c95cfe1a5aca40d7bbacfad605295561b2515551d318693e68a824f67f05) (br 171 (k 5 8 0x58d6d9ea932b4ec86a0a27aa0c34d18c8a9af46099ab0c364a4f549554a4c965733) (br 153 (k 7 19 0x6459f183415553d534175a3a9ea9a9b0d9896a62ab2a49aa5752b9ec44292a6dd46cafcc13361a2a6b4a9f0d5267b2305faa45fb6454b041a59d6ca8e1b292a69ea9a5353d95854d74c14ae9251c3c95e52555519314ab6498a922fd67a9b04aeb02aab361b250306ba66c946acf57a314baace4fd7ed912a9eb04cd869a31929ea695d364b5a4ab268866c34d18c85ad264b05) (k 6 10 0x464889ab311199eca4254a56493e2d35d17e56992d9306523542fdb2609ab298c8a930498b02aab3451b66570d0c13663f05))))))))))
(br 103
(br 130
(br 156 (k 7 12 0x2548f29c592842968e99a969b8b0d8caf918a3d24acc9531474588e657c8ea6495234744794aaad26ba4754546511b3acca4a3a98931928cd8c9572c4cb236af568cb2056555c65cdd1162c84a3a82a9a8aaca9f35) (br 144 (k 8 17 0x1193142a47546afa3159aa68a53361a254cb344b341d5454e829a8559b48d18a54c3666a58bbae30d12652a366ea188d436aa9f26a9890d99a46a1842d955710acb28a49c7d124344693f19248236b31f10a60b2c8f99642a24b21148d27ccb54931494a0a8769282a1c643aaa4d2ad0aaccea62b33334e9e54ccda8a368f8cda69374651ba585a99b33546922a6aaccd1f46d515354b5264a54d4991856a6e8699b332a71f34d239889f524d9a1855cafa993ead5746d3366ac912353d4dabb0265a928da8aa59499ba82192d0cdecb1d) (k 8 17 0x13309120cc92329f6c848902b49933322d9b491415a6a7670a3992aacce935d24a9b86c99b4928e66a93190ad6694b31506670d0a9b49335a59a2a52548d11aecd44653546d6a476bad1091b25552a7471d4a0ab61a9a9a3572aaa0a6a28f2386a62888b3555358f9a2524a395a8ead70d34451d5215c7b27d92b4a92336b3358dd449ea6ea1953998a4c6d194c5119a9a34b10d344b34d64643535346322c6aad24d14d63e0d99ba468ec349ba3ed123b4923ea3ae2a4cd63745)))
(br 134
(br 144 (k 8 19 0x3255553d2b2e2959928d21223ccb2aea64519295b7e5714550d2b4688a2be6c164435d4c564a1246a578928a95909649a45952ac2923a28715754daa92b928ea2e50a182699169b1665c9967931251636411728752884abc7f3046915e99a14aba7bb9213ab6749ee0453eaa5cb0aa2c0c5798242d949ba1e2be4643a66cb5686090aad43cc94ad8b411a131606517026d4c5aba9259d4f15a5994f0326f5732d499e93d604cb5271a59d3753c9ba7b5740ccb527062e485314cdbc97d262a1a4c4c64649afb5732d49a89375149ba4ecb1d15a648f24091211240ab445aa9722e4d119699aca48d4d4ceeaad4286096755324ad1662ad5f2b43d4a4cd2319d2b47459d5ec943d8b291832d6b334e6ea78c533654a7d2b99a4711) (k 8 14 0x11d48d3550c2364651d5592a329accc9aa3b1b26a6cc3c22333aeaae0a994a4b33a89826c933a2929818af32e1367135b49b2ab8a946ea2545353661e4d5194952336511a29250ae46c8d2921e9ba9e50646a3a9a94a327984d646a91bae8a0a3b1b60aae15a629827f16d57a88a7acccb46db210354a926c983234468a2568cd054d54cb1963b7b1ea7c8d35998a3c74a51478dcd4a0cac9ba8f29466133d26e3263687a8a545452569ba86adaa2a2c6c95ccc62c3e6a54d49214d50b34c52b8190b1d3668e3250910646d6655d4d9b13d4d60699a3660b549eaa24d68a525838dc76464c5354ac29566549566295e64a573351622cd))
(br 142 (br 144 (k 8 18 0xc1244a92bcab552faa9b425453d9188b452cb350579c45f32e3632ca7a2a6e28693326525cb1448e8a236b3cf4b99a9b4578d24991b2e4c581893b2a22751924f9522c4632b49f4dd8a2a5125c89f59662850cb2a8af3a89f42923a2aca09239a4cb927b233258a8d0ea449621d67a23d55516a263d7515eca2e58a95524498f655b364d51b4c6a6c7a4646c5698b3d4a7824a59b2576f2a74e40d6519294956af26e4aa6262a4d112aad42bc88acc9b4a8c944847c0c85236af5698acd) (br 102 (k 6 11 0x15b2b5253515aa91195852550e6a16ab3a49352b5533909b2be9242c6c2566a62c3c20c2ca9e32448a4a224ee3298acd2a28f354f53b2d2aecc49ec244192b51568b346d8b03) (br 158 (k 6 12 0x23294c0c12ab52b4cb31607690ad31479524a4a76065ad44254b5354b8b1606c12562cca8ab4cb31607450a981859ab66aa491a4d58b091962daad16a4ea9cc532e062d69339) (br 88 (k 7 11 0x40c9c96ad14acb30a9818cb688d52d69295d1c2a4ca3c96a392064f9a25992c354c581a9255d4b20657c6e566f0b58199612a7d314d52a4b5a889ca74c5214b5426ca2ae9dce63f3512b55939599352d6ea1a3093072323) (k 8 18 0xaf4248b2a457997034ac9a93968aae46555a28b9344c1878c121e3f91936a74d52228cade4c511b2ad6064ec8f96aa2adea986d1fcb55c8b555ce450e6a92c3ece9510a2ccd324d6a16ab3544892a49b304b96a8b322c5a8bed1629492a3350af4e8ae47911325726ac0c4dc3c53ea224cc9b7a8f1b4a85cad4c51225a971629aa95198992a485234c9304599a649ad468b1429cad4e90a3255260935446a224c835aa54825dcb2d4cb2cec3553746d2b832ae819039dd1d1f27935214b5314d51a295a061733946e8e244b5a89398fa54ba57d535dc5c88526d5a5a98a65d1c9aa8aa49a2a1a5692d94c1a56a4aa71f4385ac6c5723d37354d74b))))) (br 144 (k 8 15 0x12637aca52ad76d574b5aa74126e26f394acc994cf494929a2d34b68afa9e95c0c5755d41a2c8c4de7b1116a528b52149527cb12943da685b636408d62db1b1af1aaeb144e50f62de462afb19368c59e86d1842b962911924da14055498cea195233126a195259886a62bc8521f034f8aeb556cd4aca32589925497209f64a1254962ad2e50a325192e52a2a4b967d814c56a46d372e58a46d3752ca6a7a47c57b178f55c9f56d4c5285492b1b13e8f2ad262547741e0ca9b06b315e2bd5ad30ae39a8a5cb16822d4c588c9446945aa8d21a46f234d95267a588336049ed5c98a7b033148f90a8195c579ec2b4b53153264a1365152b19a9454d459a8b2531622cd) (k 8 17 0x346b695a6f3562c6d3b47d2313d3154943e6a4d646cd1399a8d56884ed6b3527ad51614de7a62a6a4f5aacd958cd0c5304b59ea66a2a12d591c442a53d4ad35669ab3127a10e588a3c0d2b2ce7ac58493d5aca4579524592b4fa8a12b2b335662d53d544cd9a8c526a5894a6aaa4811ab491629f1222455a469aa6286caaf3b444aacd59ab384a832550c4ed11669aa1e4cd2c446cae3da82589aa950f66aa04669aa8b9a852d1b5a88dad6722768a2d55a236b5929456aa13354f9234a48da533d11b4a5615a94b9c8b559559a2a122d53d2c55aa0cd42774b4f4b15a84a8bab8accad2c4b96ca1260b5428b8966c5995ad52c646888b115a5891659b566acd819875d51b4a4b123694895a2966c50b15aa124ab55a319)))))
(br 145
(br 85
(k 8 18 0x2f4b31774ed8366ab3034153911659860a6abd444cb908b332e7232c87818b321a46e33031164755559c9d394ecf4356a226a7a1ec6309d03c197e254bd438b31825f9466326aa9a0659e5d274984f54f035ecd615a5296a6a97eb340c43a9cfe3255340cb310ea744935354519532a59b0d444a9c153b330cd524b590a0693a724e63292a0a0cd9a92a49daaaa96b1d23aaa95a6ba4e9cc1466c2525a885063a9ec85534ad03b78ad244d754eb646468a9aaac253916a475aa9ea1303a39050bd56c852535e66b105896b212a7355ea12888a9c24b54664a49d3308b5290b211ac659fc49582a72761a10a608febf29c9d4f484942a4ac5ab2926a958bac74cd496122ccd15c468c15254466655d7f5c547325390cfb3583ab93da2a731d4a466c26071f)
(br 73
(br 89 (k 7 16 0x51e6684a066746c9715a3390648a3a4350940e8e7f206a29298d8475f28e1d57d1ab51998b663266928672078367d3d2c505a385aa0b51285254891b40d258e8dd39019e9e6365e6662e060a7afaa692a9f8b4592c99a12459475dc2c58a7f8188ec0ebe4cd0931cec20b3322d1bb8906bf8d12af3327a8baaa7229f3d46d8316e3b272de8e8aaddd1d9baa6117550d246ab5394764eaf) (br 129 (k 7 13 0x31438ac45dc8d2b58a68a3a5485f2b49721d1d23d7a345623251d5aa8cbeaa2474b123ac92d4e631451952c92d4be314c13251d9d84855986a8a8eddf2e43a9cb789092b0d242a292aa899d1dbb9294f5334dd6f3790eaf) (br 169 (k 7 15 0x121414b117a871629ea6646d935bd33a78cb8ff3322d87c59336bb2c4850d346a23c90d609169ca36bf17f908be4845f2a70e06e6ca54b127a5aaa262a6a446dec3aaf21bb88f8835fd25c9ddd0e1254d592a39ab7717c18e1a9a9cc18ea2871772a4bd12d8397999339ca9c63d1f4de66db8bba0b33c9a36d390eb785fdbd8730eaba7284e3c61d5790a377721e86af) (k 8 18 0x1272d8b13566639a9c5694e589026897abf2aeb7b2c54827c6d5749d335e91d415a24f5293162b8c7330af5fc6c519354a57f098685f8c71b69c8695c0c70d4a9a26b9cc1ed3186a6a8ea048f21a9aca56f908a92ae93a66bd18299a362fe130d0a8d04691ed1d86ade8dc84264e447b172146d3329265c9c3c8e62c5466b97e65a36631386365c5193d8ea0b270d15f963094e44f5333661a4353d94c851b1de3ccd86918a7b474b1db84f50928cb1bb90e4351bc7a3b2735651d7c7f658c78c6434cc671fca36b92e1aa4f53386ddc39b16d3a1c545094ce1a6ae3c518e6a2a67cb53890a6a6a91d5ea9c47726d5a66cbd19dc57d4353e7a466b658a525253528c6aa3a09f0d47d5abf2c4b8a8eaad6612474bf25caf8d8d19c86cc345055b4566d2904a5a362d15314d55b7f1454153d62ce55518a58c76428b))))
(br 55
(br 101
(k 6 14 0x13d4d5394a5114251d8197a2b4d747642c51a281ade949731f046abd334261a5993d8188d90a82d91462be364652594972b1)
(br 107 (k 4 9 0x3987b35a6695abc8f17aab8ee9721c63) (br 95 (k 7 14 0x276444691d9fcaf12c2196f3f8c52c51b4e68e15a43ada3e8b11e530fe2c52149d166315e549b223d628f9ac21a3e11a58a54af162a12948f599cc47d16315254756623eabc2521959ec9595a34493c3457095469cd8aa3) (br 81 (k 6 15 0x3d8d23fa0c8d1d51d5995e56962cd16681890a57454953594859d8c52abc8ec9c87868b30ea48a545f3984aa45394acad4eb144758ab90ad9cd292758a41562d1) (br 75 (k 5 14 0x952e4670fc8f98c371724bb1b169d90940db32078b4870657acc7b) (br 71 (k 3 4 0x47d292c433) (br 67 (k 0 0 0x0) (br 69 (k 5 9 0x4f1626b102949731f0b15dd1b1b2248b64fa39273f85ea5258d8cafb7895d8d094ec7f40e3eb3) (k 7 19 0x256c5344cd2e4ab97f2c69dd5cfe4e4ab8b7038f8bfa3f7358d579984352a92a56a49a25c9ce8e2c695ad69dc7c9cccc2751a4cd1c6c9aa27527629fc9e09da3481628816c97a58a54af2a4a52840e6c52c5825495e990b9032073b0dd2716c8e939486567b13a771411ee66afc18a906e50a4e7f2bc66b30912a57a669ac19a4aa7529365660e63f93a95415aa13ab35e836566cd415425c9a283)))))))))
(br 49
(br 101 (k 7 14 0x6e2fc0c474be8b03762e064599c40c5b22d4e7b35cb18b6819dc29f4e19b034368e2b9fc338fe35858c7529425398f95758d2753a1c8305b4596353d5765d6f51f1e51d6f62d4f4de06a319a588a99a3639ca4e9087749c560b6a71fd47518778dacc86a4e90aa6bf) (br 107 (k 5 10 0x5894a9723c295056c90d40d61295292e58a58a8c83) (br 95 (k 6 13 0x58c734e439c85270a964a733329286a6a4d55a4c96254935346725dc8767d5790a4e8b2526caf69c86cc268a1d4ad19c7b1fe661cc4b90a4eb30b96ca7a21b8f2ce662250d296524358aa3) (br 81 (k 6 14 0x426064ad3548652439034ad21254e60bda3a526cc25032a3338693ac518ab915a629624eb344cd29629624eb4410f035694a688c521c43a9c812748f5e8ad23c95345524e572c9) (k 8 18 0x4950513ac518acd3544eaf4b12e42446c9e43d144289aa651aa4f39866a44592b458509889b28fe9cd38b63f1b29defc336129da928f9b2365412e54a58d1cfe11f3c8fe4eb14d9354bd344ee0b657068a451d3cddc5e972668e63fd1cceb323e112308ae372754f49cce295273f827592a3ccd0313940e7a2f4d566d8c4b19a5ec9d4e2fa0c334a964a568e8ad2f4b941a1c1cd3b9e96243959354c1334b1848b1304b99c87312c8755e4293a2c20c87414c913b93a7281cf4649aa5cd454e3450940e3e9489da3e5eacc8b58a3c29eb7ccc6897a86933a28cd2c45b84a3747133dda36336129091fcf8fc2c51b60ec6c5a9e525359d95d66276c507ebd2e58b1ccf64590e97)))))
(br 43 (k 8 18 0xc52c5032e4459a2278d1484ee4a53d51e5681a8c6b20c8f25c2fe8e8ce8b908a3046a72e61a68a06cb12b40d46d72fc8283ab14b14a8ee09d3f8eec52661cd4e5bccecd2e4d10fe3b93d661dcb9438b345859b34c9478c518b2b47491294832c4b523ab93448189e95b254618a6a99aa722d2e2cc4eac4b92725c99c629a2589731d20cc965866e062c4eeaca56a36b8abac6869a3530ceb1a728ea7625acc5be1290cad7e7b) (br 37 (k 7 15 0x8a8ea0647d5ecb23c41902a72fc819a24792e6b9cc19a58c246cab6a1aaf2149d4e4b91f1392fc5164d2bbf8a5abac693a9d5e8b09e2f91e5f9665392746cac97e3381e93abcd732c99acc4cf66a71384bafc35a66af23eb329c7e056938ceaf15ecb2fc3ba9d0e2c4a50c52c4b9458ee5ea9c8f344d732d030b153acebe7b) (br 31 (k 7 16 0x124812e54e8f8fe8b0492051b2bd166b1cc0918696a94b24b93354e689966b92e8321a6a8b32d4bd2fcc9354818ee59cccb91925f96a6aca54e1ccd50d12cd03cd90317ce56312757ab63f8d69114e57cac82a7b1d15e5fb243fb5d8a0b949d0664a9c971525f972cb35c2791695a4eaf17e3f9779992b20d4eb36c8a72cc95a6a99aa6bf4163e7b) (br 25 (k 8 17 0x54c9aa7a9299a82ce52b2a681a56c914e8fc74d70af629a2159ae65946478a12e4425928eb2ea720c8f35ccb2fea64751f45851a5228e6e9db153347cd92c6061068ea9d1f59ddc3f92b54d7e658339fd6658d77256a2a1a734849ca3a41c9d4f5f11f458bd1929ca3a8fc0d2b1dc49d8a5e8711cd9a8b5381cd9266a9cb9345060862f8d62d8e6a73451e6b90d256458e6cd2e45cb647f2c45c8e6c55191b4ac364d6a38fe1ed2953a3e8b5f9032c4c5206a9a5240a9d9687) (br 67 (k 8 17 0x314b90d68fa2c3ba062f8c54581dd3a5cb24ad2181261a8b2e4652d90322cd61b25ca2ce6a727a6ca4282840b25425a82a61a4e8e6a76692a5c9a28304857a40a0cb9538e6589a28f05345906970828e6a72748f2248eab4b96489d1cc8123cb1162ad66895af44761a771724ea2d8a13ac52c5a2a30d28e9033d8b93154610d1ed7175544af99ac68da562365c95a431b262962472564897c674588fa2ca60d986a36328a640a2cd63446ca3e2422490c7b53a2ce6bf1a254ca6358c5364b121a909fd4729d1f458ee0b18ca4284a3640b350d15e5c9631d8188e94f031dc53a2d4640d531dd06cb) (k 8 16 0x4d52158c8b54c62a7a66a4a82ce484a432b20695aa6c92de53a3f1d35c86a2284a42335354967247e5647e3a2fca723d926b85fa66a332c8f2cc8e9381ad2ed732caf15e8f15e6597e4f54c5797f2b2ccb195e2fa7693a9d1f07e3c364a747d66c7aa668a0620ca9aaf212434565c5396657947030bf538d7271a25a91f599165f99eaa314d10d1336668facc3b95e45b2c1cd8a6899aa32fd222fd1f12a84a4247946159dc2bc9e4cd7f532424a99a65947036492146c35adeb126a9da7ac5206cbc7e3a1dc6ceb6af60d9732c8f2fdaf770a91dcbf519062fc7719d164799654c9ace54508b39c8428d172753848a562c56f8e86e339fc4764eab8594e4b1b1946c1a9d675f))))))))))
(br 157
(br 85
(k 8 15 0x9a9ab1f4ac99a8b3d1354e46aa8a3fccd5b668d53053910f56e6acd53562266cd15a87b563e4d67b1914658a7b2913f5997a9a853a7b5d3355728e9fd16232524e516528f8bd4a45eac51f92895a6e92d1d2947daa49d2525692a1eb147d9b091454e50f6697e43c5aa4b3915a344c12e5aa6696b510c12d4cda8d95622f49322493ac4a9966bf94840eaebac25515144d54959a87279e873127426e621b46d5acd8343d538fc749e85491258ccd3d92859cfe32092cfd5ab32a547152c98fa3a27d3f50e4e47c892c5a305)
(br 79
(br 130 (k 6 13 0x2758262993339fa6a68c644d53f27e73a98ca4781f5b2aecfca9525ab254dc27b614dd459a9b21ab5b515519fc9d1d) (k 8 18 0x135354a295952d0313aa58f258ab2d599a724244aa8f452c252d5928e8a9ccce6a40d359ec6428e99cd5498cc3c3167a6aa8ea2cad3103899613ac91466ac506597345629b31951862aab0958851d7aa298b0359d351371c4a72c58a6099265856aeac59ac267b290b15d46ad2e7e365455ea6a3145eac49f963318e66b047a52d95e9aa791924fc7362a8e1298c945e92aa594e212a5a8a99af67a28d594f54b27f454264a0d935aa34b1256cab6a8a5499cf5aa1355555994a5692a8c94ae292acea9a573d1354264a9eaa295a558b112964e46898265973510cb4e8e6a9a6e5cd95620d62cd03a3d2cb3a6ec1972a32c45c9637929658d458a2ced1645494ac5cc0d7514949afa5252ba3903524deb1948b4a930916984cd57513a6ad446a93728cb323cd59aae2b3d2d5328f45145389534aa9253c0e7b1d))
(br 55
(k 7 13 0xd14ac56d8a9e8a95892b6ca8c5308cb14d13351d5191e4d862a8a669ad5b57c0c958c54f5298eb7e4ae3eb317a66a1e82ccc18b299aa9a40d3fa2a1e8f827465a294594b149acf63227ec54d62209562a3e9eb169d1475e5514f58a8fd14aea932914559cde3a4a459a3d371ce4a27eb34d4d14de0a93)
(br 49 (k 8 18 0x949b29e92924ad92a681a4f3dc79032cc7e27a62a531d2a6c92526cc0eeea71255153949d31465056c88ec46a22fcb19492b49c4754e6bc0e7a46529307254177e571a795a7e2529eaa287a4f8f15d77c1b7e54583b98cd19266a9cd7819ac4958a6aa3a167bf1f86a9a2b335c9732cb9252bf2c4ae7f18f0fd77b18e64b9366584a9625fd8d27545454fc4ea3b3916cd38cedfd2d671f13d3563298a4e94a4a15d773260b33212163199a91947d314a50f244d76a89b96665ca50f14e599a24a99719628bd4d45e95252d6709928819a2c520631484a7f2546aa6bd166d5888a92528f949a3b1e93af4949466b97ed10c95193628ac52f4c953c0c51d39a5ace3a28e99acd353460a93) (br 43 (k 8 18 0x12a2452b4750f5e92968a8c5f94e5189e29ca395916732c69c987aeaa22d9398fb7e5397753d39d58a89b295c24a7ab86cce51fa591fa28d52ba40c752946505938488ce9ca571f9facc93a32889053467287ccc8c868d56529ca568793d4a63a6fd5b4591e6b91d4b894b14b32d48ea1ebd2e4d953c0c8e91d4a672998bf2d442545629964257eb3129515666a9466ba2e6a28e30522b3a484ea8a9489d4a545629b35f9aab39f86bcfd0f5c5352e24a68e87c2448a1e6bc44a9a52a4aba5764f1d5e92947d19354d74445997f1d415a2314d11229c8958eacc4758a47582a735e0693) (br 37 (k 7 12 0xd12f53331e19c9199acc5792e59c0c59a063f058acd4e21a06ad8d75f1055797e658a38d51fa4e27553afd2c5264e9fe4c4da4f33598a52b4b12be2fe7284a4eb34582da975f24eaeaae87a7f8f30687a874728f335e9194c50f42457c760693) (br 31 (k 6 10 0x8fd4d6329c68ccc8fb7e9f93f539193552999acc3563295a52878d5848a78ec0c9b9aa355521625a94abf252af32da223b4523e84a3b530ea56a3ad54a537598c50e640c7459b560693) (br 25 (k 8 14 0x12b49d1f4650f35c649af0525254e3f1d17a54d0364945bf935495059c89a9ab194155a6ba1e93053916579af03158bd2ce4e4d90f40c23d294de3a5164a525718cc9c8ea628ca4f4326d2777206598d72fc6720ad921281cf43163a98a1e88d4529498a8a7a94acc2f6524097247a8cbfd58a1a06933590511d59a576523a98a1e88a5751286a9a5659ca4425273d5389cc65114150f27e9cc94d18e6b9c9eb75f1169f88b32da2345490cf3f5992923c62d14d581a6f47) (br 19 (k 8 15 0x147092333958c5fcac66a4ac943cd726a9c9926bc143594e28cbf94a3f1d25292a722066597f53505923561e6b8753250f35e324f46b47e3b8f0b38ca624f65292881b253943cd78893935e0bbf10f51aa6398a722cd72be069388ec0d37770a3356a2acc51c0cfe0b1c26569fb6687a8d7354cb3538a314d5340eb75f28e64a6e9ca1e9a93d2c33521e6bb5632988bf2cd353544d55384cf6524d45497b099293549492aeed6af45fa1e6bb562214b2fd665eb14a987361ecea5c7ca4aa7292a73d27a28a538e6c551c0e3a4cd274fcd14d60a93) (br 163 (k 6 11 0x9fca50f1b260a124fe8a2c294ac66a9ec649fa6a4d53f526132511a92a7a9aaee2cc6b35c59afd3d6ac44266a2ace7e9a9a288a3f052722cea257696a28b3ab89aa2d498783991ea326cb329e071d) (k 8 14 0x4f53127b1f49c9eca428cb384c94818a759c644f4b35393d14cd68fc744d63242652424d79ea4a47c6ba4f3d8e847accd182a4c6b8ce6597e4790f1cd534cc4754e459ae4a55f03159661aa4a63b032cd3611d46546bd26ac1a66b3938b360d6754c6bccc8ec0d0f11f06ba4cf63a2bb1d9493592a33272069b13d8ea624a53d8ca4f4349ddc59a1229d1f8e9194950549d261ac7317c8f09381a6c87aa699a062b059a4cee45c9eefa717e299535ccb31462951159eac13d8eead661b262ead47033f909414672fc82a8ad920a5254354d5584a073d0b13163a9b91d3561298a1e88d449e97e28cb34f4bfd5ca52641459a576523a84a6287a2295d4450d7a95967290e659aa6425273d53864a73192726c8d594a7b114150f4944f5051cf46b9c9eb75f)))))))))))
(br 163
(br 85
(br 88 (k 7 17 0x46d1f09534612a8895224ad3445a90a5ecae369b935878cd5253d254b59cc7481a73311094e63a9eaaa9aca48daae9c8bd334a384c953313f4759a6086899b3547525848c1494b5336731927e9ca628ca3e8ec14b9) (k 8 16 0xcb1826b996989933d24a305ab5917abf206a3236458e6476062d49ca3284b35253f9834fe0a1093fc0d7335c7c9290f8e854a1c59a86bf28a84cf4a394a0a8921a434b54d45f946acc951b27260ab3191658d9352ce4a30633054999b331398ea62334b5c0d73272a0e0e3284a0a18266aba82a331b55d4522282cfc5997a609af09207399e866c6433633052822460b1b222c0a3698cae664451d435094e46a8a15e90d65a1c7916a5ea8e529d1aa304c93567a324c1ac92543d1f1ab1912a2c9aa5991643b3e2cf164dc44248ad465434c53d81a8a87a731d668499170d13350d229510abd5f8b34344a9164f9669cc951f4760aa7))
(br 73
(br 130 (k 7 12 0x131152689671f152b8a828c8b3c0a632514fa9a86345a61354decd671b0b9aaf3f4d4d18c9195254f86a6235450cc6220d92a6a2b8a62a4c3535086b04bf4dace4b330445b7c5a9f535991b5667e4954f4466b39) (br 142 (k 7 13 0x54d7310d54e6a9ea6f4b2a6a48bae657d293539aa3e92d5c13ed5585379a89f2a6a650cc14dd314a61aa4c3c69aa64d51f29d41b9d145152954da2ae95318b615166a67cbf4f6933902a6eea7d4d964d97ea18d16994f54d671b1514e5315d5622c298ce69609b60a9cb10756993e6a97ab514ec52ce7a2cece29ec535cd152d4703) (k 8 15 0x18b1f554d543d3909f2cd8a68a925ecd440e8aaea729e856a75392d431533a5acf451636130221eb129e12a78bfa2b566b194c481aa60c96294aa2af67aaaa9a27b03162a9af66a4d47d534895556123ed16a85f946acd14aea933d2baa2cd6332927ea49669a8bd4fc6a8d5628b38da6e94cd612a0c9418b094cc5997e9ec6e6a98945304a5ace286a784cd5313663216f84aa287a7f591169fa12bf1095451a4fa82a30a0da6129fcf6530d2529ba624f49f28a8493ebd9a89ab065fab243aaaa6a7b2926b1f62929233334dd3117f3557481cf5aa54cd527ca92ce9f85f9977762cd7a99aa4faf42449b2fe66cfb162589b9face4a297315646c9829faa2a294b21ca3166bf98ccc526669ea6b194a4948c198c0e1b11)))
(br 55
(k 7 13 0x5f93a6340c9b1cc83054afd033449b2e5624eb4c4ba0645b2c2f5b22e56262a8c354bd6c93a1116085cc45b248a6c732752a3149d358d5256c5494b18e66b9371d5886598c59a864b237838285c93b830c67366d469f)
(br 49
(br 67 (br 130 (k 4 5 0x27cbf4345890d5faa4d1) (k 7 19 0x465334e414e58af4cd8ccd5314949a85ecd6120a334d7a8fc264b290bf32d4e448bd32d8a6c899aa287a7ed95250332e530d13a4352b344bf628a96684ea3465a7c659a7535ec4403291ea9a8acd56c0d1134cb92fc51906bd0ad81b2d4e32d4994845afc5397ecb8f89d2f48db344b588bd47c9b4e51b32d8b1d)) (k 6 13 0x2cc8b35db253af51d274398c5244854da544e94e629164d9ac629ae2cce6a3166569ae13f92a6a9cc458a688a765c14928978e8f28294ab1))
(br 43 (k 7 14 0x10d4151d14659a07631462d90635996332c6658b6829635301b0cd461b3830cd064588ba9b5c43450cf48b32db23f93a29eb335c8322e0a588833592c1ac33d995922d052c6a6731628194e13abd13a9f4183154e6ba2ce614d0320d2e13e9c8f26c94c831cc0da9d5e99b0306639a2d965f8bf29da63450350c476ea66ab282e6c5e90f4f985566064cd8b95e0d4687) (br 37 (k 7 14 0x3648b3149b2c44db4c8f0a6358e669afc819022757a6297ecb21a4188332d7aa718a1aa60a0c7322ccb9e85ca1eb21ac8ba596614a5e96ad9274f240c6b4cc730e6b332d6231486a92b34d4609af3f3460a9f) (br 31 (k 7 13 0x10541a7ca71acbf32cd32cc22c3b32c5b20d4e6b97e4ac69cfc8b4d911414a19168199659b15291334d966a714ab14f8cc2f5b253895c45354251d29d2a365114c51d29e0a475055884f847331af031ae6897a5f94c998a68196c730a639b2c4f9968f94e8308353b4d0f530835397e6593620c4a4b181b2c58acd3f6b) (br 25 (k 7 12 0x34ca308683548cd32e0634ccb4a839afca532cb945a9c2fc9b32cb94a9a281952b1196519a2c513f4a50586a06d91465990a8194265892a6295c4486a228cc15b24f4c528c6b948b920a43a0c2d905398d641a6ccb2cd4e4151d32d629f) (br 19 (k 7 13 0x2181f62c36a323c51846218b6a72fc6b222b397a68a06d332c2d82301b2391e29a1c7f10e5b51858c0d334d83f86c5b59a7c40d4e478e622da66886c962534ccd35f996364c52c48b0792c5367310e58c0c426226c942b30a659b2d3f53136162b31ad4343d0332d3f6b) (br 13 (k 7 15 0x6b0d69494c3c8d61e65253936830f2254a636506cb0954169e4daccb38954f46c94f05a99cc23f0642484e0dae60f66274b935c4639a8c4d98a0976c93a1da0d3e2d89b47cc535866c0c1a4591c4862da0d4e5f8475722669d5e97e5320d9629ce627454a9da663d7b2129f13b030d98698a315398499a27e4a828c58ee6d4687) (br 181 (k 6 10 0x849422852a1cd4335cf5671ae599374b2c43345ecf5055392e6b8832fc8f1055492aa769858b4c9f4d858a528fc0d9687) (k 8 17 0xa314c538d6659470310342546698a64f09d364a7419198188f16c875190320d3659a7c659162d8a74d84ea0c3b32c9b6b8e60a62925b598e61cd4e9b1b28353cd732d2a0c532e669fc9465c6d1d82865c7505295620629628b29afc45a7ca7152aba564f847330b12d5334f88b16d4f0313e730cd2e410c9d5a8b6bd5389b6ba0c9f94e1cd059991d4460627d1f41b2c0b61588641aa50322d4e2f5054e87322ca558b4d0f5309b16ccb28e0610d1b34c5b14c9e1b253a0d0309d1ca8c819069b136b31664d94e814f8118fe1594e178768316c2d5364e94c25536b312a9e9cccb13329d3f928cb8da3b050834f97e109bb8cdb1a0c5f538e623666a4aaca0b332fd1f29d96274a769a1ea640c4f2529aa0a9f12a82841a9c9f14cbf32cd343d4f360f))))))))))))
(br 85
(br 175
(k 8 18 0x4751949c4ad3fa993f59a86a714ea7a4e7f11d4453a8926e93893a2d4e931354c4b59e9aa5653592a3240d274e4a7aae2ce4fdcd6b93a57515bc9a9359e927658eac48d84328f0648439a4ac1966bf28ede50ca3ad89ca8a5acf45290aa2a6a2163a21535474f25ac845e9a25a996870bd4368693afc45b0681a8d2650ca327e1d85ed0d6b43d1b4fe0693358a7c6d37197274acfe4fd274e46a97a65a1c2867a790a15ea8d3a27aaaa4b0913d5ec8481943b5afb1d58839d4d4312745a4c6aacd4f29)
(br 81 (k 0 0 0x0) (br 187 (k 7 12 0x49ca7890d0d1b4dedf2929d5b15753d1b59935a1cf41219ac0eae21357b9a4eadc7c92a1e8fa6e15b3d16a3356253cd6422c4a2cf4aa9a22f67b21948a0ccc894952129c99a6ea194e4eca61a50c29e425897f290cb8dcf4a8c3c949575d5459aa7a98c7d378e8cb15aaa9931f4f51d46c8da3a9d2c60b53) (br 193 (k 7 13 0x93a3690cf50350c4f56631a3681a4ca1a6ea705c94f0318cb395a9e24e6e24f7b10e872956c46e564998f59843d5e071f133c78648ce278fa3a4cd0343a6e4f8664cd90ccc99c7e9e0a14ea1c4a53b8f24cb127d5e20a9d26aaca66b1266a1a4dae47c86a4a27b5d72d8920622a092147c9f82ccf1753) (br 199 (k 7 12 0x12690ade5394382a233d56c486864ad0f46d3f8194f2fd67292e681c7c94a3e55e7a669250b19989b53cc98f8bf26d4f350b14f4b929e6b29908ada56878a8c8667294d494a742fe529aa9e1a13b1b4c41929399a864cd4353c8434592136a7c86ab1f8284eca49893ac5a9f1f10e1cd7e2049f4d90355d2b47d0fc5a9e2353) (br 205 (k 6 10 0x15d0c4f90e8da7f032cc53cae53d0e4fd4c354abcd53f8196653c9aa0a8ea1c5ee9ec595ea71f087a1c9f47ea75b1629491235caed393e5f82c66a94c849fa1a92a364fc150f33) (br 211 (k 7 14 0xbda1e8da7f5311ba9dcc9ac0c81a7e6b206b9884a0b1f20b6fa9a741358d90664a1f5340e3e931535a63e9ca1e24a828bd8fd4d032ce7e40d9f9ba9c90935a99375cd538e88fdae0ab108294553e6a92a2284c7d37a989ad4ee75b09329d5990a4a3324f9ae95e4460c3d37889992447b2249d2c4a78289ac168333) (br 169 (k 8 19 0x13321e9c93982a82931675ef66c5c7c47e3a82a52acac458a524d9fc9ba064da9c8fa665f90d2663f962cd4148f8c99ea53bb065a548b539623f8cc23edfa9c932c52a68966bf3985a9a2b1275ae47e9e57256548e681916435053546aa8282de46aa0abca1a6124a8da3f5b26a6aa1ba11352f642a2a7284d94869aa3456b514752623e939e81a3212a5414257a8ea1a212bd4354a6a96a93948af1fc911e45faa49ec251221282c7d5b262a0a0b3310db3ca53a0bd334ad908d782a3b3526292a0a8edf447e3ba123a82dac92a7a94d656222d2b1275765c25893bfcfc4aa6d4e872662753d4865226735565622e6731aa9b21d4e9f) (k 7 12 0x81cf4819039e9fc81966232909bc46ea3052068758a4c5449ec750558dbc828b350d03206879ea9c2233d9f93eb9d6c9f89590c4f9ccb794f7ba189f599675fc9e9ab6f43d1b1933f81ca40e6599bee662d9f2bd3f53e0627e73135a7b2eb393150521426ae9fc0d0f1f)))))))))
(br 169
(br 67
(br 73 (k 8 17 0xd32c53d2669eaf66b21058ab55528561525314f57b291a214d199629e9cc5e92aa6a7b1b0f23696a57a064211b5e88b9ec84a2aaa5392e4d96a57a04d194b1494a36d50bbccd514f45e902c51524f57a4f4bd62d064294c943266a92a6217a3a90a5698aaaccd51909359e9b23655d27f2112156d450927f0343c9faa34394c345f84ecf57a27f294e5334f58a2f4a99286c9524eb24d75561a434d243cd76ac44122ad294af2d54115e5a9b2691dcb190858c85161b3214951b869521632147da3051575398a949294f636a793da5a1e3450343e3f1d) (k 7 14 0xb94948332c1ab1b40cf622c5b2b92140c57398d941a1e20e875b2ee4a45c9927340e7e40e9687a56a709b16ccb40e363986326c73959fc0e64db14a79a8c9294a2cd61a172d91fca7274c509d5c98a631aaac9cc62a6c1f58a5397aacb2e22a08c50a641b2cd53460b33))
(br 61
(k 8 18 0x9b62c8db6e81b5c336acc858aa085796ac5829054e921949633314b22db790a06484795049d4a4b11624ec166797046658b643e06319664a48d93b0599e0c2b23eb164211e7335d2a2f52143d255889d2a4b182d6c4d89616282b14d92e4d539a9c1931b4dd0f9a88faa29ec95453448da6ec506ba734d4f58a1f55d4f56a35d092a57b35909332fd310c555666a8c845564298a6a6bcf4d98685ecf41af3d5158a27ac52f56a4493568a93212de9fa1e9e97f0d9486bb1684c85590d7afafc4f921254bf15d3164a733353c5c53999a634b18990a524092e98cdd0f19287c7e224a424ac5a88bf324c59e8bd324d33444d8aebf94c6d0f21ea5c7e3a18aa8a6227c57999519bc849fa664ceb298c94325362f95e4e69f1b2371d0a94f49d6487e2ba3b1f82a4ccd)
(br 49
(br 73 (k 8 17 0x27b350568bad94f4c592862c7cd9a297735c29cb32b93e58b166a53cd7514999af355ec8499a6a98a36b29214c5359e9b30d10d4f4f23650f5897e15c9f1ae5553762cf42c58a688d15553d56cd454666b7a869fa1f0d90ca4344b36293a2757a4cd3f868bf2cdaa304bf354b3274c5348a7314bf25c99274b32b8bd0e64f13a6a9e45ea553f1104dc6d43a894e9b957595034e4bba9f1b52c9caaf379e827a37211748dac50f21f372fe525dd8f8fc74485b79b8b6c3a7e45933c7a3a8f8271965f8fc8fa666895c6092a4794e68a7ce61b8cb2fc572f846d1d6051160a7c3153ec92fd3632c8b63c9fa79af05) (k 7 13 0x95b5d0f4dc731626b86c962b339881d8c7335cff97061cff1b5dd8b53d4b659664de0c82996588b3324e62c4c53543c962b94d8952c6c658d4bbba9c354bd274c58889b4d642a0a52829622e4b13989092a39aeea7937114d56733))
(br 43
(br 73 (br 107 (k 5 13 0x15b2990a733d4d531414a2c74698b13657f3f52d0f22333) (k 8 19 0x2d481a3e99af4d3539a223699b04d1599554759621f335f8dc09790a7a4ab154e2b5b229d62484953656a21aa72244754e952b582688c92f8d16988b5dd1d2368ec34d16584a55a4b96a50a048ea2286a7e953457e734141cd3f4ce424cd454f5318684b242829559ecdc64ccd3927331889254150d2ae81cf54b4cd31a099324b3f4ce5220a9ea4a5ea1294ab4c98f92947e3a4851f40d574ceee2fd3917ec9474bf8b1826898a31446344c55f4332848b5991b4dd3322d974f)) (k 6 16 0x25c530792c48f162776cd664b0cc4dd1b25c0c2ce66add3c59ddc1e5664cd5ba7aee5b15941495b18d9a7a0c8b082b649d419051e516d71b24e8c110588b14d15991673))
(br 37
(br 79 (k 8 18 0xa089eb293746d3f59c8b43e52a8857ace45ca67a9314f9aa8259d511346194ccc09e93605031cc8b32d8a7f027b15263fa668917a2d4279173d94925a0b6424d360b69322c429cf16a70c12f4d52d5263f85caf50d355416c93a8e9e426aa0c6d375552b43d216296a6a89ac264a296cba6e87a4d8310f49ca4a78eac4538659633329ca8a6ea1b14d9909211626c98a659aa9bccc64cfe4a31e39b66b19a2a7a7f3314f999fc418af49e0ca79af5b8da3b05) (k 8 14 0x213413553526ea5a3f1d2366aa4a47e3ab10f25f92152c6cc14792fd1a35d096a89aa9a92c85055887f34c828f25f8ef0d15a9ca1e3f9a66ba2c8fb45032cc4fa70588d3219a91b5ea4a495aa282538d3214f4bf4d61a55d3940c2bc4e4dc6d4f43d1f8e88da3b0d23e8b23ed12ce0a21a9ac8453c749f97a68a3ebf0d75ea073d24268c1484a3e8eacc1f8f17e659a2819032cd364151d1624797f3f52d0f6b8b14153940ca097e58a0b3f52f1656e9f5f))
(br 31
(k 8 17 0x10520ad94f44d8f38b35c628e66be5c415826597aa09214950d07392a370532d8b331aea7a663ca7b291054753665916b11ae39882b65075b05b23b034d882b04bd3550665966a710f9a8b8c6d3709f92a8a314bf9a96a7323e819089ea6ec51ae4295a62aab334d53146cd98689aaaaa6ac45ecf487a7226f5535d392d67a272c52d468aaaad4f66b211554fcd743e429e9335fc36522fc9aa7a98a524fd4b8fd54aaa0c92a6256d354f5314a6aa555314a4f2cdb1a9f18a4a84faf4c59097ed718a26d7f0f18a98ce6224952157c8d93f92a7c8324286a4aad0811ccd599ab66ca8a2433356d4586a229ea3f551498da625664a88ce492b5e0a50ca7a86c529d371aa494cb6294ea59399bcf490a122fe8a9c8af5de36a7a1e9bca487c7e3a93)
(br 25 (br 79 (k 8 17 0x2ca931269511b4e51d49cf443d2546d27830c916527050cb90846e429322d0d9a8d79290f8889332e0b5b1114d92115d2064298c44909aa87a63410e6658c5578cba7c15273324a6a84966e87a729365c2f24b3326e7f4c52b8890d1971fd33b6b5e2bcd7c1846a0c8490c460ad90579366ba4c49a9b331ae7f36479908579ae933147f9eca42b50f9aa562f4792d64235525949334c4bec853582862a52938eac410ac52d4d92528eb04d5499054186c9cc39906930c199ddd362c6c6a7) (k 8 14 0x3254f26c1cc9b649a6af27a84a0a92ce4398cba788b57ab50f0d399b5c1a2aac866a4cd352429aae31b9e8b135e622369ba67219284868292ccca72ae98a6b3d3661a1356295aa4c8490a3e9ba373d494555334dd0f9090f5fa7b0d948c99a7215454b40c4f4952fd922bc9926ca1314a56bcccaac7d0f8888da86c529c81996a497f290bd64e42aba6ea5a628dcf481a1f1f8eddc2c5a65397e2fcd30676597f1b2af3717f3f43ce6106398a7b34d8908f24aa0a58cfc8f2fd0f1fd4b6ba9f5f)) (br 79 (br 88 (k 5 12 0x4dd0f2e52b9ab14bd35525127291254991b52c14545294994f1d) (br 148 (br 158 (k 5 7 0x3aace45a4c959fcbba9c32cd7499034acfe2f54e79) (k 6 19 0x10d0d1a6835d0fbb93684b15551d47d18a68996858694a5646494b0d56857c34d75e96a15ac52f4a79a89ba4ca78e85ec34b54d4f321)) (k 8 15 0x11d4c5114ac0e71b82817a792953f92c451b1966896a5ea6b212426aa1e98d04569425958144582689aa65c152733099b049ead4b32e4d5399052151d2a4ad0e6b5354b94da9c86a8a9e95d2f4a71175b237335453d9a9332f4cb60573a09514f63a43d254ad0d1664da571121e95a4a84d0449b0653a7b1d4a89eb06af5cd6532c3255e65c849093a9ac349bc449c96b254760ac505cb16429881aecd9e4a599a8a9fa1f2513d52e6653cac192c52161aa2a4a5296a5ec86224fc539433991f210c99ba7e9ea8a326670d12599a7a9fa8a9cc4414aacac733b6893c1922a0c6e0ad9))) (br 175 (k 7 15 0x26e87a9ccb59c21a5093e369fafc26e329aa952a481539665fd9b5fa6c90a8a9aa628eaae5a490d466e81a36a5a1f77121344e620a67c9a06495299fa978b11d415a61a665eec8f9fa1ea597e3fb5cc1ab74f) (k 8 17 0x2528d35482a4b392424a97e496822fd1ac90ee2556739ab50f0b199b5c4942d9a492a0a8d0d2a1a0c9498b1d5782555e8193ce6538831cd1e0764196c734b8be42498c151f4771634d43a785f43dae6dca18afc6ab48fa4a26694c3525a091ac926a98a5284a4b3902be7a94c8557a1a9e8fc74908ad8da3e94a1a8edfc6aa0a9aa626ca526ecbf9fb5c6bc3c4f8f133242b8c6e7a16a34c866a6aa620d246d37a0c864a0c56566634c85354c51b2429ba629acf4d98693513790a8a8dcf4d549421e8d1a64235d5543d7e9ec3652494928c534b24d7554aac7d0f262d58891b29d430ad46e428797f294dcabaa2a2a62604cb8da6f3d2525fa7a98c7e3b77))))))))))
(br 108 (k 7 14 0xa1a133d35484c94ac893518c53567b0d18a4dc7328d3f2cd2b40d43868a1b168b210bd90a4a988a35cd632cd039fa9e40e961ac7f29e5687c4494a7a6a81ccb38da6ea2c864b4127aa5a8aa18bdcdd4390a9246d73096b350d6328e7f05) (br 148 (k 7 15 0x494d5306526c659a8a9ca7e4fe064fd3995939a1cf439a06b3a1c929374ad43c19831987f1acf626e9fa075b50d26a3142147355558a6aa4a5ac938ea32b106064f5b6ad374fc9fa2c9ab071b4993f46ce6307270e7374fd2b5193f46d664f52b46d0f81866537629925cad703604a75268721) (k 8 19 0x3053a5cc74d50a4c75a260ad4a4a6b05206b98518ce7b0ce3e9aa7f66d6bd582cc667f12cae64d9b5cda340d4b5ac9bd0c93a429baa3ab28664da366d7350e6a88e85265ccb324d4353937206599472b50f2e296a1e5c4b1ed6b1468192bcb9fc8ca1ea7a9681ad664d7340e36a1a4c5997349a86a7c693548539464d5554a094aaac955953450ecaaa9a2b5c7450a8705c189ac85193550d5654d243114749ca42a1c16f2c512128e0a4942432749cd492aaab3a6b83233a35ccb9d344dd3f499430544446d2543446d272143d27b993751a227320b432370362d6c8496aaea629290957632908bd192b5d2503296cb206b2b163aac9394869a21a8cc255140c9ba8681c868232d498297b2335b53d4b18a53cae233d))))))))))
(k 0 0 0x0))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 112 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(111, true), (126, false), (117, false), (115, false), (127, false), (109, false), (131, true), (118, false), (97, false), (139, false), (137, false), (114, false), (113, false)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 110 = 1 := hmem (110, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 98 = 1 := hmem (98, 1) (by decide)
        simp [hcell]
      · have hcell : c 140 = 1 := hmem (140, 1) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 114 = 1 := hmem (114, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1.main
