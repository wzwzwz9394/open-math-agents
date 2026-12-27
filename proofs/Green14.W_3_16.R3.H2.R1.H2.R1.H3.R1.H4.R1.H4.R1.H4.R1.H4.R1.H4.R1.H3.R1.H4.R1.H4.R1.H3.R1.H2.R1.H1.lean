import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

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
    ClosedState 116 238 (0x100280000400000000000000000000000, 0x4500000000000000000000000000000) ∧
    ClosedState 116 238 (0x800280020000000000000000000000000, 0x104500900000000000000000000000000) ∧
    ClosedState 116 238 (0x4000280000000000000000000000000000, 0x904500904000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 101
(br 154
(br 132
(k 6 12 0x4551d0abbfccf2874f5193150d0e26d4f58c8c9893150e4650d3d25e3b2f4cca9906618b39994f9d9594cd7594c1c1fd461a34359d854c53d41e5e59a530f)
(br 92
(k 6 15 0x28c9f8fa0a83a5691a1e244852a682999bc4ba5e2a4754bd467d274485363e91a5987f4f92e2447d51b441ad3a41d7e598b358946c3)
(br 100
(k 6 13 0x33c9f2744e93e8709ea2cb7549765a90e5993e4f09d1dd6a47d16275a259a8c23e8b41cb52ed3a11629c8d6e59a96518d11c46f23e7d4f9ac22d335490e4f88fb453abf)
(br 148
(k 6 11 0x12141c4852252d21d4adaacb444f61e90a3eadd7487a0e90a3e3e9a250cfd41ee241d1f60ab74f25733)
(br 156
(k 7 15 0x2c4a0962134c5d08a24352743cb2911222c8b12fca33f927addb4488b22442b31cfe41eb697d645196e5a8d11654e4f8b4244feada5e21f9152d054bcb27d16a5b96624475518753452e4f864c110a26c9f488912a859084813e982292d699851b45333f83fa44551e90dad95997982390a3429634fcfa29cb325ca34086194e473f54b588a327d8218a3da2c6f30d2269)
(br 172
(k 7 15 0xc50d46d1c4c119416635a66aeeccfd4c47b458414acde2ec4b8bc9f304b1538b3234a325ca76189b29da26911f55ce24fe869789283883a5ed10d14ea7ea72d50a24eaba74d358cb3a3b154fec247d2741dfa45523434d1a68852d58259)
(br 44
(k 5 8 0x25aa31fa60d2ca5ac4bf23e93cbd05286838853065e82b2399)
(br 52 (k 7 13 0x7d181b1b4aa883545505156424edd45d4c398b02a897d41682712e298b0ac0a9e274c5a0a143289a3eb668a90a62d8490a969f93afd0b5a9b0f4cd2b8aa5e27b0f918fd4be4e868a8a8cb12fd274be3f491513f5334bd278f8b152e2a49e1a4360a23e65434908e2350fe538ea589f447499c7d4e4e9048fb155389) (br 28 (k 6 11 0xe27d12e2aa0451a5e912c46c50d23a650a798ada48b14586420ca9a7d2d712a91814851d1f4b5c4ee447d0fb186529cb553d33314b799) (br 36 (k 6 11 0x4885b2ecbc8ac1448ac4a310528cfa628ca1914e2f0fd0cb8945aea4ce7e47c651347d2a9a72120a909027104f9f4e2609411c55212e43a5e7d27a82db502105622960d50228a8c87136b14bd2349) (br 164 (k 5 10 0xb0982a6855304e27d1064fa9a4123f6d2e381116698713f503311162a9a691) (br 204 (k 5 10 0x314454ba429fa6096c2de9487a3f6327aa59412051f9797e7114e9d) (br 220 (k 5 8 0x5443e96ab0dc4b0d04fd20a90acea1a3e8696d2458b89) (br 228 (k 6 10 0x2c298c54b0a63210fb275550d0fa53a8269a671f14690c74a8862dc5414298138aea5c5a1b09fa50663a9) (k 7 15 0x2c7755756598890a97753f722a8a044e8e25b50ab09fb41085c0b22a0ac27eac447c7d3150a242269f6c27edc447527b6a865b63e2c422148718691f476aa29d5d09d1d516539c46a23e5d104a313e3f977211a705296a6a42b13e9274351f2431d32834e0e8799f214ac48c550d47d8b8907d4771215fbacc591625855f551408146a7209027d134c5b884104d813f563d9)))))))))))))))
(br 130
(br 149 (br 163 (k 4 11 0x314d2bc9325ca93614cd5712e59d0d2f) (br 127 (k 3 5 0x1394b50749d1d) (k 7 15 0x1311f51d131baa1ac6ada8e9a92848b2aeadc3cde2da56d25614e472182699bc96435152ee3c4c55d549754b6925cb424c5329499d5d4ad26339265022be9dce5290ba992e44e53d3314f98929b6a04722a52912e814ec9643d3b4bcdf7d27229e61954b52924ca2eea5d58958485164b92653a50cc5b191d6089f53da759))) (br 147 (k 6 9 0x16b53d755656155c4b69e3056aa0c4c275324bd3b459439998721152aca7217f6b4c8fa5a85d12d870d) (br 135 (k 5 12 0x30d164ecbd1529f2914e61a9f215c490a7b672d69ca9694a2b5d2424ec34c1) (br 127 (k 4 7 0x58677212a690cbd2947543) (br 137 (k 6 15 0x12f17d4f27c99a7a9ca5e9489d2c65b490c15256b99aa2a1a7ab085fccd4f9ca2a53e5a8ed7422e622f2aed457b50e72a0a525ae5b53143a88b9969319ca3b0d) (k 5 8 0x27cbf53d314b52f14f51e669695f2de5f2125f29))))))
(br 138
(br 132
(k 6 12 0x2635347d0d5744f5675654197a5a8eded2315397a929da7a2b663512669ea629d9fe8ea3e83b4c285316465eb7)
(br 84 (k 7 13 0x11f314a0c34a10715061a56af2484b1628d4ae26950e544bef693b121896361e9aa08b128c5d0e493c8cff4584dac44d15cc5699f4959892dd0731516267892a965a89fa69cc4ae91390a571d1365b83e8e67530e5f9fc3eac437b1516314bb2c4aa91) (br 100 (k 6 14 0x2643889a9e98a2655a2d0c26891a5a8e23a95a4117e2144923499908368e24695b331bc995ad5dac9542ce564ad55aea431d12b5255da88abd4d494ae4f3126628d0a3a93a69) (br 76 (k 7 13 0x1a69396e7fa431d2a3311a67d16e536a211a8b5449d2c3214352b93835554ad69d6416e93934356d4ad436b3a92b2c09334ed274863a3ea62565414ed31bf9414c6ea475311f65e5ee0f991074852b1a953aaa1a5ad27234ff21a9b2dcd35692734c9b6885696235b4cfb89) (br 52 (br 164 (k 5 10 0x9d3898a91345712c47ea7634d7b3f69a4cd3d5ed7549eb2a106d69a4e629f551) (br 196 (k 4 6 0xc51f4a0a664e9c462a44d1) (br 212 (k 4 9 0x2edd4fd1163e94e8ea827127ab1244d1) (k 7 15 0x34a7ed357117b3f69ab8a82a8e54a6a82912ba95c743f5423e90aa09233110a4e88fbf495c9cb73152213691275622674d1247150d643149da82fd4cd2745842a2d41deaea30d4129d3a314b7b19314cd4169aa3c91a6a8b445d4fd5094d4753121b41489a3b9)))) (k 5 10 0x2caba923a0a5a911b4918adac96a712847d0fda0a9ab88b52349111ab1286b259))))))
(br 98
(k 6 13 0x2c44c64630e7699a4e4a657212529dc1d411625ca5e53cad4ae264be0e53cc9524b990cb40c9918fe95ae2fd90a26add350f28e48d2743d86525214c52d4e54e26296c4c871ae830d)
(br 90
(k 7 14 0xc15d5434e4284b3a4b0abda571341c97a669da530910959da224e8fa1d2f2fe7e0a14ca528725f1395c74898490b24d8ca99584c18ed7447d2f4cd2744e3aa4d545897e4fd2bb0aeaab91d505895a48ec24a0d247a27f2343d1f4aca6505494f6e247d2bad84d96f419cc3417f294763ea0a5618329545394764647d2386a0efd)
(br 170
(k 7 15 0x1272d2cca7294c844a60e4bd298fa4e4a6272d05fd75674fe3e297214fe4e485674be264a4a93242a49d2f4ed3327b132ceaea7f1f1a89fc9d1f242aec4c8a2ce9fa5e7fc850a3ac749c8b5a86a4d1cb79692790a1e898a38965bc9d3b44e3aa6a830d13b8f80cb4745987275364286a820cb215060efd)
(br 178
(br 50 (br 134 (k 5 12 0x283874753d133212132d25aa1c4c90c3ca4c9cbcb5284a923d212425527f21f5b) (k 6 15 0x11f4ed234bd2741d1322767226b1d4d2125a9d92f2fe7e56eba90c7491a2690a3a87d3549121c59214b52f4250743ece576873d23ea794e9398683a82fd)) (br 42 (k 6 9 0x29cb90b29927a8e92347d3d4761b0925eada7a7ed3c94a429e92186b4427f3149e7a8e8a95254d869fa75) (br 34 (k 5 10 0x5ca633d4b50d3f4539a22095a2e67a1733da68b9868a7104ad8e9fa85) (k 8 15 0x21298cf454a7a56c744251d536eb0d3f448d279f98e44ea69095a2433150c539ac53ace7a44d2948484cf69a27a98c8c2e6472d4844f64690c3c90c7d27868a7104ad8e841164b97ea1447d2743e7e63aa6908ad4853da68a906b91a5a8fc24a786853cfd0d484ad8e9fa2b45ccf51d23a8fa4e96c34fd3a89490953344c8ab50d21b754844196890c369a3467a165212b63a7e84c52d84cf496c34fd474ea35))))
(br 186
(br 50 (k 6 11 0x424b91c5292ba94a131d3244268259d214263a8521290895a163b4d109a1ace475433d29a2b2bca15098ec34fd) (br 42 (k 6 14 0x2133d27a84dc4c90b99ea15894a56d27b5d5644c61248d2b41d294865b4d15d94a121f5594a4c92650942c74d0b2a42a3aafab2a988498723a68d16556b30e8f0d192fd) (br 34 (br 126 (k 0 0 0x0) (k 6 15 0x15a84a15212ce3592121e62a19664b94e5093b3d23b6d57490a62849295e559265098ed343883aa7c972649d6991d9396f2d2629c90aa6a3b0d)) (br 26 (br 126 (k 2 2 0x47507) (k 6 15 0x20e84d045c99284df5295c43a98652702325392172a94a824fd2198a133d5644b68294ab36d0d32de5b5d26243e124e9234865b4d132848aeca5093ac744b5314e4ea48d2b48539a6a3b0d)) (br 18 (k 6 12 0x2131d21294a3a7527a9cd7443e12908758ed344872634ece1fc3eb0a569729b34d273a96f2d10a48e9a8ec34fd) (k 8 15 0x68c4d414a507485092121f58519294cf4ad4250b1d0994263b6d26294a3a9cd749ca4694a624c64243e1242494a12758ed3490953487262675211dd0ea5932491614f4334c71b396e25e94c4c42686cb96f2349c8497294b0b1f474eb2d2bea9849b8a7213268a13594e50a27e9ec8d2b4e521a68a75e55930cd1265098ec3486a0efd282b8afa949415f529dab0a2e5294c5099e84e50996d0529566da4f4a9ae8a1c8d29484389420c9824ecf69a30cd156442c24c98e8855351d869fa15))))))
(k 6 11 0x84d05815c52910959a62b3cf49c992949399edb489a4687d3447e7e5353d44c99d5d2f95c7496a7e4b51d8fa1e212d32a4b791a4f0d12b28e3a83a1afd)))))))))
(br 131
(br 104
(br 138
(k 5 10 0x52e5a95a66a09fed355c599674dcb384ac259d4ba4cd4b48a5b669a96a42a08b29a992c5)
(br 166 (br 157 (k 0 0 0x0) (br 137 (k 2 2 0x314a5) (k 5 15 0x5859553d8132589565294e66a3252d62c85094ad41))) (br 170 (k 5 9 0x4a53b1594be3e85a5a9b8c90e4494e6425665335) (br 98 (k 5 7 0x47cb2ce448adb294853b072948b234921ac99335) (br 174 (k 5 9 0x255714a53b5044a4922fe72b08ab30c9f2ccb52e929276acc7cc35198335) (br 178 (k 5 8 0x12948490a7f1f2da34d434fc9ccd63e4a52f899474bd354a6432d) (k 6 15 0x4ad214a4b0a7694a5485a76a52b20ba429a4392fac95b424adb892c25cce529566425654f4bd2987a5622c9727c632fcb334c9da8e3f35)))))))
(br 108 (k 7 15 0x314b79ba862db4f9f955215399994997c85410a3d756d90a92a0cad13282af95f7fa5e266a1a3ea5d1d2f9094126499973218595f5052f89a569dcb40e2c590d344ad5351d2f899655f4a7aca999874d90cf429c9b2b4af548bb30ebe29c771349b2b56e25ab75985292a5d15faeacf911877b34b4f62898a3e99aa695ab48facda715) (br 97 (k 4 7 0x418d72128e43a56a142415e7fb14832664329) (br 98 (k 6 12 0x4e92eb2a9f411665fa9f3329e2eef6598ba7d15e4d92144c9a9631f4556b3e889abb292a5875e56b45915a093f47c54d674b9174f4e4b399b4ca7) (br 83 (k 0 0 0x0) (br 96 (k 4 9 0x9e9fa829358fa5689acd0f256a1) (br 95 (k 4 8 0x23e22a756527c8fa270922a47dfa9913b33) (br 105 (k 7 15 0xfa99aca4154d3f533214ac9ac7c415323fd1f518ff57caf47d714b84690297244a32b95626b1f10a459bd3f588ab8da692ad3ab31324ce3e84a269589923f0905d7fa7e8fccc84932b1275669511f64c8b59a6c4ce2a5251342e5a95a7e255153f63ead2aa3a9214cd094a52b9e8a3cc51f4ae2aa1) (k 6 14 0x89abc4a8993f56a42909518909ad0b5790b3f4b7179353f53d1c8af264a32185acd53d3f49a2d48fadea32b91f42d2143d76b31155796654946ad)))))))))
(br 126
(br 105
(k 6 11 0x29e6f2648b1fc4ca8299cdc266c590a1a13237a9e61dfd934ce2b2b1464f8672557f28c7b5e51645579276b92b48eacd3223a91e9c5350e671f166ada9e3249953e3f0b)
(br 109
(br 145 (br 80 (k 3 5 0x8ed958529495) (k 6 15 0x1160a6a1a568725c51a2d5e2bc972f92b53cde194772ff2b3f89d2a48b9fa9c1bd3f1fd4e830692c5794a49953906950458f646946af1164b97d3f1fd4e9b)) (k 6 11 0x2f2b4c352928e9dc551d14f1428b506520c6bf2ce428ec2c4a6168ea2b331152b586a7a72a0cbc50897afd434cca78ea9e28699d3d3729e23a62bf20c9b286424b61b03))
(br 103
(br 92 (k 4 7 0x47c4b95e5fa655d0a9909625fa9cc3) (br 83 (k 6 12 0x14b139b08ee28c47a7ae68fc8c53eceb9936278ee8fd0ca18b9a3a4558e473f27e242549624c94cc129e3f32ea391cdca1ac6418b14854b0fe4626e8b51c2c5492150d2db0ae627e9ac8d2da797f03) (br 70 (k 0 0 0x0) (br 77 (k 5 10 0x25e4bd5b29af2aea2d411ec610c9458a54c8debf) (k 6 15 0x53e5e94a1a2e753064d4d0345a7f214351d4dd5b93858a2ca5264b58585193e58a2cb5146998fafc2d48b2657e95)))))
(br 83 (k 0 0 0x0) (br 97 (k 3 5 0x4bd271426b40cb9) (br 98 (k 6 11 0x20d2317ec909e274ad2957e5b97625c91a2d8f4f1214ad1548d1664d7541152299165692e5b96733) (br 96 (k 3 3 0x15ab315ac7) (br 99 (k 6 9 0x21cb11166b2a618ec681afc4547550a0c20c774c8995fa543596a22c995fa6c254b1458872ecb14c952ad11f5350b12b232c532b9) (k 7 15 0xa34863e9fa4e775848fa9690cac0c33353c308d28b4e95e5988b1c53e1d552529552151529532bf11d4550b358b228e3e1c441134bb59a6c21cbf47cb345a6650cb34cab448532a8a9aaea6617e59cce6ab9)))))))))
(br 96
(br 83 (k 6 13 0x10542494c3c9ac7d2d23a2733d4752d919052554b0b0731ed0e4594682932a923a27aacc7612a4a52aaa9a9c843a95552547196891a9b094e52910a4ed653d28c50e128fac2959ab44b7) (br 80 (k 5 10 0x8eaca75256253099ea544f9865196e59ad4a52264f63b55089dd4eaaa94b4d0abc4d0b6399f05) (k 7 15 0x1f4a32644f50a475099aa0ad330c429764c946c909f42aaa1c54a1295654697c7d2342d099a8592d459c245aca4998e85aa52a4a129d28e7ad109f84932525292c30923a9908295b2566950a55d5a1655929ca7a2ea4a94b2db8ab2b288b25a98a5565ae975594a5a68ba90a52c24a98e8a91260aad)))
(br 91
(br 105 (k 5 9 0x194470fe578be4fab48994f5bd3f3fe86770b989a54456124ca8455d43275fe3788b93a26b3) (br 99 (k 6 9 0x5092a5c98b2349ca1a1a5c9422857662a6c4d9ac3586b2ad5a4a8b94d89f1fc9ea1b0958d421bd8b13) (br 100 (k 6 12 0x4ca6c90a071306b4d95340e26a1ab44d88b4ce26c501f0de262671549d294750940c81c4e5e26c992547babafc214732052e1dc852554626516b3) (br 98 (k 5 8 0x44c5fd048997f3324643e5eb0a9a8b26e99a067fa265fa0aa7) (br 108 (br 89 (k 4 8 0x8114d6b574428ee6f12f3313e4c946a721e8b) (k 7 15 0x28c6b14689a661fd13819fe87d0c91a5b390d651d3428e4689a1e4f96421e9d28d0a4f916411223d89d24499979219c91d4d50b4b50d4569abf051d0e4681a1e20b0f899131ff572622c8d72f5357e9b1134c62a8e8712a67a2fca72393da189986ab4879132fcde99891a07212470d4150f20b134b54eb9)) (br 135 (k 3 6 0x95123a7a269b2b4b3) (k 7 15 0x28491a2677099ae49922e269508b1de26ad13244d0d484899bc995c9429b146095a1aaf4f2df3713c279173f17ca1a72d78539f9fe4659c9f9fe061fe26a7242869334dd4f14298cbd3914f578991340e16bf226b3)))))))
(br 86
(br 156
(br 130 (k 5 10 0xa7a82d32a24ada65f94f1326669c2c99897a2d794cca71cb1469b0c999fe95b6d0f) (br 158 (k 4 7 0xb9364588a2408ca6cdd4639b2538b36898765) (br 153 (k 0 0 0x0) (br 98 (k 4 8 0x14d5041c4b15958e595a2a0cb4a0a1ad9) (br 178 (k 3 4 0x44d2314e6898f1f) (k 6 15 0xb94355d21b4d50496a12a69b2aca14938810911fc811c509d2d04a0e15a110d4ca83951166d9866ce265aaca9aa5))))))
(br 161
(br 130 (k 4 11 0xa4cb5334ad3f474ff34cc33150f) (br 98 (k 3 6 0x25e43a1ad9324a9) (br 82 (br 134 (k 3 5 0xb95a55952509) (k 6 15 0x18e991a23ea66c95840af4cd453b68986638c71f5336490b5c97d5c56d1d6eb2d1724c8ba1d6ea184c90a4998ed046c8c9564998ed3491aeb490d14ee5b09)) (k 7 14 0x84a3a86a6c4358e6d9b251a1c289629712ed130c6da9c61a8430c993265aa4a9a0db54932a730e3a3467b651274bd2b4267a44d374ae9a99a622069f95ea7425338e85cb44a74cd0996a144b4994cd7248ab25c53d84a62a48994261a264db3263a95))))
(br 171
(k 6 13 0x2951531498a668793643e565997f8722a968f484a164acbf44e3a4ae1b7126e99a167fa1f5b0bf8ea7a62c0c9b8d153e5624e4db1cdb28e264257f2f)
(br 176
(k 6 11 0x179969678565489a3b652570d4f434b4795a667f92b5ee46a8c5496992c508ad455f49cd624f15295053e854c763e45549325034158b2f)
(br 181
(k 6 13 0x9bc753f4ed314cd230a191acb3d3144de470d2665ed5191c550f2ce98aa62bf1f1f4c549e5a4c63a4c5672867a2e60b2f)
(br 186
(br 151 (k 6 13 0x109324b3d05594c4a09a261a133d11543d133eabeb394298d3468a1261952afa4f1d13693cb48a9a261b1505) (br 81 (k 3 5 0x2152d29491c550f) (k 7 15 0x29e7fc8c7fcad0f2469592b4fd3748d138e9413fd0f2f6cbc8e2a2fcb144e5a1ac8706b8a94a7d2143fab64298a529c465018a8a1e81cac69a1687cfd374c489cb4b8a07230b8a3cacff42d0f5053f4dd312272d48c577f23a95a2a87a466717e898db44d3d8190d314a1b89567b)))
(br 191 (k 6 13 0x4752d23a96d9495a1e91a1aa5059d1e569ea829ba767fa1e25689b4e471522698a5ac5131505278aafa456ca0fab394315a688f956d1424c349e3a59d1f9692340cc362a0b2f) (br 151 (br 130 (k 2 2 0x524b9) (br 98 (k 2 3 0xc945565) (br 147 (k 0 0 0x0) (k 6 15 0x21264d440fec9a8d65316351d5f5652348a942213156156528531a8d342ca209731f47515a8cb48a90ab2cf489a0684a1e96a3e3263b5f0c93662aa9)))) (k 6 12 0x27621e6eaf17c99d7d4f22abf3fd0f25ab290d5292343d518a98a6725a4b6ca4b54a44d0d43ca18a98a7b14a09b69aa32343e2a44d4f96a62a3)))))))))
(br 151
(br 98 (k 0 0 0x0) (br 66 (k 5 8 0x2a52724e82ae44f5b6829b24d5273657ea317e4555e50c8d625274548fa4e87cd546d1) (br 76 (k 7 11 0x29495172528ca9b0a54daa293afc9189f96b5157d275f84db3cbb28cbf30d431d0d12fe3aaad3433ea2af95f3f85954931254599383f9375157c1657e3ea27276892b2352157d2730d431509b2e58f05) (br 80 (k 2 2 0x26cdb) (k 7 15 0xc887e94a2c81d04b54244eb0c2a69ea0a12c92a29691a9392da18ca296ca4a56aaaa9a50d67554c39e8648e35149e2a242b0b12a4ab29cc7d0f49cc39ab449389cc7d2149d0f424c39a91f44d2149eca44d0faaa9a548959ea0ab9)))))
(br 81
(br 166 (br 138 (k 0 0 0x0) (k 6 15 0x85a9c7725b4f24696ae43aaaaa125a9b2cc59ced37362bec0c689931323aff43c3a8ca619239695b9aa1b39)) (br 171 (k 6 13 0x5f99e699a59d26e93a1f5b40d7930c26d3749d0343da233cc334d4223b2340d0f5382497ba88eab3abc6f43ca1324d389889abcff43d6743) (br 176 (br 138 (k 0 0 0x0) (k 7 15 0x1232cabe8a7ab71f49d0314129e3f0b48e6a28e84a831f40d134852786a0b931655f65a9ea0bad167b2a0b7930c969fe8fa128e90309ec3c7d9e618b54f51d2aa5289d3512db296aae941aaa3a27253c7e6b932eaaa8baec5638ede4c36888f95e85c85031635f5518fcb53d4157228296a3a485594e66b1f206af3fd6743)) (br 181 (k 7 14 0x6d91348d2743da2834dd1f0d341a849e9864dd1f6d8b54d5a2a714e50992689a61389ac7d373fdb69b0d15cd798f95e7faccaa85fcb575614b5556faae8bf26ecaac8b32fcc39a86d9d4c35667a49d0f44e0b39) (br 186 (k 7 14 0x12948d2715b48e3e61cd55526b0d24e89c1461cf48493247db6649b2618ff47d0329e85a6e7fa3edb246c343c42d5e21a5acf538d95cd3d43d6609594a8252acebecb432ab25ac34b1b631d0b2cb55d4e63eb3a6e87987356890533cc334d4343) (k 8 15 0x69a1335435051724a942538b93291329ca1a788fa6e7fa06db364c933d364d527475a389054cd475255052d4c3206cf5388fa5b35688b5509c44b6825aa12167411bd092d4849b287a9c19294d955596a7a47e6ad1d885565ad15e4969b2a72d452d0fb2af2acad309cb89ac7d3744cff43ec6850a7cb555428b2cb52a2ab2d4854a5a84ab463a82a64bea8eaca4e98a422b6b3a940eab94c4ca1954a40cb1b6d955596836da31f1a29b21e81a9c49caf43da2b319990afc5f9d487a4e9189cc39a8b530c759e9273fd0f44e0b39))))))
(k 7 15 0x116b3e154d4a417e619a3033291359edb652da328faa523f5524e90a5a2cc8b2bcbf30cd1634c72454a2ab415658542aeb0d2d44595e5992e2bd4e5d895a4eb31fc96a9db23fd0f54527618bf1dc7d20c2b9769b216b9638b326da705)))))))))
  · exact (br 134
(br 136
(k 6 14 0x5caf29fab29c9412d5395653f2b35158cac2c52b4e4b952e7b2d4852517e60d7358e7ebb2825b57795a729a8bb29c61ac65a5a8b95264b470de6f93226b6b505622b4bf708a334d9a26ca94d56b1f)
(br 130 (k 7 14 0x56c49af651966b1d1c37e8f4b27a5d98b3b16a5053d61cc32d56251c9f539392b4a39fd8b1b0c59dc3c3168e9dcc42d4b94dd3b5d8bb2d2df16661c3d8b250bf29c7f16a931529aac4bb9e8499029ac3d8f1bd8a54d732cd8f2fd5fa3cac2c4bb262b1b168f21) (br 154 (k 7 12 0x14b2a4e1334b88df95a1e49a628ccf49c843b7e5659cc34f4cd87b145193b599a71f0df424c31ac4fa9d7a51d2b4e90f24479464a96292b43d6b151465348749884af566bb1475ced69c8a3c3c6f2fc87dbd3f61862d653d52e82525395a89eadeb5a970f5c5392ed2d45612b1) (br 160 (k 7 13 0x43a429e9393c8d254b144b52b515155696d42945455fa1e5891a4bcac3390eaa92e58a4ad1547d6ab109b589524289b2dcb15aa6458890a5626ac4b94e92b4ed3d4dd1b4c525568599e5895a4692e58ae10a92dc7f27458b168e485374c6de2972bad890d7ce134e7a5d85147fa3a369dcc5372a6a5c852d34e2a136a3314b3256a5b4e3ebd) (br 166 (k 6 13 0x2bab5a4a9f05bcf4c58d97698ab695a2b0f13adf976bf4fc5887f49ae2ad921496e6495462c5835997356d864c6c747) (br 169 (k 5 10 0x2c4c52fe4fab71512b46c9d18b157086294e4eb7cb55e56b5e921455374ad6347) (br 172 (br 157 (k 5 8 0x8f885456f29957422aad2149eb2a955895f4e5374b4b75ec2458a2a1bd8ac3) (k 6 15 0x15b5c545314316e234a8aadb0c5498a378f661926315392e4a9ca8d2655024559546973dfaf24cb7d5d)) (k 7 14 0xc50c56f986bcd1d6b0c54096e3f461b14b716a3ca925cac68e47cbb204a8d1d33712e2ad93a2f56b1763e0bfb8b0cb8dacdf5768e5c5335f16e5ac5b97b0930d6220ca35ccc313261972a4ac68f6522a5898a47d254c6d64096e22b312433d4dd5b4ecaecaca4c6c58d936f94e4f53fb5c7d25a391f12b90a628da3f47af90ee1))))))))
(br 144
(br 153
(br 140 (k 3 6 0x1390d5aa93e5da7335) (br 151 (k 5 11 0xa14954f18abc97292a92911523157b550c5c4d8ca4a4ac932e9a952bb26b39) (br 74 (k 6 12 0xbb4ac494c5335c21e4c92e57a162fd13ed52156b4960a2a533471592a6aa9ea96a78bd416a6384bd5868f351c24393282c4459b3a4d4d3aa955b68489925dd3c7f4fd8b29) (k 8 15 0x54d6b173415345c9769cc45294d44f4c52e6829a8494a14d6aa95a7d6f82e1c2a4a19ea4a2ed7233515448588bb5394254cfc338a92867e6f1162ee7f6f37d1f629252e42a48b9f9be8fb144f711669f88b3d91f37d054985f4fcdf19cc94acbfa9845dc52b2ef7e1bf6f22cbf47f6647cbf2c6339773fb58c5b3f3f17adf53db32fe8e53159535414a5fa497124c5252e5c247da6494b95666a690ee27987276a620d162ec62aa4bd15319e8e41a568b9f8a3b0e9320c4a52641cfd3e4b5be18a5cd04aaab2d9cd63e1176b54d7e7f))))
(br 148
(k 8 15 0x4d57a29274cd3f7522a6f2a49121f4e33d17a7ea7a29c7d53c996a8fd34d9a1365b9a6bd214d51a6cdaaa84a38df57ea68f92b12ba9a7e3dce93f1525e91f51ca608d8ca3a569fd4c5b67a8a99a96c4ee24aca7a7e95c3c26d625999cbba285ba2c69a9ca9a26df3f8a7b22aad8cd329f5397b145494218a37d8c4fec6535cc3793f53a783ed3cc22751f24c89152c505b98c1bb1aa74f458b1d1d3754c3daa74f5393295)
(br 143
(k 7 15 0xae9bf47445414bcc19275f2233f24a8a9fa26ca93f5462a46728ca7698a934d5f51d1159d2c34ca3a3935506beb7a7f1b13f13e9310673c1845a827fa235f52ccb8ffd9d1d3f59dac9c85ae7aa2a7296d3ca72657927aa29329cd768e5aeb22648b5ad4f97853b54b93362363)
(br 138
(k 7 14 0x2549d4f450ada0a47919489664a19e941a492f3f632b109d599764f51950562d512b2eeb2b488d2545ba2d7944a32244bb54b146aa6243cff6295227a4ec94df2652ac9152698f2ccaf229cbb98a924e93d52479324994a8a5cf4b7262fd34d42257792a46fb258abd)
(br 158
(br 98 (k 5 10 0x1414d47928e4a87ab94e5192a45994d50552c914bb89926a895a36a5db4b9a0a9a9ac3c59ac6bb) (br 93 (k 3 5 0x9fe0db34ac53a8363) (k 6 15 0x42a8a7d195192849535461b34c1942b79252568e9d12a4653a6b1be356824953a7f26a66a4a89141589aa92a4c24d3e9c89aaf61ea7)))
(br 93 (k 5 9 0x934bd630f24bd3a2f54d25e9da58b5a4d7b28cb3968832ce7e264a7506c747) (br 98 (br 183 (k 5 9 0x8b1dcb326a97a82117711fc954be8e912829aa3697a970f0b39a9fa2ce4ac9) (br 188 (k 6 13 0x4bc9caa64965e9143c7ea4a969634fd2d09ca9b8845ac49d25ca71dcb914e89af4aeaa4fe2a65e3868b47) (br 193 (k 4 8 0x5e903414152f17a4095243d2ad98fe2de5f47) (br 198 (k 5 8 0x19712a931fc87a9c69a8a4e8a74a9392b27922516325555e84ec3cc92455347) (k 7 15 0x11346c5993a4d94230d4158972931425c97a7f27287a9c8dac6b995d95963a7a262cafd574cd536c22e4c92bb6144f6a514fd4b7522274d27464af4cd4b72229ea0d64bd2a4c9aa85ea9a96b7c97d3e6229ab3274a129e4b4721ea69fe9792b44c97d85a92c3912b3554968f97))))) (k 5 9 0x186cd2a4a493254b54255498793ebd1397e91a6996e37cbd4a87eaf2bd335723354d4b692b1))))))))
(br 94
(br 143
(br 154 (k 5 11 0xd9a8e4157dc3514b5acf932ceaca7b2b25a7eccc4c4b99da36a313ad3) (br 159 (k 5 10 0x60c3797e4f9074728eb334d33252a2a133b28b41) (br 149 (k 5 9 0x9d264df1bea0a0ca2a969c94196a2a7eacca0b4d33) (br 179 (k 5 8 0xa0cf4a3a8262cb4b0b12a0c5497cc49ca8efd10916b7ec56765acb5a3915a092d4c65f49) (br 184 (k 5 10 0x4cd3b4252922a9ca5226cf497a669da72526127eab44cd2f8aa7294a84b91294a90ec5) (k 7 15 0x10f3f93a58a8c871ec8308751906a0aec589363195b64c33519a699a2c5ac3326d060ff5f1c4fd2a43351a669f2bea395d9da96576d699acca29fa8aa36b5a678f12951d2fb18a658c7ed6d4b5187f25c9b07f31b16198f68b6996b5054b59a678525e0c5ae98c6294e43b1b264f4a3cb48acbc50ca5463f54959899425a77b))))))
(br 138 (br 154 (k 6 9 0x1672cc598792a5093e8e33d256564a91c67b6114e1e57670952649532cce3310df959768793337d92c5) (br 164 (k 6 13 0xa929cb526cb734caa8b734cd628aa934d093266259ab53d0d356964a2a7a26e565ed6e5c451ca5fa69a8418f12bd96656459ca5fa4d90969a543fd6b14798e25523fda67d) (br 149 (k 5 11 0xb4b12bc8f24ca537d2764b1c24ed054bd33629a7592aa568df4bd8a98a7b4716ac9) (br 179 (k 5 12 0x15daaaf262cbd4d504a092fa9a96a3a1f3d2ab3b0d3316a65dcc49da631b3123e98b2d) (br 184 (k 5 11 0x8da5a2c8992a4fa3255a5652950d559115362a5a56de45095962a5b61054ab264d765e8da5b3d) (br 189 (k 5 10 0x2c32f4b42ab5d62826589aad74b568d914252b29) (k 7 15 0x131254c5324b0b465993f9719294bf4b0e24244c92b2a11f6aa46ca7ca52a25f555353b425414dd1b56853aa4a3992e10c9c4b1456992d313e3abf6620ad97d65414c67a12a98a453d27ec353097a6f55a99594a95ab086258a7ed4e638f12959559cbb124c5fa262add1cff51499d053d44d370b756931489932f46c34cfd98af2508fa2dcc962ca6a785))))))) (k 8 13 0x1669a9f531276a9a84619462ab3d212952e4a15895559ca1a383ecf58b2aaa14c6524f5094a58b1fa84a8450ae53a1a6999fc4a5054b5169992e53b7cff62c6c629554243e9673d0b7a4a7ea11869ab165213f9dac72998858d8d4928d3530e5e31461a6aa71fcbb1075b95c3c95aa6a695327b0958931a38a11554a93d508afcad5357662a7949294244f65284a84b94e92b2665153daeca45ca572d28e9996daecc567272a58baca68a82d4d8b13)))
(br 89
(br 159
(k 7 13 0xc947c34e3e5d93b25176998a71bcb727d2a17695a587fa3e9d0cebb3c86f2dc9f29d6224a46a6abb2148b43b549a9299684aeea9525699cf42da574b929294961e15ab14f632c5276246524a64a14245d8c588d66293b3b4d63efd24a7e92957e7a1fb254ad1fa5888a1eceb5)
(br 169
(br 127 (k 4 9 0x46498a7a9ba6a9ca23474ed2b) (k 7 15 0xb129c2c6668993344e9e53cb155e8e20b3351d134994e9f272998ce19e8e538a34f9bc4aca74fdfc45513464df6f57c9a84ed1d150a72744782a6aa6cce4a9d89aa9a9dc565620a51c96524e5374ac6293a5aca6268485ac5622df))
(br 154
(br 165 (k 4 8 0xb96fade87c95114b44ee1f15) (br 153 (k 5 7 0x28eb3b7c37dbc82a7a6193e9dd3cb58bbe5e771f) (br 181 (k 4 6 0x27e2a92d1d3b2a2969939d92da7a8f1f) (br 185 (k 4 7 0x14714f65e2aa8a5237d2b4968f3b) (k 6 15 0x4f90f6721e4fd5d371bf5f30c57d97d99869bf0cd311f6fa1247e4a53d5f5dd9751c871be84ac505567265dd67e99861fe27ace43aeca8a725ecb187b271fd1ced8b)))))
(br 174
(br 149 (k 5 15 0x355111fea0a22a398669b8699cf5675644ad2c4a5118f93e7fa1cafa2a3161f0521ea393f13) (k 4 8 0x4e94e5db548cbf5151525cc14b5))
(br 179 (k 6 10 0x1fa9f5fd6f57cdf3fc4ed41439be5893f1f43c49a66afa8e2ba3e7f899c7d57438999be8d57ce13f53f2b) (br 184 (k 6 11 0x368fad54148a9625dab48a94efd2d4c3a66a09152552544d116f8fd416be29cfd3853e445fe57d5953541445054961f2b) (br 189 (k 6 11 0x47d3743c9ca6e8ca4b3b5cc92aaea3a0aa2a5a9bdac94a231325a9bd2c23e6f5a94e61b0e4a5113f5be37cff43e4b2b) (br 194 (k 6 13 0x51d0f2528ccdcb1c7c27e0a9490e8fccc8790f82d2c4a5053fd4d61d77b1a6e5069627e8e4154b4b4fdafaaf2b) (br 199 (k 5 10 0x455452d494c14b5c94fd14594a9a9ca2251e2a44e4a7e93351e0b2b) (br 204 (k 6 11 0xfd8fa2a929058790552f0e5320a4c53d8aa4a6920a929fac11be92b0e99a54928ad829fa2747d2b4fd8a84992e5390f1f3fc459bc5d84e9f6a86aaa5253f56b49) (k 8 15 0x3548d274ad2d511414fd4544a61e6aa0a7ea5adba4a8116a6fa4a99a54274bb928b92b60a47d197e854a547d0d358ab4fd8a84992e5390f1f14e3b96eff1524592e6f0a71f53a4ba7daa4a4a923efd5ad249e9aa88a0a969fa9291543d112af25369454b4fd4943fd4d444c9c38d260a8a6d229154452541492a04b261d254cd2a4149d4b48fa32fd15a4e9fb1512951e3e7f8974fabed52d693ad1194a5254e6762b2a0c7d2da5aae8794f8985bcee67a3)))))))))))
(br 84
(br 159
(k 6 11 0x12947c4ccb59e91a4f4a1aea9ad51429d0f2ad0c394a6a254b18da3e254b18cb142e5319a93147e521629f1625fa44ad55632fd)
(br 164
(k 6 12 0x29a4167ab516294a744e94e5dab44f54d1f56a255194e95a2b49d64c549789d4654d2b6aa4552922a84a5eadbca62508b107e3e47d7959e7ad527a988d53262a2553d948d54d5338fa32fd)
(br 169
(k 6 14 0x262b6a7ab093f1546d110df2fc9f57e36a5a2297d5519252a893d4d55127b29267318d8a284ba4ec6a5850a4f0e3fcbca763c64afcbfa7e2a172a1556232b)
(br 174
(k 6 8 0x4446a993152964aa268ab14355425c90f3fd8b050bf57e368fbf49491f5567a356625c89530d4b4bd0562a3335)
(br 179
(k 5 11 0x8da66a3a27053f51116a99c540e2b09133334cc39e91f989724558b35)
(br 184 (k 5 10 0xaacf63687a8b052b230cb597a76a3c545167aaaca48a9ab110619a67d2267a5ca324658b35) (br 189 (k 5 8 0x11541461ca4df4441f4d39e9728c8c318cd362a3f35) (br 194 (k 6 13 0x64c87b0cd35cc4fa3f6b23f3352c64902589316a9319a89ea829ac3c9ac6d474a53382905889954cd875e62a47dfb2b) (br 199 (k 5 7 0x315554653126a46e0a8889ae1d335e62a47dfb2b) (br 149 (br 126 (k 4 11 0x4f5374c5574d55f4a5474cc4fc551f) (br 138 (k 4 7 0x226b515b51e5e5fb0cac9937923f33) (k 6 15 0x6ad7e8297a8eaca76708adb030f55cd52d6533d2634d0c594d1435663350a0ab29ac3d459e9358d8a0c3d1b949575168e99c149aa0b11))) (k 5 9 0x21ea394b4beaa7726262a3241922d1a1e8b1fa829aa9f)))))))))))
(br 149
(br 79
(k 7 15 0xa6a52a0a3efd23e8a97258b84aa9be8fcd413a8ac1495569922cf332853147d724947d5d87d1bc8b5894e93105258f62fc7bc1882ab49e95a5c942b14990c2b68237a4a458bb2449d252991bc8b504dfb183f9bf2917f15a998c47c934555a4cca14c48947d722757e5044a5fa70a6b3358a0c09d70ccd2926e0a968a7668b16aa2b13)
(br 64 (k 6 15 0xbb0248b2c5ae95aa72a6b1929515114148d3f58749a26b54cc9937c5a942b3849ad49b29ca162c94315332231f568fd1c48d0dec55a90544cbf5388fab444b1482a849ad25628b) (br 59 (k 5 9 0x266ad2649d26c49a9c44c64a4d6a192b5609322ecd50f2c55393111d5a24a87b15312657295) (br 54 (k 6 10 0x315310b5589ab491e482a2299162b915a4c96ac92664c9bf591153155a5f913222c347c62a3f4127e8fccc995888d23ec55a85fd4c7b24d4e8b) (br 49 (k 5 10 0x284b92fc9b1bcad2c45da528a962992a689b7c47d5a6197e18a8fd0495226df30d628b) (br 44 (k 7 11 0x8fab449982a72fc1be5eb399a8997eb522a1bc5d1373562a9221c2e9f47f9e47556ac45894e47e663145ac5492ca51f0c95fa7e8fccce651d33898bb2e4b14195d4cd2569853d745694e8aa532520a58a5264932b54cd2695) (br 39 (k 6 12 0x23ead264bf1425691262a92b105d62a22b50614155349a22a710f5392f3518a9a9fa2ecb9222b52b4d532499ae853b164a3251f4fe664edbe95) (br 34 (k 6 12 0x58a4424d4e4c9624e9d4315626720c3151f4ce721fd124cab417660912a72b6ba4c8b92b64a2fd1f998c53f4ad20d136f8934d5112c48d2e4c92656a95) (k 8 15 0xb52fcad264499866a89b34ce158d245a97e14ec522563350d2448f2304bf2ecad2e4c9ae856d75321fe5fd4d6325e265fe878b9264c93794e2670e9317f135a8b54545a97656d5469a85671135a9725d94ec59284d53b8aa4a88d4d6320d136f9354447e87b9aafc88cfd1f99a545691243c835086f628c12d4c319a5aac4d5a486922499ae8b119c839a91114e5095a5c9935d0adaea645c94e56c941bc43a6e4699ca749a26b52a6b190689b7c889355f9119f9352663f334a8c4265622a60d8f675538ff57549568a71675fa3f3314e5d93f12e668f9cd1334d2a3b)))))))))
(br 154 (br 69 (k 6 14 0x304b128c277b7998c64a6a669b3651a445897e5a99c378c63d9461beb128cea2c4bf28ccf471628310651c3c4699a5b9aa2127d225629f) (br 64 (k 6 11 0x354b1414cd4f5314645cc5b9628cccca35d86690651dc53e252a4c951147e8e14646ad52d35592129498662999b7318c8328e1e95) (br 59 (k 6 11 0x19ab72e435576538c95b9331cc44a4ca35a83eaed315c88da4c46d6a4e94f331224a5935318cd362a54c3) (br 54 (k 6 12 0x1fcb52dc5a94e699464f0e629946698ec6990651dec8c89ed554799b4669cfc6998ca391164d4c2e4fa24cde849be53a7cc3) (br 49 (k 5 9 0x13746cb722a27d9a456968da8c8313e27cb7a3a735334cc3) (br 79 (k 6 15 0x47d575ad4b192214cd4f519589825c8b9415273327fa32323e972432ce466aa37ca749dcc589825fa0c58a2a538c129cb949d4c7ea2a1bd9aa3) (k 7 13 0x1467f2dc64ace398a649906699464f05f8ff33b39a6518ec245a6c990651dec94a8e4989313b4a56a6ab249dd5494d1e664199b43f4629da73f19a2d4b113a5fca50944446c54d5649293251528d2217f294168f53))))))) (k 6 10 0x47c2c6528ca3efd23e56a4b2d0bb29cad498462c48623f6354cc641b5446e8eaa9a746cff418a3ccc66a98ff15b47e9f6354cc6cd))))))))
  · exact (br 101
(br 143
(br 90
(k 8 13 0x4d42f4813491a84972147271c48d4ca744a8bf408bf3d8a3469093e42b4e2469369907a4aa450ebb2229a9f24d5fa4d85d8b27128451aa57a28c9521d1aa704aa3c6b21cc621ca618c4f4fce61769513287919110cf610bc530d29ca133d2fd46cf11a27b353f48d4093626cad5c9272e51d48d5926cf950888d7c750bb4ab3d5247443a6c545154a8ea51aa5329327214d228797643cbb2743a23c5e49ca9328a94e5099e89ad8d2350e560c76344d7e4442a6227ca475d4d4a0abe888939ac6d36b1)
(br 102
(br 146 (k 5 12 0x50c9b5053270ab4a31329ca4c2655aa713270aec50d7656b1cb9) (br 160 (k 6 14 0xad264b91f2652725ad393ad5434ef2b0882268e2568b12fcade29723e4792c4b9d28b9b2a14b0a73450fa3897335) (br 174 (k 6 10 0x4e6ead2b0a17e8b29c99a293db2c453b09d4c9263794e638a893a995dc745897e2b5751a54e4c8aa3eaaaf9) (br 83 (k 7 15 0x45a56bd2c651a1c9fa649f13e48d1d42b4a2333d4b52a3e496a66caaa98925e6b6b30627c937086d27d32475230f3355ef345e9234750ad29471331d4452a524f9266ca0e2588f2bd9aefc959164f84f59c8b27ed7b1159446ea2731d48d0a4f52db2aaa2fe6ba32262f646444a5c8c49cd6d79523a44e8e27e955962379) (k 5 9 0x1614e5111465098e21d5a15a752156249893274a89d43ad94451628517e5dada5ea55336b)))))
(br 94
(br 132 (k 6 12 0x11527a9cb2a8a89ed0d61a2cec2b5714e50a3ab2a5868a5c62b41276a0a7a20672b08a926445215b5255655d6b221475276d71d063a7ead5968650d362a28aab6c323) (br 111 (br 154 (k 4 7 0x4acbf16691a56a1a373d0a329ec767) (k 7 15 0x2151513a678fe299764b8e65386322d83518e1545275985f9465998dcb30b835ae87471591c8a2d64963795140a731d053d0d3714f3f5693fb08a927f519e94750d4b95c8c2a53d42aa23ab2a546aaa2a2b41)) (br 160 (br 162 (k 3 6 0x9569115154d539) (br 154 (k 3 5 0xb0a57592fd3d) (k 6 15 0x994eb42bc9629e8912e6ca4fd1bda96556d61d2a72852ca756544853f4e50a4e4eb552c24ee3715))) (br 83 (k 7 12 0x9f8e15b6d74728e95d7c43ed6b0a731d1c2b69faa193d4dd43b5c8c2cc522a5393ecd48aa5644d432ce8e4ad398e89ed0ca32ce6a4d4fd50d2b91ec48ea564f52b9a96b50d2b91e8c13d4659a268e9f24d56d3f6479526e9f913a38fd1f56d919618ea7379) (k 7 15 0x139474813e523095588a328e8ec4d233f9231cd9e564a94e95521495455321f23e4d23ca73474745d48c99228588fe67a2c58ac65d8e73f2cca64e4f90e4518e659a27594748148c5f9362e90291a64c226c44cfe5899e8b378588a33f99f4720459cd51d48c8aa468ea64fb6b)))))
(br 112 (br 86 (k 7 15 0x5145f9623a92a1d49d2c5164fcb3298c242dac7d24669a2650d23b5923d191334f2a1494deeac290aa2c8cd3bca9c4fe3a91a369dc2444d264085ca553d2fe8e475f250cf9ac93f27a89a2d2b91b7c2c50a3ab2a4feaaa2d042cc9fa593737ece439438997f25) (k 6 14 0xfebf234a711a538fa7e952b32ec2ed13255529d030996b249a8e91a6a147b5a2c352646b46d094a91b428a75ad1b468acdad797eac44b91a27532a0a4ab9)) (k 8 15 0x4941fd191545d98f2b2369b4ca55351324a9f49a93aa08ea853f42744d9d4cf6f9134c8fa8d1321f509264eac2aea48d475062a9a8466ba8b0fe69a9c3fa36459369916b9da47094a909212b5a550a28e3e6ba8b12b07465a3a229192344547b5a644590a699154d522a7469892054712a22ac2be4fb5d22291a6aa38751f99ea77eac4504fa33dbe849091f53514e12347b585da5648c453bae92384a5448a8a208fa4f5514654548cf9bca34a3aba33d4efd58aa41f4df7c8a193a4fac6bf48d1324c444fe49a55320fe994689d959a39193e52a3a90a4668a8b28a4d89d3e97248a64146879187e3a932af8951d49988a8ea7146319132cebe2e539a8885455a621687412b2b5afa2a36b50e827c8bfd0e470958a3aad)))))
(br 93
(br 135 (br 102 (k 4 4 0x4652b0f29fd1c9aa333d) (br 90 (k 5 11 0x28d3d12a51a7b234e44f647352a2546469fa13310b982c942f66a82cacb113b15) (k 7 15 0x8d50499254f913b0529a9c9434d450d449d6fad63e89da089fa6d3248d3184af41327928d054857a4aaa44c89ec8d1520a91cad7aad1469089d828a34857a28d0556b8448539454256a28acad194c89d2b68219f234e612b1))) (br 155 (k 6 11 0x4987f1bc3755ea6b1b3cb1afc51ea63db7d3f13d2a2849fede2784ea65412d5254259e157cda87514f67e17295142a8cf4a3485bf23) (br 157 (k 5 8 0x2ceaba7c4f6ce8c8eecf5fca8a333f17e9e891de6a22fc9f494b533e8e545232474733e7f2b) (br 159 (k 6 13 0x4745645ad070656686506e75122224c63acd6c24ee641967472862e6ca5a89aa9c9ab7cb59e8ad1dd255e56d4f5734645a92a92a8aaccac256cf9ba88b99dc5f29cb69c37f59e8f23) (k 8 15 0x32ecf5bc28dbe0bc5f54d6f67d0c2f88e3b8cfa1d1cb7819c6f518263b927530ee9fa3dfc98931cfa8e9e947bf9414f47f51ede0b51e8fe4a9949b16a7751d3d67d9c29ece5ed9f286494b52993950f7f67678a9cd42b4a92e52a454f290d1dbe4d45ee86a9d1d7e2f2a0d455b13a12ab8a8b79506a347c784973f2354cb312a4d5832a281b3b7c0de53a64732c49fa3aff0e0e75324d2312db697961d5d506a2bd915708f92a5fa5ed87a1d1efe16653b3e9f13c6f63c20d43a3a2abf33eee24659a64a74945e56a4b6ba92b3c568bd2a4ad2e52a256cead84ad1e9651e7a13ab54f50edf28e0da8618c83b1947a9afeaf2b)))))
(br 103
(br 90
(br 135 (k 5 10 0x17a7c9329512749a866191653c14319635ad5f55d5b50ecec7a8c4594eb1) (br 145 (k 4 6 0xb12e4589d44a95151a7b1d26a8a9629e90f2b) (br 149 (k 6 9 0x2849d2fcb126a8713a4a9624398c3390e4b98621c7731d4c9a9352a60a24f059e90e9311e4b94e21a8f43) (br 155 (k 3 4 0x3a9bf4728f1d) (br 142 (k 4 7 0x27a5fd1c31d5c4f6b663e87272373f26b3b) (k 6 15 0x9a8338be5fd4d1b56e4f4724e92a634324a98cfd3b5fc93a829ea6a9ddc451e7a98d8c5f93d2fe8e9f8bf4f64f39))))))
(br 92 (br 111 (k 5 11 0x479524b93648d3f3d13c6b1064793e4d5114da542229acf44f256576717b21) (k 6 15 0x951275f8831cc9b23c9f1156290a4a495272f4c3829254aa744e9fa4692a7909726c772553a85087a47413e9051d4bf61a12a9)) (br 112 (k 6 10 0xef054844ea8cfd29c4861e9b9471370f918a71164a93a82d75419588f264c393ac42a52a255462a5fabf) (br 84 (k 7 13 0x12748c53a822fca7618972b1364ac3c4e9fa51a7c1739ac3d3127e369093d485354fd3b8ea6e0d2a28fe1dd3dbfa7c4f543429151a545a69330f476462651d30cdf9385fa4258a0abcb0ca1d0490b7e56bd) (br 95 (k 5 14 0x2c479a39068ea748f26c58a64a72369f2847e93e2664ea310a5e986539432b) (br 97 (k 5 10 0x59388d6a325c9921e95a9c464994247d23d3a4f5191948f5194eb111a102a322c975ea32a1) (k 7 15 0x93a8c9d12e4c84aa7a90c8d5305e3b92b4fece634f832a7b274dc49d5b48ca19e85e29c3d46df1164c8bfa7e4624e29dcc9b87dac5853d2050f5192e4d8349e53a4cd0491a6b0910a3e93a117274dd23b584aa0a3a8d23ea2cfd0d24c8fa9dae899274853f68243c9d21612b11464749f09b4fc8c91cdc5fe46a19470f086a1cad7aa7)))))))
(br 138
(br 112 (k 7 12 0x7554b0c9f29cb316e5394629d355f966950f230ca754bf430d5259a7422d524ca128c947508991ad1b2775d4252a29d6b24420e8e48dbc8f2770f469232bb2b565277eac458a826193a53887b0c7d29c91a1f415483aaa712504a9bc89d10f48dbe43ed66913ea724687d0559b4861cad132de6fc8d0f7c81666a96a451327e12bd) (br 90 (k 6 11 0x495314dd3b17f4744d2724a9ea7651e4f552b291a6a9d9be5fcac46ab44e92653485588a6ac692c4af21d4b11469d4c9357c875254b10ea58a2d530f) (br 86 (br 88 (k 6 13 0x4f5459196756e76a3a7c96c4cae9872b051d16c3bfc9c4fa5693e3c91a3248d199ba2630e4f6f24ebf24e8ca570f) (k 6 15 0x61d1c8da629d8d3544fd37d4791a5637cc3939414c52b879fc49cfeb7a1e6f97e4321e6f97e571220eadf1f5413c8954c9238498491a7698a6e898df939ac546462596ea7)) (br 84 (k 6 11 0x43c89a4687d043ca644acfe87b0c8797e5713f0925613cbf4f96b87a9c3c97e20a129d08f4693a48d1349d0f4acfa282849f4821353ea129d328a74252ab1) (br 80 (k 6 10 0x49d0f4acb5986848df29cc3265095ec8c2dd7a4c86f986caad669266d2544fda4d1c95891bf4b734d7af9) (k 7 15 0x539868d1fa7d505494243c87934cfa37c7130d1a4892e5b9664d8851e44d1f54e1f27d42562bd1be43d4e2461228e3a97aa757491a6e89c25629510f2c8fa4792a27d7b136a714eb71226b2c57a990df30d222826f9c4c33484ab7ca73c8bf4ca120fd58586591e5192561a8d226ec3576323aa2c4654148832990790d6927d2544faaa89c25629d))))))
(br 88
(br 158
(br 147 (k 4 6 0x4e4d32725ca3254b0ca4a72b5) (br 145 (k 6 13 0xa390612a45d9c83bfa567f13c4597c8f2ca4aa6aa3a7c17ca697b7f5697f5753e5a95d2d656a3cfca88f9a18b55066b0f) (br 137 (k 4 9 0x111536beaba8f2b4dca6a832126f2d) (br 135 (k 5 9 0x50d7f27cac9727ccad474e429d2ab2b32a68f92e657350c322ca79aa73192caa6a8321) (k 6 15 0x10544547bc9454450561959ae96a5e4b956547a0caca391eab97e30d5d5065651e7f2d1479f8b93e55995cd44aa8b2146427ecea3a569aa5a90a333b0fe4797e9f95f14eb1afd3f95a5a90a3337)))))
(br 173
(k 6 13 0x12b52c57e574750d3f27ea1cd53b256a3cdc9fa8aa1a6b1112b2575fa3a869da6e9fcb4aaa8b1929a82a6a27d5f4fe8e2feb7a7e9b9fc4f23d865ac9c9394195a330f)
(br 178
(k 6 12 0x1234fc56a82aacdc5face9ba862ff2eb08b6de4c30eab8d0427d5b5d91d1c28a4aa92b0d46469aa428cc3ca3af251d3791a4296c4c878298835fa8699a38117735fb2e87a87474dd8727)
(br 183
(k 6 10 0x16a8292a2d6769ac6cb196a87c8d131394caaa9a9714e5554d5865ac9c4e4ad8dae69a83f92aad9ba2617e99286c32d64e2828515ab9a269bd14952d64747)
(br 188
(k 7 15 0x1112468ca5a93a2649e1f4555421f2354d3ba2aaa88a540b4cd9590987a72b526e9da8a264c32d64e87c145cc5fa7f4550656236221c27ecad4590a721fb2b9691b9b84fb2e64efe5fa64b992651ad45cd7ec7abe9fb0e4e2a2aba8b2b4dd390bf4c96b278989fd149569422e566f614b528a4aa7e462436159d732b61f47)
(br 193
(br 163 (br 145 (k 3 5 0x5d545504b527f87) (k 5 15 0x17f13f5455da6ab2a2b62ca95951571a0cad3917ecb8b395cb495c8490c4d0f)) (k 5 8 0x27684a831b44caaa76a0a8b2b286a5a569dcb44ae7eb396b23))
(br 198
(br 163 (k 6 15 0x26a9cafc9cabaad28a30c19d868322ca75f8b34f8b327d435cebf2b4ec8dcdc9ba73130bf50d3225641afd8f57d8609d5fa568b28d6b272825ac8c8d95b0f) (k 6 11 0x2af2b4654b50c4aebe35cec95a6a8ca5b3726e96c4c9aa330f0a387a6f230993f9269a9055ac936196b27))
(br 203 (k 6 10 0x48ca2aaa9aa0ac312bc3ad422cb593a2643cad58e476b15f4de5687d749d92aa9a6a27d3791a268cc2457c9094e9bafd862fd6a46c9f13ed7abf2b43eba21f274d42fd0f2d64eafc4d374b6d747) (br 163 (br 135 (k 4 6 0x1615554326b675cc516469ca4ead) (br 145 (k 4 9 0x1feeaa2d74a2b0d412d45252b9f9bcaea829f) (br 147 (k 5 10 0x5fd7c27c7320d7f9f4fc8994659b677f50c9f92651ad44ac835fa7ec3) (br 137 (k 3 4 0x28b2b4e44aa8b21) (br 155 (k 3 3 0xbf1bc8dabf2b) (k 6 15 0xb0a729ddfd6750c59e5aa1a829fa72ad054521514fe4594ebf57d3f6193e30d532b343ae8b0aa4b951559a096b2b)))))) (k 6 10 0x49d23246184996197555505ae8a2ead354168248e127f11a9a92a4aca0c3d6a2d72782a4c506569aa324ae5a4ad2d4666e4ae2687851c3e46a7))))))))))
(br 73
(k 6 12 0xb70abb7d4130d52ad424186821fd3f43d212cc4561a12b90ad458fa5c986cd17240a12b515a489325098620a4aaa4415529ca122a4d33d1847ea84915a93751d2b0de47c8cadc3dc2a7)
(br 83
(br 168 (k 7 15 0x1d4814ac84a1ca121e44d0fc398643ef21c682b590f53575555614e51d0694e4f9389394092c9f9eaf428cbf41495a1e4fcf57a4aaa484a821544b28cc3a388d1848121d6aad24a968599874795a869fa6e91a1ee12564ac9fa39479b82dd3f478989fa574723e46cd) (br 173 (k 5 7 0x2f482abec32d4a9ac66698669cac9eac6299670f) (br 178 (k 5 9 0x61a46b750d353f53d28e4b51d4fd5a4f8b6a87479182b4f23090250cf61ebd1254b6269ba7ee1) (br 183 (k 6 12 0x21f231315b5254f44fd9ca9d0e474716a4f5894956d6bd67a3cfd370ad988a2d1d5948e7a9ba7290a4b131865e8aca129c93ebd9e93d4955a21e5693f3d6849d5493d234b721d6b1b) (br 188 (k 6 11 0x12b186274cd2d627470c3a3cfc9591357c3758cdf4b68f372964968f0f16d2dd3d5ea4a5ac8c5a9531b) (br 193 (k 6 11 0x44d232450f0bda191a7e8ad7096a610a330d5a3b97e30e567516e6189f44d2343d7a5495a44d0f7096a9d11a5b8b716e919d440a465bab4afa7d7a2f4792859a0de88ab32b27eb3c8dc33d) (br 198 (k 6 14 0x12b43d7b4317e50adc95a1f35246fd1422723ca134327c8da46b726cb48f2a4a13355ecf490a56919b16756b6249987aa430c54a473d5eab4958c344e8e23e462b61ee124643c54a133d5e90eb5) (k 8 15 0x236b1d0c8d3f456b84b512b5e97752d5a2b4bf1952b6688d58c8b4fd6a7516e4c986256715247913e87a657a50889afc7948d525692b4dc9f44d0f7088d5aa749187ece5494250e4e4a9468ad37ca39029c8df506b32b27d3513f51e3a9aa5690c3c37d534fe86cb9361464b30d539a96e4fc6c37d4743e8643d3f9ac8d7a246872b2a4a72bd17a569e4a1669474dc795252d425210f2204df4d5417cab32b1455691e6fc8dc33d))))))))
(br 90 (k 4 8 0x49d234ac7543d4911a4aae509) (k 7 15 0x212b727c415132555284ab4a0a6a14d1c4eb3522691c45be1b487acd865b9354155d46a12b91723495908d389423c9a549135a68b4b02a8976ea4d541428e2b91065faa5be43c7523687a46b9524a9618571d49f564a94594d475614dd134b612bd04f9a5163e91920586cd)))))))))
(br 89
(br 108
(br 94
(br 111 (br 91 (k 3 7 0x4290248c9d3f4dd13) (k 8 15 0x2d50514795a7e9b85b4c7475ad452e2b5c763e102b5c7627432b62546f2049f9592b8784a97f9b4f4b5ed44925e3e27b1f54d4b4acc7351561dc6b2d53e4884c8bd4d4e887e047d124e22ac9f09271078992acad13a911729f28c3a27ca32452d0e29d4fc56264912b4ab2429f1c8a3d0d3714352e8e9ca3a9ac7d13318ab2b4a31069f2448f2715a4f93a488952749193a7e9b8951229bc554517f354763e28d4b8ba26e1)) (k 7 12 0x14f2d4a706326cfa117452d5351c50248963154af22c388c64da4f055541bd0e4587140ad53234ca722c93a650b3929e4c893a169bc54858b91713345556725149521686ad07121487994ad4c90b44d0f4594eb7))
(br 86 (br 105 (k 4 5 0x13f113843c8fa45ac4b7) (k 7 15 0x1b64aa96579364ba644ca4a8ba1c4aa2a8bac4709f26f84ad64419123c8fb6b12709d1f419433bd1c9292b114c885a64f9475196d84aa2a991c32522d0e08f19caa8592a99464e14f9152548522d62bf0874c8439163ba649f5fad427c8f225322990a4452540c6b459beb7)) (br 74 (k 6 11 0x99a393e23e5648c4444e8e95c949592255b7c2068ba1699889114d51743d1f6f946bb048a3e22a194613ee16fae4d3) (br 90 (k 6 13 0x9b42cce9913592a2225a1c9f09b495114c8936f88fa1c9f51aec1b654be51d4f4bf415be47887c9c712a53251d0345e22c31114291e6f946b9) (br 93 (k 0 0 0x0) (br 62 (k 5 9 0x2aa5cb7c5550b1117e389724d9a72509d88a4a9c9be13a96c9ce12a586214a35c9a705) (k 7 15 0x494df049cfe4e389629a91654b0c4c9be9291643d3749d86b716e51839625111a5871e64ab922e92b4c2ad2b6f8de5891e4f92b49d171228ea568b92b87b7d8649cdf25a88912bf4c88ec14db484a6b02318ca50a6abf26e4a51892c3d3726f0324e81a161e48f2592744d0b48afc9f5b89a9372550c92a0a428454996f111265bb84429468bac57210a45c448f4944fadda69d)))))))
(br 105 (br 94 (k 5 9 0x9cac42b6168550c4d562a1c7c8ba6290a568fbf47ec54b71fa4596e9d) (k 7 15 0x2227ec7ca72230b12b7e96e54c541be72af89ca949d8f8a5275224f88ba146788842d519c97d3f22e9f44457d4a45d5dac8a5a09172ae231f0673ed0c50ca545e3f095691512a8ac5c5662e296229ac7c4b5219c8ad4e5130b7e86f44d275bac48f8449471f42c1bc9729dfa27a6f25d46b1418b12dd220895292b1f4f4ab2dcceb9)) (br 109 (k 8 15 0xfd4e451a227eaec8fa1627c994e8bf5dd4f51c388aa2651146a6b1f1bea7a3f171fa88c2c235469ac3d76b51412657e27c47e862a9324991a7ea16bb5aab4b722a45d0f58b0c4f4a751d3a4896a24c2967250e4a9921ea311f2651743d1a4a8712354a4fb7d76b9085a6abb245478fa3a938508e2bb4f451a9c9a922b10e2859c8972c4a1aed5a11da8a1e50c7c46af69a91f4de86bb21e4d5771513595a3a9ba26a76f85da17174c5214553b1695e5763ca2b2b49dfa2169d29d6ebd) (br 99 (k 8 14 0x930cea5089a8e9333867234d624d22b50890918fc44fd5a889c463b0b45423ab588846a664a0fa5ac7c5f11b4f2fdfa45c528672b6faec265768596e8aaa42657623e5da7b1144ab42348fa55425c8a399c6f9268896e35a454a3f616242929fa3597ea514a874147e8a5c7d2b6fa3576e111a0914291e8d2962245d1111149c730b24ea18ab8591cab897a187d1f91e8d2b2a3a2263568a51358fa7a8acac09f1f4291a445174a895a892b8aa0c21515ac92a8894aad2a22549333a5abb7e8911169fab56eb1) (k 6 15 0x14147d3d03e4c69a9427ec7d7a2d67a5495a9d014d458fa94ad70aec244b73f56253a2e13595a2efd2de2a12b474a9256b92b4b59e97e8293d87a749345dbec3)))))
(br 95
(br 137
(br 99 (k 6 11 0x17b4349d3710b4716b19cea47a8652d214b5278889b58d2722dbf0b0aba0a3a2ae1650d0b2ae8e9ea25150b5296222871f23f0b4552b116a7c9d5ab1) (br 111 (k 7 13 0x53ad4e10fe8ea0abd15aa592290a3a146ad2448316b3952e4eb784ec9e9f0b12d4f5395e96a708ad555394dd4ba0941ac94b3863a386231f2629c9c21b670cdd5f55d2b8e8bd386a646d3954d4f49d254b60a4e622d91c220c914c5635bd4f85a5715) (br 102 (k 7 12 0xbd236888558f64f916b72a743116e1a3a9c3192146dc245a5649d2b7c89cc952b829434e5258e8b50c65692a45a644c96a8128e93aae22d9141929419c9f20c6c7d1c9f0fe53ce62257ce18ec7c4b60a266e247d2da0855d1d378e91d504a556890aa7391733d28a54cd99cc9c9ccb6224e5272729bd3d6e2d54116fc39dd4f68ca096aa798c96d4e870b) (k 8 14 0x1329d2565ba369cac50529418c4fac4b72ad3a2dd1657ab48a96245536538a72c5155b89cadc8ed342249d93a3b1185ad45391f49e364556e2455abd25a264a72d4ab29e5396aad16ab7a18a726442d3293ad44ca3cb7116b1a14a2aaa4296aad9c91d1515d63e82ce5212a22d68a9cc9c56a4ea7a732d28e9ecae224aca394e51d5345dac4e92b791494c552a193651d6eb58d8a2c452b4e488a9298d945b9f3471275468ea4a7296a5705147a19365bc764ad904c9734792a22858a72a48b28d5a16256d1d0b4750a2152d8297ae1))))
(br 129
(br 99 (k 5 8 0x4dd2b4eca0a12b12233d13237a825aa769ba4f0b) (br 103 (k 6 13 0x286a7aae2d74f4fd5750e4e958b91625ca64ce2725ad0d2b47c44364a92d68688a8c4e9424c8cd9a94a50495cd509214995c96b2526a4b616554832173950e4efd) (k 8 15 0x15a14ea5c752d4852b889facd08ea4a9ad4511232ad3f59a5aaec88a4293ac496a3a27343464b5af919a7a6e2d74f9391d2b49fa6aa7a4f1113f2b4aba1adc90bf59b0b30c24ec1aa2999c9274d53114353c75195b8bd1165a94f1d4ad5a13baa9769ca57050b726d2760e7ea5a7615b514e68695c74a8acb3592859d4d92a9eafa3290a6a9cd0c4f63a9a85daa3434d64b3f14f9f87f546862ab4f9aa732714e5db069ecae22d9)))
(br 133
(br 81
(br 111 (k 6 13 0x63c5ac76712d4d4912a31d486ce16d96a3a63a3d0cbf967c58a3abe9ccb535a1d4c3191d486ce59efe59e8f4b15322e428aa334f0bd264c6544529b32d279171f1163baa727) (k 7 15 0x2648110244932b523a5d93ea91724194e0ad512b66e28eb78d8b2a647550535295fa28f1f272a9a8f4f888a70ce8d93c4c94e5a96747d37a0a9e7728eafa9e9bd4c4a97263a1b3427d4a5080fb67a1a4e832869553d372b4a72429ba4efd4459ae126ea497253c99574b5216725693723ab512a9ba66364d5394b62212a4ead69953c8ead686d9))
(br 65
(k 8 15 0x116bace48d8bd6f833c447b23f1b3f59a0f711534fd67cfc2629fdf587a7c9c336373b06da648f9c927334db7e8a3ce535474a7c9e22334e1365278d9392628ea228fa6a9e8a59cd1d2746dbf7326a90a720bd8fa325cb7d393f4cd33e7e27210252c7e6a98a2a27b754e56b96b7e8e116df1beb7d9e3646d41534cf9dd8c4e94a61c675697a1325397b3f14e4f2cea3abaa08fda79dc4c8dea098d9a7089ba6a98a5afd1031123d9e222991314c90b8753d1b6c89d2b48d9faa8a8a9ca9e909c196a3e9eaf45e8d2378eaa6955a0a6a55855cb54d4854ab925ad1a7a2f4c63bb85bf43)
(br 49 (k 6 10 0x11d3f56123e5cab54d4e46f96a26a98ad45a97adf4a856d045eb7cb55c85eb7d11504b5a4a6f430d933e8653c9ad0dbf53) (br 41 (br 177 (k 5 11 0x569fa6fcfd6731c4c9be53aec9f98e9b2320eedfb3976b7936afa8ec5a9f53) (br 185 (k 5 10 0xc3aa21ee36db1b65593c8dd9c9aa62c7137459c26699e6d8d64d5314dd394d97753) (br 201 (k 6 11 0x2cf552b4bb4e58b51d3b49c7e99f37047d9c4e574678cee1364df3b85eb7c991625dd055d2d5b65444c9e58f43) (br 209 (k 7 15 0xae9be3395a5d8df8e8592f4df9ccfc5d9be558bbb393c90a5a57f0e61f6eb79678db6c1635d4cb0e4de826f96ac713bb393fc5aeeb7943af8ce939113f51549e9e9b89ba2cdb2aefe1169fcb53749d5a53c8ccde7237d7753) (br 217 (k 5 12 0x13f46d6f4ec9dd9d3715a5463a1365db7c992d55d5ae7e5b4a75263e4751b5066e18e8d9ee8f43) (k 7 15 0x36c9d88b2ac77a393b56d9cbb1173f49c29d6de9b2e6b1769b27eb3abe93e2c46515bfadaa4d3c49d199c88cce56e7ecdc5fcdf62d8730f771be9cd7c2f67267dae7e2d73f2783baad475ac9b0eebbb395d5054f5b53716ad9236e1176df33ea65443665a8ea7a9ae1c23a6c9ff16a9c6c96aa2c3d2db615a5e962485724c70e9923a98ad49bd0455b7d8f43)))))) (k 7 15 0x18e6b2ecab0f65da8a112cd274b1366baa09394d69e378bd6f96b6d1364791b47d31a08489772111f1f4d47e95b31a78ab26cbb6f91f4c56ab91be4d5454c56b4923a36c9b2ec7bae8c25acde4751b5a8669366dc6e8337)))))
(br 143
(br 81
(k 7 12 0x13a634649b1d4fd13252a244ecee504653189e459fca71255ad4f93a325495650d272449b2a5324d4239371b50d7ad91254f8bd7ea3258d1d2ec9f5493629e63e4b4331b3c4e84f2a477528a1947a59fd152869a88e7ea9d7a07722cfe8aaf55a1275e9334727256a4b1d2d6a1cd5116c96adf)
(br 177
(k 7 15 0xbd6fa125ad0c37c2b1ed1b64dfa54593d99520f6c7a1d1d5f1163f54e5a8a9274d909d2a2a941af42f5b2532d5bf3502a57a70a0c532d5be9cc7446d3941cec16aa7a13435691e9a91526f1d59422dc2a8a72a1d1c5c97a5aac29ccd5be0bd6fd1d5f16a6fcd5fa63)
(br 185
(k 8 15 0x504df424b50f64d97655ae4ae96a6fa139126a2ecee63c943dcdc92856e1c37a1a362f4a1a94ad2adbe31c8b37d4f18e6f9fe4e2e4a5334295bebd2c66a121426d6a1c9452b7ca1a8b1146dc24452b46c529ec4e9b2df4d822d3fb5a56df46d521bf111be9bcd4152c71de8695d1dfa830a58895a2aca52b64a7e8db8d9be0ab58b1c3fb6caacfe86532824da6a24e9fdac5a94a7b4ae222769ac952b4791123e86446721b26dd55394aca096b111b67b8d81fd8352956b9089529b250b845287f4e942bd2d5be137b5a2d5d12a66ad52513a3a96a5eb7dfa73)
(br 57
(k 6 9 0x1fb6b17a70b7c8f28eb3a7f1b27254cec639b23649f93a85888cf47a364d56b494c7385fa2f431a74a10835e8c618d3f55ae48eb64438c65ead5bf43)
(br 49 (k 7 12 0x4453928efd4ec2744ed3d41172a4ad6222e53723a7d2ab41172a0ad42d572d293a4ad3d09568a3d3c67d75fa3225a92a9bc758f16b41273350ad2a5325a9c20ea9d5e957476f8df31c9ab34669bead3849ab648ea76a0a6aa3ad64b43) (br 41 (k 5 11 0x15a5297a5ab6c55b7ce13341bebd3f91158b1ccf11d4d511bba9ec5ade4f6d6445355be733f) (br 201 (k 5 7 0x28e8ecad1b4ec6699e60c4b6f8a52c4ad0fe4daf5b6334a92f4b14258f43) (br 25 (k 6 12 0xdf4e4fd0fd9fa8e93daca3a831b4ec6f98e4dd0e3d8772f47b538b61fdb6172539fc7b21d562f4c74d8ad0fe9aa324db64282992ad725eb7ce133c474874cb340ea995c97a2650958b1d0743) (br 17 (k 7 12 0x2d73f53c338fd6f8f7472828ea8e6dcac36e369ccec31d3733cf625ad626db631cdb5592b1329d97acd384bda7e958eedf0ad294bd2a936db276558f6c733d074324e959399d93737d8f26a9ccfc6fcac55a76c70554194e5591e23b6e87a3) (br 161 (br 9 (k 5 8 0x12cbd29c639ec63a6cbb136db18e3d8bd6da7683) (k 8 15 0x23ccf37c3f9b2679ecb589931ccf3daec2ed8e95a6c369525e9114767e2258eab0bb5295a1327f4753526d7a26d6adb17a264812f59a2829adec51d57b768dbe678cd33cdf3ba561b26699f1d1b24ad9b111bf359f852963191626c97a7f26db607d4cae4cd2f44ca8284ac58e8314b365355ca226784ea8e834e51d2b43fa96bb2d5b6282a3a3a56e0d772a28da9cae89ca8b8312cdb70d27a7a76bba0e5626cab20c6b0d64393641aec84ac58e5946696a5e9c267c74aaad69ccd67e03)) (k 6 11 0x282b5cfc88a834f1324e8e1364db8d87e49cce3f4e16f8a93dd1c4f622a0a3a1ecdba3cac70a3254a733b)))))))))))
(br 147
(br 103 (br 149 (k 4 6 0x2863d94347c94a1c4457d871b) (k 6 15 0x15f4fc51cecaad4c5330c9fa0c1fa4ccfca3b59af5aea6ab93f88d1d1d24a20d0f392a69ca3b372a69b9738de2c2f37324aa34f98627f46bda7e12551d1d39a9d3c27263bd890d1ea69fa3b43)) (br 138 (k 6 13 0x20c538db0d73bfa9f47092b0e8eafcac3654fa392595a6f530c1b274757d574de56a5946a9d3415a5ba4ac354d2b6d98f3b26e4fa5735) (br 88 (k 6 13 0xa883f9368314d5318db29922ca3ad44ad493f8a19e84cc6d1123cb76cb0c3f586e10b5a56a7d1d3d41855d1d4f2d686c7) (br 108 (br 63 (k 6 11 0x9fd0d5328c630ee3e8db298b7d0d37318e64185351c942ac6b26e86398a614ee65acdb2ad061dd7b51b7c4acb920d494e89d2ac7b4e4a32657a2ad9ac3) (k 8 15 0xa1a56a7a0cb2c94619beb9524b9a9e30e56a19611bd4b2149228cc350e9a1568da0c5318ca3157432575309db98a695b0c87470ad92972a487b14d450731bef6318a918ea6a329aab073b9aa631a7d2ba386c50cc3418de39aa650d7f519534f8bca18b727ea62e46fa9e61a0cbcacb255270611da1a3695a7783df861dec6336c9f29f53cb9ac1ae86c189d61892d0cc624ab5a9e9f1dc9c8f256ded461374353ea61378d8f24ea8c63152c30d851dfd8b50d535ce8f6f)) (k 4 11 0x29ab0a9347153554757adf2b4b529ecd)))))
(br 149
(br 138 (k 5 11 0x14d57c8dd642c6a292831b7c9946cc3708589c2c331dfa46d53470b56f91e7ecd53b) (br 158 (k 6 11 0x1b67099f1b0db5393557d8646e82bca15391725a92aafaae9ba3c504c661ab4639b6fd09d2d4ad2a4a1106a75e87318c832ed0e16a9aa7586df) (br 163 (br 97 (k 5 10 0xa1a369ab34a92e4e10df3f8a79a8b521499445522f5c2d90e1a1a226cac48da86cf) (br 169 (k 4 5 0x1acbb286ab8bb6f98c22dbe73) (br 185 (k 4 9 0x70a766da0c41b649d2c4cf24a6faaf43) (br 57 (k 3 4 0x50c6737c7b) (k 7 15 0xd94c94a5e9b6df1fa671c2669fa6dc6c7b0cfd5b0e37c963f5b75d8369d87f2b4fd55db61fca931c3fb64cf3d89da0c7b2542636ca792a6f8febb1b6b133c4633c41a9cdb16c7b19d0c6f99e588993647b16adb2f4b133e86631fa569bec8a4a1bee12a466962fd46c54962c71c255d9a8d9256c9622c58f4333d0793))))) (k 7 15 0xc72ceafa8630d6329aaca3a9dd4488e3756d91867095153c3fdfd772773f57db38313f58d3550d531ccc36ca9ca98e636c6f95a7ea9a55f6763282aca9ab9a3ab1acf830b893b4f4fe228e967a6967a0d0ca1ceca1afe9bd4c7e84a96aa51ec876f9cea2bb24a14f55d9b12c7b418c64fd6761c46a230d3755e36cf))))
(br 103 (k 6 11 0x15362ca9d0caba6ea1a8e5cc45a8f169887751d53b19d44da333905368d86b18aea4b3f27ea39dc8fa188b1fc4726d471d09ed5d394ed3fb9a8e51c9551b169f) (br 138 (k 5 7 0x17358c8324ad938451ea641b7c3866e9daa662ebec3) (br 88 (k 6 9 0x3f4b71fc50d0a4ddfa54cfd9a96f4717fa9ac62649b4193523d192dd8613a5eb0c952d4ada1b642b586e1) (br 108 (br 161 (k 6 8 0x13f0fe9fdfd6f4dcc1935a3a6e60d8f5ef7e5bd37d1b7cc19839fabeab8db54e8f8710a51c869a93725) (br 185 (k 5 11 0x55c5a8a6308fa4dd57c88b52ca8cdb58c4d67eb1a6eaba0cafafe9baae73) (k 7 15 0x2a4abb8519418d64d94757ce783137630fe4e49f4d8b52652535d4cdd89a9c266d1c555528ca6b3f41b0c90a4a96a72b185553d54cfec1d9e7616ebfb0c5354e7fa309da7b554e49ab1e6dd8cad476ce1cd1dab963a3e5c4d68e60e7f8b2d625a7629c22cffa34658623aa3b0cadd987722f260eea93851926ec737))) (k 6 14 0xb5147a19473994741a9c538bd5c942409121377e8a9acf435ba9e8ecd2a6618f60fe8314d5330c7b9a9fa5b85096ebd9e95a286a75ab6ce1)))))))))))
(br 83
(br 92
(br 105
(br 156 (k 6 11 0x2368fa148f494b728c9aab2a096282b34444eaa096282ab43fa943a8d27e8851d5254d51a4f50b33e0a77) (br 149 (k 6 12 0x4293ad915baba373d5451f23ea8d0c7c87a4889eaa267a3f1150cb254a3c4f551469261c34d445556c96252ab467c9457ce124e7a8f8eefd) (br 72 (k 4 8 0x1050b23b9530b1623a926468b23b9531f) (k 6 15 0x3f48f28c4d6368ba260499d636855d47123cb74959a2dd3a7e94b5511e8f9464e95e2acb724c4292e494753f9c28d414ee2acc3085224ea28ac445e3e85a94da41552ad))))
(br 103
(k 7 13 0x294bd1064b9b25796a6b11a70a22234e14466ab2a8a234bd3a89090a4493a831d49f529e420c5927e22b289fa086d1649f594ea1ec9f23d253f66a23c99464fd7c91b1064fbf57acd1033b85661f434e537126a19872b27e36257433849b15b95aa49f8891f050ea4692e4291eb1)
(br 97
(k 5 12 0x4f5052c42b53a48976db08da147b2dc8f469523e8da1b4a34e97ad9)
(br 108
(br 130 (k 5 11 0x50c1ed1a6696a29c444d53d8da728513e54a3c4f9c3251258793eb7176a3) (br 90 (k 4 8 0x5124c9f2a48b94d57cab45db624d0327a268d) (br 146 (k 2 3 0x1172ace1) (br 154 (k 5 11 0x55a2e58b3442a725b946bd0e29c96e5889ea974d13c91b6d5f2ad172c48a8d) (br 170 (k 4 8 0x534b113a708fa428d258a8b11) (k 7 15 0xad1f4bd334b71be8d8b138511ba87097a8b9acb13367e16ebd36cf229a90af517385114e858e9a58a22acc8d17465214c491b287925654cfe8a850b75e83ca368e8b9314854d45c91b28b29528d889657087d21469384429365baf68a55))))))
(br 112 (k 0 0 0x0) (br 84 (k 0 0 0x0) (br 111 (k 6 12 0x53d4729ea3b1ac1af2ada7b2b4dcb3c2c20d9346932559471f2aa48d214dd1b47e8e9c841d1d1f9581ac8346946852bd5abd) (br 93 (k 5 9 0x4cbe4771fa9f0b591a062990514b394c89947e4a13c5f0752ae871f56946db) (br 102 (k 8 15 0x236754e5554d4a1a6e50d5b879435455f89a462dd3750c919fcfd5692340d353f69e4fc9f2be36cbda19fe57470ee3685520a792769e4dd4360c8358d2324c444ee7ec0e7e36ebe20d7a1cd6320c9315a5bd3c5bd6c96a4698c4d3f0b0569b4591dd32264d236cea444fd2d5f29a83c9b48db6d621dd260fd1b2328f4f91b4ad7b1f236a18b724c23cad3aa8a5aa7c6d847c4d534fd7c51cea4f8b528aae222329a9d485588757c88da8cb74e57b3d) (k 4 7 0xd64dab51b07f419324d95aa31464c96e9d))))))))))
(br 105
(br 97 (k 3 5 0x95a6e8dcf515) (k 7 15 0x29a55c748da86a79419ba2691ac46ca26e110648c65414f24483c9128b8eb415652324a95a7251633112729291e51a8648c7488a86e18f88cc6d313f48cc441fc5f458ee55c894fce61628ab2c45235051d222e19eb34af))
(br 97
(k 6 13 0xda8ba6e95a375123687d1c44cf5032369e9dc51a0aadaca206498eea33368e5892b4dca1ac288a9b239eb85152068b8be4783d90e8aa655edb)
(br 94
(br 112 (k 4 7 0x42c8d1d51c5149591b7c91a1e95d34b7) (k 8 15 0x44d1707b459765f0710a4599c9512370b50cfd3c88d3f49b42d154cabc1e5461f4a3216868dc7c1169a46cdb4d88744d52c486da2f1b54ebe9c91f48c8fa7f876d5a528f5520687d9459662952b2a6ad74509529b4591a8f4fa184f90a459b72346d03133132063712c9b5bb645192ea4a7248d5b455134ad1f2568fde5996248fd25393c835906bb25d322aa71264790b5aa6a6d14954690e55d0c5593e3e90e259fc51d7c51a8ea913750e4689addb2df))
(br 108
(k 7 15 0x10ef922a4aa34ab1034a9526da6443a4aa5946e1071a2aca2ca9ca8b1157c9b4c95351d2311f439324fc4440e2291d8557222a3a47437089b1fc9538470995f2cd1526d8f643906af1c2b10993c8666d8a68191d3e4b12659ab72221b654a34a38e9f210eca9567127cb73e59ab5)
(br 84 (k 0 0 0x0) (br 111 (k 3 5 0x4314c8728c6b) (br 138 (k 0 0 0x0) (br 112 (k 5 8 0x91a2e48e3efd20a232a52dcee2652b4329225b4529633112f2a88924c97725) (br 102 (br 158 (k 6 12 0x11d53d954e4b50a2c6622bead2a49d4b28a2b0b11594ea79504af90e5596e24687a1c932dc89aace2f91413a8a2891235f511505653a8fd50d192dc7f429651d4cab1) (br 133 (k 6 11 0x44c2f88a5d8b24a9173f0f22a84b1d4ee4a916af9fc98d3c24e22514954c8db588fd50c1746d4b1f1162d8a5c187f47e46a995789a06225269f) (k 7 15 0x11b52d4f50d3f2373744d0328288cac9fc8c9fa9e9b93f91a2e2b73f13c7f95a1ebb0aace525a8a3628c7faf83893687089248fa3892e991b75f27e6daacb1a191d48c9fa5711223392231b8c93928a4993957e8651a571111e51c5c5668a92c8dfb1f11f0f69c9467fa8835a645112c831d4a31ecdb206ab2c68626f130894c8eb2340d6e40c888eb832829ca4b955c55f2adfb47))) (k 3 3 0x3e451c7c9d)))))))))))
(br 80
(br 92
(br 143 (br 146 (k 4 8 0xa19a71123419e7788a64a5b8467be49b) (br 126 (k 4 11 0x4c8c23e96ac72f4a32ace117adf0c2d3) (k 6 15 0xd917b3903dd3c9945cb567946559c216b511e49d6d89ca4e9fa569945d8e69c441ed764d92e519564e97a4f44b94a37a552148d9e2adb2df0936799a6c9a71b))) (br 137 (k 5 8 0x27ab118f4724c2c6df45d8e669a70b0b782962d9) (br 149 (k 7 15 0x1450c3485be29a9d96288d45b6264b14159abb24a889be254cd5353b2c6a2cf0c23a87097a9552cc336ccda88c32ecee19a61c451b3f5261be8db3ccd36d3a3f51b58d1c444fd61842a224ab3ca292abb6f9115acf470a4a82962d9) (k 8 14 0x2c44c9be2fb3cd91b29e8db14c774f68e48c8c1ddbe929470f13292a130346c7e9be4c9214c52328ed70b1be42d274867a245398c882b650b33cbb3b8df2433d147191768599e77238b142ccf216bb29849a0cbb2f8df2373d4645d9dcd73710346d23679b285866ac48ba46cf364679b6489a70ba790f42c9da2eb1a1f4fad8cf29e9ed548bce4919ba3c46d2343d9e31cdb2f4cd8596233ccd5d88d2c5b29b))))
(br 102 (k 7 15 0xa53849924c6b09449984890c730d4aaa87d30cca42a0ab1126359466d91230d63472742b64f9593648cbe4ad173fa1e28d99194914ae3ebb116a78a54c844ce51b8b96b0b1252d5322adc258b6430cb2d1465589c28e96b3d) (br 108 (k 4 8 0x45df245cdf3e51a708db4c962bb) (br 112 (k 4 5 0x2dc9d2563b8832dd6208b9ea751ec3) (br 90 (k 3 7 0x1d49985a2a5db1cc3) (br 88 (k 6 15 0x15d11f6b459231f4a58b83a90e17c0b450b47d4c91f4652384b1c9d28c22a82a0d8e4daecb708310348cce42a3d8ec30fa45a12222a1c7c445166b20d8e53d3f6196ed3) (k 5 11 0x456124c89cc7e2e5b9fc34e2ea79330b0831d4f29ea0abb22a5da16df30c45d1d4ad0f47d76db)))))))
(br 77
(br 92
(br 103
(br 111 (k 6 11 0x106a5214889355151a429fb3d0f695abe174998ba1610a92cad6d24a7b9a92b60d4a4ac8ba568dd8d7314c7388a54a19aca0a2321) (br 132 (k 0 0 0x0) (br 76 (k 5 9 0xa2a4a42b346691abb2bc1bc936695e469ac5d93e9291f4ad4388a369519a5792ab1) (k 6 15 0x8ba145327c27287d6c7b5960ab38e29099b251bc959053364a4fa3c14d1b1ec8f8b866a3ca5254414af4199a9c9ecdf110952c469a2e6f41a4a45c535d93efd))))
(br 108 (k 7 14 0x1465dc448994643e46b720aa6a463486f1a62270c942ac6b2bc1ec9321622db44ca3534ea0ce4987b4f92b11214a3348db2acbb27e0a36c2bcad27db64ac451b46ad41467b27cb71b654cf24aa366a7089d2544ad3958db65da34e11229caacb712a5aa7e22df) (br 93 (k 6 13 0x11133939b5939ab841622cda1a9a99088a0a9966c945883f92282a648d63ab42653545d2a9ea4212a992c59afd28ce12568b906df) (br 99 (k 7 11 0x49441a6509113528f6df1399284aa64b5889fa505be8907f14489235322af1350d636f8b1c7d3148c895a8abc4c733f62f0b13e26a91c945a9331116a4cbf63e9304fc7cfd2b5055a96e15b0b6fa133d) (br 111 (k 0 0 0x0) (k 6 15 0x132b1274ad2dc2c7112b44f8feab8586dc7c9f499129e9254e8db4d505588b14954613f0b4f5255bb34e1095569fa15a9ca23412732534e92a723792551c5c8da4b098f88fa2229d05394267ad3))))))
(br 99 (k 6 11 0x48d115256a5497a7510644e165552b389223f4a1a0691c2d7a9e9fc0c29ec8d0342cbe50d2320e3e22299294873f9bebb0959774d2dd7b15) (br 105 (k 5 8 0xab27c458fab1274932833d2128b87525505589522a4fd8aaf4d9) (br 94 (k 4 7 0x1330b2c436d325ad1b4596ed938509) (br 93 (k 6 13 0x53d2b0c3231330b256858fd175bc5ad439f9fc9ec3c255328bc7c5b93720c952a5323e9113e64ad913292899495b284b84df) (k 7 15 0x11f1fc3faae8987cd04918fa4c9d4f449a4ad92c442d2548d1d6ca7a4996219c9cdad2513a238bf4309da19de3e4f4d947a1edb0409d616589036c8d947cb124cfd495b69f23e87a8c4f89922d256ca7a4988b5893ab7))))))
(br 74
(br 92
(br 137
(k 6 12 0xc728cab34c9d24c16a8ba8e6b1cc936384c96b11669a70b0b763a36709a6b10ab88a361a6e1928db235bed9)
(br 143
(br 105 (k 4 7 0x122aebf4ad4251b2469a92325) (br 81 (k 3 5 0x132cd2f4df17ad9) (br 73 (k 6 15 0x18e4ec5d0911eb521463a64ab0f64caece109abf4ce4291ecd36cad1766d99a56c9411ab526525679b71b) (br 145 (k 5 13 0x1171f622929327e88d29441a65be2c5b266aec4ad2ecf2c667a1e8f15a2da5eb3dfa9f) (k 7 15 0xab36cc727c1f5172d622429114c95a11ecf2acbb2f4cd7e897083678ce5e9b64b91eab6f8df25c87b3e377313e3f44cb7d762373542cfd38477558cc3390a478c237a124c95a33cbd25cc72946f6fa37631be6d8679be835d87719a8336d5633d2b31cdb19d0c41892b64cf55841b3d2e33d254f86fa4acf335762653b2ac8f1cdb663)))))
(br 149 (br 158 (k 4 6 0x679b663976df0512362218f112b60ab5) (br 71 (k 5 7 0x50c5464aa187b56dbe50d7988b3c37d9e6d943579a6d9) (k 7 15 0xad56cfd18e9a8a62fab6df26acd2224949942885a1a360af418fe4b98cbb1ec530af26506638fe3d97c60d9b41d6dbecf085264ad50d8e222993f5766999eb115a106af36c9f2edbe25cdf36d0ad90df4f90a0dedf2149931c4ca4d9e0f71150c52cc7a8ab6df3f57677))) (k 7 15 0xd931ccf1fa82aec8b8cf928af31d276f8a38d8558de529b663b7c37cdb5d98e51a64594411dd9eadaa24e9b256c9509a18af28c51a4edf19e578bb33e4636e1693a1f43a7a0c37d436c92645d0b3651b58943216939638ba37550b5266ae48c77929be3da7d9e33d551b2ad2466e8f))))
(br 105 (k 4 9 0x58af4e13351b2dd432468aa2e8ec2525) (k 7 15 0x8d42d6b1f5bd0f2bc11b1f44a0a48c6b40d768a888a2d430b70c86e16a650958b1c0eec72c5328b89e9634384af45d8db083265b6bb42d7adf384126ab25c7f10644b1e3e27ea7a1f2b24a4cc7c3f532835d91f20d1385b3447d32929258888fa6e89b7c21c832bd4725ca32adbf435e9622656a47943494558fe5da644c93a49b859ad9)))
(br 71
(br 92
(br 103 (k 7 15 0xc737c3694a4146b4f4b5334b13a92740ccf550f930c6d4e9525894a294cd2d62253e864c8a9484a56f9054864b2b08d415564994a3353231d63392e69d858dcda3858c644606b1935444631acdf49563918589bf514f6560fa8bc452537c49c6eb64448b9325abf51b4963e9f) (br 133 (k 5 9 0xaf2821ad055a8ad3f62ec738463b7c37d1763b6ca08ded3) (br 108 (k 6 11 0x42acb172d45a99a2dd1b351265b9864d51a6695a2aca34acc32bd6b1116e6195a46b843b86196e57a74a32adb65493f050856d93eb1) (br 143 (br 105 (k 4 8 0x514a5273411bc7094188a469a8df2553d09) (k 6 15 0x24c9ca6a26aac99b1753c52a64b57e852a64b5888a527c9392b1c36a8ce11564f8a1ab5354951163b6c3a8d6df)) (k 5 8 0x46cc643db681b0c9f3344245694b51639414244d59b51295b631c2b47563d458631dc2b1)))))
(br 97 (k 5 10 0xc70ee862f93950daf504919b89ea0c8dcde564ad1749d3746d43adac45351b589a715) (br 105 (k 4 9 0x1f54f4963ecd454af424c7) (br 111 (k 0 0 0x0) (k 7 15 0x10e891ad15088c2c3c9fcb789a46097454248490491ad67d2443c9228741889c5c2de268b35ac44f4ab25c9327ca32dd6210e830d2c4d7310d7920cfe2c526ab28e3ecd156e10793e93242cfd45858c653d154933f49d6695e2c56edb0b549487558b522d6ed9)))))
(br 68
(br 92
(br 137
(k 5 7 0x47caf21650e3ec718edb37c7ca7a16e8558a0acd1564151a2adc2d9)
(br 143
(br 47 (k 4 9 0x36d212746dc94cd15a669d5352d485) (br 53 (k 5 11 0x4513c6798c7707f6d99e7b1b29731cd324c91a7ca3) (br 35 (k 5 11 0x9f2ac6c9be6999aa30bb34cc727db6294e13ca42588d95199a83) (br 29 (k 5 12 0xab1b2a334c528de368ea679a6429b2638991ed1b4699a83) (br 23 (k 4 7 0x4b99d1b1ec6ca8cdf0d9568994e94a4959a83) (br 17 (k 5 9 0x45cc737ce111a70b64d333ccd0cd3a8ad234cd3864a9a94a83) (k 7 15 0x1bccf27ca934c2c55a3a91ac736492b343d89325d8e8d9be708a3698ab27c8d385b26799a7718e6799a385a625caba189727e561b66caecd331c9727ca31764f92e639a787334928ea428f4692ad0617)))))))
(br 149
(br 59 (k 5 11 0x6d98e36cc74853d6f9fa66aecd31326fb3c8890a569bed9) (br 47 (k 4 7 0x6d93ebb24c27d06cf1fab110a569bed9) (br 41 (k 4 6 0x19abb187474f43694a54b3cd9) (br 29 (k 4 6 0x18666aec69986b11becf10a6f95ad9) (br 23 (k 4 7 0x1328d9becf27abb2c4429bed9) (br 17 (k 5 10 0x1be4cdc46915e61c0d190db7f14a832ae4c9faa18af8d9bf671326f9fb37) (br 11 (k 5 9 0x2b4dfb8a068caec8d9becf20a9ab6437ee234a073d) (k 6 15 0x6399abb19b512746fb3c4695a66b646fcf45d95e4b9c26f8c766986498db3353a698df6794130cdf4de7a4448d4ed054d5b26b06dbf87edfd5750d1b37d0655d43214fd37e9e0b))))))))
(k 7 15 0x1bebb24ccf146319526d98e42cdf43d273b921414cd36cbe31ccf37ca32be6e46d2742c939dc93a7e6d97c6f94657cdf16334d333c9328caf31c28cee9fa061bdb65498f43bf8bb364cf2c50b1465495e639b737b987f31caf33cdf27e579be2a61e8da1743b38af1bf2746d0f42c5d94657cdeb63f4df1b6669b233cd94464e135b8aec910d252d1e463661687d0e9e83))))
(br 137 (k 5 11 0x27c972dc66b6d152acd92d4af37c15645c7d6a8a8a545562c7) (k 7 15 0xd331c6c9a663cfc51d3c5d98edf1626c9a62ec8b30cd327d9a63a0c37c1fea28c9facd1bee15d95151c63d6c1faae8dcdd6224a5aaec9f34db28acac63835a1c5db6cdf22c972ac9328d6a708751c3252d5156c86314a5a9433f4e16649192aec9f24649506c766820d624094a92b35a71f)))
(br 65
(br 92
(br 137
(k 5 7 0x10b15ed93845ea22df36c3f8859fc775195ed313e57926c7)
(br 143
(br 146 (k 5 8 0x31c4993edb59c6ca8ccd0bb27db66c98e669c2ad) (br 82 (k 4 8 0xfe848de49b4ce137c90962cf) (k 7 15 0x5eb6d2133434ccd64c7b7e94619c7b28e2253d09a18a36f8fd0fb1137c4a1c24cab48d3346b451460cf2ed3a51a646f45e22555412f672424998d8ab33cc76f9d4669a66792e638fd46d26851fa88911a0a2e2aca925ccf31dbf35)))
(br 149 (k 7 12 0xc325ccd27d1b36caf1b6708fd6399abb0a5275b64959a334ad0ea9958d442c4991ed51888a8c46862747b264cd5464a485becf0cd88888a764a2a50a5685db6d216fb642a49d25d0f33d864468226a9d2a46ca7c972bcc713acf2edbf3d) (br 167 (k 6 12 0x24a4cb3c67b1cdb364545626c8c72ad9f2724292cec0a5a8dc4d94f57648885595252968f23099679c26f9b21bc5f6dc2d0f1fa5799e698bb33d8e2bd466186395e51c8dbf37) (br 173 (k 5 9 0x10b24e87a378510b8da7681a1e37e4f3d21e85c646f946494fd8b8cd28e3681a1737) (br 179 (k 6 11 0x505254242bccfa3c8c8cc3c578c328db31b2830b1865199a69a7e6395e6f99e0d38b9327f33e1737) (br 185 (k 5 7 0xaf186d915eb115e87aec4961e81a4ecf42c588c36ca8e67867c8caf5da1737) (br 191 (k 5 10 0x10b0c33f98e6f95ead21636457c2d5b4319e85c644e9766395e5595237d4631d2e31d0b40e6f3d) (k 7 15 0xbb33d0b19e85d0c43d766ca160ff6f31caf37e6ead13a429626395e42477559525192e2756b25cbe3f48db7ca39bcf43b8cf5950b2f93d33d0b4e66e19e85cdf771924ebb887aeccf42f5e49cbe2bcd920691cf50b33e6e24e5f21667976b1a73378ce8c858bb2aca928c979e8ab28c9724eade390f8c90b3b8c74fcdf2bccf19e85c645199e49dbe7ecf66f8b)))))))))
(br 99 (k 6 12 0x13254c4c6b1e44fb34ada8e4ad3750d8f5bcfe2783299d6b0eafd0ea42d0e3e4fac41750e264911e5b69ea0a11a651d5055881fe564963e992459abb1225486755d6315) (br 97 (k 5 10 0x5a4ad3d43d17b0a12bb19a9321e9f8d321e8db84fe1fd4f9b90eb11b715) (br 102 (k 6 12 0x3f43fa1646c929324f14a911c3418f8439f46cc9686ab25c1fd161264aa30632053214a8ea1e711fce13f64abb23227c7d494f2d3) (br 105 (k 4 8 0xb123e9bc2d151595acdb8b916d92a458a2b09) (br 88 (k 3 5 0x8aaecdb3849f) (br 108 (k 5 15 0x43b7c147475351d42dbea7a268baac9726421c864ad25b087555511455258faec9f17aaf) (k 3 6 0x974ca923caecab))))))))
(br 137
(br 92 (k 7 12 0x34cc73644991a4b893236723353e87cf42bdb24f99a13c672dcaf36da61fcb72bd8ead4ac2dd9a6998e34d3a31d262ac93111385beb76c9dc27c932367a42ca32949331cab27cee4714655892adcdb2bcab16ea36c9261b65b9fd4f2bd6253) (br 99 (k 6 12 0xd32a46f916489524c8ee1fc9f66c2c0b2c3a2ebd56616489ac54ad44c953150d64ad27bfb1eb78559165fa79930599cdfd6b50e3e22cd310e558c669a4ea1c7c1fd176f53ca6b1) (k 7 15 0xd6af85845d5e4f89bab7393f9530b698a0a3aacce54336e3e7090b47dbe2641ac8b5b83bc8d1d5ad46df28a28dbf176caf412ea7916558bed327cdb5eac4b5070a4e1dcff1f1398fa4ca88b5a1a4e4948570b64b107f53d1f9ca866cc2c43db2859623b12658a16535585a916d92c4a793e5ac2d6e1dd464f427e162c63e9ece48fda5a6cd)))
(br 143
(br 92 (br 47 (k 6 13 0x18c736da4299274a91fa8d8ad4964631ac69f1fc5da5c4653d1dce625c9931ac6ab0b12a4bd4b99e63b4c67976709b62a5a634cf693) (br 35 (k 5 11 0x7f27ca3063244f6294a9495392b4669b71b4989124d46236932355636ce133d3e77) (br 29 (k 5 9 0x1a66f98e5da5c92a36318f69f28c27c7b6798e5d9562ecdf365464ada677) (br 23 (k 6 12 0x58d2315ab1b4c24d2334efe3d8d33654661e366fdcc3654646ca34991b69d6c429fa8d9bf2b1266d9be3f98e48cc74f8df5d8d337d466b) (br 17 (k 6 14 0xdb12e69b1c9313256a4692a7ca304e952529227b25c735d8cf36cc7498db4f839e1d17558ab2f4df294db5185ea8da677) (k 7 15 0x631cccd25c4652ecf0d34bb1c2651b398c69f18e931a66fa8c67ac6918549ec9d25ca51cd7648d3e50c4ca36735589933ce11facd15a92b6c4859e6dc6d2615624c6d1ac7f27532cd2f4df2a45eb654615a9333cc72a4ab111499565ea8da6771234b93e4994631d5a19c69a8d2537d1b126c98f634d468d9bf730735d98e49946699ac498f6429327ea366fcac34d2e518cf55d0cee17)))))) (k 7 13 0x2d4bd34cc716360d9a698d3638cd2d687490a32f4df36d764f893698d3639ac5e96a63828cee6db34b52f4d331ce35b1b65896a6692624cb122da61ad8f3711128741669c26f9b26998f250b5091558d6cd0994393abb19a9ea5e862ac532ec974dee631c5db345db6c8b25c9f918aea1eab1255db6d1b3849f1ecdf4989f25d431164fb3537494932864454358b1da65f))
(br 59 (k 7 13 0x53d0f669b66faecbd34c49b0cc70bb30cc73f93f278bb18663cfcbe2dcc32eca3a78bb30cc76fcdc2dc91234c324db231cb7859393f448b7d76236919d4bb6783d98e69986272929ec9949b3c6f90a568931cd056d92e69986d913f45cf613c7f43d5a9c935928cd7e84f95a8d0db33d1a90a949d245bebb95ae44e9220c331e8eb94b8ad2767a43d0e2ed0b33e6f43) (k 7 15 0x46c9f37c16abb668468fea1ac58630da66397c2a2cd384b54f55b5d926334d36ca2a710c737d768a887589b249cdc3f59a709b28ac944689f2bc6d9c26698f5125d764984fc9f5db34c714a379224eb0c93a389724c8d27c4f9ec990f2469635137d9e37cc39e86196b112b427c972bc9191a8661b7c856cae41e67aa38d331e2a31cc32bc9724cd3162cf16234d3b3d15e4992e9eb65727d))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, true), (94, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 0 := hmem (129, 0) (by decide)
        simp [hcell]
      · have hcell : c 95 = 0 := hmem (95, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, false), (131, true), (104, false), (101, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 0 := hmem (132, 0) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, true), (118, false), (128, false), (107, false), (131, false), (134, true), (98, false), (104, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 129 = 1 := hmem (129, 1) (by decide)
        simp [hcell]
      · have hcell : c 108 = 1 := hmem (108, 1) (by decide)
        simp [hcell]
      · have hcell : c 132 = 1 := hmem (132, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 0 := hmem (135, 0) (by decide)
        simp [hcell]
      · have hcell : c 99 = 1 := hmem (99, 1) (by decide)
        simp [hcell]
      · have hcell : c 105 = 1 := hmem (105, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1.main
