import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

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
    ClosedState 116 238 (0x1000480020000000000000000000000000, 0x200004300000000000000000000000000000) ∧
    ClosedState 116 238 (0x480200000000000000000000000000, 0x9204300000000000000000000000000000) ∧
    ClosedState 116 238 (0x480000000000000000000000000000, 0x9244301200000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 133
(br 99
(br 138 (k 5 7 0x15526e9aaaa96c649c977310962fcbe525194c5395350f33) (br 136 (k 5 10 0x1391555867e988ad4e67b1f2629ecdc9ca6f1d27a244bb4e66e60cb521) (br 144 (k 5 10 0x2444a87325e028e97648ad45dac4232bb4c9128eb341cc9757602c1) (k 7 15 0x4fc9ccdcb0a865bd5925c733367e166a1b95552b4cd9b8a0b944bab67a2c53f334aa96b594f6731f27e9bcd49fa733319a5ea9a48a722449ece5018fa873117a9c889668914e45196b018fcb4448bb4e4bf5c85faecad5289cae489245ca2ed395a897294894659b1d))))
(br 93 (br 136 (k 4 7 0x4dc9f8e69bcc51517260cb521) (br 138 (k 5 7 0x5247346531292a2a633f45ca98e6598c11ce662fe7f37) (k 7 15 0x596c3334f53514b372aa82a6f3b5fc5992f752629fce54d326d1b064c6a62ccb7b8eaf9cd3b35e66143c5b8ecf9af33c393d4ed39306f71705fccec29caf64fcbd3353953632a1cb49da9ea1898b2440b34c1b09494f4a7cc68a29ab0cfdff2114abbac6a1a7212e9528d77598b350d3b4e67f1d))) (br 81 (br 153 (k 4 6 0x2b4b922e8aa42b522a90b0445d1d5c93acd) (br 171 (k 5 8 0x16a66c751948460ce7171c68bd3c90a7296a2f43) (br 139 (k 0 0 0x0) (k 7 15 0x182acce52d1418fa5a9ca2a9aa422b5011c67fce56a13a7fa0d394759a2e561515cb3f262a2a722c3632d69ca1e7f5b0975de7aa4a8a2d65a19c409bc2792e33aee370fe338de4b111bb939bfb5e44716733fe7ec3888cfd154e6f753232a6a229aa3a336434f13d4e4b1b8ec58ce43cfe3e9a8cd2945a9ca892ce3a988c13364343)))) (k 7 13 0x2d4b12b490a7a72aac4858266afc5297a5c8fe0771668724e2e8a931909cd6a080ad4c9909b6734e88a9cc39a7b21608c124cbf09d2e5215b9827366ccc4f66a90a7296982669ca54e764844f4e6218b6b5242c110672a428eb367e24221c9eb6d6a2e59a4851547d833fb193d2b5154b51d4844f50e6da0a274db415318aa42c11e45b9724eb366697))))
(br 131
(br 153 (br 140 (k 5 9 0x2c22c5c69b972bb176a314a5e9175bd354eaa69b8a15cb94274e32e6769aa5ecd) (br 138 (k 6 9 0xe5334b1142c113a5066e555c62868b49162449ca66982a4db46693a254cd2f43293ae5509126156da4d8471a5331) (k 7 15 0xe5335b31ec9314b5ef6fc762c52d39a299b3b09521d6a1724eb1e874bd8b6099a970649429733c8724d6a5297e5c843ad4c1599cc1452e6ce972fc7719c27ac199d07979d93b39aec1cf66cfa8c4053117eb92aaad2f576584954c4a12b5555193b30c5b1fc25986a9a8d8328b592fca29432f60860943554e59b29))) (br 165 (k 6 11 0x396822ed532a73f88cc49b9cb0d2caa28bb395392b62a2b4e586a032f262978b588a0264cb53b2dec1a5e25d2f2c5762c4c121d1622db74dc63b994526d0d2ab2d4bc8751aa717) (k 8 15 0x86ad9637184358d673b25266a2a8c96371ab60e6bdac6a99fc4bb8d5b9dcfc9fa2e1824bd6c7f33e7611d4c5155a982569633f45dc672a2c30ce39f871cfea62bee354ec656c77979caa326eada9e8b86725a7f0993fb8c564cd2c5c73f0b771a7f9f27e39a6e9a93f70d9f9793f405598cdcc4fcb13392eb3173bd9679308e5c8bf508953e9661025c95a5e9627f12e913f4b38c8589fc6794aa29231d4c61b639d926bb)))
(br 127
(br 161
(k 8 15 0xab2b5373352f6993f5193f4bd8f2909cad45c96ecd31e7e19ad39bc75530a32dc28eeec193c2ada67308f27da77bdb98b14628ec6d326f7b33851d8cfe3261fd93c7a5eafa8e960fe9316c731ec832acb34eede61497ab5612d2a6a833d63c7c8296229a891933113d4bd2652d573f2956a14a98a4c431ac5a96256b8d1f519054bc8727c359c6bf17e730b52855ab997e4a55371a8d822728eae4a10ea52d253d669312028916a51cf45591ee32df7314697ab5a60c6871ec6b08c3310c730e64a9fc832fca30ea66ae6a8a4d8f27)
(br 113
(br 143 (k 5 9 0x15357d3b162609574b1932c45fa5abe8b1635eea64c5395ac43a5a8ca5aeeb7a6ebdaa69da7327) (br 157 (k 5 6 0x7f1cc4d95656b4d3f0de3387b5b93623293a64febb) (br 147 (k 7 14 0x69aadb30abbf901d7a6fcb6ac22d6a66982699775b272b793963d779b95babe6c4e5575de6e9fa639329a4feb78b1265594d565494fcbbaddecada7f73136519564a5fa21cc35dcaba6d2cab93252e9b53) (br 71 (k 0 0 0x0) (br 165 (k 3 5 0x4a5314b498c550d) (k 6 15 0x4851909e3998625b065d93d4b55543515464fe1fcbe1d4ce5bcfc28d6b22a7f2de7f571314659f69ac6ab8931dcab9fd6caba7e51d3cb1aae9fa1b53))))))
(br 157 (br 105 (k 7 15 0x5353d1666096fadb2632501a6c7c8c9f33929b351fa9ca3331119b1aaea5cbc2856652a9a7ca630d13d225394057a5698266ca52d202418c12cd9267c4f19c7f5d99b2109b20c8f2b95bdf85e2190d284abb794d8f97727) (k 7 15 0xfe9fa5e8caecc749c2d51252982668ab1cd8e23e3fa2cab5be961167f56e7e3e4a52dd762ac8f2187f2fcb71bc871ccab29d8c49d765b91f5327e4592d5cd294fd5314a969f36349d762ecf94fd9a112ad274b13358e83094ab435a4427a0c94ce473638b10c78c87d29642949bc63b265f5d91eb3)) (br 165 (k 7 15 0x4d54d29b2114d586429ca6b0d187290b0c552986854f3ec3dfd8b98a9ea4ab72f09cca52f4b52169915b18573055b335860735d9a715a9cdc1fcd3d59635cc4d95a5193f5334d76177aba5ed35cc5a8f66099a55b0eb72713d49c675a99a09e3fa2d8239873a995301b17d933786631a2c4d9cc4d9fc7b19a5298258a7c3faada62b50135cab19c56a7c56a9236a7a6f0a1b09394493656e4d471f) (k 6 13 0x6ea7c65314b40beb1284a5334ad326332f0b11631597c342b87718eb647946359265dc9d5f1274f9665353d4bf465153d2837b64cdf1f)))))
(br 139
(br 153
(br 107
(k 7 14 0x1f25c9ca98a2a5988733c43a656a1264790eb96685a93a59d4d4558a8c66867a5f5312d6a4c4f9454cf518a9896b528d667318306c1999f6b36d6a669922d63783667ad4a324d668b08b27c939b8b7a72b34c45899af940a52d317a5899e2e4b12f4a12b5f20ce35ac4a333c6f59a2abb)
(br 147
(k 6 13 0x1554e44d5694bd6d80ae255d4daa9af5567349142ce969aab1719071dbcdb2fd57a6aa2a9a7256cbfb5cc423d555c9c655d655ae633d0bf2edc64c65343)
(br 157
(br 105 (k 4 5 0x2029ed143bd4c4b90ee3) (br 69 (k 5 7 0xad284569048fa922ce32aaa74588915a99a8f15b80aaa2c4a1a4a7b45) (br 93 (k 5 8 0x2629edbdc70b3b7d6da30832ccde4c53d4b97f6709e99d065f8ef97) (br 114 (k 0 0 0x0) (k 6 15 0x64aaa9c86e97aaec11665685d56b52d39b3a1d2f485052aab89229cb6d82971b65bd2f2de9755ce625c960d6973395a62d31554ee262bda7ab9a5e4b9cd0e5bc44a5c430e632a7a672b566b52fccd)))))
(br 57 (br 67 (k 5 8 0x3d85e4f20cb99069715f52796d5af6a59cb52e87b3) (k 7 15 0x14354d3765cc9b1e9bb06b79afab95f69d2f63d5712e87cb3568fb6c8fa329ea6ed1dec4bd2c5556a2dea5916b57299a648a5609015e8cf464e31dd76255050966b5983755d7f8b2f69ba5ea59afab98352e86066c1dbd2f50c5a98266d5d4bc5f6c54ca5ecf0e6ad4352c9e62d2fc7)) (br 197 (k 5 12 0x1454a4e319aa5a2c3c99a97020a8a49a7c489bc775d90556521338b32d4b6478b96acc14a52e4b) (br 217 (k 6 11 0x16b2623336c9338c61c67d7a524549c9064897a5893d1e454cd71a8c274a12e58238d4624c9d5a92966a5c51549d78a528d2ed3) (br 37 (k 4 7 0xe32cc9328a334275ca529728cbb) (br 27 (k 5 15 0x9ca2ac1060d0e6de7d829710c4f16c8eb34e519c38d0ed328cbb) (k 7 15 0x8f4a4e3519a7b716b52f6e97122569064b9c62d9a78712e2f2a617ce54f8198a6970ac14c2b4ba1f6e0b58f68760a5d0619bb727c8339486334e508c83278b603d9c68736d2ec10b943ad4e53383bd14408af53126a6cdce34a5a651e7cbb)))))))))
(br 105
(br 161
(k 6 13 0x8735c6beac438be378bb4f83fb736f4b0a35edae2f8b33990e5ee9e9da96670cda72a2cc51f4d54bbb8ab54dae2033147f178712949aa619cad0eea371977271272d4ad49927519669d95757)
(br 113
(k 6 15 0x3ba4ea7aee4b8b59ddbc2faee93a775726293e1c9b8be9399ba7e4c94a4e55e778b2ae9da2383136c5a9e1dc872ad579ddec49e777314d6ed79326629b8ab17c8725d579dabf6b)
(br 157
(k 6 12 0x19c4f1dc9755c5992ec1a3f5312aa98ef6f292aaa7a80d145a976255663b8bb4bc341ec294ae8b1629b162b333cdc4d9124a848dbd2eab24e5150d1ca57b790d0db0687)
(br 181 (k 5 8 0x19732f370bc4325e93a1a9baec26d4f9ba5f831779bdbc204572deab9893152e4e97a6f53) (br 185 (k 4 7 0x9ca6e1df6631dbd83126c1adf53) (br 189 (k 5 8 0x9ba5a97e0d9b15a6090e7b2de8faac8f89f19e6e96a5f53) (br 193 (k 5 9 0x4c5494b5375bc96d5d2f2ae97e1c47e7aa4a426dd714466e96a5f4b) (br 197 (k 4 8 0x13749d8755c3f5119b8bb9aa4eb0a5b4b) (br 201 (br 165 (k 3 4 0x80e5ca7aed1f) (k 5 15 0x1ce6293a8a94a5a0ddbc939626695c6b4dc39aec98a6e39c7c94a3e93a5a9beac5da3f9b)) (k 7 15 0x167d5cc5973572f27288859b5c1989e7312e8fddf976f262a4a9f270ce4fafeb396d4f567d5d5c1053367288cc51f4b52949ede5bd7fabeed37025caf6f1ac86aed1fd991155f5643453ede8faaf4647c361cc2fa1d27318ab25c9baec2f15d6f47ea61768fe8cf74b1559492f86ac25df6661d271664bdbd1fa9aaf9b))))))))))
(br 93 (br 165 (k 6 12 0x9b25c7325e9497196826575a7a1a1f1cf464b4a135d0d1cf2665d67a9a8c2547b1ae8b338955187328c56a2cde2aa9cd3d3e2e4914baccbb8a36b867a7a4f43) (k 7 15 0xb7d3c4f89e4b6df531775bc97a98479361c732732719f6dc9b99c60a9a7c99e33d4d064c553b787719c9b136528f64b9336f718b125ccf59a4f3b2eea79f26b89baff3b5dcd728c9327f6e4ecd753cce2954d4c4c14164e4bc98982a99c7274d70e17752ab660cdd05c996743)) (k 8 14 0x9ca02892b56a5889110d82b3153335c639839ade6d982b308292a735a9566695ae39d89aa436f33c6091f39d4c3249ec04ad5a8308bd454ae87272db60ace969750c4d9caa98e617e609c67353e864bd2d096e0e9e399ae6b2ee39e5c35d5696a5e0fd6c1b34b8ecab438407264ba7bb335ce64dc7c2ae9e17f01224e6224a12b49f6b936cfa5a8c1ae8e92fa72ad4612a5fb25795349d445532728eb35c6554bbe5c6354d5b0b539b8e7633d0d19ea321b53a58bd8569320c4352c9488654cd6dfa1aa316a569822182fd4ab533546e316dab2a694b16277566089e92a5fad4a3719ce8727))))
(br 143
(br 165
(br 105 (br 85 (k 5 7 0x17c9b1cd3b09b56a5c2f922589829f16a58942d7) (k 7 15 0x911b83e6f192670ad4da76278c9338529bcbe6ba2c2454a2648129536731ec3248b5a95a589827f22a455625290d5e9829f06e939366b8fea314271936518913954a648a5244991f50156a5c1029728c8b1edae18d3722ec6245391bc979d86f26497294e6b3)) (br 102 (k 6 14 0xa69f36366c26d728a94a6096e1834d4153b4a4eb5505aa5ea69993a4fa8651851883614f5725b962d70bd5057298a7b391469392e529165b986e5) (br 114 (k 7 15 0x6196f9da7ab32dc399861d4cf2047330cde4d9ae1cc9f8ec7d4388754cad07c4499e598c67326d39454ce4fa8c448914c49526d3d0ce4e8a340a256a6196e2c240932529124dad5424047d5bc67568b330d928b136619172716a5094a5c96e294b92dc5694ea62184c93e8917a53324ad099b0cf5660cc1b132359126793f535ad4697) (br 96 (k 7 15 0x29a94a5eb5c047d5b4808fb492724894280894c070a8914a4f9565196627d42406920914049f5189f3f92e655ca622d25ac04a0ce443b169f44894c053129d84202c310c532cd1620ab34b867b0c45c9c285568751ab44ee624c5491464bae6aa146b94c6721862d94645a1cb1568ad2c592e30ce19ede3ea86dbb362b6aa535299c9274f9933d) (br 90 (br 81 (k 6 15 0x2b2a0a5f3908733cb130cab5ae9aafab2536a65c5434e68297b5c21eb233a86ad13fb0a72a184be0ccf2f65f01) (k 7 15 0x56a02ab0ae1db16276dea2835444cf4f66e8689126ca609d67d849b4f4e62b4895844ea8a32b3d1114b3d59856d354157d0571a2c2038363d534ed3d598718d53d142cf4596e3fccc1cc5f21c7f38cc34d90d38d162a6a19cd5727044a7ab310c9e8a733272e3c88892b49392a90a0ae358c432766ba4f3306a56972b32c819956d712a43a44449370127a9986671ce4e697)) (k 6 13 0x28a828892cd5a38cab4a93a5094a40491589395ea8c9c90a4894a7309d569928b2025e94238d3a528a35699297))))))
(br 153
(br 176
(br 157 (k 5 12 0xd31b75a98e698e660a5c609a7812ceaca9a90a7a6ddbc6de4c6dce48ea72b7ab2cd) (br 142 (k 5 8 0xa1ab6af99f7b2b296a03671ca66e14b392aac9b771) (br 124 (k 5 10 0x272b519256a7a5cb0408751a924fae4b76ba72cd272b1b16c7) (br 160 (k 6 11 0x28cd308762eceaca7a6ddbc5a9a660a5c4f8c1aa9ae284ad2f5cb1517a5baaa72b34ada2a67ae339) (k 6 15 0xc35a6429edad4362c4a95a5c8e6a298e9b98ba1e0c5ae429ed8d5b292a2949a68cda1cbc6bab6a6d7ca299a8aa722aa612aa80a8ccf4f69b59155669b69e8b1e04cd4565f53)))))
(br 113 (k 7 13 0x555872a6dfa776357c55562455825bd3b30d6a20c9f4759b6b09f3269a8ee4c6693da6e242c506b88b5d25454f55a4893e8edd411669ae2b12dd06488b92dd3e56a3afd2f6b18cd216d6afd0c5b682a49a35c69a4c67739) (br 140 (k 5 10 0x13a7f22c9719aa32a69e9314f676aca6e8ebf4c72932f23b39) (br 86 (k 7 15 0x1c118ea993a40a24a0a3aa109d31e9a7ea5e9ca87492828aa9a8ea724ed414be93a929aa2a3a9cae4a6ab230541a4e74a0a2aa281fc14b156440dd4c13f5434be93853969d95928c952c6d67e945a19599cd543e6825893960cf47e8b9a6a3b01) (k 8 15 0x60a9ac4a86a29fb554bd6d1212c69aa0a3a6065f012aab69f4324e250932a69fa952864dcc7272809ca65272209ae3520a729f692075b1a026b8b54052f334bd72d270a5a50550501b693722ad717a59b95015092a2726b9cb491cb015c90511e9b98f4d29ab6bf5392e6628916a72982554e5182b91cc9da0539b78e534efa1825ea0c6739497a4f394758e50575475392d74d9b898d8c9f13ba6ad755324e5a99394c68b3d)))))
(br 109
(k 6 9 0x2d4c12f69faa6d59fc5b24e669cc9f9c68b29a9c8e3a1ad65851928a94d0ce39f833d552735c6b8deb5406a6a3)
(br 113
(br 157 (k 6 11 0x26c7f1cc2dc9b60ec61585bd8d6f398f92c443962c1bdb1cb18563993993a5c4852ebd96e55cfc56931204c12956a58956d3) (br 181 (k 5 9 0x9089198a736350c4f543b1963a9a8c4c49163a2c4e6c6970b4d3537b1aa68ea833f) (br 161 (k 5 10 0x4b45052960a9a52c9ca9a236f14a3d982d3183518ce5bcfc58f0e54c6ec7) (br 189 (k 4 5 0x55d7d274fc69a7e63a4f53) (k 7 15 0x1a79330c5152d4dcc7a988f137cdb6649aa6c7af91654d2f631452ef314b49655b5629a9e922a2b5696d8ea6a31314869a5371e4c622058e6ca3aaae2b1d34c9a9c9cc9953476c73f24e9f95349d3fb1e2c67d775bda62233d27aa298f53063a0c9f3269ab0a2331b18111b7d7d59474cd54d8f639b84652d325556ee9a8ed8e7f83)))))
(br 161 (br 147 (k 5 9 0x434c88e5a4a024aa24b493bb7a5286cf431d0e4a962d4a0a9e9756b5594fd3d29546ad) (k 7 15 0xbe6b86e26e4f28ec7b713935c9fb5a8aadb161576312c3735d8b69e1cc5a1a35d634eda6670b32d4932ada67327abb8da4493b6ad63535a67f15a9eac2c3dbc335724aa1a27349254d496ec9c05121630d55495c298764d6f14739568b7d8d3b9eb1c8692156512566c217ab6a8e7a28cb15655a30ab095b8b58d8f3f)) (br 105 (k 8 13 0x17707f298b15fd7545a736f252334b1516769bb46b7d4c0a3cfb1ebbd35a3a9c9d8727a9789e3f8a5454c15dc284e651aeeb327c6e24266d84b098e4d91f935fc4299b7516660cbd399ddec9ea8a9694d5165e31d151cd0d4dd271b897a22bba9b3d49c2ae7b31d183a982b520a4aacc4dab456a04568ad5091260922a515a4db24338de3f936b112e3191e3faae77631294df2693aded189716393334c2d75454e42c53945866a5ca76f49e775b) (br 147 (k 5 8 0x5553d535392baa490da6a72832d29f98c23c7f33d1639b0d53) (br 75 (k 6 10 0x58c8b12141495b1acc535392fec1b372fb196f599cc0dce7532c6a9967930c71cec6c992159aa73f) (k 7 15 0x2ac584ad5a8b16099a8b2de2799a2449d2f4b72c4ad2ac19c51566bab7a72304ad2ac9e66a0c5594a43b185b9224a9bf22d3655d8ce658cc2a7eacd742b4c36f159ae886c98419576310d7bb793c4f56a5753f5bd72609cd3959993136358e6598dea6c7)))))))))
(br 153
(br 147
(br 157
(k 5 9 0xc9a9abaa5e9cd2467cdb5669a9c93980d54a4aaab499f1911e568b12fab938eab3d)
(br 151 (k 6 10 0x1495ca845cb5ca4a7a8f50ca4a9ab584ba4db35ad738b119c59494f51ea1b1c39539a4ab635e9e80d4d29) (br 181 (br 142 (k 4 6 0xa525d951594e6e29ad6d15) (k 7 15 0x50cb49314053dab8c121c60dc497454cf4c6aaa5aa34126e4eb32b7d64556829c9a70cd8c905c2e2d5b98a035305697e6db3f414e6aa23cb931c9ba42bf9898522cc75ed7d4dd219ed3452c75aaa7b35)) (br 169 (k 6 13 0x1414a5494d453ce398a6e56905aaa926edb630f3163d65a5d3494867ee23c99a6dd269b7523280a63390a5e2cd7a48d79b8e34666357) (br 217 (k 6 10 0xadcd51d5052913d9aab22d3055c6828e93194d5c415415c9c663a537513161569a0ab24c6528ed0d39) (br 223 (k 6 13 0x69cc35c9c735475414a531282ac898e3e528ed0c29f554c53d3d8cfae4c74dd265253d4c5376198b64dbb09362cbbb7d0d8727b7b58d4b2869bb76a5b0f1f4d35ea1a6339) (br 229 (k 7 12 0x2af354744dc66ae4c7abd05292ca9aa0a94dd436d21a4a6e41521988d1ab73135d379ed349ea42a69314f60a536528ed0c8c8bb6694d5951d4d67a909430e6a18b34d1739b98f41475354a5262c741262a1b6ec3aaeb1d351d4d5861724fa734d38c71d051d4a5b78f) (k 8 15 0x15b4c4aca429ea6e98b16a7d346999a4798e4598b4fd5d430fda0ab22e5314f69a31d8b9a93194a4c5d98e5351d5295a4dd3531d294992c33576639314653d5e8a6d2c4ccf5721cb4d4754a2555a27b4d5a5151352651d4a6aeba921a69312b6878b2aea7ac7ab49e3ca0a3a94860a1c4f2953156ca3a18569c65cd25374f531263bba68a6dedab52c6b29aa14c54328f1ec323a19a5a9ae9cd35414d51d5c91d409494e9554c652db))))))))
(k 7 14 0x66a72a1d84c08f9b0cf4c08994d577012725c8a1162d716667992731ae50ae57654c8f142591359f92ed76688f69852962ada3c082bb25d395c96256acd8f1952ca49498084ed0c8f13f5aa9a609cb01254225ae809cb49466c24051963c848ea7218d4770a955d4e5b084b595609468531d4539603290a2a86c22755331e3315))
(br 155
(br 147 (br 113 (k 7 13 0x11927a7d2a6a59ac24c9b21ccd4f4b15c8a5a76bf18e872c55a2227b4552b551924ecab4a5fa3355954d4ba68bb34e22a10cda994da5a433119a5296a6385f9ed762d4d35595b498872ec3621c7fed8c13358743) (br 161 (k 6 13 0x1727b5a53f172a53053119a58a96989425be928903f97777276d5dbd4b56f7e505571b8a14eed633586bf1262ec83294c324d7e31c832949343a96ad2df73) (k 7 15 0x5ddd55933433c64e5caba22baaef5b192c1335862ed5b6996bb1829aecab1ccd35acc3a9d2c2bb5b5bcbb6999756ccf1fd8618264d63adade5f99e398fec30f64798ed354eae64c4f6b6b7b4cbb2b667d4e9a4f55554dfb3b))) (k 7 12 0xb1aa6b9d757b06ea795d33676d32e6b4a9a60aa620c90b3d3156cc1b18b1edd9f31d662c6608f67f69aec35c4996f63278fe4ec872b7636385dab76369d0c618a63999a5da860e6b1a87b753c9e0f65b90eb354cc3cfaae0f6a18a6bb3f8ad85e35a1d571fda74b))
(br 157
(br 147 (k 8 15 0x2c4bf52d2f4842bab2cbee66d86da5ccf4fca516536d6250d36ab0d14231e1ac5921475715a5654e52d2e34dbc9514e6e617f752c458b3559414cf36eab1935ec5aaace8aaa335936d21a6955484aaacabcab6c5aa74dba872afd75182cd36e722b773316add4cd397d243251e1f6f23587320cd330cab941a6ab6b9b8d7d4a6aa204abc05212c61b3d2528687331cd318e6191e571af60a9a3d9fc4790ede358bf0c13350e52b0c61a3c6096a69aadc664cbf0c671887632ac47b4eb617ea556cc11fd7743) (k 8 14 0x50c378ee5b93ca99679f037962b35db1c5cd760f6bba18bba98867f06099e3f98e835d83798ebb59a2cc30e6c1ab627aa1c7486a8698c855335e4b966b9ab7195dd8c20cc35861aad866dcd1d17390a82b330e924a6622e6a9aecc7396333f0b5304ad2c4fe1828ca627f253b72a6a2a539f25d761ff2e466b6d312e639a6ae99a2ccd330eb63f95329ed330f2e67d5c9485aa7f2186929988599870139692a7a5b4b))
(br 159
(br 113 (k 5 8 0x14d14d559b74b122aca53432529ca9aa1d4ca1efc4f69aa0a3aadaa64f521565534a687a7) (br 109 (k 4 6 0x80d4d431ac45d6ca184bd3d19a9a9727) (br 169 (k 4 7 0x1ae8697393cbc5861a98aaa9ed2d19) (br 173 (k 4 8 0x183b193161cbca59294352731e5f4351519) (br 151 (k 7 15 0x58c60d770d252b0cc4b9b07491295187f31cd797a489aea310cb7d585a9fca3334c7499450adb4ae6b5abf8b35cc7c1822286a52930fe5b88c832cf165f2c23b97eb19cca6a524b21a63a532737eb589e5bb5d7743) (k 4 7 0x1115356b21aacb1688ade3965343))))))
(br 161
(br 147 (br 96 (k 7 12 0xc727c519565c58594880a24ada998f5b069ca6b7bf356a0a5e808aaefe5263ba6a99fc4a55324856c14db3a92136cd35096334d9b6f1559494fa9adebb13d4869a4f6b2536a64f682114811548548652e3) (k 8 15 0x284b7ae50d4f54f38c1fd9338c50b36f6368cd38cc94f5fa9098e122bb34cc7ad897ca5110ad4ad3485416d27b2a6286de7191d4b4a1525014f6b61ca90db4a11cab29c7492433da6a2418eb997eb917ea118eadaa85d97eb92de895cc63ab6928096f9e95b17e56a7b4d54c3acbe1a122992ac55d05534454d71a945598e9495362dbf4352920a2e4c7669b690dbcbbc282657651ae4c7435295f8bb2a6ae9b690dbd29a796f435299e965535114a5c731)) (k 6 10 0x62d63dbaec284ad3d90d476c67f21a2ec7cc7521436c78709ec382faecff4b14523ec686aa6949aea7b4c8eaf62ece54a5214769e439a619bab166bb56ec6c7))
(br 165
(k 8 15 0x2a6409f349514b9584b09735b17eadcc40d75470aafa9b01256c235cb0c04e5516925b4bf14f587074598c8496a8a61505514e5989753954580ca4516c22af534a663150bd294995d85fad6726b962569a672858465599612fe62a6ad4c92c6421b75fec2adaec56b4e530d282a687ed8c5d94d4beb6a318272b0d7256c7f29a97d8d935ccd3c5896ae5015257d30d3a62c736cc334bcdb64d7322297b4c98a5ec39493d524a6aaf3117aa6cbc69987298690d545295052d0d73965e88d244d8ae12f25d378b61d775d89b5459f31a98abcd57d26abadc565565411795567a98d3498c444c69a2ee23bf12953556888662d4cd619b77714d55d1198a9286d4dc727)
(br 113
(br 169
(k 5 10 0x52963752549cd644c54158d396ee9a9aa52cd29a889064893143672db)
(br 185
(k 5 8 0x4f54f2e233e6aacd5d1d4a45d66a53e3aa0ce511)
(br 189
(k 4 11 0x556928ca9ebbd053d4e51d444446ef5b)
(br 197 (k 5 7 0x90d351147490d04559b78f252889355b6ea5351d4a73f5b) (br 201 (k 5 6 0x2434d5651d444526725566a4a535989354a557447675b) (br 205 (br 171 (k 3 6 0xab2726495b4d56529) (br 167 (k 2 2 0x13d22363) (br 183 (k 3 6 0xd78dbadd355959511) (k 5 15 0x1391555f52dadb8e56f5ecb898d6d97c3997c78adcf6ee4d52dbfd35292731d26311)))) (br 199 (k 3 4 0x11118688f2cdb) (k 7 15 0x4b69acba828ed8d9f61c30cdb25b5ba6b477f6ad1126a4c4cf5c539a0a522fa8cd6c5067acba2aade8e9a88ddcb4a5abaa82554559866ddfd9713daab0e8ca5b5b3966d92dade8e9a88dbc4466236d55a6d3caca9a4d5775957d13daaafa96d36b757))))))))
(k 7 14 0x23288e1d571abd9aae732aed705db07af68e32968a12b6236329a88a5e1124dc14cd4bd192630d407464bc97c650114666a5f31b58cfb0ebbd6c5aaec6f2730ebda525053518e1d8ca3999b4d4a498ce463cbe4f4f2ae404d71dcaba5eb622cab30c5316a930c12d48e9224fe2d722f6528689f10c6355a8c49a5c156ad98651b5ca7a1a914e56a17294cc54f4659a2c73156d395554f60d4e4edb)))))))))))))
  · exact (br 128
(br 147
(br 106
(k 7 15 0x2249913f5089b4cb2ccf13626339485456588963ac43fd62c51593c92a58b1294932448b113ca34f67252c952c4c94e8ff4f4952c5caad1234d95a29f21215454e5732b58a27e98c848564abc56939324999889ca6c509cc9127a5897c3591898a1caf26cda2c4a314b88a2e871cc86bfcb4a7291448439468f10ea12b59eb5222918a324a28e228750923444a321d1e2c47d2ad8a2772148dfec1)
(br 136
(br 130 (k 6 12 0x62cc4c14fc2d5366295a68d2c4fe97732623053fa9dac8f8c2cc53fa9d8c52d363e9862c5796b90f5b0b52bcb12a5120cfb491260a4a91264af569a3431474fd8e50efa3047d30ea72b) (br 88 (br 139 (k 4 6 0x247394ac71b07435154b) (k 6 15 0x2564fe4632d5b4ae86214c128c9bc1a1c4ad0ea3e54659464295a09b24596868e2b521525395122a6851c5f210ecb1f485314ad30d824aca34baac566724e6628ca4a99)) (k 7 15 0x3445a8ad72a4a688b5608ad344c121486a8ab549696152d1122c1ba9e4b99a22ba55ad43156ac7959c613e6198e6796b734ac890d6cb26c3598ed115657b8e968713a9c8ad2bcd726d6a2d55230ccb6886d614f91424191e871a41bd0e7d0aa92b0d82a3)))
(br 146 (k 7 15 0x2f51f4346494258c852d2862993d21d96232b12f4c5368f628d4344cfc9f969a593b7188f28d3fa9a6695a5c96a72267212149cd15627292d6494f62cc445d3da2946479328ea3290a5af909f28ca15e8e556992cf11e628ab296a19d9339a8acaca91a38abcedfe0ad316b2289624ca444ed437f9a473256a5a768713a419765895ac38284dd6facaab3b4cd532774b8f84e956b1414a31c6b7a1e2ec1) (br 156 (k 7 14 0x4a51748d1947c2eb69554b5cc62e91a1a8cac42c62e86a1c35d5591871d0d3348d298ba1b3d13133d323d8876095a518b52c46b28e3e2b45aa8e1b591459899e60841b4257a8ccb4ee1a1ed3f33cbcab633050d75a9ca679526898a2ac893fcc3256d1608f61f267ad4c534454b044ad82ab0f95a952af478b5344479564393e7fb047b25ca1cfcb2a8a3e9ca62cc5236588296acb286ab5ad4721) (br 161 (k 7 15 0x16a9f97a7ca6267aac21ccf55e2c9e9236891d71d6c7187655d2c7b1694485152943a665d9c648c5d0d9891d54e7e1aeb52f646cb20a4f549505122be7e678af1a47d246468b8a333c9ec8e3aad1455b55594a92968c528a62ced0514f5a52261ca461a7a3ed1e42919314a42adc6c1a1e2ec1) (br 87 (k 0 0 0x0) (k 7 15 0xa5ae65dad6b1a7695c853d0d153e4256c145db0c9e9311ec8955d322249f9136b5692121d233fd0547d82414b1484c12b64c912b49928cdaf6241456983594874e56d3130451a9682a4260daf3a2c4ad30456a8a82946589824ad6990a46a5daf2648448c5d0d4745a90d72923908ff60daf1256d213053f48c91d2d2b2b69898357bf844a8f5b30450519919214667e4851260daeeacb)))))))
(br 127
(br 114 (k 5 10 0x24a62ca49c9469989950d31356964aa5b1f26691a9a6a91e25d4692c8505) (br 144 (br 146 (k 5 10 0xbb156588c257b022ccaf9c8b1314c15dcec4fe729b899314c15ddac609aa649a2e3) (br 101 (k 6 12 0x1aa9ca6aa6d2c264a12627ca6d6a6294b4e44f588b08e69ca8e7f5584f285836fd475981fd6a99262a6a6c9d5dcec52d395a98a5844f5d53958967232722ae9a536971f) (br 106 (k 5 8 0x2468b09ed76669cdac25d665896a1cc974e55f3b2769b18e628a16096b4b) (k 7 15 0x3e53f9da66a5a7a91ad4d10549c644967613d96138d23c993b2ad1e2965da733b5cc177619da9f6348efe48eea2a4bb28a82ce6d613e4b13e47d56775a69a2965dccd6351d3f12ea7ceeaec112360891ce56aa3)))) (k 6 10 0x132bc9833b50cc50cba9a8614d65e16964ac7c8fa7654c651d17b45895ad8a350e969d8d52b4bb4963a50d3b0bb60a5a9cc945da73292d60b33)))
(br 149 (br 142 (k 5 12 0x26d6a559a3214f431cc92bab590b54ad4951113148d3f909b6fd04aad4c5344a9909b72d) (k 6 15 0x4848f9b73927afd4b49c9b6ac94b2fa969c73b3e54d9091f82a52486461b69ebf53f4b6228b9053e54d137114a52345d0f3104e96a47c852347c58ccd8248523495197e8fd568fd4b622c3)) (br 139 (k 8 15 0x13b1aa928f655d960579db54a357c846b5571f41bd664863e4127a6d9d45b1665098a2cd232b9372ac7aaf9dbf455dab330cf7ea423249993690acc90ac699a5cf957d149c8aba6f3b48c355c6a7d0caf909393555750caf99cc44de462f4c598a8a275374a453696bdae69da46cb1eca2a6e9dc94a5a3ea7ac691a8e425ac1665096b454c5024ea52cb1314a5969bd0c458b34a596a39985e97662d345357a7b0d6909334d49b4453d5a8955eacdfad70a1acccf25d336a86292e5dccd3b6595a9293b50d6933dfb1d) (br 153 (k 7 14 0x53c2c53d28ea7c855e65cecb3a9e61a6f311614a5394de42d72ea3e8c97e947658a3d464a54c744ee3a1391dd1641ab4bd2a449539638fe37a8c6096f7ea4a28c839ca3cada974361865a72810b52f5969d50d376bc7cbb) (br 145 (br 126 (k 6 10 0x119094b0e429fa3f3b0b14f49c92e9fc8676af121579874f15e61936a3a6e272d515e9ab8d379082d69658a6cb3b0e3f31119ba99250d5d60497909b71d) (br 144 (k 6 15 0x36c4ca633904ed324e902af2c4aa18eaf348af53cb131cc53e9222d69ba6c919884d9235d64c978eb545850d4a5ae4ed362d44f4fc978eb2c6192ec1) (k 5 12 0x65b5d3b1474f6226b84f56a7298b1138e62a7a7628ccb8ecb49894b4c53d729ae9da3339))) (k 7 14 0xdb27296a4289296b19b63f67688e1417a5896b4b51458cedfa2b33b1aca336e72535051625594e2cd6b3b2a4db909254e4c996a6c24aa6d153b4c696574611cc26e62a1a534b163397e8285827eada98d2d6311ecfa4aa5cee42494fd273632733196b0c2c6222d46b16a9528dfa146e59c87ea54a34165a18a5ab2c7b28c26f3b4d56afd28e9faf659c947ea4a519974390b5c9fab26da771d)))))))
(br 126
(br 136
(br 107
(br 108 (k 1 1 0xbb) (k 6 15 0x2949f2ad32429122ed2248542c52bc5db2cc32cc97a56a4ac2aaa7a2658a4bca348542b52568d8f2489461463ccbd42ad))
(br 97 (k 6 10 0x2849eb04b10c14399ea6a53231422ad6260c7ca998e55d1f51f16c0887bb9575dd2f51eda94a3b2b) (br 142 (k 6 12 0x56c8ce346c5a98e294b52849162a3226d5b2f232b0dd48d9f26ca3f592369789d7c9b2db2c20c550cae9321) (br 87 (k 4 7 0x14658a7a6dcc42ecc798c6d17) (br 77 (k 5 13 0xcf92f1f64d3755d2f59855a0ab139596394a15d98e2c4f929272a856b31) (br 152 (br 67 (k 5 10 0x1cb4b1ca48c8c48b1a41a72b1d0caa9073f4dc465232f112224b14152948b4e36d3d9fa5f2b) (k 8 15 0x1231b4ad23082a96569ba3e9184dd231b48c6d98f2bc589f2f2389669ba44bbcf92c4ad23a6a6e4dd22550f2589b6828d2a453747d23bb9a4a5ab6558a595a6e464892965e19e919192b4dd2f48c964ac8fd2d4750d3f4dd2f48c418b232a32232a94b56c71a332f4dd2b48cd36318a58862d2d3d2c5054bd4a2c4a53497c1765eac9b63ca0a38c44cad3d56495ac72f1827918a7298305529cc3290a509aa7298a8285dcbca31e5052c54a7d)) (k 4 8 0x1b27ccf4715847cb14a127e7ca5f49)))))))
(br 139
(br 96 (k 5 6 0xad1f4a10fa62942f90a15dac72128a5097d3564229ea194929455f2cd) (br 88 (k 6 11 0x2ed397c9129192e0d59cc65214dcec46472c8676a51f2a89b23150552d143148946df21122cb5632cd) (br 108 (k 6 15 0x142bb514ab2b496a8abd12a65569235b651a7aac8a14953da2abc52942151284cab08a7254653d5995a5796122549205195e8a1274a724caf2b592d706d90f3b4cd66679931d) (k 8 15 0x4d92abb19ead09d9d85296751245aebd3543994e57a526ab3423a3bcdc9d354cda498a928ad354bd176578b1d466e6ab363223b1951652a112121c7909790abc919d8afa28a129c89232a6942bb14244af4b56688516b4d10e97a4252caf29d3335acdae5a490ace3ac90852849f6ba3a26d1b5794e2bd7608522daeab1a4bb2cc7d29ea9a7aaf628a7c853d528a2a5a9ccec13aa15449143ab24b52a3c8b321c9b97b5caf5e8a15248915ec55a84a58a9e9298c993515c5212459af9))))
(br 130
(br 96 (k 6 12 0xbca8b1f27b292522cdc5690669871f94a576123e998669871f94d65515043891213e5dbfd8b2111315) (k 7 15 0x4bd330a5a8731494bb4edc64e871b352595a6627299cc561495ff210ff4ce6256c544843e92b6904dd1d2b245c6485337f956891fe4895663a66620a5cc6f28950ec31f04d923534a57a5699a274cd5898e29458976cd718cd2b451d9a61ac6564ae663344ed9a61ac63e2d23bced3f47c32cb39da3e9fac44ed628fab4cd1622c67652a8e9fa3e2c49f2ecaf66b8dff19))
(br 141
(br 107
(k 6 14 0x52976b533529097a849f2bd7a53996204915d9567295b192aa9ea4a62897464895396a1e51956b242ad2f988a527e4a8c813731368f6992f4a55d95a176954f55e64946d9)
(br 142
(k 6 12 0x1695852915b55d5525662146a1b087d27e95a6f214bd59629612bc5294e578f2c566be4ad18a9295ac917663992d9)
(br 127
(k 7 15 0x4fb06e21949b5d8bd2ecb1242abaa2a0a6d9272c955b0b0ae64dc95f2649b3551b31f0c558a52489826c94211e62be45db045db64ca20d55395973b81f6b23c932b11764f94a27d6af94a427d7663b653624c0f485589b294b9513311324499294852aecc92248f6ccf4364995e996639625589da7ebd364cd488cd364b15949b32d76284cb27abb2c5924f54147d234fc6464a524ed3d32632ad)
(br 102 (br 100 (k 3 5 0x15528490a82acc9545) (k 7 15 0x12b27d621f4c514262b0533310991e6635913195a244bd3b4c9414d6f2acc8414f2b5c58329176478bb5289127c9ba5e9daed42519125395e4c54d54d2f48d9529a91e2d775653b58c6416a4f94e5194a5e95e9517a65988fa17b2b2bd122bca72ec42ac632554a0cad454a58af9)) (br 152 (br 87 (k 4 6 0x5fd8a6ca7c6290a911625e98abb) (br 77 (k 5 10 0x4f9ca95af4d50914ad96b129c1a5192649f589ca27db2bb31c264895892a27d2b225f2b5) (br 67 (k 5 10 0x15f4dc2d65f2b394c2ac28c8f9162d9466aa0cb85584e32c519b8919729214be5691) (br 62 (k 3 4 0xbb27ce51625d98a91) (k 7 15 0xe50bbbc88a2da429ba44958ce41976728f9232718b16a8ae55de43096c91a5f211265dcdd224b2aa32d155d890a5f2b2429b94abb39555259a4588bb558a69f297cace55297c11990aed2272aab3b29a338a7314b532d764193e72897b04bcbe51916c72cdc4c9f28cc852273))))) (k 6 12 0x2ed2b9298af912a325626395653858d547d285765a95a495191b224a4dc849d7c8cb8caec28632e51b2ad52cec3157649443c653d649194f6aa5693d4a68a2bac92ed552b47cd16b2af))))))
(br 142
(br 108 (k 6 15 0x16663c8d333fc1aa9baba94c6549302a8c94ad4c5664a545174ff5d98f2f15a98d649794e4dc94cbd66db) (br 124 (br 100 (k 4 8 0x1424e94e5acbd6118a3ec84cd) (k 7 15 0x1b6a112b5bd2a519b6accc434eb9c84db28d42484db5666361524a7871a52a12d479959fe0fa99254a529cb51e4a19785294e50cbf2214a5096a539772fc193714a3ccad2f6dab2c50b0ad4a7294bb2bd2aa488f0ff5aa7c9925ca51c47929caf62a32cd)) (k 7 14 0x4da533b50c2c8f2524d24ca532b4cc99bfc2ccc54c8d2b0c8c5655a988ad50897899cbd0e28546ac9b6b3256c732daa1febb2bd9a335231902ccbb2b633515a415b515753f9da57492a248ce65e54561506b258491d0d2b1f47fd2642c9)))
(br 138
(br 149 (k 6 15 0x2969792fa9a6a94cc458d424f871c65394a4815d9f253931494355355097653ca4f96096a2629cb5545204f958b34ad2629096a56847a84b5274ab29cad608954c5392b562c30f95e96a569b2d7) (br 145 (k 6 10 0x14292be51936464d5b32e9e232cd30ec64a68b472328fa4a26533a794a36d5e4a68a9f0d930e33391fe94a8a61982ad) (br 143 (k 6 13 0x20d5b4cc0abb1cc53f4dea699c654916339131a5933509328c9c72126256b0456cab304c77f9aed9) (k 7 15 0x1630b365ab73f0d758d392b5559b8365619895aaacde8f4b0ad609f28cb8c14d7fab3195547fc954f514c309b419b6ad8b1d3cb55d8d99ccc6a628e6bc955514f5da726bcc696176aa95ac119a6ac647fbe5c72f0b508f4f97656b053912a5095ab12922f64af915a235534bd765eb65ff33))))
(br 140
(br 149 (k 7 13 0x3c90e58a7296a426d8bd2c4e5354c798a6c5899630acdcbd4f4b57aa5162649f2c31424dd7623c993e4351c6bb3554a5388f324a74a5860e34288b855d525554c2b32b8862449422ca42d558b346195a90975494a529d9ad7) (br 127 (br 113 (k 5 10 0x874bca30974aaca9285b1050ab128458a945895b5792f5db3427d66d5) (br 145 (k 5 12 0xaeb249f2b55519256e4c98a776f5a4b59969dd8cb78d6244adc19273f0b164c844f6aab29ab39) (br 173 (k 5 8 0x4bd4747d875bd3f2c6b7a62aa9694f57faba7e556733b) (br 177 (k 5 10 0x2ec32c8f1d5935289932489a696f598cd7ca7f3b) (br 181 (k 5 8 0x4e57a3acbd4d5c53f19390ade9c9694f6ae51e7f3b) (k 7 15 0x9c8eb2f5358b4dc9ba3ecb0f92cd315365ebb15e5894a6a99ac08f91af4d554b3a8a6235521554adb48d567e5a59e724b539b78bb60d471763fa8e8b1666f137b494d410975d8874fab98315c3d9976f51e7f3b)))))) (k 8 15 0xcd30d2d162668cd90a733b14754d294ed9ae31594b4244d75d99b3715a58986c72ae96ca425d9a639662ccb125ccd52b567655d4f1626c9ca6acc49da9ea3a941669b2859256a765db5c508a15d94664962cd19ec3a993128ea535456d3b58976cd71cbc4792e669296b98614a6b99a61cee3e57ccc9e9629ca422b4c92c490962c7162bd2766dd8d5e13d72ced4a324f92c58627d554e475244f9142cb12157b24a730c265aa27dc6b1669215bd3317a9f1212fa94b1b515770aca88138c65aaa446c9aa42ce44854261b966323)))
(k 7 14 0x5152d12f4893f3109ba52a14f6960aba3b067699c85390b0d2ccd94a5a9ea72276b332c9b2749f52cc32d642c90396f238a6f4b514ada97394ce624ed923273b0c730ca32ac9f9892e529834b4ce42b1131262955ea7a5849156962649422b582d9))))))))
(br 124
(br 136
(br 150 (k 5 8 0x2bcbb27455a5e61996d12a4a292230e4a3464e59b04b5) (k 8 15 0x11d48c6b95ea5c5d2b04d942bb31d621b251e8a9cac452b0da228a6152b92a8455a569cb458215e5d94254d1454ce4529394ad0e63b058a26244a56a111e50994518855091244d1f0d10e5da3a6195ec55ac9c97a6e112b510e5db15374acd14664e49d1957945294a12725d9429592b44ad4d116a52b16622e64daf2b0a5698ad47d3444ad52429b6c58e9315c555474aba632b155a2aa32f89c6c44d6a50c60db5795842a4b51f63a6b9612d56d61cac8da86a2c4d8a32246a82c52267a29671c9caf30d2f0e393cacd70e36098b1392c8435d1d1ae8ecada235cc3aa93745d39474589872b24ec128a8ead69249caf24e91b0c95b5e4b15))
(br 141
(br 140
(k 7 13 0x4c57a2f4a529ca966996589375455d484a924ab1335237122a2f5522f4a51c4a72a491122b166d544c57a1c4852c59a65cac9888ab2d6213ecb26ca766aec548e35d8a929cc74d4af4792192847aa4bb284a72c4e22ecb12a4a142996c9)
(br 134
(br 101
(k 5 7 0x2446d272b5214a298a5aa945aaa22d4c59ccc46498b1d)
(br 81
(k 5 8 0xa2af4d91275e9625aa7c9395f3912f52d434d627550a15a98f1d)
(br 61 (k 5 11 0x24a52c9544d3e246aa9caf45494ac72ec5089b578509d49554976c911d54a72c5) (br 56 (k 4 7 0x9caf51d324a73142ec915e98e5898a85) (br 51 (k 5 11 0x4dce51d2ec31443ad46b29495ac8bd2965e0894392252936b52bcc5899b68f) (br 46 (k 4 5 0x64abcc73144897689a3a85) (br 41 (k 5 8 0x14b61273411b331144810db9ca4a911279c9274f976898912a4a53663a85) (br 36 (k 5 10 0x2f4c5478b298b8c6505eb8d1e628ca2cdcc2f4b18995e52d8489) (br 31 (k 5 10 0x534f2278d643d64b0a9b1329a41cbcdb136528bb4e6762ed394be6289a3a85) (k 6 15 0x2949b4945053164aab4d0c69b292cc5512446b586b2ba8a929e5e6dce42ed399394a5c462ce4bb9884dce4bb9da2615ec52549116aa1274a9294d98ea14a0a622890226339294bb4750a35))))))))))
(br 138 (k 6 12 0x25295a3b1303ed044be9aa2ccd4b4ae27554dc8928a57a4e8e9fe4ad1d89b444193e5da56578b14d84fac4c1345fe2ee4e29b33505274ae2725) (br 127 (br 146 (k 5 13 0x9f324bb0c94750a60b26c08e693977452eaac93a6498268ce4629924fa7321167564a35e9832d) (k 7 15 0x1928eb448ea5264b1450d5b438e2909262d4cb13291346e216248dc50628465ad442936b1648851c483284cb132428e29b5d93f8e84293251ad47d514d19ccc44b52a509a20e2479a2d95155d16b390a56c9925acb49198d544c6e231531aa85acc592334c53463b13)) (br 137 (br 142 (k 4 8 0x66952c52bc147612648550a622658ab5) (br 100 (k 5 9 0x25f4530a671c4629ec628af2d50a3dcd45798a5894f25262928f7210a792a42c1) (k 7 15 0x1274d4305a22c45053ec192a4215ecd484d998dc44d542a6a82a28e23e866cd58a98871ac2c13664b550c109bcf89e33b3c296cf6092c929dd95236be2a2abd7efe50535bb867dad775cd5b55cabc964e4c4adcd65f2b))) (br 152 (k 7 15 0x16b391374d584628915892a27cbb2459a4e4d99794d90a645a98a65924559252955531532530954bc62c84cd4c97443a764d86898acd2af2f287214c99c5898a2c426d7662962cd659c42bca5245624a92b50d5715c712959a27295d15575351d97a1419a9f2857a5595e5d9ec2f4a72acaf2d672aa8af4f8cb41a3aa3) (k 6 9 0xd15e5671294758b6d284a1d8496a7294d542163a93a7296cac5e955296909474552899214a35655e256d9297454b53993a3b25)))))))
(br 96
(br 138 (k 7 14 0x2cc6591ea507b59916719565d8ee65bfd2730c3da5e4ac479569f20d0e2ac5fd2f2591aa9d154a52c5951c22e669f24abb7f842947254be4e52c250dc4e94b2110eb528d86a114f504b9a9f4720c2ae26939872b928a3a5725a4a727d0972069e4c99a6194e558a7a390633453c4d27958cd49cff143134f8cd30e72d1) (br 159 (k 0 0 0x0) (br 127 (k 4 6 0x3147d3449d89f4bc9492c84d9) (k 7 15 0x58d330a7928faabcb44a58a689432724e4b6aa9114e93a524cd8a90b34aaa5ea1843aaaa12cec22cc2168a6523ce328a6291e71956b794b21535ba8c9b4c9e4a24e55c95b224f259e8a295548a84d119ac549e5229cb323c95aace311750cb6d2c97574a95094b2a4e266d843ecf450d254f68a7194794b164313))))
(br 101
(br 134 (k 4 7 0x2c4a52d53745d230b6c8d622c54ad7) (k 8 15 0x16251a525db34294a32ce5f2d0b0a045ab8e6294848af49db44cd2d65a334b519a599ae9dcce731706b936b12942edaec52d49ba528cb362f2113d4ece31225299a519a25accd2d8ba471d048af4cd8c93115d5899b1990a96ff0952ad6225e9aa6e2f4994e646a5ac5fe2f49b1566d215423fcb15283298e559367fac5411a43fc3d92a9ab090aa1a285893e52bfcc72ada28e89f28c195a27fa32b1232bb6688ea84895256b15))
(br 146
(br 81
(k 6 12 0x2455589a3a8ba1ab32acc709d3fe2a9c890b5d392458663ac45c64e0cf4720c9f8aa5a9caf449e2a8e8c313f158988aac62ed1)
(br 71
(k 6 10 0x1274e52d14f194342862a86850c5626bd29490a4e2f4a14ae2a63a3a86b648a92f45632d1071c862686a72c5)
(br 61 (k 5 12 0x22a63b6450956d131445d13455195e8d95293a50889a32bd284af31da246539649334e58a85) (br 56 (k 6 12 0xa7a2f4528ab2c34ff4748b9fe8e9b73922691a7333464588a2af4f2509b268c54689fe6da2b2d22a2457a6394a68913105315898a99) (br 51 (k 6 11 0xbb31cb1284a516248a5a52b442ed2b52d278aaf4c51c6869fe89a3a6c82cca589a47454e6668c863ac4bd3462a345414c4ff4565a85) (br 46 (k 5 10 0x24e96c5d213fd130fb15474c510d3fd134764e44d3999a328aa5a85) (br 41 (k 6 12 0x89ac52d294bd22a8ea26d93145150d3fd394764e9f82be8b134e6668c8b1504d18a931504ff4565a85) (br 36 (k 5 14 0x1b248a4296c5d1346515145505755a50d3fd394764e44d3999a32968b12ce97b462a85) (br 31 (k 6 15 0x22ab1284a53449ba5289a3a8a98ed9314559c69b8d94e98e24569284d9869fe8ea729f827d4353e8a97c4d5748d3999a322ccc714e4aa5eb12f49798ed18aa5a85) (k 6 14 0xd94e489c5493a3a95a7e91a267fa668c8b1504d12862a8521a4c541a2a7e436729092136e5b5728a4ca66052d856942ab2b15045398ed18a94196a432f0a2a73172730d44e4e9fa6690a5b43))))))))))
(br 156 (k 6 13 0x2aaba8ea3358a5a8a4ac298d1575153551d4b5518a358451b44c542c5c59cb335c8fa4a9e95a5e19a99aac5493a2a3fc56d312aea6b5a866dc9d470d) (br 76 (k 7 13 0x4a5234745ac853f3fd2d1299385898f278c919524894f4d196927919194b6424cd274b51931e3a0d199a7f1d1334fe3b2352d2d4c498a33217f8711f4893448f14ba39065dbfc68c745da3b278a92917a5a96268c5494c9e272f) (br 151 (k 7 14 0xd72328aa1a8f2268aa1a17b6b56d4b36d464922a8684d9b68351cd751d342d4b331e2a9088351d21474d751d848c927898cd31cd18aa1a31c41af498ad5465d10d5a98a6397a5290d598b133c6c92290a5ab32d4bd5199c5e94a53915485666398a14aaaa8eb131c3a92241af5465d9c44552d2274735d7a6492d484c95998a5d9ec93a4628e3286a2e4f4d14c50d45e8aa5a7e4346ba3aa38a9193465a85) (k 5 15 0x18b35b36258f6bda97132272945cdb163869fe8ea2f274fc45e629ec852d)))))))))
(br 127
(br 96
(br 130 (k 6 14 0x11f68aab414c498ca4a6a63272a69d85dca53199c9494a833f098a24a9b8ac6a3a525da4e51cbb92cb494a631513392ce44893e5d94b9891f9989f4c5a24e53b2ee4b21) (br 138 (k 8 14 0x296a323cc732c284d199996adaa6a59414a4d9aa9d45856d3468f630cb44966478ce2928953ce33eaaa28cb116662242ab68ce447855c9566121366c2410ea3f9dc949326550859d246ca8531139a4a6292904508aa66a651244c89e1443a276f10a16d7a5299c50aa5a29f0d9243615cd4f1533f92ee35089f59aecaa91f4dd55496720c3519633944e92688c32c4aba09134bca311ebca6ec3949132c4d14bd4aad) (br 137 (k 7 14 0x1924fd04a4cccb7b0e9797b5551625e76ad8a2a84d1224c5a58a12b4c515b5532637290ad5554751652a0cd44b8c2a5aba554c98dcc4d904fad2c519b254c6e2344c5525314968e4cec613e6aa84652cc1ce4aa5a2593210fa325635251227ce32458b2d) (k 7 15 0xcda1a769c93b5cd5392c9c98ccc3b92f569126898a56466aaa3a9925d95b292c226ab128d5b390a566b464a324bb10e5196325346631b24a3e9314493149529628d52732555459cc4c58fcb43e9125c4c92ed422ed8a68864963af8ab2ce6ea0cecb19937327c265294f8ea489926aa5e9cd2c52d924fa724bca3b1ccc4f9931b8fa9f21))))
(br 141
(br 140
(br 93 (k 6 11 0xbe5292e9535c2a50aa11326b942671b224532711521acab509066b9ec5899a64b2c454a55892aad) (br 86 (k 5 8 0x13655946c72bc8a952bd0a38a9229cb2c4fdb2aeab2c9) (br 100 (k 5 12 0x9ca7ca12a693a469da7e4f6b6b78feaf31c4f50ab29aa4aaa44387e32e76b1) (br 99 (k 4 7 0x659366c9a254a446899739) (br 101 (k 5 8 0x8a926b109921d629f28426450af48758a8c5193b27d62a522a27d625297aab) (br 94 (br 81 (k 2 3 0x9127d39) (k 6 15 0x13e8549434912549434d55457ce425c8f6ba72aa8d4558fc689024492254942490f2449024896253272aa9746b85b21d1e6709f20d1e559c44d95e4e53e99)) (k 4 6 0x9f1ae68a7627d3957b34ab)))))))
(br 144 (br 146 (k 5 9 0x14ac531ca32bcbb27266976c90c94e4d14f67e448bb9894ab1) (br 137 (k 4 6 0x8e9cac533472a3ab515e5a962c9) (br 143 (k 5 8 0x4f49ea9593152518c55a956afd35770a15a93b5895f55aef31) (k 7 15 0xd93245a98e648995da6c6c99258939d49392c72e89196629567715658b44bf82eeee972954d4c6aeb594d4a6ce5fd67919675345dd5e764c6664d4629af4d176c1d2d452cf519fcf49da9abbaae999339f8ab0895a94a991928f0a55898a68992cb28e6361)))) (br 88 (k 6 11 0xa0c7cae939354994d89516465694a113271b08d5cb85b68cc44fe7227f39a0ab2545451973934662225234c59325) (br 108 (k 7 14 0x1f4a12b4d115e9891f4c58e4c5765eca489141569426897a23a9cad4af3443890ebd9889b5da271509523c2645f1ecd54aa6c590e2d2994639de624c4fa2d4c92f51207b4acc47d0bd98a24a55a67b2d) (k 7 15 0x488f29c99a891b4971413e9124952d62abc9d2628ea844f99612a65a7e7a10a4ccc5365093192aec1372d9891247672b513a5aab41cacda3a89b148e8c2408e2a2cf65227b2996a2a9caa444ea29e9ca66ab25449ea5f452a45694524556e517a57b36524bccd19b259c866ca49caaa9ed45419a892d14ab4e4e52966205d32d399ea2636d6c66a7a92cfd23295318e9254c52f44c8f94a54b362ad1)))))
(br 156
(br 104 (k 6 13 0x16265986568f64b957254c4133234cd6204bdfd62ad262a2b2e9617aad2c4a997899162cb66c5416257957154ca4a65c84aaaea92865a5e5b6347f31e2a6c8cb90c64929865592f569971d) (br 108 (k 6 9 0x5896a2474b49d5351a6c8a8b53551544a64475155aa3ca08bd489362acbd2d5469e91f48c5e93255c5562ad) (k 7 15 0x20aad43521054e63154b57a2f5522424eacccb2bccd6a8a94ed5a4852319065905575326acc4b4a62b5a7f254f64291825e9b53cd7a5a67318a832ecb47e77218695a4ed3f4c5230979da6291c8497a6e15ebd91957158cac492a62968ad8e8894964249c91c86324c53d2c4a5c8447b961ac9)))
(br 101
(br 150 (k 4 6 0x48af4bb27644b34ab13e4e97a5d84face32c9) (br 138 (k 7 13 0xb5294d548cb32ac24a4a5095a2b4c76a8a32ed9a16150af4a5224ab355c7192c297859d1c93a0a9f2eea6ad9834bc284d22a99a994145e93256c8c6395b5b2ae3248c8390ac4265050febd2953e27cea25e9fd4d0663a3a1fcc75689f47556d1) (br 159 (k 5 12 0x4399b191925081bd763b90e6396655ced238ca3b21) (br 162 (k 3 6 0x16671a472147505) (br 165 (k 5 10 0x5aaca6295627d4a6aa9b210b5294ab90891c85630d0a4cc569909a305) (k 6 15 0x92c650d16246535475a294a742c6329a8b182a525da3a62b34b529a0912ecd731c9b21d6268a94ab87a278c9ae976b3192559a34d28e6b99227976aecc676132b12ce4721))))))
(br 106
(br 108 (k 6 9 0x12a9b27c4649750abc86a268cac48ea66ad2628aa7e22a9b38828a6c4d8ee8b4ed424551256ad45493a5194a589124655ac7) (k 8 15 0x729064fc5489a76928495322cad261275663c9591369da64794356a6284d967471664ab949111643a7d632127aa493b52d8a58d1d86aa42d4af96a3e2ccb50da989625a8b52a5671390850a7a62c849696b310a92bcb5438c7418e826c54a849f2c4b5718fe35859a6c8b1af063273b44d4b8fc8447e4298c9e1ac91626498e568549669fa62c919a7520c2ce76c5ad6258b32dd8c9f1525899b130b2886a92bcb164ac7239084faccb12b4c78a89daccaf33454d66639364e93e57b265b19))
(br 146 (br 144 (k 5 13 0x529a247c551f0b10a125576589a264c6464c7d333b11e68992e31922c4c5334c94cc4c669c6a3) (br 150 (k 4 5 0x17a8991364c645797731) (k 6 15 0x10526693a2a9910599a7e938ad23e2b495640bba98bb99ac62a524bba2cc42255968d0422e668aca413b94a63a51caa4a636f334bb48e668fa1a9fa4ec92764dd3f2d2bb1ae4fc8ce344e2b19))) (br 86 (k 7 14 0x1523c962a4c55575651d14d0d1a6d05498aa26aba3ad91a2a0a9a2a468c55426c84bd134dcd1a5a471529a59a468ea6f33b091dabca48eb2454c8ecbdb24bc2665f2325f538a8954f52f54d3b9faaf191293454147505938949a3274167e365274766743) (br 151 (br 81 (k 5 9 0x1b2364d76b1ec2f75338d238aa4e90a6c2f662949b34b) (k 8 15 0x16b23a6b94d93a4296a6c5a96661a2c5e992629ac2cc8bad85998e8bb582c52f6b22c8f24cd64651314990c7e76a58a7a9a9d8c9a5c845acb454e8e599068ec5536263155253d3144553fa9a4ead9c7191371d5da64455214d8b6458d622a96a429b14254a2c8f25a99a2ab30d645a5c5898a93262455218ca3abb4c9c451d5226d922a58e1314cb2519454a1599334550546576619ec8aa6696862a7b2934496a4f194c53285)) (k 2 3 0xd94c4b1)))))))))
(br 134
(br 108
(br 156 (k 7 14 0x889233126288aa6d717a5d992489af2f47417ad7476373f50c2c5368e9ae5684da33314fccf8dcec225156ba3a123314765f370b35795a15a51d2d630ab59913534edae8ec5c25d1b588b6d2d5b58d3b6ba868ec7c4d8bd519624eca4d4e5e45d439ea4226db727) (br 141 (k 7 15 0x8f0871d4f66aabca72b42154b144439889b21caf918446628f1ae8ea14d53685190ad71d4c92b5128aad4519aa14ed742992b127622b61244b1ac857c8c57d353fa889f13e4195ed732662bd0a96494e569561931314234c74ad5ab3c54951444b193858c9d3b57a6211f11545214c63ac713648a3a888af35cf64fd4d26d1533d5abb) (k 8 15 0x7b09f5999e63a8c4d95ead23c224cf0aaa28d23e95f4d568c72f4b12ec48962ad978914c4254915495ac92c45095a44ad43eb3daa2245dcc4cf4ee4a16a5d99e9b19e7d20c8918e8f25e89b5e23270d74765e9b8ad4bc588fa5696a57b55251af11938d78fcfc50d4625e49e469b4c491abc48ccf9d8ea94c4c8327c648f2408fa48d5150c75aa47d1392891c751335e23210bd6b9ca5d8a7a53132bd5a35caf44d239293144dab15)))
(br 100
(br 86
(k 5 8 0x226a5d155d28ab51413c8d797963394649ca8a5496b27)
(br 101 (k 6 10 0x4b8be9b12a21c954dad4c51224da7c4e9ca4da845a93a35c91a6e4211a3ecc672b116abd1238e9aeb3) (br 106 (k 6 12 0x1234da3f214fc50d2390c7426e428babc918b12d662578a92d63b1b0a7a3eb31ed234c6431302ca6c95908e24889b588b162848aa5421229b314a15789b2256b27) (br 141 (br 56 (k 4 7 0x1454e45156a5097a3dcc519) (br 51 (k 5 9 0x1369ca32a92f4bb0b52455e21d364f94248d3d38c9b4e5195497a8f) (br 46 (k 5 10 0x489194eabc9f18a9ca3272936a92f4506268ea7293a321d53b579315e9767b) (br 41 (k 5 8 0x18a4aaa4bd2ec27c955a8b52455e48d4153539465522a57a8f) (k 7 15 0x1ca2bcd71f54590ab34d29b31464536437516a4f92e5395e5489eabca92ecf739121394f7250a91767b9090229cbd2d6828c84867240a4eb598962351259199e1434d36890abc8eaa4bb3d8fc4c45dc853920939b985e1ed734e4ca2431371a3249))))) (k 5 9 0x19f3b29b2350e432f55c284c32f65e57c9c3965f39)))))
(br 88
(br 144 (k 7 12 0xc31cb1335d2327250819aa2d72849cb949f5a8e347c8fc4d6663a8c4c5234fae2488c72cc79728b39cb549397957d279d8c2c9d314e53da189dcc53f7189eb5d3b49ce350e3e2773153519263398d8d724646cb) (k 8 15 0x11297de42454531e3739115ac892c5512a491b49e72a3151456b2bc915a497d097a2536b59cb54aca9226cb0a44b39c89ca6d618ab2c97a4654ab229a4ba63591ca4c4a55cd6b492a4489528993841686a5c9d314f5254dd1f48e7e29a9fc9d1747c8ba3e972ce721f4ad14a4ba635913a5914e6298e5daa472a249f93d38e6216ad744ce63711123525371558da2291a88d55484b913274c4b39c898a4f1b58c61af7530bd6b95ea78ad61c8e2b19))
(br 84
(br 144 (k 6 11 0x9e9c5618e9769c9af1b0891dd3d38e821ec5db49421dce382c4452e224e415dae8ea728f8d853b5c50c749f51ad44ec4d95f2327b1b44e3a314b548891c74af4f84dc9e72d5) (br 148 (k 5 8 0x48caa8ad5d9ae8e9cb2723e1475327a55977434ee4f390c728551acadb15) (br 136 (br 141 (k 5 13 0x26ca7284a09229ca2435d1d4394a2ea26c52b42863a89956528fa56936cf2bc9d23ac709ebb) (br 156 (k 3 6 0x10521ca3a1c9d1d) (k 6 15 0x1234bc18b1338eb6a9828cc73ddac4b1c6ab2ee862d3455469644c4394745a48ad977495154b9794b9bc9c1134393a328ea6e8fa9691cfd3d))) (k 5 7 0x5ecbcd51512464f391aa9cc544557a52976578bd28daf1b))))
(br 140 (k 4 9 0x46c9d4e42445d28cdb56a422cccf6a97aa1) (br 136 (br 68 (k 5 8 0xb524e4a522e50b52b5ca16b314893b1b082c9d5a6ace45093a11e9128d6b21) (br 80 (k 6 14 0x28ac52b456b946d27415ab5b48b5aea8a3685ac9d3a2bcad7288ead4a72bcc3909a43bac2719240da9b5cc772b56a678ad5d9e45689b2b56172893ab53a9f849e3ab52ee434909da8a4329) (k 6 15 0x5854a5395ec52746dab4d54c4988e22b4b5938b58da426918a6a93a5a92449d2134de4164e51c579569aa4c4a55a9e46293f0f282a5d5a5a9673918a4e55b29))) (k 6 13 0x1e48962c6ccb28c14a1ec74910f2616299612f72a3a694a566d503a9224fa2a8f8fcac99daa0f2d546ce248d3b50ccb5351b478e551912b5)))))))
(br 96
(br 86 (k 5 12 0x92888d64894e529489394a4be44517494d32723f1525218729506668ac4c8a8f21e622a5) (br 98 (k 6 12 0x31cab4a44798e9486393eb12ed2993a4493a3e7324e95a3e8b832c9e22998bb079264a995a8ec718f991694cd8642a523e1624c94a8129d2990a2ecd098cb459555471d4a555a6713) (br 104 (br 144 (k 4 6 0xa393eab161ac953450995294654b1d29) (k 6 15 0x989871f4ed2f5451744455c4c55e2688a8f290754ad5628cc3246a663897a234794c9c948a52a49f4ae4f454fc28e26132a329ca96698652c545451ea298e5484b93295c4d2f49ca94565333)) (k 7 13 0x90a3c53ce5292728a9394a5312726547890a3d414a539b08a7aa9c434a72949292964acb12553e62b30949c64f3d27294a229088aa72a9a3c81121489869c932ab4a662262cd30c8ac4ef245521b68c345461c7d1726313b092730e7a89))))
(br 104 (br 101 (k 6 10 0x991caa38ea51a94968f24acab27e2abd1324a8ea8fb1c8a936b10e5529278aab44191f4651749d154f94609f4ae42e34552720562cd) (br 146 (k 5 7 0x13f0914ad2999b34ac8d731ed2a4cb4a39ae23e5721) (br 136 (k 6 10 0x514a90715590a39515409c6b10c335d298a952ad024ac45f1d64e8babc8f9c649d214b5154c656c71124b53f54a42c5) (k 6 15 0x1865ec7c2626bb0cbd948bd2c52755c4d170c7394d75897a0ce3fd1ca755491394a931c3958e94b0c40a52d75189591549d12a52a4a747cbc9f8a593863d2489c65512532f5862a49e86ad)))) (br 84 (k 6 12 0x3145454b49e26ad55d154e44e57a5984eaf4cd4c9464fd1524e579873956951574cd3953f1864899b39ab8ada6c64b118689844db433d5b5515a5891f1993a2a27ac596c4488a524458a4aa3321) (k 8 15 0xbb49ccb1273967212b98a272f8a95126d154e56114b3135d964e56192af4528fa39522ad07d5d9464954e57b344c85956948913274e5454555a262992b53d5a89696a9ca442c9126d18e94844d85296b95e61c858b1125e49e7223e63c9d156593992895a26ad224569314498a92c9c9c9314ae9249d131588893a7e98d4431c9d9396739065b8e66cd0c7978c765a73158c897859cbd1f4d95ee331c9d1661e47f5593a2953963822d9a891373171a8acb066a649b2bdc638c65b093a63857b8cce2acc738c9471a869988f92257b8d1238d1fb08e331d33928e32ae32a31aea2c4642b1)))))))))
  · exact (br 114
(br 136
(br 133 (k 7 13 0xad404bb2c4c131ca925a599214dc90913254b58a455214b5824857649519688b163abc509522a56e2d51b6597625519355256388726d15286af0a352ae23aadc4552363a3651b2da246c48c8490a556762c7426e96a5487484b18d850d64b10ab95a37215d82ce87212c52357b5c25ca5cb58a14b25ca3a2c9452d8b2d608c56b92d68a5713) (br 128 (k 7 12 0x14b14b6794aada632747c4bd0593a3e8b92d4c4b1aa6a1c9c2965ea1a5a338ad294ab93b0e96cb2629494d4c672a79ae2cd6332e7e33d290c74a696ba8b55fb2e4f23063a1c32d2239aac7d9385f96a2fd9727528294ad2fd9658c9d3691858b1cc55d8aca633952cbb0549773731d9ead94a98c9d872b) (br 131 (k 6 9 0xa3489373123a57c8d4327e5dcac6297e6082ae5ac1a584b69695aada2314c14b99e2ac6096254d142769697b3d4713) (br 134 (br 137 (k 5 9 0x9093155966c50c593a4251a96c335430e4e15727a2b3c4bd9e6b9ab1b) (br 101 (k 6 10 0x1768da9452937272371d46449d2f45eb2566f24c4f29491b8ca4491848ad4c59389fa6e9cc6dae99) (k 6 15 0x1325294658b1ca72dcbf33c16eb18d99e49b5cc50d75b9622c58e678d762aac9fa96b313926467aa5ae6298ebb24e8f8a9112b191923a99232a696c3))) (k 7 13 0x16352cbb1a3270ff1f24e5d8a1c9cc3a5b2c15ac733e4e3e8cb262c74d9226b8c7156a9a6e39a52d75d89fa4296a72c718f5752c5658e8b13946516344ad4666ea9afb272ed872b0a2c9da2a886096b2767a961865fb465b13)))))
(br 140
(br 131
(br 141 (k 6 11 0x9512a9b21c32cd5346b2b959c325412e6773d28c2f4c912ad1356b2b38a3324cf9ecc499ac698935a988b26ca91574da9ccf2ee7691b344d9165195713) (k 8 15 0x1ff06a3ab73f22c5e97e459316789da947f08722d424f96e5eb34b965829ea15c8b0886b998b2d47331923267eb4aae326726699e13b3b2bc17aa14e87d27532cd0bfb0a6a66ae666bb15e8e9394cd675c850a1ab927eb1a731d6591d5d97a0fe57cfd154cdaa1ac9fa6695648579526597a1f4a15ca8c9b26e5393a51a2c4dd4228572bb66c2c17e599572dab9165192db1864a4ca30a95bcb96497a519165f93ab32d69db3e6713131518cb166679974f147314ee6723))
(br 130
(k 8 13 0x6393a5cccc30cbb53e672b19a9d9af0b14f4ed8619b3b5d927485337d9213ee5619f3349e272f0619467dcfe5e4be436115730d534ee4e47d0b224998a93b33466a9e9da63571a2c3998a126461b446891250b36ea4ecfb49c56ccf938a12259a61ccc4cc565e4c4adad24496698ccd7214290aecc720489404b9b0b2c3e8712247d4859a5683992651a5c38902892ccaaa1a9ecc5722e5272bcc335ccf808a8b355339)
(br 128
(k 8 15 0x1294aeb29eb2c99a56a7cbc97b452d1f6b3ce499a72d527e35572458399729c952b3998274b965a947d5d9373b10b48daa63abc5282dec7396399e15a5994b336592b96a42c3090aec8b30c64d3b565661965caed4a2eca39fcce5e197338b83554b3317665a72929ab3f5dd177d92d4e57785851a9e9dccc9717b3f2bd2191b5c2ad594f5214e5962fd592555a242cbab8cb0a12e4ad65c8d3b2ec94bee5e13a4d916bf33cd731cb91f6ab2bdaa30cfb4ce4b27)
(br 125
(br 84
(k 6 9 0x28c529664badc28d3d9c97a5fab42ce664b8a39f97693cbc2ecb76ba4e898b748d9a64c6c146ab29c5192eb35c8d75b8b7669271fd92d5)
(br 100
(k 7 12 0x2bd1b16e4f91b355365395f3115e8913d98ac68993199aa290e142dcc78d95e90ddc274855f97a639765398657cfc4e52f495214fd7e639864955f2308b10a1cedf130e698aa6912e6662729b2558e5d847c955eb3)
(br 104
(br 141 (k 5 11 0x97658f64d93e51ae513172d724e6ba26ab14a9ea7225ca54bc99669aeb7) (br 151 (k 3 5 0xa335cad30cb7) (br 106 (k 4 7 0xa34fcc72b45295acb272b727e99a4eb9) (k 6 15 0x55cfd1549c5c9566185caa7334ac99ced6e56d5c1179192e9faea98ae45f986cd5190a4696e09b66946b92dd3231ca34f55b39))))
(br 80 (k 7 13 0x518b321cad2ad4acb13365a4e1c553266365bae49291b49e5e3590eb3a2651af452afc274bd23c9397ab96595e25e9d5bcb95193258442d4c8f92851af55326ca5112a7132bb8db3455865a5e52ccd574fc99a7ea35f844d7e4394b3325d3f59828e7e93a5d7225ca34d41fca399a7e93afc51b5c39a94a76696ed5) (br 72 (k 6 13 0x2f4c714ecd186598cd255592c3334bc97cb5276592f56859ccd2f5b855cfc5bd04bd1464a9263d92e4d94e25d6e4cb349fa6293b1e36b9) (br 68 (br 144 (k 2 2 0x3352f) (br 152 (k 3 4 0x19aa331caf) (k 6 15 0x18e6695eb912d49cad4bd1b2b659a47390cd9aa4ea4a52bea3a86e844e65abaec49ca4e8d95b91051d865a56afabaaca86e05727117a28caf31d7281))) (br 64 (k 5 9 0x56b2cd5051cbd965f95e6191b638a88eaa349daab9) (br 92 (k 7 15 0x55c59ce51b3544b8fe12f4ccfcb3388b33a95a46d4b610c25845fce5961bc9fd865e5b8a3104656a8cb2dc9930cd7354ea5ad2f4a8611bc8f1fd5a0aaa3a9924d9a5fb2c9fcbcb73543fab4e351030b55574be7e27f57998d5174612b636b08b30a33f2b67246cd54bc3eb34e22949520d04334a32ea723884796e4b97657b34c730cfa3554a3552b31) (k 6 13 0x1132c28eb224fd574551b49f02337922b4c2354f216e91b34b39c9c46385b95e9d31c8f184956695a26ccd6ad445d96e579666388baecaf23cc746d9b21)))))))))
(br 137 (k 5 11 0x90ac691b5515064ce6429525cb55673325c5c952559665ea8cad) (br 133 (br 102 (br 141 (k 5 10 0x505722e5a2909425ddb49ca7aa0d8c4dec29293d4c8c643abf59152bba7f3b) (br 146 (k 4 9 0x2f542388f24492268c5523) (k 7 15 0x24c2c24e98e90a652648d333d906459761a2b0a42993248942ce45c93a3448fae4892a67250a8c1464bcfd335ca6e23eb9638a1528c719c975b86393b5535c4ea6ea12e576cb09b509524e5335c9925b98ed5))) (br 107 (k 4 7 0xa8a8268cf44ba1c2ed9657a366a9a321) (br 142 (k 6 13 0x156b99fb541c57250accbb1aac73246a97664d844a9463467acb4946a992689972d27a6a93f48da25499339) (k 7 15 0xa568adcbb2f45bb24658d19c84fec2abaa2cb4b450c6c65b442dd2ac912e51a3699b56b2b91422cd335c8972669eae49b6584cd572ce42ba8f29ea94b95d97a2b4ab26c9125a9995a5b8b31e6ae8da94bd2ae8da72b9638bb26d3d4842eeb34fcb790abd922ac9b32d5756d254e5a33b)))) (k 6 12 0xb713939906c1b2c5dd4c93a3e9b0a9b2e4eab0bb4e65eb325e18eb99892f6ba4e0bb52a0d632aebd923539dc6c65b0c9084ed973f4544859727b593f49e5e1aeb92a63723)))))))
(br 144
(br 130
(br 96 (k 7 12 0x1873913342d665f8348f24ca94c36594e67c046595e7f8cb4dd9a59a245284c94644d859a67a841cc835798e5f8959cc8324ea5d0d56335462acb728c57a9c1a6b2a5618a2a84a32ac4dd4534932a514a42b0d962ac8f33616d1) (br 156 (k 4 7 0x224b71765f98644ac499262cd) (k 7 15 0x30ca72cc1a294cbcc77d8d14c66685a8c2c65e2ecaf669a263a644349558828daea52cc972c5324bc8314a5395ec324d4326ca32ad0b6890b35caf2ecbf5084c94694a16d166adc23cab4a5120a349c7d44a953a35c9b0815da4e9992ea5508434812ae76a513352a2aa126d274c89966851b1d2914a25d36b72ac5196e55b0da2cb)))
(br 128
(br 81 (k 6 11 0x6a8d52254a4dcc4919f61a2c185a8aaf05a9674b97a662ec9aad4d12ddf6286cb2de3e196d54352991b5c6397e608bea3f0b52c4cc8daaff0cba5a724e529919f67f8cb3ee3e52c4f4e52999976c3) (br 93 (k 6 10 0x4b9669392f33ccb52a649d0b732c4ba64af62a8416663a949cbfc9b4c96eb5052addae599362ccaf26d326197eb102d2cd323e8a15799e65986c1) (br 97 (k 5 11 0x24f2f14a5599e234a56894ec114a29493274bf2cd16ab8ab24c9d3f8a52cd2999b2c3995eb7) (br 101 (k 7 14 0x5b5af4ac44a456a4e93e5f89350d562ad2327cfb2727610691ced574b8b325cc12dd1621cab5358e31cab2476517f0d4f64e5646918268d268aa50b593aae42d8e48cc75f96e9b0b326c875a93e1668b4fc975298a5596ed7) (k 7 15 0x4ccecbf4c47fa62d52bc7fb1cd71aa6298e60a5e7f9af230b72cdaa2dda22bcb3628c52cd820b36a89b47d6e928b329582ff63c2c2bce69f824c8363bfd3195a6e8b892afe73a58344d75798f0ba1a4e58cb72c641c2cb7a4f439d966ab1665a8d15ba4a9797e0b12adfe57a7ab32fc5b8992dc9f578bf52b458226692aaea68bf19c7f49e5e5bbfc4ca72871494e52960a4aaf628b52ddaefb)))))
(br 134
(br 100 (br 101 (k 5 9 0x975997e4890f1d16a5d97e9b1425a98a5dc9cc3) (br 106 (k 6 11 0x14b0af52d66b485792e9ea3ab39fa470b49c398c2246af42c4690e4596ab3a58af2c4912d64f131234da271b) (k 6 15 0x10b0974e54b7fa6e4fcbb4dd272769fa4f397da862cc3e83eacd6324d5e0fab31ed373950e1629ab4abc9749e2691a645d91f2f18e3d9771b1fe8f8974fe164ed3118eb37da36b7))) (k 7 13 0x236b70935a892b315ec512748d3b6a96ebf13257a36bb292132b52dcab4d8ca5fb2c8da264db3c13b4bd237f94ab36384a90a599464cb5d7628cb7618b7122996297e50ca32acc72cd232fc1856a59c4daab1))
(br 125
(br 96
(br 137 (k 7 14 0x10aaf49cff5152946c132af9484fabdfe8d8a7abd1b55c974552755b44c323c535234789da5aaf28ca730dfea2a36cd0a5c947d28a47a859f61d7b57ac623eae296af27cbf4a66614547abc9f2fd2993a36c9) (br 141 (k 5 12 0x98a4a9eb24995394d4bd6e65b34314c947d25344e698a6651a46ff0689a47daca7a3c932a5) (k 7 15 0x535595b561285254c414e832ecd128691b155e4dd9a3454b1714959d6153da23454249d3792a6229cb330ca38fbfc559926391e314c7a282da732bd45b0a852515ec511f448b32acaf62b1cd17f868bfd22528810af5098aff3459b0b)))
(br 104 (k 7 13 0x12645936af35cc518aab25255962619238e98e31c8f2ae1648d174fd1f1570b9ca8c9aa52a6a564cca38fa3aa18ab31ca345616b715698a168bb2d2f1fe4c47fa8a66d34a55b89726c3a93294addae6598a25d391cd571b) (br 100 (br 91 (k 4 8 0xf7314d99b1b474b32970b) (br 101 (k 2 2 0x2ccc3) (br 141 (k 3 4 0x23a4daec7b) (k 6 15 0x16653a25173149383fd5e59a148f15e4fa625888f52d673349e261455991eaf2c4a7019e769b2bd59515665891ec72ee162bcbf2ee2f2522f2f)))) (k 7 15 0x235415a64acd2ccb50d792966bb30cbf07f986b39297ec708d4788f5398e5996a46d7d525ae4bd865fa2446eb2448c74ca5444d175064a97a363896ec5057a956e295492dd6a0caa324c9b132a713234a62a4aec11a891949b92abd9a5f84cd85494945fb359614e5d9569932c4badd8aa1))))
(br 137 (k 8 15 0x334d11662bd56c158c19b4518aab608ab275334b08f5796660ccc304d7598d135d563fd0c559365a9666b8651f5494f48ab4495578b62bcce26ca727a4a9a2cfb0ebdabd63398fe22c92a7ab335e66d527a11560aaca7275a24f5665a88966a8c2aea11f48f578971cc7f16b4ed6355c9768abd562bc999cd1525d666189313353d4298a7ab30e68aa6c324b54d9ae99d2daa2624ab553d518a32628a8ab2cd7b9dabd2b1266b8578b6c935cc51cd66304b14ad8635d4733928a716a5293b55d4b515826baae36ff) (br 138 (k 6 12 0x1836b26258b1cbf0993d9177b35c58b0c5093260aec68c8c2acffa784ad32bca856922539b092a344b12247fb069233468b5c2dccd31cd734666a0bfe4b0b) (br 139 (k 5 7 0xc54f465a247b24a62a3e9ea5ca529e9ea8a514d56694ac1) (br 133 (br 104 (k 7 13 0x146659a4cd06750c8f5795651996891463fcd7a69ec538b73551b559464e4cd65cfc5791e5593350ca35b93b3fcb72c5aa2dcb147e36264672ad96a5156a5a72428831169c90aa5abccb9d99a58d3353dfec118e959fe8ea9e6b99723) (k 8 15 0x4a91ec71ae52aecd53345791655966c514d244af25d8a8d857912c52ce4a51847a3655a952517648b15962676f25d4b16f25585aa29c4ca4abb2bc4c91257b159aa114ea1a3665895a9e732eccb20c934b93925d572ec2558e4b9255dbfc3fe4aa1996912871d0ff5648f53d45929254f5aaaf5993d1aaaf2449ca36ff3367e354c532d1b91b246a98ea1ac2628ab50d125167a14355a8a59b14515423ea7ad5a786553c8b4ac50d842ce4a16657acaa2a86c2c90b357a244ed3392a3ec729e958a4b1d4f4fd332bd661e5494ad76c57f94f3149298aff4882eca332a56a1224a2cf41febb2053244b1450a8acb66866a854ac1)) (k 7 14 0xa4dad4b4ac2d69cd35412837b99acc2dcd731d0649a46256c53344ce4ac94f4a54c450932b126698b0576264d11124c9a32b35d3d2629ea568318e931455058a68a7b63559254c53d51c6c9ca5e5198668a46959314f6371d)))))))))
(br 148
(br 128
(k 7 14 0x93d2c579766ba624e64efb48d2b1766ba4e98a5691ccc0cb61a76a1a5745a594b9693b4c67e93c7c65a7618a5f9aa264d563beccb47c6b9969dc8e7e32d3b1fe8fa473fa5aae50d394bd5793c349daaea192765a7e549434fd278fa6705)
(br 134
(k 6 10 0x4e5572648f2dc9da4689b3c56a7247b14d528240aa29884c686cb5352f2aa1e8f2d593840a82fb32ca0cee72b90c324d1f2cd6e6593232c5c95e54b564e0c738d848150672c9)
(br 130
(k 6 11 0x95996ad22428e667db44a928aa1a7e93c7c4c5a2aa9572a2a2d2c689325696667ccd27a1855da267b04adb097b4cc9749e5f13)
(br 127 (br 138 (k 5 10 0x112a0a8d2f56a622ad7ec71f6a593691a36539560ca998a2c14bd1b89b44505a2a9) (br 137 (br 141 (k 4 10 0xc51575149ab4556c12f44d92ec9334a3146d7) (k 6 15 0x18256abca3125579262b5866b84951eaba8697b24a92b4d72e5663354733266a193251d2c668c560a5f2d)) (br 142 (k 6 13 0x13199a568db244796ed711b64a449d2a226cb3649ae992568d91b5cb14cd18aa4aa42ae36999317d986d1) (k 7 15 0x14b123a59f6a349c2964ba8cbb6397a28c8b2ac52e8643a5e5da6691b15822ba9c92ea31464baacbb6b84f546b9668c526cbd2ecb7304cd548ab48c549733d16e639564da552f335a229c9b17260b1cb997299aed931b)))) (br 138 (k 5 8 0xc349d130914cd1b89a4ed5089cc6c2475138da9a9cb4468aaaa492aa9) (br 137 (k 6 13 0xc15852528649543a2d2c3d93a56952324b9304c55985cb04d1244bd518c10a7d3582d132452d6764c955e6bccc2ad8215a5cafcd76aa5f2708b245824a9725e92e568c1628c52f556518b92f5af1b) (k 7 15 0x192af2ec5db5d31155a1adeada5ea5c9c68a8695a5e133cfa865f5dc7321eb229cbd324a5a5e51ae487989362acbb26e4e2ecbca56aaac298ae45c9364c4a95bb45af1b0a3173318da4e61a771f0a2a829e8db1bad8a0c6d2e989671d)))))))
(br 128
(br 147 (k 7 12 0x83297539d926a1b2c56996c31aa4c53fa393f9d95b4fd3197bec50cbb9595352c9ea9697d0d962629360c8350d637d9554f5394c667172862fd96196d52aa98cbe1b2309d25c8727aa526d966b99e32d3954d3b50e1b0505ca1a989124cdac82d0d254e5971f) (br 139 (k 7 12 0x12342ca1a7691abc6b99e4ad256595358ca3b7aec52946988a35c952176b94ee724ecbb57d5c4acfbb18a535ea628abba189ca3e9eae4a52bcbb42d4691d2c9897a608a2a766babe165fa5627a44932a526267d3151ae49ea8a9894a6297ad717e5cced960a53985ccf5354e6762e662cb35d7733) (br 134 (k 5 12 0xff514bf52e7e9dbec9cc2c514d7859969da7f1f27692cbd311665a98a27acb495aea7a7723) (br 130 (k 6 13 0xaba66cb0935cb1c85a5e988a6d152f32d0b6393117232e5e684a95a69b4550e960e6c327ca329aa2b1cb328acb4ec65cc6669fc7c515574cd9707) (br 131 (k 6 15 0x4ccbb27acb2664d85d96655b14d17f86aa724c912b320cd127e932ac9b28cbb57c9485865cc4d13fd4628cd55793b29f0b28c9db2e6723) (br 145 (k 6 14 0xff19630cd7b1a629dccc972720fb51937397f9254e52f4ac9b98b1c4ec68b5cff9cd2c4e52598aee25ec77f9af2d1af3f0968b32d4b19cb1c569aab927292a5ac12f49fb44c57f99652daf0b) (br 143 (k 7 15 0xcb0ad65acd0b26e4e9fe8b04e54965d14a3d8cb34c4ffa594b4b4a5b45f64e54b4b4d185a8c50d257fa5e2c4a34bd4b50d2b30e724e662186a1d2c51df6a9a16a1a8c95cbc85a56b1a2b1c6b9165689792a5abfd634c58e4bcc71cc56d2d8630d262b4b1b1ca2a62b19ae68b0d46958b4a72a4d156325e3fced31658b314b51bfd632953b4c5f7331755c933b39621fe76988cb2c5af3f) (k 6 11 0x1fe4db0e9ba8ac713d5c92252d5c9ecfc65ccc344c531d5e6b87b15ab4a7ab3176c11a289166439469ece5fe18eff35caf1a539a2c941a2d75164b2d))))))))
(br 104
(br 130 (k 7 15 0x14545d0b4dd354b5794552725e1965a9ea642ad2f3fe4e8aa7e22aa32bd511468fd2cc751465a8727bc91720e60a5f13b48a34cd171829793351c4d3f25f275ccc432df6a5a66147314ccad89a56a2a7e4c51393a175912f50d4b286519f7334fe3e8393328d0b18698b2d078a9354cc28d7255c1c992b52f89d24147450c17fa62a1ccd3f8fa0e2633332d0b8a860952a1c7d594be4f41) (br 125 (br 138 (br 156 (k 6 15 0x4c926af304a92c4b716f810a6b366696a2e9fa6e959374f14663a9ec303293a42db58110562618b12dd9ad7055588c3a58b730cc16697eff15e548cd4cc7531) (k 7 15 0x3342ae366a90ea923ea7ac3692664cd2b4dd5357d615ad822642fd4a328ba3a8f24c912c1a68d722c51afcc131cb76a85bb351d30d97491822fdaa65889a669b513068982fed2d546cc16251246cc13c86aac69331)) (k 7 12 0x1232969381eed2a6a473957c5d1f0c655897ae569a69279cc6ca48a55169a55d4b4cd27a18b92065e2fdaa8dc4c294978da1625ea331caf49e929185ba5e89a5d23a883dc6d3b42c2652f2fdfe8da772325d179cc742dca0ae4c98daa23267228caf0b93069a8b9571b52414b4d6090a2e5aa8dc4d4796a7f31)) (br 127 (k 7 11 0x11312599a970b2174921689a373d048e4b1b4d91b49556474ab61d0483a46608c72dc838e9364755661ce44cc9b46e1655986898999ec974fd2341e3b3511b4d84e64b1b4ad56475873108eccd2327266a4c8da0c9b8594b2fd564bc54aaa274b12fd4ba48755367298ccd861828dcc52f5462715) (br 137 (k 6 10 0x56c6b4ac7325d1b296304b13592d456b68da8c51a2c4b525ab9358a8a8a932d26aa6c56962e4c52c636ab0cd2864d49b48e92af9685593615f49565472da5857d24b928e670b) (k 8 15 0x17267cb51d1726694a1329fade3a67c6c5c9aa4c5398da2e294bf2b62a1464f97ecd09966adcad928a32fcb78eb2c52e565789532cc514b254a348cc498a9651962b9294aca969d963398daac46c57b1e724f46293657ce6b2564afa0a9246d336b91b4e6762ea9ec6c714cd2d584a198e91a564f67e99d4451a7abdaae2f8da1933d9f88718acd838c52a6473915d1cca964546aca7a9cd263a26647d5541d239ca82cd2724dd3cd74764a2aabcce54113f4d5395793932e674f0b72be931d16266b5e2b0b)))))
(br 100
(br 134 (k 7 14 0x32c58ac33f0bb509632716e12e39a6ccb13d5c8cab09694daed138d8535234d98e659771ba58fb46e7e32c65b564f3110b9faae23f3fa5891a7a58931aca8a9b27a2ee76a2ab2b924a9ec7637410b77da96a1a3e5985dae4a58d658a6c67a1e3613ab921d2710e5fa6d964951f46d1d858b732d8739) (br 150 (k 7 14 0xbb9da562633324d2b32e4a26c9752ccb91c1d2747c26cbb98a724c5594e5725663a669314e4226a6a0a469b7fc6c8d90649a6691997172624d98652d3346e0f132c213e53c4d821fe57b025ccf4304b99dd644a972cda0aa21ff3d474545415cb36730b) (br 152 (k 7 15 0x515274bc4d89350c4dadcc72edf665c6caf53d511aa9e9414f5958d90ea88ff656729f99e9dc7457a4f1704289da86a3bece666ccc42d5ca2aa642d2c9749d1b92c4c16e67c6d3629a9dccd4b1271b5d88da459646e2613d335765b93d48d9689c6caf5449da8659cfe3b07) (br 156 (k 6 10 0x11d0b157923668892c2a8cf5598ec2c5a4c148ccf9297317276668a1a376121691a4b515063b070fa2fc9b1519e9625facc59a66bb30e4a26d4130d72ff) (br 154 (k 3 4 0x10b1868ea4f49) (br 160 (k 6 12 0xa2a4e4da460e6974fcc150d237fc6caf08da1dfe9d99f1d0cd5b857b05575454b50d232ce4b0b13b8e84ee7b1d8d95ea5a6707) (k 6 15 0x4ed477dccd51b7aae4ba9693c4d3f1ff1d1629e96f4ce261f49ba5a3b0b02fcb11f5febb24ccb998cb2ee3b07)))))))
(br 152
(br 96
(br 130 (k 5 10 0xb911250972fb4acbb13744b0c2e4878b92f5863e585372ae2acb15632d1238b3c5ca2ac7) (br 127 (k 6 15 0x99a24b989a7e8fa468da8c5fb1c273338a8a325eae9f85ae2b3354d5b25d434ed2363accab2ecc30a595f2d8991f31d3f59976c5) (k 7 13 0x26e5cb34d519a529723352792c6c2949f65956518a3a0966a3824572cb2ce4628cab2cc51976cd2be4b0713b515492772d5596617e891e4b913b448e224e8916459922589a64ad530df713052c6d3765a5614b2c5235328d56578cb2bd765984ccab49e8f5924b495e5391ab177d8565496a99f474be2715)))
(br 80 (k 6 13 0x57adcbb2fcbd20acd31418a6b99b414ed138d9fea886ac1e7e41c83b54bf0ab83a9ec58692f4acbb52d1f23e86b2c15d3365c9d3f35e0ab9) (br 72 (k 6 12 0x8dda4792d45664a65254c541c35489ac8f30d41418aff8d8cd32cc74bc62bfe3a8b896b551b4be260b765cb4bd196cd166c5838504b58daa293b543c9c61a41e0ab9) (br 92 (br 130 (k 5 9 0x2665d92e317274ce3e49e1acb1338ba1a89a8c28d334fe3eb721b07) (br 134 (br 160 (k 3 6 0x37e9d96f1b4fd1d) (k 7 15 0x11b49cbb31c23c6a944ea27aac92e513689321c6244ca33891b41ca344939355024aad41033d644a6a556ba5093288c23550244ab23d0a38d96e2769ec6d2349c24ca38da4e918f69b1dd965f8a1c6d2724c8dc8d8e24cbb48d13629e446d575453f127122cec996f1b6a864e371d45e7369)) (k 7 14 0x564da99a4628cbb2f4ab35cc57fc6c4dd3966a5e26691a8d1b314af16ec7246972edff1d0a32be5b1728a0cd99a96fb515aa938ff8da5f131665d8999471b147232471d65851b2d7a474a352d235f85ac6d4b4fd332bdaa4b53f4cd1b2468ba3acb2ed9b07))) (k 6 15 0x112b09371b11e5ba5e225aa8da562c89cbecd53892b150bb9297e6ac5c6698b1319a62c1c63a2635d76214b76197e46d8a236136439fe899cad591505ab0d0c7519152550d5ba0f05)))))
(br 96 (br 130 (k 5 15 0x2f34b4fedac29453353fb0aaa33d429ec7c65c9d07454266b91f6cd33e2e18eb92be168ace551) (k 7 15 0x92c6c95a7a2b2b4b34af5264b0b0b35c8af629aa9299f0723619ab4c6e4a9e92585bec85a368b917556b250d559da9e14f0b146cb928589466a99b0b2ed2312585a6691c5d5e939234ed1f49492a9f0b22eaf7d98630c892fcb91725f856d65672fe4a8db1c0b15995e5399b25859728db55ff390cb2b692b0959928cd85a0e17e496c249455ab455afd8eff19642ccb92aaacd0ad7db0e7315)) (br 130 (k 4 8 0x13f27e99b1cd70a32ed33659af1749c58a830d) (br 134 (k 6 14 0xb524f7d18a790fb2fcc331512658a35dd2e9f83b936971d72283a048f86b98e62aee9741cb3c88971b4bf13240b54c32ceaa49efab121656636978ad8fd0430cfb4ee3a50e4f51) (br 88 (k 0 0 0x0) (k 7 15 0x141ada471d0b0aa2a0d8d9a9dab20bedc5025b923a88e33d5049ead25a6c2a0b35598ec2cb4aa2a6a471723e334d747e4693881505618d896ad2c88bf2464ba7f515a6da811845f986712b6b4d845f8bfb6956b0d063aff2ce2f3413e9662b297c758a5e97e5a4a1a46a4cb48dd845da5b51286b69459b07)))))))))))))
(br 102
(br 147
(br 124
(br 96 (k 4 6 0x6d8a34e586d11fe8fa266db146d976b9) (br 141 (k 6 9 0x5366a8ede5290955d85caecaf7d852abcdb89cc4ba94a2bd2a4788fdd4655cc647d9315d9b6c509f262a0ce51d579b6d1) (k 6 15 0x2c69fcc52147d1d4b45263aff08b26e266d9925d9f690a3a8b8bb7fa2a3ecc747cbc3ecc54acbb8ba3f39)))
(br 130
(br 101 (k 7 15 0x125554264a1566a69ba8a63cc413e459324b9765198ac192ce43e931449324dcff31d8a102a2cc42c9fec530a691fe9950c852905952a2a988b111ea531292af47f93abf30d4230c329feb1448ff23cc71242c91258a75294cc64a19194c5374bd4349458943554184ca8cb1232a5286bd2fd3e1158ca4337204ff514c7958ead11823452b98a5225c99cc47b8c8a194699cc4d14662eb9) (k 7 13 0xa095294c4c98c5d211ae679f655483619195dcbc2ec893141ed434657649ae49b36d3236ca906d264a97daa6619b7191f65d9b6a1c854739119265395887fd447fc8423e3341132b15095331e6244da3251293ecbf33d461726b2848317292942a322c97142af6d84bca568a452555498cac92aab396189893294a847fa52c513598ae576c1))
(br 137
(k 5 10 0x6a8af4be371906bb551b8ca6ab92aa92a8e48b048c8d78db44579ae61b2492a8b21)
(br 127
(br 141 (br 93 (k 4 9 0xa32c5962557250c64c14e529) (k 6 15 0x247194d5155898a5a8935ca5260b2c97172629625298245a7c27eb12e4c78c89aae4a994982a3126418a130546af)) (br 143 (k 5 11 0x129ad92152a2a50c8722d82cb296a9a8699a8c16a8f28c51b05152948b6592ee318251996c3) (br 138 (k 6 12 0x13e27ea3965431909f5e97e63b44b5ac4196bb27e92c114960a8ca9976a3cbcd509fc65217d9a24866725) (br 140 (br 106 (k 5 11 0x11250a8c9727ca532448d967dac4a931c9d8f6af) (br 146 (k 5 10 0x58b66a330d835cc61cad53256b9b8c6591632cbf719f73b) (k 6 15 0x31cbb14a449224c93e2d8fe294a15e98e284915d82d10cc75c957276a558b2c2952365aa632dc6a32eec68b134491506aa3290b39))) (k 4 8 0x13d48427ca130ca565b44419c65d986c926729)))))
(br 138 (k 6 14 0x4951b0cb589365195e48d3a6394148e36063535aeb131dab192a45252555682c124b2129a9b88355c752448ecdd4531d965053129a91c6636d1) (br 141 (br 142 (k 2 2 0x344c9) (k 6 15 0x4ca8257cc4a0a72d12a45db049f8b58f6cdaeee18c894abbc1a8c93a6849d36b2091b7b076356e4697c653527260a3325)) (br 142 (k 4 9 0x1213253925e9ca4a2e49d284a52a4c931dab19) (br 143 (k 2 3 0xc74e4d5) (br 140 (k 7 15 0x133855d5554e42c4bf2ed964ce4b6f155254bb2969a2667228d3392b1c536aa267559792fba94d0de4d9d44519672b90d71648b58858d514fc312756254b5c7551811e4ea8c936bac4a5658a0912a31652b274a52857e648a528d8ed5) (k 4 8 0x14649a469ccc49cb4464c942a4c9a293b21))))))))))
(br 141
(br 124
(br 98
(k 7 13 0x1624c93e2d89f5d94f2b47c8ea7295890e152b5dc5c25c955a982529625b93e2736328a5ad0c9accd7707139b18bba18a727e46a9b6c8ea524c8499172b27d554756e165634749f1ec8331a7322d4e4ad9e57c4c16f3533e564ad5b5daaa28b2113550ec295d44d18e8771945bcac890e62c50eb1d84af34672fb)
(br 104
(br 99 (k 4 9 0x9920c18d294895e21532b7294b9115418b2b1) (br 87 (k 5 9 0x9326caa94e49a264da0c1264720d466d9369f099aa8a2968993cc74514a37daaa4da6e989b739) (k 8 15 0x41a3aa52c41f69719d0629463264e6b744c7b113244a55b9624ea2c2656e44d624e94a9306d10a4aa45455b889add7a4e94a515629b091a664196c971828b658914da7c3044556e9fb88bd265173042f517258e69fb18b18e69faa8b7294bd2c4ce2c4c19c839a266b65c89ccd0611594932b72963aa30b95145b92e914d818d295ba2e4c91a914e44ca2b1d51a9c2644cac56e4988d132b14f93a529461323addd6344d3b538369471944d72264a5274b928d82db)))
(br 92
(br 140 (br 154 (k 4 7 0x33e8258dd471095bab32c0d8458ac34d) (br 74 (k 4 9 0x47aab5106a10882248c6d56c2b6d04aacc491) (k 6 15 0x16d09da8275b199224471439c9664a94b69b5514d16235aaed42647d2c6aba5071534eb954dca69414ed4daae1445282c48e2b0a9a65))) (br 150 (k 6 9 0x5d428ceb45594b5122952824894d25455b295d6754d56d415a8491c54da2cc49bb52614bb7f9f61ecbb36e5656d755453755) (br 148 (k 5 8 0xa087a46dd4655153510e15275256f2304315d69b55) (k 7 15 0x58448d455d16d6d435c6abaa6ad42da1ad455d5356b8529a752cac28b5144c9a6a54b0a563292b3eeb6194e35505b47d4898f794c5614695b1c6aa245515a8fb19c712dc9b2ed0764cd4b096a6498541c64aaa715854d98d14a1a3eb098222449584811c49198d041c6aac89020cac8dcc9b4ad07a8832aaa6498446992329c411495c18ea28c21afa764ca06c216f51576631d))))
(br 140
(br 101 (k 6 10 0x136245324cd3eaaadc245321c4415ea94a31552956e51b1c4553538aea428712553214b313ecf2bb1225b62a5290a27c9144899c5521574a5214cab1) (k 8 15 0x294451d5354548526a294a333ca939af62ea464d54d0745894a9ad554e710854898e5e962649945062a328ea9a90a7d1226795e29491538ea4f8b72f4db33e5612232adcbd2c4a764a24246aa3a8bd4f86dadc8b3ec9b33cbd9583512685554651d5928f0aba665187148992892ae999924894791146499369f5b8a35e9552823c9329f5789328c4ec83235323c885489cc4c88548ef44c8f248e4448a7d7695))
(br 68
(br 139 (k 4 10 0x4ad1d6599e53946b5254a515f85) (br 131 (k 4 8 0x1366d946d2ad4b2a54a514735) (k 6 15 0x2dcbd2d48b2bccf1228e96aa315e5896adb0952963e9ba6a18e578b69b2f4b129c9510ab56492214ba6a6d2d4d4cf959438e848ad672fb)))
(br 62
(br 152 (k 6 15 0x1269b4891a4a93e4cadca30634a5224c97aa7204235075b99ec913932865a290a9aac45b99658b1c649064f89f89a0eaf) (k 2 2 0x20499))
(br 74 (br 176 (k 5 9 0x6653727e9bc554d505294d42891a40b32c6a423899331) (br 182 (k 4 11 0x5a94751635214c8f248b3a4869b31) (br 188 (k 4 5 0x1c438a529953495a2f31) (k 6 15 0x5c65ac4b228eab29aa827125ac8b0240a529926a94b034d026d7699204915a8bb4f8bb518b29c49927d4a5387129d921f72b1dc9b2a646947075b83991e99176792457a2055f31)))) (br 101 (k 3 4 0x28cb11625ec1cfb) (br 71 (k 3 7 0x4cadca3324cf2f4c7) (br 65 (k 4 6 0x25e9fa9cc714553c1c5e9b713) (k 5 15 0x635ba44a321c8126448902c92f4a5146b1176cf31d230b721d224c9925e962a7)))))))))))
(br 131
(br 140 (k 8 15 0xaf32c57b24b913b4952941a7e9b93e2c4ff2e6726484ccc461224b9262a8a8498a7ea8ab2b1272d1c69b49b93525a9cac755171aad46760735d9977338e7e0ce9b1729a9cc4e56e8326250ab635b2d3fa9a4427cb124458b246444732e764b66aa6aedc61733b4f4a6cc537b1829ccf64ae2b1a6ea619248cec8b89d5c0a12649faaac69cabdc62dc9f294a12e4b16593b277594a450cd5773326a99abe9f8ea1ff3f4893d4d58d5fd3e2af314b491246acccec648d33155216476317247bfd319c89b2c4b91feb1a8576a3) (br 148 (br 100 (k 5 7 0xb648a9c284b9488e32ab43ab9254c4b999aec54eae07b3b4e5229b) (k 7 15 0x4d4aacc4b0a62554fb251229ca4a8915e53b148e9314f4f24ad71545612e3794f48e8f33118a65c885bb2c7b13abb26d1a18b614f65ab92460f335354a3246f2316c263cb93156113f7955433d229593e8727582a11366453da29aa8a92aaa94236d8aa914e4f95515e6da7ca2aef3913f5b9731d518b92a4c13144cabdc60e68ea8cb92dd96d1)) (br 152 (br 138 (k 5 9 0x44c5c519b7532b24cc894de2eb12f2a14d51d22eb5857c2ea68ea6ad1) (br 142 (k 5 8 0x2dd57314cb13f5ab3e50d3f5471a50d13ab8b5614752553551ae45b95e5a85794f4344eaec9) (k 7 15 0x179225590c8dc4812f562dc8b1aa93339132ac9559cb445da669cb249da464495728eb29c95750c4f2dd7f22eaca9a9daec26cbb28d8f66d7fc396e9f29a99a872b2ca62ce57226651d65792e5396893322644eae9b20c2f4b553b8d932d))) (br 100 (k 3 4 0x17699c94b9) (k 7 15 0x628e23287a288fa468208e332cb27d1c4c5aaa5b254f42f3634ee5aa2b12216a99ff159c9399a8992a462ce63a2aab398b392264a24a8ea648e93b96ce6c2654c551495c944ce4aa2ce49ccd4496731dacb441c4891f4c592851ce428e732568a7ab130abaa6a6744d194566c2a8b153d3449a8e34f56a51cb672b9)))))
(br 125
(br 140
(br 93 (k 6 12 0x4594649b2c7d26c9c9954ad394c52d5869a2553997a644c99eb919ec90afa94a324c8d2f4976590a4cd32a1) (br 156 (k 6 11 0x2429316e5798f532ceafa8ccaae24ca2aaf99e31d21a6db4b0aa6afab68a99f81282a68544914854e99d9d6f9194d506b7631aa42a2b31) (br 149 (k 5 11 0x5b58d5318d625c97aa72a658d5190aae99adc99916cf106458f654e66c7) (br 100 (br 77 (k 4 11 0xa69aaaacc5254f5354bc7b33d23) (k 6 15 0x1ec4ccf6af08f1ec8d264a75793a4a9528b07b2648557a4c57916d70ba44889aa649d5e9ab7172c714e2a52663916cf)) (k 7 15 0xc2a888238ae44d96ed125ea913191a5a9aabe8f92357cafd06662dca52bca709930b32a8ac497aa6aa83246aea4299ab298a5a9a858a1c97a2696a6a9d5e6aa4fd2d4cd35cd9313fd235655113b55c684c94a58b2ccf31efe2aabaa43414b4aacd6c6910994d8f62a699a5c43932a6a8ca9a6d62458b1658b1234a12a491aa699a655e06b51a27574cd535b8a31ec45194d52c699cd572d7)))))
(br 144 (br 100 (k 7 15 0x4f5350a79eb22264c1274a7c286a2a8ea2bc9d2c4a74e66a29c8992691a6d6a8914e5d87b11d89923315b952951514fecaa292a9aa844a98e6b942539625d883282b72ed829f99e0a744d34a5a6e9b45e632513d156ca3aa6a2469b29d6a1134d4d64a0cac12645da144ce9b254d54361) (br 84 (k 5 8 0x29445c9352b447d0e2952844194e638c72bd393d982c5) (br 156 (k 4 8 0x29a60b147d2be4ca9a224995aa8b31494d1) (k 7 15 0x3d97665a8491142c1262d115e5a84c5af9d3153d245254ad624749116ed72c52b68982892c6b99826888bac4d1305137916e5894260a4a24aa130495182d1ac9a42da53a4a62b5c7f936bb16a62a4ab2af297caca1aa31d5096d4f4553147fc95620a250a94551d495315a299)))) (k 8 15 0x2f2d74488fd052345d524c9174d48fbfcd716e57d8c5b903459cb44589a205eb0522509ae892c559a0a6b310aa98a95ac2acae53d9c8894e412a5ed35234c8bb5792b48e66b99889112398b5d2b0bd6ba574116f47ec698ce5a32d17125c992835fb099e4d95b13323454578c5528549727518d6f41132266468ace5a228ca1294cb31d3912a6ab32a089baaa6a346a22b6d5aea72b998c74449552b244d058215e7fb05359cc945c89e90acf57e820b1488b7512267fa3b8d5ecc751491a6a67a7f399284cadc9ad449ae342bd0ab0d75391124dac22445b31d33a88b8a6d235868a9cc9662c9)))
(br 137
(k 5 10 0x1154945b93a549425cca45bc65211a25c9628ca42af12d4a53d4d52f8c94d90982a3)
(br 133
(br 140
(br 93 (k 6 9 0x99a849f242589724dd434d2ceaaaa659e66324b9556be9bcc429cb93998b4ecff65a733f29a5193f535394dd3235d6315) (br 81 (k 6 13 0xdab92a438c9d589525c5334fd6e2c571224a157a0c5055b91a4292a6296a6a48d319993524733b1a4457912589355c9529f2aabc8d62e4cb555fe8f8aed54853566339) (br 92 (k 5 11 0x27cda5e952579d4451a23d96e65266638e24cd6f3516e648b748a54649aed5) (k 7 15 0xf6a727c648875089f12a8b2469b13ee324d323392155d333d8a9285aaaf0d541850b555e0b699a0d0a08953b55924893e15ea727db626daeb113e4893629db6bd132549225889338ca92c592c71426895712333a7c871229313d622c4a525c9b63b2c22ccbb7a3e53515aba6e9f93f59d6b58d370a59d923734191520d3f55cc7a989520c9fb2e6619258953712a6aca6463d3526b7))))
(br 144
(k 7 13 0x992c35932539071b15829fde44e58a4adb42b262d3535b19238e9ae9cb444cb522c53fbc8bb6091d35d523467248d434fc53b05933d09f246c62a53d3467250dae64c7c68959624a11ae48ac4628ea48b05121825d94bacb32a111ad12c5321948d14d4f56aa29aab1346722ec9b1424492a8d2969f92691a877f0fb3d64cc4508bb11aa0ce4539c6c9608acd0d51516622254a35e9b25)
(br 138
(k 6 10 0x344b09123c932ac8e3609595e5424a863d0459d4baa9429918f791e45454bbe95131e5aaace5a331)
(br 142 (k 6 10 0x2952527f41125a8c8cbc94348c97b08d145e7a92ce444955235323ca724ed4109e5b9a3512c2a8e3462ce5722e543310af29cb52de6257e82c9) (br 152 (br 150 (br 104 (k 4 6 0x2b29c972a317242cccc7) (br 96 (k 4 5 0x6a94aa34cc27cbb5c99345) (br 82 (k 0 0 0x0) (br 92 (k 6 15 0x28b894e5b950438a722bed2995453549eaf2b5189452d59d0edc4a29a55154140e64aa9aa62a8bad09927cc940e14354b5b8b5a2c3531b657b8f32590f63571eada829514648a8abd) (k 5 8 0x16e9b254a74f42dcaf31d36539f44f95e53a24e3))))) (k 6 12 0x5e9c6b0ae268ce49cd64555a5235a2992728928aa1272c12669c8a9a6d6138e8a514539133946afec9)) (k 6 11 0xaca82d117135d555048968c9448e4a9fb244ba9a5be46648a36086594347d4e4d58ac9b04d126ea29932392a7f39))))))
(br 93 (k 7 12 0x13328e525cb04b12524a51d50972c924a4ca5224aa1648a12952a2652962c8539242529633d172ca8861426d32c47147399f8736449f24ca33d89f4b8a12449f2c54a1f4952829aa84b18a850a4c63d4eb719) (br 81 (br 96 (k 3 5 0x27e73252e475) (k 6 15 0x25b3d5553f47d4d1231ed3f25cd727d7212ab94484aae5221f46f47c8f2f4c75488fa5e9ac54a525e9aa83231af3f588af35d431908cc8d4d4fd724554554ca423c7d588b18f9422864b21)) (k 6 14 0x8b1ac5b1cc935b93e20c63c8c47a4d63191268fa4a8ca8445532589422654a2958e27d7ad116e4f94262ca412719474d14a5122528cb1e462de7eb916239916c1))))))))
(br 138
(br 124
(br 140 (k 5 9 0x58d3f31c959f65dd5c28d3389936959b628d772f1234bd57519299992e48d3363976cb) (br 74 (k 5 7 0x15e51b456d1865dd844ce26959b65dcbc489a2cb) (br 104 (k 6 15 0x23a3aabcbf36c29b3352d4747df6959366da26b70fb4fd1747e72a315e5f94e29d8647d1351b045198f2f1325e87323c39ccc8b31d4a4d8c7588ff23d3e47d46cb) (k 4 8 0x2c4388c758b2c0fa32a34792d5622650339))))
(br 131
(br 104 (k 7 14 0x95a16718e3a5a2c262a6d4ec697a2e276162c68ecfd2f2a5c64c5638986dce4408ca71a8b3152696a315344db6398f641916958b7659c69709722c5b9cd9613a39b2cb751a2627ca97188ca929c8eeb4a2c5496ca361ccc4dc20e629c8ca8c93aa3859294e43fa6651a7c83475c62b73344d86af) (br 96 (k 7 13 0xa98434d65689a843785790c6f929f495af2b6a4a891423eb124089127d474ada96651238c8f356b24ad1354d4b4d69211ebd20459146a14c93336d2b44e53310591b66199695a26622fa46a5b313eaaa42d2b54e4b39) (br 148 (k 5 8 0x51c99d542657a5396e9125e1329ba62a1999b6bb13361aa630caf71936959b6a9) (br 156 (k 4 8 0x8123c245315e8daa48db58c64859b6a9) (k 7 15 0x4acc4266af29cbf4f95b26b335da845796e27d426108327cbb509a45f8ea5b93336d76710e32ee62a88bb509e4418ea4fa24518bba8d7a4b94e5d8a88fa6d16532911332bdaa4091e28d3330ccb36c7f9b6bb8cac448a8ea7a6e89a5e42e66a9)))))
(br 130
(br 96 (br 104 (k 5 15 0x2424aef289040a6e48d848f4cd574be6296a9a90a64a91474acc3899fe65a5f29) (k 5 9 0x485554c6b211f214c861cad3344e5254a8490a522668f4dc8125f2998840cc529536da89)) (k 8 15 0x4cc64a9555292667f9465162685b4495a2731041a8dc699850c844cd325896f195d868a52bda8d3389cbc90858c64a91123e8a51f6323c8ff23d523fd32a8b456f4d29229abaaed338c845a852d4c8f2132a4a8479988fa28512256b7a9699a8652524959f699c653158839ccc58986a317a97162c768b2c6390228cca2c28f6557753c813fd12274c723d773fc25755134891627d5e94753642a49fe998c82dec6daaee7fc64a8aef554a55339))
(br 125
(br 104 (k 7 15 0x146a924cd736c154988d48c8f2750f31d4cabc8fb0c274c751ac44cd5e5886bac4af519868f33a9b8ff4c863d252154519a693744c99d37123fefe1ff4946551ba8af31ca3b5838892a52c444a447fa64a9b09332668fa5c4cabca39cadc998832dd4628d7e6185b9873920d5ec114a5f98e13b3328d7a6196e1468312d62cb) (br 96 (k 6 15 0xcb3950451c96b22c0a9f39a4a42891330dca34858153e72a08acb02a2ce54192b0ab69f49cd5428daaa29332bd1e294995f9973117695922246822f4a4d1d4145e62a1) (br 84 (k 5 8 0x18ea315e8f18eb723211f199ca2425d6e638b2d5254a1) (br 80 (k 6 11 0x224bf30c5d9ae95c945da6628eff54d334ae4b19057bfc8f8cd04494bb51932b1233311331652b2fe32d5) (k 7 15 0xa318eb71461c5169faa2d529ec2ac2cb095d45331e5393885db5a32d7a3692a71c08af3085e9c461b0a624e44588b2c896cb29c9b4ac0fad523c9d5192e57b5c4daed620ea714c4418a3a38972bdae958d74ad1e63ac51226a5ea8c32b2c36a6ab71962c83adc6729948c645053f4dd2b92b0ab0ada9888f176cb09aa75965924644d1f7fa642c6723aa566ba2431c8f9ca4a4ca463321)))))
(br 133 (br 96 (k 6 11 0x11314552eb2bcc9492d04a0d44256992a6a22a682d11416056592adabcac339081b09c69b9aa38d17ac871a6ea14b5323ca4a2a6bf88951df4bfe448d09951cb67331) (br 104 (k 6 9 0x2aaaf22d3307557962c72aa38e9ebca3a204e331e62a30a399d5e2728125a50a74e35189163c9422e660fa989cea6329314758e1173f44d4b4ccc77fadc3f85ea746538cb1518b7274a32c58ecb) (br 84 (k 3 6 0x2aa5b9466ac64a1) (br 80 (br 152 (k 3 6 0x71c657f2c48cb5525) (k 6 15 0x2f66a92a6ebb25d338c9335f96a58b2c8ca46a2a66aa8bb5155192a8c106af29cd74ae326597e5ab5426e99b2e3341)) (k 7 15 0x59cd71aa408d5539ae31d9731133550af28d3615e4b946d55395535d316589b32ca75b8538c45d8cebd1b498aaa2eca52f4b16589b38ca7928af6a96438c9b90962989f4a8a4298a553216e3893253996b13c89cc84714c428daa579fe63ac5122dc4d94e3ea652319))))) (k 8 15 0x1628b25d6e5fcccaf2429c895555259488b1ed538ca8c28c50b0666b18286677b5acf616e60cceb6a98a3a3aa35bd5b2be262aaa4b05392de96c31aa284918c89c8e244b55522bcc34bc7b6888f47c7d554539472528453a4582e30aaa928ba5aa61626097a5acfe464642f4c32fe3260a52b7c8c58d4d570a1a4aaa4ad2d464658ecb2424be5214f4be52a0b0666505299292a588cb25ea4a7292a529909165a5e92cde32bb))))))
(br 153
(br 144
(br 124 (k 4 9 0x9ccf4aba86b798a60c4d174c44deaeb0a5f19) (br 127 (k 7 12 0x12528c8e9772f27a68ce4d524a979aaa518a15f253554213eb735d474bd396891f30ce32ed934d16e85a3b3f48c9a85dda42861671b253947e4a1769593ea11f428e4a89b6892c4e9230cfb38da213294a92bb47d1338d8ac1) (k 7 15 0xcb4e452676acc94b0a732f125488c127498df5379c97632d4d50d254e4565399bb05299594758d3997860d35434bd258fc145d93a9bc5d1d1824d64a11f615bc4c65a6a9ca3267d6b92889142994e460b24a9152b2a729a8d79292a224c92a5428ca76c216e5f93a9c95e51b4495976b12a4c9638991f5692544cad3314f44ab25392a492c65ab0b)))
(br 124 (k 6 9 0x659554d5f6618990bb511c5a117ad197c6432cc99199e554834d4c96197695c1c979ae28ca522cbb304b565a4717) (br 127 (k 3 4 0x47d4932482a3b29) (br 130 (k 5 11 0x28f4911345d1f98ae48fa4b59545412a417695c5d43172a2a571347d259891fa0b0529) (br 125 (k 6 9 0x68c4d234944c52f5cc751f2a45c8e2a884aae52223cb9356624bcd55492b35d2f68c642455589a4a91a3ec1) (br 137 (k 5 10 0x60a624cd548327cc958d2b0b741d726895264a32516830b) (br 143 (k 0 0 0x0) (br 139 (k 5 9 0x2634d1594c53e232cb33d22b19294648552d769599307) (k 7 15 0xb4cc52362549264bb2a4b93252b4a460a0e2e69a20eb995a869294d4952b35ca912598d653b6899228f2ba0c2c4c56916faaa56b1b2ec24fd5928cd5aba4a2eca342cc31a26b1aa718e3549a355122d09a27d23c3568e9dcc60f192629ba3232541ab9aa344a9326871d)))))))))
(br 156
(br 144
(br 124
(k 1 1 0x117)
(br 130 (br 84 (k 3 4 0xb729b1914d8c9f4c5) (br 96 (k 4 6 0x8f4dd4d51447a6e7fc9447a52c5) (br 88 (k 6 15 0x38c8f3fd1369028dc6af98f0b4dd2f4aefac692b51eca1467d22cafa2cc428dc66b98b3f0da449459898b4d) (k 4 10 0x19d645b56244be76659b67da577d29b8d4955d)))) (br 127 (k 4 7 0x324d14949e92b4ee4a48e6b1929663c7d1d) (br 148 (k 0 0 0x0) (br 140 (k 5 12 0x35cfb4944c8fac6afa4693a9aa4a494ca64952d5) (k 6 15 0x5149d4dc60aca6381268ab12d662b08538e22cb064a28a71b058a24ae331c9d44860c952208d44b04c5644b54c8595aaa2cc49aa2431e86718cb25649522c4a931462a6a92b1c92a75a30b))))))
(br 130 (k 5 9 0xe2619472545c8bb145da6263a7e15e51cc5498bae4a4aa529) (br 124 (k 4 9 0x98a76959965dc5d1d47cff) (br 127 (k 6 9 0x42d292471d18f1f1358fa3b492568fd5491aa294a3f3d15731e168fc949fa0ea684cc94655553548aa319) (br 125 (k 6 13 0x2873f4dc2ed72579264c546548a368c5c9fa2e9dc8d252b28bc7cad92e91a628bc7448aa268a6319) (br 139 (k 5 9 0x975348faf2b1b042a6a3b195e9da569bcc417685d8d3b71a4707) (br 140 (k 5 9 0x1630bb71b2647ac6be9733b1c6356c68e8bb6ba630b) (br 142 (k 5 15 0x1029aabb6110733e869fa6e91dc55150462b44b28c5689716acc5491a2a4aa529292c9) (k 7 12 0x2c22e54657d8d3b14b31e626b871ae4c1163566ae5acfc26cb75c99298b1c4c47b4d5075c982bb95c2c1a2e32667695a463052335c63cc61648c44b3240c2d93254a458d31519594fd7ba5868d8d313258f1f)))))))))
(br 159
(br 144 (br 124 (k 3 7 0x4f54a9a96f1950cc1) (k 8 15 0x3555705bd34c338c21d42295aecb3565614d5852f41935b1aec57b8e7691c654b1225d87fd35435149d5b862a844ccc53d0a550922588b79ac645bb459614a628ca3891361256d10c971a9ea2cf450dc6a2cc582245474ac64cf4649f44752d4c993311522a4bf508ea536564b593196ac2c48c8313b43176a31224f576cb858b12fc4caecd712b5adfe638ffa0a6a9dc942ecc97fcbe32fb01ce32bb286a313aa2becc3978719b67dc65690bb9d9ae49a8695a3e7d9b6991f6a19b6a392863a86a2c2cbb5b8a1932b4a5251d13611a244db47d9b685b15314958305)) (br 130 (k 3 4 0x4c54949529) (br 133 (k 6 9 0x2ec99196d09a3571a34d163b093768c1c958c738b542ed7268992608e328cb54ad45838d130569a1cc48f992a6aaf41) (br 125 (k 3 6 0x29a979aa92c6523) (br 143 (k 0 0 0x0) (k 6 15 0x4ac38d2b7fc644ae62a4a52122c58d665916e330cb0a62bb36ca31a2b0d6e330713b4acd18ca62a0c9523))))))
(br 162
(br 144 (k 6 12 0x68d24a911ec904ba9b4b31e3eff1466aa4a24a5bb25f7131254ad823058a1c6c114b92cc42bd31609aa4ba85236493d315530b11a326c133d4db08fa3055294a9298c147fa3ab08a1c4e62f9) (k 7 15 0x11f415251824897282ca46290228cc7216aba2e48d47839431f60a8110757976639648ba0e82af5722ecc7b491741d5f416933129252caf8ba5292857a52bac1e3a8f8c12c695a97078998e4bd432d25492fa4c4d29292a595f1782b441733185a3a8bb244c6965790724ccb28d238b8d18e9fef9))
(br 165
(br 144 (br 124 (k 2 3 0x11345d31) (br 127 (k 6 11 0x44c7330cbb1c66195e5d98aa4b04a30a3528a3524c52ed82ab93b3ed3da6a46cb27aa4996d518228d4a4b91fa6a472f) (k 7 15 0x978cb4bc50aecfb3992b5c52931caf2ed86252bb47e8647ca11624b976cb2a5c630c719872f3ed468bc152313e3a97650ce3928e3275825b850d93314f5256ac2c264d7324a928daa4e9252449f325c626a9d7da5313))) (k 7 15 0x83ae48bde55931c8ba267d9af49060ae4e33562697a3e9192585923525ff41068b2d258f84acd15cc8e0e41d43494d5898d532d257d9073554349616112ac972e19769120e2e60aa355d83310a196b3185a268b8af2ee0ec90a6ae4c1324b7898a19af134be0a8bca448e2e48cff4de0ef9))
(br 144
(br 99
(br 124 (k 3 6 0x47d374bd2347543) (k 7 15 0xc94952b18529535b199651c7d232628fa4615e5bb4491246b12a68e3a849a86b72fcb508949a4671ac4a99584ed33195d8d548d930b0a948e86659aa64c742ecc3959f658c839da46ff07d5d862a949758902488911c7470fb5b9865f9632b6895305))
(br 93 (br 133 (k 5 7 0x99304b1324264c99292a296329d0a555e76a698258e56ff) (k 6 15 0x18a98898926a190271a654925f29508a11f563050b1b8e5e6d9639593553df719474f904653264d3420c918c962a53e4c19d8c138e6e8e830ef6b9cbdf629a7ccbca6b2d2530656ff)) (br 87 (br 177 (k 6 15 0x23cff4dc38e16479f27fa0a9ba2ec10305c6aca8c8532499274b785a6e89a2f430952869da849ea6a96c6616d5) (k 6 9 0x42cff4dc5bd37325f62de17430b7a74e3859fe1933b3fd377dc943fcf94168e3ecff42d92c10a125464c95191ae3a9928ed5c9edee16d5)) (br 81 (br 183 (k 5 10 0x51e6296a830b44d172171f0992a6167da9242e267cd0ca1a2f57) (br 177 (k 6 15 0x1f28c898a928182a5f6123c0995897f3125cc185a3a8c8c18b8b133cb532e5e89b8c6598297bfc4f465254a946616d5) (k 4 9 0x28f0b3e5053ecd71714761694d0c94c5d2f))) (k 5 10 0x12b1252de1682a6ccb20adb24c29c9f32e167fb8c5b98313)))))
(br 99
(br 130 (k 3 5 0x11f55d2f49529) (br 124 (k 2 3 0x11f4f519) (k 6 15 0x51ccb354a349448c7c5292e4892550d4d48da24486ac65524657255d4d49682534d516f5a68692b441d4c52d5965184ad235bd96992bca35a686b9988a1adcd564c2d29064d35775a4918ca52ff)))
(br 93 (k 7 13 0x1078b8e3959f6277078e88ba56b985cc52920e2630b14a4bbfc2ab3b36ec6ad947074cc644966297a92949074be3a0e358e76ada17078c84c4b952463b18e32d6b695a17078b9194750b305fec9051cc56f4ee2e4ea527f8a3155a8cbd074c632f9) (br 87 (br 177 (k 5 9 0x11305ccc6166191944dc7070c9898c98bb041471368a0e5498264d0c505724c632d5) (k 7 15 0xd54dd0710545d825b9aa50d5b838c1355071c67d96c1316e8b1b9252dcd541c936917220eb926662aca92a0a5260a327ca8c496767f89b27ca33fd0589905719b650d3730517495f64dd5134481304c950617571927cad435d5551d1d565496891d45d05949921c707494d18c9f37b)) (br 81 (br 183 (k 6 12 0x8ea0eb9565491aa992a2bca92acb4489a0ea3c65413e483b06539f2a0952b50305f74389aa654e2ea3a1757) (br 189 (k 6 15 0x286aa9af132871d3fcfb4655351d2f45c8c982a0c2cf91f682a9241cd54be326091342d1da091945df363) (br 195 (k 6 12 0x1b689a631d83a0a7d99692d0d0b1075c8b954cd54c9051075c93331565a222f05a49fe44d174bd078ca8250df363) (k 8 15 0xb90675ccc4839ff491a3411c6a92267fa5e83c6445d0541e62a4a82c123e8caa68bbe451d0750e624bda28c91954d177c9fc41e628c9a27c96a971f6a3a0a71aa67fa0ea1883a5f5b3fc8ca86a095235da260bee2622f193054185d5c50d41565a228e71c1cd550e6241d2f8c91945cfb7c8506b6305f7132830babeac858fb20f31524ff23e97c64899fe97d047dbe6c79f105a6a0ea18fb286a6cc559525a228f0b44cff3ee323fd5345df23ecff41d4312fad9fe345f71323260c2eaf93)))) (k 6 13 0x1174bd254750536c4a56e2ddf6929831338c19248b8c8b4acdb5393e65c1c839b6f93fc173510e39dd8471a46330b))))))))))))))
(br 138
(br 96
(br 124
(br 104 (k 7 14 0xfa5097a4286db5b552e2bcdf4b797e29285412aa0e89ab685255561136822552d144954628d0e25ca32bdb65fa5f2724e274a1438ba3c9b60ad3ee928fa4a48c9d4551b0c99a469292748d2f246c64d5412fd7f4f85c5612049fa0ccd294bd5a1ec8322cfb36e8e19cbf1f450afb7995c4c5b448a72a393e6b21e962b57f58c9f51e269797eff) (br 80 (k 6 12 0x1e493c4d2108d9225aa8cfb2ae261ac08f56923138da8c8322d0e2428b2eca361b3cb3a5e9097e15aa322c9f2ec4fc6dfe488ff4ce9e4cd2128d86cb) (br 62 (k 7 14 0xc8dc5395648d4d4d4ca490a26a58a091aad1fea7ce461a4747638b32b5b644d9e0ae4cbfd97250cb95894a354156ac7790c3058a8c874bd5a5fbfd8e0ae4cbfc51b0d962b5b612356b6e2605d53d5b1367d54619567d927515b65399e30c52d5356bfd9749) (k 7 15 0x1476597e7198e5398630ccf48d1461d3c2b31b6598e53bfc23cb32fdb7131c66d9765fc9c4391f89847cfb2754659956ff30c5664abf9232ae92a3c9d8e4ac7da575908f57a371309128e3e7dc9db614653d372091fba8ae48e92ff65828c83439871311f2767ab47185997edb38e2616655ab4bf2ea208aea4b2ce329c8f7f85691e5fc964e71))))
(br 127
(br 93
(k 5 11 0x242a1494ad0bf519c65988dca549262858f64f94b215054242d1b38e4a2f5412955acb)
(br 86
(br 104 (k 4 6 0x82ca482d846193ea929689d2424487a5a5f39) (br 148 (k 5 9 0x46cfb41491ab6a59f68d956dd15661b8c91a967da36cb) (k 7 15 0x8b54d66375f685956167333ed2561ce4792a416db897ac74d4672fe72c49536112f6eaaa928fb46d0b9cd64272a32bd27439025e91a61b8c2377128c638aebd4d672cb13329655ce5ba2ccc32ad8e28d3f216c730252ab34165a2749)))
(br 79
(k 6 11 0x51942af2fca71464b95eabaccab2630b0fb579275f94e2aeb1c4cfb49d1b55b448d9661a53149546cb16e53946578a32bd66d5)
(br 72
(br 110 (k 6 9 0x4c428f8998a64b8aba9ad648915682a8eacaab411663c90e8294628cb32ad1b5ea6a1574b4bda339) (br 104 (br 156 (k 4 9 0xaf2f4874bc9732c9d29cab) (br 148 (k 3 5 0x44c8741482d5547) (k 5 15 0x2e27d354aa8f282a4a90a645e58513d655751321d05b8ac29aa8e92a4289))) (k 7 12 0x4cb2c4e52965c9492e1422596b1de47124a2c8e24c53944b54264fabca529c851aa6bfa8eb344b1c6aa5232ce323ca7354e232cd558d13610cb3e8e21f58f55121586e2aa91b495792e294cc563107948b355658a3cc5aaa1)))
(br 156 (br 51 (k 5 11 0x18e8b06acccdd47df64c61647a8c3750b5195e5f91e68b8c6e9c668952c314658a625a9a2cb) (br 37 (k 5 10 0x44b54cb31c710a26a97edd133485127d3441e5a2a90af46d4e558dd584d15492e59) (br 30 (k 6 10 0x24a8db2c25ebf9882ccc4faaa9211664ac70fad50625c4511a5b9a49811f66a5e8ab46cfb2cb745f8f297a42d1) (br 23 (k 5 11 0x92a62b316655a367db74375463ed66d538ccb344a90ab38c615fc774c91b4e8af46d4e59) (br 16 (k 6 9 0x16662d52628db2c46885a66bf98b1d550b32517a4c5a11a6926066a30cab46cfb2cb743ea42978cb2ad7ed1) (k 7 15 0xbf63996525aa8925a46a42264694b48d989f555123b397e354c338e43250f28286230298dc5b9684511a69246e6a5eb7471996619565393ad107d68aa496855986c732e6238aaa17a3db8cc32acfb46dba48c8dd65674864a10e35d2ca0c84bf4bda259242388d529e59132968b2b314655afdba156bf2a5a213)))))) (k 7 14 0xbf52d1328a374cb194d1b6a62515025252546865cc5451a26950ca4590d1526621bb3132ca1344816a652991835d56748513a48fb52d5b44ccb948999f685b45521f4c71cc8f17e6e98ea30bf2854647beca5aa6ad9f663b0c85b2cce26f3148489d24a90b12948f459866599cb3471213468f63))))))
(br 133
(br 137 (k 6 12 0x24a4b6af414cd310ad58d574ad5620ea64ea66d1098932d14895a95b8c55d5e283615357d2754599b6ca2a469a906ac8aca934798899cc55948a56d5) (br 87 (br 167 (k 5 7 0x58c91262bcce4409aa9b8a3245575592171b44bb) (br 152 (k 7 15 0x89265591125f892accbf6391b4ddc66a87197ec73e8a5a8cbf4cd2168ce452d5b54e7228e377f1124c9aaac88917e99a42d19cd8cc2ac283855946c75f94e5087d284ab6a88959490ce54956da347105689c6831b659a7cbb) (k 4 7 0x63c9456d849c98e909c749354a1))) (br 152 (k 7 15 0x267491e55914f45ec699a368318f2b27cbb11b6e8fa234b51a2a79e49f0f2692ed2bbc8a336d2127d2b27e9aa6ead843aef7158e965868e4d52da0e24b68ca929893e9aa8bf2428cd131d33a59b658a0bb917abca42aeea51216a591aa4504d449bb5d0ba5291a2e2d51e48d22eb438e4b212a735ac8638a336d2d495aa891b65399671196639f4bd2046d87990b467291) (k 3 4 0x48511524a9))))
(br 130
(k 8 14 0x17320c97ccd2b22294a5e2cc4ae72acb74cf1f695b1cd198a44949295e5ba4e459b08ad13459aa939554ca2529cb756132d1222662176bca4f2b1ba4a6aa98ccca932d4215a42ca453a2456aa5a2c3155196b21973153c6d986a968959262993454256a941ba8328d3f4cd277d899bed661525dcdd394cd8615afb63856cdd171f6aa95b276dabc55d07989574bd612c297ca4b08f297cc5ba4c59e131bca24a8a64a929630cadaba0e97ca5a313)
(br 131
(br 137 (k 6 14 0x147a4cd4958d136e8f311ba569552b4dd4952d4d6b22ae41aa6a7889a5dc4969bb63556f236e9254d052f166998ab33d4638c8b2ad5e5152d155a9d053556d334ae3729) (br 87 (k 5 9 0xa588b2ad4643a6ee32ccc3252262a358da26aab31b) (k 7 15 0x24ab09a254d054944428d3338e924cca3ac9374c9534ccb30e3a58cb344e3518a3d2cc5a6f534adb64ae5e732a62c6665f176598cb5187d344896d963632a6b3953a596226b1b1b75352d4751ddd221672f4fca0a6a94c6d2b2533343cc452cbb5ad534ce634f0e34bcb136d1638d3333cb10eedb5d9634fcbb19e275965dccd46c3)))
(br 137 (br 86 (k 4 7 0x4a44a55e48b755133c948f2d1) (br 170 (k 4 9 0x1595b5451f51b94a62dd17ecf) (k 7 15 0x2cc57e9693a9e732940ddb8af2d5448d2297615b531496529124a8da8359266bfa9e93a0caba375353523068942a51f41f512aca4682292d11f56da6d8c5351f496962526dd84cf16ed137452cc468e244796e51a932553666262a4ccca4c96ae374db24abf30e4f47))) (br 97 (k 6 10 0x14f212c4db52ca68d147a5255c9c90962938b1a4edb2c646af1624ae42c717555549b1a9e51c91a52912b64e4e4919d4ad8fa8c252a0c85592c4a349dbabb) (br 87 (br 109 (k 5 8 0x7d3749127c54a52ad2724e62f312669fd645f95b27) (k 6 15 0x39ae641a7e91a67211aca2a8cb12829fd652715d486c3310ab515274c5464dd3349d319097ed1129345224cd254fd1b48d594c67224e8d2955ac7)) (k 7 13 0x524a9344ad17e51a422c5212fc2916692bc8f222e2f5e5374853232cdd2a699d2cb329639a9e8ba8c518994a53999b6c1121c8d3852f6b24ca72b14852331055d46a5d25a29295aac8d1909179888928359264acd1d234a52327)))))))))
(br 90
(br 124 (br 80 (k 6 10 0x237615263a1228ea2c56a3aa325e8e9f690aed1b7f8959fe91a668b266a361b2c28cb38e847a4e8b2eca3618a33ec6b2ccc389922cf) (k 7 15 0xc333c245fe61b2c4c8994bd394893427288a9adb618db5f889a3b1b4acfb2ccc3226916789b186872fd8e08736e3a9130c7965ab450488a055b490c736d41446c236cb6a9e8eb2e9236e1a890c34359e30cbb6d8914b4793fd4f091aaac244c759695)) (br 136 (k 7 14 0xa52bcd728418eb7a663aa285dc74af509af4918e16658926c75f891659aa2ecbf509af3118e5f9aedd091605596189ba72dd15355142d49baacd25ae134655554a4dd2d4e63a2868a2963c92a8915edb4e4448e24aac432cf21c4d2186d744a845f9ba679b646a6662fb1965f9aa6792b8ea9ea28bb4accf5298657c1c4c9125095a2844d36c892b69305) (br 84 (k 4 9 0xe344daa5b92397c346aa8495216dd) (br 156 (k 7 15 0x61c34dd11e5197d48549634639af9d2346a1470b41eda197631975330ca38697d5256d0d7af8a24c90e8b95328cc3caa8b0d20aaa11b86b54c32ec3fd4699986d731cca3fd3354cbf36cc7388fb3fdbb31) (br 76 (k 5 8 0x11d42d2b085bfd7642e3acb33c6d98e958bd4f84c4a365bfcdb5d922b1) (br 144 (k 7 15 0x1e5693749506596e6a9a4dd42d0db4885a1ad52dc79aca8432ec2a6895a8e6ba9aa13750d6ad241af0d3fdaa42882a849543549b09492569a97964a4a04978b295886d348537542890cb1e4dd2e90a388a15b8a11e5aa91) (k 6 12 0x254dd1aa4bd1b4fcaf6b8d72c9996065641ccb214c28851042d2971286b5522890d721471449e44359651a5e5b8632564fa1cab6a8612443492448a26c3590869c5962ea0e35d2b27dab49)))))))
(br 99
(br 124
(br 142 (k 5 10 0x28b4a42a048925e51a449791f5197ed125e5f88dcbd5928cbf56d548da66a915b49) (br 86 (br 97 (k 4 5 0x246b113a549c75924e88a46a3) (k 6 15 0x8338c9b0824195e7188fb8e96a9886a8d3655a8e5d8a6a8df69991191c9c2ed339782a66687ac92354e96204a924454aec9d51841956871c45d9569d2cd6232d7eff)) (k 6 15 0x7d01164abca8d2f3e89a38a329124e61a241128cb2cbf7f98693ac44897610e44a44bb58a948689a44aa4122a3a949d2c68a4e4912ad477f98651e4ed1)))
(br 104 (br 133 (k 5 10 0x9524439a67474ac5892339131645464aaea9ca4228d335fc744993f54d4b918fb24e66ff) (k 7 15 0x6b2c54b04aab4b165c8d3315a5bb0cab057ccc569aa65d2d0e2bc99a468dc74c30692a55a41a9727122429329ccc54615b4d252cb23b1b297314a88caa24cab52b4e53158899986b5ae691ce52b908d532c93a8d7efb12148ca351586579212fca346e3a98c4415afba684658655a62b7959c625656b0d4547d2738e224ad4797833a949b2b5453fd9705)) (br 136 (k 6 12 0x15a44a92929bac31395652b2fd5aa49bb1d0c32bd626ecc456a63450bf28d5a6e8b1376622a531a2c2c24e912655a2b4591c552a4a6249dbb05) (br 88 (k 7 15 0x1228dc9c48d4d30e4efb2bc57c150b26a8f92f4d6364fe162649adc646ff06a971c4a242bd1b44da469264265968da5f194888ca46aa3552f21b1b418b0b2d254bc65a1b1b30d7630e573113f47d2f46cb897b237f9862ccbf11e91266872365fabcc398ce46189151616919257d90b24cfbbf8fb41899a96ff514af30d239c82fdff331337fa630b30d7642e5721) (k 7 15 0x9c9024892346d2f5694a42dba2b5aaff0bf2b5f686a0a6e9ab2711b20a5fce495cbd7a4e48321d2f4adab3111b28c711f43755a8d96e892fc95524d57d923869398284e6368597191bfc7d9ab270fb56b0e32a907fc650d245ab21)))))
(br 110 (k 6 13 0xf29cab421a88c6d0b518fb42c58d3aa2c156e4455a30d4583ac45b946978a4cdcac8d753d3194cace346c4a656a5c1d0b8892158a848ea4e58a42a9) (br 88 (br 109 (k 5 9 0x12746c2f499978d78da2f0d444444b76b94a57c2d07) (br 97 (k 4 8 0xad156a2c452728cff4bd33) (k 7 15 0x4142960fc34574d90d48cc482a2327106485265193141d3749d2f46d4b4c9311f6832ccf95ea0aff2b242cff415711570d2f4599ca9226f0b4bc97a7eab92f3fd471b0fb2ad272b0bd4ea369bcce3221695a9699b2d2f29699adc99a8e423ec20517b08bd7fa8b3328a55cadf242ccb4ac51c6e22d714a989febf))) (k 7 13 0x2372f7fa0acb07133d223c86b3135cc30ff4365e3ee4e829b667a6428539679ae6daa44fca152cfb46dfe32c25666b76b99e61be48699e5f94946cfb435ae6d859b5c41db6c32fccf20e5fb8e22658db3fd3244495a66c32fc88b8ccb5084ad0b82b5cbf1465fb2cdb1226d99e998c827561998ab95b5c95b0cbf25e8e8a5246568db6ce314b3ec3ca4b1b7f8ff5850d6bb2df2ad))))))
(br 99
(br 141
(br 127
(br 81 (k 7 14 0xf9048932dd7caf4951baa509d2ee72ad35498a3a24e4ba44bb474799684c4eb2d1e6722327ca45514eae450d1f949f21f632a915546672a8a8a9897254ac42ed63211295ca4a6e912b18b99c9292722792e93c955ac1) (br 93 (k 6 14 0x6493a7c952589966295a2a4b13e6e63e6c6831965692a132c94d856c644ab24a93e506218f92e45cb24c753172909522556a2547d2e4ab58a4c324a94a97256a5f33) (br 85 (k 6 10 0x13d0f62b4a943a7a588874f4952c4a6554689e53d31d0c2c443c18add5b2e58d438f8b14e4d683256aaa3a3e6c660f6624331494b1caf262332b24555b9a8693) (k 8 15 0x21ae75b6ad9747c9fa86abccc21c95568875885750d335b8fe4cc7b57a0c19d0e5b843ab4b74198c2dd066b0663d8c62c4af41856ece571fd3f4ce468b07f3ca5e2dca52e4d64a92f14c86242a9c7c1f31f5b95256e0c5e9fcaf418a59679d92f4ed4bc19fc572a690e5c8ca635b91a6c2e4a6529215a9521f22b90f5bdfa4c918d64c5a39991d173394984a9275327ab390ea5a43234dc2c03ca2662b52b5f22a25abe5412a24c673192c691c8562264952c49d2942c6724eab5a213a6312c6b14c4e912529f293095988b28fa6c49add7209cab4c74354d82cb))))
(br 125
(br 142 (br 81 (k 6 13 0x14349c9e8af689514d5394f64eababf5b0872beb627b5b93abfbf15fab1a252936939aa5c9ac549325caec3550ed9b1657aaf33) (br 145 (k 5 12 0xd1a8a6e88a72a1d9d3d2bab3a872161c4f52121ddd27) (k 6 15 0x21c7f1272195e2b9273f99e7b16c2aca66b086678ccbb32c616c650d0e35a4221e7a6306b2ee6e3e64e1ac571fd312ee86832b618c7b1437ca5383b3b0e20c876ccafaf9632beaf33))) (k 8 14 0x15322c35a0c43a7b3348c88a8c889a22edf2a51361d4ad4e4bb5194328e9625c579399988712d9f218c67b12ebb26c2552233a725da8eb2b9256919465d8954854b28d2228c959767ca46a53e85896a55a450e246d110651a3c955787921c22539a5a7a4ad4c8323ea348d36273592a6a18bb4e5474b2c5733109b21e9a9aa82252b5a829aac6912b73915b58d83ba95ead1f2589724caed4629aa0a6b634dd3f41925063ad8c9c1977295944b529c197741536861525a93652cf441996b1139119ba95eadada8e4727))
(br 124 (k 8 14 0x9c8beb1d9d594863b431a3453164786e9a2a31e59117268ac45dd2e87271225a843ae4792d4d1968d19ccc4938b598c7c2b4bd2c4b91255e88f589924457345225221625cd145895a5c8ad8ed453a2aa52d654b0bba2cbc93a3aa32c5522a426d269391655a1c5794a43d2c9894a24d0f2f2aa649c6a19acb15a92f59ca8a4a62cc4adb42c6aa2359465cd371f56297c9c586b6cbaa31d08b719064993651abe730d1521628529525939592a497cb6762955514d51ab23ccb6622964319) (br 136 (k 7 14 0x1514e4b4aba52ca5d0cbfaab3fa892f8c8b150d7131aa8d652f9cc9c5693f5a4f29c9522958a294af4e56217648a4d4328c51c8d73450d29c85692ab5375323c8b54485aa6ca32ed5227b2350cbb272a35cc745d8d59ca8b3115a2b55e4d89fd555925d7f2b5392ec9c9836d247635c84de5a60a8a911724d92339136bb98854973432aa54587565559ea633f12159e875f1439ea5b5712a9ecde3b0b) (br 134 (k 7 12 0x32c226b2979629ea4d4302550e6a514eaa323a5c8932ec8350c8eb8e72c904cad54548897a76912be721f4955d89116b395c939126a197671ad593310934d88f718719269b4756e1329b5d89ca6d5e15641976518a348d371d2bc71a473b5492f48cc922464abca558c8438c8348d399d85d9235127739938589bb21324b94e66319) (br 142 (k 6 9 0xa8a6ea957451a4a9ece4ac8c29ca7a4b5395ccc457c99aca7ac927228691a7f3d585524f5613755f6489cb466321) (k 7 15 0x90b8d53090a2495589928c8ab6885a97a24d76c93453612559523214b468b04fa0955897a5a9568ca450f31155488b52a57656a94719363d916998bfac61e8975f2be671d537554c998abc4c4a5609392ee42968b12b44d95aaf64953451529c939534c92ec6052264a7228d77311c6659769ccec2ee6254d165ab9)))))))
(br 150
(br 147 (br 130 (k 5 12 0xabd8d5323ca6aeea9b2cc388a3f2b56c92bed3b) (br 136 (k 5 10 0x296e32872314b54dc62eccba18979475523cc54c543918619c74b2fe5701) (k 6 15 0x354cb12b010294852a6026ea8cbfa193b97a726ac75252aa16397b2e032319651986534834e4d560cc3495f67192f3ed394952b80862e77253edf319))) (br 136 (k 5 9 0x1532b2edf691a5ec31237da16af1a2c89bab3ac21a3855e4a1a8b612d4dd7d9f31d) (br 130 (k 5 11 0x244af2d4262996a5694a6022958a2ccc392b049894a6195ed125ea9) (br 128 (k 6 12 0x23a7914a5dad294966912bc61a3aa2b44a2a5e62aa48ea8a4ac95c2d4bab8a532e8626d4b3fcc397ad442d6e5164ac91f25155e1a4a55158632cc32cdfe216a59f74329264d34a1c8e62c1) (br 124 (k 0 0 0x0) (k 7 15 0x719433549b12264977251f54d9884952331439434cc4b22d31153471d49dcacbb5293114798a4a8ca44a9292549d4a18a5c9662c95794914a57aa4c9a28d10d1a1a8d3132468992a4a62d532e3b0b1aa9792b53c95d244ce1695c958224b0b64a3a2c695986c93ee32ff))))))
(br 153
(br 144 (br 133 (k 8 14 0x1472ec25d5d2ec82a46c658cbe1aa9ca467652c48dbd5f4fce669492a44fa24aa6c0571143306bf2b1625a9673943cc453547929474fe929e850d0aae96b392736317e9ec04a188bafb24246b1518b71ec9145d1d3f98abc688d12a5aa166993553b5b84cad4c5345964f6731d059b24a5274b10a59898ad19293929ab9d5d3f5b898a4aa493ab317e59a2daa3144e64a4e6922449798acd8217ec12a4d525546ff) (br 127 (br 93 (k 4 6 0x12526339024d330162adca3) (br 97 (k 3 4 0x2dcb3304a3) (k 6 15 0xae304f61ed5e304609ed0e13a7b4191d4b88b258c135dac2dc7b4be3f3b1a262966264c941a72252a6c049cc158215f62c04b120c80b253992a3afb4ac4bed69d9f72324c2cd8254a966a92aa3))) (k 8 14 0x9ace4cb27652c942c4c52fc659c6b52a4bb939234f4bb3eca696a91cc54a4bc52848a24aca656a68b2ca3166d58e88ea2c7b29e9aa46536628ebec9323ab338d5e18460a4a5b9476b0a9296d67b1664ad2c9ca4b2b2ed870114d3052524662404834e44ed4b25097c054acb2ee4e146b137451b44a90a52a483689ba59b05862c64c5199ca9a92becc338d5f050fb92a5e658a6cc471ad65dc9c49ce3b5a965db0e0216acb28e3af9))) (k 7 12 0x9ac0480a4aa1be4e30aea8a9bd6c659aa92da6024a5250b5295aaa1a4b017d9254e52f7cc7416ba8952b4c04f997a73232b62b72f91952aea720cb39495f67cc649da625da567d9964c4d113161a56203595a5314e596c19296a32d31405254663f05))
(br 156
(br 147
(br 130 (k 6 9 0x125304498b95553161cac92a5e4ad323daec6095b30656cb28cb5b26ad9313746ec84c1b18ad976a317673b9856a4a7b1b4dd30586fb) (br 134 (br 113 (br 157 (k 4 7 0x15ac9544b125ef955519) (k 6 15 0x61aec3c90e26b014c65e0f2ad244932f4992a54622d62aaa335b162cb2025897f28ccbb1decad99743)) (k 6 12 0x4c4398b165a873b2bc4f4b12bd5a6e91e4bd2149676c3156ab9aa479962652532ce62ff261528cab4b1374b951865d8d064c53f2ed5ba18569366e97254a8d2149586fb)) (k 7 14 0xfb56ca1ced2b27e2b6c9a8c9ad8df64a55950d86506563ece34ae42a9c0450d29659f6b5c8c5ed4356df65d99650e471d0cb28e46242cfaa25054dbaa1555146d5495f6554d5494fb4ae03191c69192f54c4c54658c8c628c35897f2b0e3acd0e0311)))
(br 127 (k 7 13 0xa63397e5bbec689014356a5b962cb2ec659aa831199faaea78c110d1f13a5a9aacb2ee7661d934fd5747c608c1ab95e9fb473b85accc9ac6aba7ea59767da8c9325651b0c4ed31b78fe4993f1976385a9723) (br 142 (k 5 9 0x3752350c9e8fa6489ecfda2346630b4bc2a53b3261650e6e97c34f9) (br 87 (k 6 15 0x20cb350d190e3a58852d68651d3f50dbdb1aba65ce3092dfc8f10d66bbe8c31d8cafdcd439d828d663ddddaf161a19c6b2a8f315368b0b043b1a9659a8635cdc50d4b3e4fb4666242cf9a2a7723) (br 97 (k 5 9 0xd1514928c12a4ea2dd6b011257dc642c4a99d8a0a4a94bed4b9ba5f0d162609bb05) (br 152 (br 72 (br 140 (k 0 0 0x0) (k 6 15 0x2972f50d2328e95a762c36f51e8616ec5214d52d545a58a5a772551732516c6314d1147659fc2c5153f85bec91be4629ba42ca34bc7753d2b60c14112b1326169ba5f0d)) (k 4 9 0x25e95a467cc04d53745ab24d1)) (k 4 8 0x1252a47da3f0d0b4b24a9275670b414f9)))))))
(br 159
(br 144
(br 97
(k 5 10 0x10d256abc4434623434bc7b12b68a1a889f27fadca312b1dd712ce0a7f992a39f2c1)
(br 127 (br 145 (k 5 8 0xb313a6889358966cb16254a9aa316153e0295b04659672f) (k 6 15 0x5994a62c94b70a3ac6b134632cb08ea7ad5534cb2ed66398cb58cb7498d551931345830b051c059685d2c24d476592532d7658e172b1662ccbb65906518c92cd3b4ac8328e4afb)) (br 87 (k 5 11 0xc2429521934358439b06622a68a9dc2d3749c42d8292a22fb) (br 142 (k 6 11 0x1972b4dd275a465c8ce304cac7434ed6e344a9324916a848976b5314d165c2c354b785a4e919c665c342a4dd3449185c44f9) (br 82 (k 6 13 0x3ec2d50580a8f0b4bc859f682cad233e47d851d9701465113e4fb91c9c91a574f0c12b2a2d0e1697a3286a0a41557495f67ccc4859f27d9663e6473b) (br 72 (br 157 (k 3 6 0x49d2b48cfb3e50b) (k 6 15 0x6296ab2c2d2f4d52546485c150d3ecf928691a567d9f288a3282c9c3e5114650593d3c7ca0a85a2345)) (k 4 9 0x1231ee0288b2c75202fb4acc9)))))))
(k 7 15 0x435190c391a571141448d2b8090a555318c9f27d894d0d4d355258685cc3451c8c43646a1aa6cb4ae2282d44405313261a8fa0a48e23451467188099258c351fa18e330d059792b54c51c8e226aaa40e35165e6ac3541808659ab0d98891a57015063a7c8a5a82cb09150597234ae2282ad452d6f47c65a53232232b809c67d92f829fec1))
(br 162
(br 144 (br 133 (k 6 11 0x2fd4a5195ec12c458852cad61495826ed64ac9ba6912b60a3b4916e629826aa22a90dd6aa863fcaf9289137582c9) (k 7 15 0x28638cd5a58a526d1d4a52738d964c4d532c5dcbd1d535299592b30cb37f892c9d377dc046598659a869d9c6534cb495f71f12358a925488fadd930d25ea694658cc328d4b2cd3b608c14a5970505dbe529629a2828c52c45654b5296691a461b11)) (k 7 13 0x1434ed2b38c26e67c0686354cb95a771d0cb4963afb3e5230f9405463e5013264a568589730165c342ab012b50da596b62c4895a3dd2cab2ee865cc60d0ca5a9ae354d96172912a4b128ef991c4454e2305))
(br 144
(br 142
(br 127 (k 4 8 0x4ad2714f91a4ecb28d572dc526472f) (br 133 (k 6 10 0x8554b74a4a7a9a8b350e762875751e565be46d514355d56b89434c9432cce39da56b70a8d0d63526469e8a53752395c4480aae629a2cb) (k 7 15 0x4f493a6e1aaab262cb30e562cc6a952a350d2b14f4bd4749d6a5f94659b2e4609b5a9665da4f2f28ccb345c7014ec6594f524618c6419665264737504177632766f432be9baaf2b88bec97946a1a6e658b322c649275ad4997a6c4c98acb918b732e7628c9ea831132df70d)))
(br 127
(k 7 15 0x6aa8c2cd222c4f9345274185898acb2dd255dcecc324a58d678f91fa5a9e0c164acd6319692a0e76fb1a3262a6a7b6b060a8e63931cc9ea8373a3941b193d506ae18291326c18c1abb24bb0c1649777358e76162a3a5c2ca5a4e1f7874197f19cb72eccb3552f20ec65dd934c527499633052561cac598b0ad70153458a0d2b65901196b12a546263014ad821163d93695a4e5f23)
(br 133
(k 8 14 0xd12d4d50a4a96abacd926893a71c94cb0bb6496a2c3474ed4b3542656a629aa86a6b430b338e8ea595938d4b3468638d439dc95233114380a3e9183068691ddc59e2c9b31a5a90a28c9e48d8c91d2e8e5d8b0d8d4351d239596360c55d7757ec72b2ec2aeaeb1977432ce76a515f80ac66485b38cd78f648d0c71dac28d3da6ad6a1d8c71ac74ba394358d475364668ce35cd4355ca1a45631614955759ac6a1b2676af)
(br 136
(k 6 13 0x584e39ba8692a451f4bc91d1c3ee96c3882b4549376c72b2ec719965c646958629bb2b82c9c436464ddf6af)
(br 124 (k 5 8 0x97a3f3b32c9da9e93952fb48c978cb4be468f9239395e49ce348d8701) (br 130 (k 6 11 0x136cb30c55ccbb1892cdd2780976fb0659827353d27b186ec9ee629aa4cc526344b12a5251bac161cac246629594d47d256195ee3) (br 128 (br 87 (k 4 6 0x38d4d14f29b3149d822873153dab23) (br 97 (k 5 8 0x1272c455952524a91e54ac11832514d51d2995adc4bd2368962a3) (br 82 (k 5 11 0x50ca3c9ca1a9aa3a4f2b1164f4a5a92a3a8731535962a53659c8cfb) (br 77 (k 5 9 0x16a54c8cfb4ac0892cd332f55cb75a8b5325ab31) (k 6 15 0x71a572f47d353ec5994628e866ac8ca194b719767da560915a97e24562cb38cfb919233ed2b2585897e5ab2d2b3ecaa4d52948cbe2c4bf2a4bb348fb4ad233984ca6a43ac495aaca92ecfb27))))) (k 6 13 0x4ed1f32c19e93b26765297695c941257da4e97a8250e469124e5792352d1c52986bb5889dc8cfb30cbb5489b1325ac9d2330c579872527697a3eb7355930d))))))))
(br 96
(k 7 12 0x32d2b0a3c95555255da1a569ac0452c7b71956918a99ac835ac71ad68b132b890e654a558a52cb116b5b0c65aac52ea29294b98cae031120228c8330d534ec2c9332b92a52196ae8f6459072b28c54b0e2305)
(br 90
(k 6 14 0xa1b2cd54be3a4bccf9a8a4aa261cbcd519743918b4c75358fc0447d2f80d04162a6973512be1b3111dac97ea0a9a48cff97be5050b4aa2cb2ee8626301546560ca48a82cb3e64711)
(br 84
(k 6 13 0x10d345052022a3015185691eb952451c04912c61a28e3f4305dc66020c380da61a82cbc7c8bb1edc628cc552c9b91a57110912c4c986a22d5)
(br 168 (br 66 (k 5 8 0xd1324b146471a4695c4458a96af414808fb8ca2286a0a9d) (br 60 (k 5 10 0x12f4963b013fcf914a6291965a9a929ab0d1aa51d3750cab2ece3869f31122305) (br 54 (k 5 11 0x12946497a4a6a82653a67ae4c98ec04f916265a9a929ab0d1325889194a67ae4c5809f295c4505) (br 48 (k 5 10 0xf92d25ca526e9f30d24b1918a6a919869f3114148ca6a25f1d49535809f232d25868d588a0a9d) (br 42 (k 5 12 0x1f7191224bd2535633013e45c9aa629f311143554f940511465725e9ba374b93e51948c3505) (br 36 (k 5 9 0x1f288c04ff0ca6ec3488a4b1941492a529a9f24d52580925868f9404b13552b88a0a9d) (k 7 15 0xdd3251907cac49dcbf4aa589497d74296327c993751cc6a91944546445629790c588b12187d050ab88a4a6aabc1aafb8ca5292a6a5745265f1d4d5258094d7c85292eb93543abe52b889013e4b1464266534d12aaaaeb114961a4460a9d20228dfe09495564b1869258ca0a3e505464c9ba93523a4ba6a9294b013e511222659624ca4b0d4153a31))))))) (k 5 11 0x1555660265959325296aa5f1d2030d10d3fe5f190c3919c6a1a0223b4348df295c4505))))))))))))
(br 96
(br 147
(br 141
(k 7 13 0x297254b55b4a4aca969ea46978a1d653f52d3d4be52325174e64a7cbeca0a5292a5e58cc94ac54ee264a6a9595952d7f3268b254a5f3131455c9424acbb4e545629454e5a31107958d560f27f23c8b658c95d90e518a19472558a5eff)
(br 137
(k 5 9 0x50d4b47efe9f1415593b631454a55e4f97ec908f324fa3894238caf33d8af916f5158b11)
(br 136
(k 5 11 0x15e51a7d634e4c32ec92986cb0bcd65654e66e534ddbecac25c9f2bd232eca56298667be549)
(br 130
(k 7 13 0x2c6af157391565197e50d3ed114328e9cb75572b112a79434c54f9c9452c539958ff15e52c052b68b0c958ca5797ebb12b55976c509130c9babc772fdba16aa2cc5295094347d2b5153728f2968895a733710eab929434cd292458adb12e4ad4b61a66518bf5db3c2ad295160250d3e9c8ab4c54547e5612e95aac95933372029d5154a58ca37f84ea8a7fa53011572b4e586cb)
(br 139
(k 5 9 0xa1b2d3348c659465f943558fa5db8c98a4a1a3452865daad29578cb2ed4afb19ef9)
(br 128
(br 97 (k 6 10 0xa11464ad42cf1625d88f5788f50d5654847d5c5ad0d42e31252d5425889d3fd46114ff1feb54d4a3558ab52a52cb0a5468a93cad2d1) (br 101 (br 82 (k 4 7 0x34a74ff2ac1ceb234a9251a8745) (br 127 (k 3 6 0x92b8d7327ca5a8d23) (br 62 (k 4 5 0x3f9464baac509563da5687) (br 57 (k 4 5 0x4baac50e76948b528e5e87) (k 6 15 0x7b4ea525591e958b42d53a55a52910bba1947451c6a2957310995a946244a355904a28ae719562aca39492ca29c694954a29c6948975597c4a68a515299a90a69))))) (br 125 (k 3 4 0xbf27cbb286aba5ed1) (k 6 15 0x354cf09dac645a3d5e3b89aa96a1aac9d2a5a26497e2ac8767b8c50d5f330d1a5af6558f621d3567a8c62aec5799e11ed533d4723))))
(k 4 9 0xe325cfb5cc9f4cc64a72b5a4ac328cd5)))))))
(br 144
(br 127
(br 106 (k 7 14 0x4cc858a4a6ea126299a468f3155e10e8b25c47abd4e2bd335fb8d1f14e4f8fe2447b3249f57c4d1b0bf9d8d617e4fc4d5e55d2310139cce169f92517f0144d162168fb8d3953c6527d2eb3149509224f9314fd2f47d33266b1accb9a9f23808abc2ce34bd3f47d1392a36a3) (br 100 (br 90 (k 4 11 0xb08af25d1321d12a78cab316ee330ccb) (br 146 (k 6 11 0x38c5dcac599863f9773326661abc7197695a5c55d664ba9e958bf2ee6671c2c1cd667196e6192e0bf59af73b4cc9757c4d1f1f65d9971b) (br 186 (k 5 11 0x29ea494f4dd493e8aa20acaac92ba2c0420ab2a294361) (br 162 (k 5 8 0xdaaf87d2fd5f31143490e330d7659a7e4b90b30d5f01) (br 58 (k 3 4 0x891c661922a1) (k 7 15 0x4d44cc469165989527d164808fa48880cc6ca652ca9689435131b29148fa16b4a5eb28478ee6596644aca8580897a72852746a4048b6d11b9892fb6957ca8b2afe3bcc4411a55903ec77c28fb0144d0a4edb69aa10c323e8da8457a368f90f65065b2aba911a4196dab2c050b6123f4920255)))))) (k 7 15 0x12b07f2a666579770147c57a8e95976c528c959c6a59231ccc358d572cd16264b12947b2cc9f5d94b1769fbec52c8d4603fdbd474e67ea31665187b1fe7e95aee160c5b1966bb28e0a0a138d474b8f8a358d238db2c58d135793910158d3999a26b77d885a0a89aae8b2bd7e538fb46c8da7f2b2c603eafa3a571355880a5c4baaca707d80a8eaf719050ee478ff332bd3f618c313e8b46d96d1)))
(br 137
(br 124 (k 5 13 0xdb11b4ccaf245b66192b719455b592a1125679256d9c446d926d9f46499f3d1477199ec5) (br 125 (k 7 15 0x24aa298add36c20da2628836d99f63163578cfa58cf8d857d35592a541998c52bca536ee29f16a5fe4a05aced2350d1e40a536f58c9496b4b2a55e042abc9f33ede54a3c9d4a66622561284dd0852d69b3d4a636c9) (k 7 15 0x2452b166c90d135444accbf459c625c9f558ff4b1492a4670fa2fb78b1ab8892a467a593119cb2314db345220e642952d55ec9eb45064f8b323d614c422d7ea1045dbd6347a968964abc3e9226e9a21a26e9524bd8cb1ded063753ea30db324195676f28d1e28d3a0e6a796b472445797ec94adab33)))
(br 97
(k 7 15 0x1569f9374a531999772b2be27529978db9ba7652ca94e494a632b99871a84a75d88f5195f010b52955e2d4a52a666a5c8c2676348933958d132cb32966da8c39a725b56328d3a9bcce031f256519338fbe424b39192295a291c055e4bd3f518a7405768f902fb09ca52dd9592b68945122af28c495babb7d9f311)
(br 87
(br 130
(k 6 9 0x14b50cbb262a7a7e2cd432c6dd9dbecc5041bee6e9f8a1bec839da8ed10fb9ba53330a5952ab6898b0b)
(br 136
(k 5 8 0x272d127c912ecdd139719b64e5aa5b4db28525a2c2cf9)
(br 124 (k 4 8 0x80bed232ec9da9e91b6ce346cc5) (br 128 (k 8 15 0x11f3b59946a1b6c6da62aca6e5197694ccc3588f418d5599765589f95cbf718a7146a12fc5fb6cc5af2d158468aacc53269e13b52d3f71842a853929e9e5fa7ad5314c99894f194bf2733d143586b2a4a7ee32a45991ec929ec5a2c2c5f9664ed92106a19b73b4cd1e4eca153e6e55a52628ab4dd295654568becca8fa4898a2fdc650db67d94a286db20cfb14b6aa8e9e1f651b0f4f52eee2de8fb686aaccfb4dd4fb185fa9ed54dc535336ab8e6323) (br 139 (k 6 14 0x4e5454c56328441ae6285252248f2fd665151b5db245d922db3149c9065193ed11222cd76558f64f96208528525b08b348e7a5fd14459073b53d9246cab2c53b628a952d391469f68885ce5b6fb) (br 133 (br 162 (k 6 13 0x27ac95242ccbf64c94324aba789891692b2479524ca2ad7e51a84e32922864a2373952e7ad5048a8e4b4f48d719f6c5) (br 167 (k 5 9 0x9c9250faa131547598916db54488fb07d3d28da2ab125315355d4b550672122a0dbe8ee3) (br 172 (k 5 11 0x12e9c977253ec5dd0ca3a964f8c927ce63554d3158d1b4b59caba4b97731) (k 7 15 0x1391a4a524a7da44bb236a1ac29e922c9266a1a7248b442654918a68ce491325aa4ed7f0d1b7d1d1e354c53455f4fe36306d1559392469da86cbb1ec3a7f4771cc44f992ae92e549778b27258491a873998931b8947246e361d7b46d0614ba3a73313ed2548898b551b6497777157346726d93e5d8b7aae8f64db4689922ee7a7d84797edb10aaea72d108d2d672d53266363)))) (k 4 9 0x4c4a128b25374c5345594a541)))))))
(br 152 (br 125 (k 6 11 0x216b519e689bb051bb2510b4bd239c92f48d93451564794e5f8a14950165851a3cbf6d861565ac8924ca93634ada2a528a3454a7d) (k 8 15 0x28a528a32cdaa47cbc5d967374cc71a6f230a3479565368a2ad014adaa38cb5896971fca7a4626696a318ab2a5a9aa8b3f25655aec28d1e6accd230b1667190b52d4699c7c48c7192f0b488226969194b0b47d2f51848a029cc2d374ad2f9f90b47e668713e3a976315254fc629926ed85970995b94e51b8c4d6c69cb45231b146a1a469980fe916dd87a1abf1b123338593346d0f171b6659764ad060cb52aee865986ec2ccb47d2f51a6650ca34cd0f05)) (br 167 (k 5 8 0x1634ec8348c859454dd9667aec197013453a6aa0b3324a549a2a3) (br 172 (k 6 13 0x42cbb46c8da0c416c24fe0244692299a28dd8c33d774312f4fcbf809a2a31765bd0542d3f41a364dd61344a597701526c613ab7a97014150b3ecbb3551b99846d966daee873b) (br 177 (k 6 15 0x2965dc2d434dd334bd2326f1f27a3a9771b45c197014e9568ba6efb2d254c1480a0a9e87dc051742d114143eee5895490b345112beb2a2f01a4d14f9) (k 6 14 0x28f014143460282aa480afe9586597658c065e91a234912365be4659f68ba165d8cf5bd173e50b23e7ca167dcfd0607ca928f6597f0151cbb356663e50b5be86404fb91a373b)))))))))
(br 127
(br 124 (k 6 13 0x286b19352b52b4ed2989aacaa90a146ad27cbb4ae6a3468a297354bca5a0842a449f10aad4acbb928a6a5ead346722b295c965acb0bb92a5ac9) (k 7 15 0x1352d4a56149ca56dd0ee959bb550a1a8ca9a46a1a66b15667289c94c51f627d46d5139176b144e4ac9044a8d590b13251250c952b6598a4e4c94adba978a36acc455996d12964591e9792e629a215f131e53e5b9451456a59b6353e9595b1315a89b755652c7311f234bd965d95d15e5cab53928a83abe4cb2d4729))
(br 133 (br 146 (k 6 12 0xd5325512eeb3977aca962f8db27cbb3255e52c9c93e5da8cdb398bb4e4fa4e50f310acce4cb3cace58a7a43ceca5) (br 157 (k 4 8 0x8798a82a5a44bb32539) (br 152 (k 6 15 0x169564af1c628c5c712bcab34b296acaa39b17a68e357f96a444497275172bf906509126898a65a7c659a21974f65aa6b556d594c551573390a55c98a539ba88aecc9) (k 4 8 0x2b4bb8893d5e52d9c9a2b91375ccd4889a2a5)))) (br 124 (br 137 (k 7 15 0x1a2b6d1421d4d56d5456a56c515e554911c47d2bc4fab4b96d94613e48d8c2bf22b193ead4ada209e4b8be3eaac4f9cc2455a3e8e62b49f68a8d9f353245c53e27d5a36eaa95992614bd9f499a776fc68a311c9f155326ae7352e8b2529668adaab94597a8711) (k 6 11 0x146d1324db2a2aea8a12b36eab453465a4bcdb41e524ae6ab91590bb659a3173ee4a09f4ae8ad12bc68d8e5aa510e409a258976649b641d2f5c82b596689b65dc954b3b)) (br 136 (k 6 10 0x374cb22451962a50afb17593cace1cd4628e5eb90a368abc44a7a245ba5689f2b5a22ad5f4bd9f13) (k 8 14 0x38cbb565413444f5c6c1ab25dca4a32962ac9f6d94628d5e2bd0e28c2ed556d98351ab291949633112b4f543a0a76566724f5611b69ecd46dab248e7b4527a6d9c6d51766da7b3b9493d1c7415645dcec71c8c356e2959772998ae40f262d6589266625c8db264a92e4a368a9428e5228c64abd2f2c66229651a5f2950439a5a57ce56314697cc57228c794bd4afb1764cc91d2c5dac41f4a1659a257a8c55a1cdb9894b59c57ac53d1568736e764f4a331454e9651963317d93b264fb3454b2517158c8315f55cac95c9555a0aa6506766493b554c91924ad3b559b651cb66227cad5bc2bc974f9459595aaaaacc92aead8ad579b65556e67b8c5693e27cad689c66ea8e5213eb1d05554bc4f4cf376e2376aa3148929ccf568a2abc73245932929aaa9713255594cc433e52266a5ca5536489718564aa74ba0c95f713)))))))
(br 127
(br 107 (k 5 9 0x284a30ab51ac699ae45298a41a5692a33211314ae425c93113b41946a58cac436a32ad94aa9) (br 98 (k 6 9 0x2424856af90208f2b5284fe4fae47ca0e484914b4a94193d27a95c852f9987cc86c607998a7b2d3e6a6c9) (br 100 (br 153 (k 4 6 0x4ac94484b14acc53d27ab9) (k 7 15 0x465251427b5a492aaaf941c54a5a4ed3d4fe42b4895a868a242a8c95074653d556e64bd3b5dca2aa36757f8659caea733f49d2bd189f9f6b9c8479262a2a72b14ac98cbf26832e44e6620834a9453ccc65a262b55167a25a4ea54b14f64a1629155e33531211f4a78c9422657363)) (k 6 11 0x4abe4ad15aa5274a10ea4a8a09b498a0e9196a724eae4519355052d14d544b74a943317ca72b51257ca7a5ca82263398cac413637a8c7198a7a57c4ca4db368c4f67e7cdcd6328d6321))))
(br 131
(br 87
(k 4 7 0x7cb1462936928a99e96350c6ba5962c9)
(br 142 (br 100 (k 4 8 0x1224293a5496a4c6ce9516b3d) (br 124 (k 5 11 0x28c4c5611c5722455a52b6ce3091295b6dd16a56ab235b2cc5) (k 5 15 0x5de869da7f396d8db6e99e6589fb6c9b4a4dd5192ab926454a842c32d4e5b66599f31))) (br 82 (k 5 7 0xc53c99e5aae492871989256e98af90db33e76aea6319) (br 92 (k 7 12 0x54e7c4353a969538b19e9b0db2c5c64a539a18b14f6673b039cee863e52d499c651ddc9c8b14e9525adb48cd8c9699e628db28e529ea1a4f46d99667c36734512a3a8f29a891a2a7228cb192629c7751b6d6a4d5c60995a922db1e49562879254b16499f31) (br 162 (k 1 1 0x131) (br 152 (k 5 14 0x71a864aab29eb24db2f44ab14a14a46d943192a226e726dac414b48b24a336e5a7d) (k 5 15 0xd6c92b4b1489522a4ad3f8da5ab8c1e5927364c8cd8c488da5ab74cf)))))))
(br 124
(br 87 (k 4 5 0x5c95adb1c656b14428f6c9) (br 82 (k 5 10 0x4653b2ca5acc42b5222e65a23b0d2e5315aa42cb27454a424f8b52761adb242c5) (k 8 15 0x32c649625aa54cf36cdd29ca126a95a228c8c94e9524665a12b2d5753531465946b598ae46497a588cb36c7b2c24e9c66ea8d734521a8c90d4a52d13a54c65733b0e2b1979284ad5b5312f2988e70d465256d8950d6b91cd9e1e4b16498b270951ac992b44ca8cdb3256a5493a0d64a946b912a3cab4a938cdd0f290b24aaa624bd3b86b6d231d15a5ca422c44c91a398a1484a32566295ad4ad25a5aae51d6589da8a8ec3525465c62e4ad1195195abd2ddba1e5214644c52a6e9428ca141e50a710934351998add929b)))
(br 125 (br 100 (k 6 11 0x2dc7132c9948cc54549c0932fa16622d69a938914c88e9268567a6c8e9311b46b52c792c50a4cabc4893a5a84da4f2f25532b9) (br 103 (k 5 8 0x2649b15a6ec449094aa946412aadac8d64c84da4c734ce5e50e96b9) (br 110 (k 5 8 0x284912dd112e5272529c83ca8cad589174bd292c5525cb5cbd) (br 98 (k 4 5 0x992424ca9452aa42959695932b9) (k 6 15 0x252b08ca8cae4ad2c44a84ccc48125ca5509395051156c4d6429c8a34cd6a218952fcc429b6f2ad0a4ca5c45e425aa9562548979624aa64cb16252a8d722c4a1264a556b5c54a52bd))))) (br 148 (k 0 0 0x0) (br 136 (k 7 13 0x1425acc49ea624bc744f6628eb2c6db146da32dd1612b686ab8dd20d439bb5c2d45aa84dd3c8ad316728c82b5ae1c922679b6b507b6ba4e9894ac54c8988ad2ac954bb5ca538c98b6cdd5886dd143b97752e7a56936b512e3da626e9b662a444b99e6e9b69d5c8a320d5b2942552f5cb3ce3315530d) (k 8 15 0xdb28ee636d5a4da7b0d4b49f8b51c638eb2b08b997a7b3986b2415f0d32c8554592b114b4dac29e892ce4951366294e4aad61a244cb1227b1366ea8c28acb374cf4da722d2a2a72b59ec3572509390b54c97264b02a2848ad5259c93942c3563310d7989b6629ba263612bd7326d922c4dd3264a3267a4f552264c533cdd0b728dae679c6a92629f94d528a0a0ca36b931719b66eac41c632cc5224c4dd33c994d93d24c9b1424dab28edcd632655ec986c840dd9da46a2146b4b5c9db3cc954875194855053531b3b4c67235c988dd28c9352aea4aac4c9908b12b496ae448662c93744b53948662db13958a7a59d335fd376d8b190b5e171909cb5d3736e1a6e85a89b376730d0cb314db989bb2d5c95227a58cc4dd16a4f4b19cc359257cdb2d4c5374369bac92a64317))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, true), (132, true), (141, false), (101, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
      · have hcell : c 142 = 1 := hmem (142, 1) (by decide)
        simp [hcell]
      · have hcell : c 102 = 0 := hmem (102, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, true), (132, false), (129, false), (135, false), (105, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, true), (132, false), (129, false), (135, false), (105, false), (108, false), (126, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 109 = 1 := hmem (109, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1.main
