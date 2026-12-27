import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H4.R1.H1` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1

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
    (hsym : ∀ z : ℕ, 114 < z → z ≤ 119 → c (239 - z) = c z)
    (hcl : ClosedState 114 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (hb : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0)
    (hF : ∀ q ∈ F, decide (c (q.1 + 1) = 0) = q.2) : False := by
  let f : Nat → Bool := fun x => decide (c (x + 1) = 0)
  have hs : Sym 114 238 f := by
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
  have hn : ¬ Goal 114 238 f := by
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
    ClosedState 114 238 (0x60020000000000000000000000000000, 0x82107c8000000000000000000000000000) := by
  exact (br 103
(br 99
(br 96
(br 142 (k 8 19 0x515414b425c7334e42589b62dc7d19e973b25a91c6ca595e5656552d3bae836d2c95a49112469b16f6dd2e8db2639abb09236af9083e95eb714d431edb7372825bd294554b50e76276bb9365b15d9dead7b2ef4b58c5fe7691ab6bdac626d63a58fc91e4c254995792e5dd633994cb7a96b1d0c6de76bb95db19ee6f670aecdd71acace08dacaaf4eebab3cdd62a5d7c254ad294c35e846895485364f246734555e50d2346d4f2c6a7d2e5a36cb14545c9a28cd2e770709796a12aea9652c5ea22a1d75499d95d54d7b9195952e37471472dd1113c949769629329465114a94b64c974255d5c49bd9d631f) (k 8 19 0x21aad51d1929ea2a76988992dd3650462ac6124ed31424ce5c84698637abc75424694b4b129447a624d94abd5685e89758ab42f60e9fa3e8aa0ee24651f2e51b14a2dd1b58c268e14aaf29b2d186bd80c8c36e46b1a3e12a5cc8c9ea631f568b12429e8f24a94a58af66dab66e25c61a625ca1283a388358d4747cce2b45f27456abca53a89697298c8d3780c4412a4b94ec326cb921aaf455064dd074fd1552c5492e8da972d11e4b96252c7cbec44a2a6252af41cd2a909b626f5d2789536f0254a2aaf5691b4fd3780ca44b67eb289aafaae11aafca4a5578a55ea222bc978f931425459b92d48cbd28a84cde030b))
(br 104
(br 142 (k 8 17 0x16f5152d0432ce5b5b8e6a1a973b2c6505115250912e9ccb4af5b97b52c7e455390a65bd2458ca6a596f11c98398c6ad176865bd933dcdca7a46bbc6c46c4cacf49595114ee6f5f09ad0d5b22ab7d4d4f2de9cabb2346d5e1cd3952e5a2c54b9dc1c50cb7b3aba5bd5d6de6ec3ac6a5a362dd1ba49492cf6361d8352e774728e9ba926658320e3393d15bd8bdcdd39c9898d743da0e3393c839cd934e6c619dbb64c8f41cb7456971f) (br 130 (k 7 16 0xaf1a5091724263ea2a624d98623e5a8890a16b1b116531368557a7c30d31444854f96423688a46b93153e4789f4a99c4b51f445864b45e4b18fa2a91a5b31445720b95492f1f23e47c461214c6b15235972950e69b57ab44c6424249f96a2a4fd3727e461732383a0c08726d524babb1f4451946e122929f19c835ca8347) (k 8 13 0x10d4c6b29e93b9088cd649dc853db2a6455539406b24a9399093b9ecd424243abe9ea29074fe7698d048d9594056d61a7630e620a925c8f3991ab512ec52aec1cd612254abcd4395cac4969394f642526622ceabd549ea83019190d4c5354649eacf23a392365d014549aa134757e36172579629f12a425baad2129889f4d9d49aa6227d5e678f88dc857b4d427d5ea4a6b3b15f4525a8aa469a91b90a92b9242bb8d258c25319bc449c93e4851f26f31579234549dc7d5f55c579664fc1d8626a88962ad132889629f5c84e6222e5631f24656a733784a030b)))
(br 110 (k 8 17 0xc3b38af6dab4c52945694e57b342750e6d99a5649ccf488a16cd0af91a6294a1688b6d330916b21062a2a46c848dd2e524a53252a6a4dd1b2ca851214c6469ba36af1295554d49535b8ab2a486727e625646790c7e0a0f71f4b482a4298a12ad2435585848e8e51eaf3b46d0b1215c6b21123d9169f264ce4ef371f1054f89f909994b52156a6b3788ae4506125c82cd1a4cabccd25282a42b912182890c7e52a095e96c255a1ec4154b94d04612e5614c5219c96127692ac30921247c852be0b311312965213612810af94a5b4126a8290a57c853ea913f8da428684cabd2d918152578ef095292a56a6266c8db69a8af246c333622424cd30e1701) (br 98 (br 92 (k 7 14 0x13252a8e4565282a2359222a3ced4f4244093224296c452325b053291f4ed2d4ba7c84a2a2433751c90c7e2216f374fe0a4ed5316f3753d3f2737151c29a8e9f91a0c51e529ca0e9d84fc7d294852d50d1b8899c215092f4c20f4792bb394650958884cdd4f1099ba73492731f5c62212eaea0b3748d0b0add652350e6e94a5b1b17a96c1e431d) (k 8 16 0xcd36d218e94a5449dd05215251f4cc24176426d82b571438ba90c7490a7aa48ba6dc242b50e4aa9420c9b56b35331113e66a042565225672a095a255192f5714c9192152e25e2212b374ee4212a8ec45195282d63da0cb58fa5a486229f0e64fab4a512d07b9faaf1f444773992d46d1143a5e121a62c96f1d20c751834590a698534dd069f0e24fa955e20c8f91d4662242a5c25e2259ab4af2959ab10ea4f9054a4b1136224ca26d2f1184884c45292f68a25284a22ad4e482a7d5e12f3927d4a24699414a52c456a8e338cb114659aa9)) (br 92 (br 94 (k 8 19 0x1050a98291a2e36d3c9c44193e51e3ab11615690592a8e8113f635554560a4fd715561627e461635d23f358ea8f312169f898a35915f5694b6535103ca5a46a7e52a3866a9b318ed2482882cdc4960a8dcfd434c55aaa8acc153ea684faaa54a5b059aa762368ad564611a91a7d5741e162629ac8c5ba469ac6c5ba8691a6b3b28652e5b378ec8494a86a8a4296a8e2974f9daae11b8ea8eb8d3ca3d9d5f55e46858a6cb51548c8aa8b1d1554ab3aa1952a2cd44fa3b212168ed266e13e58a3b592539b13e6713e33aa63f110b72a49d0f62996e83a3929277114f85bc7d4348d078ec6498a6a2baa5a5b1d45457aa245c8d119b8a7c8d19ab91d4a5252af23a3937495314b5575c547445298d827eb2a7c8e7e4fe1701) (k 7 15 0x2c48d0b19ba4a98858cdd4542539b2a8e51e7648531a49312c63f1d11f8ecd4588991a4b15691f8ea030b05691a2ea3a9b5788492ea28d258ab63e485494e50b05135574a2404b13c9374ed313290b2c51d8f851a393982a3311)) (br 90 (k 6 11 0x46458c7458a244f89f2655f012a4a510b15f35534a54151d8487d0ea8951c51e4682a0c98c756208991a0c47d633941458a131d8c82a57b2351ca4c7602cd) (br 88 (k 7 12 0x44cdd4f47c4a91e2747946506484594a531495198e869254a93aa02c32022149d8e93e4754e0954293a5341c5d41abc92a0a4d485445054183ea3e8dcc50d444ea23f3123f198e8af15f2315d91a3a8da331142e021a52113b90a028526a82c441e57d5543dac8a23ec7d5acd) (k 8 15 0x14b36d210b2acaf355224a3d25312de85a36c9c344fa3a8ac6429e42828f6358ee11235ab446a7d5e2248d1dd0e479110af56c849f4653652aa491a368a89b266624c5524c54a12b232a50b6191b0a68d90e3d96e255414ccdc8dd1e3b0124657a7252a3a1a42a8d29907547532af30cb32944c94a348af8ea3e82ab44c91a529668184890ab53d4c4a3c3519889214c50526282ce5470999189d96e4234a3e2be0aad22a988478f2adb08b29e89894e47ab4caa493d5252a51d3986c4488c655215a2ecdd4714a42a3a225195ec8c5ec2c254b32f4a591a168dc44263234e4b3cdd0b8884795e5390e44c8d0b5eaa602cd))))))))
(br 105
(br 134
(k 6 15 0x2b23497aaf335313553513f2be7256ca4aa84a9675915e49de569102b49a4b192f295683bcfd1b4bd3ee127666a5319262669c31120e8dc242f5114255aaab04ab82b65292b84cd9fa868da2301)
(br 94
(k 8 17 0x294af514cd475151324095a0e2918c89da431d2bd8a122af122a3aba9acc5131109d11256a44879895d232a0a634744461eb288c85358e838d74389cc992155e1c48966ac42bc8753eae42d298396e41d0b45442d3b48c8511b1911466fe15e913393126e4c5594ee5f1146488964a799eaa253074451b10e2797e5bc648899e8e2bb29544b116645cc4aec444c56151d51a4a228cdeca7a3e83dc44be622dee258ac2a4aa2b2947336335329620c6788cd4bb96e42d2f8392d9bc863a27e91204b12ba398f226f154fd5f21217512a64d84e5ec9b1e473278c69fcc431c455ab91292b53626e3a5299a12aa52256ec10aeaa61ed269a96f1d455119baae15e66cde1615d8ecdd578d8aeaa31d4b5293352546466c6e8e26f2942e7f01)
(br 144
(br 79 (k 5 8 0x58a12dd13725ca770ab44dca770ad429eaf245624c90b47c88cde1253e3ac5) (br 89 (k 6 12 0x3342da5a3ba2257a44445236312a9893a6e8af47d728c9622753788ce413b1f26e5bcb482c4427abdc210225b856a628e1244b166ab45692a62c7501) (br 69 (k 6 13 0x14f21c9d17247d494459a4c98a4750160a6c4ea029323c315624eafc409374997eb525a3b92f49a22a7) (br 59 (k 5 12 0x910ae8eb637098a6099a9526a4261688d545a93a6e91162ce50126f1d) (br 54 (k 5 11 0x8170a9e4467684ab44148aa055b9b0bf2bea647c9e9f9236321355404589831d) (br 49 (k 5 9 0xa72745b91ead4e50129211e26926e1314cd8fa5a95) (k 8 17 0x24c99a0f9b20e8fe0caba970b0915790e4dc874d92e4bd4e8087099a694b48392e66a2a8ca02af4ad9c4991e4b9368084ba0c66a4c8392e9b4a93b2bd9b29e4db165ed5f55106578b64dd8c709328c9633926f1d4044e15e4dab4914e50112626e3e9691557a5462286af19a934b41a47b16cce41526a1a5a80a048a24c8325c5692220c934aabcbf1dd4c5791e384af2554e2bd294d49c8ea56c14e124d2e9bcfc538b920e3f14cc12deaa4bcce24ca72dc3855e49a5a9da555a5951f525314ec89464b1446723052f8ea024f06647d26858b729c5b2bc465154055e95b39552445b95ead19a70ce50106b579363d8dd385269515e418f62bd154992e5f8eea60af8ea229dcdc255019bd9c56906b1a731f13bb3cbc9e18a6097e555012655e569269719aa74de7e59)))))))
(br 89 (br 159 (k 4 5 0x12d2bc85d5c70a028c9dc8aa3737) (k 8 20 0x5fd011018aa328102695f1f70a3280a5447d2f4b51b475c29489bb14e1354cd88a32444b0a5a62c74672225ba457280d248ea5e94a328fa2a23ae120b094a49bc451940693991499ba0e13d878fe3c9892f47d1d7082f19c915ca32808e122294a4462c749b94e9f4069385094c1cb78fa6eab91f29d5723a85a530727a66cdd01a4dec276a70cd88ddc9cd5cb74b69212aa9d5cb74563e2a71f55caf4b60e2af1f2aeafa7dc447e5297a328a894a457f58c849c282ce48ca7d01a4d9c46509578ee4be76ab9094663e2e529464578eee117311406935d09cc7c9daba9cabd2d1ddc288a0213d57588cf8ff1d2bc5399d015c88db84b1404b96e88da3ae1444b12e59b35)) (k 6 14 0xa3c163e9d8af85b8457a168ac05193142b4bf07a94a0a8fa3613ae297ac5c2262b1375012d5aa1074e63e9482655e42ab6365a5395263ae109da6f1d4151b70ae5014a892a36e15059b35)))))
(br 87
(br 159
(br 107
(k 7 15 0x424abc844860b1512154d5f94a6b332b280a32404d135699c65b62430d708db466d73b17729a94a5ba12726690aa518268a637d56535868bd334b93047506d93c733357ab5ad4bea76a0c94c54a4a58ca0b2f0a50975926a5289777d9894acaa6a6aa092f1e4f50533427c2b1dc4739876258c1344ae338a62337935cbed71b)
(br 155
(k 8 19 0x2461c921336129eab4a4acaa0ce4a497a96a6292a428ac048ad8c8484329d7b1ce02456c69c8bbac6aca4696a5292c143349729f1ea4c244cc97a7ac6a2c5453a5a8ac2efe266948729ec15092631525298c2c29c975af1e9cc8f4e18f2ce52a4c250b45523c98fc91858c8c90a634184a2a266a9dfd390ae6d915d38eeafd8d55829532b2b6a9ea2c8d2d456175709f91a829484725c25d55634e48317b48cbd0defeb1a729f8289cae529344c18a891a5321456025312948e0a415234a62a455454d5294c52d85d0c126b5d05592ca4fc8ca2a1335bf8b2c8d77aa895334b12b2a7c8e031b)
(br 83 (k 8 16 0x1524c92ae12746690ab12d44c962dd2f4589454264670b044252942dc25c982911194246725ec1aaa0c4c57a668bd4c529295824c4cd5c84ac2c4a9030d708399268daa50d84ab45c97a90a6296a6a162c5b34e117b57d0bab8cf09918385b65896dc31b6418ac730db2d8fd6b9d854ca56f3352515266c852327666c665e13c49ad72f504426af238dc048682b59a8ac84a18ce8a95a41ca4c9cb61699d8c2c64685a0a979a737906415096e8b1404912056a5c85064296a470b41494c25c339) (br 75 (br 141 (k 5 9 0x84a8aaca9f2330d6b0ad3593549986ddddc4155aaaa0397) (br 133 (k 6 15 0xdb4d52310163d4f564db90a6a3062a9198b54e3f5712d48eaebb8fc8fe4c909b66acce1793f4326a1cd52569b64faef6b) (k 8 20 0x9f5545de0a9aa52db2af532d633a86a28ee64e9e40441726bd94dbb19d6b50c4e5335ae425c986505a319d6b8496b5c69f655cece5ac675176e59d4f64d6b50d8fd38b6b34c31dce10b60d8d61f882a42d122ca9326db1582b3bc254509aa830150d05c9b5699ae6b5d3eaf231936dea6ab84aab6d624539162d11a2b58ce9f9185693f05708c9ad7054e66a2d69f64cad4e6531f1222cf2948cdbd588615adb25291b16ebb46d9817671292c6ce831ac9b2ce35a46532daa0a466dedc6d8d629937773998726d779990d45519015c05551df4723ab92147c456ce998456fe3b8aeaeb9c8ca0aae48d1f7099c2668adfd67abb6f7659d1f465772335718755e725690cb8f0ed73b))) (br 171 (br 59 (k 6 11 0x2a51527666a3284a0a9890b415c33927685b1e5153b9193120e6b55121335154e60a27266c851585d8c2436b4d65e424b3cee4648e1701) (br 27 (k 5 8 0x22a5b09b9ca0248a2cab1bbbf9fc46c5b4995667) (k 8 18 0x4c8fe4d8951f45150d2d3a8cd2e4973924698a5a8aa36159c9ae6a1c8c91a5b0b5dcddceefecb90b11a2da6ca51786da5e7316c6b17391a2ecf0106b22c568da5e91053d1f4ac8c68c150b22adb4bce62549912f2d9ba9b358d16ed97246b5d9d2f3fab4484555439090166c8d0522a5ed4391b6c5554391c2ca1d4c50ce68592777bf8406d699ae6a1c8c5ae425ad8791c2e9e08c9cc7f16f4699ae6a1901555395b6f72314391b6c2332339b56bddac8ca46a2cbece15a91a72732f69326a838f99c9c82da6cc30ec5311ab33f881214d64e4919b7012451615a4098ac30ec4c90a48986829acb3153cba868f923bda4c2048d4893a49a0cce1704c8a24694c8da5eb1a6c2f3985b36c3b3f98655901458a9a737b2365ec40539bd94c23919970ed4f0be765fc3b0be16979cc5b126c32ac7f08d4152a5593a49a0cce27))) (k 8 18 0x15d4541871b82a5e9da17550ce608de2a515b8a44a18911c617631735acab97a6a9da168ac04424e191aee4e470a7c8ac06d62730d4149daba66a731948e5eb1963a19b350c96a8617fa1d650953ecab9c8cbf96527e471f2129a8ad82870a9e849cc7f5ee476b0e147f5624301283393989092a9ca2b2929a998b723232db2ca4fb13b3bfcec09cc845b53676a1d653586a464ecc3575393363282a8b2f339232724f91580dac5f535564cd86a3282a46a2cbd4324623e82eacb89419c9cd7bb5923a18acafa9ac3523465055165e6723882dad4321a82a3291cbc5958b5ce4648e3e0e63faf723b588a88d66dfe7643523415199799caf67))))))
(br 141
(br 134 (k 6 13 0x26299ddc45d5cb757d230774f8ad9de02568808967753c8b68cadab880a2cb32b54e5bcbcc1a6a55cabb368b07326ede9f97888a7c8b1172fa7b5c4f9aec1859acaad27e46384d127d5535e6b07) (br 154 (k 7 18 0x1bb31564cd42461a82b28bfaaab1d05659b937bb94159577af861aca4dded4313a3e978426feb1cdd0759ab456c68dec7713268a2c3eace6e60d235ccbbd0e0f1d08ea62d12a509234b12d4b93866e28a8e9c337978ce0cae14bc8d439375fd235cd6b47d338385adc3374cd2e9f0731ac9e5ad3e20b834595b0d1b5ae6c1a7c25a2e5e50d835ae0e1c2b5d042a47d45cbc33236aed7) (br 144 (k 8 18 0x63d77a1c75054a4a1967232ef332677f181acb1227cad58ccd88aca314cd58c9fa089f282ad48dc2166ad212b19c29f82963574bbb06e7d54b199aaeaab4119b2cedeb1d263b3726e286d1cdd5b2584fa3a27cdc8bcd83593e45cdd6356f06d73364998616aad55501b599b1744b26cc320494a4c94dad3e20a5aab491404d720e2b90e1cc536b92e9fc78b7404d727c4e0dc5719c8725e46302850ad5d2a4bba6e83a4c838ae3590e4bc8d1619a5495b62e468767d674f2e226355166ad262a7a5b0191a9a244672b60a554ad5c622045d04690cf07112ef056bd5c66a62489c25de3a2df492939b6b94f1dc24db3b7a9eb5ab73715a80d5ca75985643cc457dadaaea792cabc8c93458a7931386d6c1cdcbba1c99b16a7b06d74fcbc9ba9e9984fcdd4f26f490673388a9a22cad27e5e53e531f) (k 8 16 0x11d535412632f41482a5e60963292da25ea1ae6aa4a95b1113e4bdaf190a0d65692e4a99ba9e88a53011ae9b8aecbd0747d372be15e5e9ba2f6e1526190b2f41d1f4dc25a468bd1897b5c91c1c974dd3e4bd3725e9ed5d075994f2630757c564b18ea4635e0b37c7896a6f0548d1d11daecbf0a44499a6f0526f1d26e9ec8ef6d123a6b8a0aca61c454d4152920b1dbd854cbc39d7d8f1078e9ae530e65b0bd97a6c83b0cee4752f11d9ba5e8fe0c94a0a194dd54e6c404a99b94e4ba0e934584066ebd2d4e125c4657a5ac1d3e09f9ba669ec444b5ae2c6aacdc9735d3e61c14414959ba631d136619162151f4fcbda24444fc14b7afe80cbcb1a0a66a5f1d1a797a9c8ea5299c1c2d61998649c055597d5d6749))))
(br 177
(br 143 (k 8 20 0x4dcb8e6d7759c619dc94d4c88a0a14eee414a4c466f6b08b1c268aba4de424d4d14872e27aa6bd9168710e9de1c4588aecd7b43d9c60ececb89c438b6359163729dfc25367a9b062228ed9e76cba164451d42f0e5dd4fb599c594b130cb58cf9b57d77888428ce910ce832a6ad8289a9a277122344ee43a2d5385d5c13954d25c2589824a4c12c57a41496ab31d68899a5b053852990c1c5eb365485593648b45212f4a93b8a9456a6b7) (br 155 (k 8 14 0x165165255755e9bb294d45caba0fca9ad6532b254b0b573063b9b6b750e422df2196890ae4b14c6530517a22cbad4c2ddc3412b2a7a732990c1cb28d13366a4849dd9cdb30652524b5a6a5bae45eaa60b1517a6d8dbd29834ecdb539931669097fa9d64ae99ac9cd4a52986dddc94a8b3b57e8654d2d2df592960e22a9c89ed14d459e76afaf6a9af49c8c1368d62d83e1c90edb5bc748ea0a99894add4355c96a528edec66d6ea1aae4a5313351dbde15b623b675d5052c4b3a0a58ae53d384dd3366a282bb93f311678aca4bbccc5ba631da497709f68cdb2cc7eacdac873069d8b3b594c53f062ced69dd5c43aae8289f5ecdb56d0c2d90e4ed053baf62745f2c4bd304dd6dade4311) (k 8 14 0x335399da6b0d08d9dc54505779dacb11277434144850d30e5228321708c7e6ca530e3a4a6d621b2921aa4ce5314b460c54d109c96ed12f6ce669631d9d9212ce2ceb2435624553935e4329165504556b237d4e42969312c6522fa3794a58d4c4b92c16670731ebb8d152676bf822e4292a5a6db5c1acee83ceeae4f494a3a68c1ea613edf0b13554e7699d7c61ad666d6744557474b72aedb4d44756e83d4d5f998254b983a6acb9ae9f55c6ba3a43b6e174f)))
(br 183
(br 131
(k 8 14 0x4e52d0d14e66266a8abbccd4f4dc27359286a9b5d774c642346b3aa6d7335394c63235d55435532ce4b2f25eaba86a7af6a9c2c97a16a0a6e15aa9aef332733742cacaca54d6eb5cbe422b252cbd0b53d4386b8450d3756ef64c71e344bd59acea987725455926d11a2bd4186892a4f214a909ebd1a2b32a6b39677f488c7b850934559414bd0e1a0a126897b671514272650ef699d4c7098a5e9a2b356933504aca5e58b44314e25c559ada82b2c8673230b13158650545123b384c9cf1e49d0d5353c5249ebdb07372ef2f6894514a49d0d4f25aa2cbcbdcdd7a1a270b86218e72f42d4f246bdcdd671d)
(br 155 (k 8 18 0xac972b2c7501455051395663a84a0a99a629ea5e8a897a4699c44ac9432dd6282a5f1d23b092cc8ea8a9dc56ced10a29c37b2ca5893f2d4cca2a0b312861fcbe222cd7f858bca02b4ab345286acccc68a225899a98ce63a8a89cc753d41515aeb6c668b5a86db2729f59e5e8aa66968bfded3b19a6dd0d2f167bdb26b78ed2463db35657760d5b5fca795a9cdac1ced699a7cb596343888419229cdad3350e0a38482d653153c9f1664fc2515918ad2224fb5e760b127e47598084b94f232833b60c5047791aee9d87616c6b6dadc24f1ed995bbb8b99d97bc1d0e3a68cadd9cdb166474ee1dcb3539ae73286b591dd19664311d4467682ab6c196e5f21) (br 167 (k 7 13 0x16ebba3adb098cb4b38ed4ca99666d91d4cc16f5699b6c86a2b535b861963114ccdb454b3ab97735cdb2ced73b067b3b0ebbaae6baa66da67432870b13e6d8b303599c4739d0d93b38db16667ab8c9a6683083998bdc9d4c485415144054dcdaff9316cd64db6d6f23) (br 151 (br 83 (br 109 (k 4 9 0x11965c2b0fcb6670b64b04b2fa6c93) (k 7 20 0x149203210bd17a588ba4093c2b10c130b13c9ba3b088ecc6640b5c1749e4099c4c90221481cd91ce623a733b84296a7319c9617a238ee732d8751e4dd11c5e96c774d8c120458a02bd41d9c5ea1a33926b3)) (br 91 (k 7 14 0x14909168d74852a454c84bca9a4e8b64e4375362d93c856895b66d8348d330d64f356859089b13c855e9211149d16d536713b09c4667670a8a8e9df56e1edc3f93268956568b5a762b10c5b3584b0dc4f6acc99ad36db23a475199988ec672753) (br 107 (k 7 14 0x414a4aa2a6c651d2168eb44ada672109916a952349d398d65585b1cd2609d998d6219ddab1cc934db6c3564d9dda356d832d8889b75b1b76b39edc2ac6b20c17c68831ac4c93a732c8832ad0a4652147511232db4dd9c1ad7a48885c451d49726384b9314e626c5ca0e669f1938ca0b53) (k 8 18 0x50c4fd541c55242a4450d6b56642a2c04d585bada8ac9a66a1c746690d405c24e5194067618259c650131464d3327a724cb463a4468a48c65d4339843aea722d94399e344445b8e986669c244676590e139b564750d50e668522282a8add33854521808db9c95a732cc59a7cab21a5e9a254c564fa0c19d0a2c9456e9fc0e07f41967330ac41eac5b13364dc26ad339d8a1a73936aca1aab338e911a29dc2e27c589c268c7496a8b010db576daa0ce4474c3334e14ecb232ea19cc5b4cf1a44505515ba6713886a02e133488a033b5145e96668c744cc73c6881445232c87342905515ba6723d9ca988ccec8cd6545b390546420dc21ce62a2d5448466b6e2232699c452d86a3282ce456d935ae2291a4a8c93b56d2390c04ee0575b62c8592280acc8ca2290a1ba354cbe2aa0b7b79c85b64e027736ea997c6f57)))) (k 5 9 0x9e89b1dcb6446ce70d2d6daa659d19d5cec2cadb59e2333)))))
(br 189
(k 8 15 0x5889ad3d6d4c6428086bafe80c861283890a6a516cb1196a17371095b531516aabf8db415219ca0223296a62a2d542f49eb3966ad26a564b168931566433983c8c4456525b0b48d35aa9352e35359c85acd5a2b2989a2b1294e1525351594c54568c8e731f1430fc67bb89b14c835b9ae5251111d1c323426a77f69c4450948d362995641adc36e3a96a5290aef439b923b3884a226dcdc7735c55add19af9054751124655d9d875dcb3a9ea999c6897a54ade3e19b21515314e52d26266a731913e56a7329252e10e143529a9957350e12a709516fec7b0e13984a8b7fad884d4e6e4e57fb3c8e0f33)
(br 195
(br 153 (k 8 14 0x2cf1106da1c57bf97f4baae2f48ea72272a417d36db5b9532ccce36d674349ba1d3ca4aee54d5b5dd4f5b882d4c6bda3a9d9efe446ae59e87370cea4a431f15331f67435212c65227cad0ad4e6b2be94b535de0a0d12cee2a920cad0ad54e34cd2426894f3991c1cbf921aa9218e86ec854911f4656d8eb56d1232db43672485192228ca44b990282ce44d8a66d91643a7cad549192fe53ce4831b6ad4759b2f) (k 8 16 0x5cc91a5f6713785a9ea1a478f2769ba5edb2e6b306ba9edb38676a9a0e85953829015fd7153e465542593cad40480f6d810778095acd4e55321683979494863e5b2aa6b89dae72fb3885a4677c794d53d0542d2314959ccf2f6d883ced1f48d0b59eac57505494db5cd8342d5397a9e839254566e26f011b739918d15263f9312f50d07cd8b3179212cd0d36c964e515264c14892350d3726f0bbf9064bc5341d3756d43aa89bc8c91abf4342c4dd4f91b16b99072f8082f521445154dd2da1a9f0b41dae8b))
(br 201
(br 171 (k 8 15 0x54cbc2931150519a2a1221a8b2ccdba7870b44b32f4db48848d3ca1ddccd1b709464b35508ca5ed12f497c36aa832169aaa64bd3d25f6754da24cc8ccbd662228ccbd0786888a472f6d93526ab3434db25870d24d136d222e497b450d41ce423e8ab44bd20e99c348aa663bb388aa5ed1434bda990b4bd664bdb6ad0b71fe82aea6a292a7ab7110cd86c8d254665e1b65aa925c9829a92d9b6de1636e8629e91c45094b5254566f01060b6e4a889a20e2adc450506da6c6b22cab88c2c85aa682c94b5aef199783f4169e839110db2ac5b88aa69299b8ccbe664552554e6ed7) (k 8 20 0xb32ef49434454a61a31d213254566e6b9358f8ac963291a305272aacd60e26b6769c5f51d4db5e5e14f4ba3e42a2ad14344289ebd2a56f5308ea3ed143535b38d72b51d1ae8ea129fbb90d27c23bb3b38fe8b1af436fd9f53c47ee24bd296ba3b7710db3a0f9621ca767d4f08f775988ca0a8ea6a2a61b2f2ce979531f4dc538d16ba6f4313528ab2b7af894a830757ca4cdf1e166c7b44bbab6c7d2497a9f0dcd92c19a70d9d8f28b7f5cc426aabfd3e0e2b8bd53c59d7f6897aa7c1d0e2e6a7c1c571df4e4b886d9d0753847d07675fda75cd5f04f4f5b8aca8ad115d2dda2a9d7d4f9bc8c476ce5b870a129f20d392460e1a32f6b88ed9c9d535772debe20abbb1f674b5535266eab16e6baee23b670712ac5b88a5292a3a0e67116e32d70ee3fadc458ee8ca9e5edb))
(br 207
(k 8 15 0x10135d8f23f6736cb3122809ae6d877c78918ad66b3eac97a3eb38dd599b614eb363c9736cea23f6768d8f418709a2b31670763ca725c97b6d5a22292a464d6428c9dc8729c6da86858ce97d3e022d62236b5cdb72f41d676b9cd53272a18439573929e5e41ca74188742ca741d2214f2f50e0212c42eb6b9aa72f53c9341dae8b1435fc35d3646962a1d5c6daaeb7a78db1438e8775fd3e56ddd5313b56672aa95aa7d5c94a4a2ef1d9089d486321cc25a2cab88b5c3b9774d906b7978a9a46bbecc9b153b3967a74bd5713641ade3e4ed9b2ee4589f2b71f292ae66d5a2b6ef0509b4592256858a42548d3679c966213672ba26d534f4fc8cbb92350d775cd3e5cf46233735fd7759cbe0f33)
(br 213
(br 171 (br 89 (k 5 8 0x99186a08991e6173929e99a3e6722248646859b69110e85a6642e6e8389b8fab446a1701) (br 109 (k 6 14 0x1214cc5b8ff2342c4862291a4a4ed315b62a2b4914e60a85cdc455119da9e9b91a85b5c0e6558876b66d8b1175b4ce222735b4cd738698b5ce1642e4a5cda357e472f) (k 7 20 0x20c68a42a4a450120ad70ce8282daa47d66cea2d6c5e159b4189196d22276a2cbe0242d056bedc979228092f41d3760dae5cc689019aa1b23dba2c419228093b6b92342d3350c831265922a912170135d178f0a7b42aca76a4ab72f22e229ba8682a120adcbe233b5cd434d61a83907426664be328a89aa5f6b4ce3f67))) (k 8 20 0x2ff6756c59ce65bd7c5316c4fa6d8b0b399d2f41ce62d8a77720f8f2b6c5b1ec49dc28a8ed9c35ece83a869f23b7f5dd412465e123675fcb723b778fa6e4bcb74debec7aacb30bbb1e3350d7357d3e459679b13935d1d0ab97a9e2f60e3b12f4092e77b3b1e2fea799c9735d074f9673b03f88e59d3d3b56e0eaf97f9b96f23088a32274d126d7a48b5c88aaa8ea336710a54adc45936a7978b3ecc8aabb5f12e43936b7123bfacead8fe6edb))
(br 219 (k 8 20 0xb1c7972b3aeecb8db27b6725e9be5d77d1a329c9a312f6dddd8fe1ced1f24636d676ba6e97a3f831b63be2c9d8ee919b70b1233b861ced45b39262ee2bcbd3759d6d7323e97ae29cd4c3fa464b96b2cd8b158ce85888ab69da0a14b3b86a3291d9c4ed054650d48ece2795c5149b1fe2291a9edb17c485254351942c98d6d238090b435191ba70a635b48c86a338b69e727797827627b3c8c3b42cb31dd3953e0e444549670924296a4a85a46ad8a7d18ac6d8ef2f273079b810711466d72f18b13d6b97b1f0b41d736b9738f9ccb9925464bbb070b54d2397939839232cf5b54e6e216b9d54834e63e8b) (br 225 (br 171 (k 8 15 0x6da6aa926a6da5d0d2d2bab32c4af247e128cd7497a1686a3e8cb3488a3260c54486ce1dd9bc784caa5165998f59d71689b622cb359d7136efe91097a6e83a3e99d9c4866ea7e3c85a2eaabfa0c91a4a8aaba66cc38392350d2d4cd2f25e5149e3ea5b5521a8a8ec2ab4e44a1a5eae21de6c4dd4391ab699dfece41d0b0e685cdd2f2d6b990d335984ceff376dab4908acc350970a6a1b6b3ccca0a66cdaef3b88a0a4d50515b88aa290a0a8cd9c8b13788a4292b6e5e4d52d4ed4f4dc5ce5e22c3f19e86db85b5c458e64952d4652142e7622b3510991a5b6726b219b8e12e4c11b690a6a4d5191e91a3c9baa90db2cc8bd2854c87028521ab38b190b365e3372342c9188597d9e9f01) (k 7 18 0x9dd557f5dc28a66dc4aca8a9dd548cc75b35fd73b396e23a4b2ad3bbb97714f1dd3cbc5dd8b1439093aab2febbece5e2b72fcd92f9db5c2cc978cf6725ed72dc96166b3c1c972de464be774f0b78eb362cfa366eaa2a2aad9d9b48eff1f087bba9ead894ecece91cdc2dda750eeead827a5bc450d46746d9d9d435ccd9ddc56eef9b2328ee9e5edb)) (br 153 (br 151 (k 8 18 0x23a82b85112c4b93146db0443a0e384d12e55a44525435ae3032156551aaa3a850b1b3a86b9a0e59cbfc1d4317fc0d6d8b66d7342abeab93c4d4b322d72588636425ed9c8b36d8254549434aca93115052923a6bc64dd88aa7af2a6b047a1555fececda0cab2eebfb364d8a641a7cafaaf53232db232b3172588db609cc325252948483d450a3476756d5341d7366d5f2beb9d5c9f5d20e82a32485414a511465226cd2326cb354cdb5684dd9c4753da757d772ced3aee7721d3e434d112d83c84458a2388b655c44688c540abb196baa42a47d564aca0ece83aae17311435250b690c65ae54cb336d5a2f63acd11d504a4a8aacaa38bb38a2a3b67a9a9eab94faf96d694a7514ddb4f99546fe55c8ee9d7fb986daa7572dcbfa9ee7c1f3739) (br 131 (k 7 14 0xaad4d779ac850d13d5667725157514912e69f2b5522e6b3d557f42898c85674f559ae9532ccad668d7d9d3b56d9b69d732cf1f4dd579cc8cc7a6e4e4b321ece35d39ac8ad5c4d74e6424e5632916e27a2a2a44f575150732ce9e70dfd3e10a9f4189ab8459b455a4c4cd384b1aa9454c54f5ce7305) (k 8 18 0x48525455191b6336db5dd16b3c4454dae1ccb3accce36777298474966da1cd7025ddd8fd99b767a199b59d7362c02e258fedb2cf366ba76c5a6d43ab84ba728a827532a40dd1188e21a5c5f4d8a6db5bd3c0cd234f9666d94f4750935ea60ceee6ccdb48c604d7d9d4ece2a6cd953c799b54eee1774baa62fb6e9e9b1aeab17a3ba0d6e16ea795312d233fabeb383faef5357d67d7870a129cd4caad9d495155120aa8d77677f045d4efe2a6a4dfecfbb56ca62429cc152d49498a831531eb3a9311ab8a4a42d3dfc2bb8f69e3b5b59caed7c5855190a9377a1cdca99234ed8bb39674b9b3bb88889f474abbba476704fa3a3bddd9b398b641967a7338a9d7c9bab9212f4a91a25ea4254d4d6f1f))) (br 69 (k 8 18 0x98adaa2cdc2637391d3c91ae71f1a27099a8c8cd428a6445824ccbca7a6ea2d0c6147d4b64685a0c709052e94353d1f176e21585d1c5528aa448fa6ea1a9e54c9ba5edb0f2289bab3cd93753d1f4bc968d1374e13177a344e11245326732751098356dbb0f24b9579b0853a94ca7a5e990992d6948f9339923e979647a26f53e99074dd1f17921166c5cd50d36c961a25d2652254d07390d171c8366dd35cd5b0dc3fab685a1e46246a1c84a4c2e6e60d5b23253dccb9ab6c1c2c8397c0449415c465e2332fa9a9eb98b9cbe162355313554e429b8d3aef836ed5b92a5b0b4668626b214c52d4660ed7) (k 8 16 0x53d372ce2799b2f47c2a58113ccd97a3f712e28308aa2285cdd4f56a3f7f2a63b897a76c5d4e428692f41d3747d23599b73928291b06ada1636d6726a6dce65ea7c044452f272db9dae683a169bb5c2429ac065e8fa0e4d5216b8aaae72362c68e46a1c1d37015e9d97b5b36c5ae71f2b666d8b56d3b4064256d7348e6a465015e856f2ec5b473b5cd2386cbcd7b38a1c1c3a74342e0e4193ca7a0ea1a163b1dc9ba0ea7b5f1e2642ba6e53a0e4bd0743ce497a0e8f8629a2290f4511961656d232171f1599c4365e4bcce21e6e8389b68ab41599b12c6797c056662d2342c9dab63b82f15c771595568c68d2f3b56d391fcdc670c0e6e029c89cc04ee2b71148c7733cbc49493b58d1b175b09388dae5eb9b5db673))))))))))))))
(br 141
(br 102
(br 134 (k 7 13 0x425350bd0f26eac6229aa12708bf314bd2d4cf4728f6303b8cf57126438cf77292a2a9e5e282a2cbe8e24cbd9185894559cbd2388c04709474d52f499595e4992ce22ad26299949a388f224872ae33a2c22f469b215b705ea9cc52b7464f1dc3b97a9090b3f97a6ad7) (br 154 (k 5 10 0x13158d0916a589728497b4715249a3e47e7e429664aab497a8e4ac745c8b988a12d7) (br 159 (k 6 15 0x51d212aa5691f2f68e6bc1426c8b3b90107c4f22d26464934c480d26421415455d8c9c54d4146bc8490ddd454c57a1dcc326cad59cbc2a6aeb2a8e202a2a9c8caaa92a8b474dd7b23) (br 144 (k 7 14 0x14e5cc4488963222ad222d7a09c22228b2f4b38e9c717bb391cdc35cc68286370a3a9191d1728e9631124c9baaf23459632b51d59d3c539360dd2dd5458c051d136d717e5399cee5542e57a58c0488c74ad5985d05d5e90a6360cab92c8148c93445172f286a6a462f5494c63b0725e2caa7ab32f536ab1f) (k 8 18 0x314b99ba3f111011ccd70acee5bc1f218933389e202a39aebf2d4c5554b945cbca3ac6aac141ae8ea032f25e99d1d0753891c0511478ce4454146501222989ae80d5c5492a5a99c2e63a6f59153e2282d251611a4aa9ca3a0e9b10544523539224992a4bd234d9628b2791d25eaec046708ed26028b0c1539015493f0a464b1283012926093258c7505292c891923c44ee2c48fa6f1141523c793747d33155a3a6f23416f64144468e83c8c5c9a30b646a6c4319c4f0d7a59724da2e932fb8af429e9283aaa41555b19498e80e61589e2d8ae33d5c54a9d3797a3b498095ab3)))))
(br 96
(k 8 17 0x4454727aa5ca42dca722daf2f25f552224a91a94c04bd97b6b97745812f7b63d5b1114b575163baef1d11d53e23239b88ea972d5260e1ae56c4461a9f23ab8951dc7f17752f468b978ad8fc8425ea9abae612f6ba02a9a48934aa3f3f0f24a9621acb11ae9baae6192f2c54e7316e3bd18065a4cbc952c5365be8c9e2b4952c71e254b160ef614e446ae7352c92aa43292a9293e421e4952c52109b5ddae55e62a2cbc4bc7b6b93d239f8a4a4253c74c185396a631ee5ea5b5c4aa9516bd09552c254eb218884c9e4a4a549bb06bba0f218e82a5aa2aa6c6b1ec8f24c7f22c3fcfe5ed122297a1225e9fcc4c34260244583484254b72348f15d606aecfa2f46db8ee116bd9fcbdaf0d)
(br 90
(k 8 18 0x1311724a89597b84dd314b89c3050e1b286b94f295355f253471c298cbe922028ccbd05ab870987478f84a505a4a3eaba4ae13752b3f2ae8f89b94f2f4151da4acc5c9ae4b63a2ca96ab4951af2953456ad65bcbc5ba5f1d48dc24a5bb2109f5c91254a7a58849d5d49292ab9dc4b93ea3c7d2d708e14c5bb3504f537a3ac656ae290a6b0926eb992196b5e0a4852d13e6a9633557c6bd349ad1dc228e5bb84a3ae43b8f69f9164fb5e5e55d2d9186ed4b60e6ea1a8e9aa5f4914f51edea592f2d8eb4430e5e30e470d20e97a462b240cfd6b41c404a9ac8a740ad65bcbc2a54b94d1d4d13e2db4535415ae1168a8e634b44992c63a1664092b012c4a916d862a49f91686c054abd)
(br 75
(k 8 15 0x27c6b84fae4b71ddc2409626ec84709bb0d17227d1d5898ad1121436229a86bcb449a5b3517eacc3430cb770894a678556eb24ce1349a38a4aba9aa1c8095a9b13588ddc18b2188a6ad79b8ab84f95a6186330daec538623215745ee8e18d296ba024a50551d3e2e4bf45d24556b2a3a470da7861d1d55404d7186935cc82a8f499f8bba229ba7c9fab488d545167f470d5315224f95a90ca4aa945a3cd63ea9)
(br 72
(k 8 19 0xe118a56972589c321123908a5b2749889628caf413c1918521979c291b4497a8eb7a473f2228c9a3150d7464a0c258a46828e93216528492945622d55c89287b4aafcb77098f1ae8b13621d161ae8948cee35f1e5b246829637b0771ae6193d6f2d8f421d052fd2f2d8ce471318c82fe0a96ca57256dc44de2258a3251035ca5194057256a357a6e84ab84b9375661414a5232d8cabfb144458a94b5d3117ab927a92b8498b76420ee23e8e9b94e6bd5c30d372cdc26a8d55c9bb490ee23a8e9b8c32fd6b235aebd28e9bc7e7e1aa70cbd4720e3ba8e4256e469bb050772deae96c8da2a9)
(br 69
(k 7 20 0xd138429cbf4f9072163a6be4c384d18e83090eb9144b12fd3e314bf6be0418c70a4d838e8bf4fa8e314bf6bd2d150c5848344513748d29cbf5c895234bf23dc2672968e0ce908d610e1587e83af4a51f4f2b92c4c51728d0b92c4e1a394ebf4f848d7e2fc9b43966e12e53729cdd14abd8084d93e3384f8ce16c9f2f144979046b21c79234c6cd8479e496bd344e11112d8f2c51c25c97ac1afdaea9)
(br 66
(k 7 11 0xd12c468d1c68962529c29f1a262972ad1c282b5c242bd2429aacd72849aa589c31d18a5ec43e3cb34fd5a166adb18869a29fab4384d1bd8c33b8e19f99e8e41c8729c5f9c26726e4d93c7f4f85fa969f962e12e4d12f602384bd09bc788f318ee4f89fa7c442fe234705b0ac4319cee2dca7278a79f8c54fcbdaea9)
(br 63
(k 6 11 0x27d3f15a3a93e1ddae4f20e3b93e6b9cc68c546186192688acd8f4fd5a2dd4f4dd214fcb93460220eb930d3e4b4839dd2909b53cbf5bf1e9bc45aea9)
(br 57
(br 84 (br 110 (k 2 2 0x2b4c5) (br 95 (k 5 10 0xab8ce8f1ecc52cc471473395a47d3e598ee8713e3673f47b5ca7) (br 70 (k 4 9 0x1729f2b4bd1ec4fa1c8f2c4b3) (br 45 (k 5 7 0x8720e4794e3150ead17268c044790e5c8d55ed3f53986d7) (br 40 (k 4 10 0x344c53ba0e9b90e9f1d433a6e8390ead11ed7) (br 35 (k 4 9 0x17a619c29323c751c29f966ad24243c04d7) (k 8 20 0x4fd0727d3718a4a9dcd71ec9b1ae528ce8f2cc2549d618fa4d95a8496624c891f572a703868e358ee67499664d91e10eb92c45caf53e56a0221cad1d54e11247af4d12e4c5385ae790d74de5a8884619e3e27c8f21c675e82c1e4d726ca55e966588bd5c8796289f35daa151266193e478892cc8f43a6e838bd4254e27d7b4fdae1f08729e221187e8f8ee291861dd3741d2609a9f24c891dd0e1111e5ae52af51e33))))))) (k 7 14 0x11135d1d17270a13352ee27ed6c7c849baae6bd248fcfc314b13764228e6bae5192c57a1631148da24bcd786a7f6f21a68884cd4aba0e6ba334923f3fa5e944f9664657a1728e94ae1a4921254b168a1b8109f2ce0e3b91d2b49f25f6f9b8ad9f94e6be4c8ca1a4f5a315))
(br 60 (k 7 16 0x5e9a286a7e2ce966115ab1856ace965b1866b90e2b4d729cb64f23a569af931331527e53ac64fe02568775ed3f6b827e8e5f96eb917c7d13e874c42b57a6a98ac313e80b84d733843b0c4d98c8f0c3339dc438ee5f96e3d91f8f14f3f2cc8617ca3a5e9fb0cd715a80861a6ca76b96c9ea9) (br 84 (br 39 (k 6 13 0x498ee2fd3e5997d630fa27d1a5fb0c8735c439c217a86a1c6b0591a435438e23ea6d5a51d2f4fe020d5408e2448fa9b0714d9dcbf2dca71adae5b) (k 8 20 0x872dc6b29c9089b24c8f2dc2f11c5ea9d5a3a84d96e8711ca71a28f6b98ca3ae2b18bd808979aa5b98a61d5dae7720256acc17b473b92f808bf17c5fa3ca76b95a1d9676f0c353a6e26d47404ee23ca71acbf6bcfc4fc4697e9f2cd723e86317e9f2cd0e2e52f9893f4056316e2e45b2b48d49a7e47d1c9f7084f8e146974410c64f9668717a5c98abf6185fa1d3f23ca76b99c0fa4ca6cee5f96e16263478d6498765982fcee479664fb847d2c659ae44f94e5fb0cd73384c49821cb14d8f64996cc65f83a98d63c78a711e53b5e7e2b501598c32fd3e1f07b3b966294d7478d71dcdd539364f8ac19d0e35855d5a2ea1c7b2dc8f12f4391ed707c478f76f14e4799cc651d0135c3d94e6199cee55c772dcbf23c7b07d6f0ef1e0ce3d96cbf29e7e2b56643)) (k 6 11 0x2f4d12cd3f2428292a4397e670ce59a7e431724088d709a22b4751a2d72d93c4fd5a3463a6be4c5985c932bd1dc3b91ed123a56accb74b1a315))))))))))))
(br 75
(br 159
(br 102 (k 6 16 0x1150456d8db192550d28321534d5242e142c5550135e428aa327720b4926a9294f62cc39186d99c7b52e7693246a3a7630d3b859214f66a4aa1a99a624d50592a14217390cf47244ad549554e6431f) (k 8 15 0x314b92c4d501ccc384ac4b9919b6d110d27d625cb84255c214a4e8d24ab856247c5b5f95a1270524685a02e15c8951ae2453927e0a4aae4384ea52922b16a89113ea3922b9126ad6e81aa671ee769b9392b63f2928e4f9229695b232425c9492b53b94c2c2449b2954f30e3e2e491294c3498c326ca53bc158aa91291d6425892a6d9192e41af21544914cc2484aee47e9e619af050ea3d98648ac58a414bf2c458c35aa15a9891fa39af05232db4ec36d4f84a7723689054cd4d51c90ced2948c36ea4b16a5d1e0b1f0b99095a47d499ca769ba6296a5291c2d0170ad4404ad549164a93b8685561224e2a16d6b24e333b4ddb647c83245016a847aaeb594b3b17eac8ad246426895724b2d6dc249097e4aae486a8ec3918ad4351f7086dab491c0616c1))
(br 165
(k 8 18 0x45450559182db90a6a8ac2d19135216d636d1e5b921ab935345571218097750622106b723e3adb115b597f33a7e774f11155e9f4322a8c8854b44fa73114a51d2aebbb6c485b64fcee9f3325a9d98d4e622428ee0bc8327cd74e48498223a6ab0551426763065a1b6c188dfc36d6ba78bfa2a9cdace64d9afa71f98354ca79af6bc99054554d4ed094950b135a7a7711ab98311d60e426889b21db64a5269a935b2ddc1bd1639926d7a193b26c4da448329f8d1a23692a43c75395bcdc96aae8891d2b29ac95111b7199d88eadd095ad119bd1c19d5723cb7549824453baa9554191142cb72555a4ecb3917219ca8e8e94f2423f276a799d3e0d26a9626193f1111e5bc7443b06a793661c15a31f)
(br 183
(k 8 15 0x1b621a8ca4b8f59cdbe1b573b0a0b6d674ee23331b6454c1c8c90a46db9da86bd9210d727db6b3aef11454a9a5b052226daa64fc8c4a93e4eda31d9997b85d3c6dafe1cf3e6185fe5aabc8d2546491a9f050b13361a415a3112231d99949564cd08fdd96edb18bc7aba6dd5e774716e6b9114968e36c9bc7aee9191148d012b2a6a47db42c526229295990a16d71011de42455b73b1414053b48d0b6dd3eaf37)
(br 189
(k 7 12 0x98a6aa0c8490a6b2d4049ac5468aee25a88d255da3aa6565774c553909474e5159ac7c485534d63e86c2c434db63e8e8f987232a6a18e66b886a6b2d52468a1a9ac468e086a6b434de2347bb84353536d49bf896e7dbba196f47b393723b4718f0fcb78891ec9ddc2c49f5de22a4b6c86a2b53a795348e3f33)
(br 195
(k 7 15 0x10545436da596c7416e479179b6dace36c6edc71f1116e6d8f73b0db9d8dba786dcee86a996782d5c4faa6b39b659c8b14380b6eae49c8c494a9446b2484a9a9a5a9da9f0b16736e5a35d6788929a493348d5d54ca79ae40677211156baaa88a9f49abcdc6d8db54d492d89b45892a3294a0adb54c8ca5a948a988d24446ea66c36674729290830d4f91d9d2142eaf1f)
(br 201 (k 7 16 0x1b677215114b42ef116daa7334644066a48d2909a9b71d26b55b39af2d10d91d5d4907b14da72de3a9c9576bc46664452d24757a19274f11d4164253d7788aba48529a49c724292a16d753eaf3709adc51dbb935a9b3691a6e5b890d55352a6831a290a6a85ce4a99a227ab6af1f) (br 207 (k 8 14 0x90a1565455114d52d0d52ae22a9ccc20db73192103f398872350db620d1650d3b18f5259b25aa4d4cc623a632227b6dadc9a9555fd115c6469dd5ca9b5e6685d3c36d0d4588b4390d574db3998641523434b93448cd5c82a1a60a528cd2435ece47543a7b36ab94f4d6ff2d2ceae98218d232ae1a466929ac466607386aba9a9dc39a5adb07b0eece3b97f5653e1cd1d6dcce774723a20a8ed4cab66d235cc399064dceefe4782d5a29098d6e1c298cd41cd33d191648eced1139b5a66c1c8445d4eaf1f) (br 213 (k 7 14 0x1234ecd72768ca663455d524acc3414a82ab4914064685b6e9f5706da774f99a1777276a1933466ae85d9c96a9218f56a026bcd46da729aa2a99d9d49abcdc9997755e6a5fd2323cb70add1a7245acf576893f1f) (br 219 (k 7 14 0xd11dc9cb6daf3b136a79ae544c1e1cdc9dd1ca7c7c36e46c78c68594f1ec539ba326b858b6d114652318e8e42d218f9cca98406e74f4e646a397726d4f4e4838fa2c8aa325dd3b88977415a736c8f1ed670c648d1da985b6dadc6da6a91a76b3d5e9e4d4a9a9ebbb6c4d75ea7c1491b5f67a382433b26eff6703726cc6b755e3e6eda359c29dfe6f33) (br 225 (k 8 17 0x86a6b11015a8eddcc6a3e3e2213b1169d3e28f1148d8bb3911b9d3c53e22cd9566db5c7711ea7aee6bcec5dd23909116d8eeaecdcb99355b91f1f099a469b9266347c4ed33888b642a3f671dc91a168fa2e42243111a49347c8f9dc8b29ea3dc44ed1f8490160d7435e428fd9d520d7c78eeaecdc3bcec9da8699a468cd9c9ca8f1f6894f51caca9f2342e1a4ec4051123676a193b9993730616d724682d1db757) (br 231 (k 5 10 0x3ba8e6dced2354c48676bf9366bcdd1f07752485a469db6e6e4ee8e8f9cc4d9aebbb168b) (br 153 (k 8 17 0x318c169db69dacf112228c88ea5a91d9d75415a2475196d8952c4ba9aebf36d5d4e61a564bf1bb464ab9d9aedb4c891c349db6d9a49492c766a19b0d575530db4ee3298a1a4cb4492cd75f470b755e760c6a3b4eabe3c56a3a9c9aedb17f5cd3ad39ae9f0b736f4ea1aaf67889092428ea2a9d2a2cd42882e34b9ab6b3e045fe8e6baae5cece8ee965b4f1094291d9687f2ef2123a4fa726bb6e224a52d25315426933731e8e8872464d5219d84d4c691a76674393767bf97f9b88e98c1ed53674dd6e4789ad4eaf1f) (k 7 16 0x6d8a95a4b9465af3b53d8b5cc8aa0ac6d4c43676a9b170b080e0d5ba7c8d4715aa3a431f28e12d347373b50d7362ce39215fe77371219ba9ed7b38d73b88aa463d887318ef37d198b48d0b2765fc563dcdc6716ad725a91d1db61a35cd8bb3b44b5d24b5aef218f9cc506429ca5a9aa9e26aa9a16d7336d1aa69b53e6e26e808ce2155b41d3d39919c7a38a9a474720d214e63e8b)))))))))))))
(br 153
(br 63
(k 8 16 0x2ccad3742b566e113741d66559aed1069444834f96e27d66b92fc6e97e41d2f33896136e114ac52fcea17ee126c5fae4dd3155a4248729443a6e4de22b94f88890b5f2526dd4d3b6baa4445523b91e5592d475661aea92e4d55fa2c425116295a5c8ad709aa6886aa530906990a4694c15154646a9b71154a44b1b16979ae415234a491a5309294b94c51d35d0a1ae70ca5354be924dc41d5aaaa1a8ed3c949b670a6a8eadf6335e5a55c772dc4ac1cd79dad44892957c4dcedae2fd5a4de3a1b6d74bd3788b044d9b641c47598609d460a448335d1d3b9494ecd2424b312ab942822d7e59cbda71224195ab1d5c771b6d74de22cd)
(br 51
(br 96 (k 5 10 0x4243b9525ea9c5e9ec409a24aa0c2554e5ca2c54972568f653afc8aaacb7) (br 90 (k 7 15 0x4bd231c23ea625c9ae8ea1451d355ca1248529425c3491313851da79aea5cb497a3aa7aee2ad1d4d6c71f0d16ba3abd09da3e3ba0f093848fc7434a8eb94f883a153b4b55713e4d1dd660957097285242869a47753906344994793b4757a73) (k 8 20 0x8394e41ae411abd5ca1cad1dcc51123b97ab323c29d72569aabf0354f2348a2118a6468f63e9029f29cb35c843afc888eeb37092f1115e9a28f29daea91665f9726ba3a2fc9d70a1410a20c144f2fc955c8bf2050e2e6126b8852adc22ac5b2ccbf04f254872fe8eaa91f9cae421d212fd7331084a234727d395f966e115654cb95f98ad754a2c36e9635c9e2e67235e2a1a26baf4ad29cbf046a7cb35e9ba68ae4e61c25c98abf1948d1725f98a5ea2d5291)))
(br 45 (k 8 17 0x3ba443bc74ad123570db4fc4b18d7a5a8de56b5d070991ed523b8305124ecbc991ec8f5ea9c5390268a0c55e5e3d8db47a1c0ee9fa265e428f6488d7478319b75743afc1ec9d5fca933522b192f9c857569378eacc9791e51c29d7a86a7e59cbc3f23cc610da3cbc3f41c8f918a75fd470fc8f26b079da6c21d22bfac64bcdbaaa8e484db3463a419ae29c9d304bf0ea4ece429c8797a0e3da444d4db61d1f6693b1d28ed71b85cb34c111e29a5e83e1c3e2cc1c4a75c8cd275625a9672f0fc531ec9e246afce49cabaa9a469a97a6dd1c4444b48d36afa44a3877c58beb1a9e83047aa4a51aa47a12489c2a71215397ec12d4c6d7ab89b0f697a4491a128690b4720c18d21214db97b5e7e8b) (br 39 (k 8 16 0x83a7cd71dc1c4d73ca1cb31ba83a9cbf08e4197a6b8ee1ed0e598ad5397e9d0a7568964f8ea6b8a72fd3a8523a848531ed722cdc26b8a1a5e2f60e2e66e43a7c709aa6290e5e9d497a6a888a2469725592f1e58a5fb5d528b08e2b86ba765e4be868397e1f455aa47b1ba5d35516912ae8397a55d1f213074dcbe55ca709c5741ec60778ca1a70cbd1d6b8424b98397a2f5ae9f2fc4bd0a3492f3b97aa739ad49b8238ee83a4442ab51d35d36418952a509438a497aa8a7f2f5397e2fca707321d635397e4a956750baa1a5e838f66aa445e8bd2e54e4892a55a0c36e8e9ba3f1d222445aa2990ad745b34b7) (br 33 (k 8 16 0x6b9628f36c8741c3b2cca712f41cee0c63bcbd371ed075394729cd753d07478a75f9666ddbc3baf61dd7b538f64391e5f84e1112f4c63ba9c760f69b6d9663711e35d4e488bf23d825a85e9a2914e4d73b83ab04b5138a71dc831d897a9d0735c3f15c872fece6d84287a5fce4ad244b559d5c214692f54e23d633ba6e2468e3a88f4184798cdb6bcfc0fe0e1b63dd1d4e438d74dca720e9b9ae4295c8729e6b963555474748335d9a20d3135d7351d820bc4b5fd635554720ed75481f0e6054b157394543a8bd489aecd0ab2f5223a8a71ddaea914e839522a70ec11b89d2fc2cc57709d42a57a6898a59d5327572d720c2fdc2629aa5c9b6689662a57a9126a979c25c88c9a270cbdaeb51478894f918909b688b5d4f97b06ae0e6bbac6774dca751c830778ca128ab5e7e8b) (br 27 (k 8 20 0xe12e4d71374f9afab13e5689f6bdd46d967631af3f1670911e47166513746bafc5c8a788a3e1191d35d7a348ee1a4771488f198b3238872889f1d5ba3797e9d1ae2ccbfb194735e7e194bf35e122e4b30ea6b91c513746f2fd3a850b9314b33297e55a2a1e4bf17e7517e11148529dda96b99b90e9f0826d89f629c25c97ed754a2ca5a2a2f48acfc5eb6cd1398bf2ad529117270853ac4b9a89551dd372b54735e7e2a50d2ccdb848a7a6e8fce45e9734717a4451e2cce23d9aa911878fc742457a379565f91284972d745b340ded741d1e3b8f64fd7b1dc475397e1a25ea4563153470a54792f538de5fb5c90c7516c1) (br 69 (k 8 16 0x1363d9565f0fc2f56a9f11e5f85ead53e37b5c5fa1c08c3fa39aea705783a8e21b4741d4e5cd076b92f4398b28f7753cd7272b1aaaa38db47e3a23d47419aecd29e21d22bfac6aaa8e25e8741d3e6baa4aaa3a6bae6a3b040f87246a0a6a97866a127092c7326c91c1c5f8a687a38a90593cac4c50a93cae454972510c5549725894ebf2ac9d316b1a9eb59c92f4b491a5f1f24677242599b71116a469724397ebd488ab15997a8f8b0bd4852353a6e3b8ae4ea6c732a76311f4f41890a720c6bd8ccbc17e47aa4c65c94e558a76d8a717c772fcdb60c45af57096b19360b166a0c9f294b95e9639684b20c9b1cd0a51c82aaeb997b5528e48d8c9b12f259cc833ba6e316b1a9e5ad5466a449f2b8aeca484c842a6bd4b65f1925242c55af3f) (k 8 18 0x2fc1c2e4914453e4d97ed71b623cbf4ea1ca711d334c111d4791da188ed0d7e4d9074717e41d7cee0c14765e77bb91d0ee4f88f675dc426924be1b4728f5f538e12328e8c188cbdae1ae539374309f539b6599ee6e35d3ba789096668a0b2d20b4983dbc478f69b8b515abd1e54e4386890e53a4453a0cd73b8d715c1dc2bd1a46a71ed7e08f09d4e43d1c911064391e5fa6e77c784384ea717c3f1dc831d8319ae770634ee5ec7a46a721c0c72f43b1ebfb38572d4bf17e876d85f96b391639caa49d0b52ba6e4394e83a445496a8393aad59d5c3451e5f89f10a5ea3c2f74e2b64d7f1c29ad0c8ccbd4e1ed2318eae106b193ea713a6e8f848a9c9b20c9f19b3717ec12b90927451d3b55d2347a8697a444fa0cee17a6da5b29233471c21dd7355d2d8ccbdaf3f))))))))
(br 69
(br 171 (k 8 19 0xcdb1936bba9e336125cc85150a9c164a4c5775663290919434e1ada172f0b1af7476fda71075315e0a5dda754e171f173338c1424b9514a2a742357acd15d365cd93a7c8c80b1abfaaaa7ac7372be4644c6337397b5c495214b5ae53c708bd36d2148906485359c85e967493453580c4490aa7052430b0e12e5ae2b2bea6b2180a0b251ae98a225c58dacc665e2a6aec653526b1136e8e1214d64a96b5e8624292a5b0b51e0e4bd4f0c14dc04a7e349adfc8ad5490a5ed79b882a1688e7d4f4e488a0a85a9b5509b68d1e3f4b) (br 177 (k 6 10 0x33b5d670fec3aeeafaa70751c27b5375e0e3468e25b071f20ea1cdca4a5a4b6125dd3763c3dd1e3e252bd5242e64298a1b2d29219e5b6747c48aca8fdde173f) (br 189 (k 6 12 0x149262a2a42bd4b60f0b08fa3acea7a0f1f50c8387f37366af88f50d4ecb923a3a6e4dcb2a3ea199c9f51eee47f1650c8f4d937a79af3f) (br 195 (k 7 15 0x17f2aa8e8b32f4db1224fa3b771665e9b78b1b69b53a9e54cbd0b6a98ee49aa4a9a750e4651d57511a3cbc574c9afe98c8490b350eb3c7c6baee4c436e42aed3d7797cdc8f9b64deeea9854d657d2949ca3a3e94a9328a70b6d539792d47cbd85c1c91a3e42c85a3e9127d3708ccbee6a9d1eee4b573524274c153aee4668e2bcbc3ba3d36a79af3f) (br 201 (k 7 16 0x2bf0708eb5c8720e35d0721e5a4ee7e5e41ebe25e85c7497a7acfd549fbb8dc67d1197d3cb3c7d370a29c32f33f5f54e0e8face1b72f54d8359d8f6ba6e4f053d272f54e0e85a2235d539b9fc91b165cda74d8d99dd8b2166da6ece316a726cae24490a530b47c9fbba9e28a9b5dd4f9b92d17354e1a54d734b63282cbdaf3f) (br 207 (k 7 14 0x1b68593a9698236f2e122465524e982a712677bb95336c3b92c8724dae46511a3cbc36c5ec2daf4f2ca4be92859ab494c15e91d968c0a9296cbc4757a96c2e424b6330708768abab397f62d6751e0f1f1535fe8e9aae6b39250d73861b29316bbc8453a92bb8bd1dd31b9a5b199786751e4659d7747e173f) (br 213 (k 6 16 0x10f2f29c18c7342d975390ea788e8a74b57385cbd8332e936b8d7a1ace6721629f0b33926afa870747d3726e839aec59fc85ace1dd369ba9e2cb4b5cc9fbb94b1314b63286cbdaf3f) (k 8 19 0x13747c5f96a2fd3a274926a90a336a296cbc4465e8fdfc6ba0e53a8e8fa3c6db2e0eea2a44e12e453c749fbb90e26496ae68caa4b917a6da9c46552a1a4dae21649b5e9e2429ae9d97b3824f2e31d95735246ba9f0b4b54383883af497d952d4445fa1e8e28eb3e2e3e671375fe5ea197f65e0e59d3763c97a0fcf6b897a6d43438ce135a39af2f16547db797afeb38bd47e8eafc1f164f14f8594341e6ec58cba0f4f62e5e7f167263479792d5257f63e162f58f4b64621a98d1d096dd67b9891acea19dca1ae6a7109516ff374d9455cc2e6cd4c5455ea932f17326e8ea9c7f164650d31eb2aa70b155a9ae6bfc7d3714b9ba7ca4aca86a3f47bb937a797f0a4d2da362d538c9498690db295b59d4596826d8d4f6db194a4e10931dd498c90b7751505b9cbdaf3f))))))))
(k 8 17 0xab42885968d2b51b64a966cd356b984793e42eae7659d0ba48c353cc1276619395a90e5a4994f1b73b2d93ba588acec86a2a85d5ec66727647149242e15165e28a84c2e5ab9a464350121a85cbe760932976e9112caa99c8308612c83398b6c9ce44d9825fc0563ab8abc2cabc8f4e2a630e475758c48eae465254365f3bcb8431865b19a61e4d4bc39dc9ca02c7aa6527b62172d527665ad555fd57524a9cb69e55d154a480a4a9acb54957ec73722a9084c62b294b5253850d152868b56dc6676d7))))))))
(br 99
(br 109
(br 147
(br 142 (k 6 12 0x84a8521204b11121a4ad464bf9687f0de3fd3cbf5087f2fd293b88a91349554ad49519579631cd7f28c4d94626d6ea1abe76c11290fd428c97e2bd62bd15e28c7b84a322bd62cd) (br 154 (k 6 11 0x285411429dc84abac531162a0a2a45642bd1554c5253a8bf1370d2955a1fd0691853a0e128ab64dd) (k 8 17 0x6bb048ca7214260d9612a51194e6be14f079f95eb122a12d3f16e8335e3290af42c4be21cde9f8fe2fc37c1d214555a14a8a9a4a1af4295828495cc3182849ec2f4f6c56b884b14814850d2c4d99cca4485094e4b1bf8d7b791541e7e1fc4b5825098ad74e6534d1629f98630cb18c9090849ae5f51cfe774710912c339593655d066b862a77095145eb5d3994a6e929559095a15a9c907631ae3f98f62e7f3b8382bcd94fe76ad19ad78ad0458931485090a6518665bba69bd06561d417d9729ceabfcfc4f2fe8e94894b6521424b12d46ca8258b36721b25ecfd5f2722f4cd28546ab96eaf10e57afd5a0bf50aae9697a283570ad5ec1136c5334a6a829498b096bc2c848dd98898a134f1fd3f4193f2fe8e2ab0941d214648cb3483b644fe1290b767269caf55cb72430d1b31541d5b23)))
(br 131 (k 8 15 0x6bc651d1af2114ab1129555194967691a3b0906ba3aa1524a9909234fe12272339af3b50d2347632cd1aea78cd19a6baa64209b54b5ca147632232855bca933562bd056a7266a85599089cc8d25484a08a1953395fc831d5423b89fce65b2984b74496628c963276969425ea2b3f50d379483bc95374b5190d719cad9fb26a1a6f29a08c335e1609b56b0d3b424a59189ba469dd3cb19fc98a5aa78bd9186f9bdbc85a762c73b3fdfe3ac12521fc53a7e76a2a9e27ea7a4683152a7ce49f6189d53c4c6329ba4a8aa469f24a8aa4675246ad5292542d231d4ad6689fca5192ab2548e12d9) (br 107 (k 8 16 0x8950c4411e50ced439fc644968e0deaf53e6e9fc04296924aa1a3891148490d2e765bc8ea9f3ba38893130d2571151eae2124bcac8ea7a92a56afd1e16073bb81e4587358d4313d1537abc95a4a94d7c57a42abd3e6e25296a4ab2a9f3b22b214dd014267ec111554a2212aad8e286d3d0b51c1bd5eaf97f48557a7cdd3f60ab44649dc35094753742d82b5276254889c4b5d253ba793bab93b2f49dc65054267e13f11475059b95785b148593125d158882be2a4bc455227f3b475118c92b4fe120af9bc75114fe02cd) (br 155 (k 8 19 0x5aa7c41542455b25896a2b57a374b12d4bd29921ad90158d825054d4d501182bfc4505088b06aab1a56bd3768aaf16260aa60996ea9a989525897a2deb1aae732a582af0bd98d14c5888484a96e96aaf3660a55c7b91d3c495234f824695516de3055242c455e1b2c3a56aa93eaf8acec2b5014ad7f12cbfb3e51ac6bda1cb18fcbdac66f222bfa038f57891dec4052b91d5d63af8a142cb14067e444b13653140523a7b344d5b2b698298a529d93e28a98abd3f27e162853182a9466a222f60205f5b8f69b29582304cd21cde29b01444485122ca5234af4b12d480a829588d26c9e5bc4a946509bd630fd8f39a2ac15793f1d) (br 167 (k 6 13 0x4753b4150d22c9da0b6f0f6418bd3351e69c5e25c87334bedb91639c8d7b58c94a9a27d3926448656aba72aac26761bb2b20c9f2b6462132380cfd11) (br 171 (k 7 12 0x86a972b40541141276b1336132341492a4695c2c2ef0991afc90943495354c49ccb52120a58cae121b33b4ac564d99db062a0b184a2aacc8e024f5410cd9598b394d4accb42f4af5dd9aaca1321456173f) (br 175 (k 7 14 0x10546423ef69dc8cada12609ba91a630b1094c546a5cac9c96315e5ec053994885b3442d7aa4a8ea0a3282cc46aca3335b2a4c26569a827d2b5796f6cc25451436cd6646272194c52bcd929e4b090c128ede66a7230d064fc643993a2dc8c6c983152ce8adae773f) (br 159 (k 8 17 0xd984ca54d2534131661d1c9e941554af5453d52612375450b5316ca6cc2652425499c8a4d050517aa49ba6cca6629a93142539212a2ca65a374c525a57c245eb364213998a569ab65213062b0b1b26ea5a5053918f5eae7193659a101b9abca196a5898250d94c5152535296098b2d1061856f334f6d392ba18ced9848bbcac82d5547a2c8ca0a62375614c46098a668cd6cc9612314bd2649593f0990890a3e46234c316330c5b478cd5187f29c972b162518ce5a98b390de3351e51a0ca59463398a5aa7e322f541257214c46692b5ec644e662d905d30cc595b062b3b) (k 7 16 0x1314251d27c82a328e8d92d4dd4f88ce3e973b12547492a3b4b9ddfc52a7627e3a27e336f0254892db071d30c61af4cd28ede2176fcf8dd4f86cdfd6fa5cac98a7684a5a1b37b6bc734f873109375739db1626d7730d8b5cef634ec140480b34e68fb7c8c52e565ee46bf)))))))))
(br 130
(br 97
(br 107
(k 5 10 0x50c65112568d93b2971b9fa0e292a5a7b64ad27e5393e4387114452a85116cae4b513650976d1)
(br 131 (k 7 17 0x119232a90a919caf2ceaa10a4cabca94f8b38e91f5d93f4ed414c55ad12528c9528e976504bb475194c5a2b11424aa32b517a0de2ea0cd1b193b3463a2c5213455a5dae539142928a94ed3958955474bb14ab12a6324ecaa94256cfda2cd272919395c93247d3b48da2dd23e8d9255646f2953e4b6e291aaa56494a2a96ced2353e7248d76d9) (br 167 (k 6 12 0x57aaf6b2944ae433b63d1b54c58972949b2366aa344d995c8c3746ea7f635c50607b4191fa727691a1d5f14b6896ab7958b746d3e24294ae56d3349aa6290a525c942dd568b94a63b1f) (br 171 (k 7 12 0x1632175b12e47cad735fcaaa562750b58ebed392b564adbbb1f9f15aaea722b52b20d520fc575dc8f33ab24e65a330a55ae566b13b5664657d9c6c9451ba5ba7f6341891aa7312be98a7e91aa70916eafa176324685d1656135296d6af9cc9fc8d652d55a2ca39a1c43e6cb769c98d7c98a5a4ec8d771f) (br 175 (k 7 14 0xaee9c39dacb710c5b262a2aec9885de38b7dbd8c9aa92d3a7ab3e4cb1923c9afeb592b3de1c2dcf2a893b4b2aaa6aa292ab29aa8b1b10622a515bc7d63d3556468c8d1e2989cc8f262766ccac92a1763b59554ae373f) (br 179 (k 6 11 0x13d4d56b2feb4b4e58f26b5d4c95d2c52cb55bad73b48c4a67652a3e68d7b91a1642f2634f1f46577bfa364f52b4e6d73f) (br 183 (k 6 11 0x14b23b3b1663f2567b0b6a596bb1a76c9e3c888a5478a691b269f1322972b68a46b7276a9aeeac8b552883b596b5fd2ba5a466bc8496a5e9624adb28f14c4acad1f8cebbb0f6b5fc673f) (br 187 (k 5 11 0x374d906b1bc7b29c97b587d2a54a23d9f91cac95a46c986c8cd4b8da7c4951e53afead) (k 8 17 0x95dfd6b63c9d11d9da7a98d44a6cb4292a55a54d12bcbb76fe09fcbb36c1a3daf67f766bd9f29797b58d11856ecad6e574f62dc7bdbd8c98945cbb6e4c5454f69691e4c15b3b4ad234796b48ca658cf7870bdb18b527da7a5b1f1b0b1e9e168da5669ea624a8cdfc675ae7627a8fab49da4739276a5a472b14a4ad1fb5aa68597b91e9c4255aaae3c9db26dfb4ec7aa691a369fcf97f19d8f58c46e56b1a736b14b0b48c6658da74ad7b5ad531a3bfaa6b5b7eb9cecd611f56a725254595dac23eadb5aab8f085d8f4eadb7e2b3a767efeb9b1f3b09f13fa75563f532e723eb95b5ec675fda70a54d559bf8a54d46f27d1e3dcec27da78fd4c27c83478a78f18bc9b4e19af72346f2e2bc8f5fca5cac6cce4a9d54a9a468da7c46d5aaae3f0f3f)))))))))
(br 91 (br 94 (k 6 10 0xce96a065228f491198fcae624c51547c4fa970790ae448c9595a4fc55731109f1e572529152950ea10832bc9f5c94aa9) (k 8 17 0x9929296a8e4b6525255d486769cac6b909f20d735929e50a6c508c258a8241e322847790c744e5075ca3288962af1424c96253d5f27cafbb84bac499b4857a773747e4659c244ded6b9a962971f9da462beee26e9da46b926e95a470926e91abedead91f2470923e37a1c9b2bece0ad8fa2242ae498a46afaf84c55a516565dc7eae246b913e9dd244b5118492d2157258c9f4d91548d3157ab737a794923e508ee43c244f97f8f91e9b1238f8a92562248d0ab9a3891abc579065690ab983b442e4a5136a12153e27cfe27c9b2a4a09ad5e22242a7d7f25692dbe8e1a2508a13ec2442942b90d668abebe26cb915f37ab850a72a393b4fae49ba4651cd355e770922291a36a513654abe9e135b88feb9252a8d144acec2467f515733104bc2c7b84a8a9d92342e628709f5c93254a9454abe3e27256ae5213460edd)) (br 94 (br 133 (k 6 12 0x19ab128a51ca3a3f354ac4faaaa3a5a8a92d95cfe624fc4fa5aa3cc692b909f41d239899a8e9af2124a6289f144812c572d9) (k 8 18 0x1528f316b911d4795aa535c35d1e4fcdea711e9b14747d1d528399631f53d374ee621473747e2a8723e9ba629f8d7838b94c4d7474f64c51d35cc628a296631f52d1d35c98a2a338f683cdc445358fa6f2ba98a9cfc8fa9f4b4749fcacd746f4e46c8acdd07cd9070bba9a973746f1e14b1f46c98cdc54e6e8dc1f064dd3f46c52ea68dc1eee143154c4509725794b3f2964867f4f27ed714abfcdca58a1b1c1e76222b94654136447a844b6569bcc44ed1f5c9314d9ae8dcfe8e9f04468b29252d920f21464446aa46d57a3d643790e8f9364fced72256a3ae6624453154c989426ca7c98942ad2ed4a4ad072b48d8ce83a7c9ba1d5e0a12c63288a63470f72b2ed9a4c5370a19ba56a8a5a9dc863b23)) (br 79 (k 8 17 0x4452d399ed2a3a95a48c97628918dec54b4a13ec2484cc498a1c91a0e62abc0e230902972858a4a93b425115693ab9123091984fa57cfc97276121f4955c90ad90a68da32838a72bd1925440b14510ba5391ea118b116c88495ec5548952854f0959a6a0c24e23db156256a62031889946f222328a26928429d422891b29e222936d4ad155182992e810cc470e6793db657223c8f90a57aa48f942b910247d2341c8f50b648fa629185323d43116e96aa5) (br 76 (k 7 11 0x47c88b14cd2d488b644446f66a3ab10a14458a5c92b2b5ba6c82fd2e4e6634758a1cc0977888dd98a3a273094ed1d29e9f911479354fe3ecd27698a3ad1364af58c8c25656b74c58496a31572504a135db223e57b349db1468b65630b) (k 8 16 0x28e6b8ead9256a38eaa913b628dd5495a2734723a3db1572464a3a3ea96693747d392edb28705dc25ba8c8444f638b15725a99a07b1a58b2b1d4bb54820475444f72b4e4bb6cc8c14cad6291e2b4c55c96a66898a832b1d552514b0a8250cac95a8e509d45791ed76cc2c98a9e9da3a51d2b3893f47c37a3ecd3155a0de3e952cd2bd1e4748312a4bcec12e7512c1d8faad20e1215a9720cb328d72d12563a89da0d7220c7584b642791e15da3a3d4f0774787f3f9db34f611ba78df235fcaf2c6a5895977575ee471f2721464b8f673595238f8a6c7efe46d234ed1fa794b46cde152cd3651e475315fd1d0e4ed212bcb906f3a89656c24485311bd239f95e2b561544694863ecd2561d68e5c8b247c8723d5a26f092e63ad11415852995a722cb6616b1))))))
(br 136
(br 107
(k 7 15 0x2952d4d53e27e5613f1bbb91ba6982988aca7e6f4726eabd4c55d0eaf887a78873795e4fcec4795e2fd673368e2ce9f2bccd9bc2c10f1b47aa65fe769583fcaede254874f49edbc9fa38a4a7b294b5314852b0862d88fabcee9ec3)
(br 155
(br 94 (k 7 15 0x2a73146d232629da9666c552117226ab954e626cca3528872dd5e6694c919154f85f9d9218f95398851a7d1f5299a2dd0b57e1c21c732c446d498eab34d4491d91828c9fa7ae47326e2a284792e54a10b231cca521715578b4a245cc54a548e765259a950b95dd4d4556d0afb4d56ce2d2c1c751f42d1b4c69291d142dd232431f4d8b742d5ec1) (br 82 (k 6 15 0x12a28dba9928a454972ecb34aa96438f256a850114621ca362ae4a923a3a89b80b040f46923a956292d5c8afab4956c8ad60884a3ac52e4d9336563366ab1) (k 8 18 0x13b1ed0b212b1ab29da625c99b5f5fc1b28754d218497251d3b48d9b1f15752e765bd5746d5391d3c50c29a37233788943abc9c9722e6c612eee254c54d41463d5d58f55cbe2c41eb9a79673068a5bc972a44495a238b7aaf2b52cad51e9eb9243239da623148fac648e76afae63a25c12f0962a6462a8c6291a42a849d0a1849a2ad2a4a785e1f8de8fa76b14c4568675652d62ae4ac8974e61248e7698b750e08146d2a568b28328c9c889274a38aa46c50b935946dd0a38a952c15797b4d5530a34858a4e5ba60abc2768ea2a956893a5095a524a3484d15c84aa0d1d60c7d36b715e5093a5495a98a3a12ad12b5361063c8fe9523490b757215e4d9769515e4d9025c9ac5c95ea36286550e94a5d235353b1cd3108514c95448da98abc2852d5358a9aa62b917257b65629f)))
(br 167 (k 8 18 0xc39874317a618c3b78cfa71456ddc32d976b717645adf9f27aa2a82604b1a7a6ed754994a3a153673465b1b0a8e0d7b67c99294bdad71b439094f98b16cc1b36a31c3c1b377b46cbd93f675b86f1ec9f61cacb984f2f70e3165b314554dd5251e4fe1f863353d59f6e11dc3adcb1518c32f4e61726e962a31cf3f3b15e26caf6892b58d1d51d392149d5c95a10f675654b4f521276a362890946b92bdba6156f564a68a95650e9db4443a9a9d952cd2565db6452e764ad6594b05861829b146b92bc2bc9b23d1bd38a9564554391bc78b93056e46e8ec34c85323d1b17252ca36e98ab72fd3e4ad631825cab51d2ed8f51c9f0a16e95a5c95260add4a1874951d4522b3529a61aa65ba8f3148c0f6a3b78e6a5ced7a18b9d61cc10d2578bd6194a950bd4a8e2645395558a9e9436d16fa6a6291ae5631f) (br 171 (k 7 12 0x13b48d0b0cd9189db0cb795a176f2568ddfc2c4b79da362f53b91a175f2464ad7ac58878dafc30ecd2bcb94d61667caf91811e7a918dd3167309247454d460963315b8bb2b42beba2b36bb3ce45da73212ceb8c8caea92a9cc4caa624c69ab88a3a648784854dacb2d4ec72b106a295a54a63356181cd869196f314d57b1f) (br 175 (k 8 16 0x14b2c6d9c7d4346cdd2623056227858a1e3f3b0bd21d4b9da366f54c62edebda362371d5ea763263dac63f2314a579534358a2e4af68889404a11358fa8695a76bba468aae48aa46732464c51d4ee3ea50a68d946af5ea7c98a7a9c95195a465b4b9254c114a5c95e66af63f0b0b927d9b476764ae362ed1b4ee46096314d12fc253118552a973b0c552c745894666d592a6c648e76b90a2ac952870a2ac90a5667246e2a54abe3eb7) (br 143 (br 97 (k 8 17 0x2d69f2dc9587e5bb1e5ac8f2dd3f3b1775316743a8e0f6cde5daf67d6f51ed6162cde5daf67d6f1f8529ba5998298894515651e2932b07e4fceefe2b4a92e4b13056f6313e568865da8e1634393e159776b51d232988ea56438e7a1c9fb1b573b2c74747815b3b43b1ea3d8dab3de1c4f53114469e7b6fa9e4cb588f0ff4ebf96e1e43651e2996e9d17a6cd4420cad2de7694b04a228e56ced314e6b22dc56b05534b0aaa9a98e1ed6cf8a254afeb3959a5b36c79454d52927e8f1b) (br 91 (k 8 17 0x4fa9b3d4a6123053da2a3a9aa6353262a292b515398ed2c4db165b5492e4ddb1b8626f6e2e4dd4c73e699592a6964ad358dd1c4e4472d92b4754629a98dbc42b8ea3d74a96f4cbace4727c62a626ece6c62bc529724195e4d84e59d8c2b16f6e1136f2c6c5e5d7f11d44a56226c76732eb391da7146b1a7f564e4a3089aea7363cf852a12a34f4b1485a612e6ea6260966b9182a505f09c9d2857a2258268a6e973b2629ca7ab9ade9593db38b19d93d59f2723) (k 7 17 0xa323c4a90652972b111546844cee3a2a5854c42a559b1a973b588bfa96bd2626ed1d93a9a1c98972515594c444a2a9889b2951e5196f61cf73b2779b0a39de3c9892161d4b263639ddad7a6885c89bb4a62bda39ba9f09f1ee8eb3a764e43351f472df3b58c8c84a76989b25353148d72578c521535669822bcb93349a8cda2cc5233057a2e45197e66929a5af54b0b))) (k 8 17 0x12d4a458ac66196e698dda5cec84a3b0b14a5ea37230b958898a573b6189591e86a733b5b93b256b730c84a769ca3a95a3e162cec1a7b4308f2ee86b10c342cbd4787e33e9c2daf65dace9e962b791dbc6194b1876f9d8a5a3e168ddfca1953526629ea729a8c58e8b165c54b029cabb630ac989ccd30a7c7d2c27b674365aaea928ea636f10da59a6c3dfe765bd4b2df094c4b3aff3b958b71629e96e47b1f7b16e30d3d2ee876f91852af4b148c8ee3c2e57a4b9877f8da7c629824752b12b98b345c99b1b2f68dc8d7a031687515157b2352ce6bf)))))))
(br 133
(br 91 (br 143 (k 7 11 0x94ac5094845c9394f5314c9634c66a27c91a55372e5622a26149d3952e3ad12624ca52549292657224f2984884a96a12a53152b7458a52345311491ed2b6724f592c54b8e858c254b54458cc68ec117260a42bd) (k 8 19 0x56dbd732aa8e95a534a12f573b796f1ff16272c5dbf7ed78486029cd25251bb55bfd8cb18a097b2128cb1b78fe0d62dd8c2c6776f30d5e0ff7fdf8bfa634dd7a7b2b13b5347fb78c116c7b2f51e23cc12d43ba8d5f5b08f8e95b4b27695aba2c4b91154c5464db4435e9ecad4680936c12f55e2976f2bcfe0b1346973b0d61d9a625abc9b4fcdc304b3938a4a8a474ad9d91da6c9ede5e93f6709b579bb62cbd3042947f3586b438be215664ddfca094aa697a58dbc6897a608c161abe4f57058a42af14a579fca5aa691a765ea3e3a344b92c55a0a35797261b467217fb1b573b1724dd2d234fc1c8096268a3a5e8aca8c7b4dc629dd6752c68962a5a3cbdb78ac962a5a3efe17b1d4952b48d3f47)) (br 94 (k 8 17 0x9fd2c6bafca326227d5e4c51d284952b58666ac4529163c8ba252a6d2d2ab39462bd62c115e284b14fa566ba3a52d2d4542bd459ba8e9397e8fcd493cacb8aaaa3a5666cfe621ae9ba6a9fcc6a24ad1d1476457e28eeaa5cc692b9071b89026092d4d495a4ea4a6b25a09355251f505254b6a22e52b30cd749e5226c9fa6f35302938a3a599b4748c5199aa598b64254a327cb1a3aaeafc4c4c1929698ed2c8ea96b1d9c5fb368e05d2558fa59628f28c1167bd394bddb26bf946bf2469aaaaaf938d32bc43936579ae9f9b8b117e5196223ca3a5acf2728298b367f011019384794727b7b66b38af52e0e4c67e8f85ccacad35d010b99fa024f9078f976fa15ea0a9b274ed5350c80d5c2e64e2e4bac06629d99b3f13f1f9a8cd19b1f1359fa0f31476d649c5364e4fcfe4721) (br 82 (k 7 14 0x6ca3c9f11f2beae838a6790c16ca1254942366028695a5c8a1405ba9514257c9f8082852d35b1e8f47caf60cf4509b254a02cd08f2fe5aab93130e3e475015784d64a1dab4a124a50a55b2435015a89aa7d2b5c91247d072573f49c4fa8e56a568ea830913e50a12b90d28f95ec16295f4fc4294643abc988d26cc7d9ab1) (br 79 (k 6 13 0x4044691d5684ccfd6f57d1f57b4490a0ea3a02b523a4c9354a4996eae45c95ed920e15ed18e90e25d4d0398bf1f62cfd3b284af849379884b942c55c898ab3354949526e9fc244aabdb2b1) (br 76 (k 7 15 0xb90a33790eaf08a2bd1f3a91f9290acd2d41754748e3e9f97e10f3b5ccdec515ec115e43a1224b093355ad91392e4c190a623653991a525688148e562727526b2b1a266a6b1d1baad8f83651e4e6af591592be03a115e9f91f3511eabc8e4e344b53749ace42b99c5896a5c99b1d2b60e6b83b9b28f2473f12e4dc7e8ec3) (k 8 17 0x4acd70af608a1569ba2a4af6c88d51d9b412fea3a0e41d5e9f8ad8f856966d1424a1404b53745494257b64eb3520241c5667695cfc91a571f609b32903ca84af4858234509404a1568954856a12e43c7ca1215724059b1d0be4ee7e10a4b30c87579314863e15a4fcaf80cd4579427503dc75164388f1ecea2be0256a543a88f56a02852123499a57ad5a20deaf23ecd51c0f695284a38f97e57c741bceb2b0af438c62f0bf4389728ca1485722859a21d5e59142bf9165997e579524b1464b8979f97ead62818b3f4de132d55c6911d2b6131f08f615252d65a3488f25e3ec3083c752a5192b31496619435353780abd825353b4a436850a3c50a5c87619395555e2aa951c531344a18499a7524a2e52a590da21c738489728c875c91f66ab5b2b1))))))
(br 148 (k 8 15 0x5da735f15a9cabc8090640539afc9c56b265d85ea5b0117a6cdc4bb93a574f302b9a764f91ea7d1c2553d1e55a58890af6a2c565646e8e9ccfc5da72a3a564267f1f0a31e5022948941d42989152d24a8f2a8a049296949515b087998aa26122a52a85722dc4ee2ab290ab9908576374704aa852d2d54fa5a4337187278089f0f644a634758823d36254a34851557adc509361157559c5b2ccf2127b188a5269a59ad493a56a3decb3a9680d3d2a4c42d966ad4056290b0d822844f95e83ac58b1d) (br 97 (br 154 (k 6 14 0x2629cd7c339069cabc40539af8ad4053957c9c9f06cc34989730793d3c849b24250daaa733f22b1f0a184a6258a3e2762192e4ee468ac9cd751d1f6896a51d1f5c9214057b1d) (br 142 (k 8 16 0x28450a0e48d3141ca18cac450c84a4a326bc048493292aa22f60247d478c941a48bd594a7a62af47d2d1746bac8a7abe9dc9d471932de331fa589924a52c6447d2d2bd5d8ca543cab423ea0e4547106aa92a330915f01588b29491f4ad9dc9c5eaca96ac250a624b531a4c1e42c109d465014a9013cab290858cc493c05215eae41668ae3ca4a9645676b75645555f53ece4b565ac95b53e4323939311638159450d4f49e42acd241624eaa2955169a31cb4c1aa28a9633b83848e3251612aca729514b4e52aa2a2ab92b3498f84793ea124698a931f2be8f9de8ed103b19d4209aa184a624653949541424ad5893b095c7ab291c9c9dd3d4712aa4c7da24e527908a12f47f2bca4d3e02cd) (br 94 (k 6 14 0xb15155186ac28aa4aa0b64b9093cfd3b505454197623f3b516564fc64588f25552b66cc453e82988ac92a5ca3266d552b9f883ab4bb93c8496a8233567a3857d0e4301) (k 8 18 0x232cd5653142521274dd19a4e966d12d44aa42c112a90ae44e6ce4ee1a3067e4fd3b909bb645590d14052b674843a9065da56a3b3487a695959c8aa9acd27e83c86fa6ed911274ad9c255a21a280a55b3591b27924e871b250b346697321b88cd2769fa1a4399a90d66ca9927666895336b21829521280b369aa513b5950a4ad01578a51bc85509194963e13f92a554d4353154498a1b2124b1923f2b0849d451968d28fab457c05825c89fa3f392328fd1cad1550107b165014ac75a6d544251b4065a9cb4a3adc420cbb2b50a404eb656889549486a62929d483ce437aed2b6cac4aea429dace2ce90c249dc56dea78cd22aaac85752735921abca33679f84aa8ad13649f0952c6e22bc8f53eaa9d932c18388699a752668e167578fea7c9d0f41)))) (k 8 15 0x28e91a05512a283cc42953e2fd279196ea1027ca70fd0a47a26622b88928495a7691a4f19438b51199190e89504a166ac491923588a55092b2973b0b12feba96c8ca5ab2b751e6247c8fcc54f35ea2544a3a9b31a4ae42dd232b2b795e4f87322d9346e46b99b9231354b572b783850d73234ee4e4dc83c8c23d6fc7acb274ed63211194c5211a4a1142a55b82d2a8d552a92a628cabca591b04296872de56334b121d2d2fd1b91859d6f5f08334d0e255369f0953268dac4cd21e4625a954848757d235babe6e51d5303d982a9c85599badca3a5b23a793757dae2929aa9450d4f4dd41ae8acd0e429ac8c2bcc1acb3e358afb394690ade4f01)))))))
(br 107
(br 159
(br 109 (br 138 (k 7 13 0x314bd13b6295a5a97e57857d7d3b63d7b29485350ab30daa2acea5e8314c32f6932b4c495a6319828b52a5399ab445055e2bd7a2f6d65ad732f6964d8519266192f8d73c28cb5c7abf4b0a32ba6c478bd534a557dde76c102ac4759676af22d7a689aa6097f01) (k 8 18 0x4949db444953d6097ae114949d824958a5eca42f6529a8a4db53149e5f210c59d93da4a5a2bf494b4634895a986628a3a8ced536a8b9a668b2b2af29639b172715157cec9dd4d7a54d732e695d252d12f5dc9fb7cee9a25ab9a66a9a2d2728c51a662da4e5ecee8e2b33349ca324aaf17a354d12f44fb16de314bda8cee8213250cec50aa3491432d30cab2fc1aa92a8a52aa5163995ebd149495525a942c525a5e95e5849b52d6a2f54552512c194c64276b5688b1a869db355e5f9864ed8a5e8354c32f6633b51d3d0c39dce63216a61b44c52f45797aa3c653d958a4b465a1a2b52fdc22f4af94a4b05097a82af2a4a55e9aa4ed825f842aca9daf53590a5218319334e192c040c56cecb2182a4ea9a0e9992719b259a848b14e1304bf182539565f9865a9c2a128e93a66829826a9c280cb460abe5309)) (br 112 (k 8 19 0x4bd414ec30e5e51a969ec942f52f30d3d92ca42ac7b9792aa58518ce2155e93aac9f24d7e2f5aa13e49af5a668947093d2c9549ced2f6087f17e9761c349d9865665e27c9acbcc383c845494a498735e8bf579aa699a30112b49d7e689271fd2b61a822534760c2427d35255725f98613eb91359dddc559a32f2fcc390a130509b30caf97882e3d7717f2f2bed6524d9131ac90222caf52a6b2f4f8970735e9422f4b930d09a49b29fa3a6f1b) (k 8 20 0xa36c88a8a2d927471285315c94e9f254ad2bcbf2d4cd09f5c8409429f4858a25e9dc859a0cd5792f2116bbb8ce4b9171568aac499429a841d2729a385a97f29253470b594d7d5614329a99154b4126a95193e2e49fa5ca4953367618a55aa455b440b64c91aa326d826899a5f9570d4046897e5ca029f0b95593f071431b978a393f194a51b237092542ae3284a3662b460ad525e3d90d049e8eacaac0f6cc5709c6324c8197c651545893a6a9327d1539a36274ab13e83a53470718c88a4ea432f1194a5314fa2a909a25cb4c13b194a515485a69325e24e765b1268a99c13f192865e7327654d774ed5614a49dbd654a65e465214553eaf13a1ec4f98d4597ad71b82af446d2b2f4952fe5212b299d84faca5a8a760c6d0d41e5e3645c9aa909a2972d60ac3)))
(br 147
(br 109
(br 87 (k 8 19 0x26a8ec244667623290cec84a66824663a2129594b0447582a12742176168d82a521694a6a97aa458509518de254289328d4dadc4bd1a52afc1d4a5235824c9525f96ead21247494a3a46d8446a3b091329b60ad412b0b27694c344aa4b1d1294553617c7144c6582485292771954af44c61642d2f48519a082f5134d17c9712a26a8a254a13ab044ed6756e93158e9094551d25e6a1830b46532d10c19da9a9a860d6cbf4ce5e4682b46d5e97e509a28925c92b063a183572ae670b5294c1ad8d72f858a0b0612e1) (br 95 (k 6 16 0xc51f465216752648d2554255c7f52b0450a6a42aa460952ad23a4b51d142a5c2d2f60ad45283fc2d214756a12f0b54b844c4915a96e2d4a524d576084bc2d42304978cb544e952bd) (br 151 (k 7 15 0x356abcec609864994f5b50c29294a6c5324ca7c5aae16e49b053bbfd2c60ab653957330ae338bd2049e2b4de26a9697c4857a66a666f5592653a2c6196e5b1a24a4e11c260a625f83a4a3053b90896b04e1868c16652d1033b4ce32a310b4c52141d1d608b58c95223ac19984b6964da66c105f13e9699b1546182569bc771ed8673) (br 167 (k 7 20 0xc1384d10a1609a2a33349d314a92b44091a9b18f51d2ec304754296b04e1344cd24c7e2babe252838934b63ac13354623ac152883a43294d50b57d524758f15c2963a86d354157d8a619fc61af44d88ea848ee3c42d43651a25b55c854b4feb712d12d8e98641c531ee16a16099a22d7a14296b056e6f) (br 175 (k 7 15 0x1930e1154c127676a68a1424a994a6ab719aa70c13154a2d93a3da4c30483a8493948a4b04504ff071a31502a9027fb18e319126314fe2f0d18a8c18c8fe76344cd2b66aa320e143294d5468594e8b1294d5465e916730b724cfe53956669166f) (k 7 20 0x3463a9d2450b4ec97186569262852ec115a4d97a730c530c4cd5b9dadcade059b42c455595567699ab6a1e9c519865295c6f23a85aaaa0a878f1639da1699ab6a1d94d24eeae0978cb54d13349da16c1276c5508d12d4cd3150a146c107e85aa454b0d260c67096f1d0c1465155bb7f3b16e4b9264dc2c465159da17a70c15b94e6fb79fd47))))))
(br 112 (br 151 (k 8 18 0x2729ed6d0b4cd3b50cadb769da175f051957494f6e685a761870740686a3b169aaae14e30d1e3d95e7328c9f8f14619c90a0e85abc732429d8f6a33be8c56e1a8ea36434279771d558c194661c6d212aa68c769a858a33d8218a6258772e556af1cc5b956a3838595644a97a6f60828e1a8dabc1de1abb52d9c304ce182a72fce623660a3a5fa43670bb8f5d98c5f8c6131485765fc345e96b074755612c5e94a37abc37aacbf85837ab252af4bf304f68b) (k 8 13 0x89534c14a4ada5668a9a60c745bc1c5357e689355bc342fece23cbfbda564750716cbbaf92120e90cd490c771ec321a16e84b54c39aa8228c9d2eb4d25cc18e89753cbf0bf51ade37470c34aa7a2957e15252a8ebf354c3868bf52d675e8c30cea3afd679583f24d592829ea638f15e571be4220ec32d5a30b1a3afade16aa323a2f5824369a8393f1e25c5b92e618f65bd463b9fc3446f29d0b30cff5f21a51a022f63a90abece2677f31f6f31921436573b)) (br 106 (k 8 18 0x12a9ec2c3fb0d4750423d5f94cecc783494b194e5314e9294e6168dcbc2bf499797e0b724e5e3797e671ccbbd183c92a732ef1e12655cbc4c6025ca530b4590bbd880cbc465015765e949bcbfb3af45492a9ca82454bb2560217280a56133511a24f221c6c2988948bf56d155ea76b528c22e5ebb8090b4ed1512a459473ba765e87722d2729093978bd85a5b3160897986a3b04a94ee322dcc325b2984c344d5861475f559494d68e25b359d88b28cd0a9aa3ab71d4e416ac18ec050d08b1476743583192368ccc445c1e5e17a5aa6c3fadcab85b4484a368a8d14252d8e898c24d185a772b) (br 97 (k 7 14 0xa392e5db4428e734a90a5a976bd2fc37976478ff210a5548c190a1a26460c75a224233a3cbf5ec2c2431d3f890a7b6f33cec688bf6ccd41ce0e988736094a2e46098b214d42ed82d18ecbc304bb5e8304fe5292f671de1729) (br 91 (k 7 12 0x2421a260d9d59af9671567797abc4aa9690aec57a960f660d9c60b0ba39799c3da56bd87b3057e3796713d4b9788aa3c9b17a5f16c6297a304bd16c9f7b1352651d6882a6bad5a53214bd7a770d6258b649a7b2b578af244b510d346ce1ee5649b04ff0b) (k 8 17 0x2ecaeb5ec9a0e64d07a1a363da9666c6341c7bac9561a24ea2c6349a6b2f20268a6a4997655d1c24d5f3b23a46883a56af6695a242549a295abd725f89921b296292b6c895abcb523c6c98abf338ab8ceaf23d2e2beaf15622d3622d7e29ce617f7b68c8b4ad5e2bcbf25df4458965389da6283c84cd4bd5e25eaf55e3c334334bd5e5fa4c4871ecf96756c45aae5ea78559261f8af211a26c97298b342035b55c9345b463bcbd5e25631956498f61f95fa72972f5fcd41a28b3055b68d8b97a966695d5fd1d7b0b08f2ac6f26c3065e5592f2fe16af46c4aaed7aa5))))))
(br 151
(br 105
(br 112 (k 8 17 0x46d0747460a4a8ecaca492b211825295a5789d2946321d765fc340f69d2b443a96a109d2b49e9590a8f142835b837a3c875d86f23c83d9c5dcac41d4c5d91e270cc730fc5742d5e1bc1bc9e57d9c3f31e5710a8704d534daf482a428691b4ad5318c874450d44a162242e4ad2d49ea326cf613c51cae622bd0b4360ed10a7258aea98c62fe162fcf68b16f5e942085b7a8ea5af6625be9a5184aaf54a538a528d5a16e9893d391cd5e142caa8f312956a262a6dbd7e9f) (k 8 16 0x545332863241d31688b7a4caf5c8279169b18cb7a4d8208b54e8aacab689085185264d99a5d95e3653ea516f4df0abaaaa9a95365d474a68a8dcc44d926c188888a5290a32890c5889256c972a5242484af5c91968843d5e23312ba90a8a12753a5c1e0a33eab85fb7cad8f52c8b14b4866252a9a9f0b9b78cebf052a4e564fabe16bd1214642253195c2da294898b463a4e90b4a5195088909f5e8bd50cc62218499254a152883b455a274af214989a30542c98a7252c457208968c150b5a98f4ac4f14b112562746f29c9ea5c2d82b7))
(br 141
(br 130 (k 6 11 0xd14d45ca8a8e85db44ad70868c754fada2411349689726c8d1366828c8b7544c533468b8642525459ad342e5195e8af4fa6aa5) (br 106 (k 8 20 0x8ca6ca726a9d28ccd0b93796e4394616a4c9470d16e61b44ee1bc4f1b4c628e5618d162a4b528d3e4ac8b27c1609d2849e51e3d2b13a51a7c3231e9593e45af4775cc5bd5d11139492932b4d50d08d55569a4a226d1acc41dd8663f3613653cc4c6959164319a5ad3755c37dcc9f13f119897c17c655d86293d365197e14625936319764f2fd6e03693d6722d7a4ca6ca72928ca029a89b285a29d1729ab34de2a4372fc5c97ea34fa242024ca32bb2d61a5493e10a9f0fc5721d4645a940c69ba4932508488774eaecb9284996892a458bb86a564359f4ad4e5f8bb18c5da96aea1a9b29c8321a68a56a35b85d9525b94f491364188ea7b442794f0d10d538ee734ad86c1) (br 112 (br 96 (k 5 8 0x2dcc31494495abd09d2b68a15f415252a52d4b0d12a3a96b2117752d6ea9) (br 82 (k 5 12 0x5baa4d92b4b52e4bf0774d4de55d0e54a56bb27c27c7bb7a8c8b12a5485b28e56458852a53eaf) (br 152 (k 6 12 0xa89e48d2841494b6dca9288ad50a833514b5466a6513dabab2aea96751423d8cda9b354e95a5251b7509f4aed6d0949889575466b4513e55cf6b5) (br 61 (k 4 7 0x2dcbf364c98a3364b5b7abb4d1464597f5b) (k 7 20 0x1b285155955d49551535292569a286a0260c632ce95ad657aaeb7a9769138a291b495e50143486caf7a5245dcdcbe336b715a632190d4075e5e4ad4350152742534655052b2df835af262d29691b49284ad26aa494953e9ad14050dc28ad43501bba242dc57146874496b60ece21d163189d61d6cb5))))) (k 8 15 0x28c7b4c443521b8b2a254a53193294b04ad2e45797694b142b531608af2957213aaf15e5aadc7b27da212a2dda7aa94ab296a4fd2415e891ecc12d6b2408c15bc8602564b3aa24fd151d18f22eae36937b794953e03312ce458c65bd6c1bd764f916578bbb5a942959a7b28a2dcb65252b9b8a5c7a4214e7322cf6c1888add252b48480857a97492b531609731d94af48097668898a42bd4acd16090a1455dcc4c501f97a9496cbb4a8cab2967a2b045da9622c3))))
(br 153 (k 8 16 0x1c30d354a08f22dcab36ef22eca92b4b926abd386422d90f110851cc2792a43aecb53349d5eb5e53c742ae8b28c2dc9f228e22dabe22202af949b6928bd15edb8c857af4d536e3aa523a1535ede62270a4217a5286f9f5bc88d5c4315267046c4525466f229281286424ea8cbf14a54873334a90e6549c77644529495192a6f22a642af6d8709dd671b6a31525dabd6ec1182668adb45794046ddb4aed0c17b21acd563a385394a4d586d341ce322ec6794860a9294aa32517a5196a6089c952af5bc85c307) (br 171 (br 93 (k 7 13 0xb6289064b50e55c34528a54d5562af262956ebb8b7ad9864ac55a2c9babcb730e624aca9a56b760c4425aa556c2fcab45cc45b97ec188a02294c114e5ccc632d52622f54a4c45596e8990931224a58ca4b05) (k 7 20 0x24c29d0192875204a7909265fb6c1824d6029daa6db90a564ac45d4cd5a56c1aa6c99362d926b70fc4b106e113156c989b57a6897e668430b690ddd8d2769b60b6ca4ab64dd79989ab22d4aab88a4a22c88b6c70a6b2b1b270a943169bab711495216da565282db6c39cac8b7096ec118224eb64e53595a5b4d85892cc54d2960a2ac4b2de32af)) (br 165 (k 8 18 0x36c3790f9f152569b21470de16a9e7d7a2954d5aa7c6ca4c49a9c6dafc1b6acaf4ad378db12d7e4394e4999c23c2b48160a62839b25760d535e84ea0ec19b2bd2b4de4389d284d91b70717a6ccc54d4f8c15393cb590e1c2b529ca9294ad0aeae254cec48d252d3393b67ca163f6e293194ad21476de2348127b044758256b344c8c10dca952b15b636c27693194ad2926b0109360a5696c35aa16f214d4a54ae0aa304595fa9c74a9dad7a86868d4d055b81bd0d4b49f8f1195e90a96a0282a1b5312b434de2d90d42e0c10d3793f1e60e56330fc4b2565296e576a95115c4349f8f0df6b22d53708e12f4d94b55b5350715b41c9e459b2d5e7ca996e9599d0e082af4d1a8886d4d3b314b49598f4ac778e9c2c129586bb) (br 81 (k 6 13 0x808c54e531216228eadca51c2ab24c4650d66a22529c22d4a55b97710c398869b60b6c6888705156198ab95acebb) (br 93 (k 8 17 0x26cb708ea6cbb91f5b5cd86232b73450db59dc17c7723b732bf1a16e7720c670954356e4f06c2789d3611252adc1b42d4c474d5a9ab64850d61d9c29d6e4485b9dd4b2b13616e9bb398f26ea623c73958cc465a23561a264e19092c4d8e62954e0b242a0c6b1cca72f81f56e83a6c7320c9e5f98c8cb36476b613ca8c4501414416bb194b71e2631141498c6525a9919416ce098a860abd17b1130c5ea223bb8642415452632195856c5f54e9a2f4c360a6295c7498a570512dc7aa695c4460a7298c65a22ce95b8496af4a49b29cb0cd5869bc414e144642958bd254a914b2b429114652511298c852b262d137890c14d547490caeeeab) (br 57 (k 6 13 0x9591a8697e41488d6d434ad6b5e9bc28ac12a4ad4c899a6895235c25a97e2336b5cd5b1b4a0a8b312334d5eb6c12ac16da0a9698a931315e96a6d98a9f) (k 8 19 0x13b1ac9b5acab42c1bd7335936294a6db16b62eee4894a9f1b60793f2b1820778891e2b111a9b068314c446a6d9b36c19ac40a025295b4c622ab22280a5692a1a9f222935e84f8eeb3aa696af488b450114a15cad07494969364fc35c20bd959564f9ac4b24c9b8584657b5359d2b82898a9a529826b14c5e94a5a9a28c99a88aac936de4c1129893d534ac255195e99adb378be1b66fd58ce0c1cdb3f2b68d73111558962adb64456e30616b9e4c1826f03db619956b9eacd6152ab36c3598ab7298414eeb72945356f5306c3316e5292c278a9c9b56ab0bd294ef0b41885e4cab0ee4c489c9b6d36430859dd6e5288d294962944b416ce296562aaa296b3119b4d0cd4a9424889e35952164692251ec10d6a56d91d1a2669529cb6d052dd265b)))))))))
(br 131
(k 8 18 0x23c5c96a2f49e3fa7c5e8ee12d6897b6f53d6ed30b93790e4fa5c5ee0a30d0b36e6a5bc54d5e4fac6a5c2cc312e51b6e4224cb3aeeb5adeafd2cbb34e3a42e5a354c336e322ecd394d0c70836c93cf893518e69f1475fa5ade27c8f4b88ea535f5bc4752927d3d7625a8ca52bd037adcbd8eb45a60d34797725466af4716b579415bc94a7a54a1b6ba7ac6c1a9623c53d053549e0f8be37adeb70a9278e65192e9fa38a3aef4f17c9aa5253e0a8f09e4ba7d871b0c157d4f6d84c529afb1edbb18b3a1b4b708db17260b54e123a85a2b4f23d2e42ce15794f46425926afabcec67d6f1775b85eaaf539ac851b708bfa9e5eced4728d59135a9c865333)
(br 155
(br 109
(br 171 (k 6 13 0x974cd0b2dc4ef5e24d25a9a16a7885a0a7096a68a5c85a2a7314c8bc789322c7310ebe1828aa1692a6d6eaf) (br 165 (k 4 6 0xde5ba174f17c709aa4556e9f) (br 153 (k 6 11 0xa7afe146b714777b7931af93f1151d2505bdbca0a86acddd53578a3272b7a793f1d29a2bc9fa092bafa5315) (br 75 (k 4 8 0x1cc936099b6b13655d0ca1e3c9f) (br 69 (k 3 4 0x22a94a0aaf) (k 7 20 0x1112de92d7c27e2280d3c2920cea31ced6ada875d14968983154e63a2629cc760a16c738593188a5a34511414b5c2c9cc54a59592b16da366d8356c5ba8d7f2834327e421214b54560a6311494a508d27e22b294aa0a6a94c54455a2509c252c16c628c4dadd8f27c359464d93f63c38203454e66290c45050c1a28a2d25655e6ba96a731d067b596f0b496f6af))))))
(br 144 (k 7 10 0xb7aec26cc79f3788aa0b2b57860a3aadabd31a9adc45531579a62f50523a82cc6a69f0ad92f11416a64faac5795260aae698c12dea5c75c20b98aa96abab6b782898abc9f55c975585b22270d8ca7b4d5752d7b3b) (br 94 (k 7 15 0x5053352d31262b90bb4a92d4c549ac855abd3b66c44aca96e115f53d76d517669a3aa5ca42ecaf8ea5a47652a599b01297251114a8af9aa5257d9aa595752e766ac541a298a525c9b31555ca5578875dc140dc43b4d3e2aeb7b350557c2c1766f5b888b4d051cd3e4155f1b) (k 8 15 0x1052be85b548291b7091b6a99a0b3a7ac12e4ad88adc2bd565ac142e69a528f642d4b6096ae10ded595a542231b4ad7215a891ec95a5292a95315b8b529cab2744ad4699addaa097264ab519a7114258a42cd36ca7c51899aa6a78fe54cb74fc442ac9fb1aaea5cd427e23096aa3625b112232b494a393f1b708384b757d5d4b85aa4998932562b65a98adc4c56e9f2ae22266526971d15988a7b2d4adc214b70c74d58092d12d4c55ea5c74a6cae0a33421c975d94669a971d4cc27e8f2d12e355832b8489592bababc5babe2f95e4fb4e1627c27d4628e762bcb55ed5752cbb8290534e3ab7087699170b0a5a8d335b85dd7c6f5596361d579da16d58a85791d4d45d95f05b586f17c9fa3ade36d1))))
(br 163
(br 133 (k 6 10 0x67d8769c4b73e8e99f3064a4c525b78bdade563452bc3b4c1b68f476963da8697095b4c609a661a5d1f57) (br 157 (k 6 12 0x2dafe36c6fa5a3cbfa7c36ebe4b525b796fa592e1f89e3051ea353c5dd4d4f91e2789f1bc4f9b74f4bccc4d63a96ace959119492b92a32d3) (br 141 (k 7 13 0x4f0bb34c8bc392b22eae4bafc2257a3d8a72fcd328d4a8f176445354a51d4159f0c1c7a56bb478d12a50d23c96a8294e3cb3cae9e4acbd434a95fadc8e91db7afe439294ae9e2a57ec3105475354a54663d1617f354752917262c45052ee5a93ac34b84bcad35434314c3436226c943772f4629b2d331e8b5283de3daf1c261a5c4f52952d5d4371f875be9a9f) (k 8 14 0x558c637dbc9730c8717a4791d5bd7725ca5559879f151afa9e5fe1c27c877084fdbd8721d7a5bdaf2df775ed6ed31762d92e4588725c4f5bc6ca7c49afd462ec971f892a3ca628c5ea0ad35bd2c445054950d22292a3282afd7630cdb4b85bc451969d5c4f8de2fcb521d5955cc6559b60bb5e9562ed6f110bd3362292cd42e5015e9aa2f66b1d2ee8eb6c88a4ae15282f57eac99b1136c5d62292b84444a72e656a9c7662256aec750d19b11a68a5a3cbf256a32522f63adb1bd8333))))
(br 141 (k 7 11 0x15f414d4bf3542f56b5f890ace959fede4d5055ed1ec30634ad351a295a6ac325645c151f770de1768f28caf95863bdace0d669946af4f88f1114ba7d864c52959c2ed2a40894a556f2b2229f0c394a5688aa4b3a2295a7a9893ed10d288a9a95c36d74f) (br 133 (k 8 15 0x25a3c93256242c11b6c347a5c36c875de56386422ef4317a6769cbb8ae37a3c93262d7a7d5718223d43948a191edb8e8c321c934d4ab91edb27e4297a5d3c9093f6314b47a5652ede16f21294bd4d4a5cc50d17a59c68a7d6f1516b2de972911eab88a91298b445facec15bcae9ed31565b8d622a5bac655e3c9e58ea613cdb1214f535bbe7c6d99a90a776f0abcf89e24db78f24282a7ac789e6dade560fc6723d5716fbbac62b963b59771abbbb1edbab82575e6b36c4b0d682a4d6f2ba786d93f63090a0abd2b6e108f2162a528beab25adbc78b2c953b4d51127692c54cf8966da9f2bbb8db54c7f57a1abc286afb1af611ea1a2d1da585242d5c282cf54d95a7217a55cae2a9dabc9597aa5b4eaf5f) (br 153 (k 8 15 0xd5af92b2c690a9a98d4d6e57c971a6b74397f13da9a56af2feef1107f25d5f2ac59d7f57d6eaf88cec2629ad4cbf5ba822fd0e2ad4142525af8af57e76e10af2fc7f15eb721c2356554d5fa70d1384bd256adaddaf578a6c56fe304b72bd7f7715e669835f8894d17e97294809771fd5f68c566a15b5b90e7f07e6beee4e56eaf15b5baef6f13d5562a92d7e76db0a36a9c209dc9a7d2b5dcbb13e27d0d4aebe94ecc2eeee631114fabe95a3b9b5b8532f5a723c60898aeca52d4c11f91d69adc2b29ea43114d5295b89aa128eaddc2afa98d130427ccd57af4b393ed50d66989eb394d4fb86760bd3169a668bf4b977485825dc9f5145fb56631124295a5a16ec1404e194a6b0d0972fcb73054d4c6222fcb79ac24404d797b5b448bbab6b52fd2e5b52b15e5baf5824055b98c742f652a6a568ea95b74f) (br 161 (k 6 12 0x14b2bcd31a65dd4cc32c64ba96db05be0aab42492a12e1356a654d5f618cdabd5357d4b6d9259ad5c484e16997f3874f135c7ace95eac272e1b6cb6d5abc70911484ab6dd8c70b4eaf3b) (br 165 (k 6 16 0x414db1b643b4e18261b6d1e69abf3b1832ed6e6184b5471d252a0adb21435b606196a62b6d2eb393e3384bacec11016dda4ff1d26252c1498c34b38c34bc543853eb3b4e774f) (br 167 (k 7 14 0x34cb5ac6ab890c748ac15a65d888dbd63c185197657d8ebeb716e458bd2dda648577530a5a48c1b69114250db192e5954d4d6aedb2424451d59d215db0c16d6e2dd4616c43136478a6bb89ea36d88293a9ca1a95a424162ab7b3aa62dd6b1c26da8d3e0b78ea52bd2950d5bc95a0a43642e1698af1ab90a5adb2232b15e95c346a95f1534eaf3b) (k 8 19 0x29aa2af4970af82abeab04c6a6af15f772ee22b711e5fabec32a62febe45a9ad5105a997657888d4d4d5ad5f55986e11115f95347a9a183115945255188a34b1d4c46d355edb16e619aa2ca46abdb684a0a2dcaf0692355edb8aa4b350f60d16190cdb0e16096a5b4793554cdb24c8723efe315535048d2c6d596e46c14a5282b291a34866bd3864b282d5ac62db84242695b87edfaeea0b1e16eafd9425cd3770cc90d044ad5292ab28d2d85b9826763c471dc7f2829aaca14ea9bb84e5b0ec1fd36430ceab2be5b92b22baf5feee6bb18adc852b49490a57650b64da3756db0c1344e12bebd6da4d5e182b715ebd0af90b85a73b)))))))))))))
(br 131
(br 109
(br 147 (br 67 (k 7 14 0x4a50bb1aea4ea12a322c25285dec9ea58c7af4b72528eb14cd24d4617a41a8cc307cb61264f28ce618aa324c9745d3c2de9e3f0c55192eaf85ea5aa35b97c669aa2823dce4914758a28e9e4e51d384c528d6e7f) (k 8 16 0x11d1199da16a186197a43ad8cd356972f17c56cde52e5e85cfc3365e5685493755474ad17d7a8b1551a45f26c70ab4709371d5e96617cbd5aa8c57c59a76b2cbd9a379b27f1552931d2b71e475392b47e60d5b05e33d0d4d2874142c668a492b1d42d824d8b16197b42d2359d3cde1b24288595c6f51d3cbe29cab304538bfd9d4b598a34e491a79bc183a5a9eada471d55539bfb364195cfe277bf2aa9c89cd952952c4ed6e766f08356c2f0fcad9d8dfa725ab295ac597b94a9aa0a76a1e3e7e9723a858489bc9b31e8325a5fa78378bd41a7227ced35af83145edba459b6357f20c2755dada971d4e65e2aca928c9d94a8e8891dd2296942c114a48b144889d8eb54fe568c1d25ab63c3f16c85123a7b3ec79072d17d3b0a5c76fe41aaa9c90bb79fd2eb7)) (br 171 (k 6 12 0x246971cc2474f10656e3c30e4692d1d2e8f57c4e48315c874babe7f13519a6c98a60c952d42c5ff1f214b86696a45c950b4854e57cff3f) (br 159 (k 8 18 0x17c5ea6c62a7c70a1220d09384915295255a722949b1f55a2f56217a912b539599a24e50517b25485156682cb2946521849b2c54fa8c4c4ad51a8a495217094a19d2142c9da0b194559a2f5aa61a9c8aa168ca5a908d1212c510b39856bdb0d3e18b054b492a5b3b4d50baa890a16c1334d156856e328a8d994cec66c2e723646096a6299b25262252bea4a7163d4d16e76a0a0b1942e8e97212689b21b250acd9a4ed4f25296a4a90c24cd6297f555827f) (br 75 (k 6 14 0x292546e2c2acf1d4550d4d52513b2a5a2568e1598be439b22ff096298b5ba7c8f1412dd474db176f09a939527065a71a5b6cb3b2cb432cb0b8e88eacb374d54142e434f) (br 183 (k 5 13 0x14f385471372f14a70897b04e12b4ab8e962598e16892f66a3c5b9fc709636696ea7) (br 63 (k 5 9 0x9b3648723c9329cc112f8e93e5a9565b89ccec9f4752f62897add82a3) (k 8 20 0x12f02f13e5e47a9c8724c62884b44c55aa7c568a4a5ab9d8e9e5380cc87b1d7c3368f8f478c524487374e13653ee19979794f4dd4b0d94fdfc9db2eadcbf6e19b4709493c87b188aa1694d8cbf5f5fc9ba5a57e965bd3c26cee53cbc5996e5a9ba529c26ca7f3e57c9f10f4f05f27aee4dcbf26253471bd37085a964f43d3c27a96afa3c279b29fbd85e962599a2a1a968f64c6f14bdbb26cf96f4f19a5b8ee53cbc4b5ab23cb7a7dec6e12d9da524a6bea78db9072f57e968f08e97e5eb71224ecdd4a612529c26ca7f0ea3047929466be97b264f08f57c9f7b5180beafa96a7d8cafac68351a3cb7c396c314a330d3e17a68a8c932cc599aaa71c259a7e5e6706293c5699d3e296c12ccd15ec6727662b3e33a7d4618aa326eb330d0e73)))))))
(br 112
(br 79
(k 7 16 0x27251e6254cbd4fe6a26a4996f535ae4228caf4fe5e48612146a5c852f85a1a17a24d492f696bda8c972be3a5dc50aa2c6b068fd7d478db442ccb78fa1a8e84b936b78db5420b3f2a54992a3e8d8a324b3352c92a1aaf47d1b5e8bd6ab64a394f2428ed0d1b4bd5e13c672bd2f399052ce2b50a46eba2550b4c5054852554d2f9c952af9f8564853552a82cfd2ec3)
(br 142
(br 104 (k 8 19 0x12643a8d1b25c2f4b12cd0e4bb4c4792eab2364bb0c47c43cbda625e36939492f49351adc30c9e1d966123a989e59dbc59f0cb663c5bd9cb35181ac93b7c8c3b9670b4ece642d1616f6f2deb5d9c59edf8f24cb78ecb322f562cd67cf89ccbd2353d3150459c9743167372b68594997c9f262dc6196e49e3d6754c8bc39232ac98a9ec32dc1bc8763e4655aee5ba1727bd98f5dd6b54d374ec9cadec62dd2f698bd212a4b0c59a4cb5a46b3b0a49ade36af) (k 8 18 0x97b0d0b5ecd358d4b0a5cbcab6697249c9746d8646daa698c33556e49d2491a36a59a62556e5c94b49d1b6a93b4bd4f57d2356d1b12b7b61cd45a4b951a5e668a3b3430c87579166996e34ed6a3cbe9222e9630cab51cb748ef625ea5d26e2172af2dece2832746d4b9a96f58c69a2c699125cd2ea6bd15ebc8d3988126952b55ec1aa82beaac13bb02b289312f42d2ab2b04892e69242931296d35e898956af2f42ad2734d4b5ae5f496682df095a579aaa9298abc57a5c5cc6d8721))
(br 156
(k 8 17 0xa4cbd3b4950b27f1f1255866b2317d85a6a23e4ad55315265e27a58abe47210975a9622c458c2c81216a9a5e871624893aab24c49ad55e24cb55856d4dd495990b4d53b4bd4751b4454a4225ea990eaf24c9728da2dd2962669dac7675ec91ac753578504b248c9d46b712354d2f579665b90b48546b91669793f8f89fa970b2dc4fd5e45a932f9092f25f1f68b4c6896a548a4a876f29e91a76b324eada868fa7691d9c92d4c1676f91aa77b276a9d8c42d314951f2432354d0f575788f2d404ed1484772ce4655e7697abce616c2b2829be761bf6642f4ea99594d65eaf9f92353d2547c50d4f54d0e2ba8f572822bc8f9188f9d8a7c86172723e47d314a5259daa6a3cfd2ec3172afa8e97894acea64fc73619a651d0b4bc85c9e92d9)
(br 86
(br 91 (k 6 10 0x2a441926af0af47d2a47da24a61a28566d312a4850968b7434d5e48952bd13b0d641d9d7b54d5ec3) (br 83 (k 6 10 0x49c8454b34529562bc85669630d2e4d32424393515f7b4fd2a18f27a6aaf4fd5231b0cd92424a9625188b4fdb22f69fabd86bd) (k 8 19 0x21691a7649acc85a7649a8c22d46ab0d12cce6c3034af481909ba68a0a5c99a17a4f0ecd34cc4091ab322c56c96b5cfc59ad69f90c9090a6e9a668a465e344914fd639d8b52e4d313254a525a972699a281234a52f61611a409cc5b097c94dd4799c47aee6b34ec7a5e8320a0e309252591a52a509294893a6f618c0b3695414a315342db54aa0a51e5451a4526af10b36493599463455634452c2cb321654a2d3b54c37c8c5192293579fc2a70b2672f579264d9562aca92849359897abcab5c8a9acca923c9b28cb96c8b315e4d966d92ad7a2a6b39672342d4308f9cece31967272868590b4a64f7b11f37902a3d8c2bd2a549662bd658697b1b61a1c57855b35665a9ba5c8af28cab60849acca32a4b96c9a697)))
(br 163
(k 7 11 0x5e99a58a1cd125c4a49149a16142bd2e4d143a8c4fd1e182689171f4baac8f91e53d6f3450d4b82849154a1a339a2979fb0c54849a8cc35ea16304ab354bd30e1a91a9c9a88fc6d334b9464952f47c91345a6b7)
(br 177
(k 7 13 0x9da0a2f4a9354d148adc6697a5aa628fa4a10eaf29d230b11e4150b14193847e3cb79d9214ed29a1a455e23c3798f23d22af9f84796e59d05298db0c06f61ddd2209157b0ed6a98c31ee76670af29d4b53c0fc689bc87578fe4794f271a71f858bd59d530d3a9a0b2126693a76d15b89da7aa0c9c47abf290af8591e94c855754d4f15f1f027e3da3a097b68e52b3c6d8683)
(br 65
(k 7 15 0x1825b9868dc34ab99b2124250af4d118624ebdb0cd39a8858af91b34b714997a46c102daa69557af693b0e422ac42ac42bcde55926c1216d9354d31826aadcadb06a9a9e56e4ebdb0e1a18fb7927b3aa6bd97b59eaeaf0b721cd957ccd4b15e53a2c5791e5bb4c52e5e9da1698a42a35e8b7a972f30c97a83274ed092430b10b93c3430c871bc93578af22d56027c0a76af5bc8da355)
(br 170
(br 51 (k 6 11 0x2769559b34d106f24d5e24da6518cd53af4b52b2b58bd91aa649b0459d4f93aae4ed539fb0c29caf9788f17d1f2beee54cc3438bd42cc3378874992f47ed62a6bdabc7f22c84a7b274ce4691) (br 44 (k 7 14 0x6c9a7254d42be4a9892a51af4d142ca0c2485a5ea0c34a4a7e9a9254c4955e9ba68c7c1a26eabe826ca624eeb28491660c8c2bcb148d9a5a96e2cda229231cbc9348d8218d2c52a6e9a2af61c849d93f9ea0a9ba662b3254153d5465e495094f53f2f4d18f8449635953468d05059090d19b2134468af64691) (br 37 (k 6 15 0x364b593a9c8719a93b0e2cf2347ca4a6ab396727c98a1e4d5324cab42d3b9f87521eae21cb72ae661a243acce6af10b24d5e4394e2bd568b1826a96a559a25b9fc85a6297a3ed3) (br 30 (k 7 15 0x16e34d4e496c232c353d4c44c952849416a5b2304bda4a5454961849b27d07b669b217ab760a2486b745b9862dc9357b444354127f259da7a9ba0a9985664ab8d254d515414153d5465e2cd3f2f4d14253d8f8d1334c12f4c39086897b2717a68abe4691) (br 23 (k 7 14 0x1234917c30cd33a9dc8f10492aff61090a6a5ede53d539354f4415982464e9aa3c5e99b250bd2f882a7a4995310821b220ea566435354f537b0a627d0c33061a3191654b744e8fa2bcea16e7516edd25e939bb912476d4dc8e15e752f8a63283a8761d722b69dcd615e29598dd0af374eb1f48d1ed1) (br 16 (k 7 14 0x856197a49abc7f0ae37a46970a3598c6bdaa6b71865ba4e293219787d928b725e3e12624edeaf49d3391edc09e6b14cb326c93578af3f849abca7458bd5192569e6c908c20fa5b2d5523ca1227ea5a8b59624d94272a2b32342ef6494d1376c37f0c3182afac88b344de152af214bd47c92ced055b9274f5374951f4ed264352113ad12f64691) (br 9 (k 7 15 0xaf1cc8b28c7f29c9354c3055e4794e49c8c162cd354d137c2c5718c6897a49daa69adc4fc1f8af574b96e082a4a55310de32c34d13755ec324aa596e9ea6e9d8d352d3f97a662ac579166897a6f1b29ea0493276b7939095353d48469a972f42e3e24e99aaf0d2ae6199b2154c57af64691) (k 8 14 0x42d3530cb7276a7a17272622874990cbc2973b4bd355ee92b6921425bb1f186609a72502724c379265bdbd5e15f8f67d5b4be4e99c8c4d53b5cd8facb124952130692506124d468af32115eb29b28fc272a2b32342ef65146ec951fb0dfc97a169d890cbd3b415022972f54d054ed6e27f2147d264bed61dcb34cd5725f279190b4144fe4a68cdd33125a4a9aa2a82a8a0b2f24a9f97a68a131f2d6214bd97a9a82a17212ae938cd90c8efe9123e48d314bd1f2628fd5d5e42cb3956af0530ecab57a6b7b938fe09357957274586f1fc5b956af15e539568b9985e9a32725e5b95733518576432f4349342d31495a79b))))))))
(k 6 12 0x14919b251f4a157493a6649cd397a8230d59364cd919238dc34929433f12a668fa5096e6e9b26aaa484b448692a68942bd1825496a5b9a66697b21)))))))))
(br 130
(br 104 (br 97 (k 7 14 0x23b2f50cc9d4c475314b676a792d4c687635ed3525aa0a6b1b091126ad58d5f570b1c85314b51f0569bd236b2628ca5b3b2628c8ad8fd4d2f57cfc9f93f488b24fcce4ed3f4193e2be3a9712d4d68646d5fab8af23c9f919358fa5ebb) (k 8 16 0x12342c9f2b4bb58d5926ea7ad691a1697adcab09f58e4296a823aac44bcb757a16968af91a2a5b49f9a3978e6af4198142d2355d2d9b857add4710ea3c2d2f4b4b1c8693312a648d155748acfd8755c59d5d5b963632b55f3b1b24ed5927e8cdc428d7a6a96f4b46d3e27cb13544fadec61629692e85a36a334cb7a38b14552f4b52348455d655a25e91b54438879695eab5dae428c6143a365a8a0a7685d742b27715579761a65ad3c4b4ec519324b97c5d8fe4b9a68709551ae49d92334d1b58d3b3bace4dd3147d23bdabd6e2bc57aec46d464b95e5dadd3e2bc991f490ae416bb8d2d6797a829dc65620974fa5e5ba46bb6a91f16754d15578fe2bd8b51d2e51dbd571d1a65797612c7f4ecaba1caf558af23cbb12e1f4dd2ed1d57aad3210ea346cd32acbb2c65dabd7acd)) (br 108 (k 7 14 0x14a5dacc54d729d95e62a7caaa7258d1b599634f92e5db0cb10d3589aa2729720caaac66746d86a3850ae4b1172d522a4c92e25d7b278ce8db0d3f3f18a8c8a9966af42c57b0ec63b8244ce4cabccd30eaa186915c51e53843a8ca7a3822a7920cb15ca8c5ca2cb8b02b0a8254962af4f8c34bd2327d76bd) (k 8 16 0xa4942a927eac93f2f6768eb14176c354a3ad5374d319a1233f354bb34cc31259faa4dd2ba8da7e548af42d3f2dda66a986bd4d65251d7114758d5269976d530cdd4e4cda4ae458972292b92f4b14fdaa15ebd12f42e7eb16686a8af2dd7ab94fd3569cc45d85d9868ed24bd05393ea92cd635c9873f6a85b962bd6995317b490a59caaa5ecfc9ca8e91aa59a23a61a76bd0af9d93b6199ab1cfd8b1915e5d8a11594f8b233a725dae5630a92855e27d394b976c30b95b98655932236af58c758a11ebd0ad5cadda663d355aca954c23ca957c8c5c9664e552aca3aab0af26ca955a64236b92863ab19225daf42bd1b5497a5db0d9a2dcd32acbb156cd04fabd424b97666ab25cb0dbb21)))
(br 106
(br 142 (k 7 14 0x30434c97a76b38c9720bd60923591672f948cd4be624ee124fd2425d664bc4396ebd69d4c274879394b4b92f034d3cab1fece97ae32d25e918b198a4f1f0b743986bd5d8bb30e36d11a68d84b50e3e972bb2d5a2524b934469cb493cee1335) (k 8 16 0x98c64c30776194e5bc9d1f0cd30d27869a22dea7230d36c9a30b1a3350c3335b2aaa121b2a8a82848c12c48b364d394dc61a2be30c8f2ae5ea99f8ab2dd7a21cb725da29110b6096a5ca6a5e894cfd6f27e9aa471b6193f21c1a33fbd916b7a6648a5d56296975b847a165baf5a7470b52749736666c98b52cc9730ce62f4872ad161479fa5c8b48ef610e4ab0cb72ccbd0b14f5525acd49ec8e3608b8ca3f2fa5a7c434d927b31938438d15bc9cc3335318c8a5d24d18f8c349d3125e99a8f0d12f61af4b3949292623661266c3458b46462629eca498ac54112f6188aa1c7f22a9f5cb444f8fe93a4694a5b099aaec6884f2545d97a7722c9f13f674f4b32c449d76999a70d54c61cfe5363))
(br 133 (br 97 (k 8 18 0x2eb7b2cd6316639cbd5f47c608676ca3c39a9cb711db784890657549435439ca3b6f3b87361d9325f6b0e73b5993e2876f4ec246eec3c7c4c97aadbae9d8b14753b2f49f8f2429ea7ec6292c7b7ed7c9ca2b3f6f2cc6c92aa49525e9a24a66a098a94d4bd1398f59d3c9f5aef6af01cc9eb1d3d0eaf8ee2da3e53852499366aa4895b8f21c9cacc9c88763e9f7b57d5c398c13651e2d8bd0ab4c53b5366a2423f27d314bd1547d325eb442f4c590aa2988abb44b53167248ac462ca4295755895527e5e66b6431e1fa0c6fb185947d5ac157a8f3f23e0ded38af3927c98d55479f8adc853f04f67e7f391b35514190a6b1d938875553951eae97) (br 85 (k 7 18 0x54c66a625568a314d1336762f4c5305373f060d62a093233a3a48abc21cee3face5692259adda2948d15c848a3ad12b57a15ad1608688cf391a290c74ad629bb2715590a7215f2715ecd4fc57ceda357) (k 8 20 0x83689ba669b2b1a8c2e495364c159a5c6692d43b4c438d12d4d3364c5aa8254ea499351d4b2d12d43466a4aa4ab91a2d30de9192625b14d99c842946c5364a94889524f212d4b954cd3334c12b669cd63aaf010a8325926af2cda26ea3c4fd2166982a709a926a398a6688151ec6a3439472cd2f23da60d358e42d1304c53644598a6990ab11b2cd2624895a484cd8e866a056bb19a6870d3489064855a34e3a935794753af44ed5e484b35ca3a11f9fabcb9689ba6c862a8cb198aaf5ea7c27e7e2a497304dd34d313361a9a856a8e4fb64a114ec12e57aa508e91525522418b94fa8cb525ea7aa6b1856d06359dc488d6418777b93abc1329121e3a4557257b4da24b8b92bc5c94ad351d8234c9b295ba2f490d8d4b0d60d77b1dd5f2715e869664fa5d8ab7))) (br 142 (br 94 (k 8 18 0x15f192c455c844f9562469f205762ec8aa8d6e0ab4ee4e30a2aa313a96aeac9975a589fb1aed0e2324393ea35c8a358d4b2ed1b668a2c8cb70ab91a3ea98aea5a6f5165e13d1528d6e28d276f282504b946646525712ca58a5b594665e9dc9c5ae7654d3b5bd8c91c6d5ed116e2dd5328d3b2ca5dcbc8da4c8a976ab578a329c8b52c5794e45a365dc8cab66b0423c7729d1b33833692ac9322cb44ad49497cc4565a2344854cc85292c493c655e292b0a82d14c559304b14a493a8a4bebb195db0c8ca8268a4225b2118945642d14648c8a390aa6b1578d12e5194e84ca32d128576c508cd1d0e24ca98a5edc59e7c9e53cce879787948451a5e90ae48ca942849e875b945484484b1a9a4c8fa5e8cadd5ed3) (br 154 (k 5 13 0x8ab45212c4276aca13836bd15505a2346432713a58abe66a6290c6cb5236b9) (k 8 20 0x8f1dc2df4360aa6a78a1a136f62abd6315e4797ba7c6ca784fc789ca92afb38c6314ef270a4a62c13155e5dcbc2548312370d3b61cb60833ad9c21a1f264f0ecadad656d6b4ec8659d214bd3b2d9dc66a2b5315391a5aa78c7e0e4e98dec273679d89cceea763578a184a933675ec779184cd9c7767e76af3989309f2347cc798347ece318ee9dc9d2e48c2de4ce3c3f21e86af58d5f53c48d5f2751c93c7c8fcbd76282a2a62af5252d8db4415e9093b636895a5a9724ba369f25ea795f64c2db278348c29f2f50583b9c864e2bf27bd94f484578ce90c9ec6277274b894d3d2757e36b3))) (br 147 (k 8 20 0xae9a29a9cc2b10c9e2bcb64b84e1de3c20d5e3992f6715b50d67b7b3e466feaf91f7b2ccb38ee5999c58ab294921409294852a5494f4856618a59abc59a3d7a2f5416897b2cc63cb357af6fe911214271e24284a52af15eb7b38b71d84999a4392aaf23cb759ab459c992cc1fb4e5bdbc8f67d5f167579672f68837dbd2f90ce46292a2865cf1eaf6fcc7d5d9f56cb3b3f6f0fceeaf85bd9ca1e3e5ea7876bb) (k 8 17 0x11f53c20ede1669a9d4e6e1886cf875d5957c993d4c535bd9212cd7754c25c853b8d131ebd2792f59dbc59aaf7f4885eade4f056c3accc9d4c9a94a5eded29568cf8eea9a1cb3484588d14c9525994b6f9cabc9f121d1857c9f09c784e53daca12af47d4f25ece51c56d6f3bb1e21d8fbf9434f4a94e4d12f535b3abccfb1ea3a7cb7d7ef659c50d6b57afeb3abf7b2a49f2f70e2f658a6a63e424f1629aa42770bfa1d6f15eb226a4fa7d9eaebb2eab3972564b12b2b6c64c10cda1c254129f3186967689555fd5f27e6a5bd9f1094c55f8f0de5f2f62b71e59a3c2ed71b3aaa5c5552e5674f27e431b))))))))
(br 143
(br 95
(br 146
(k 6 14 0x1235252146d2f09fb85092f5b2294bd66890c258a0eeaf2b48746cb725c9f61c14a395f5ad4b58d3951c9fa4aa649e4234e6b0b24e2c4e149d7a9ac7515)
(br 92
(k 8 20 0xe112c67474d52ed9d644cd29a52ad291a2a6099a454c1384cdb68975a4a548d1533470b076a2c491b54e1304cd111abb4ec3aee93eef225356938515334c1aa85298291b551130e332b0c34b8f63855144512b494a385828ab3b49061cad2e938cf3f13a29e13d1cb76992f42c7324cd3579270dc670f6b751af46199a60c843392e19c4557a8725db260833a4ebd66a2c21d2f42c43a4e85aadb22f58666aa453c37518e628d2e4384a8fa6721c43a5d762c6a399c5721c3d946976c9869f)
(br 74
(br 164 (k 7 16 0x47622908f24490514311476124cb14445394bd2951d0b49d86a90c362ad4d309396e4bacd694fd524749f5a97a2cd3f2949769b8425dc284899285464e8995db54475c254a1290967166bb9775751d1525e22cd0c38286193f054897a244cd425aa27cbd4fc94a6a9593e9cacc8925dc2d91262961612ea3952e12956ec1) (br 182 (k 7 18 0x1234bd2d4a4629225a99a6c92370982364c156860b84d5334d91c26099b55bc8cd4249cd57221b2cd42488982849b2c55082663a84986d5304b5336324e4d993cac829c2a91572dd27598e12894a3852991af45e91b708af294e1829294e49751e1693cfc849112f59a6095570a0b21) (br 200 (k 7 15 0x84a4f2b2135d2ae93cfd214d4a891d709824bd3d4d6229c95f48d3f849094e643550516565dac677bb92e5baae9389fa6a43a9f7727ebbb0e9711195a7e90d5c61add27aade49c97655cb749e569aa42a11294e67e4457a2f642c515e6199a4a5054465654899244b15e95348d399fa4319) (br 227 (k 7 14 0x13f2f5214ac8e905474cd44a4fa30bb4466a9090949e5621293cac88cd521ec884b472b49c82a22a91c288cd52153ce33d23a66a4e2c72b49ca94d5219e8839d0a548dc2609b2ad24e6a9119aa43791862235d5e9522ef1d51c82d150949d6795a7a9fa4319) (k 8 18 0x27cbb58c91cfd351c2a2a4e8490949f46d7cac7099b2116a4892e30d0949c95a6ae16c8e1295a648511669824b5aa7110b355234167e385119aa43c117627ca99f8bb9a9111b260c252795a42a12229c93f2ce1290888cd4bd18321e09213e870a3b115a539424425c266c876a445514d57159d5d54d3f484bd17bc11f42238490c251d49c7097acd44d549ca225a53f848e13364260870a12b1a4f2b2a493cd52118288860a7f2b2ce12384cd3064355d1de4a299a8ea4e3e882c251d3352744888aa32b1aa82cfcbd4845ea876a4253944488c8484a4e66a3a89aa9114151d1f49caa288e15b51c73a212a299a93cac4a6a6e0acd219eb145d86ac752948c99a8b05446561a65ac7509364c34f905548699ab1d294cd30d275e8a2ab3059fa4319)))))
(br 164
(br 56 (k 7 17 0x7092e61ddc8751c4bd0b6a893cc452a25c255d271d5634e51d12c9f61956b3095ddd6785a722acc342d3f3f1c28899b351c260c846c982284c12d5c24fa2c09ae150a426c893a84d98c8ab8ca3390e93cad4727d1d4492162af460884a42c536495b3547828b4a2ac533622a9) (br 38 (k 6 10 0xc12d4d5334668e16c8d927daa60a846a99a17acd152d91664fb54c1509946689f305ab3d0b335612355b2608c32f552c51115ea424595319) (br 11 (k 7 18 0x48c44611e461956a9364c11526c9827711c445525ea4212f9ca3a5dacc7722c9f484bd028669c236acca92f521b693f2a4c122c366725dacd219e8bd62a844858a708c52d4c1334e1549165e9942ed663b9164f97a9089c9768e8c11b4eeb32a48eaf521b6866aa53523abd4843a3052132cc42de0a8e88e9aa82b14521b288a5e8e9aac53b91d47911208a3977054bd1149c59c754319) (br 98 (k 6 13 0x1231118479424d920a55aa4c111d4f97a54a84549b260994471564f89e318da909165497a891632bd86294b32dcc342cd58499a938b31dc8b2f63a3b) (k 8 20 0x9f222a948470af42cdb2669165e8bd33552909820e870af4a922cd62c69ca3a5dacc8b2a4a3a5254af521298a947db45488b19a6c98277ec86a9b260acd211c2a922cbdc28a92f5210e88b2a51e2f49f22c4fa3c5e9161d178bd4849f22c6689f6c9aa609dc1d1d8146994a6c99a609ab3d1aa4597a9096a2cd825484fc2db2668d9484a9304cd19a608ec3a3844e922d92a4b5152c1336aa890cd384609b566908a5385215e952448ab2dc6d1dd212f4a9aa904669b2304cdaa8e1364c11664e982d52f430d9a6aa426c9823b0ea529b2669826acf542590a5669aa4593e5ea42608d9334c14485eb646ab04cd149946aa7a1ab0518266c752f183110753d508d9354c14f452182d544488d551319)))))
(br 182 (br 29 (k 7 18 0x27cbd2a4599529097b911664fa425497aa12569097a17a54b1482651664fa425e95212995abab1a3aa3a4ebd28e4ba7ca92a693acd3f486622cc6ca7ca94867a4fd2b1b43350982a22a92f493c858a710711ed5d295235e93e41552598d59fa4319) (br 20 (k 7 17 0x918ce4392e93acc63069cc519599dc599b46a8db99123415673f1ab5d0e1368c5228b130f321b4456667e366ba9f0d5415b2589c25095a4458abd2b27091588c8430cbd19e223660aa91b2669821826a9b53f1155d27cbd2a521b086d484a93e95d1b521242a12f4a92425497b916289f2a5219ea324d) (k 8 17 0x1b4608d936ab44155b3f575212f4a91b2609521b26d1153f5749f2a4bd4855a3649f484a93ed843649fb8aba54a433d2ba54a42105b8cfc6d574a9484bd62e446086099ab336895ae29cace7e446ba5753e909525ea8430d3e5497a90c647091d19cbb2479963d7b59c294b11821dde97725f46289a7711328c8c1b89156614a2edaab3ae849c97b8891368ce4155ab1a72b39f85896a6c98651dc32b1c2629146cd745298670cfd3e264b122282b64e11238ca22949c2a11b2ad222c55e86698a6cc146697b1154884a4ec534cb517acd16ae13064271))) (k 7 14 0x6d5c55d4e53f484aea729fa437913f5654fbb9774b9352ed39aba4f3113f6aa4226a9095245a5c9aa4254d5d27988c12a521b09f4366ba36a6a1b29721d3e90952a126a9097a54a721b58eaf4a9486324d13334d6327c872eeee4acbb4e52e25690c4535416ae4d64f3d061a7c85ce67e5ea42c5))))))
(br 91
(br 94
(k 8 17 0x244a188a5290a8d271114a63a93a42bb22a455275cabc216b94444c6962e62b1d1a48a90a8726d2751a3653499c8d310b8a7e0a918a329298c14b54ce3b1549d5e2625462b1d26e98c8c57c4576d10a32ec51a5eaf8ea46176af88b0426d274755ea59114753148d7629292a249560b844a9114c44ac9f98a2a27d66b90b333af69991993a1c1d56648a6d4638445546b98d868cc5274a519304a910ee15db54292b6c14a3286226a8b31ab155c8d2176c11463d966b98e8a5e14b9216514b4608a388e7c6092f255058cdbc85d5d4a4c54d29468972344b988c552922a52c7442c2d5e2ed6f52c52c853ca43110f24ac75c2d3)
(br 104
(br 145 (k 7 18 0x35aa685ddc261ac77b3a6e4d927931054bc3b14e56b38ee13655abc575704d926afc9f0c1dd535790c42d3755d5f7b182216b3aaf2b0914aa6e7722b535ed5e5b0e196d9f087ab5ed5e6715223a489dd7b22353115358a6a6a6e9f57983332aebda6e6e861a129537484cdc7a212dd4df52bb) (br 133 (k 7 16 0xd516c992c4b5242c1049d72bdade599590924e8ea1c9b3392219c915985f4f860a4583a5a8c4dc5f4e612305314891d4e4ad5cb4c49e56a982fa7d535ec432a6bdf2cbaa4fbd6bda164c4fa3b8525648a3b77448ad27d534dd4998982af) (br 130 (br 92 (k 6 10 0x44a2b1b2962da3699a5c5888e98c6b4b8f659b4c12f2b2c92b48843ad6b1cacce47485245663064d1ed3b0fc934fa8c12d654bcb195a3a4ad5a244adbd8974553eaf) (br 110 (k 6 12 0x262a90856992e2a4972b4a15db844257651a1c132572a52f2c6563b88a92e6b162a324d3e27c334bc84a5e952c57627d5aaf1095d92ec3) (br 74 (k 7 11 0x1622babc9b21c6197b2769f0b690cac69e3cab95eee9709f4b9a67b13e3ba560f6770ec5d98c2451228cf69f1c32b1e89728cae0c34fa5697c7d3427c244ad4acaf3b53d5e2ed86176a5a7669d263b15) (k 8 20 0x1a6abda495d348ec54b3085a6a2a2d4852366228cd35988ec55310c5578ce4ba8e9f18a1e8bb27eeba329699a362d9a63f92f8f26262a2a4bdec2729699a363f9a6630b5235132b2ccbe224a11864da34c51c2b50288ec545a91a50cc4971a6b30b85a91a9110a4ba6428f1ea131426d46b32691511b311764b9a65a966e12ae8730c4495250897628895aabc77491334ee8a5594959d35a694927d8f5ed359889f595834c4b1a973b0af52e931d8a84fa8d6737)))) (br 112 (k 7 11 0x1455245d92295cbc5da5f590bb2ce6b5f17648d35471395797546cad13eaf4b8569ac429122f972796986e9ac875dc445692a54842a72d316299891a5a5d272a49ca4e95abe76a3c242c54b4b8af448f6989671d) (k 8 18 0x2628aabc8aa62bb2369c81ed0e1f9671dd3355a8ca5a92b510e588893052abb8e81dcb34ac9f5192e5ac76764cd5717261c6e5ed50b930c61aa4fe4290946cc30eac14b89ca3a2c32b2ccce4ed3eb913e33c2433a668728e9b5182a8b18d982c32569ba2b1d26212e872acc395c25760bf092722c63a56ae5a64e4c145472cee4fa564b09f29e98a3b2b0ccd61dd764de6c476564fa4cb3aac95b0c5c54d2ad2e4862a224973755f5c44b986aed348aa1cabba9354dd3d564b11ed4c4c4ada9a721d91b95e0c609ba98cbc474ad1152a4d6429369f4e6c654c8610a9f51840a3b2bd5953cf8852b59f6984da7c5cc74ad99ced5f11)))))
(br 154 (k 7 12 0x6eabc7f25c1664bc6dc3272e45c84dd474ed3e59a5c4752a854e5c2d3053d2a4fc45236189f70952bb08e94a4fa84c388a52444c3548d32eca3a565dc6d1d7084f8ff1b13e2cc9fbd8ab99a8c8ec9c255594e55259a3a4fa5c4ab4d72d5) (br 144 (k 7 13 0x11115e30622c32ec518973055e13e9dabc3050258ae41145d9d52a59c245d95e58b0e22c50c1445298497257b4c1465ac24519064f902b930c8aabd8a4c52f5d856ae5a654c145a9524b89757a4e27697d2c82a529da5d39698a95d88daa45562294a5d272ed82e1) (br 149 (k 8 20 0xeaa310e849124e90a6725c28c7f12d72d324452da6e112f5ca12489c2c108cae4a8923493754660a4ec514b46d2ec312e57a2294a169182974950aaa1459d5551944a7a476f64ee731148c5c5818493b88963052ae93c2d8a699494653d4a45da942e4a5519624eacc88aa28cabe9da52c1252a7a734d48daa1869dc44d504ec448134d8184a249da4eb115e93b05ba23aa5b4c852bd3923aa6a8f2718293b5493b0dc29515e5c9112beb5aa70951d294bc82a5f1d5153b48c4b95ec342d8a2ecb3708b142c295394a8854e4f258b85a60a4dbd3970a121b92252b4c0fc934ed7258a12a3186708cebb1225c8be2467661a5daa9f12a19ca5a76970ce4badea5a8d33133a4a324aaed276a846d335c90e52a4e49dc2d56e85892b1148c93b84b52e45db5586a9) (k 7 16 0x9d9366dd86c12a48755c25c9f2a5aa6e98b33111609094c4b9295aa52d1122211a5dc2d3122408a388911858a129449e3a4fae5aa4e5ba7095749d1b61825e3ab92449c92ee169870a44a594669a5f1d608b30914a93a3851228e9ca244489a94ae6622664fa5eee25f395988dc45198ab5412232a2495455aabb04fc153b4a5c250b74445aa949ba11b4cd2a5cc44414a52f175472edc285b055349))))))
(br 75
(br 79 (br 97 (k 7 14 0x16b22252b42b495dcb94959f0ea384a51da4a43871bb6751ed64e429e1cc785385d9f274b2a62ec735ded6c9abc91882e5ea6a5a722422ed9c4f07994d2d2b5dd47b58176cec989e4169653bfcfccb89e65e965aede59d4b5bf265d96fbb8fc989212d652709479a89fdde0b1b) (k 8 18 0x5895b051295ac6746d8aaf2ccb5162dd1056caec4ed623168ed3276b5aa6439725ad1b57b4442545bfad65ee8e20b339d8bb4fe6a41652ab0c9b14671ee0a5d97f0f6b168c8c2eca34cd4b688b169c7419d6b5d86ec6bbbacebbb7a969f9a61a29ab0b1b52c24e0a9acfcd3a384b57248ded3f4cd560b92eeb2c254d51967052953509ac45554151d51911416ff331a29f9674b34e762febb91b5457868dfd6b55a8e1a35346ca5d1d761ecbb6c84ed661fdfc7b2ed1b51da6e100538494b3f62a8c5cb74b5589c2558e119d5e2c4e12bda70b)) (k 8 16 0x58a4c12baba1c571bc2b23d632317b4cc23d9a5a98a750ce11ed12c6ee37aec2d4bb1a5a291828346d647c15358eaac5585346cab2b84fed6ab64c9ac8d1b378a9aac5d9b32346d0ee112b484b32996bbb837c8d3b4e52b20cd98debbdae7e9385d8ad270a9cacbb5dd83889771b49582a4693a1c88a0a57ab93f086488e695977774789ea8a98c45354a4e160e36c32724195a1572bb0dbf2c4ab1592b378d3338488aec334d1f0b))
(br 71
(br 79 (k 7 12 0x2124da3a70aed3f17a5da8d1b09b5e976d31468d8a5ababd17a4aa94ad6988da974d29292cc49ab75235dd1c48c5bd0946d77774fcee2bb0c0ab376c6d5aecce3362f55695a5e91aef0ea585eaecd999a361cd8687) (k 8 18 0xbb4ad1d38426abb828959bb1b88b0c15c11eee15b6346f06d3b0e22177a9886bb4ac9115d8357e0a15388b0c5797d5c6e9534d5874acb34fd860d14acb3abb0caf231c230c576c82acbd2bd5da22f5a660c2c258c32f55a9ca4c97a4622a6eaad234fe0a2f4d3858414e1bba5e85aacee6717abd9660895e92b2b13c9d9dd7b2cd9a06538af4e12c491a2a956883bb457b2cdba115bbd8dab051959667304320ea695aec17b53ab967931671b61830c4f5324682a1661acf8e2568daf6446ae59b34a9af659b6459986dd12a5edbad1cb81c2bb5c6a7570ee6c96733d393b48ca4acd5d4844eec668a672b2477bc3a1c559294991b13b59a571d6185992652a56c12f4d90852d4e22c4be4ab461727))
(br 67
(br 87 (br 141 (k 5 10 0xb12f482a7c2bf2b2b59a49b846297a2eed3b2f052ef1159a628a859cad35485bac3) (br 151 (k 6 17 0x24652c142f5671114a6cb8430dc26caa2225315de4217a70896559872b0ddb5d9c8b0d92f4c3b5926b360c4e54f95c8d3315db8a575388a3228a708b3619a32b16c384d195a2e1757) (br 81 (k 6 9 0x2f5354a53315649c14475372bb874a57a09f2ceef632c78782cec3691252c2c4c4bd224a52ce1727) (br 51 (k 6 14 0x44529115a9a5698af66ec143351d5ea4f3b17b6cd7a2f4b399c8c93276990b3234ab344c55ea7c5e9b2629664fc2c26259aa6cd2f6164f95626acd2e4bb2f459e1d339192342db21672327dbae1) (k 8 17 0xb12acdd364d10d19d99aafa524563a2c73b4a51d66f0ec997f91af4919b25eb849d8b326b93bba622577f8a993c3b0c918b3a6b23c9ac77b0c38ec9c54da74e459aa7831672361891b0d56528558b14ae4661c457a187119a8d14ac55a4660d7761c4461cd5c217b2b2b42ec91689b26294a3457b231225db7e5574ecd895d4d55244a617a912eeee42aac2452b2b4bba9aee4ae46d1acec382834656a9c8c5eacc5ea9617572564f9660b34c62282a3b2b61859b0cb14145eca51d9d89aa6223a2ac32528e9673bbb8bd4ec9f9b807db189339cacad0a68361abe58dab5ed57110dd1b51561866b47636ad7b215570506897b2b2cce64af86d59374e6f72312b54e46529670b256258c3b1a725ed0603ab86eb0ce10ef232cd776b))))) (k 8 17 0x6297b47b185698ad15252114abdc3a8c31462b550b2b48aaf546670bd339cc384ce2225ea0b8719d2f42d46b306aa16b9518a3629fc1a2bd2565eb545e99c6aa167f51d2c11d59d56b5a974751a5e3642cd3169ea697b546e9b297b848e9c255af5ab17fbbace97a473325ea398a6ed2cce2f6a597b4748c0ca635acdda5cbc2c6d6414d52f556a3c3826e99dfd6b64ea697b0ed52ac9992fc39b2e13faec6a97a28c915982d78795a6e9aaeea3b54bd5d9454258b1b06ee1c8ac6c3f5d8fec3))
(br 79
(br 163 (k 7 19 0x52d1b4bd356aae4ad1626ead4c5163111730b17258a451d2569aa7ea513f4c5728e8c3b651b4fd4abd0f66e86eac4a32b5a24fd8a3847b474a514a9fa76b1d2c52d757ad3070d24b5a46d9a9f2bc392327935058d2ba6c154b448d6e125e6c9a7311c2dd1c2bd48ccebb10bdd9c2bf9352f45c8b94a4d584cfc2f8854e67f7b518a34bc7097a670be4f12d764daac25f4b3b8a58da7ec3) (br 155 (br 106 (k 6 11 0x25ea9aecab12fa9a7ed30674bd935d9a68dade9fddc9f851a668d9763713d416925d53d9a9fc82a236faf8c9afe33aed3334ea76309a94aa3b1ade28e973b) (k 8 20 0x98b44b9315292429a9494855323656a42c513157972d12a69ab657a176bd55c44598d14ed1d58851aad7258cb15d8b34fd4a12f4c55e4da3a9d972d15e8af94b45424b1a973b6c8b32c4a5146bb276c56ec142cda22f5459fa9612aaf2769f95eb169c2c4e88db4c915894a09d59b4c855695e559520954853340a368289e49a6ab34c53f2956a34d3f2bcb1a971b2a57a695bf5c827962d15d8a4ac69ca7ed315ab926abb6c869a6657acca921699ad4b92edbae1)) (br 59 (br 195 (k 6 12 0x1a69b0a369cec97ad651abc3db268dd8c28e0a338d15ea3a708a54fdaa8d95d4acab5ac95c8d766eca35ed334ad1b0c7eecf6299473b69ddc5da7e327634fd5ec3) (k 8 18 0x17a5da949da0a58a46af21682c246997a5db8415e5d946a4b45295e9c258dab1d16352cbb29a3646e5ec316b30ce148d0513b2f5d8f64ae361c261dac91a7699b8647756c9cbc70b46b6a4b1b5793b1a31d04892ad13657aaf51812b3b5e9aa49a8ce11ed1b0dd53699634ec7b28d3315e5d8d18e9c26acbd1b33814aa39dc14e148cc39fddc59cc31fd76579a6052af49fb5676499577742d46338af42d5328d3364d4b978456ee998dd3f1668599c4fd0b848bd52a8cf62eeb7d7d8f4be37b712f42d361a6e1579331c3394ae764ccbb384d58e91b2372f618a9abe97aec8ecccc99469db4d1b082a6b3baaae33f2369fb0eefa71534ad3bb783855f6b0fec64be663d94654da6277a75aca34bcce0a382cec7b3859330d239f95357d0b48c34e768599cc9a665dcbc7b5ac85a8ecf97)) (k 7 13 0x1a7113455e276a9a5f1134572bd17a9dc8d090d122ca352cbb4a57b1d09da5ea32ed1b5c923848bb2749127697a8e3ad542c54d0b68899a7eb96c9aa2dea5a72b32b41cd7754d66af296bd699775acb337576e1))))
(br 147 (k 6 11 0x19d293848da7609cafacd938eb0c30d66256c12561fc9356acc2e4852d24c41922ab1a2b1518cd13f4ad9a5ab84d92b255b04c50969a8a349af4cf0b) (br 97 (k 7 14 0x14595895c46cf2f5ac12b4d7669ddac47bbabf6316b61f66cbcfcafa525dd554d67e978bbd8e231b2a6959664fc6d2f56712a528ac8fb0b48d32b3399394acbe55828656b389e73358ad4e5534ad264bd090855094a3892b4c92305048dacbb54c59cae5e244aebbc444d539566bf2314a9f9670b3b89354c689dc8f57) (br 179 (k 6 10 0x70c6c998e13363677111374b38da6667135b5abe5de5e94905708678eaac70962999a60ef6312f33dbc82cfd3755cecb5afe1c27797aae0cd82a22ab13f37aee1be5e3446625af4ce0cf3f55caf23) (k 8 15 0x12f4ec298ae97c8c9fabe0765322d3f2bb4e4fd4697aac51a5f0b25e28d2f858dc26ebdb79c25de0a9982157641c143057a70c751127ebba8c386ef2f558d127ec38af6b26e2bcbe462c45e95637a8d2f859dc1c26f2665791a764fd6f1be1624d5397885aa66f1634cea685ddc70ac69ccfd2f558e1095a3b053850b28eee4ce5eab3b99c5c9820ee9522c9126cae5dd5f4dc9595a4895d7a19ccd364c146833a46ac95cbd4c82bcad634e54a25e77305620b12f55948cef1142c3850b3bcbc10a97c15777720a6ee2219a16272a61370542eee1772b42e5e6725a3a835cacce48852c2ce19c95d5626a598b397d557f4e41cd7a8d9a61a28545522384b20c1668e68db84bd568e19c95c42d235ea0a2d659aa7a71bb95923777099d2757))))))))))
(br 95
(br 147
(br 109 (br 142 (k 7 12 0x2cd29a4b84b135452889122398ab52d25421cd2f49b044652b21349609c32d0b370897a4ca14b583651421223994a3ad258258a429d0956094a4e8b4a5a9ca52e12855a2ee1fa5ec15a962af1492b52570a325093abd) (br 138 (k 5 12 0x1431ed5f6c9826aca485d04abc8c4a5416ca4260ab46ca325a98a60d5490a332b) (k 8 18 0x14d4c65297857d653191b642b52b578fe489162bd2ee11294c52256a56c10a95fd2f2623a95a8b16a9115ab2a5a6725c15b5b62e5e33abdc2629aa594230fc93284a52bd8215a48cb470a5cbd2bd6228eb1ab6874bc77070ce52b12a915492b509fc187634fdbb3398b15ac99275b97abc0f75b53f4ea5b26976cc2c4e65e918911265e8adcbd5ee12c4a1314c185c843556a42952969c21dd822ac9d314c16c895234a55846a9c260926509b257c2c6c90a57942284c596c8c6c95f2948848ca45d504a516a28692aa83dc2e7a33a4ae12c4d59c8952945b92ebf87e5793f58d4133c2c4c5b25a9ab3595c2448e8e15ebd2c45e962d930522b18a5356720c56ca929158d39a08b52c462a8ad93044592d3392e6a897156676c9834794a5719))) (br 106 (br 94 (k 7 14 0x4bcb780a44e121a4750b48d1580a82226624c93152572475238cb34254912e49910a95a9cce39b641cd6930e026c9238ca744768e2cc939780bd2b3da2a36a4c988da3dd1d3585859a62e14643cae56ea3) (k 8 16 0x11b474bb12e9f94a919768ec053d12d2633584a72425394a8a4a6aaba2e028da2a8c851d2d45c2d1b708954668222a2944e92ac153477a38b9384778596e61d263b2b10b456028da3a2528591b42e5f0158c4ca127087360c74386168ca1339a48875d8364a191abe97c056312f57e1684ce67e46c9fabf0b50430d0ba4c7656b3135af89126ad9335864044fe9269563b9a5b292025d9494b652e1a38b3b469f8c64a85b45e949f8642f28e9c9774d0ee45a1c2536d60d5780a725dace5e25ae11f4a5186b52cacd20295b04b10674ac97598a399d56254911f44ab34b351962d9859553652d0d980a8f0b28f4d15555e02b325a59aee470d)) (br 112 (k 8 16 0xce8d2845b0e6952644850d4fe46a6a622647923c952f49359abc0ee5b8b63da55525c9fc98a9a436464acf68516ea38bd9189fc8c91926b357a440f657a547d54a5c46d1d9aa4295885d7d7726b2f598339ed7ab508dcd586a68c38e8c346d411124bc768e0b32969298c353903ca961b014851d979352a4abc352167486a028eaf6462a44996690925869522957b65101645255fe1a24e437385b345252d2bc938690d91a428d895a1a59cb49596252956af0b325656a3a4e1629295293218eb0427ec34b66a187353068e05dacd67b9a975951e5e322cfa969325ea592f471014961a2ce9359858aaa9f3f0bb2f4a953a02405293052b0d919595f5354a54748cb2a6aa3cbe3620256977354ac91ace12d9) (k 8 14 0x26a2549ac061a59b64ad272b12d4b921ac51b29886ca555b5fcb94894153e024353fa3859c765789e9faa55abd0af80848d0e5399d525892115eb114a58c258a15eb1295825c8ab13a2bc87245570d4ac2ae6a9482d8fe4392ec34caa412e994a586b30b34394748849a454648c9357af44bd5eb16c886a5699534235b2b2a425ccd4a51722c2a5d050d49602265234d642bd66c2c58a422c57a091a8e52a24a1808f24c891c85495c8ab48e32bd669012c5214d4405354c8f2465425890b90a52bd2e5871d))))
(br 163
(br 159 (k 8 16 0xb96a98226ad56697a48d0546dc28b1265b36d0b23685b4c3d8a61b65599efeab8919b7191c266c37162d65319d574b90d42c97d9866c650d42497a4a82b84384b94c509336570b51855f16d52c416c97498ae97a4637b86365f10b848d542d724bd577090517b2321ae142d9a2ae6319cd524cdb5ad0b4b8254a92f6172b17b254654642da777084a632b435aa3553e424b958891a6a82b35315e882a46932468dcbc699529f709096d9cc559b6386176311955d0991a6a4d5594bca4b3b291573392ec5c8e3648e16c3) (k 7 14 0x1455dd4f0db5dca74590e5d9a60be8b2ecd31b67317687339874b17669916434c1c584fe6e9e618cdd3ca7b0e618f6a5d349ad6d2333c6c434dbc291da6aee4386dc8cc133ccca58709ab0d5da3669869acebd4ac27dc30d39886c8d2b619b76f0709aa875d845ddd59999454ad598d845a1da6262bd2c443b54bb8aee139933232bb1c245982adc6f166d98757))
(br 167
(k 8 17 0x7f1c25898699abc2756d4855d9195da692330666671333f9162231b3395f8728c12b43c6f0ebb23a86a16909214350bb3b4c2935924e6252d2c2bc8ea0a6a99e664ad834cf0e22c34d3e458dc2cdaa8598667a5ddc23648db269a1c459a67b7088712b43c457a21c59c6d236a88718cad4e52b8290d0f7111c31b1c3232ce31a5705354ce236a5cac6718c4ae226aa46b361870abdb75711d2e454c6cfe338555318ea4282a1ae12c4c123685ae5a660c2ccc2218df1b215392a5932574b13e59ccd46b70d527cc391891b849f2f54930e1603aa2cb314a9f6a8d5b26d961882a037725b6770c8c5dc9f91a376b267531354ad236c89f22cb349895a72c35089357a930b256919218087b24295d0e16db4b8578e1414934b9864050d2ccaf231435ce4695b6eaf3f)
(br 171
(br 151 (k 8 18 0x1663f9225297255b5488af4b741482a2219c77406365596ee136c03ba94b95d93ad536662a29014ac59a6a95a324c61ad566a465160a166bb16780ae295c6c2ed3388a4692a0a524ad4d5718db6488a56828bb8db549cb4dc22b652a46e124759517b68723236e96202e120256b366616656aaa95c452141498ab31969834d0e2ba02e1246d512b0520a6aaad777706299b1110e62c8d7a2f559559622453941459916399769c84757c82cd491a4286aaa592159a554bb4e5a687709391552c5359893160a8b114b44c56d29e1aaca8b2325725485b6af20a12b918be21d6652c45252425ec14acc655ea589595a80b848095ac78d595a7f312034556636c3) (k 7 14 0xb2cae0a9ab0d53070a8b65242a9abf334560a9ab6c514af3b8752b52b46d862cc405c26cab2a2b6c59a56909156db0cae126e12f4db21256b0c8092f9fc7882a1a8cb428ab1a5e58dbfa66911c26d986ad16584a428ca2b2b1c257c06ef23))
(br 159 (br 75 (k 7 14 0x256c30db958acd9c869b3a791819c8fd3aaa95b0c5f85885a46af30ea657049a36af30f2e30f0f8f0c6424a520a529625aabc85a6290b85b64acdb28d263d8166d95ce46915fc4c74ebfaf65352939a972b61ddc5ac6710919c7759d2d2981349c8d2b46d8642c30c935ce46a99b670ddcbe48ce69f) (br 83 (k 7 15 0x9d8db54d305e93f1b435ab2f022eeec595f0d97a4284926e11aa5897a2f4d90ddc20ce8de2cbe1c28bbb95f2310d6a895b569296840516278cecd2957a116cd34d5f0b019eee3dc8c669c32f42d6345aac969726a93a245b22f4d91392fb855e5ac4fc8e36c315252895244a1295c25a817d2385a026cb846cc25161bc3aa2c932d445a02bd5ac364e16199d5edb) (k 8 19 0x416576b1869092182a332f2eed3a5edb186364af8492d70861c26e7230e1b199a3349661c2c619055165e42461db4e140646859a71bc9fb1923119979262445916c4b19c25abc66b4e161cd8622ce191cac6a9414bd317089392a6a1c2af1ce47551861b2952d6ac94ab3d261699d8c38546699869f252a99214a616918a34651548dab01bb90b095aaa4b771864899c5de176327ca9a1691c0539cb9dc0fe6db0e5e578c32bc618a55660a1265292b2b55451a430185ddcef87))) (br 91 (k 6 9 0x549831b0b1598612157a07a3719c6121488a1b6fbbb4c8da6aa598a4cc1be4c9986f6f214a952eeea3) (br 83 (k 7 13 0x49d2ca584f8f76769ede3f9cc23699a9787c597c27daa66a16999a624cc1126d306ea32ed33c38435aabb28c3853ed3b7ddc4592b5d88b485a61a6e1354ab3fa1c5e90e6992685abc24d5e22e96db167918da5288ea8a52d9ca6cac9f8da96c3) (br 67 (k 8 18 0x7f2223692aaf04d5669190ae1445051056698aa52c459a56a6b0d5e384d3338a5354ff1b07f2bd663d94a1fc5799e4733262a8a3a4c55951490c76a6bfb06858a517a4fcc47094aa288566b1eb3b58a5536ce2cca5ed87098a5eacd5ea18636bb495145296661d9d7f131a4a8b6b8d8c7b842cdaa2a2d9708d35ecc4859c34d1a6c58b65da3aa576cc3a58af11dc2a954d99e1c232b35792305dc8d1659abe66338a4dad514858350d33c388b0e127da62d92b5d86c97b31458dc2cdaa113115641b1a76b70a166199e9777) (k 7 14 0x9161a0230f56431b655986a8e4c6d96c808b23398695896731514853e55aeca31aa8583719ccd4597661d2c415017095e669214d63b332360e133ccd9317a4f8ff1b34ce616691a66bd234829625da66770ee2baac1cd398e911a2a66db57838545474ce1b65599d5f33bb9232cca516c958b63d8863f87b1fcce1b85499d3f1b6ac57b6e4fe4c1fc9f8de1d8767)))))))))
(br 147
(br 87
(br 109
(br 142 (br 104 (k 8 18 0xc1937bb87f431621bd021fa8c9d977a1b2fa72925748130c97adb8e9592b4ed23b384492e6512e6eb72325e561565094e519c09434dd3551539b292b56cadddc2d722d29395bf36a0e0d0ba484394c1d8fab750c4ad02a39ddfc84a32425395b495c66765e9455073a2e2a08d315695852eeb8d1535a48b55165bcf2669ca8aada569da86e38b7b389cd6d2b2833328299a7363155b2d0c5187e4392f3bbfefc23244d35619da5a56d5d586729aa569b8aec656148539a19434b5374e535ac93545683af08930cb2a5c4aa6f23454b2a2ac1a18609874329832a5c893051514cc35b8a48f5478f292c2ab66089748d5b5b8b330546306874f1795664250d334ee329c95b50e932f0759c939306b2ad) (k 7 15 0xa1143492b5250534251a283494556d4a52a3e875514a529a9da6694a544cceab2a52b38c96d424e15064a1d4217615292b2922542504e12c24dca55ac128212a5a98292b8692aca72908505125288960d243852a90de5611832584a32304a0a7290982890e444de5192b542464a158b349aa825685ad2582b68568f2e1aa8224c1a4b84ad5656d4a52a384a592892a24b324694a56320e242c652528d62bd)) (br 86 (k 7 15 0x9a92f236b25b9591b586e1285311866c96e5aca426e52c14e44c66a91b44505312b64be7e98b0cb5708e12657a126e150498a64a526294af5b24fd3d0bdaf09551aaf4f4ad3721b7f609614352d4d4bd26a59d04c14c5a2344b55bc2c9494e92868982c097b5b17aa090a5aa6a71494a785c8498a52504a54c52960898a52c16196e5a9ba6693213725525a0a6294af4b3335b2137376ca40b23414c5a315) (br 156 (k 7 15 0x162a0c245090b9e8cd4f64698a4ae14a4b2ab2a6a52a0b74496ae978ce2859ad92dc9a89d9d562032a669b551c36512b590b340a6242ad44ad0433455564eb350eab185b44565414d4b52c5a22859b211b242d712c458cd5a30d1a25a99b19) (br 149 (k 7 12 0x17b3b1b260a321a3194857a1830916561465636513d43555307254b6122bb099082b122a30fd935fc6785b844552da49b2988c31a2d7d96322630b70d34b29c261aea30c814a94a28d3719d7f85a4a496425146097a68966a6d9633410672d4b716ec384931858d14c62b35) (br 177 (k 6 11 0x4546cc2ce14d45ea426e9a29484a55bbfaae6717aa31866897ab7858a4cec61ca61a2f52930cd934468d063291) (br 72 (k 8 20 0xb586a8a3a94a3e92a5089538541095506332faab04a0a2add10d464ce388892849529582d9095224a160adc26e1a454a5389194a86744af485ae24bd0b5e85ac2dc22545e9131546682d112f42d7a46509a09414bd0b708c12f653b71414a4896092a4e9425496211355215c26e885b04dd5a84aa6ec15b8a0a64e16884dc3b85d549525e94c64a4adb0d5eea422aa7b5f432e26890e5319c4da6eb7918a355c9b99e164c448e9a538e3192aaa7c8453c2e5e2f6539b0895e85ed5585454a56c9ba5b90b505a38d04aa2a86d55826e885a2a44d54b8c65b211250b056e12a389131942c465294a9130d5e9211558ca428aa16bd2aa5563341242a0b85a37f) (k 6 14 0x564b72f61ae121a9eb443861a68d24339465bcc4a68d185c84c113152495669b26e96e4d5a22c4e160c244bd5b5952d4cd494c5455e93229d5b2ca6cc8e9a2f4992c677192463467715)))))))
(br 112
(br 133 (k 8 14 0x10125e951669fa56ad25ea121a9fa56b127a92a62495312ab454ee1a4bca319d3b9f94d1262ea8c6755c51856a595b3430c935984aace92126b39594ab50ad6ed5790962c1a5e0d3692a4a366af4b917b279163785ec950d2252212f3f2cd5a14e6847e55a8c4994a8f19a90aee1fd5c37a7a67959498eb04262cd86966a49825c92f5e8cd60e56d90ea4296610295d0840a5f3f2cd31c78894c4ad2ceb2083bfb224e55980ab65ca6e9ed543bb1e4f5169fa564627f234ac15d0249acd6ad1) (br 142 (k 7 16 0x336469da5ed112f490992c5a256a93214ac43926b324697ad41b69a59e464ba565a95ab715a5aae428ad1919565baec2cd35979569184b6b6892cc584f2569732368af459c9ca12a6b353b4849acbd66344b34852e135849329c99a97b44b315baac84bd91b0c494ad5e8b7958adc8d2f5a5491c4b92b642c1) (br 144 (k 6 10 0x4d529256b8cec669626e96e5d8add55862b5a32313fc7943ac96e58d652b52b9d9594ee9a29a999739fa7b551bb750ad155878591a530d) (br 132 (k 7 16 0x59ab69fabec32dc14a4baad9a6e9b25a96660810ece27a7e97374c119ab30b605618dd224a53056f3b09fa45399dd3454a7e9a91612a9ab0cbb59d0461983290c13361a15959eaac32aa50b366a2ae2ed6261cd455563394b5a323) (k 8 17 0x4f52519a469864393121e5e5bab45e9a245966bb26abb9414dd4f53529afd8c4d58659ebf2b0b325d862f56e2dcc3052d66ce19b49c791659aecb3b1eac916306aa832aa30eb2b8a44ad18f2cd7731978969ba53d64564ee4592f59aecaa8ee45a0c166c3374d1aca44344c3236b2ad059b0cd1336b37112f30eb36908b2cd7731918a918261b64619ba6c8be66d64335654ceaa30ec7499d86e986bb0b361a776394c3461a7e1674959d3f97842b453f91a522b2cd374d12dc59b0c3745f2ceb22f4d130d0228aa4b75312f56e156cd52cbc689b22cc9761cd45543692e952cd866e9354f5a25559b23097374b361ca61b01)))))
(br 133 (br 91 (k 7 17 0xef1d4a54321242b143428c6b4493d4de46988894c4765cc9bdbc98a6eb7decb7f3cabefdcb6dcdbcbcee4571e12144d35154c656d112b90827dec98cada254ae428c506f63b94d4c54195c843bcbda2bd08195a1a5ec5194190a7b2b68b048484ae9a6d454aba9f236896a3450d1629ecad82c3) (br 97 (k 8 15 0x25c2e4f2fe3767325c5601acc66909baa7a908072b292ac9a28aa466ed2bc79dc4e49e304bac8d15bfb469f88adfe563f06d4a90a255824e9425694a34562434b35a824e42c160c28b06b15e859d65b28f14d48eeeac87e37895a47571bda7a78936b57548d3d9f8b34fc95a7e59b36fe67246608485354f746adc8c91d34a53b87f21c6f68c6098a732925e9a255e6b93598c98b6399635b0d929eaa9ec8e7f2f) (k 8 19 0x2a5063aa028e84052bab8b949501978894ed47212a562157acac5654d61acd0b12a4954359ac12cc25e752d4b99a89599c774c81ddec47a2d2b8e895d34138eeabd6ca093525485282752fa573f27295cc4499b42d506364ea506028e8872aeaf2358b44948ceaaa5619d2b8e844a1caa97b9ca1a48a57574fc48d3f9c9414fc91aacbc869a2a358b146c9666091ea5125505628e9720ce895e452aa491ae6024852f0b351962668992e56990883404ad97cd448527a1156254b1484459672f49e3c90926669353392c24d062c8ce3a9225d08a90e3685aa025759a8f06589414c65e812429799a406d24c5732368898cad1d404254cd4bd2691b4582948b912691b458a4ac872cccd2c448eaa1dcafa62ada933f2ce0256cbdb2bd))) (br 97 (br 148 (k 5 12 0x48522a7a7e59dc44d50d56aea3590e58dfc9094f5057a6e9670115f3baed3917a4be431d) (br 151 (k 7 12 0x53cb31a363cc117a56f8767689014e6425997f20d399fc64a69012b49e59d5b6dcee2b5015988cd567f0d17f8ca8263e625697680c6c2f4a1304c5a4a72304b32f4c59093b24659582599bc80a72909644654f4e646b1688d12966b1d) (k 8 20 0x485493353529a595828ab4452af4bf91eb30b12d5a790a6a6294d305156884cb05152957a18215dfc9aa9f9323d678326a2cac168a2a265393051959d7cc8a1a9a97a4d6ea4d67a55d4f5cd439089a89ac2559504994e63a3871d2c4998c9358db449aaa4b69355349f0d272272732ee8620d4f2ed6f210871ae8633919aba36bdb39214349aaf4233434e5415163a5d5675e9524766a50d452f54d8696f6fca1e3e424fbd91d5048ea82316e2b12bedfadf591329ca028acf45da030d1a2a915f6896a6ccd4aea6a86b7eb794346c67b3aeabd09cd5edea19574767618a6eb7eb705c5319dbb55ecedb82ed2a3894e80d0c5e8ab57c7c84ee2ce59d0e9eb4484a3a8dcd456a030d11ea7c856629c6dd4f59d2a6e8a697b4368d1b59d4e29ccf5514faaa0c4a91b58a32baace48dfc84ab48cce67f23))) (k 7 16 0x2b2892965e4995622469919630126480a92b925ea493295c64a28adadc90a032f4ed122aa5aa5a516822cd64a085fac9e456579aaa825ccad90a64b9159a1a66a0a76a2c664616b3b28290adc90a024c99a5cc8e2a19b2325e874eca359b4497919919562b32f2429da5eb725e8cab2ab0aac0541516b2596332368b0422a59a774968959a0a528c88528d62c5)))))
(br 75
(br 91 (k 8 19 0x18662901245ab3b26a90c8d2b13a224d2474d55093b52d294cca32750adb0db2fec335676524854b5ab1b636c5b28e92908a359a573b17f4ae77a714d9de3d778ea8e1aadb069609766f4de461bac1354599b66f4de176f0db9690a348d54ac23a60ced2bb7ab6db48d0b3f97c16695b5459b148ea0234b0616689c24346ecd456e3ad123a63216c1cae8e1737355d2d2ce460a3b049d424e18ea426acb5374c585a1b4911d51cad50d945b55c4ea1452d5b51e3a91a1b2d6dd3c709aa0ad27a0290a36a0b85294750bc78c1484a9246d1bd96642e568f) (k 7 13 0x11d35486967231865595a59b6c4d68e9d8809229ca8ed5919232b53924747405c228c7b0b151b26cd30e162766e9c2b5364ad2cca1a2a85b0db73f0d52ce768e82d90a50b34c12ee4620c255c294a3a634fd214acb3618c12ccc385a3c07ec39181fb0e76528548fdaa4acf6434b355a163542a4d91fb0cab2cdb6167233550b36cde7f))
(br 71
(k 8 16 0xce236c19f96642af4cd1fcbb147868bb619014a6764a62a4fca58c84559b0d02199c8b66cfd3521a8aa6b3d122b19189caccbb22ca931e4e67e21c75599762ad170d97b5495a6a20295a6a26642cd5e84aa5690b04b1182d5214913347f2ed871d15230c872ac5b24d6610e49a8e28e76cd15651ca597b04304e62ccfec32ee1a19a4e893609770d91830e7697a470d9085991691af461cd4a39872b293218eb842a521146932858259850b04b36e819ca360b84a55e81269525e90af4b339b0450a44851fd870b059a1a95a16c12b486ad4a9182dd152d11664e952d53f861cd52910d405ab2f22b1d266adabe97c8c8ecad76b7)
(br 67 (k 8 16 0x334bd36c9d17a6da8d1b236bb1c28e8b32ec5496640b0daa30e162863db0cab6d9fc5d90b36d4657c1675f61c8e36a19bc5d8bd28cd9968f20da3d9bac3364d54e8ad2ecb92c4bd1aab34a51d8d83861a90a92cd2f49d2ed172f0d530cdb338b9354fe2cc4cb44dd314db3848ea562f6d1314bd2ce163548eb45b74f1b62f652708e1418d18ed7c2848d2961a9aa3a202b34746d5e9394750120da2345ba51d1b62cbd461b670886b6d0ba78de3565ea321661a469799c7f488122a3af9353f90d46e5ed548c6a9ba5c8d53752b3fa5f0b0dd384fea7b6c4bc3f338e13fb0c97af5522a5571524a98a919a2bd2528ea474f2be919fc8da5a57cde374689bc689fece18a9a97b1b47533c7cbd76b7) (br 63 (br 91 (k 8 15 0x6f60accd110a54966989225a8498eeb34c54d2d5862253130ca55d91b4850930dba12b86a433b0912ee1a59a432f47582e10a9599825c8c36e98b23034926c36084caa4a3122b568c2c245521225d9158ee3c51943a314263216285822acda6ea2b67688911826892a51c0454ce431e775345b97a46bb86855a4ca10ce808eaa326a9d2a566d51222a5a26e98a424a551862943092a53a3450d708c52244351d418d62451349257570e128c69b3a5e5bcbe48d0da787f2d1635552b9da46949091663a0b31d434dd979dc8e8d5488914acb1832832969552a8582db) (k 7 16 0x2a50d484909dcb3091b0424483404ad978f648ccec318651aee1a4ed2330d7f19c63e46afd5ca384b84519871d12d7094266932528a9305870b0378a137602b1aaa33b04a3146b5246bb8682ae02284ea8e9772f0ac6199d1b0cd8092a338ea8e9eca3598630b6c315f9c9ed52d51192a448a859a0de97b0db21c240922c34b4a128ca96e891475aa558e1464912a4a109184b556adb)) (br 91 (br 93 (k 7 13 0x4749097b230a36a97a384d548cbd37d7c4da46b3a5651d3c609aa91a3261a3a2970d37a425048d96251b85291ab0130d2146490c771e0a32ada29a92a5497ad5044d252986a0291a42e11a29aa424ac746a9624a87ecf2f) (br 51 (k 8 20 0x8324c304916a8d53e8bd8e8d123a86b54c1708c1619dc4ea1654a6bcb1aa5ea9c6197a4d90649dfc1830d46dc25349d6a9353463a6ae176709b2e5aa629a213c936190a488e142cdd3555240455c7582b303bd2c3497a2f609522b51d70b6c0f660b84c3244ee1dcc324c0b08c5317a61926a71877f2784f244c11aa85a8d660a717a44c323ae16d83c275672ccdb2d89e3849d30666172b326c8315277a5a361f0d52e4c54e8d53149798aa3508c52e4e19d8e126d7a314bd428db2628aa8d2236cd1166959b72d1aa97a848ea769788ea6c696d9c2bd609bc4a9425e946428fc2cdaa305c2858d128e85a3a3eb04e12a5b65f03b14628d2b4997a4f1363f07b26c9e95966429be1670885a3a619364f18cc5af6c1cae8e13c5f9190b186119ec9b20c3b1bc54982b3083709aa3798e5f4f) (k 8 15 0x354bd314689ba5e9aaa90f62f87eb51a213648b44c1858b3435412f5aa1223ec75b628f1d4351b708435229c8d12ccbd8ea6ad512986a4a2772b4d4d1848bd3463ae126a5282d8df3b28612314bd4e5414d64a3047d426322462adbaf89cca4629a259c743d92617a6e97e562924f2f483bd87bb396634485594b337c2c2f6529a8bd85a3a42d1d60e574706f85a422448316c852861217ac11b4b317a5f8e8a12f41e2845b23a85af45e0892fc75214350b0bd2fa6c7e374d1314652244365a7d17c8ea6c9edba78d1274c13740ee9aa6cb9808ea1dd0146c3b59d22d50a55ec7446daa68982928c18ea42e1262aaa725563a928c49031d908bd1bc9db04a3cb63225a91283474e4a585b6e5ea3))) (br 151 (k 8 17 0x133c36ac59a7f1b14a569726e90a489622f5b2162c1374d9278c12e4dd21491364de732ec5d922166d92c45da522ee62c186a46252bd59c595554d5294e74a3053f22f76156cd30d6628f1f0d8085c98701147392ec4fcb930e0248cb92acc3a3976bd186a3976a91770d8cb545296616321668d55c85052580b34a52b57a202d51ab472b5822adba1674b16c51d822cd527361c2c618772856651d232957a17a569322ccad45946cd374d509151ca5a495a98b044e92a1dcb3338609ba419cc5b2787ec31523049d3b99a4586f5986651aee1a183592f442d59609868148d3590b84166d5a49497084ab0485244cd2ed86335399a845982cd18266976c390c740b351b844d95aa911d709529d2957a6c88cdd485a3a792333f66885b84a9365861628cb349d17aa90832ac914e4ad669524ea3a5ab84589525eb5516db) (k 8 15 0x958bb51d871d28eab2865e9b2bf859b84ce385473b23633976598339763bb0c7b64e43231b251b6c42d4b36d164189e276d5112e117b0b17adb51885eecdb13b1d5aa5e8599bdc22f5b6a3059b04de355b23657a6ed86733d85e9ec85a6a91a2c4313c42d165b2eeae48c8ea5291976c38dd7c949c2116398ce4891ba3a72d5918a32f45b0a36a9cc60972232a3255aa384bd669ed239d8356765fe46a199d560ce51aca90a761eca349942c11aab90b152daa5c94abd049af59d518de2785dd63bf8bd518df653383f1464f9db36160cda399c1bc3f91b1f43165366471b6193b42c51a863d898922d53394970ad4ad2ccd913b4ae32859c252af48c8de1fa863db0db73f))))))))
(br 91
(br 163
(br 151 (k 8 19 0x6ac3470a3aa7cad352f462986868dd2f4c35496a670c34746eab7b727853dcc77338988d161c45774ac61c8d2513768a571d14a25c1498c66de4755348d372a260d2f3e5cd2b5dc8ca6c91a3ac324a8ca0a8ea574bc3859e1a9aa56525a25e8c34fb8411d3c94a23451c294c76361a28ca0b312369191ec78c617c8f48d4b959114ad23496a6e109588a4a91a32c3abaec1a24351160b849ac75773308cdad732f93623a5c9c25f05f6db078b256870ee42d196da6e9624add3054d99870a8a8e93c8e94f17b6b7094b2b043dad9b709dc7094a9f8da8c3853e47870a62a9acebd23ab3a16d11c298a3b2b438b5ab71b42e9ed3) (k 7 13 0x4f4cc23ad1a4decbdaf423abb25cd3bdcd469d4cbda76a991b82b072b23a85b6ca582574f51c6d635fcbb68a6a52c60c6d7a6f05f36d4b29a5298b1b14a989baa7d8c5eabab78dba5ced463452b36cc50d136e774b46d2e5153d2549892e91b4468b74c55d8a5cec8dd3c8ed8da69f024a8e97ef65753e6dd8c4d73f1b5185e8df9f27c4b4ccbda674f05fbd93f635d9a6293634ecdb4aedf5f))
(br 167
(br 151 (br 105 (k 7 13 0x2f4af1495c94a297712ecd9ad63eb372b70c6c5eb5457a524c48552d7252982535311423097a96a72b3305c23460a166529829cae55513f316ac7452cbb214a4cb52b14b95ca5c30d09e42895b449f9ca970b) (br 141 (k 8 14 0x57457aa46a97a3b1862a5ba629aa3042f16d215344298a6aa3a82e3da2105c7b4449b54c55e8bb404ad1c22a587678693cab89e378d12a50d3f91d2d86716c689bac69fc5d93c5d9826fb39571525d93d67db98c35e2e922e16085ab84bd545a2628af0df11618c3314bd3463a2f4d182837aeccdad6a36acac5e931296564c61a5353d10557973231729ecc5a26185ca247b48ca562a7c6297a6a8cdd748552d460fecfc75824ac912b552b3) (k 8 13 0xd1246a911da5a0254b0427d39262499b72b88898d458d2625eca55b8e8aaa56e12949b8689f858315229ca0311243051b75dd66a694a60c742f4c1529c30d99a8c4e69a574a9384b99194a445056e9114158a60abc152c327e22948a530e56908bd27d2b8e90d063376a62793f1112370b5448d4d1b5396898a529831d99aec5c98224c4ee2291d9c628d644505c98dd2dcac62d732d9111fd0b358c14db6d5ea5813c634adc30d2b69992395c457757))) (br 109 (k 6 12 0x11112b4b93e17f0e4ec9e13cb71d2530b2de4c642c3d8c88a569494a34494b04bd8ea473324685d5c42aba54888a428ea5cb19bc2f8de9b0de2d90ea3688ab93d812f699936972a582af) (br 105 (k 6 9 0x1632b1a215f21404c15ec742971d5e9bb290a14d5662ea952054b9593e5eb544d54952e3a9593517aa48c1c78afbba771d908b5c752b5355957e36e1) (br 106 (k 6 12 0x176d111d4a6929f16b4a55f42e937b084a236355c8ec6d33a4acc13cb327d465daf4999762ed622d6afc6cafccd5725e0a58f064a6972b2aa9593d52d763faaeb1cd42c53d5dac753) (k 8 18 0x276bdc85532972b12e8daccbd043aeed657abea98a32ec9f256af57c98895abca9306662eec753888bba6258d31a9c468255e7612d42622bb2223fd2d579a8a996695c464613b90a6295c450150499ac65da971d2beaca231b2372370854a4699a5c54c6c4f98f4aed646d334aebe9da8c13f1548d2aa28feaf8285a52395aaebdaa6af52e16d11114a54b48e565da02266a593318363a9abe9dc451b48da22bc4fa8e0a85b745c852e42b1a76afa7cd11825197a68acc4863aaaabf7b08728cb1bbabe9d963c1a972b115579824b9215653d61d632951d5dd4e2227cbd12b2b2d6afa76a323a84ad40d6499072b4a91557539143494f97a455a23fabe0a55c5ed2e16c5)))))
(br 171
(br 151 (br 105 (k 6 13 0x6a9c3394acbb23c4452149519355055c85ec45194950b4154a20b114950d70cec26259a46e24c5454ec70e3eaa5de7c2cd22514e19595a5dddc4ed45958bb2153970a161bb1149521466a6af) (k 8 18 0x17ae1514ac9aa6e9012b2c36897aa90fe61ab29182dcadc2c112b7098f4ae62b5292aca3236e91404ad12d2b25691a0a85a32c0e4c80a562b2de64d2230c9b8095a4320a70c6c9e2568095ad115a80b74db131305c2c32f5521a26e98a6dd54344c5c98e12f4c58dcac385a26dc050a13188a1a8ca16d10dd4c4a588a0ae12228ca16b921a95b26a2b1672af07096691b8861aeee1516564c505aad2c1395796ad1354c17084e6b7114853d55525465059dccc888689bb112f48c98f54d2b294858689b5eb54689ba6a8dd4f65705988a9c468a1630d12b5d52d86895a5b059098f59d2b8d92b54e22d111168952c321a88b0446da22252560af5c2bb)) (k 7 17 0x2ed3b34c809634ae36356d1314d32c48d5044adc284a768aa63530d12f5214553163ea7832b35f88888915a9a56d128ac52f64628258b44bd2360a344c1514d32f6162a5453855b0219a50e558a296d2e2428a99c774db44246aa9594d48e02c142db6af1c26aa4654d2bafa161aa69dfe7622aafcef1e2573bb7822b5390ace54c444ee232b1c33548ca091b0542d5e7f))
(br 175
(br 155 (k 8 18 0x11b4cc8e97699895c163669d8c8897a3793e1a25e97c9aaccdb0bea9aec689b65d89608c9e9fb18db1a2bb998b197c872ed678d91b495152b2a4c75294bda79f2924ada611184cad7624a5252b8ea22a34cc4acbebb34ec62ecd34acdb25dbc23a82d2565166476571154ec62c6d13149611b4cca959b54c52c699b450e7f1674c553688345ba529830958e560d14aacf1d4c559304c55e888b44dd9a91b97a5225711919094744ad128494d4e63a444b14766291b444252368b745eb05c21458da5e99a566e91d8aa62918b6454914752b5197b4ad26d112334612b1ab25eb160a1a311305251a25a9ba60c55b6af23a0b72b27c95b1adb060b6d3d28b058aa4a8ed8d5e149b7929494e14151d10d5f63278689b6a49114755eb7d8f3e22ad131488b54fe45488dbda73b) (k 8 16 0x9d534a693abbe4c6d90cbb8db4af565b0c19d90e0ab16c8791a9ad137468a1ac53055f3313995a1a6d911415554951917768a6b1d99a8c27d73a48c3a98c354539959534d666bb088a328eddc59a1c466e2bfa4a8eced46525054a48ea0a61cad5b494acc65774b05eb54d19895e82986405c28e862a1c305c28eabc57ddc54b0ece246a6b4413cbe3fb5468b0d3e605771a31d30c52d5588a92c09873195870e2db75dcb2952c31468759c6c27c57b46225244f94b59c45c22f5356a9494c53d2224755f6f4e54b958a4acebd2a28ead22ea72a5cae5217a68c44a5cad298285beee57cacb315ebbd9e363064a10aa5b853b295314a539276aca629cb561ad3))
(br 151
(br 105 (br 87 (k 6 11 0x21ae14150b22246d4d70a243853b44a168ed6c3850db7ad6344e14f919446a73109593ebb215c29ca944c5a29a92b4e61a9492a92a428d9452560add) (k 8 18 0x59973a9b84a52e51d23a94a4a18259c753190a3685cdc4c54a0bb1d20d725551d70edc6a8d510abd8e868a42b2c7498ab4894e4b7a72d5cad722963090abd1830d139b7a8a1b8ff2b528a59a31111d5993e4a9234929288a8298af52d4a488cad2523b2125692a43052b2a4a530d70cecad937c1afeb584f4ec3d94b1dc7850af4952c4dd23ad13546aa43191c30da9842a44b58a12f6965950a9dc74b5a96998e1c391d4ce7739599315151d4dd3b6ad1b30ec7aff4b95886a4282a36e12374510b5cceece8708e92642a16d121b11284ad2c4b5304d54891d3750e284992b4b52c4dd3054a46d4b050a929d922374fb4659e7c18c874ae968d99c2f87b29da31b90e0791f8716695a0a86a376f708670dd6f05d245665253b9597d7377)) (br 141 (k 8 15 0x2223ab44c5535292f460972d52925cd4b8892b94a03450b8a56d18897a0bdc3ad6b9ab6bbb2f711874de935517630c04aaa7a5be925ecadab311666aa6a2e4875e850c84b130511628bd1315d8bb2658251a6c7d2e43f9325db0c2f4754149e15a6f284835dabda31d10a5a9522253148d5e1fca496d772a4b52bd862233110156d0a8948ca55d8b53450107718c4dd9d2b68aedba16ad1274951770d09f51acca9137546224de932b6a84e96a9b21c1368948c6d57b457a0b6bb97a2a55f2b1112bca55156786a56908895eaec98c7582e1) (br 87 (br 93 (k 6 11 0x60b850531460c741c3231c2892eeada6ea4cc5a21c298a0aa2b45ba474e160880a328ea0ad15e868942529831d5158b6f) (k 8 18 0x21b4d42d191ba345b6558dd4d986851ba5e9b62995661aa4a2a3a5c9c26e94a61ce4aca3a8c8c3384a4c74435c28ed9d3727895a466e93e8a5255336d0d9694528a98b44dd30cc5429114350b4655226e85b4488a0add216db316739311da4a3215ad12026daf4c542891d9cdb1b79323c5f19c475534a95a4e91e6b24685a1a8ca6c34b0c9e344dd36cbd30d5236cc59c90b30c429529cb6c54e3c5595d4e67661b26c5ae767d590c5ca32136d136c49b0c80a5656a0add278db26260b44b92f4dd548515a32356d3122286a8a82b74a52e6725b21a43486a3285d35771135b4c488a0add6897a1194349edb44488b850b60a8c475a20acb46cebbb85452e646475054a50d48e9a52911415235dd59515ba1bb114158a2a58333)) (br 93 (br 153 (k 5 7 0x4b551689aa444bd60b842c577688c1908d14946d2966b1d) (k 8 18 0x13a6089f4ad538890ac30fe33a1cb78ce4b5514f9393b886dbf1e9b13647586a2d9cc78b5a46c1f1edf3713e52c2934b66d8b56e3a88a1b8f296aea8b2bb7ddc82888d4d5b5dd2b495234152113e90a0ac7d2dc252cc53444d8bda5a8ac1295238e8a5af41a35130cc18ea5292a1b4909d30696a2c4663b70ce3f8c3111406ee5f26ede43505497164449f59eb212b59dc30d4468a30c13e5f4aeee27cd14d9876f8eeac2f5214e8344c38ea4a8cd251126270936bda8834662619bb510a54feae964dc3851d484efb708ed2eee4766f8f60e7c30c9bdb9b711ddbd4f16262cbb0c608978b3f98f3073e67e6e67eee23367145b3a6c476cec317d3713e5165777b7e4c296e19698f27c60edf532ef2b888e14dc88cc54594a4a919234960a8c8c114b21daa62af448d36bb93130565a5b463b87)) (k 8 16 0x4745c9c25a9a2184a960b424369b3b1526293a23aaad2ca96097c54a1c555455654dc3a3a304dd64c59a1ece4e42786eb3b1643b84b3ae48cd64a89824e6cf1dad96727d871198e93f5d214a9bb8598e16d898c34a5224ee911b68313356da26dc33ddc335989dedc60e1d7729433a6c376d8c149c74689c26e98a61d376dce43745ea943bace7623ad12f4be9f1260bf114851936c93bb94524d0f2ba590d47480a728ececc18a4c7539434bfdc6774b13a60a96cba6f9f2328e82f29c4f9b6b88939597c8ecee977721a88a328e868852d25b71d5fd39316bfdc50da5a6edea3)))))
(br 87 (br 109 (k 8 16 0x1312b44853358d12528b1a25338aa630122a99156a90a61dcb6518aca731d99a622929ca6b1d24696a024e5498ed16f605727d419d8951f4ad4e63b1523b5b4c6c6d112a42ac42731d0b73123a85dec98d8da2b50894c46d8ea2254921112a4a731d58da2e120a918569533b61d314ce2add22a0e12ac9b4b85b27c7427c450b14d5967685a8298a3b15b792b2ad521498edbca9bd85263b5d129d2a7b152a6c6c1) (br 133 (k 5 12 0xa6a635d8ea2a96a46d112368a8b2b1a2bd3044c5a2d3) (br 130 (k 7 16 0x11d143092c4b9109bba769f04fd8d6f4cc51c6c9bcda5667d8f5bd1b4ac964751559c8e9dd562bb6f132974c498c844ae3a98c546062a98af7631ba8aa8b1bb588dddf06475659192b2b451a7c0af49445415462a98d8e76d10995153b48da228b155ca6252952bd) (k 8 19 0x29a4862a98915a9b44225a252c044aaa6c124252b142c698d4da21571d908a9c7563959720d1448be3694b1d515315e849aa6d1608ad2c4b960da613e68c25316ec44256de6998a5bc27c9b67daf8aab69889f4ad31b7b445bda254af42576f68b044fb74a9a925c97a90b4e233b08eb0684a62d113168cee226ecd45e9826eca49d91d4ee425d9722a582a98a8dbe56222b94a4172951e63a43b457a4253b4ad316ec8c8da5612aad902974c64223a8da5c88a368ea25312668d92bd5a77236888ea15210d38ea375d2eca95e85dd3b88a46a0a36d16e82531d54c9e4ba5452aa44aaf582e1)))) (br 79 (k 8 17 0xd237846b78cebb14ad312e2f55d919b609ed319cbba98db5ed4b54484aec5d99d1b222446ded31b6348d13147d28cb35950a34d2697bb8bba8c88a16d32ef1bd997c2128e88c88a3b6f51a96574474d33ddbd9b99a36306235d89660efe05caf4e18edbed60fe418f6d32eea6385b7631663790613b5ebf88eb44db14ac54b86297b212438db791523ad136cbd2789ab54db2f4ce1668ab44c53f86ac249123a88b84a570c344e14b8d12b4a52d4d53f8cfab2168ea2a52e7c8aa3b6f698518b5ae9521dcb312c83a5e7c4751551dbc8a9ba6d97a6993c5e8e1245a66717222aa36a98a7fb1cec2479f13d8f5bd769b) (k 7 18 0x42d3b31e9cb06b5aee95a760c164ca54c6d6596ee9dc74aea56d19b70516536e3aa0a77154944ae7711b1a8c36d36257771379b51a47332c68295dbba471b2ee5e9214d89b59ec64856725aec67ea6c1a665d8699a249d4e96b5adee3842acc8288ed25ab6f0d569a965dd4ec6454455298e95b4b0d14863a4ada76f1a6344a94852bb7d8e767f))))))))
(br 155
(br 105 (k 6 11 0x98866acd315ec44a54a49ca564b56f4f859a7cb5ade2bcae369491b4c642928b35363ae10b3959a25bd57a4a6b0b) (br 141 (k 7 16 0x12b4d488931167110b3b7aa29f6890154424e3acd2a582629b223b215753591af45e94f528bda2a3b052029591d4045ecacee4852b3446e2ccce0776545db5b34d9438959dc67101669b287d99213444719c870ce43caf0610e23ab6b31dc6640443cac7e1768ea569ea039b257832b8d12a4d92592123b351de462e4a696698b453ee1) (k 8 18 0x1234ad9a345625a9724f95d4b52112655a8acd5e84aaf48d264a52acb124d8262c74988a29c3010c1aecc490a8acd14da4ab2d12b237123285c2a74e63adb0b1234992ac3baf49327e424e5452cb216d92124c9f36d514e692304c5374cd4ed412da9dd453995c444ad566c98a528a54c57a2cd26344732f4c54fc1424b51574a2ce6564452da4c2c386729a89aa93554e4708529c393a79699dcae224d5534e65a216e112c93086adb6d2d8089caa6ba8346736d66a9eacc454550535405319195d4d64a21d3b276db2029590ebd2ac55b864214f516464d662a6d5490cad3982d5c344c510acd5e8e12e51a4c95652962485258291d808909dd2b888384c58ea0ab32ac6648452d25112591116270c753e17a375562596311262a2c16aebb)))
(br 83
(br 109 (k 8 20 0x54abb3f2949fcc545474959315142d2b298af469504a52671d80a2226311548a526542cd276958858e885a227512342e7eabc0451a7e49cac99c759ab11015150aae8bd294a14459a54acc1a74496c8b91ab6a682d91723246a6e1cbe516622347f23c952449d285392a481265665285b2f48b294b3aba7ee10992b6229fb74334b388a669fa5a91a529289cb35318cb648ea1a4e63248942b505b86a4637531888bd8e821c8f26067888fe4316d934950baba7ec3) (br 133 (k 6 10 0x4aca92b4294b34fdc24ac258df3f58b34b910120c8766af44fc59b8495a02c1398b64ff2616f0ec3019e5648b8566d3) (br 112 (k 8 17 0x4141dd675e9671dca34a8891e4a32948d59b34b93745e8ee5d911959662b4a4a563ac11674057a9a8d948e57ab1664cf1e304dd958b3d3e7c99a1a9aa5694a4a4ae4682e4c4351d5992ad30cd86a033f111405054cd9a5c9056c856eb296a0a99acc95475a6871ba598c1374b3b38bd2cd0dd392bbb8247671258139c4505ab9675dc88a0b57159975dd572aeb32d8416aecb9072b59f56374abacf3e24660966509ba4331e5996f0e43535417262f4a959d7625656c367ec3) (k 7 14 0x54a02828de5a9721bd828eac4909592cd9a6e9b24351b98a8a374c12ed8721a95a436f0608de9595a1a909673b88a52334b33760a12b61d8258a553519ab38eb0c2ee2211b589be3a4153f2b9111d5014752623280a64794fc8dace9faa436ac5862ba90a371d24d2b4fc88a4a86a325da369fa5269d6761e3ac315d82093568cd2a6565dc4529415b2bd))))
(br 67
(br 153 (k 6 9 0x2943654a3355366d66a69452bf1d91af42234f47545919661b2bd4d54b051665b480d5d41669233657a5c888a2408767aaa8b232cda25dda6e1) (br 141 (k 8 16 0x669a66caf43156636a9a989ba94a3ac32569e8b322e9ead82a566c337411f3691b344fa56d3b3b844d52ba29494f5c28e91e19a6ec84376532b5269f0508eb4cd95e8b3abe91a82cd09f5d96712e568eb4c9aa92d9708b33753148d1d619492929ed143758d95a934f4760bc72ba95919bf8d9cad0da794f6993526b2baf93522eb6334b9314ada46bd2c44456691b0ca7b4ecfb7193a78b368c8bad8acd251d554cdd3d3d4d6cfa71012cf115e859a63116194f4ac8b2a2ada9a9ad9dc2252a0a6aa2a9b2b5551982e5c9a8d9112bd8894a44562256cd2ec61af4b9364d370889294bd48e0b57) (k 8 15 0x3ea9ea1cac88a0a9f0d14850d2ec9f0669258188a4aa7a1686acdc2635a317777214bb90b6915959d45215e89f2f50d09e9cc85638704ad664fb846893eb12f62286a33671ba315124645da02b30ca629a269a24a2c8d7a364dd528bb22d561fc1fe4634535485ba59c452516719618a52f3233375930a969395552b2494f56545b388929559c0c441776b4ae2219b0d91a4b01709232334d37495aaa9cde58d232aab1ab8a73514f60a1c29a8bd38535a68cd9cdab64c5b91cac4059a629b2a50c59594a8b1a266a023442cb4c6890dc20c5959cd9361ace1757)))
(br 171
(br 59 (k 8 16 0x52a0acd1598c83fcc55f8da8a256990b4a2af4e192b484e73b8892b404219771148d21495c22f448b460a086b34fc70a8a9d93bd5cae16c3101669a26295c91a56176959c52126246a7622928cd4ed5930e32176e127b2b4e61a4ac6785aac4c6aa42a6a0c1334ce4c6b699a77011822cd9a255872b10a91187398894591a4a0855e98266c049113b3989e558ab2cd9a5a9455ecad39868689864ac914e7164f6eee117b4556616db) (br 35 (k 7 13 0x1cd1b9589e1cd66a9b0c8896627aa69f8bd2ce162f60a930dd2ccb530cbd4b4e6334a94e4b61cc1b26c8699b6c4fcdbd5a66ab162598733357a09b66972609a2e124c414e64299abd8595d10d4451e4295a2eb34b525649b44568cd80b05b6256752455657) (br 27 (k 6 10 0x21695aac2ed1ec31a655a4c61927530bb55d9cb3a66db53c3357a2f519445561828f0e195d3e162f480a16cd2145ace491d9db657) (br 19 (k 7 14 0x17a569023e8bd1b5532cc814791a13abd2a5062ccfe1a32b2ce16c322285a0a931014b57a17c8f1d44795abd2029ca6aa58595c1368d3392d498fe4584860256a562eb35390d92ccc130c1757a4996661c2ce69999d1e256568bacd57539a787f0c1888fe6748c9b22ecedb) (k 8 15 0x1532cd1ec3256a6a7e59a16e7af485a0a93070a17554e5339fa56ab1ba448bd03c2b26ce642cb699b6c1a24ac1556127115e867415c21a24d982e12f4ab1a660a3e1609b86a22cd2ccd92f4c142db6571562b8ab15dc22cc5785880c852b12b869872542d116de5c375230e62d8fe8dacd862f4b313d262f42cc66cad7a22cb370c2c64d5d5e982445234ac5d66b6caf4f20a56ca7c8cb361919444ae1bab496b4cf26adc4488cacaca9f236dd9c4ac306561d89ebd2a56754c478feb36190b17b054990548c5da73532ee918be85cad5609b6096a6e9667322292a1a8590c669529c96c445399dccc88a47676d8b10953460aab2cc49af482b84689a6608b34fc5f53cc15e9394154a55c2c2ad0b6690a40491ac92b59e921cdb24850b2ccb59cb6cae17)))))
(br 105 (k 4 7 0x1695dd5b5345acb33763688a1ae1) (br 43 (k 6 11 0x21470a3acd4fc6897a0cf5d2ad824750566870a8b0536e7f6723a336ce4fa7f930cd9f859b44c12f4cd1b73fb3e1c918bdb3aec364c17094a828c54f83be6c82dad835e9271b) (br 195 (k 7 14 0x30cab4049f0c395ad69d8d130d0b6f0ab4298a6e9822b0914052b619564faa436d3f2acc39593f808ab8eb34c98474ee4196dab64d86326c32587748d562ba42a731d48c60a471113966a77196d90548d19232c336e7f6721a8e89643519b391d4052544556bb11d27dc21de0a2476709d7a33466d9db733) (br 59 (br 141 (k 7 14 0xbd1494fd3db3a5659f2ee1414b38b3aed2b405c282850acca54ae3ac317a4c94a5dcb370e6c66a0a4051d618cc70a8a8ea0a2ed1d1777761c8c30e222beb3b0e46829014752b7092c38531475a22a5b24158a9f) (br 159 (k 5 9 0x90a7268ced315152312b2ac9f19b018689f3460ae104b3365630c4b48a030b) (k 8 20 0x9da8695c450516d53183332b6a988ea7227338dd95b6c1cc6eccd396d8cc598b69992b574959338eb348eb45b68292c4cdb6e1c8c4cc8b8e8314c18ecce46ab17a91a7c2871148c62c752b398c12ccd11426e99c7320cb6c3039b6cc3608e136cc3ad92b41521515ba0dbadaa695c751959a47b7062a2461956c12963a4ce1a4ecc38c8dd82eac266bd27c669a29cb6e3a4a4bd4368a17a60c752b2ad2948d0125655c349f7084f9071d48d0d61e4cb8a929291180a3a958496928ccac9f21a8ca1755119a4a8aa6c76ba04b95a0212cab8eb342b1865593ea90bd6d98a6193e739086098b1d20236e3a7323a850db12c652ae3acda886d8db48c96334df0118a9f0e64299b1d99ddc32eab868bd23470aaca51a2b18e899c8c58dae225dc48d33bbaae0a414e1138a5385112591d3853e247054356747586bb))) (k 8 20 0x36a8cb34cc28c5b0aede364c53990a254a366af46c9ba2f59a8d0c12f4e666a72994145ea7c11273574a95e9ba5a8a4a9b1d515a5102469a35d2a582475234351166b6c918bd314c1998564ccdd51aac3787d20c2b4a146932c1374b3399392a46b20cb6c318236c9f30c0b399ba5991d12cc32aeb61666eb6cb691edc2b6db30cab608bd4acd12e6adb6c9f449ba99eac2f63ad5842c8d594cdb727dab7092361aec4ed454a60a2b2db4a5058c89ab861b3f0aeaf4b3215a25d93217499668cd469ba60d233153e2583fc8c4f8de3facc59b75871b)))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, false), (129, false), (135, false), (126, true)] hsym closedAll (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
      · have hcell : c 112 = 1 := hmem (112, 1) (by decide)
        simp [hcell]
      · have hcell : c 130 = 1 := hmem (130, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1.main
