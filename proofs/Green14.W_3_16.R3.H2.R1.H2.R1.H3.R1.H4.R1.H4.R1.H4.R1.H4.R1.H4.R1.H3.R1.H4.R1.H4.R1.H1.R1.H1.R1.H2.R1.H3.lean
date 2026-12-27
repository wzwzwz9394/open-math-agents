import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H3` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3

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
    ClosedState 114 238 (0x8000120000000000000000000000000000, 0x10640000000000000000000000000000) ∧
    ClosedState 114 238 (0x10000060000000000000000000000000000, 0x90780000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 99
(br 115
(br 93 (k 6 14 0x2b4b9464c52a454b8505131ac92e2ccba25d4f1ce8e88ac446e227b0284b9a78e66f708ea58a0a2e91b88a7c4e96254942569464aaf45192746d194a942c9) (br 141 (k 6 10 0x2b496a969ca7a9725e92a2e8923a8ba12c113d8ba22a5a5f311777091a62846549462592f51d5f3f) (br 101 (k 5 9 0xa924cb511744982b11524e926ada0d3f093275625aa2c6096a970b9a78beb1a2658e869f) (br 173 (k 7 16 0x970bc4715e43a0c5c952932cca795e8990ea30235fec627c37a79062f8c9439ec2cca945d26379464b85f3d8ac4385c952932cc5f19c8720cb6218af19c9fb1946998ec37906438b320c873d92c495265986f5192f4b) (k 8 18 0xa6931cc7723c92acc5991ea332e183494353fa792789a866b11e11f4f44d433586c1dd665189fa5ca32ccd62b13133c6b499661ac671dd463b1274bd31a0a9e2c64a5b1273148d3799e589025052f4992f6493148622aca2c398735191e53d276bc98a2a4ba3c4b942519dc99a0c8c98ab345a8654d6f5cd1310da791f4b35e2cb1ae61dc9328c8f2cc62b2e53e4e8ba5876494b79b0a6378be3b9464784cf2ee111d5f2628d26643b14a7d0cd63251110d589425ab842d5c22adb499a7e98aa28d13f9688398a66c545dac25ae125a8d222c51156490249a232716799c65177b2c6b998b49c2a65a8ba328ed8c2355a5c9525accc93dcef67b)))))
(br 147
(br 138 (k 8 16 0x4752914f94ab288a3b4b29e948eaaca228eb2c96a3aac93188a52db0c5544aa122b521cc52b5165dd4f4bd5f54c8d5793a15e66d4c6920d7719aa1236222bc88a763a9909d36d7b1ed324594e22c7b36e6692b3c14f4cd725194e5da75755462252c45decbb50898991ae8762db3ab9d2cdb5786095e53a3483284cd315965357b32d3136d1796b845cd42234c1226ad2d4cda49752b4cd28a98a7551888a6d4c4b16d2f14fa9a92bb36e5ac9) (br 102 (br 125 (k 2 2 0x2f4c9) (k 8 20 0x83966679324996a4945353cb62f4cf05abc8ea6288a4a7924298aaa9ea3a92a7416d263b8a6a7d8c24a5b578d94453a52511ba92fb186c265252d54f578ac112a7abca9284b55d49d4982da4cc95994624ec63b2229289d12a92992b31924aab488a5aa913a54af45ead4f77b23a2a4b52ccf78b09d4999e6b1425a89d16b2d2859244485284d94c84792a9d284a35eaec1f57a2a53250972234995a84aa8a4caa4a12d52e11e992f5762655ecb)) (k 8 20 0x12136cb90cb9482bccb60aba6c94b48e8b294e4bd9e894d16628494188b14428554aaaaa29552bd45888fb8485893a56952db0ad2c5177b32cbb1b6fb62853d834bd3751d53949c34d112af1c22c4931ec8925e5385252a0c1cb348c22ea9d3541589c3095a8af44d495ecb433e82162831bc8da68b1236224c499708549b24ed34a2a5a4bea2d5b42cb94599cc422c5b36d5e89b3d7a4b854493969965e88957d3457acd6b250d9304aa19696ac4d1304c64452d7089928caf1665195e6f20cfb62888a5b5522296a1440aba6cb1525468589825538496a223ed5e65976c54a82a9f650ac4c52bc6292a81142254c56d8c6870c14bc956da3451622579426ca646db3d5a3644ab0521116478cb538a75d93352cbb5196250b84730c1565f66dabc4e94590a726cae57b1d)))
(br 140
(k 8 19 0x19e90967254b499aa6aeb144e682a6ab30d4544855da0a8a516669488ba24973054d96953304975356a17a969a2aed158a0b15e9ec8925c1b69a9cb164a0af99d4d4d51497a4a99a734b29a49533acd0e2ae10e12beaa928af28cbb2ccb12658a15e9d364ca15f25554da163251b2c53e8c1182c542832c8124d11aea74d93051a21caf304e116259976c54a97725a608fb63111709b65f1a44b6b6a699e7320e67982af5e842b05454e61b1d26e2a66ca9a895a4cf25e4a4dc539a256d6b53252b1ded219689ca9aa0d4d3752e3a4bc5aa9b395154b8ac4cad9961b29d305398ea8a14daeb165a90896d545563a8527296b1545065514c5579973d5e8c53ed338acc42053924d59a1a669b9473848d265175051d628ac9c32d5a8a3ccc70c85394b61b09)
(br 112
(br 138 (k 7 19 0xc1324469264392d16c6553c97a34a15491326496a22a764982286a7b2c97a3a99a8490c457224c5b32cdb57a742350d4593232ec0a7e4bd0d5553d1349436a35725389fa34a125d5229d9228caf60a542752d4fd52518994957624aa796c4fb2d5ecd11132d7225a49b36c5a2d5b16c88b2d5e5d8af32892abca3305134189f2bd7ec512611a649271350e5a265422349f24d5b36d5eb5) (br 134 (k 8 16 0xc2a9264d128460aca96aea65044d6d874bd5268993250a9329424b4c14995e284af22aea08b2d24cafa2a742a50928da24b4af4e9b496a42549454b51d4853a75152608ea929f41b50754982089accb5214753a85046a4d5224ca9578c125c8b539324e93e4255d21254aba8d0d242a5d622a529508a164a541419192e3da4d524f9422ed075197e2b69fa250757b3444d1d48491cb45d94257cbc96e7caa1932f4b52129b25242928a71224b234bd17b9856e83214b52f4fc4ab0454943238d82fc8c3091a893068ebd) (br 142 (k 8 19 0x2f4134a1a9e656153aa4d142a85798229caf418b64b942554e888a5a9d32d542c47996a8a30855908b16094532c9c92ea2cb45092e68d9498c453a750ea7d2424088923c44cb4448ee47972791f43e912a29445b15e589943ea2e99a0c53afd7a48a14428c23698252d5d088d54aa6125c4b99483a224b8bd2bd115964296982854ea352515d908aa20539429332bcb129d8215f8f0de6d92765266aec453a4ca529525a1729f2f499079225464eb6c5d20496a12519f939a6827d772d4e6621729d919394248d838932bc57afcb925aa327582c507b4453e20c7723d464cd42274bd28c992857627c9928d8a24d1128ca15f836912cb12f9896c5054998a7f1b41d5ecd) (br 146 (k 8 18 0x4443d92e136ca32c4d1dd6524d12bcaa45ad1b52d7ea304695261135299884a93ecb46e7e46d3f54d12af1224caec504f296a36684669521386b65544b19892d3348619a58cc4be263511d45066246ac4da1848d54c8ba233144847972a3146952c45791a51aa49f9f9454b496a8a6d15ecda6847926a92ec8b254a791af44f8f63692e9184f9ed854fc9748e5a15b9ba3656d4fa19ec39a269748d2615bae84bb98528d9ec4a93f3f14f235e82e5163197e47cfd5eb50bb9699a5a86d8ba40d3c5797b1b334992ba39a96669467e3352d535121464c976cd4e66225ab12d646c5) (k 7 14 0x1090af50529a2a621234cd529498a5f95f45889234e5374ce12cd1294995e19aa6ca68a2be42b505a8fa8bc859abd090a75762254207b48e1268d551151552579230bf589764f95f294458a0e2b189751c39a6d24c78de4f927134dc4ba7e91983210c1b18be57923898c9a78974fcc19bca56a5145ac8b2ed4e5aa2ea094daec857b2d)))))
(br 98
(br 137 (k 8 16 0xa2aaa822656a3cd143a9410f4515ea9a94891588bd21c75265293c832d5e4c946cd468af5ac945890254caf5e997a695d5ed5336d2394cb4969254dd2f1766dcb67e949294b6464b60e1f461494d167896c9499504d198c14a0a5a4dd2d4c49fc8e0b0910748c894099e504a213b413084e9bc792e4a32bcad60522364cd4e52d98842a0d2d235622c5a25054f345831d2baa7a4a3056a4c5714c8b8a34814169a133815c5313063b15) (br 102 (k 7 12 0x8ad2491a2a83c44d932c88946444a7b16399bc652d5763646f4458b52d1b3588310288abd6327e84b16bb2a5969f23a53d092dad665a362231b5ed6b1accb8b89294c6f42523454b5266921668d166a08fa812646daea4c496823a932175238e84c96c6b27f1b94a22cf) (br 132 (k 7 17 0xb7abb2d46d235542936f2a5395748babb652ba9be24a4a6f7d9695345e7a2552392ac49924aa0a2f711b641ccf48ce64b4d916693186de4b6ba2bccb525b546d5d9c89936d771d12339a5a33d2341c9d2e4bfb792d548bf5dc444f932588adcf53767854a231b22cbb5985dcb49ba8e5dc46624e52d4fe4705) (br 142 (k 8 19 0x2f4d932c1192665a443066ebc9664109f265766097a568c1589662cf16370a32469e550a324cb31186e244ab6315b3ed665d97a4b4c15892c4c9624e9461772d26eb19668525b1113e46b64cb4897c204db48c6ca22a499691282a2a9aaaa93b32f9263049d36539456ee36d6b24ccb13e1192665a469e514d94b6c66915a08b48a7d766797a4992a4c9462445518562731824e479454c1a497a0de41a7c9d6c8d988ae46d8db2d88d53c5b195167d89f5d8575b6ad2649f2cc932c4c6454bb15d56932599264f98f12126b5a234f46c6097258ccd23bd8ad2c4651e45b1acfb132bba1a1c308a27d93a2e88520c734085d5884ea057a1167d9bd9e4552d8892512d6b14f5052557696b1a8697a2c92c6d26af) (k 8 14 0x9eca54d147589265ecb5334441be7e59c944a52532d114153e99c5492a5a8a92d24e0a2a52d88899a5f1524a96a2b492525ea8282a8f3f25a8aa835d57896927054448dabd0f3113f92a228d865a7d4b94a6615f2544496c16636322258825a22a394944541499a4a384b24e4a98a5a88ac492a629ca5e96af55f4514d48cb3283312c64a4a53341d234c60a2cd31546222529f2655315d94a23318a85ac942748d928f232cc465a630524a98c4449a6315bb846c951113315414fb19657ad45048d92a228aa0b31b692524a32cc505446c6282bd2c4b50ea4c9632913a48953114568ab9)))))
(br 84
(br 102 (k 7 13 0x12667c94750ea4094b46c571ed265151b4553f112429694d6166213a4492ab8aca9327e4a8a84aa4e228d0cf28b4192a12197412be1a274af2d62a50c9199f2545622990b53ee8aa184e9b341144611b299acb311b24ea04449473d99ea1c864a2a6a4d05812045152fc4a872196851d1267d04a18688f26467c9622bd) (k 8 17 0x3e95b052222ce4a8a84fd4d33e4abd25451d8f56636a593265c351522a83c168a0ad96cfb46cdb224cf92a42bd1b61b5970545662af25e4fd2f0cf3eaf43e922b59289fc6e6e414bd516722347d24a53a8268c14ad98857af4a7a466daf6a995b9fc165a0a13e90e57d053f46d392472d236c58d665976d2cbe1a43499204928db57af64241481564998ac4c96926469322bd5b1264c91358abe950a1438b357a74b58288895f05255452d499568264974a8fa5fac4b52b4595552d6824c87ba6a361b091593d8d9274da678a0c95074dc5c64b3944d234bc2829d236d29ccc60a24aa0a729892588a42bd2568a44509568ad2356a12a46c462ab9))
(br 70
(br 168
(k 6 11 0x12d495151294b60a9092146d3f4b61a27f5b4be4a4b52f8ac4c3460a5ecc44462a5a97ab920ab28934f4af5aa4b09)
(br 175 (k 7 13 0x22a4560b311318aae46095a2bb2d4555e304d9344bd34882b65153057222b31504fb1d292a6ac21665cc9533a08d15867a2e4b4aba97c96624944b58caf1f4d1968b32e4af888af8a941244d14556acd05f58d77b7aba6688d9b65f24d2f09) (br 189 (k 7 14 0x14996a669fa4692c743348796a8e8ba4a99d3c3aa222b6cd4b64a8acc429ccd24cf6b59f645c249284aab4d113a57966c10c157af63a303152d4c15c91d2f5254550598860575a0ad325175948d33d14d5964a9ecc52d17192a7b1116b156689296a869cc91a4b6f574cd8488dd243365a8dcfd310c12f45b9fc8c98d2e276d) (br 196 (k 7 15 0x11115e43a4648c7556cc1b59022bd2688c7456d9a60a5a8acc460d3c366b660c245a890a2b1d2e5134c43654d94ad2b0a62535415752590a2acd15e6cc26b62aacd2b4bd43486a1496a1a5ca12b52130517298a2686c54d222b1321c5696aaf2e4c5a968db344a51b6695a9ea3a8aa0b31978855550d2d4bd52c89c55836d) (br 203 (k 8 16 0x1822b52239c749fa364cd25a5a8eaf125579234f1926c93a4f9425195a6097a25ab5284a32b4e628282a9b3f53d4b51d5f1317a4aa4a5a8d94c60a4c62ab91558e92ab28975bd5d82a4a8692d2bd6b09242949095a94d15f3f345219284fd71a0acb254a6aa324bd446ba2f4c94465a5351152e2acd0be2cd9a334e60952f8e71d44525455815c888c755e4b533a7885594cd243254566222c5b3ec2dd6e1343) (br 210 (k 8 16 0x4a52515a88905454d930525578ad434bd344e63e8ad4349d364c143c744956a304b53e96b24aa6b6ca5a4d5e22a82ab4af438b52b523131298a9824953d4fd298eac6b91658ea9a9ea2a92a0b312422152f9ea622f65a17a96d054d4a64a4bd3d4b531264b5ca62a61d9d5c4954a4d188b343455d5c60a4a93a5353d66a4a8696b0912d45468c459a53d72b1a1a525811a25ae43795c41d523aaa4b412e3118e8cd2b50d2d612335252b4b2c566343) (br 217 (k 7 12 0x7dc952d44424cb3b1b1624c9f399414455f1d2d67da834f19a92a2b311162b525334b57dc24608ad3054f57856c752243830515aaa7e94c7572455252f5059896f454910adb6d1b9fa8eaf0d160a1e2615aaec74955944badeaec14b543525848b52e4af1665c96c519667b16592a2a96bec5952992a1288c6d9b6d) (br 161 (k 7 14 0x149a0c9490cb4b2c4488c541f4cd45caaad76f24688e7c88d8cbe2e4bf2b4b113f8b3986f5ad231f7114388b52c2dbec8124d6b1671157c745064a96a1a2e3115063b4f1755963a8882da22cd4b521928b5c75654462b310b5c08929276bb7aba668f62d8b57d85b2d6a3beeb709) (k 8 17 0x1252d45a9cca7a268505f84b16bb909398bf2cd0e489724149d988a789a5c44d7a6493d56a1a5ad74608b9364c18e95e89a63151295051165b56347363d9118d8cbb59f6cd0d912cbd1cc5ead6bca22af8e899c54c10d98297b1d5c92d49515416622cb254f52d455112362ccf635b5665ad7293459a4153d4b4c1494b5434cd21b3f346125ad4b46ccb15e8b15e7720c57942930935aa5c35916a3116a7898ac12d9a5ca3a36c4b8491d2e45ac2451966cd2f8a3212ad2d4e616a60ae4aec244c93ecda792d4cd2510a5262a82a1a92c7482cc4a6a8294a22cd4255e19aaf12f584d11c8da84ad48a92e5ab06264709d284ad304bd13e7321e264fd6b54d4752c82cc55e30492abe9e042c855dad902204d2ad2750d344c1125578fabd8e89f24a8a90aaf1324f942bd2baaa92192a5a8aad59a2b4b55c45a99a693061263)))))))))
(br 161 (k 8 18 0x6798258a9f1d2f4a7922730568fa652163a2b4c98aa4a86a1cb50734f8ee1cd2e499660be9f1dc972cf1613aa6af29f24cb3a78ad2fc9327ca12cd0ecd0c14399a265455696b090b3928a1458931d8cd2c4c12d596af0fb5ea2a5a8bb2bc21592b52f59a13b2528b21454b55c82d8f65dc953d33521456622c4cd2d6127114527e122cc5997c73669095a8cd5e86f32c5b5785995ecd16264ad416d5e5caf4e22b28a2d4bd2bd9a43a6217b25193152d572848d953c4996625cb32fb347310a8aa4a0bea48f2ad2cd9a871455696b090a7458b120596af318e466a1217ca7a7850a5e8b0eccb578a795ecd0b65c99abd3891c25c7353d9a454c1434cf24c17d5a5d966cd43858ab485434b548866a64b515a9296ab18492522ccb5782e532cd2750d2d4b12f4e255) (k 7 15 0x5895e9882c8d2b14ec1427562849830d20a494a3a26a2abd62379b63d8a2a2aaf4c8991ed22496125c8b964ad4888851ce8a4352d4852514d92a5e90a5a82abe26193254f50598844cca3ca82989932551572bd)))))))))
(br 96
(br 115
(k 7 15 0xa68da3292ae14e5154253f2128ca944e54347d2f49e32151a4a2c8998af4b51433394f11c5f1dd16378409c24592aa52a4b54b898a5ea0a2ca789699b2c98a328da16c910c649fc9753898d8d9f21d4f4f527335464549722ca92f4cd55c5ca0a9aa9a7e5896a42d1964acc66a822f451c48d23a9512a6e2b2898a5aa9a5ea725b412d517708a0b84cf49e3b21)
(br 134
(br 83 (k 7 14 0xa54b8a5378f29b4648ed0ca91561ff651371d4a54a3fd130dea29431d5e8ab58b2cb353c978ff44d7a40a8294850a94ad8e952d12468da321025d92e952b48ca52a52d5fe2beff24d57a788da46a0dec5757e26c90891e57a2a95717b6532d2d4e8fa51c5512d308dead12d5592e41a75294285bd363d9bcc9162974a8cb12e958a919176a590a8aa2f2f4a54ae1) (br 103 (k 7 15 0xa1bfc2d28cd94bd3254d528bd4a59a4a5237f8672b4a1a328725caf9ff778eccd132ae1f4a1952cd2bf1d4a9131f4cac29812a4cdb2866af4c94768b41226a28a58eb44408cd32a8a4293d4e4a94654b09) (br 95 (k 7 16 0x59d4721d4a56b8491b3465c74ff0db46dc266a3a25d9641c5c4546d709174550a4ea8a66984a28be6590620e2e7d099a96323f952465b66695525a85514a570c24426da45d512a6934f14920ccaa2d045894a94966b5) (k 8 16 0x1b65708b558a96596651a66771396d949644812b55651c5ca28a9669626486d8ee45aaca370842aac931a28b88645acc3294aa310a64aedfe8710a9683ea946f3b9420ca669f41dd367f90e6f1846da26b5345464748d214b50ee899529b0e145ab4475138fa5ad1558669fe8e943335e49694309504d15d90934545474cd59869335414a4428ca54a049532484a2e4da2622ea1c663a34a94b509b48d133454a5a952294958ea3596971c26d8a53fc52b6ca190e59d2ea3953839bc529625e8dc51d07379166636c5351daa8cd254b12f51d429474754da2a2b333094f334fa25c8741d4f32d1628a9ec751b44d394842b54570cb6122350717a468bd234db2a88b5510e4b8ce4e6aa384cb90a0e951560dedb5ea3a58d168236ca392eb128e33af4a541d6aaf))))
(br 138 (k 8 16 0xa4ccc52d955915e5fb84a715a6499e324659429d2b54ebc929325f615e8fb84c95ac8446855bee3a5a94e33592b323eafa629fa9628c5252a56abc1850edbb2e1eecebf2928ca5e6625264d153113662c7494c9df6384a51365794a469c29741cbf5ab6c314a9668c542e3a5c9437084c53d52a5246b2c54afcb310b2a59a4d8a965aac98a528eb6c65a869894a66b24a1b852e474e12e4a48e25c9064aa5d0e49c5292a55b2c4e92a568954394ac92a41971da1b854f17) (br 142 (br 94 (k 7 16 0x2331761c519773749c254ab4d88b2854a0be93936a7a926f0ea4289b464794aa048ba4d23708671fc4d9bca16589b24c7913a459563ca94528fa4da15b2a7141525537094268c1c4a8fb4f4b3ccd413b89cb84cd838952964e292a9b854eaf2a6a4a3626edb26f3f9984592a2d8fea544c7d28c53a6da222c9319c90a9d377d9451d682cf) (br 144 (k 6 10 0x2746d515651f493a162b5c27509d708ad49db667a14968754e897b283853aa4bed0945d0a8d1c22359e9512a2cb095988d7da2e1d565515566899ecd) (br 104 (k 7 12 0xab2ec95294559425997610eab52996ff0ea66a8a4a8469368c96736d1793b2c26c5528aaa48ccb46a32ab11a8ca8d4a9703792e93b64aa9a4cb1164ba854aa70a13a91a51a8a0949252e53a84939274cc9d4b94ecb12f1f28d4a14246a3e96a5ca329d5a47d2d1dd8acf) (k 8 20 0x2bcbfa4962c5093c254124efba4b342fd56a7cfc559164d92a518cd0a1a172752936555722051a508592053a136a5284e145b2c9528c234756692ab34b83b9664592eab28ce14388142d1938440a7251b14709b42727f28d8a58acd7e16f25cfe8ca4e25c8b65a94953846cab54f17081428b164c9c9054a083d2c97b6a9485468eaa292a47c47e662bdf6a7a2ea5939331f44ba4efb24f09273178c9c22044b95ea2a6c4b9fe8f93d5255e67c9c4b8975257e57b855a25b4f5050922e5da4e4dd2743bfc2361247d2d32e667db3c3b90e9b9398bafd8adb)))) (br 94 (k 7 13 0x14e52c9c14b171f54e90cc42150b5164298abd4f0709b2a713957ad457bed33266cfa99a21c2a78b864dc25da267fa9c58cff53a276f2a4cf1765496aaf90cb4093a2a7aaf7d9fe3f84aabcfa8b9a2cd) (k 8 17 0xc2941a4b6d3f45c93b4438470cc6caaaa8a0977da2ee133cd1429932110aa2952599a30905f94657b6cda424b217edba98db25e7e212839095fb6c6da48af2ac8d3256619213d1a59a5c8b0e12352e59dbe4268ad484853a4289b2412eaf6dac56a95053b84c92d6428ca749388ca66db989a28b827b71255b6a4a7e33da329a28e13442fdb69fa2e68ca65a14936d179695ab15c4a50db22e5a57b853d84b142bcde9f8bf25d3112f3d8b893a5a973fda212aaaa6f6d4f527514a6a7aa289570992fb28a9e9f43269a9ec5cd1909552540ee59aad75114752569a8d2ca68cf55914d31552cf1658b8772a495a6a94194451d4a55492a8bb8612cd))))))
(br 108
(br 115
(k 0 0 0x0)
(br 83
(br 104 (k 7 12 0x52cc47fc65274842ccb1528832ad411e51349d7b2516a5e9232d26696a464692d4de264a459e7a84c8dff050a118c6f49d4a23645956a55e99611a4ba4ea52f5622ac8928576294791969d9289b2360b1d) (k 8 20 0x2128ac5ca52bd1349cb32a42a5661158ea355149ca98b893b54b527642b9254a987fad6422e4ff2bca9a9622254b59687fa2693c852d6a82650642aba3e9563c89b90a2e52cc454ae4529723d9532d537272f690aa7139285290a9b0de7b1371b1178ca464da2c1ee3293a367914a389724daac26cff44c8f42a363a294b88c2a09631d24652c4c5464644bfc9194a449676720e529675382af44954a829aa5a8aed05514c4a9c4496a22515c5053ec28a82b8ad4ab23a98a0b675e84964ea5254b525a7d9565a95182af692156d5454b92b455a54a117ab59085e9724fad552bb025cbb5494255b551d274b59094a2aca92d62ecb))
(br 87
(br 144 (k 7 11 0x17a955944517a46ad42f6aa24e7faf56b3d19a4c57a226bd5acb44f956b293229b315b513263275e8bd5ac944ca231510b49c65956aa8ac7451e1225e3a98913455318c897cc5633fea22f4b52a689b6c4b8debb22acb93909262b0a3f27476164b5254c44b9569926259a2d52d5) (br 109 (k 7 17 0x93c9509235196a96a3565a2963a2960a475274662acb2cc870a96aa228ea0a16b2757e2ab90a96a855952d54552a828a956aec8e84dcc4892cca561cee1531c55192a3a88acd3115392a248ea964e127464f25ac945994b05a3aaebd) (br 94 (k 8 17 0x1070f2379f65aacc4651183aae2ba2c8faae83a7c93a8e55d2759ab6529394451949e0f5324eada8e51d661dd27529118392751c93acd5b2949ca4f07a9e8c4cd2549e222b72d41511a896249d5798e64a3a62ab8ce2ccb554e4e4c4b183e3c5c91d59ab655e6251c8152911839193ec93c44ad9275992783d0493d44b1a9e1499a3ea9a8e33aae4c4a516652d4e4e24f5383dec9e9aa41d278e85497707294b382dc449c61575412c63a14b1d98a2225f07294b382d9c85aca6294a24f3124ea38a238a62a8acca8a964a152a1c1ca582d249c8b12d6a0963078e87741e624754796881295512a69ed1e4b3f) (k 7 18 0xc54545291b052b2409125ad5346c52c7c4cdccfb282849f7671965d936a19f685e5c3eecf873b85a94b1541509ab90b4b8c52ecfb839154b531113334b94ba9f25548a91769718a54c1c774592519a41e9e7fa1292a7d2b3f10922d0242d3e4f448c955b2554a12a811265ac14424f2379f65099a5aa969224a829aa4aaed32354391256aa0547109494ee83a945da667eb3))))
(br 79 (br 101 (k 6 13 0x2b906238b9378f31715258957370ff0dd9a4d972274ab628c554962670836289b548d52750558a2c1dd37559fc1e54f9b8eebb19a42d725094a20ab95497697) (br 109 (k 6 13 0xff17c9b559221fc8b2454a274a52456654b14b103b9bd8a54aec354d1315fe4d94ab506741c7720cab2d58a4449b9fe84c151d4551a22cad4d92545552b9) (br 93 (k 7 14 0xcd4c40dec5464a97f8c52a69e1bca12ac6e18a8c952ff17c73138628fe54a873f173378f3312bcdc335313c9f6379567709b545193c96b070d1484f28703f90e7fb552d414a5a885a9c48762c7fa1a3297) (br 89 (k 8 20 0x57d0b01d87e674d8a7d9c8ebb89b42eae3b9572f87f48d0f7b2bad2b26b791d42a2a0ce9b57cc566d8c2ceab99d3643c6d4b10e26cfb1acabb1833a6c878da961f0cd244a52e69e093444fbb3aae6741d361e4b52f8ac4d9575dd4f09348cce9b158bd314b933636244a54c4b9456c64dd77a58dc558de8d887858c68c8a5156873f90c3ec79839076ac2b46d3623aae41e6e1b9372f891decac94a4346cfb4393c465567da1697) (k 6 12 0x105468b58593654ae45489b5a88611ab92a52e3f95acd16ad10ff3348726cfe17d3a21c9b4295213a8897d15338872e516c50671dcbe2a47f668a95c936bd))))) (br 75 (k 8 17 0x1024a90e468d516505204e249552b915149ca6c2ca96a92a4e96ab30fb354b52350b254a95c91e56849c2cfb1266b0d6870b50de8662c8785952ab59b3415a8296ab32c556d11625a868a059a334b94694a9b0415294d94a939feb516a54ab5a259b6c235056892a6d83459a6a97e2e133133356a3554226c8d42d172d54a2949b19ab55484091a2a4814985f2a5571716a6ac8572cb052b6c95484b33f88762cd11fe8636c950b52547736e13213455116268cb64e14adb484d18c936bb) (br 131 (k 5 10 0x5494256a1cb512266936336922d52a2f6218fe45b14d13350eb30cd5e9aa589b6242689e50ebb) (k 8 18 0xc242952c520ca12b4b5344569425497acd8b8c520c9b4c5231ecce214a92f48ea0ad1334eeab0d15a8669dd3755b2c6d84591c579b8d136e4ebb19655866a6d6614a8493666aacb115658b2c4daec54d360ce45aac32bec489e6eeb33b8429225a8861225f33aac5598a5ab2c68854cfcaea99b61386e26ceebb07784922528c557cd516aa966ace8e3442f47b20485ac6932c53612abd24d9a52922b3242cb938a51e445ad44696ab10853450932cb55291d4f5fe25e7f262528eec52a59a2c522ab0c5454a5245564e952508cb5895a5eb6c1bd273ecd12d54a48854bec7b0b654aa6ab46d9ab38ba3c0616d90a0c51e274ee4a89d3348f68916ab116ad2a58a2ad723448f588ab2b4b115a255192651edb484a95d86295a792a4d513633a361b886cd0db37aed6687)))))))
(br 102
(br 104
(br 79 (k 7 14 0x4bb850b14ac52a44694ab5216bd0ce519172d4bd1dcf61dc7b2f66221c4697d1383a462b4774baac445364951d8598a26c23c5c772f68741c85cdcfe2225097a46aad1b10e2fc2c8621d671568da173741c9e1ac7f1ed0b21d460d68d50d2eb314fa18971027fa2492933317089b9bcb562936bb026cce5f1ed23559421ecfe385431fd2e25d5212ee150c9b5d94acb) (k 8 16 0x62aacb32ec529025491a5a8fb46d7a22e419fc20e7faf9c2bd17ab520e52b14a95588121c62a948922e2b90e528f6ab4d8832aca1294a914ab565857315271dd071ec8720e3faac9fa65761a4774443495242a22a50b52ad364685da972593af5668f1f645eb64382f5118baae7f51c670a53f88f598f67704359a1d564fd232cc7b2ac875d8508da5594a5496a8f2ed96ff0755693a4a942548514eb114746925a2d472246524eb8556122ab28ca12cd02111204369188ec5d965aaad1a11aab214a128ca90ea50ab53207b2d536469c2938b523552cb23ea32b54a97))
(br 134
(br 112
(k 8 14 0x1334b413d1e7f89524d2e3f88f3baac499429f2a44faf41dd1e24a7721d3e2152d284771429f4baec1324890297559fe2ed3e5094a25c9f5489f5eb2c25b694b87b67c659763d9562fddca59576353e7e46d1f49529528a52ac65a84bd2a6464cd2553d178aafcc6a521768719c771773f44846e7f4727f5756cbe283214cc44cb5254a52e266a4cbd4f47d0910e448f24bc9437ca54a10e9f92e94c954f253338a850cbd154751f53d334260eaf)
(br 84
(k 6 15 0x161494658ea2aa4a494b50e43dde48f9d49d4cd056504c926974550757912679462ad0949450c5d6620d13568519fe9727d6ad50bf3d8e7285122849b67a0ebd0e246d22a5)
(br 77 (br 189 (k 6 10 0x7f59a26659768f15a5d9665a94a8ea5c5694a59b3c475322d57a25d5649abca08ee15ead409175e992e7) (k 8 18 0x1415c464a3b212854512e5e95e679ce7122a39cb64254f2091da287450ac290873d6d25a09542bca128c912ccbb408af39c832ac4fad5322ccb539ccf649210e7a3a37412857a4fd1b2754b6d11d8392eaba2e738755945053240ca45996ac9242a0af48d93aa5b6f0450a42b8aca25e3a2bc97a09411d5652829089db8942bd141484a1968aa4eb244b99e57ca44ea96dbb310294aca2ccb5649415e94a4547396d45a1e941ceaf2d4b3a0aca2045aabccf27cab284e75e89733ce7648af9489f5289d5948945484a9e411ce679d44b9ce8b96e879715739eb639d6545692659414864aa29412857159490902509cebd17a5996a73b2440ca4a5b6e24599962f4b3679071dd4641ccf32cfe738b31cf6346d3e2acb52cd2e0cf2cf2a228bb415f56547473af55f5f)) (br 56 (k 6 13 0x2f4cb33c3daccaf22e33996156599765f0dcff1cd2e23a92dc46aa852112e59d055e2ccbb2bd0e7399f43) (br 42 (k 6 12 0x39d5635996a120e73d8452d666795f41084a735b2137f25a9ca54c6aca8ad24cb5095932465b54aac76c22ccbf2bccfa08d52f4c94764343) (br 161 (br 35 (k 5 10 0x18c892cc5f9ec6b1ff4b0d76b15ebb32c92a7b4f) (br 28 (k 6 11 0x15b1d2f444b0a9191d2bd6667d0428873a753d40dc44e5715059117b7f26915a489d4552a65a842f6da3557184ac6a2a3b21) (k 8 17 0xab2edb51acad2fab8aca204bd24a99a09498eeb4a094a2cd2341e3a7f91741ca5b1a9e7396c3fa0e4f9ce6795f5f5144f8bb5ad4b5f99e2ed4b579964bd413fd173fdb441c9739d761ce4baecf6359961761dad76d17ab2aae73d6cc68ea8aacb49494cb3fe24b387b59d2ea38a5abc6b1ec9f2cccf83a2e33dce0e67fa5d8741ce717e7393e59c5cfe010af4bb0e17d498394132e2e7386aa45815c4bd27296a84a3abb41486da28290b2492a2a90b54a0c7450a3a84a94bdd286123a64c84ada9265a87120f0a0db576a5ad6176b5a976dc8873aec7b16eb645e4a284252b565456926591733caf39c8b9cf6d117b6e440da5f568fa4494225c8939c9b5b31a3b9ce56aca8ad252532cfe1d19617ce75da9e1cebb52ccb5782f9fe9719d8741ce715b59c5cfe2b))) (k 5 10 0x569ce5a97aab1565ea7cb1a96ad8f6b333c5eb2c3b9ceaf)))))))
(br 139
(br 115 (k 5 8 0x12e4d93eb92d44faf454a1693a8cadaeeb48c52b6624ba2aab) (br 95 (br 133 (k 6 11 0x5b0fe518873b8a7a4d3f652a453e7aa1a6ea10be118b65ec5ba7896cb29aa9a7ea1a7abca72a084ea37315e5393854192892d8d8b5de42bd) (k 8 20 0x1accb1ec7d8f6659dc9f2cc558a52d429636cdb16ad8c69f398b321cfb1ac7b32d2e3ec7dd6cab5184f9cc59a5e8613e730d63d996972b655a8f121664fa8f2e1ed4324cab21c3d96d65a5ef68d0da495115e96614a50a5c872d4ab1b43d926bd0b6b3a198b4cc991b4bdbd9c41dd56c5ab662cf64fd2f53df621c5b1632e90e91a72ab53c48d56addacfba18c5d0c6d1def67f2221b5494464a14acb2354d285118a9112f65aa905ed8c9c9e45ecfccb292b29525ec6e4a2a4909d48927e98d95299684c8729f2f4a12b44b1763a1ec3b66d8b12c6b13ecb8ab842a55611cab2153e2369f1dd26318ab1fe771b4b32a54658c408da54dac888779b246b5e2c54dec54d6c88becfe10aab24ca318c6d0a0a3b5b50d63498d6cda3654d56b32a4b6c5)) (br 101 (k 7 10 0xab2d448d525599c509525596c549c2730814c84093a2ba6c469365f5596a9716a9ebfc2e4a52a4790be91a2aab15847aac5e9bc472165498a4547b5599ef619c7b216ab284bd294862862394a7097d2e9f) (k 8 17 0x2245f15262a4e5b16a5485a8fcfe939ac938bd2fbec5e8ad2343faf6be4a8ee10a812947762952ab11216c3f2f85e9262b97c6755a6c5a95a136b923c4d91a85a540be8d42c3726d72812a55697054aad2e8718a2953f7d876258b63d8bd50c91b1452aa556ff0ad2a4972d4b935876ad8a93d9572f6162e4bd14f23e5a3b9431548c26cfe7b18a859465f08562a86858fe43172568fe9755a7c55a460b61746c770dc6714aa34d88d91c9b1dd1a4448d294d55495348ca7b565b06e339469b46d8a126fb93855ca185abe54ddc2350b50cbf8b08c11a54aaca65a8d657e367dd8c85c9c5a88d4750b55a6d2e49c2ac9ba1a4e85a5d0e18aab1467b0dd9463590e973151b1b29e43c2c24cce19c568da6d3e6ad4364d8b48cb190e4baa6fb1561587624cf623c930fe470dc5f1bcb650ca957cfb4bd6dfeb3))))
(br 144
(br 84
(k 8 18 0xca5aaf4750937d9325ab845793b110bd2b5322bd6532e12555655756ad5165516822d5c2408b296b473fd234bd416aa232d149166611349d2268233ca4acf2a264cb356e20a65ab5424ccf6aa66ca24cff0da9899f471fe67a873749d7a27e891ec44a5d31709651669d88c94a4a3ea285071ada93a7092a3ad544eb1a3ab5565848c6a82d561545596ba3e85997a890e5650892cd5e20a7457a121f509448726d0709871b499285e99684e85652256b4d0935ad119296a7dc546aa22e7)
(br 89
(k 7 13 0x126b5494fb11a88c2531474445f625d6a84a4a3ed41574b5141b288f41d6b3d4552546db4aa9aab19415c51d342a3a46d5446128aa8a51d379289f2fcaf5ad0c5a925424b5a587bc58d62d5094d97611ebd325f72724e2cb09192b53ee7aa193f426620bda398188abc889b64b0b)
(br 79 (k 8 20 0x12f48d1139c40aba989ce4baac559ac1bd2e73b2c3796a558a0ad691a6473a04a0a5a92c46da20e73abc6599f9e0ce49a2273abc41ce7579cc4f469090af338ee739bc93447824fd5b46d114749fc8d2fd991125e7716aa0a635727e96a130721ce7d292347d2f39f2e4952f514abc4a6c359092d433a649122536630408df3f56d234bd367f0e61b95e43888a4637aec6b32cc6238889ceab32d1a11d54d23445322ee125ac1d5721ce74dd0c28d2e59d2f3bb0e4a52f83a6e494991434b6131d03d4ccbd29408bf32caf4992d5351326f257f92d4a622e131e9fa3e26ecec3857d0d5347d2f4393d50eaf0b) (br 94 (k 7 16 0x13f48d31225c34749c9e8a3a865f9f8674954749c77448234a350cb9a3a4f2526493bee62af04d946fb13699136b5578f609b7dabcb5559763fc1c44a4e91bfc5aa4a3ba6ea18929f63ea8cb52adc247d3f29a9fa634759e16bf03ba0e9d4d86f2644d926fb5794242ca15f946cf1439f85793a9fa6c7b28d9e98a46e7) (br 59 (k 7 15 0x14247912274a14192f1fd36af32c57a8cc915e518af1ec974dae43ec9921475aa89ba5d3192a2aab15670936bb39c4548720e8a92eab0fe8d136cf1c28911a379569957942264d52ad466484c9923aa6d0b1428d5c87f26d7695) (br 54 (k 6 14 0x28c328e247912225325c8e750abc50b2cc90992e55e5191550afc6aa2aad0851d5326a99221a36bb04c91b8d1332945446a255e659922650928d5a12e9b32ce75a97695) (br 49 (k 6 12 0x284e71fc2652e988e183873a0473c962aaf12acf32cc908db54854549557976ad04babcada191a70afc7392e64976b5) (br 44 (k 6 12 0x13d23a7093294d543aa7ad51f71513f579925d9732539c738b52eccb25ccf39e86cb8cf39c679775313e4e1154b8feb511294a2a9fabccb708971fc8733e1695) (br 39 (k 5 12 0x67a6c7088e3fa16bf274cb24a8aaac4daec6aa2aad39c56846a5c9323d6a739724d9966797695) (k 8 19 0x1ceaf33cab2fc25e8dabccb4ab845d99f2719f0b0b5a23074555e3f8ad28d9e7389b28c2f8e1264d58392544a2aaf15e7f3fc254d5455255799256946cf0af1fe16bf15e5199655b9d0220e98abcff39ccf2fc454894c55e7f9ce49d0b6797f67db8e711a73db47f0fee1176359967dc9c67acf0bd1883a6220e44a56ceaf3fc7f15a51b3cbf39f1e3b0954b8a1d1d774deb655d27a69ce49ce78aa0e678649574d0d515224e7136cf18828d2ae149c6797f0b13826e0e2f89944abcff39c26d5e51b3cbf1d8af2ec7b3fc8f2fce71465fb3c8b5310b50c9b32cbb4b94725d075799e196e11fd1e4748523aa699e4ca83553547dc5470a8ea1a6f25409ce474c924a8a8cb4ab844ac2c4e19e73a6c928af32d2ae10815799e5fc2c6220e51c7dc1d02af28e9bb3cbf39c764552519e47a5467d1d3715e519770739c8b3f))))))))))
(br 94
(br 115 (k 4 7 0x292aedc4612a69fd0454965a49129fcc4a1) (k 8 20 0x645b1525391f6aea678115d379322b2bcaab5d46df62e6fb2651ba484cabc8f2fd03711f699b8446eb2aeb42b5a47410acad24f693713b8892b8a4d1cce1093f189472095327347288c259579225c21815167f470cf4e549a3d4e822868593f713842067f419b847a9b5d33c67d25413864f25133504fb3b8b944e0e9ba9229a9d5949789d594bf33e8f3f13a3099e9fcdd275264b31149a09c22bcbb526623864e9b927505338ecb45791e5f93133d0715e52a0e7f97e67e8cc6af29e8eb993b93148d2d495374f893a6f2550485a6efb5992528e4faae27e0e514cb93d771e20eabcf475c295d2bb3d27b2d28e2bcff93c96f620e9bcf44968e11b2550c9993aae9d2bb79b894531aa6af251d419ed76ce14792a3a9ba4eb311d27cee93a949393e9bc1ea711))
(br 89
(br 159 (k 6 15 0x14109bd0d0b644c55c5418ea3698a470920ea090b3156b291f71515ea48549aa8f2ecbf2bc37a38ce153474ba6f25) (br 174 (k 6 10 0xc68a1bcacb1d24a5aca494a7b112ca5963a929274f6229496a8d0724c50962a7a9496aa525224f11205314be4ac922250d379396a978b5506520afa392ebba4f112ca51d2788dc64b53) (br 179 (k 6 10 0x57aea8dd245d6925263a9ca22a2d04a1a4e4e53749d3146d3da4c2449e3a2bd5397a364762a88bec122a0d24a194a12b5) (br 184 (k 6 15 0x8d2964a299f65a92784b0294a82af28449d6392b0ebc9f684c455723651ca1dd45dabca3d8d1b9288d4753124b11455f6153254c529a0850ca5414e493a83255a88d1053120555504b2d361349) (br 189 (k 6 13 0x4b5274a48892d2be832511d596824f6228a8a1b4e56e468da1c2351e5797f4725c6494b279291d49d394c52d4549ea3a8dc45f648d1b2caacc94a0ab32d24ebbc761222a911c5412856b49) (br 194 (k 4 7 0x1274bd2523abca824564a5b4c58496b49) (k 8 20 0x49cfb50493c2525141929f63166e4260e951093ee224890949502592ae256226d24a29622a92be938aac768212f51d8a8750ca3952671dd5f25c62abf771772792888b156d20f5f26296a2b277d84765b4349d6d848a6a7296a2a911c484d04a15ad245aa12839f625ab2c45395064a49d411474458aa18c51fc9b2a4ce3b877af92ebba4f2522aafada93becb0a8220942b52da62af2b2c2693ad222176c557d0b49d0220f6d57d2742d2a4bd524a4fb4550925e7f1534bd774396d65e8e4bcee46e6ec524a8aa22a920e4bd7c7da465dc9e93a315f49e924c4c9445f649c96d25318489ba4e4f95664c44317124ba8693d264a2856b990beab32d596929ea6214a94c4451a8eaf92ebba4f499292f25e4b4ba4b722b2d25f61492552228ca5251c5092856b8f)))))))
(br 74 (k 7 14 0x1452f262c9539424529331539d2d1453eab26a84ba6f410ce83a663a4765a4dc2350250a832d44d1b48e1219c7725cb58a8ab2eca50e1a693a9769d8714b379288d42dce0614693252c942bccb92c252d39d533f) (br 84 (k 8 18 0x24f25445454b51539c2947b2364aaaa8a96a2a739dc4449918cf6445154b51a979cf8f21225e4a2d52d8a9ce9f14196923a69411aab294a2257970a9b472827fa46b294a70a9a9728337928859f677125a6a6285a5d078a94d73cfc2827761c57d1d1f09a52acabc98b499294725d075265a5250b8a862c9499c562273dec273655e4c592925889655e68a73899c45238a851d969b89cd1d5f25065d1d2f4de4b3112548e9b0939e7f71133524fb8aa82594e73ed4153622534e784d9c4bd4d47cacd264a3865a7394d39d27684391ced0986235d25ab8a7292925849ce2ca4471ad8b4acca8b254e499a8693a73154252d39e9353) (k 7 15 0x2baa497eac8bf5668a6a90b314b55767b292124b8316af093bb0e16a62ca66e83cb41160ea693a85a6e6046adc46acc4a13853259d4918a509c33725e822944dd4ab29ab816457131541386131d292526d69196b61d6a2ae9199c94aa6b193aa6c1e9f1516b40b42529fe28270d349d4b8a53fc97dbb4e5aca5c38a1b2cb1c7d2d9bc94a69aae7)))))))))
(br 87
(br 98
(br 94 (k 7 14 0x52ad71d089a38894c64f25464e70a3d1470c9e4a5acff126b5ce63a54e22851339895319e529025c9fe771163c9f72792858d14d58c893c9505889cea90e154d5d0b392cfe8e2a77b62cbb3ee4e475194460f2d23a82a4a1c34755c37c9d07a986f3ec7dc9d57b893353c8cd74fbb39411bcfb28f259f9ce9d) (br 159 (k 7 15 0x6f0dc6741ce724aa79f6839cea51093ec84d9ca59f65dc1c84d5ca096ae7be90925b075dd5739ed61f55741ce75284ea12774b5577fa7c7d8911069d4b47dc1c41d5ce74fa041bcb697296dac4890a55a04a54f89f738ae3ba2c1f65aa1367213572d64094b074fa54a8a92aea7284a9aa2905968a58a8811565999f47051204eea5929cea9) (br 89 (k 8 20 0x12d4e4938de309165dd5749df647612a0882a829327d6b490ce438fb83a54295aa73aa46a9ce529025491d41496a048d22aa50de9f39e9224ce74156bad2ae838bb3ee4e56c73aed0ba38b558d4197a37a3046ddd279294f39d1653d5746d277d8911c5114c6125ae6449c87929167d9ce24ce74156b8f216a5a8239d414588aa055111a91295117d905356125ae1492a5a94a3a33e4e4a51d10e8d27254a9437a7e927396b7b24e9888751c46c9e4aa088741d5749df64654149d318496b7123610a4ec7493c5519445f6a091949d318496b670d5408d54690949428a0e715454a55d3e7388ea048d27c489028a9524c612a539e935d) (k 4 7 0x534e70ad98c15110f2cf20b1512522e9aa5))))
(br 101
(k 8 16 0x5cb3c974551a1b51542c14a523a94a5a25e4a12e6f1762a4954a02c68ea53b8ce174995348113aa54bc9484cb455d4ab5ab24ba1633c55533f2d49392e8ea5a132a9152a58a87f14258c9c4c62a8d14a98a2b196a8ab88933e8e525134baa4a12e4a582882a2a8d1bc99112b124e1b92ea55ab6c13245c55255c9115493f4bc4ca124fe835719c475021c246d9d1f379b6970a125d020c625a349754916a71313bace9f88d29caea64ab549b74708d1b697a69474f6628ac9daa24edb22a99254ab5ac844e96a29b471524299c415627729cda04cb84a190a7296965134992149184b549d1096a8fa4a91aa92d52e59c92cfd872cf094cd43132516665ad1c3ba135724a94a3a970ee31916a75284092a4c91aa92945090646ac59e14abe9b6e12a470d6470933292d44cd2529d4a5ad162b0d)
(br 106
(br 109 (k 7 14 0x25c87274a91fc28238c652e952b41b45f1dd1e4aaf42552eb10773c92e3787924e6f2357ab32844b8a9c9c468e34711a97598fa56ad44ce6284a9e213254f51f2b624515b6cc54f468870e3573f88a9348ea2a7128e5f16356545a390f258cafc988599bc792864e21327af9314551a2cd52b9) (br 134 (k 7 12 0x494a71671b2ac4ba0e3fc96ada3655ad4a939c39d665492d2d60ebd2128e9ce15a5096654d6cb62589ca6656c251d8db3c0e30914e4a8e34f39c55a18e7455515b4fe1565893252c24e7476322648f29cbd12e53ab5c222a529c2792ace729d52bb) (br 144 (br 90 (k 5 9 0x24e2b92e6f12e933fc83af4a38a3d2d7b42e4e849feb32268d9569f) (k 8 19 0x28a73a323fa4e54a540c69724451255027391654a9c22cde4bab44f48183a6211a6f1c281116938a83e91a569027f8de8b4b811d0e6f234ff08d8a872384c281368469bcff12e813b8e10e5295e48d4a86d10545234bca824ca4ae14f93f4951347d3141d15549ceb911d5055749d51a588ea2ef6ad91d55e168d9ce12e810623288eb2a649f0814e972568fe6f17254b9d76b328e7392511b4d3695d2a2b2dac4caa525274535474bce7a893a6d9891d49c7fa3a939bc7faca4fa34e7598e169470e0485464a92ed2783af44c4ff5e4e7516964bd293ff164fd434a6d6232a1a4e54d2d6328e94dac96213191fd3f50d51ad81bd2c939bc5990709494509068b2d94558d134bd314a51d8d8bd1bc8128aaba136b85b3c2652598a7e1c2974fc4ea7b3123b15409095fc5ea8b253fd66bf)) (k 8 20 0x33c494b92d8574b0de458ecb52fc11b4b5a97e4b23a96a5e94aaaa7a7a2a59d5452d5064a73aec23b434bd76a7d6c8ea5293c2c4953922c9f4b59e5056683927988a741d278e9ce5dd2755ce7216cf10539ea252e82b341ea639d1913a58b3d072a2b31ce9ecc73224a82a33513844754e93aae839cf31c78ae9027096298a7467a0ea921482a0eb5c288e9cecf2725aaa2b341d31bd810566496629d41c9ca628ca1467a0ea92d6e219f1939d1d4c6cebd08b5c87091ab9559093857623c8b12ebdab645d0c8da343ba86839fca79cf0b5987f2350b3852a2b4a11665695673aec929ceb9549514f5314e483c752d1027fa8f2539d7b3f))))
(br 95 (k 8 20 0x90af4b9454b516d2ccab18e8e478ce2f4b9295153b90e1feb52c52e25d15d987721c97d28b355c672ac8a94a77296aba4c2cd6a58a5f2e19cab10a529728a9dca3a2a9321c58a5f128d20a5a890cc50953d1b7b0ee5094a439fc10b4725e4a5ca9210e4bc954a5694755c7f5e8b325e5a4bd312e62aa9054a732513f92a730912f155297223c932957a5684bc95155ab8425d6a96a2a8e84c96b4759d7a5b61b19) (br 112 (k 5 10 0xa523cad1674796755e7e5692a24f254751252af4163255e95a8aae44a94ab5) (br 93 (k 5 11 0x4c942529622647d22cad254a55ec9c939fc1e46f5ea2b191272049f15a8715cf255942a9) (br 103 (br 94 (k 8 17 0x10b49d19434e712742d063c83f96b85c15271631d147418df254368a8527ea9aba9c9112c50a1fd193c83cb6e4f2d24e85939226f2b28a71b442bed419e8855765a185392161a29d470c327124939b64a26c8b73c8420ccec2ab20c33314c993eece2324dd9cb3ce42e4654313aae184531366f272a5ccc9909e8e1bc6e26d1b3ed0b216389e48d5389b16cfb8389b42dce26c4b42cdb93a74194ad1f44eae51329e0a90a32a6a1a929251727fc150d469f6a9) (k 8 18 0x495316d88d2567e1b453a3446a56930520a4a93246d1b0d1455452794a124862224e85ca595625652354d4462a46d0b24eb327d3f24edb8e88593e9facea9aa454b6cb38282b88d20d4e4ba6c84a3b1b36e1a212b3435cead1b68681deca449022d8caa3a4e4bc947d2544a8fb1543552a511a27e9092a6dc753a11adb2a55a13aa911a4e92ab311554abedb8289527dceb9025d36236369d2161a2752d11b0d548a51368cc35b6b1)) (k 7 13 0x4e4b52a4214a9468613c8712256a514ff24a8c96799cc4ce464a91386f47136434cf57151112a94668e20b3121a89ab95c0f539368be4e461599214482264a309f637acd0a2754a7715a29e5ad8c51e4a8ed2d5359947204ad4484eb4258aa3254f6622a7254754b27))))))))
(br 93
(br 101 (k 8 20 0x6d13e13637a7cbf3ba8e28211aee48e9e9f739431fd2f3f02ba9d7755c53cdd16379ce478e73b93739c9d4f8a91ce9d2d71e23aa723c9f23ae7bd8a5535310f349b891db38e79faf44ea3a1029d264951fe8992a9f13e4aae4a96a844e5aa726c9fa4698a4e899e44949553b24a15e893b2529354a911e93af56a1bc98a7ebd1369f73c845f89b27cbf55cee24a99a528ea944765e7fa267b14b7fa27234554e44cff2fe8e14a8eb549d324b55dd1326d2e286cfc8d154e5214651d73c34246bda632713d1e23cde1bcee1c26a93323112bd96753d7b3da3a8489f5b0f24ecc54e0ee2b9e48289b5e9bca14f82fa2693a7495414b526d2ed1) (br 109 (k 8 19 0x70a7c1ecae5988b0ac89a6257069384a5898bea791d3f3708f470be3982f956c54653e7711353c739b9bc2397e2269f3b9fc6cd7b1fd569b89d3c85295256b8470ae51d25a27623095fa1c056458e13148e4c4ae9f9b89693ac5464e1378aba38528da59aae852621bd672d0b392a329bb4eabc450e0a5a7aae875dc5f3fbfc2f8a1368f6142ff4251323909474e113e731c28c8ff133b85b0b63dd1d675dc4c8d55495a470b35de9eb5ace4452dadecd0e8f0a15498a47e3244d094751e464c527cee44d090a11a4a51de26284e69f3f85597b3c992c51fc8aa12a94650f0722614a989c513a8896a6289ab50d49515142a511362e5a8aad5c225ad52d4a51dca14463297079918456a691a8e9bcb496a2b57285114b95313762ea69712e989bd4b1fdff27) (br 104 (br 75 (k 6 13 0x2ac274ca196aa36850a74ea3e84eac49f4ac75250851d5c24da127fa3a3849b50ca756c344249b49e5a86ad4485294250d42883c9d1d8f8408de64a1d2796b548990ea193705) (k 8 17 0x5712dc2cf9373f2cc1c2c99face245664ecc4388711b5361a4e64a9dc4e90aa48be474e2d39532ceeeb392a87051c8e378ee9b21c915992a918a5a672598c9c8ea62356121aa58bec49daa7921289aacc943c1c17c7326e7e91a625989b1cf0e06f771ccb9a969faee40ad3130474f2ce6e2471326ce1ab92326f312b84ea431d24640c4ca4a23098386a92aab3ec6a9e50e9f0372ce6e2ce4e4fc7b11d49444a12a644567274791127a92a0a85284989429195d3e24b312cd2320b5715a8ed248920b1143bfcb386917c874f887319374352128670af4852851125a42a225e94369136548d570e4c50a222f4a1b4e15120de4e97a5a9929b50c6a96a92b84a91ab279189093abd2b43b8d243a1248a5ad54144ea1248a32ab1aac99881fd7aa4a22355054750934bfc9121d6644d274750d24e64a1c6ac260ea7)) (br 98 (k 7 18 0x4546d2944de5aab8ee939313fcbf17ea50692150e47a649baae3796a9fa49412d5ce2131155c45a128ea9b4939ee210923ca950d0e5f94a4f8ef4955ce7b383bd25574b4a4b9ebab308ea153e13796a7cae47a8e27e0e125505095f9097d956cf8de9f23c9b3b883a7c7745853c9b1ccde9194a9f7392a19f26d3e6491e7739d0759cfc2a72715c7747a0e09d9b9bd3e2a5cebd) (br 106 (k 8 15 0x55d0923a465512a5ff2d24ae70a890270a9dfe4f8fa3fc9295ae11f505ae8a973af447ce72f6a20e73988e3fa7c4b2cd4fa189b8b93b92e73a7dc20ee2ba0e8f13eff39d533f2ba9e95d0709529d22d1baead677ab8d9c25450a9a3a8270e2c91cc454e8e97a7e91bfc399c31d12a8cc4e5a49d134c63e1531308e8829d2a4b55395a4fb844793e2d49d22d4eff5e9471675347493c8dcf210e144c90a7b65428e153c9fbfd139687744d1d8f853b851341d1d5e843cb5394f5cf0d) (k 7 16 0x12f4f64e98c552d1fe5caa6265370520a4289b96ad44b64e1bc51d25368cb9c7f89b73cfc9382cd0a9696a4ec95114151e8392d2ba4e902a0a63254450520a369055adc5671275a8da88d254e2d5311b51973af450d3a5f885254b35a829e4ae149c92c4c92bfc98cf57b210bd7f84cc9953a749093abd7092d454e146d19738a7386270d))))))
(br 90 (br 115 (k 6 13 0x22d3f2543088d43522b0a82b3162235164b5054e5522a47f9f93f4552d4e52386a42cb15282a42b92a2598a0c950527f2165af4e127c59996c5) (br 95 (k 7 14 0x10d2cd265255724ca14b51925a50aa5b7090f64b5097d849a5a5ea348697a96c6450aa5b6ff1b654a16b927e4fd234657a25c9095234a9b6509346a9a34d251f0b186ea9d6d2e0e650a5e7e91cb4bd455b6e104caa61212633b6dfe5c84990544a4652bfc7f5eb2c36cb32a5178491548dc2c5) (br 79 (k 7 17 0x12547c26e52a2a7290a3286a4b1324a8694296c2459aae55bfc2aca38992d28cb37f89384b5496a0e4b4932851f2adaae121254c8d2ae83c249126c4bb865a8693747e4a25e92aae50a5aff0ad2860e1b8cf1325b096ab6c6d9465088d50ce12cd26b906dd5d49369133862a918db1ff3f9b9133850954cd1838ff2ae2e1264dbfcb959b1429d07898b37f8ff6a9254b5c2bd) (br 83 (k 8 17 0xa114d4f49149943210914990a8b942a92123e922529427fc34484713fcd252acc82a8a9e95aab95d514ad21293cf692226732449b49c485179192ee196909244a538542d1073919237fa4e44d4548d0d4154a3fd274b5668388948d07166ad9f6ff6a8931aaa2a9292c8ca508b90c1dc2bd2423692154a2e414a950ae470a4e8d9172cc3852796b44899ff0d34890a546d17252acd0d49891a0f13166ff24e089516044218882224e21063286a9452a4683b857ac923294a5a57c4f64286a2e6d7f92143626488b15cd058487faf4be3451720abd08d8697a68a2d4a535054488ba952e2678f1a25ea1a90a2c89a9e84a4f6745e462fe9ea8252a0b091231cc7f3197b26e738bbfeb62a437a5f132962acb) (br 75 (k 8 16 0xe14aa8c1c293c7e4a868b1a2684aac4d9683da946f42942d108b12d4d916ff64acc4f4ada4ae6aba1a2c482afaa0a344695691b8527968b350889a4e7091349cff968ff599a41fe8997d3741e5a2967a294e18a91382a149364b6c529c247ca1688a147ca55488b2a4e15587f9a49349c7fa14a159b544554924ca159ae4688e2859523449511a9b1164e9a2a593899295ab1a464932349849b9214b5159fa3496c9e26354994b5254153d26e68a4a9ea5b2784882aa493a131725572cb) (k 8 16 0x96c5c6749c26d7a5088baba6eb31aa9324e294b36a885648b362a8c629a21387b33aac9b94326d2393b2c324da345128a8bd52822d234b5a290c9c5715b49d235cdfe22a9ca3292c9d4a2949984c5c2353d19dfe89a4f47658a3a2e52b2ce121ad53152624e49d4f4262e45e8ecb38445d96318cb45b24c54d86598a68a13175589391a558ce62a14d50c94d94a9309b1564e6a92752af5668f156499362949b2556707)))))) (k 8 17 0x42c14a11b65260acb384659268893144c899433f5741cca52e4b15751b4954e0acf105235624e888a34aec149d59b44679b636d7e65cb442852aad9659865a948d3857e12d46ac4b368c3424696937599a2a9a27054359ead0b64282952e4faaca7658a732d9e5688724d665749321436b2d72d51065f8d5416ba4449fc153a445253e8853555a5f443a2f651963b893a3a6f0519e829d445d0e39b544c4b32fe2ea9c465ac514d275052357229489589665095ae7))))))))
  · exact (br 100
(br 102
(br 134
(br 147 (k 6 12 0x5dd252951d3150c4ea3f392a74512944d56458ab4992e6d9315f87b59d7c4c6f654949474c6cc522183494c4334766618cad9c53ba2d2c489614e4fe4c68b2d) (k 8 18 0x6354eada9241aacc72fcb3103989318d8b19ca768f861d94610b250ac65a948c12be4baccbf3f89530499274b1293291c8599343b17c4ecfea756c8f4318e5f895286865507b5992e414489344c8e4295667518453966479164bac686710be3d98259a0e4e5292734120eada632d2634b17ea5e5c59d7c3dd0e662c72f45d1f29682cc529c68558f65998733bd96b52c0dc4313c9d559163dcced2305072ccafa8294a73331295d52d634e575167576c59f26294e357b296ad8f7692492f46d1347d3b2ca58cc458cb529489572774926697abe9dcc51747d2925255ce44a6c32d3faa4a2a5a52d53525455dd31262a2e84ea268a525c55c1d3a262a11c47d2a4752648392e9dc69392671d13a6094b314b6f24c65319))
(br 140
(br 148 (k 5 13 0x2627d644351949552493a8ac9a635d2625cd31a2dd57d263050fa26cd52d) (br 78 (k 6 12 0x14e50b7c8f11e5e8bd23cbb24d42bb92a7b095aea0aa293223ca92f4be3dc8ca29523fa1e971564797a5398e5dc1ca5) (br 58 (k 6 17 0x1474e45ed14a2c142cc9929ce21c49a2e7451bd2a2cccbb5022649608e228cd5754c561514fa2ac99208a94146a4d5492c89a414cb8d) (br 38 (k 6 12 0x14148c82cc49260a84852449aaa458e66bd98e5046094b338e9335ecc7b6907969072676d82d4430542549224cc854e49549c99c748fa6f054b543a8ed430666bd98e8e899db60a41e5a61) (k 8 19 0x44c388d2468621e8a72adb4548a41c52d516da350e39d15d99aae93a5a898b330561a29f4514fa591662fa0e515826514e5293349d2356e8a1678541e5a152a525c266514ac7527aea0a2512e272a5a875d4153559a0e272a1989226097b4cc6097727156539665e8df450a72652a29ccb1d1331c465b6a8b0512e83cb6a22eb314b53550493a3a96a0aa2d47922a25ec750517a37a5b45d08e4a5a8ea4a822346fa2893a5a82b32be88fdcc211be8b6d2da1d0a42868a96a3a3518283b0a1ae741a96482a8a7d0deaea3a29e0a65a88a2a5a8eabb85104a8a82a2a6a7d28a65e482947bb6a851f10a8f0e2b350d9d152155421d0a515542350a44106a5923aae8712468a65da9072daa5141b9876b307d9ab06f261)))))
(br 74 (k 6 11 0x96a82ae8aa548948ede41f65aaea3aa09349d0c130d4e5f8a15d89929cbf1fd3e4e86711743093458c161c7d07599564a48fa276513a94d3461c555349) (br 164 (k 7 16 0x30cbf09ad09133aa2aa92143ca345392e5991e9c952b12ec4d4a9559265998e5f8a94f88a93a58cc44d52753aba99a9f0717e4b9671f3186f1665f98f3309721c8614b2a55922a713141d564b97e4fb7c9a116a7ac6b3152305699acdc97a3e91a6e99a6b072ee9dac743b58c725cbf262ab478379c445a9ea089b350d25b47739a34a2c9d761529f182932ad2389a8529) (br 62 (k 7 13 0x9729e4bc6727e3eb323e2f33b49d1396c1c5997e609764f896a9727558751dcb2a6a228ea4d0e453d43b2aea82abb295484fa450a0c689976396345066a24e54aaccbd7d132ed05b2935420b612a1f351232717e2f91e7f11ea94ecc469) (br 50 (k 6 11 0x122a730c792144691eb114e478f65f98658aa41825893aa71c4c64749a50c8dd68a92347147a26a1) (br 182 (k 7 17 0xdba1d6d4f24f7744d1f5a49a9b48fa5c488da33a9e42a3eb30b142952468aa14e6fc54da2ecb3166a90550f4f224952b104535ad2d043ad745090e4b976555895d58505c6da458a9b3914a46a72d08446f87a47ab681de437cc3c4af2a0d94589423a8e42a62e6fc54e21be4930485274912a48ba661524891565619be167691e485284a94e6ba63565a09c49b31) (k 8 16 0xa2a3ab1454294b330b1a215624ea62a123a9686fa2e8a9151aaba7198e745a66ac6aea82a5a4b73a0a193e76637913718d1fa892f4b55b64537a195201d469c513115388eaa9152590d48a8ea2c5151d72230d335066f4398e1424eb12a4915391e2458e5d8a7091b8a0ac3598736be9bad33541493a3f5d2a2aec744cd652c60eadad32d5048b9be25c47aecb34e4a93893a50ca948935454db311659aa821c4b1454589b49d98e44576a28e849286939c4a92749198e75422bb514b51d1425484e6ba7117d37a1cc70a4d))))))))
(br 97
(br 140
(br 142 (k 6 11 0x294bb1664e90f5396e870338f687599765396f950de8793e56d232cd3197862a4685244ce6592318dbe244a560aac66c6724e466094e31b45c2ab699) (k 8 16 0x15d434aea1aa290d2352d5292f8525e8ba669ca6e4dd3345e8b5b0a1a53554d545be87d604a5516ba4cd4586b04b2ad62ad174e91b232b65551ace94b868ad9f581ae93a695175c59d55d4a59456eba7d634294a794a2ec1a345b94e52a746f97e8ba3f0da2ddc868ab60b0a4e886cbd3345eb64dd354cd391b22d0f55d2b69d4368a96db45d87e338b35396e295231825396e52dfcbfe3cfe0ab5994a919832f278de29659ddc55a2f5b22e55c8d7e5dc89152c16f8db2ee3f27316ba844cd499c156528abab0ab28cbaaa34a0aca224cb29eaa829342aaab2a4a74e9744d5174e9f71a13a468ba8311b9797e87a666da9c20cdb979be5fd6c469124eb2eba0bb294fa329a29d1b24d5654e934b8a2e8db6846d229c9b250d8f2f37cbf86855afd0f37e5b310a5429325f498cb42950a9d5f84eafcbe37982122a927dbf13))
(br 134
(br 98 (k 6 14 0x2662c4ab368bf4d13b8da2e9725eb323654a67310b72ecb12a4ab9891f4b91259d2c9c9334e6837d2625d854957312cd4d2df5ba5dcc2a672898a99998346e622cca92665e55da454956b49672d) (br 147 (k 7 14 0x514a913a94912224ce56d315349a56e3a5118253e62ade8ca6a5e989663725f3b0a93f8b12aca960860ca4abc99775ed454e593528d8a457b365814e521a691f2fd6637d3b4bd6fadd5460966ada9a1125999eaa30497224b3198c125cb3cfa3b7d1315151d2895bd186e9d8a556cb3aadcc4bc7f37eb61fcbf37e632d) (br 91 (k 7 14 0x52d4ec12b6a5a5ca5acc2ed5b589b24e973d989527712bdd145165e8bdb45256d45d214ce9aad87d255833b059a9c8da7cdf4898e5d92e29d821f4d5235522674f4bcbf58848a9cbf4ecc4505313055b9da5f1d) (br 84 (k 6 9 0x4cd3153d3b1414c6662c67296db450e962636d99a37970b330666634fe6ce241ed7e3f93346dbf7b) (br 85 (k 0 0 0x0) (k 7 20 0x14f2fc162c132c2d9d90e8b9324ccc60de7b304cb266864c5334852d23699a2e4cd0f4a4b7664bd1345d3323699a9743cba342949929c18c874a4f6b12cd1a472664ed3345c9da2f6d46e245f9764c93e5526299a5a0dea724c9f2ccd922c37a448ba5e8611647cd94bd0f12710a725e864c93a20c974f8a1ab72f47d1b599fc274de5997e6f8ff7b))))))
(br 152
(br 98 (k 7 14 0x1cc9121446d3b0ed0a4b91d234bf1f49f48853eb64d1ac3184d19eda8e97d4932d3ab70496f90a2153e274835b92ebb10a46cb74baccb4a72a2a1e226a4d343da3497c752d48ac4288be5990e4b8458f6690f6654e87a07f1a5164e92f4d0ff55454ba5b4fa12e4888bad5954d2c65aa907f53eae3d91d9783f4bd154747b2e834a5a852c4ce4dd4987996ab) (br 68 (k 7 14 0x1c44e9767b32cc10f66598210a9f2fd4f47c53e970f31887db44d1f48d5751d1c94f2fd2f5550f4148e4dd554150f3f88d2955d5349dc74e33521ea78a72949f3f8529769d5355d9a92d1c8d53048e4b46d388db4cd4d4ed2f45d2946d0c11aa686587dc852e9a3e93a9123ed94cc9a2fcb12ccce5748d454c68d9ae91b55b994f29f5363cdb9b8df0fc8d1fd8f5bd2f918bf37e5b27) (k 8 19 0x428a732e8654e142cd1a6a90a1be6d588b10f4852a5b36d08b966b2a44ab214a91cb1a0febda6648c9d1d0933503fb2c5f36aea99a3ab72a53a294b329cb6a873b1528725a54a2652c5db220d3319653d76527d0da16e54a74529b32d3e8b7534ab8e8d4528ba5b51a0fe29ccb5ba74c123aa5234fa41122469765b88d4f8911e4b12354e29d522a44fa945d2828d598a51fca965887414549765b94e29c914f8a231966439578d099a9d6e9a9339390654a749d90e8bb64a1ca4fa4d11a5290a548a514a2114a411441445f4e94a305535d14a599528d474fa591226c906538855885d415355b5521529d2cc5396654b65293e9949393343d521acfe50c7f2a4f6274a72a5aa234a92959618d26b421ca528aaa4a72c56ed1)))
(br 104 (k 8 14 0x13b49c49d3726f2f3f89bcbd3b1fd0ca19bc62a5e3169398a6fa1dbc5994b13b45132c5a5f3ba1885514672deaa9f26aa0aba948589674348e8abbc3c16c4725cfe314de4b533878c50c71fd168dace6f4f02d156da2868d34848edb430742d5749da2d241746d348972cd233e93552852a54cb5269e294b12cc6a99789166a6adc9ba9335a28a5454b393c7c54ace2a58a49cc5378a925ca529d3e152c549cb4cd63f13) (br 98 (br 137 (k 6 10 0x13e4a89f918f64b89f1ed32bb0f6378da4186f1c436a14458c6439ed2e2246f2fc8322c7b48ac412e854f8459ed7eab13a3ea5aa9) (k 8 17 0x26ebbac74d1f52d166589565dc7448e6e0dcbb93ac621c3948cbb8ede45e517c08c6b59761768924f4d1766455654c54978ce4c8f6b311d4853942963239bdb4116d6c0b2f6728a8e88ea362fafb37a694512f438731d49d66bbd845fa5e28a9ddac5fa5e4753b4f9be4d18c37d3e97aee6f5b0bf1bd2f45e4eb195b5b52f9d9960f697cec558ba9dd8d45162df32e6f550995597e37d62549835c4ab25eb5dcc99598a6ad237a5d152245b932b3a1d3c4cd0f1b48d024b1486da1b49d4896d2a897acc9d2c4878c6ab2ee3a23ab6da523a28d4a5f3b3536317e87e54b5962319776d2fab6d1687490f6278de4b84bae6a5a2a91d4c1452e3ee3c4ed4b46d2e3da476745c995b82668a8eaed3e2968da5c9f5f9232425368a8ea1e970da8e8f691912915885d2747d5488b17e549ec4f93254b6ca6c6d671f)) (br 164 (br 56 (k 5 11 0x93599b48fa271d57458d35290b129cb310491368ba4d63aae91d1a51a89) (k 8 20 0x2755d2346a8ab2a922ae97d1469a8e8b3429754edb45b51a8ee14514914e8da24eb10621c8ba8d2649f1fc4e91a8eadca98f8a92acd62a56d5748d475669512a348488694ae553a4689d0da95236da48d5ba291f8e8741a51a45434a352ac682dcda95a6945534ba255858e8a41b4d52da952751d9389d9a9154a49d4756e548d493a6a3fa3a1b4aa5751d2e8599336d4751a47cb30694e8ba46d0d2a411271fcb7123430fe412269a2c294a54aa4687f1542c469cc85a8ad3491a2a9d23446a26da26b4d2371a5b6ba26a5bc7d138e9344a8b32758d2875da292716f1f44e3a5924ea888eadc8d49ca98f893d348d5f44edb55d5168689834a3b2723a34cd48e8d27f23a552351265)) (k 6 11 0xb6adcaed44419b6a933ea5aa32712d4a54d4686fd4d8f36d239392d5456d54cdc96890a2f6d234b7a9f2d13e978893f91bcd368539fc6f27db622a429fcb72a717432da37c592351f9395313)))))))
(br 82
(br 104 (k 7 15 0xf687916a70e212a9321e7698a262869a8ba4cced1953c9aa3246a973144d4ec714344ce220c8f46a8ccb2764788f2da9b87f418d64aced4f2da3dc4d461ed3b18c9365a4ea90e647932459460fe4fd6c51d3e91a5f3729e62a788729e4eb3) (br 140 (k 8 19 0x24d23137c2a46ada1c86a5a1163ea8b5d4352d43cc4a9a468b8879897c8ba4651cab45d234c50f9518548d5b43853903379168798e044fa2e558bd919174ce6248c8bcc7039f30aada4613e97c5d3398e2c56ca732caa8fa4ed16ba45d1f25e8bcc61a5547d5eddc8b9172ad4b99a7296a3e9b89d91965684549229d5e4d913a6cb0248a26636d137c294745eeead8a99575d103aed05332b71798d8c378bf29d262de5f8bf99d4c6950547558d950459cce5e0feab25cbb2fe4617ecb22cab2ee2f2714747d0317f27498aed2d5b1515eabf6b17b3397897accc125cbb2fe461175f0e242946bd4f897885696676311e5f8fe97c9c9791e878fe8755c7427c47aad4e918ab48d5f4c8ab9992d0deafd4c9f5de2f13) (br 134 (k 8 19 0x26625636ada3f454c460ab73b22e978d532ca39d89d93e8bafc4b98e51b0451ac4b3af93b44cafcc7825a44bede9d93e83d7f664c49994e8bcec52d4d9da5f1dd289994e3ecec9f4bd17cb93315f5c68a16a3b2f266538fb3bc4a341ec1cd8e51ac4b4aecb326697a7789469c40fb3b45d1a55dec1c47f97a3645e669695351d172972f98853a8299cc51751ec645d31a7836a0e4cabea72fc94a54cb56e77430fa308954c87f4cc2ac9f99a5e8db7c23c9a3ec5c8b988adcc69e1847d26626a90c12acb356e8a31aab152cb276bf2cebe6357b24533d282aebf455ec5f956914cf3651ca2af755c893b14e479665dcbcc6b72ab45f0e2fcb35558326291b994f4e54750c5ed775b64cb341e5a3728ea9f451569da5f331569ddee9727) (br 74 (k 6 12 0x3fa4f2d1347d57448c741b55f9d9231b2bdc9e0e1be3ea9b3b8f8468de3ea9aa0cee6e45d5d536c614e6fa347f2a48fa6f27a792d46d2349ca7a2f4347ca18fb5da282c4c796a354d2a62755) (br 170 (k 7 14 0x29aae8ba9691a364969fcfb5f07f2e922b6a9a2acbb4e91a6c89d594892bb29364fb270a722d174e8d94683698c609fc8d3ecd41147d4686c91a7d938aa590b2d5c229489f304fe6caa445849cec9f21dbe29e93cdc93a6b134c4a8af28a9626d1622d1173f8aa49d3146936da49c609fc399163fa34fa19647af2a719647d3c468fedf263179691f32d312f6c6c9c58d16ba304cb49c44d1493c4d7aa1) (k 8 17 0x277515053549ca2a8296a6a8ea4f3726a2457b4ce4f071419d93b96a9e45e4f4328a56d774dd699aa4f131beae91d45a2e1628d0754d4746f9626d5947505594e7f0a25388a634ea5a29cd946a26da4749aa74a91a8712e2a2ada449168d14e45d0c352a70a2a437aec2ae2e9988a892cc589761ed8e488970b665a44e2a71275597638b7c9a49c5523429c6f37c45269c4938e2350890a51a6f9178529aa92c8b33045d90a3c9833531aba88bd15832ceda6366a4ccd9aea5b2705d3048523d5646c8f5f88522d664f9fc26a52449b28d0b490ac0a72bb26a522ccea711765f9662ad1e65859935a11d529388754a582a93e89a8a73aa2ed0af237d278a9625a4913051b6d2da7d08d0f455b49829cd742451a48d3b53e8693cb4448892c51a5a4c19ac754331))))))
(br 137
(br 57 (k 7 13 0x2ecc72fc3193118c5ce36cd907b5cdd4752ca5ccebe9f09e5f8bf2a526638bf25cc731863314de1bca93150e534539bf312bf070df589223e8d64c97e974fcec96a66555319a933af95232d5b242bb9384ba84c1536a22349f5de33170a2a7c9945c8bc85764992e4dcada765d93adf1769dc5d7e264d14658f23) (br 62 (k 7 15 0xa91073893531a4e54891c9c5f93e631168d2ae48aa6aaa10ab54d4728a9aa6717ad88baacdf60a0e2731791c644d5569d93e1576d2a49d4d4afcb62e29cc12a5be2ae67311172349525c9953c8baa57624683a7d7a2669f2757e6584588b19ca931a2e8f0672a48b99a2e9f0f6bf55b14608c1549171ec93182ab93c344f93a1ed0748d335492e2a58a65926d1) (br 52 (k 6 11 0xbf32c115521eca962a8cc70a362952b10a9d5aacc118a63a4e1851722c4aa74688de3da8cb15d84ba8ca7a2e51aed5223c6f2464bc5c8b5598287) (br 47 (k 6 11 0x10d2251951c318b1498af171be7b48c8b94e9f08e9aa9d5d86fa8cb69228da5cbb588a35e847a8c9325d5218abb24454b448b45d3e4ec9f45d4e87) (br 42 (k 7 12 0x17e539572725a5eaa45ec64305428d0b12fd3e65b1428c979d8a325c9332e2e91868cc49518e5597a6b2844b42f1b5621c50ac54353e4348b344c537e9e132bb37ccb28ca1304a92f63e18a4a9326d1570725cde87) (br 37 (k 6 13 0x57c68a624c66aa898b3b146931311ad765e9831708f254992c5765e9824998f2308b6288eab07b30662a9232113194348e3891a1ed5228ca90f6bf32d8a91) (k 8 18 0x5b52d2750d13e518f655d6c5d9569718562ac286d342c576639572326a8cb04558a74f855a9d1e152d14ce3e4ed236fcc42851a4aa624ccdf8ca1a2ecb12ad8b1d1566f9965392d4756d2848b9341d254658c85ec64c62f4e20f70d2f552182a11c51a0a35e9629f23c9722ebf32d8a910bf498ae37a462a55629cab4745496223d573117655c1c55a5c8692a8cb045492e55c8d0e2d18a93b0a8c8bb31cab9198220f532c4d516853a7c8f27691b7c36c7e622553143519116c58e8a717e5393f1918c7121aa91965fb1522370c150a1a48e3222ea332d8a9388f2fc8bc65564ed2148d312472d0ec98a466092f1709543576d51464b9426593e639825edec989a255cd451a6a5397a71157271175d94e29d8255c641ec8ba7ca35d8a35888b55b150e41)))))))
(br 142
(br 62
(br 134 (k 6 12 0x599314e5074ed575f1767128aa9a62979569d89d1314898263296ae89d9c93498a72792726fe06be23699a3e9d26779a0adc2ae668f93997c64a3a9ea2a76516be1bd1f9ca4327) (k 8 16 0x12ab326a93cdc59899ad65dace6e4dc8fd9d79918b3274cb2acbf48cbbad8b31131fa7b1465dad5acbd2f690aeca09bec5b09ad5acbb16e5597659b16f2352488e2b0d05791565dd3cdfb6c1c27d664cc8b2452a60848acd3223d2e063388914aacd421b69125cc15393a1669325c9d29cafa7d7e0c65e9324396d8b1ac7b5b829ed75b4dc9520c4d23c4a9078b6ccaf97e20ca7478de979bf27326c2ab763558a8a5b7b2c2add1577191666094e0c124683811e4316963da37972eebe53d4748cc09775fca8b3314bf2ec9d25e6da9f061075392e29ccb4e90a468539969d50adc50b0446aed3516e5db1676214a5a1f352c6c5c641653ab73155731))
(br 57
(k 7 12 0x24c53a66c08c5b58f33b464509820e241d428cadc8f5396663232629449924e44862d9d496142513632bd0a7509494d5279b893cdd2a1bcdf06f22f0b3711749628b741c973049993245acca78c8bb20733196df0a12756e8ca9c8b988afa3453932379beb716e59b62c549c99c661a87)
(br 52
(k 7 13 0x37a666fced191be4598c60944a896e9892743d638caac9683faacc73046586655adcbb46462a0e86a336b3784bc7fb5acc631e4bb18a3faad161665bc6442a7281cc50d4b4d5998c518a44cc423d565bc645b91a629824fc35be87)
(br 47 (k 7 12 0xdf29c539666314462912bd18a99176478991bc5da2cdf29e3228cc12c4a74489da5eb752c2de777b49c97c6459a5e507035f8685b93a86a9d190e34137c659768b9889d2ec4e9626f22c16d76318a29916251b7d8a87) (br 42 (k 7 17 0x26ade6236461869125098b3b4644cd424f9164653153962631445092a3592786a6249e32ab0b76295622d42bd2644a8954663e18ca097a6096245c7c31cdc211349a91b6b4644b9136150853916a114e6fa26622ec8ca4eab09a265b2b7868a332cb10de6fa664cadc4a912ab2ed8a87) (br 37 (k 7 13 0x3899641ab6a48b32fd239bb148d8d69524e49e366c8d70d18b48ee64bd374b5416c8ab35c64316762ccc6289568ccc48fa6e14f0748cc11324589353ace3210f8388559c66c247d370894c93a379165594f194a8839823d966c4adcb78a249d7d2728aa098519e6719868589565bccc3049e8a976a716e9aa3242b7c8b9889d13a51ccc6596e589466f0ce9914665906df22d8a87) (br 32 (k 7 14 0x43438a1a27662b716fb185bb7d33264db9da9ec52929893b5fa5a8d1426295f86c9cb19415264e96c649a98a464711fc37a5e45932999bec518a86a628cadc49e1a2849925632284990ba269229562ec4ce2f49b906388c74a9bc4b93e51956df2644a9428b26e4be3246662a7b784ce6ec52b64b9be83c648c98b319685bcc493c35aa87) (br 27 (k 7 12 0x93a3f494dcb99b2285239b8df83b144bd8a5b95f93c3410a7127453994a12ad6e22d8b31131bb9733654793c641326fc7c4e96290a869223f494a9274d66e37c5bc8d772664c91653acc368ba48942428b74ab06321fc712dc5090b19988b31325092a41d3ab714b97a671920e60a9b278684d254911165999db11be1676b2ed163b156510de299be4c9176f23298cb58a87) (br 22 (k 7 16 0x314b712d5b91aa898b4f0ca4a9428698b27149509418685b9c4a19886336d8b3b12e2896612b1f62e920e2251665b94e391322e9824690a50984d9274bb136321627127453916a1988651348d304992849516eb18682546518485285565b9766f166918df33146658c65da2c25d6e4797651962df2658a87) (br 17 (k 7 15 0x1271c4ada929bb14289569526ea115f4864f0d0a75b98b3109993c6414ea126a93cde925ba3e2dd2a17a5989937db15d96e670df47e72b0a92224d9a2a838511653a4c5992e839bf2d8c893a67192de1a4d453c646f94eb7988950ca2686f4a996670ce0292bb10b72edbe2ed163b1765594437c9a4acb58a87) (k 8 18 0xab2dc4349514e30a856e0e30d2851aa89810df5b9b66598c9962ced1932ec09322cd1f31923478f3272f21bc4c9be898f8b31ad1f9b93726a938b18f89a47d243794e4cc1d4216e59ac3730b72ecde4c9162ddbe973641976b18cbb4594b49e663784a916b332cbb4ccdc10aab2dca3379326fc1d8a09493084369126096619c760d9032170a96ccc999766f0b6254715d996991565196e4b982df09bdac9559895558c65da2c508bb598a160a9e3224c4ba5e60a662ed4e4c8c16fadc4ce964bd6fafa348fa5e9da66c50df97a3e81a82a2881a96b3306671926635533a58d55bebf2786865add353145098b410e265de427465a0d749c9371c50a81ccc468913048d2849d5ba6a8c976a718a449825890adf0c63c9965da2e6287)))))))))))
(br 147
(br 62 (k 8 16 0x8c9ec970be278fe2ad1ec9acc166aaa58bb2ac548fea78cb04609674f18259c7d3726a54cb33f919315b24d519bd9419093b99c1c506aa1bebb2cd2f8ca6f2307f08e1ecc6bb4e8bb539b20f6cb0c63da9d6e2729d4b58a599822750a4689d4e4c1508559fcd954cc42760e8f8a1d5529247454b6324486325a4d28241dbea7a2f5550899274bd2a58a1b946589a2b5abadb45b97e36d569d29f9d15653a2f2d988b3304a5abf31554b2aea9daab2925e4a69ebca2f2d4861a91) (br 57 (k 7 13 0x81b047b48c972cc52d82449664b94ba6c34a59458cd254f29665976599b7071663d9166f9b65d9964bc41c5d4f314dc20c713143191ea15b9261bc994b89d131535158b932b7659b61b73322c86a656645c930df2f274868e218c8f50add4e91) (br 52 (k 7 17 0xf2998c28b9be3faac5b46c6f8c27b22c9736c2555623c954ea4254aec5098a609165db2c999a2b315223c2da0c930de7b5b86f4b8b7275966d8a1119095124a94286eacdb21a50b0556147a691b3322d6691) (br 47 (k 7 15 0x86c847f0b72c4a92cef61b49225cfe4364232db36d06d126da909b2190c55b97a5d9625495459897304b35361a3054d2ce3e9bd145d92e2ed62599533108b36ccb2fcb322ea79be3d934418688d2f459c34e22cd2a2dca936cbf2cd8a29cdb32c9d2f51291) (br 42 (k 7 13 0x284a9264255568da4c8b0f655a5cdb16e45b2c4c952bb06ac345d2f582459761ed3136552a70559525f994771061a29d192fcbd3885d5f52d4650d47d2a0feab25d1f2fc96ac512628bd11a5ed543a91a2b93437a3e4a98d4291) (br 37 (k 7 15 0x121246485331fee60ff1221b33ae896c3519315b36d166a68b38ca3e9bd14429166091a5d9622ec71224c12c54e599331fd53312324a9178698a2beb7a5b0d08e274c63fa24713166213a5e85289257120ca2086d3892f4492acaa9ea723e47ccd4145c996c8b72553736ccb22a60a9e3691) (br 32 (k 8 15 0x4b4b2a83194dc609b6a69671f0da5e8539b521366de288971fcd99690d6aa2f6d29a1164e9837324260a5cd9b6ea4b7aca2b96f5887b28a5a8b896db5ab9526e68a3e4b632274b12ce1b810a725d123c88b2ccb13051a29cb72c4d54e8c150cc420c530ec4cb2c6f9ed6e6d85eadc9d5f8238fe8920c418fe6588e5f9944b662a3a845ba55561566dccd2d22c9959837cc61c96e389b4969345d0a198a2a44a744492b4d2354e91) (k 8 17 0x3c8b351c9736dec436ba2cd2ec69fc6096691a9b3321b212c238a3262b64254a1609124b9662ceee91a9a304b35363e9bd14314fe305b29084b9677753459c7d3748e8b8126636a426c92d0df1947d37a288ca3e9bd1702190ab3cb62284b1162599826dbd8a1224b34dc7132ca7634fe2ac71314b72ccc116660a34b118296a868a16254a9c6f6c83fabea7aacdb2dccb23eb399cc43d9264ec284a941c6c8da4c6f8de999ed6e1bd174b89321c972744562eb7659b60d91ed066597f0d0a7d255b20d372388f25cc6214fe890c1b9a62a3a8486a55560f61da96558876d88b330f647a2d6625d5f46457e626504798d128c863508e26d21a950589b4952968c9d61a8a934afafa8caaa5d0e2aa93144a325092b2d06da368958a834d097cc5565fa74868b350a354e0e30d3153291))))))))
(br 134 (k 7 17 0x10327613f5f4ecdb8d91b27c872acafa7655d065e233031cc972a7622be8c9532f46f4616e9d9b71b41f2aa7276558839d55f58cab4ee827d2828b23683916a3de450ca5d7d4ea497badd3c53d5f2fe96818cb524a722d533312dc0b4a2dd19316de46d294b94d17cb125d53170c5a5a8a0f6b732cafaad47998b72ad4f51d2f81a0e8b92f45e36df) (k 8 18 0xa722c7d225195e4df06584541d4eb718c7f50912a198a4ec50a9d790bf6294e658e3174cd1a2fcab1d445eaa8d13b653ee3447a2a364e2448d95e5658c84edbe8badcb362855d1455d9444b42b2c14fa1192c60a652ca7d2691950cbab5a3ea324ecab32adcc52c53a4eca2aaaafa77415e440c972c68a2aa3ccee2b174cd1b6d30a36455416da14e55952396345396654b64479d4fa14e4fadcab2a46a2cca32ac8245c5384f97552559f49a29e3223c3798e42d95a109aa0e35791ad468ea369ab155096250d194496d56d37282a7915b122e516825f2831562cb429d6e1757e22d6622d2d21552267b95e48b89d6f9175b4dccb0da2693b496284e9fc71315134d))))))))
(br 91
(br 97
(br 95 (k 8 15 0x25cad0591c49546486ca47ea3a794554a0fea54e88a8725993349cb3291fa52cd54550594d241ec832896952c5a8b9a4a9a524a47f59a2e795689da2e691553da36a5a767ed251962a448ca9292a1a0f665ccc214f72347c8f8974b0771b9894b46e9e0e28307194a9a31d253393815996098e68d9fc8ba968dd5c3d9961ce36a5a44918f7339daa4a1a0a45d05918a9998972aea54c5239d88ba3f3b1d91749d2324e91a673b22e3bad891a633b0fc96ca49dab691c149189d8f262a198a86c5cb38d89496c3f06d3b18e9646c96b112e0414cca331236358fe49accbaa5d1d4e84ba751a25daa274911223eacc7b0f623676a5a5d8a10b255545943562d9) (br 130 (k 8 16 0x15509956d848ba469792f9995ed122aa18a793e6fced2d4a63650c7b2ce5e29ea1a94b3998a1a7c7f286af5fd2f91c04bfade978c1c6d2f48e03491522c2992a55a2b4992a692152952977f0c61da2ecb525a31f14a3d92f53d664b9492a6da27254a94a4a7290a674d56e76acc34274fd5291f5992e3649526457b468a1bf3350529acc64164795692f56c8fab48facca726d626a89b09f3ca5257ab519295a22ec9192320c3b9792e6747c8fa464be155331) (br 140 (k 8 17 0xc5294c12cc6285498a6ccbd1f37d662358214e4db068d52d2c4c8df5c51a15e6fa357d3f65237e2e2cca293a95314a32313a6294a36ee69183e17a3e6f95e47099294d91329d9786c93a4c98a48a363e57846b05be5b131205526c98248c2655262acc4d95ec12462d9ed1a651b2488c6439824e98a6f08d549b2688992a4d93451d918f632a992048d24448abc8b8c6df608429222f0fc5f1bc7f27caf52a0ca1aa6918563d9961974b2ed1b8f93e63d531b72347d5e2a5be97) (br 75 (k 6 12 0x14f52d5b51d0d29e4f98b4309dd9d5363d5e0b8fe2878353529a787fbfc9c5892a6d98a344d92a4c592c5c9294b46cbb4fafe59d5327cdb578928563ddfcfe276a5c95496f8bb1374b2ce8bcee3f23) (br 145 (k 8 20 0x2b4fd40498a922a4991f64a80d044fade57a5e5652932f3b4764a27caf4bcdfa48af4be022bc7f4bd29988d952492a933b1536d18b314763e8d0df9899fb3afe3664aa1cb498a929793b1331d8fa021526c8b48d9763f15e6fca44fa3e6fc5c7ea3a99468a4a0b16b989bad8df4beaa4be02a492fa182e26d1d50d01bface2ed1d8f8ccaa98a68997315511536d5151d9291f4bcafa1a023d048ab4c526c4898a838f89e6fa5e471a24a64a2bcdfa493b5256d8f8a91c4d9988af8093b25e6fcc5490e2439bf1f405065110a418871ccc520d5ecf8a1aed3952ca5cc4a5aef3b24aa4c763e6f86cdc59521e5e5b09f26e62a487b36c9b8fa0227d315bc549b24ccbc6dabcdf1524ca52344e28e9b31f46994979be5794a4d93e21d290fd1a6f11f1fc9f568fa49d1d4a9361337121d295987f1231f10f2f37d0679) (k 6 10 0x14a3e92a68a02790f24c5a28689258d64218d12cd0a9aa96a909f2be624069a1f54ad92026f966a6a2b29))))))
(br 142
(k 8 16 0x584b0c7c52e3f491395267690a670d10346ca7a48f257d4740d07accc462869525424c549254c5248c1408f2262d52f486b05223153213299c35b2ab0df8f831cd5afa3f3316fa5a3699a3f4137e6237e92354c7314bd0fa2caba3c92aa4b041f54962a6441966558ab62b0ad992c8c4e91a3151f495825e94215f48e36659d4435b2434f2a4cecab2f5221a47937d6147ccb52afc1bd7a3e8b8b14c7929be53830a66c5508a097a48b14cb4c933234ab49448cb347e829915e4d8f64bd5691976df24aa0956505494957adb17a26d32c76081225793b3350499ac876cb2fcc11f54a14e4d97e55af43a9565e91ac12b64199692b14538faa56cc64a08fa0615094f489a5391e45894ad99892a1f4c5256c21b33341d271b2a737e332d)
(br 147
(br 95 (k 7 14 0x274c11663892a5089d98a3edf464cb07b549424e962465255e859ae291d7c8b94e59e2c4ba468316691ccdb22326cc3450a34fd60852ccd4f08d27662a6a2b174948a94aa76585e9646924a7940d1715a7e97a96ca42d8e24eb65aa0f6a5a363aa768baf2691648d93ad92371962a4460a3209d659b26aa475f0b36c95237e338b2337515665ccc6fa0c6c8928cb15227d) (br 140 (br 82 (k 5 10 0x1e44c88f5388f4be2ecb2ec4194e80a2ec109e8f95e1bc836c8fecf8839994e5747f4ce82d1) (k 8 19 0x3f4998cbb69b24bc7bcab022d18265899628cb689b34518a60cc44687b46d8a4cc9929db621475234c5275b25484c94e7f23d1f658a11c57a911531ecb36045a2549da28c5276624344d3f4bd31498b2d22371824093a80996284c1628cb68885275b21327e91ac11fa4c93a46966c50e2bd489042451f254a929d822ac9183854a766236cab5992c4e91a328b6379060b6369b35f1fd7f47d2e12e4c93ac5304a92f5225f11737d4259932559b2549762eccb689a4379be2cd1e1bc8353a3e304bd13292b14df489cc24446d4b48b7d825d93a234972a49d6c8972649d2ad8a1ac4a952bb689f48ba0e1824ba2ebbae68da46a3a866fb7837dbc9e1bcbe5defe4056729d0712d2ed8a4e97a5f1825e92e3793ebe59cb336e3e11746902c16fa6c37d824e9966c94137d256287e9b297282836897aaf)) (br 145 (k 6 13 0xa9aced11a35516d68a662736d20cde4ccfe479412b6d14cd5e5065f3112f68a663460f491223788b932913f8a11bc992a6d157a5f431fa5e87d4cd176a8d93f53368c04df) (br 150 (k 8 20 0x315070b16c9524aa535f1526ca534b18a5d9aa1fa6c97c9b1faaf23c7f688d9ae8a99286ccc5258ba5c56495af891a5894a72d1364a918a6aa452e510d25297a6a962535072bc39688af0fa4d902489173554a58a5db294a725b152282d51b29c962c53452e6524a5393b54d1b6ca529c9bc54854c95156a97626c7d56539254a96897a791520daa29fa478fe9768846b45b26f9b63653962a0c2f4a9659766a9be294bd6c98aab057a76c690a7f1965e98a91516b2244fd37cb35489dbf672a1) (k 7 14 0x92b69524ca344c501b69f462a0e59a2a9d0b34e9552ed1a3edf4a498a80af43f8d1296664c68b5d1495e6624cbf4bf95b5fd07978af1b72fa79be15e6fcc54925eb7c1d255fca5d3e8241d252b6a6a2a83d2efa0c54794e3fa5e6fa9f3141c2cd0754e5ebf9bea7d2ee653c9daa7072b6a686ca9e62a48b329cbb928529be0f4baf8a4a036351c304c583d4cb3cec23e4a1b32f539bea7d2eaaab)))))
(br 87
(br 167
(k 7 14 0x404cb31e5a92ced5b58c9d98f435dd5331e639b658d4b0ecdb55aa6276a5b1d5336e5a1965e98c3b31c659576350e0b2f20e20e5a1532d5093141ca52f60b33286a98a9264d968c5e98c99b1cdb82a4b1f)
(br 157
(k 8 15 0x4cc54c94df0b683ad2d7a3eaa8a0b2c9540549554de176a5306be5252da5a840fb4120ea4b4460a5e83a3f3350a4a83272909fa1b49124ac7a8ecfc1e5a971a341cc62786b4f9b66f8ad1f45da54c54688fab6b3a9283a5483c054215d3f50747f466335e8f87e4da7cc741c8c9793348ece48f5e059496b2a4952d52ecc12f4c583aac20f331f5aa5e9964a58e103419424baa559293296885898c4ba7d032f486b1cdb4c9075554347d0d6c91f2f5bf05)
(br 172 (k 6 14 0x415190fd41a02c11be5f1766db8e5bd1e52d5751f5e504df4cd3954d49ad949b3c8c91d0ca3aceb1aa6cfa8699b1f070db99a87030df558df91a332f09cd1e0e41e664b65e1a28ca0a5f20e4745) (br 177 (k 5 7 0x13120e57d2998c6483a3e9723e4c65e999b70513197a06ab) (br 182 (k 6 11 0x24b2312182925919569962491d2491957390df609a25ec6455b646c94926d8540e82285192354d292ab416665253910723464464a95264681a5d05688ab2ec9b1764db44c56fa4b31) (br 187 (k 6 11 0x176ad1326c933506628d1439195d3f43f692bc9534198a8413e35a964d9b74591a0697123af90d3f72a9497a1c468b2e6319266a5a0631cd137e6305) (br 192 (k 6 10 0x52d5b24aaaa3249541344df98c8c41662a893191aa62aeb72f25f031313464648d2e8caa71f1a28ca5a48d074bd193466343) (br 197 (k 5 8 0x52cab5355b2a7073044d8d6559b723156998c56f8cb68a4b31) (br 202 (k 7 13 0x13336d8350d1f30a60cbc1424caec525374b1075b2acc62ed3e6d98f23055e5d67afa8e1b65f23daf1a367918a0a9268a4a8ca0b23a1a0624aaed2d0350d33838d1b76cbd2c55d6d0350e5e3365d9b723415194ce3f31) (k 8 20 0xa3c1d8f37c56d56a9a868ca0b2f4cd1f1766d8df55c8c65a0216741a02a4c8d2f47d03a0865d7d1f99880b04c56f92f232cb525a248e4bd10d1494df91a0699a3e54d5b40e5fdb20e97a462bf2351d074bd432875b17a9ca5a6fccf0a15f47d575bc9d5364a47e832337c4c4c1afb1ea3a47332b699b1ea1c1d3620ea4c8d1f4bd434cea22a7434be074529299ac2ada8648d074bd4356d33c2892a83234cd074d92f818ab50d0524a689be23c5f26eb72340c52e8268a4b07197afa8e83ccc48d0546696a9a671f98ef449543526462932350e3e48d3937e6697a07b30c2ae32546468d264683a5e81891a068cc968652d3940e6618483997af8cb8fccc48d034beb6a4b4491b7c91a5b2598ea437d31262a19191f41d318c8c192218c9f36e8b2340d1f4b95640d334c60b9f))))))))))
(br 152
(br 77 (k 8 17 0x1b6488d16451a809a46392ed94e4588ad689e44b93e6fa0c56e9e4793e20cd52ecc56f81c4a7b2d013486d9ab174ed33ad8db819836925a4ceb68198359182ada0749a0a848b92d2c5a23c9174b8afc5d6736c41ae2633786f278a110a834f8203171bcd15092f6f479410f26c92f255b449d263f231a240c6336cde1bc9ec78c73645f6447132d1e284914f8cb3463e14253b44c16fc643c94a214a3274bb4e4df31cdb35542809221493cb45394a50358c148ba469993341e9e1971741d234784355d536828cb05beab) (br 67 (k 7 17 0x9d2842a4d9a0856aa5291260a2865ad54643691ac115696a32cb10d2b4fd4b5421851a13b236ca9245cdf8cb1412268a724eb2cdf2ecd531cc12c90594891274d1304bb31e32039a9d224e976cb2ccb1166c73c8d51c501549011f43cc648ba329748c56aadb2a5) (br 62 (k 6 10 0x54b2c5093a54aecc118250b544148d286b6465392a6da65b44918d18cb641e4a92849d6585fa46ad275b21be81608ad2744eb64a16a88d4658a91) (br 57 (k 7 15 0xb1284cb2a4c131c56b642052e46a4657c46d3d1f2dac6414a7a6966d12025f88329da260976df0fd202419966fa0919414832fd030844fe9c8194c80996419be6625ad536cc131caa94d96a32cb8b8a5996bf48e4a20ad517ecb5385f8f625ccd474bd2321aa6c6c7ecedbe91) (br 52 (k 6 11 0xbe9dac71753c6cd0428a9e31ccb2fd198b914569428c98460b7cb6a3250b6a234ad2cca1ad996d1050986822a48540e662468aa5b8b25b3b53d638b85f956d530446b14cb928bf354c5465be91) (br 47 (k 7 15 0x4bb64a91e48317663c8c638a732c97688e3190a9689be5d98f051016f9968c8e256afc6c892548f218b0d6756d5554d4b481966ad0f29d3f57e0f66fafcc731646133314972a5966dac717182a737e3231e0a91) (br 42 (k 7 13 0x14b052b5232fc1bf392c8f2949526c8c51826d996a719662c945493e97a3f172073337d233b13e47837e76915f848aff3e2b4c5558d1828bfbb92c29d412c8f2949526c8869fabf29aab1532d415234f2823460b63) (k 8 16 0x1be48c14ab464829335595d2763214a41c6435523052ba7ec8cbfbb8dcad9965392d4152245cab4a5050c883a672d414bf2ac46266a18db8da0f2d1230552c5a22e8dcb5050b38dafc6e296bf504689230520d3c344c15a4b2948cb304c73c9526c8bf2b46b1c4cb118b12745394b99a4a8bb5456b6c28682969335fb2c5fb0465b1c5fb7c6cb152227c2ca849d0a1a0a5a628c59184e93e5148ca53057e13ad531e0a911b8590a5291e4d90c15590d2757e5b54d3f64682a44833b1b26091941446d6ccb6887f27c37c9f8d9668193b53e2ebf0d5869968095a969175faac659b66f98e6098b190ad45daa63c15224b))))))))
(br 82 (br 167 (k 6 12 0x4d4fd1b229d5b1bc6c96d4b9d9072d25a0639dcb60e8fa5c9d929564a9689be2a5965e897c050747db30521aab2028f982869bebf) (br 172 (k 5 10 0x5542bf2d9da6697a86d125e949334a57e91c049d883cee5a2ae5e94c3499a8291a5b19) (br 177 (k 5 10 0xa9689765e9be6390747db3052868ba3e94a6719232ab) (br 182 (k 7 12 0x4351f2ecd56f9a269101276d2589827912f5060a919569918e809225f98225c7f304a368c64808976895ad90fa508d9aaac220a91d7c4ecbcbfa183554129e5a91d7d2f83850d54ad8f939344a92661b3b) (k 8 17 0x46cbb56d231763c919469424b89737e5a5f9199195b4b4bf259579f21ab0a3e47d07aa9192371fd9a1c99a0ea1a3e43496d0d0747ebe55507466469b142535a24c9234bc41abf5517ea6ab761133438085fe155b5361a25a4cd7d154d53363c9cae2bacbe0e0ad536aab0a1a9512f8297ecb8fcec3460a509564a57e17b1726486b4632918d11be32e0a37cd55fa47010ab2ff0aada9b0d0aed7e5a9795691c1c68a471f9de2c3663225f5d5352d6895a45d074be024661a0d1366aab0a8701123afb1e97c1c68c7c6895294c3677812368f91aaaa524ba96304c7346325fa4637d3347c2a5a25d97a6f9b263c149752c8fafc80c8e7777))))) (k 7 12 0x20f4f63d6f20c8aa0e6f27cdf23e8389f37e5a4b696a11074cebec786fa78958f9bf0534636cde9989e6a92541c92a675f4f8a1d7d07d7925b78aea969992f2518e589826a98b6d267498fc8c15c7b379beab)))))))
(br 94
(br 80
(br 137 (k 7 15 0x2ad1727d732b2ccaf29ccb46689f6fc646d52c57d474ee6e145a3a6ea5cd5391566fc9d338c84faad834e4b0a033b96c1c669be1378cd4c96c760ea514a26a93a963217ea54ee964cd2783ddc24f7f4cc8bdbd5f37e328fa769bb043549b334c725b5d4585b35cbb4c93924f454b53b8b8a522c358f65da7c204f649a969dafdbf23) (br 142 (k 8 14 0x8a94a4d5796e5122c969187524c927accdc9197e878912cca094e4cb04af8ab246a69dc544ca4ea0c8e6f4926e22b3748d32a09379986d8a337a7b142f3274d4f214f374b5124c90f48d5d504c28ca9928287a6aa7a4826a6cd72458b070cb1c50eb19ae0c199b2c711823168337524de1ae9b9027b2b64ea3ca319a639463b07236cd72693a7108749c9b8391252b2d1625e49b2c714c84eb3481154a89123aa9473206d7538839323fb5c9b94ec12fcfb19) (br 102 (k 8 18 0x12d5648fa6ea0ab29923e83aa4c29166f9321ad8946f3a0f265be8919ecc124687c1eba11ab13429d5460a48d274e54324e48e3e9bd062a27441f9a4d9ad249aa5aac893b3b154d6937914a4cab254843c7c6d37d371372fce2a1acc919ecbcaa2c1a4db4528a5304250e299a28b209563548252957b31eba969073042ece24c99660d44726b55d2b241e4e26ea4c8cc147e8b8d013cf64fe368bb50df092379367b9186a288da2449b6083cc8cc1da94b6d25e9c951565459186a288da52a0f052d283cd49a06a32a467b163ae8aba2a6b07126b34ec6461672246590e4a9a8a82c6858e66a1c65175053b2b29dc8c4797727ae8a0d7d512a45dc9eea464a907b35446a3cbb918a2609675d296da505591419388b91d24a8a87398a92729e93adaa914a83c665b01) (br 107 (k 8 17 0x224a9574991352c66f4f1371b4a5454f24dd414c89a8a5bc932accdd1254d844c93337d121bf374b57991a2aa7b142a68257d0f5396d4546a98e60a9c1566f2c512ac91b2c672df273412a66e36c559b737a7d54228a62c952455164150f4c90f53a662449c976b325ec109f6fa8299c8c4fa47159bd24456c237eaa62844b329c9536d3149a2a515314e237c608b5952aa4124691176459541234137e7691c56931f0dfaa88aa0b590df2654391a1f4522a82a4692968a292349314e30709997a9e478551f4a514a89265163f84d8ff592958e22b2343d820c6c568245a674912da7a668948907224c154c04176df22c37e466094b6d26932132b3294c128b231366e16628a0e391059194a4d1d4e25046d9573314a83a4e8b2b23e94a99808b3176a518f31d5397b054f19) (k 8 15 0x20e9ba035920e21912919834510422ca98387560a2aa72cc405aa1167f23d966d8ab45c6f98b2356d7e2b45fb7d6691137465565397e5d95421d3760a2a6da4624d7e5997673045a1d96539665f9767d1b65da9e5554f3f4fe47a3e13a589bc7747c48cc1a08f66a9fc3fa2ec70994cd1763952559aa9f9da6c448cb30479566aa2257926559b08758ca022b3612fd791356591f5530501a791f12245a3cbf9389ba6b5541dbea5)))))
(br 130
(br 140 (k 7 17 0xadada48a24a51324895680acccb07b32cdf55d4399933a5a928da2ea0933949232955b9bd646c9965f95d4e54b166528fa99618c34d8919c46198e995784ddbe39b02c329523450c34492341c3ea345994e651e53240d1f4dd0748db2236df14559912732150348b5c4ea5209b511c43927529488a0db4a0a6ebea52918089194b511e52927532cd) (k 8 19 0x15961a9e99cdc545593f5136d121bcab2b0a64489368fa0eb123e48a0e57aa4638a91b68957815b435b4fd14a4435104449344885a208aaac9645155991a2b3715244994245129b9c5862529122ca7038936c337d2253a242b56da2ab22a922244f2996b99b4909f25e6aabe764ecbf31d4a1527d2441c4bf449b254932a51529ae044891a3297f7712d4494a919676d0ad2654a244998aab74f065a195da8ada6c88aa3533596191541c96a530f4dc4c987232863f8bb4da6a152468aa0e364852ed1a1f0e24d92d4690f2c712bda6a48eda291225994e5798e234c75d8cc5788952962598f48aa46838a72cc894691c97a5a8da465115e599625396c4f962539948dafc9a936ab6b929252911c41bcc324a7294ac43e8ca455234688f5faa59b01))
(br 95
(br 88 (k 7 12 0x15e61a2d1b2ac24cab23d5e6b8a93f4295a47948a241ae48da555195123509631422586a792293d0d162d97c80848b14d5366262463a15246a24591c4246792251642ab4122a945b150161891364c76b9ec0f220a2c23516ab1fa164856291280a449327586244c58e846a45aeb3) (br 108 (k 7 15 0x912a4e26ab0c54956d7156af0af2acd561a2e35d3e2ac9f47453b0cd73dd6c1ee76a58c345c5b1867bad97c30c7b2ad1747c515868e95f254483db5caf56a034d08ea166e89a3e24c9115b4de3a6ba7cab2a438abe320f6a0b16aa35c9d2a4ab2be4a44d554955a49d1335e03230499c4fda2a021229f1fc8b2ac936ba9e30e4e1167117c559473753d1f157258e824c6338b0d5eb3) (br 128 (k 7 13 0x454d7334a51fa94923294b38c88d555292aa94c9d2d246fd464b256a444a519489c42747f618ab6b95e25a7f1c5193f52230ccb52a2429f670914ed273d9fb556191e1c4651154694a4e9643da2a52a3d9a30daea9) (br 68 (k 7 14 0x8b0c45b5caf2046b8cb9b891924250dc919fd696f9f4619ae3ea943f6920e349293455b51d3f4f22a6d2127619566acdd139687f0428f27f619bf49022b0cdfa4aa4fdaa95f4b4579fc969c46193e14ad296aa64a1ec5995e54b132d13e3d91f6913a214b33d93f556292537d17126529564fa2e6b0f63989d2adbe2ac5d42996c31264fc6e3291) (k 8 17 0x5a451253555b49ba26c509f8aa4632229165614558aa910a308ea1ec9f2a5220288525651ab4b0d332c8c348d52915683db0caf334cb4911a0a6521ec65334919f553251521be9baa4511564e8fd5496646244851d47d29d4a2b63b4dc5f0be7d5983da44b362c64928ad13b1aed2d2c9541a484993eb31eca58c89f186669ed15295527109d28c91a2a24e8ab0cab59ab5220c326a2a912c8ca135152a4fa52891275551d42453a4a52d10c727107b17e464d152529f632790795683dc9555548459224eaa5396284e8c51c553238c94a81)))))
(br 85
(br 98 (k 6 10 0x30c9b0894291eaf164a307b4543f55e225864d866b241c7b454aa10e8910c7b0bc8ad8cfaa9169495124b4f6215452b5259184eb0d662244d2ce9e56d371b5232ce320fe6b95e92c8e26d9) (br 128 (k 8 15 0xad04eb64cb938d98988b11ac13658630d5e2c5ae40904938d9898d92ecc11fd86214d92c4bb6b88923c9b57865a04d93045b590619fc9f2bd126b8c327caf20ed74d9272bd13479631fd2723d6656a44306a257515246922352d49e52204c19c88d0b392a46321168f35d52cd1661bc8b29d179786629c8b334d73d859244a9a08224fe7b32cc1618c356a944bd374d6321fd6928e7226a49949391867f25b271b7190f657a6c8d448c4a2460ca5393095322440e4aaa9826d9871924e96ca5222732746444a349b4089b11ab48fe879468707b6191e669af6307b6199a6b9473732d527d) (br 86 (k 6 12 0x35ca326c97843cbd0f469fa4d892a26c322a87b2cfe47a44244fd235861bca71fd3652a0e1fe266d91ec114a9394b4dcc148e2644cd726e4ad9) (br 62 (k 7 13 0x20eb6aa444da14de0e5292324a47accbcaa70748c6494a325494a792329ca0425ac361cdb5b55237c9136e328908d449595a4f25465223552a085e512598ec2909b66986a712730cdf4dea23a945c6a524d15357987138c86a91aaca2479146a9113694a4134a7619b689c66aac1) (br 140 (k 8 18 0x3649ba92a2b429ca244d8ee359666ba2637d9644c9b30cd753823552a2948ea245456c8755491d44caf26d122a53a044cdd0c94166254e879428d73a875188da1cdb44293a4688f24ab3489526746191b454d51d29446d55a1494468ea28db46ca75121d1556c891206523a9291d64a015554e44291a3a8da1cdb525448a4489020e49b609b236566304939866ba446c9831d196a5448d42cd22122c336c4893acb35d12408b31252bc8bb7a5a8ba25b2411866f94e11c4894a5908b529be8f122d7449344288f26c599368d608ea4e8f23050226c8f1748528ac14489b35c479ae96b355265) (k 7 13 0x93a449b2bcd743c4d8af608aac9d513f49b4889154cdc83a96ada471304dd25623a846ac5511fd359493a565023c8c113ab348db2334d75494b48c8e9237918649d132bc9b208c32be8a1fc4f95e9b09aa948d54579368f1224dacd1325))))))
(br 70
(br 135 (k 8 17 0x112db0c1b18b32b4cb1c49b62d2225e91bb8aa09ed0c94c546492ddf02132b31823e9528948eda2b47d2669ba5301152b68914ec944498319acb0c588a4b0cc21634b1e89e2449b398c1b78c32c6bb450b32249922cd95698e479262cc894d8b323c9326d6211e8ab6c6dc8ca9cbd5e22d1b5489357d5353b5c608991c481224c12464a3e847a64d9628326c335d6683a64812243cb64c18cc742c529204a9464ca2cc2923c391e49946491204e23e86091eaec64608faa92ba96ca602cd) (br 150 (k 7 13 0x16220a248b96471112549868bea444cf22ca5244db254e446c95248e143c8b2449b22460f791620e2b12047d3c912454b1225532507d2b5526b5915b5b230ccb10513012a64091227ca36cb141364fb65125492223b4724f2f36e0e24a61a456719) (br 155 (k 8 17 0x23b694c9b254a24628fa10a93b1525164214a4fd4889d244cd388f2449274d602b30df2bd324d95251b0444e8ea98f66da5f0722a27dbe999525b5a34cd793f5155685e4a95ad5ac337d41aa8fa2444895a38d2426cb3b59765e626990bb2747f4ca24a2aaad96283149d4c8e23c9126c982224c1a4d14fd2a632564fd44d271f55545602334a6aaa94cec3c9128cd14a2b324eada9995b36ea359332a3919a2c764b23) (br 160 (k 6 13 0x3ea64792a44ecb2b49526cc045b5174ca02710992a52f80d242928bc945f4c9026cb14052991c47920501364a9919271766db5d1d838753143f52266c0479598a326c9932ca91d5790a4d91358319) (br 165 (k 7 15 0x14523e6cc7499a4e49e5e6dc1c4f98636d6c1f4911e5866698a80912b308f26d5e26c9937cc324d6654b0450e8a8aa3a44c479674528a1d25ea2db6325b46cc74fa1f6aa49cc34ed1f44d5a47d1952543628891e5794a447d86629b666a64579625989a26cfa56b0456a44a913294a323c902609539928aaaa269daf38f0c3a2a76898ad4899a5663b49928cd187272df3b44e0323) (br 145 (k 8 18 0x45eb6c8d0c4c9536d0f27147c949b31322aa28aca64c12a6ba2cd1f44d162a51f99889d648aea461a4e999bf45475121328947491334e34929294885185320c299569153e89d969a2a2a99a648e924574dfa28fb2938889ab4991f4f24084d9866da65122644ce3a8915e411344da2e7d1123cab5822cc3990a8aab4b4aaa8b9f5222667d3349154c944c89d13a912c8ca2689d19a913884ea64f21c4411f51240832c943b44c4d6095b2bc9d44db22254354c646f84ed64b211e8ac945f24f134c892a663226449388bb1fc9d4490211e9912263964895887144db2c509b1b2a9b5eb24ccfa50d4d4bf02266d74beda5656d669431fb474bd174ce4e35c29a0ea1b3eaf24a99d7c92dbe764ecfd49e2701) (k 7 16 0x2ccdb54d174bc8e87d50eb622566126af28c9b609434be0f5f0c336e4e8da2ea1a3e51e5e2ce524766a50d1f4a54730f2f4d75e18283c9d1b47d2950d2f23735cd92947ca1cbee6470992749b449224bc9336e0e1b691265662bc9b28d825b2024cd2f49e0e136af28d826f)))))))
(br 60 (k 8 16 0x6bd0c5998266cd4a90fe7e952489ae8913e519527d1ae488fb552943e861acc7b5386b9f4c34f9464e87d5284e8823aacc8f32c4d166479467d488899866ba9c61a7c89a3a9d1553da942ccc74e8df4f8c352a451240835d1d3365e8b88943c852049361a9c9128c3e8ea65a958229433535839824d14a9d14e7518627cbb3e87b32cbb52a255229ccb28a9aa4a564cb29123296527d094a29fa9ae34336da8ea4a0a761da46d32a7533190b1305864894aad) (k 7 15 0x2868f9434d64a56595a4a326292550d19317024951fbb8ac98a894648ca3e62b66da1223ea243090ac1454a5a7b0ca587a39aba535193058652d14458b14993248d5d454731fc8b4d92f30c9326d4a122db26d5e46c9b53b5c52e6e65a9e8f844da46550692296ae8e76926a655064a123695dc1cd934490a9913307146c18cc7494a6a4cada40465a48912747126632cd)))))))
(br 109
(br 80
(br 93 (k 7 12 0x4b932479122024aa6475608992055a1f48b5494eaf45c478c11ed0311e538f65b1319a98a8c8ded2263192648ca1a8eda481a4e3ddecda2647b23cada29634ed4f166afab9072772363b348296b414ab45837cdd0548c8ca0b5d4c8829568d22c9911e4cb1495182549f6821bc9dd055f554ab4b69e264ab2a54ed7) (br 89 (k 7 12 0x3e944692322c8d28d2c49389f0ecc23e92f4dc9f539ec27d4ea7c1c464a257463309624651a3ea1413549ca6871ec9f99aba30962ad15f2928092a8721e308fa3b9ec97aae6621c932ae9e234872ae8253c9b49d32c1) (br 99 (k 6 10 0xc52c44cc9929e6e8ca240f33345d5a58c8c2c516a09468e936488cd53c1c9b83292a871b4a4a3222a36822b442a36661fad71faaf1b50d4ca2ec1) (br 98 (k 6 11 0x43d2d1463491a1fc9d28d5658953411364799623c8735d56518a332ca73315a5191a5888755a2c26d5a868c141c9748d9a93a641969b98854b2cab66a4f17) (br 101 (k 7 13 0x41c4391ecd2a4668fa14e811bccd21c994b8da44abc878af9571943c57cde66ae88d114512a2acaf261a0933224792a4fa23c9743e2e21aaf23286b344bc9d32c10c12246f47d0e30489234812655ead) (k 7 20 0x1024ca6c4d93354a7cab11e4b8852648f91abc146321d5523c81bc615792f372368fa429ac3e9e2a2250e455934466a2bc986820c639a34448fe37a3a48aac8088fabd01b5818d5e5311461406feaba368709557a3c46b5c7b2329ba1ea310e9b998830a42355e3da550d0af97a3691a764dc05323352725ca32562ec1098a9c9927cf623d179186d16d0f4b89929e0eb1))))))
(br 85
(br 102 (k 8 20 0xf28d254ad1363150d4090126680a2e124fb190d220a03491e51a26d5ac111e49c83c648d6587d14d176095a9124e1069b49d5a1a58a3154186823cde53a6e02b12ae27cd72be1e3149509b62cafa5aa6b1b0eb5aba2be9f0f0b27f244c22ce6625ec12bc4692e40a3ccb3e88ca3c978b916a912325cbb9b89ad05692148d26a6451a7d1664a1b54f41d2a26ec5a4828b149b49d5a14e7d254a0b163241e1a99) (br 98 (k 6 12 0x235051508f1fc9f308de2a48d2b489274fa20e9f9d86f27cb18ea4e9b102448852344293a46b64a7a668922e3a1be4e49d52870fa2ea9a7e84fa5d32232994484ca5ca32a562d7) (br 93 (k 5 9 0x1824e9526a91eaf0a33f552225622655ad72825892a4ec7517) (br 107 (k 0 0 0x0) (br 106 (k 4 8 0x6f4db04952a4ad08f60abcb1) (k 7 20 0x23c9b1f41bd2f1de4e1f4770fa8d099978ae434d2c48574fd9a89325e967d4cc109849946a2499a0697a468f5783e9524cd0447abea789e93a76579328d4d941494a78235064a7d4363ac109757a742648f27d3621ac18e88d274991327726c4c9528f2555ed90692353b27d3693ab411f314da4e8e84ca2486a028f57ac44dcfa23b0f23c7f4d92293932b3))))))
(br 130
(k 8 16 0xa898e46976ad0fa5d8d73344595e9b1ae8d3f55a991766b9fa89186a18378f6c32bd1a7e91f2bd6607f27c8f53accc70994dab59a91046ab49f2bca348b54524a7c049989ba1c978790f3fa9f3124698c641fccb98a9f1f6193153461c552325cd55790147c4babc8095f4915f1907b998a24890622f0f4bab59a1f4a70713f8ce2150e5387f29cf22652ec359976a915e4d4af4e946405195490d465662a5aa41d8ed9)
(br 135
(br 87 (k 8 17 0x55491983414b466c64928951f51931912304c7334ea1826c93a6a99a5328d0e3f5328d1466595a44a3218c7ea6571468cc26ca36099a4e88527d325881d03a632828ca3cfd07d454c643d549f2151a3d1154c93a5891218c9921caa90a38a434d0e244dc51a470c32455a6a8fd6099a2b49d364d535cc715ac13351a5132e9baa626596518893651923d550b3a5a66633f51a5b09b244a36091298a2a918b5b067e91e304cda69444e9626ca32631d448946871fa994699446696a9ab612a56a32c10fac3b5a4656d2354d1e2aa94d2d6b2aaa5cdca7a6e4cd6d9697) (br 142 (k 5 7 0xc56cacc4a9361f4c323d2e4553351b0462a9222ceab1) (br 102 (k 7 15 0xcb1bc934da6425d32c540424a832653e499ae4b8511949f2623e92a976183ea5c8f6591a23c4dd32971958aa918a26c4c92ac3144650c54a5329723552c11864d8948e29b186a4aa4ca26ca930e021264ca6c71568c727cc362ac4608e25496247856a1c514a47507554c0461a4461ac4f257456cce47c94535298d95333b0d2eb3) (k 8 18 0x9f21d52c5354495174cd3626d3351952c109b56b1c3f536629b24f98e6aac42349760922b307ea1d224c8ab91b535333fcc43fd654f1945692a44a3499aa64c50e67262a6820e6271464988aac52891246a7c4a6c61fa6a9974b1ee624c577566368b931a7aa691a5d52087204f237a6cfd23493083534fe21cce1f52ea96083198a2249910ac13150e8d09b214c5364fe5f1374399c9f04ecc4c5a5aa6a2923bf93753e3697598fd29eb9ad64a696a9a469758b0c2652e0fa971064952e8aa8d82266c12655a12ec523c9328d62266a32c5aa31422506459261328324cca2251a14d9bc6d5348d2ea926c3c98346932ad61848932ad12651ac58e09946aa491a5cad08d195528a93754d5b46d234bb0566d7))))
(br 140 (k 8 15 0x919123d8894192ec323e5792eb311a7e9463caec3f91e515398fa5e8e93112b1f1332f23caf9869759849546d74c52730d7607d1968292a66d74c49b23ec3548fd16c32ca323d0e194c64cd253a83a99439504914ca355ec1063c1c97538975784bacc2651aaf20d822be0212eb331cc1488b9a464b9067f0f33324552cd08d25d8659846abc3aacd82d90495ae8eb054624a618d244a34995995912f274c52d12e488ca99b3552c5) (br 145 (br 65 (k 6 12 0xad244c735458a2e1ed36c509b8fa5e4f8fec3037ac5364b8fec1098a7c9dc7d2f61a4e13e48a3e97b0dae6a89b30cb12b59a60aa449cd74c982588d749d52bb) (br 60 (k 5 10 0x10aad13244aec9d3541495a4d9325db04d911eb113e5daa46096627c6f5bcb16197697) (br 55 (k 5 9 0x4fb14d9354c730c25d366198ec113230d624faec318cd30d214b82e18ccd2987e2665eaf) (k 8 19 0x3fc948b264c345c2be4a4587b6188f8bd545993e2651e5fd5eb7d045d9872d1b26684d95ac129244ac466aa64a458599165798e6318e4fe5ca6a3cfd998b1176a93645498a6cd353ba083653e57a3ed3a1c578368fced863144f90a1cd5ebb1ae66a3cfd4c84dc7c9723c7f8ba347ea8a6ca423f8b1117609628918a80a6444933490fd619aa5d99aa918ad9468f42a63e598fe152cd4751e55caf8af4315a4ca9a8f57a5e0f75f30ca1abd2e470ad274cd4c9022bd221a439265826c8ad23c89548a0a652522c5dade578f6c345d2e5110e3f91e4e84cb04d530ccd57844abc9d2c4995d95d5047d30c99598b345c15c3f57e86af23c7f4b96c6299a1fa2651eaf6088f5884cb049d2c461932c5335662760d9328bb0ccd5488b24a4ca2e3fb04c513eb796257b0d2e65)))) (k 8 15 0x14e3f2ec66916539770714f1b14ecb1468d860b5cd50a35fdaebb236cdaf853d7ede5f30ca094e2c58658d4bcd91d46d55b591b41c2655acb176a3a7851d3f3e53ccb274c329cbb176a3c789b32c9d28ca723643946bbaf9bc19aa96295a265666a976364d52a5869f0c61f553619492b417b58ad5983f669761bcbb0de0babec128acda1843ab489244469fa35922a92529965abc58aa6244d21663db0cbb12a98b35522a457ab4b131cc56c830cd228e7294ac434a445793e1f4c32ccfe4ddfa51aa42b55e5996217c7f27d868bb652e07e947391a5294bac434a52910af5698e6198ad937846a5e47a44c331cb32ecd502da02aca359a6a92f6198eb104fa5d866a9965daa426d2f31d5a5898659b64f21868399666aa4368f683b64658b1334bb30cbe4f8fe47a5d072d)))))))
(br 106
(br 145
(br 93 (k 7 13 0x694e4529fa89112939e457d294ed174168618c4b24a6ba826f27d3637d21939017eac48b9bea0a924a9178088d22e9b92b044a9fa30c2b98690a6cfd4b89b4189d27d1ad10a51ed1330d3a469fa82956568f2a9) (br 97 (k 7 14 0xbf2bcdf17e5695e4d8ad334fd4b4132924ea89fa4d88a99a91569522bcdf2fe762d09e32a2a3da3637c54a7cad2bcbf9d8fc46a6ea1aa2939fa1069f2fcad2be76511526095e56893a44d93f57e87e54809a2554953455226d825f8bf56c5c56aa27e93668891579b2554d15644ecc553052a2235826c856a4495364c19389f4d8d913465255fa25552ab) (br 104 (k 5 12 0x24eaea5d625493ed70634584b98cae259261428b26ebe9d8a982a522a4fd26c9360abcad) (k 8 20 0x24a30a66b1294a92be4de4e4d89b58952ab37c4a95a13f4929531509021644ece4691c5298089da0a712ad01156a158abc4cd411bcdfa4ab23c91215e529be4ea44a12244eb64334d7294f6559fc1fcb13d916559264713737d1a55117509b25898c51549bdab6526d6a5a768d9c6be35d3b2949ca52cd476a2145458d69dabca535ca4a4acda1898a93411b290c5c80ccc9b8b14b662df938224651f4a16fabaa0cc493a5452a27017eafc1575d504df2f2a19891337d33448df4a52a142df1564dcce922ac2bcabaea6f3380846abd4307d55a6c4dac4a9928a12c492aac89a6e2ec1))))
(br 135
(k 8 16 0xab0ab29d522a652af12949696ad901b58875ae661b3a31468d95627e3e5e1dc4f28e8ea9a2ec1236474cd4f94f495311fb47558cd8bafc26b318b95297825cc5562ad9a8e929152ab57b2c579966bb44609124c4954b5b216945d4a4e8f2d1112c114146e626094ad99a8aea5a5752d448ca504654152d38cc45b42ed752d98d5452c6598ab495156658832bd8ba5ae6b59ae99c94a5aa71f54860c94ad2b26cc06a24c4a52a4c126297a5a54d5498b449526268c7dfa2bcbf2a55329c40535496d24bd4798983712630513e4bc5e86c3)
(br 130
(k 7 14 0x1473b24c9f23e9ba762a53ebb13651976d72ac838a95dabc9122e27cab2b4b16b95ebf126559761a294a1cd92a46caad5ecb05597e691645262a4bce4795087111a38afd222624ba0e9b14255544539c5624549726648ab4ab2c552cd16d3f6620abb293b31255522a52e4a559524a98a8f22b45a494cce62488aaa9449431e56d546022623d92e8aaa4af0a998a2aad68969405b2c3)
(br 95
(br 139 (k 6 12 0x1873554461d0c2b6522db454867327094a733153d4a2964e574bb37c949b32740d5711fa2aaf33899394a59b5f2aa92a1a22539364b149e628acb461a4e989b341) (br 97 (k 6 10 0x2748b25c3f4a216927435554b4fd948454dea3c9cfd55a449c91231a044bae227d125584fa5cab1ed2ad9) (br 85 (k 7 13 0x1494e529364668fa1e53b2c5ae4cd4756e4e7b0df23542569622b727544fd5a522131458ee4fa84fa891be9996953818d123b8b23ca14af508a71649548a944ee4e81a264dcafa06a9c4c499123fcec9ba7681a432731865134891127d1889122476484ee4d49ba43272cb0415e6bd7d5111294cd66e26f5352ca4a4b3b4864f15) (k 8 20 0x224989ec65a94a5b04478f665c9d0350ca5a831f23689d1c5a54a4487f609258a93550e620971d8d6d70792744d0354c2d8be35b5c83bba8e0dfbd8972b4b154c832ec9e0e25b1249128cef5f14e4092a298be1d91b4cc832b4bb278ee20cbb28cadbd82ca351f585355471e271be92a67471a561d7da9b1e37d415f6ceb4aab773d892cd5431b28d49c46a865dd15938d9389ec7e305154c57751c28ea63b9ec9637c169dc4f05a1fc0ca0d9c5ec760ff8f27ace7b2b8d92249aa4ea1896b1284a712a4b9b244ca75887d509ecc73b1b24a4d938880cd543364c624489284d94686bcc497295714a5fa9f))))
(br 150
(k 8 20 0x152a5b0c61abcbb3344f9278b8af658d13644492aa929d1d2bd866683d986694a4895da5c469524e4a9335626c8f42a4ad6195e6697645c9333562470a92b5863455e2a57666944488c36c9625b2265784baa4952b58666893952d158994659864497625cc36c89f45ccd41d626f0fe97856a9586668a95d84db44cd589e4294894c5156195e5d99a4dc27e76afc6c58977170bb9dc1d2e8315a4a8d29495212a65aa55e2a479618fd5d84c552c32b4bb448a52b4af6c931434ad2bc9895acd58aac49c9b558499bd2f1fc51aaca72a596196ab51c6f2728acbc9f578a9225a24e48926a7eda55941c9cb3562a1)
(br 85 (br 160 (k 6 12 0xc32ecb13042bc9b5099a5d962234b1435834914a619625d9494950d609e44bc989961a4a843936c132d42a921a80ce42c89a3292a58982d9) (br 170 (k 6 12 0xa90a93f65e8193b51563364fd9394f8984e4fb6d234fd9bb0426e7da79012a64a1fca5a44a153b2c15b312943b94e278a7a9b065e49e76898609538d1522694a4e8fa4adb41f582c2df4ad9bb0d17) (br 175 (k 6 15 0x1151b49719a7ea624ceda37ca7a487d4c64a1065392edf1dc2a66693936af1bca4a0298cbe96c113727d42ad10729d369a95243582b10da4492eada0e53d6b4cd25364a99bb2c608f26b96254aed17) (br 139 (k 0 0 0x0) (br 180 (k 6 13 0x12526683a269b27694d442c64b3512a50892db55186aa4fd0a29af6b4ed4728f6d65d364a525a88a19a8a1549fb37) (br 185 (k 6 10 0x495132763f65f310a198a949764c3f52797a8e89d6cabc5493aa22455307127a7ade28eb5b0498952c32edbe2ecfd4fa5f37) (k 8 18 0x54a6e7eb04b1254ad162948d254b34cb09b2a60e2a62aad8952b5251f4d79b9e44c5251f50d6090d1f4ad4890d549b21be8969d8d497862b4cb0c326d124c4fa86b0456a4460b64a9dc92932c912a4d911e3e92f51e6286b075e1225495f31455072ec488f24ab3444936479bec1d28912a4d91be479121dcfac1cda348394a8a8591e5392a42344d575be53d244ee929cc358252c9b569624c54b2b69bccc7d27697a96a765a84a991d1f4af294a7d6d1597a268192f838a3a6d3524aa90dfa9c9cfd9be443053793952305fa4dca91fcfd3c8d94dca91fc97bf72207d225822b522255526cd2c549b2592151a2951524e469fa54b04ad1fa54b2cb150e1c97ab624ac19b93b40d2e49d834ed2f142bccdca983a2b7d))))))) (k 8 20 0x659fd4737c2a55e32caf15e4f09c2bda2a7d4d039da1c13c8b40d0e5718c81aa66f27c6c95e53889365391b2a9288d1168a527caf2a47e11d1f4c460d1b6d112349b254a751d318b59969cabca9438cd94b0c295414393e03d9fd4f539361ec7747d4657cec5795c5798c6f13b26dae53a4c378d68d91e28247a1d4649cbd1705b57a8e4792e499374b6095a0974c682cd52c89588978d11867699939a094e871ec9345d96a1)))))))
(br 97
(br 95
(br 88
(br 85 (k 6 12 0x4a952488f2246d211cd7316b67b0913dcc462a4e3c95e489524688d569be890470fcf6328f22b8c63388d3bacc9d) (br 157 (k 6 9 0x48c8955cab8a65b05b4b8be5399c16d2e3b926df2b4d7a462f89116d2e50d274994f1b12254862c84910e6bda86d90c63ba2e5b4b94349c711dd262a54e7b) (k 8 18 0x12b290f6a1862d0e466fc5ca2a9f0513722f2344d2e18cb3339296550545c8643d1322e59a0a3928659d5c10d5737e2e82c8d1645c0beaba2c838b8a19ee5282c8c48d1641ccd131591359d4f51d3743c82a2f234cc7649c93a6e7b24ea7a6f134ccb77b292bca726c899d5c53318aba8693e0c531f8852b446b0eb4a82b6a9a9695a7b2a2628ec62a5aa096e2e4cd2345e0b5b1134cc8b28a1db4f2312c3d89663a686b9ee5221b4553e0a48d33416b76b14936539a38b32b889d24d9c78b5d5c1f14c6f63c7e0a740867314050d8b9234c6523f4a91fb4f82c6c54af26c9539c85b22c7e236a525c138af230d8952b4a2b0e3490a4aa2ca3c6c5b94819cdf1c96c53d5c44aae8b14cc74b)))
(br 108 (k 8 17 0x10d1f4810fa3d8aa8329c869068527c32a1a3e86520a7d4283ea4a43eda51404146e28bc6505262535055992e69204e21a49724cab65a74988fa18ca90ba37a0a194d27120432adacb4ea244c55922a6ea6838cc498a03194349714eaba1a894ea34389014948a1947d226fa2253a911fa6587d1663d9a4394149ba355295045a352e4a9221448d1953a5496609d28aacb325c8da6a9f0e44ba1a812369a9564ba350a23427897c1aae25cca46a15412e8972ccab3389f1bc4b98cab7e89529a38aa4972ccf6c5) (br 128 (k 8 15 0x713fb7c7908d3f4f63f5be4b56d53494bf4e24648d1747162d969125aa6a1a38a042cd12458f22ee9da2f2724e44a9351252fd48ab41c64e9aa327e95a9d0f65995a328692ad2a59cd7434b3d484d52e599a72a0f6599a48dc088d43486ab4aa0f644a343886a44a7459ab505b68468b491a2ebb90c2e86746b0a9b9645689749489204ad2cd1a9bd2caba96879fb35988a5a76359c43fa1e7e9ec489fa87b2d4aa91524e91a528a52342343a1a8aa34a1a32aa4f62a52a569192ce59a62a938841c9d1905d2366259aa4f226657c9c988d686aa502cd) (br 68 (k 8 18 0x8aab456c9c3907323657a5b27568ce6f91c829c51927427ca22b4f6c50769d8d631956174df528df19c7b1c428902468ba22cf63392d114e3572ba166d3b12b286ada3e94b9f31691ae256c3ea2d4b4eeaf8d1be3d8e21449db7d1b1067b19c9688a71abdec924c49891a55d5ca7073989ec8291b6d0ba1c88a4091a14471b69542cd1a2e902099f41192a868f6a59982748d4b6e2c392945e3255cc48c95646d0a338f656d6455b5e1e4650d454294af1cf1e18cae15e2718cb322eee8bcc42b4af4694a7d3f82e9ec32cbaab29522a9) (br 64 (k 7 16 0x15a5105749c835692a7b25c9d0fe2a92aa54648a92e4fa32c510a27439184c54a55a148613289d18d29388633e93718a3ecc4568fb9113a714664620cab22ca70fa8ca34f643c659fd2e134cd13a8c9f4428f70d528b0a6257ab62aa9) (br 60 (k 6 13 0x6f1a64e4dcb346ab4651c4fd46495274254ad94a2a4ea944aa2a5994a5258f4ec6320cab45c573f8949574914a8312a5787863262a4ca4ab7e894a2e9d957232625f1ec31956b30b24aa9666a9) (br 56 (k 7 14 0x9d276ad07ed255b0545ca522e4ea93191054b6324a896c9d5b29032a2c8520c9d2548ca5cd209d92a628b2549715a419167b288c54c46292a7b2e87b2cc9731846d054ed0a2a9447ea7648a5d3e35cb2a524a70b312554aa9) (br 52 (k 7 13 0x25c20cf63f45528a621567f23566ad27c9d0b298a324aa942363f8d6ad598f6c524a5695562a1a2b4428ce6292a56acc4a9ec8689a97a487b0f6ad09d95755918ab59b1452c34b20c56fa6e4ec8ca50f69718a4aace3232c97028a145d2458a2c8f66587b56cdc3b89d184fa1a8b31ed5a4a49d2c99e62a9) (k 8 18 0x239960fa4aaac93114973dc65430b38ca9294c9c32a341964296632989154aa945250d4c51a2eec1a77494cd17939fa0852bcb22cc728d0b34694a7f3f652ad06f1ecb28b9178cb143d8c68c83ea2ca71949710a9d254214f64fa44ba2148b1ac77254488ca1552a7b0cd1552a6304eb1455244fd135194350a56a7ca2122ac828975055b48ad645556d245982a93432c564a2913a29a59ca58d0d62f8bb654555a14cc43fa665796426b37989666f931929f42447f4b93a2b34959a630d252554c24ea1a1dcaf3e89726c64b6925464fa66a551a1ec428f66587d2692b1906593d6d2447bc587f2474b0d065cdd853e85986cc54aa9)))))))))
(br 85
(br 135 (k 8 17 0xb34c5a30ec9f14e2ccafcbaff4b16718e96c5d1c11659b7e92cbe973766d4f0a721c9f466aea3a5f1726e6ce8e17f929fcd721e5e28b8b51f1e29cbf98c4be8c69d474bacc8712e8ba5e0c25c763d9661fcd72beae0c79355ccba58ad32c3d90e5993f6355e8e27e2f7b13755d47bd856cdd475353e28b551ac4f9167d29ac559e976b13e2d95e6586b8f74d294c1b58a5166c197931535478bcccb6ab259cfd5656d51602404adaa91d6288eab337a48c566d01a78fd0ce7e932b30f6339fb691664754ec18cd4c2da5498b7f22f9735e4a27d4b25d330f6524afabd9c2f35e6323) (br 151 (br 152 (k 7 14 0xfd196314fd4355d5b6b74118baba4e9c8cba3c642ea2a4adb8d5c9adbd634e6b665cdc7e9178ca6f530892cc91549b24652710ea960935464b36f8a92c4a57e86f29c871dd53658fd2349f56865aa58b4b14954d5d49eb61af5322c9fd5b166bc9f1dd2765e97230a9d2d39b68fe15aa9d2d057e98b3b) (k 8 15 0x2a49aab430b392ed3225a9a924449fd522cd236cb14b6b2e5a66a2ab5b32ea256d153068249e7699893d6cb34565a56d694d4c1456962e28d2b2aa9aea9316472524660849d834b48e4b490a548c3f8ee4392ab349cd754848acd9a22523132b3628c5294968ceb30cf6948db22c6b6ab27ed54449524c91ab360c644f8a9334a519a56b5f6948cc13e88aa46a90ba6fa94b10891f51a7eb06aa15a4a93c2f22c279dc6709ea737ca28c12c8adb0a6a7f27d66132a52a49aac5af0109937cad1fa4e63296a0a7bad8fd3693356c53c6505163411fa13cee4f9be53ad34b59927464fd0fea9528d91b3273f4a927247489a4c648cd05830d)) (br 79 (k 7 15 0x62a649133491a2a44aa489e7c6448d62a1a4a9526686326c7f22c834c8ac668895484cc8d3b0974cc4d8a5308d555192469d831a166689a658a4650d66a021fd630b7d5e473152cd9264ab9b24ccec10d4b9191333548fc314a74c84cb15b280952670c54c64689bf42748b4c91242ab42cc95489322768bada48a252325d52df) (br 111 (k 8 17 0x869121c8d29b16641834acd361fc812bc874492ea9166548b22a512a7889555479b889a491786a3413cb34692e2665d235530124aa4a020fa8d5b51d8ca1a2325d44842acc8326c7d225529114f4395e4ba548c8fab089ba2e8cb06028692a9912549d4759a46448894395e4ba740feb31f443a0c95082964ba94a6c418fa8d4884a9ed2313349d233facc9754831a32912a49ba8240a6c3ea358225532cd08332e024d9662027f1bcaf449014a9471334e4fe94aaa96c5d2786a948b9824b86f59e6e45e620da4392e9b215512a48d4484d9324590a6726e80a5d6659cd70a99ba5d232cd2ab1) (br 87 (k 7 16 0x115295522a51240883295228511a52aae1b436902270de8c8ec0fa86a34a9299dd12c107714c6b44a6456d4fa996b0de43b1e58d49a39dcb598c314b6238ae37a424c51926231a2ac5c9a9653c5badd4e6e52d2d56c438d6378ee158c6a9816ad886a5cde76465536ac4494aa685698a934b898b6a82329dca38ec4f26221d35add4e66cb) (k 8 19 0x45d8358d4b5ad474eca5ccd130c565a5cd7065ab29a90b532cc8b9bac6898cb999339d85ecb322eb689a77374ceae22d571692451296dec59d8d1318fbdb873bb59578b8326abe6dbba9916bdac658ed7370b9dada763ccb2a79b9baaea7ccc56513ab88eb02a2dee6f23246adb3665c9c60a4626cc529ca9c4d253d9251ac7d554c52b54f44eaf17bf9fc0cf37a9a9699a2626c4f54c7f18cc56589acdcc5546d66f0cb55e2e1fa96a3a76939ae52c44d4b4d8c6c9877644a4cd6d662cdc5ad8b23276918ced3c9cdf6f))))))
(br 130
(br 84
(br 75 (k 5 9 0x7d6f8ec9b1ec659363d9fc4c8f6d912a4c51f41a92579330f2924aa32fd) (br 60 (k 6 11 0x47c9f136498cd4b4ee4394e22d3e370df998949b866918474dc8fc8e66224dcdce922953229489419fcc4af622c9b46ccb3f88b1269b46d3e4c54f0f166918654a58d274b19894afd) (br 65 (k 7 13 0x1f49d2148d12f43cce9b865c29443e90a288d4b108b52cbb26e624c519aca77230ad234b1988aa48a241368d9fce222cbb578869c4ee7e889255016f8774c996a52aac589d2b4cb988778fc54279fa0dcbb13cd9438489fadf43cce59d1f3b94e7b) (br 40 (k 6 11 0x2da0eaaad11670d10e5395ead14a89254538f61674347da2388911552a44923566325cd4b8689691a891dcd12b43da9e6265) (br 35 (k 5 8 0x344a71f4264fe3394e57ab43d9be892462662a1fca7155593d86b5991265) (k 8 19 0x2675122a52dac9b13156d15296ae1ec892cc6e0b469124b12648dc687f2bcdf27c37bd844994a5489b25653163c9f53e6737137525019d8bb19c9dade9c9773726e622bd6f37eb32308527e66246924c95e5245711635996af19ca7a9c4da3644a7cca236659fc9f05c3c2261e1ecb32266e163313355991854254cb97a7632d318f8c6ab27f0dc32a44d99b8a1cdd1fb9a2e4ec9b937310775991865abc9b29c57a1c9f8787c4565e9ca5a4367698a3e99852d5d8d31e2b93f7b19a37131468f64f91252a44d934e2bb1e4fa9f339b8a4ced311bf59918572644599635abc9b19ca7a9c9f878a48a94a598cb4484dc8c3e9a298c544d8768d8d6b30712e8725891a65a24ca332b25cd59988712543b2c56643cf6174b144852c8b32cd69d93f3319775112af2651a3d))))))
(br 88 (k 8 15 0x99a629bb7d0f1328f899c0531255376f8712542ce0256a628f9e486a64405be908414c52e57a24d946db44d9764bd0f1bd4e22f4f26233c3d1f1ec87d248fa1e994b81ec6359a2f2f5fc6899aaaa1b1f3b8459c48d08b38a24a72655f430a1a3e8d2dacd2d32d6891f569298092f47d3b1694de5e6f9369dd2c26e970f98cd42476d574cda494326d5a166a6c7d1786d441bc8da1aaa568790f2ad4a53934662fd) (br 108 (k 6 9 0x2654e59c044bad69493a2649759c345995f1909712eb34c8992255ed113512e4c95f4347da225c9b25e7b0d45d266021eccb21632a5) (k 8 17 0x37cbb2bccb1c43c91a5dab456a329525c4a4e20e21ecf2948bb0146a32255597e9313f4590ca1b8421654d2694326eaa7ed248aa96234e7690fd26e9639b028aca42362a399e4428f2398fe8956a4432cdf528a19faad37d229d2324652e20e1a2bca513e9b1e5434d49c8e67f2523c9768d3f55a990a4b1a8cacc9d3894e4c919328993e8a49fc9b2869954535568a72b499868a52749f13e9b236a8b128ca9c4dab602cd08525d321e5294644b99a8aa644ca154e4f8995d9351fcfd578631c47f20c9b235121328c9faaf26cb69fa8ca9d2a2cc7b0f24c9fc4dc5913f43264f227d069b0b3a1a3410a5d8de9b1c4d228955564835a498d251a4cdb44a662a69661a4998acd4ac8bc89b31a4932fd569015e456c544f8851c48d25e865a4499aca4a18694d8b3590c64193646a249911a4b89a4365280c654ad1))))
(br 135
(br 60
(br 139 (k 6 16 0x52d8c5b48716db9334348c576873326631c97a1850d333fa8e9b20c9721cf61d8932c4872ddec14a7f19d364193e6b1364a9224c98e4b93e6c96252a2c9a93550d6d9894550e031b14353a66cb) (k 8 16 0x7b32ca50a755e6aa1ac44b9ae53aa4b30288b69d688289fc419369f35d52274956c98263c1d8f665cbd6b54d4e0c665a24489c4955289f13ea9a9ca50d84e92ad136491304539aea92945a224288894b8be338834f9aea93047f710599634347da23e9152952356935455238084daccb12a460a468ad0c4756660cd64a152b329ccd2d2a514ac18ca64a9a6691afe152b32c4bd88ead29c9ba3e7b8d8a3cdc5dd5731af61579bdef06a3a471b1d8539eed62d85395a5ba582a53598a2aad2f63facc7d4584fd2ca5b16aba9f47101bbc6c6092e8adac266da35d1bbd9fa8fc8c99a6ea3a467b4da1c9894719b494dc55ccba5ac68da46c1969a3cc6f6495493354505366dbb32e96a3a37319a8972baa2cc56147d497e85991298aa4a714e59b04d91457e99a96a963329))
(br 55
(k 7 16 0x29ccb22cb12bc404891c54a6299a6095a3f4c5588fd314a21b45331848d4ad915a4b9364e89253d245b4d09d33438a94c1232a728838996a53046cabcc6294c5334d13047f71080d8cbba2b4f5148dcc66a49549a8898ab4955851f525fa0fa66a5ac5a949b27caf8cca40ed4b18e6b22d5a4b93a1c4ad4d85b5794e87)
(br 65
(k 8 16 0xc7cdd234cc48d3753ef64be668b14e1f8ce29eae18cc754e5e2bc8731c6399cd64bc5695f5712eab99d164bc991823065eaf15c27d5397a9c97b1c974b14f55d233395763c563d84fb175753d338ba6c1fca756545abac663ace22e9619a6093556adad1cc4b6c0499c66ee55d6352d77c789f26444a9cb113e5f1b47b1294fa9463b065e26299d9caba9662d2646282cbacf3156545535234cd4f8bc6c22c4f4b8bbb7ed1b1eb3d2d335789bac6af97a2ecb)
(br 50
(k 7 13 0xf69b31428ade18cb162932a914748e3650d164dacc428b668d96af31e8ba9c8da7c659162c45b1ac8b26c45e0d0e2cd1522a8e9a3a73f53219ab317559b04a709fc795e45932a9b88890855498262962631524d11254d54fda68d13344c95268a2c689c4d994898aaa9a98aa1c6c8b32e2e8d)
(br 45
(k 7 20 0x4c902ad2151545a963189e358e6498474db1c670aec6d6656a2e4c8d62b49d2cd16659fc22d5a4d93a8714b32e5e438cb4562ea9a9c30499a588b29d96af02c696a7a8eb348cce298d38af4ba18cd1fa4cac6364d8b3608f6659194c4d70c69b2524ca327d232955286350c8b08ba5a86cb5798f54d4e97)
(br 40 (k 7 17 0x931cc6713e4994f1b066922b34f9ae5395e2b526bd86c87126538ec5493a528c7599263f9ac2a481404712655a4e8438feb31b531689b252a2c264895693a224ad25552539ec5691231a2a4588b3f8ce8b8f64994ecb1226688925499549822554a538891f49527ca92951614f1b1d96768d8f22c4f0faa529d17658f697) (br 35 (k 7 13 0xa529c4ca2c8d8ec608ce9b1366b8fa539ec8bb2c208e2448872bccb1f98a1acdcb44fd4c898a328b15e4594b011c4458e32528e97cdc3fb2ca79489989991e3ca5d4ca9a1ca9a66a5a3665ddc57d1e9a1c454c94a732e2e8d) (br 30 (k 6 12 0x458ad4d926c708b569265493a6719a62901589b24e952871529f13a529667f2bc57a2ecb16652871214994591b52c361d8b12cca5215362544d92ab12a4f62a4af4859697) (br 25 (k 6 10 0x166639ae2a4ad2250f1b1666b08735c938d82e17c569b063a18a9166993041a4e24c90a60ac44ca96369709929ca54b95ecb) (br 20 (k 7 13 0x152954c4c540489072369163d9366308b1ecc61fdc5292ea3698a65c5c3ea028c916658f6991b25491b52ccb1f8ad3143627c6395eabd1ca5ddc45a975319645e0cc614a60922254af5498c3886cc514a4f95e254af5498a3fb88c516660a46d13f53225499304d9344ad454bab365225c9f29c53a669b18b1b32e2e8d) (br 15 (k 5 11 0xad439264f94f1b13e2cc931f4f77b2d66b14e4389f35d2c6b94e4fa6ccb) (br 10 (k 7 12 0x1823da1c5393e90d3462c5c62a64169121b4c6438cb8ba53552872d1165391246c763587119d3629ca92ccb5a36a5a1f062b2913048936432e9257aa69a12ad1314ad3f5322b233a024315a808e2912329b88cddd23988c735dec8ccb4b9aae6598e57d1e520b29b2631b22ccb15a549966b3162e8d) (k 8 17 0x3da1ccb1526c98b4d1b265c5c9298a992a61ecaf4388b1eccb4ca528bc648da864047ba9cb4152b34591b1d89f274a9358b119d3632c8b23615a8ba5a1f06112a52ccc12bc4395ea931468882344d93898a1b14e529522d095549826c91238996628fee215a91304a1ac456d6462b645698a5889b43a24428895069257aa69a2442447b568faa9254d12c429c9fc5a66578daa518258923750af21562689c48cb66522547d405193142149b59a4660b44458e26cca44a95afd4c89715a62a2ca70c52668691a669b054a9d6d9898b1b266cb8ba3443a9a8b962528b3315321164dd2ccb45e3253d4332d1754e5a0b)))))))))))))
(br 140
(br 75
(k 6 13 0x16b17b48c7752c6c9b32c29cf64d996a9296659364e8a5a3651555528b9771f063529bc4393226485459434dd1f26f290a2996585b5dabc528915147f296365da7c4c93a6293752c7f3f5524f95edf)
(br 60 (k 8 17 0x2a4bb254991ae63a949d12a48982498a54c90e45c874d93a56c9ba6d1b32d4e0e3714a487599fc48d4a538913646b98c5493a87106a4ca45dc5e5e4f14e10e6baa4952746ba948d9968ba9cbb9797c529a2608c6439764e9bc304895283ea95326688ba94876c9a24e93133527106870fa469fad7548a95dc7c6899a48871548a545cba338b32944892b297e8a92cd329f02648727d3a4a935668b3968dc9b90647e467f262fd54866ada370954ca52b360976df) (br 55 (k 6 10 0x2949b37c2454a448a52eca728dc432d06579be4d93e5d84f9065da94cd3054f2911a459764d94e87) (br 50 (k 7 15 0xdf41843a0d5e13a830d64cabe465123e578a9989364f97c235524ca2441a3e3f9ec469320f6caa2e409124ca0d524db04988448f72f4195e4fa9c14e579bf292243d9126360d5237caf2a5324e93e2a59a4bc9d1fc9f688911ec892658ab3) (br 45 (k 6 14 0x46d06a51121061fdc48d9972945d4a4c841a9d3a2649d5d8c1265672f09b2ec8d9367f35cc75290e2953a59c7c6584699644b04d13365211ac132d0e4cabc132af6098a4d976df) (br 40 (k 8 16 0x1a2b30c2c1224599122ed0e2ec3456644a65254b66e2eca52bc9391e9c2cc894c4a5ab957cc8722a49e46c3b2eccb538b3364a929cf615ec548dc497a3e6f898cbc9f5fd1f37e961672f2629f47ee62bca523e8d8f6b337e464966f2908ecbcdf47e6e2ccdfa5e0c255525294f1712321c62a1a5f35c359fd1f54848aa51207143b1e6b8fe2e29d4b4cd6faa6621648560897922279dc5f1167f528852647122442a822ea2ea54f84f1fc9f538bb32c47ce2428cd405be65dc44597665ca55e83) (br 35 (k 6 11 0x2945390e29d328bcbc1dd5225e279dc5f5294e8311fb8a2e29ca547d338f106539667f2524cabc2e28d548a9608af225321328345d3a4d823553234c4c15d86091238ca566df) (br 30 (k 6 12 0xbb32c60887598a960d294494b4b182b8b062cc893053294cdc579324dae2528a52be53230a591c5c6f83fa3ea926e462a6624484f4f8999fa40aa45d6087710a4c9fc9f52824d82872ae1cca55e83) (k 8 17 0x1323898a68acc89166499365d95ec115e47e52c1a945d9962cc8ea94891b23fb8868acc8915e5d90ac14c95351d2d496524bda347cdfc1cdd171264d97657844aa4bb2bee25289f2cd1f2bc5499adf948bb8bc8c4bd1f4c42048d3ba628f9ec4287d3444d46902c107f46a25520a96f97c54c7cc71fd3a23e1789e7717cada36979fd4a2244f22e7ea52a54f81f89e3fcbc9f53852a466f98244ca45da468757a0c5498a608f644a462a4a529c9f418a9254d9344c5264ada62bba0d23b884fa672a18f1c5634183e4c66e59cbc4c9671f37f064bcaf47cdf19a52a5b3714e17c895793e6fa0c7e99b239484198e3f9eccb22c9b27c6393ebb29e2e2903fb44358fe57aa566448a92449326cbb2bd82252851c4c132d83529712946f95f2991a2e112a92bc1fc815495e2eb04a73061772f949964ca950633)))))))))
(br 145
(br 75
(k 7 12 0x7e9236b2764d9ec531455da96b59ae9dd0c4d94a23e87589bc1ed52599fc54966344995da7c112c53f5624e9326093e3f55252b7c52d1fa19be07e7111299214df458360b66cd2c42a524cdac569d862d0d76af)
(br 60
(k 7 20 0x3352d1b84abd8994ecfea913144d7f4fa5e6f93b8fbf4978a56fc9c2765e8f8fe6f821da244ab49d3349110e6fb04a52a4d923e6f86c4a9364e97652952bc9b22db885699a4e9b252953711f8ad49492b45010fe6fe9d320fa359ae9f1fc7ea871f37e761b2549fa9f1bd1f37e5227d1f37e2e8d)
(br 55 (k 5 11 0x294b13bc6d1f1fc9f2bcdf3168dcbc6c89b112ad2bd0e10f1f37c9f94857b0471274d13647e8d) (br 50 (k 7 16 0x1fc14d1b4f8ee33a5e17c8b0ec6b46dbe3fa2a448f6a93043589645abcb103d90a7f35cdf5493229ac7a6e6f912a94f9364e8a92649b6085f122449fcdf27c871fa9923e98ca56621c59b7d2f5884399a6c98a8b1bf3b16b3f4a21f9329492d5e8d) (br 45 (k 6 12 0x3048946932ad2ccbf94bab9361fcd74ed77a1c7c9da524c8ad976a5dfd9f1f9571594b1ad3b299772525da643fa1abc2551726529225620fa8d6094adf0994684c9624ea350f2f) (br 40 (k 8 18 0x4f19ce331345252553a9699a56aa49da367f016a74cd4b5522ec952448512d5e56b146fa023fa5f272aa314ad294913652998a024c5554ee3efd0b33b90e2ec8b31c1162bb588ba18734eca71f1764588b20c56299018da778f4f8ce2a4549b31f278cbb668735c2b4d61dab6458992146d3f5769fbf94b31ca58f69dc7cbe2b4d92a4a51dc8089252902449226c9529fb78fe112549b3711767ea665e315be5ad29264549b28b099365175b132bb4ed5e8d) (br 35 (k 6 12 0xa60775da97572ef6b14d4346c7c459769d83f21c5341abcaa8fa2ce4a294c198b7c0d13f51a994b4a5b8b2b2f) (br 30 (k 7 13 0xb189b145295e97b443f9be97d54578ce3d9be97cc4316964da771f1523f93645d8b2525e4dc04549b22c49995ea93650e3651f2bcdf0d84a9a2a95e4d9168d91b2873142db891f27cdf2be761772544cc53f48fb45014c8a91526cc7c7f37e2e47cababc4f1ed1537e528d) (br 25 (k 6 10 0xc53f49b2ae298ce8d9be97d543698247d4b4125e6f9632d2de978366f8762652945c962a4c1294b3358df27caf5d9368d) (k 8 19 0x18a93936870fd174ed2909b27caf43880a947e2953247e7647e2f4113e6f8af37e622a4b14be4a80a532d15e5d83f0bbd98bbcba4f2f37c7f10629abd0e4d9263049112442aea41aa4d92bc568672157657a6447d0e579be1b1526c8af4c8b4549b2578a2a876b56d4b46c6b906bb203991ed154c8fee256c8518e3fb1e43c7c9ba876f51c1387ea390e5dabc92912df102249226c9522ecfd44d329fa696b50c4c90e9f23e7f13edf2be7646c8514a6b9669f4c4a19fb1f099215165da76af37e521dc8715256a7c56d1b216fec7a3e7f18adf8ba34579be9793e23ea91f89f37cb18b8fd948529fcdf27d014c8d13f40fd8f8fade6f83f2655ea387ea64914fd34349b254a8e37caf27c7e2ecaf2a533711be2653e57cec2ed3b5793e544fd8f9bf290ee4f8a9484fe6fc5d1a29))))))))))
(br 150
(br 65 (k 6 10 0x8914a448913daa4549126594a3db6437d4a3d901a6a2b292fe29a36658712153b32d5e3f93e3d9be97) (br 60 (k 6 11 0x13b4953144c89a2b2945c5993b45d4a98ccc2cca527d224484fcc4b368904689b51d0bb2c4b32b86f8deb1254d136a3a97) (br 55 (k 6 10 0xa7112349b2a507e7b252ac8f6449b34d0b1315b234cc5150fe2c4d227cdf948b11fc911be459366593e5db151218aaf2c4a527db297) (k 8 19 0x4bc7f37cb311224533549b21b53334653371961beb127c851b2c79be1c448af54889295b25351594d2c68652aca726ca3a629521a2489b2a5314a92ccfe276a1a368bd3cbe112b129ccd294a9176c5476de2153e0e2bb52c49ce28b1fa44a4248a141687e9490ecb57894ac426d5158a24a96fa5c549b24485a2973b1f8a9438af1fcdfa688acbc7f2bcdf948df8b9430fc38996af1fc7b11254b7d2e4715237c6ca533721857aa489366963658e2a50a15e3f93e3d9be4306c922af17cfd659bf4b0c52bc9154913612152e5110a3895a658a5334c526cb32b4fe0ad8bd3cbe133a18a6ab9c4a3b06cb2b55e224d99782a2894a52eb16f96c629a258912263332bd526c842ac4b32a422c5b3883f15c5d21d9642abc599fc5a5994e52958952df27d2e65))))
(br 163 (k 6 12 0x54c6c46d434a47b5885147529529bc458b6314a965a86af2366285494a59c6d222953526b4b2da72a2aa290b7c529528da96459769f) (br 181 (k 6 11 0x6f1fd6d1c4bd9b2a924238d0d351f43f93e57a3ed12da5151552e8652d529ac941b5be8fa42ad9664f82b214cb578d954976c5) (br 169 (k 6 13 0x6ca428b1ec485bea18f6b1cec5650ec7898b04d11db264191622d524ed4a53b2c37d1f2d9974b23ea793e53e42bb) (br 199 (k 5 12 0x46ca59671f5cc8d99616254c6ccb8fced7f53c7f56c9dabc9f) (k 8 20 0x11f2c42c49b294a79d8af29ca528a523b68c629b2314a22951f1f9dc6f8b7a9aa7c6c5b294bb2bef626b1b64f46630bb4a5626ca2c2c4a905b65afeaf1fef61391f2bca945a1c45acc57afe3fa3e1624d8ec8b379665711f32cde3f9bea58cb37c9da963f3b8a532cbb2a51659efc33a3650d769f6cc4ec3fa1893dec8b1dd9626cc51229caa551485be4f87fbfe9c1dc7e459663645294e57d9da307e771292ecaf366f6d198c8b3783f8da90b7d7fd393f9b))))))))))))
(br 88
(br 95
(k 8 16 0x4851b233f491b64c708b31d3b49646c51334958a53a7c6c8932ac9f7eaa2a198e5489f1bd176294331c4fb16769118a166ab45d2324c4e91adf2760b2449eca98bb1523270df4964631c974f8fd0ea37a7622d3ec548c745d8929836298e8098c4b3651612c5b1be63a2d260936f8de89304d955abc256829988f1ee2e46d4e2848988daaa3e4a942931428fa63170a9286624ac8dbea50c6378308a67b9da8e4f93b49956129918deada767b2765b0debb12248d0f49c8659aae4aa7844aae662ec9723c33895398f24292e908979d9227b11e4895e6f1472da4c8ea5a46a6a54aadbed7)
(br 96
(k 8 18 0x37c2bcbb37a4a4ca1c315014c84aa34c54c5be166638afbdab6c7889404adaea364a23446b7eaa8b84ad24a49345949531a08b326cc70c531936af45cca21cdf46d2f23c93136af15ec72ecde224df31cf20bb57cc53789e979264792ed745c8d9fac70c2498bb37abd072306f264b5a2e8f4da2618454c946f5784d98a549943d13631952792028d08f4bc6f928c557e2e4cc8c98a1b416687e91a4da26ad2bd0d6c9255053715f5511d449529acc4175374da6a5491aaac05beab04cc995995e9b46c7ba3851daca9d2d1b978991665798f259188d4d4ad11254932c53655626c62b362f0f)
(br 99
(br 130 (k 7 16 0x276918b65da36d724450abcb68cacd14b2eeda9ba9294cc424e765b49991a2f972922b555b4a526ce246c8d9265ae488a16695f7b15aaa94241cb3868aa434c75111b6ba769883ca53312b59a4053157cd4fd) (k 8 20 0x2968b876bd8b63da768db14fd26292a8649a264362e4950d97a0e23c6f35c5bcbe4a8de9795ecda2c8f91689dac6ba266694abb10e2f95f3b131af9ae97c6e465b49529c366469294ed714f1311791a44afaa8334af1e89daa76f57cafa291d4a88797c8e9621a689e4d90d98f8de31495b795e2665f23a08872bc62a4b2f09535c4fafa3e9795f239ba3448d5e4389348c9f2647521c3ba5821e468bc5866a645994a8745ed610c42a957748d079d86d334a5246b38d827e4683966cd294d75da8448a3a4a9ae18acd474d78d84bd236b99a8e9eed64d5513f4c52464396c6694aa7a3b1ba583c94246a3aa5072a094eaf245170f))
(br 93
(k 8 14 0x11f48c47d468723c9f11a4b9432706f918abc8e3e4f94313096a1a712148f4b90623d42af20a8f8be47c37cb41be7705438d114d251bc1be82a11a24c8df059793b21c955350113611e5b1b51a93952d111d50a025685f59a645474696abaab86f23caf0eef659c964649413a64319bd56d70af26d4282828cf6438ac953491c4d1496468d246a111eab6bb7c11e4fc8c91d2d3750901344126924ca2ea146850499494db23092a826d91d2c46d0e3d93f3707b91a6e5b4b8b3106598ab352b44ca6c50a360a1793c8d255e729496c9ca52379685091e3b9546323556cd)
(br 104 (br 135 (k 6 11 0x894a49d03dacc9f4d92f53cc48bd3c50ca94d62ea9b0e50e5e15b57d36870794d8ca4b98a9f59b34379065654f458b64dabc8d94351443accaf91aa6d7) (br 130 (k 8 17 0x4a4d90975485191f1752d434dd1f27c9348d373125e8bd3c364a91176fa3e9b5189f2954f3b0a54d816cf636a0e4b9e483a65292a54e25f352349b26649aa49f59b3418e4622d264fa6a20c8b25d5248c54cc5fa11f2327d36af0af28e76c5ad64ec964bcb64beb648e364ed5b16c91c6ca1ded1a14625ca346a073b12f47cf76b25e81d6ebe47d3756d2f16c97c6e6a2762653ecd08f89e7b9da4647a5caf28d36d7) (k 8 17 0x42952a544c733344ec8f4bd4649b5c8ba6c43acc3d89f5995e52a0e4c507107438b75b06f4fc4d172565a15ea752495aaa8428e5e43a2e499364f95e831664d83c9129ccb5434b1467e90315262a6a908b67eb7c4f1162d8df3da369306c9473b1ee0ea9857cee2693a1c1ec8b89a369f037a6d46479be4fc5e5a24cb327e96971164d8f616f13d1f4852e7b0f6a71bea7a3e21d53294dea32be76136cd2b4fd0fd5196635ca5334f645a5c50aa6834f8cd0af6291a7ea865f370378a96f89e16d1e8fa5c2a49b418d92a52e9f6b89b334d71369716c6512e25d0e4c9e48f93e6f932a159821c937e87a3699a11e6341a2d3b1064ca6c18d2e4396c419366f0832d9944ca764da855f23))) (br 108 (k 0 0 0x0) (br 107 (k 8 18 0x5a483a655909da469b25ce29386fa6c8549c8dac93329d4349e7254a533121e2466d0da4690a7b0b6a0a1e9741d434903c8d29cd05333791b26c972ad4e284972ad372f7056fc041e5294b5692684d9e527234a94a4ca25f2d43c4789f232c92f43c4c9521d89f2338c9426e999bd2529c994d8e293ab425e5a46d2f82c344e4994b8df51846c4f4bcb53727625d4d0e5043d8998da5d3e2865e1391bc993d8b626edf23d4326636971529b136af91891a829bccc28c97486b2a49532512e4790a579bc9ba4699558ab46d2f87b142349721e4faae4a27e662ac9f538559264fc0492a0a6513e55a85beb3) (br 111 (k 7 16 0x12ea72cd231bc4cab248d0747d13a49172ac8bc9c1e692b4cd662a11660ab98871509675f6959745d894d8a4c152d236da234ab25d52505374b64f0104b4b28ba6d8b25eb322e8f5587191c9412257a7c8745d2e0894eca94babcb39185783f21d172659a7ea7c43a5e8ba8d42c5) (br 102 (k 8 20 0x2b73182a6e56d0796a1f2f026ce3312850143539264a98295b87c5ca2b0e8195ba78a541d4b4dd2d97cec56849eb72f11654922be913b4a0a8f1314dd369a9530f3d94f15a62c3c8fa684d9bd3322ca7116c7a664ce5e7713253c3ca5a0a54e1e8f8392f43c8095a62887a488b92a2683a3e4615a80a1a629bc26d222da3c4d8ee3191e5398a4cc3d2eab1065494215a06d194f66f1846741d424c91e869229b11636b1462a1a8089aa925d569f12e2d8ab08f55c94559267725c9f298ad12d998761964a2c98a3143c88e62a3d5aab0e262a344383d95a9b4fa84c212691a345b12f43a840ce4295a8749e5e21c7eab2462d9569723d161018786324d432f08f93aac9f53acc0e645c96465390e49880c8c8724c499a44992f391164baa4e209245d24416673921b29428898ab8392ea143532af) (k 7 14 0x132378f68b86f4da5c97a2ea11370f08b495331166f2d692d7c5b26d3b9184b12e46a2ca316c8f438419428b12c9b4fabc838da5192e2b4a32c91254887d3cb5ccd252a444a3c9b91e86bf49ca06a357845a7d4f23c0892550a5191f6b4588528c8f41e6692abe261bd0f2248f1fa4caa4af4daac4789f4b92707b548da4ca6d56b3))))))))))
(br 79 (k 6 12 0x1426888cb44d92854ec711a458df2b59aaf2a41128d689b2b31426b91254afc6faec2845d2644caec911422994eb32b59a5f9b2ab) (br 76 (k 7 18 0x3e8cb4a61acd24426d9aad35cd919a579526faecb307e936ad4658e5195654821b2f464deaca764b956cb579be6c9ae31cad2a5a2284d12ad660319f50d8c9fa4db5cdf13654a3257b2d7631c710a2b6b512ef798ca1a8aa8457af28a95250906d114e419794e4e24dab59aa5) (br 82 (br 104 (k 5 9 0x12729464a1119125296691965abca906391b69348cd94ab414f292a44d2251ab3) (br 108 (k 3 4 0xab4648cb1cb3) (br 84 (k 5 10 0x25c37e76a79564c646bf2bcb326280a1a65aec38a328b916cd) (k 8 20 0x1766b99a639a4a8a8759087afa869aca519061af861b6a863fb62436a21851554492434639fc9b50d353f48692672069125794054566abcb32ecbf10a9ab3234892a2b1c8b8fb630478f642892cd99a6f590bf31c693089b31282ae94ed78ca845595a63a6a8c8ad35cb31d4bb119808eac7509e437ca35f850b2d2324d5e569663f42d94650b2d76404a315a37ca380aedae8911a7e9192cc9729c46aad9a0d27f5695e11b6fafdae1e44694f294658e91)))) (k 7 16 0x4ec8aabc23d314349ba1a7d5491541d312054216d80a92a91946fa5f1943446a856620e8a92ea908f8388f91a2aa157b345456d4d59a599fa46ab40a93dced9a57afcbb04651a40a844da44ad66b5cd9)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, true), (114, false), (135, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 115 = 1 := hmem (115, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, true), (127, false), (136, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3.main
