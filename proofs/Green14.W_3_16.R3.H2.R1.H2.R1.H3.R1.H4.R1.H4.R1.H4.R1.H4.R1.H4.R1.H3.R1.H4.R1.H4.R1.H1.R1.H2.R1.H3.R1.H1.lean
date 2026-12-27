import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3.R1.H1` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1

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
    ClosedState 114 238 (0xa0028000000000000000000000000000, 0x107c0000000000000000000000000000) ∧
    ClosedState 114 238 (0x20028000000000000000000000000000, 0x907c0000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 89
(br 102
(br 94 (k 5 8 0x43d2b464609223a91968a230d0b92862286b5441d6751d3748a6b05) (br 106 (k 7 13 0x425192c484c151105988a46165118ca1a4bcac589122545921572224b52748124c971d25618e228ea328a90986c3caa92b455118ca7a44485869d44248ea1a7fa89255252b4bd1a474a16995725d4744449c951d27f2f28a50a232b43e3210a4998c7527e92a8a9ea2b3b93c044061249942ad) (br 82 (k 7 12 0x115414a09419391a6992748d1d43d2b688d350c242467516612a9047ab6126eac46143b24da23c92b51d07549424e54543d1548c448aa4a11b254ad1dafa124b545494a4c5484c34b125aa4c764e4943bcbd2b08f4721a57c9d5301) (br 103 (k 6 12 0xa128f19273110eaa3857222a751e562e63a4dd5756d2126f534ae1e24d5b091354ae2254a12dd14288c34465154851a4948558a2249519455394b496ac7672be88cdd4782a3b01) (k 8 20 0x4b417269206931d4d4524d3051494b94e4a8fd570b19a60a9acec1e4b98092784a3282a6a851472394e83891c490f406ca4dca725e82545354663a97c443fa4e8387f53a8499a428e88e9190f383968c588ae275116a490a88942ab1554f4ea23d5b3b848149348ef19604a14452d2cce55525b1d12116e3242a22912b60a4251143d1d1414464a8e93f3455d4860b1923b5f0ea42a428e92d55e4b2724a485114660aa980911405056eac4969019d9ba23c80cee22446be23301474918289713c0be4314d2e3449712c539ba4e45a0e539a410cb14ba0e538fc478f64594e2452e8514e27a85568d2026ea224049ca44ad8290151e762a4bdae691a7e9723a58c9ca706f51d3f4b8fe8b4ed5693)))))
(br 110
(br 130 (k 6 15 0x1e4b192a1a919a280a3b514a4a92468e93b4519e123495a5a24765228501244809233388c5492a3a316464a525152c59fc24244b140511679474fd1d4bda739) (br 88 (k 6 15 0x12f4d52b9caa248983110d331535654cf2acbd88cb49698254ca5271824ea5b2548c34e5aa89395252b6093948c753f) (br 81 (k 6 11 0xa12a450a12ae95286a7ed3202b50ea529325b93eb909984a2a868852662248952c517250922a296abd) (br 74 (k 6 12 0x18a4da449911d679ab012228692d49d234550d15480a6d6e5eb04a918a2a52726c3aadd8249d0d6995709) (br 151 (k 5 8 0x9ca5b1d1278ec8c94c3d252a22e85bb4cc12467227486b04a196c444756e43d11475ab01) (br 60 (br 179 (k 4 7 0x4552b4b529424a9a8ea7a571d25a8aa7b11) (k 8 19 0x10962d2b4dc446728aa5a849154b4b518a7e54d6424da2445225488f2a4a72448123493222bd27c93aaeb7ac8cc68a5a4448d4d51d80a52849225487b1d48d24c88af449adc1b96e9fac93c4e63a92893c062a4e5294b4a9868c534cd18493b8891d4b529494a3c44a94267bbb2229491d8092984952277534352b4d495a6b7b4fca90bd34cb72a4c5b890fc39012dd8249cffbb1119b86eab8ee9396e4f1224091a499115e93e5b8ceb3ad12d88939809528483f98c75264cf2028e95ab71096897269a7c4b622869a2bdace7c445a2849094c9225493b2ae9588ea394ecf21288a649da462665656adc8897268a7c88af6b39121268a1a4a51d8092d889278a91d4a52d495112a5099ee0c8891147602849521aa62a6a75152539ec8d27e9da4c60a2299266ab86e24cfeb71a29f12d88a1a68af6b375)) (k 4 9 0x1154ad234b5294951d0918aa7296c44a9)))))))
(br 128 (br 96 (k 6 11 0x23ad52b411a75264796a96e56cbc21f112144da4ca16a93256a541b92e5392d1d56f212ba4ce3a96a424850f4755ab1) (k 8 20 0x5a9338e89f2dc9f3d23b2f15786a6a8a9354351d2ad6b2126ea98ab9d89dc84a54451d99849932772ac974dd0d2967e4dd3f4ce2b0508e95b2182aae9cac487a7e12a99284d1a29254644ee329fa6e99a6295a4e92a1e9d23292a0a869549d9846d9c893a4a8cd5d050b6bda4c8ca0aa112f4153d8ca673b5a83aa8449cee4b96e9bb2249d1d495534e50f4df0615b3dba937b39e49d85a3a8bb4ca8c99a328ec162a24e2763292a3ab127649a54a4a1a4ed6e5da8e12d50b542451c551d6aa5ab9)) (br 104 (k 8 20 0x27e87a129cc3511079525394462a98a3a949118ca1253d4707993a8e4b9233bb5e23a9e7115b4ac473885c3b17a49a225f093444be49d4725d1fa386cf41272ddab154267b6718a8e89daf62a43d2b17a6296a14db4b68ec5ba4fa30972de6687a5693dfc2aabd9396e4bd6c939394ad6e4b97e1a088a929f46926444515b8f2c5436132128a354a59c91d9093f4e5614f52b24ea3db49396e3b0ae938ee34d6e5f24e22e8fa32ae9396ea3d6e1b2f093a573d84a320da56c25aa0da87c25218e97ab1176569194756a177234651da8923293191a657c451da289dcdd5b26e9da477f091a48bf5525e9b937a4c7427cb19baee424fcab1569fe1c99c1c7714999a46b71294867767111449114c96544652474bb614d5a4cde2a5bc7759c15b353562a2b642949498ecdd4716e5253b9bc8c4ba6ea3cfe1305) (br 130 (k 7 14 0x11d21b1126ea3a769fc249da3a91a5e86c6424e4227656c85224b5512c521549214ca2a153214b51588921456324853b2435b153351632937b9bd4c9dd3c96a774726f2326e28d2ea3cfe12c52ac6a94a55ad41633f8ca2211548c452d13741e4296ac58abd) (k 8 17 0x1365daa49ca642830f2ed2b97b044352f6092f2a6aca7a97ccc9e9334ee5e7f25e33d5d4d4bd58da495a6a5ea76a396897aeeae4745eaec9fa885892a51a7b2b51d330c62c70e99cbc4b66b3b9c8a4b068a25e58a7a4716251a9c4de56771729787c442ec7560aa24ec61888e2348f2549322544a95a4daa4124f2990b25d92b39936c115a4c8ad54949609044d879234ad548cc43c4b1549b5495a34c6f6093eb206ea3a0e4f92b5b87353a56ce2744f8ea5691db38994ef3e6d13f1f4ea264758e9765b1277b27e56d5c3a99e4cc3d622ec9f098cb446c46569f9d43a95b3b5349951c248ca128891927f09445462e8a14451d2b67b15))))))
(br 94
(br 130
(br 150 (k 6 11 0x18aa918b112c5492222c52f54a2b294c44c4cf45622d5071205114858a2e30d485691b4a5b68c5434b19aa8648ea2d9) (br 138 (k 8 18 0x2468e84fc8c4cd455d9af3527b1da4891d26e2135a4c8d0728733b485c57fa4af32341d37292bcc76c24dd454fd3b4d642276d3276b7988bb16138afea4a6e419ba9f27e4fc6bd0e924ff3b771a65bd94a1a66a8c7652d12a60a755e9343314b7918314b791d266e4dd694ce3a5c51dac8d326e9fa8777286a2eb4629a79b122a291565476520e28e9a2a9d0c9db4c8eade624dd334ecd3292c590b249aaae1424c9a5ad5848d27cd59f85eeeec7abeab9559fabb234f5314d6864d60e1076898a9f23565356771916326b3b2774f41d3ea991a6a8a113e991aabb18a5ba4462abea9b2667110a4a7a9da7e2464690a7c932529e95599a7691abc94a2290a8d8a13e6b97631b444f9aec513edd9a929584559aed1a18c4aae90cfd354f5071a29ea6b432433b35632d9) (br 144 (k 8 16 0x2bd1d33c5d9264faa267a34ad97b27e4613f770fe6267adc5a8861a8a22f99f3512f98a7613ed75567e83b4c9fa771909f918899899e2b48b13b4fc8b1851236a7ca3698a8cc549495524c54b5152541d3b2a33f8cb2427699a6e9fa245dc8c5dc1d3e2449fa0ed34993f48c9bc1d5e20c87678488872333caf5b8b5cfd3b51b141131934d924653534dae8eb348c98a548863c9162ec8c98ad711a5498a892aeb59467e2333f368a2a77191764fafe8d4d4a91766bb16460c951b14a94660ed9) (k 8 17 0xa91523c9226c8a92d453e0ed986ca429547376232f10250957a8962545a22ee9bdd49dc1d4f948c92c4d534663230cfa8952668a9334b50cda4d4559649622a4b1214c92d652324d5544b598c944c5a266c745a8a715248c1cdd6c9510be6b5771a88636b64c5324518995385ad8499354da4ec632186d28869335132f1b25098a68a0e67cd456c9fa88b52a4a3d1571555aa68cc6329b835d1a3898ad91616ca5f35284a92c4a898a6897699a7ab8942549634905ee8699d268a9eabe5498ac909327dae545935852f53aae29edf190ad13ec99b84fb254e27ca72edaf29918b08a3a4595336a22ee97d4632c918ab1147544c95496b291ba1775164cc64b3f))))
(br 110
(br 136 (k 7 13 0x495374accf2af3312b4a51a52a6a28d8a26a7920ca72448b23c9387b645b9a687b04284892bcb73c88b0b75195e795c854d4b1732f2a8c73513b4bd2b519570b146c56c92b54d0a2dcd360cb4b3aee98aae1b251a7d57324919d89123a48cf49aa8e6e28ca9d666715) (k 8 20 0x12f49d0f24ea29421b34d5567e549823666691d446caa260a7e99951306474924e123ac9ab81a4949b89334dec2508875c95958582a893348da315127345b33d1232564fa1f596c9425490fa487143c81087d9e929eb462b3510f6c94254992608c9364c11594d572a3153649b33d8a963311594c40e361146b252d61a8a6260c35b25097258cb44fd3343db236489324a1c096756489264a1346a24bc89264a13456a20427ec297aa4892865a2d58250cc943c304f359192a89029893250972a38aa7a58ca4948acb253d4a62a60963250949325a95a6996e79156569acb125582085cad5398cb5155c8a2d25311514c6931512a9796e55b059216a87d445a8da94d149396e6995687b049327a5d5334ac55a31d))
(br 108 (br 136 (k 7 18 0x535350a554907629474be1620e9598298d1d4d4ed2f8c84a99a97a966b2d15d59d534d65b5726a60845ae2b3c1d4d3053596d2d51083a6260aa6a7a6697c353596d144f4a93154a27abacd4d54b662449830f0c52269a4dca942e0e60c844f561345319a89dabca3629295152d4c61715) (br 134 (br 81 (k 6 12 0x49c9d8755c499dca728e9390e3b8fa5682f95c8724d4f312ca4693eaf92753d3357d47cdb9650c8751c9f85929487062445f49c1cb1af60a7b0923635567e4c686a7a6715) (k 8 19 0x4784f2724e979bc4fd2b938c1b399c10c8b8a88b5ee462a512870e62f9122a645cc5615467a1e4c1b385f10679a58449ccab0ce5e0f297c9c97c648d2a6422a22f98c2c9f4194594d4c6732ad2a28e95d849aa4697c6420d2bb08c45124e969532111290ab691d459a0792148b21c544ea245f43a9c1830f2b48353a4c4388748e32979159a8895491a2352f25f3105621c87231528591a89217155597b15246a9d26d709523e4e20d8a21c6aa5e43c9c98cd497c6443a354e2352f54847a54a929d6a1532f23556bb176568832b4bb8a92295a622aab1d6ca1a66958af7f123490e246a548c91a54a9d12252aaa0c22e42949a298ab49111abb8388c91abb244ad60abc274bb22c31642233212452a35839332b29895948d24234f243d6c3c90e8329c48a55122933d1ad6752cbfa93212932f2cea5a5e90a9ca29f)) (br 144 (k 7 13 0x4c49fae69d95cb0a925ca7a8d2626905cafb555c4c99fa8a49e629dc2c23479518bb27d5ec515924cf22891a5acd416a579474d668448c536d34c129b31217079685ad0ba6a473f4c53b8a834d353b9e94b4ec6baab3f4b66b19) (k 8 19 0x5242352a9aae238ad23e97262a04146c557e6642ee29b93f93a4466b4449c8d42d2a3e95a68b04315274b67eb38b92066a314b934693610a4d0d534d6b24d5279ecc4839625258298a6a4bccd167a399a5865f2d57466d3497abe91a9b3d15b97acf359f8579766b9573fab8aab553d18298cb6a2081a6a62609aab2a56a4cb49facaa6a773d1435367f35a584b59ac4a7a9acfe8a15e5194f4d2c4b2a5f2d314aea7eb3cf42ed4e4392651b564e26b31224c1878234d5939619ad9d232633d0a348b362b19062cfca6a774b5167a9aa1e2c46d53551969822870b43d3b53caaa9262d6448ae23090298a8e2b29)))) (br 106 (k 7 15 0x454b90a4cf5318ab44b11825a5515a853c9d9a5193133cb5304cd87850c1ccf14b54cc4c196827d0f2aae635a8531204892e4c110f9eb462b190839835947531092cdb48bbab90d51841aa4952e45dac4a11224a93a60adc3197639a9c98a7ca3998894b519a284f94f6928a96cc492a5668b049a9351cd4ecf87879304d1146b92262b11) (k 8 17 0x12287aa51d1154cd234bd1d559ae699462854e29cd733ca324aa934e42c916554839a9cd30a7a4aad92c14d464a4249d3f50d6b51d234d6ee62535859233065e49e3b1914b85a5e4d4a999a431109999f354f6426698241d2f19b33a289f33e1e484792449d2d452b34289218389d6798252e4426b91559a64999e5a96e2dd325297c5a894cbd51608b2e3497e6c9ea7e2fd5642444a6a2321a288caacaf66d6c5aa8aa894543843304cf17e42214b5ac893264a566db45452993a66153cdb62224fa28adf3311d48e4f4590dfe1a15b1c67ea2a6321262a989ab0a42a890b54cbe38b233d33407d2ab13214f4cd9b94926ea4c84a4cf4cd9989f9d89f4ed3185c462ad1)))))
(br 144
(br 108
(br 88 (k 5 9 0x9ab3466a5a4ac6511192464712a4faae8a93459a9691b05) (br 100 (k 8 18 0x212bb27ea93061a9521a6091b550ac8d284a544a9d57655d3421a2ea549f5d95654d149384ae251954cf4254655d9ae539827d27a369828508b4da62868ab28d0185a4e549159ea12ad322208ca2c91240a02576329890713255a9a94cfc4a67e310a91fc8db68a32ae168c90c1374d2ac994a89f2099c939e45591ac1869274367ab55445596a29b3f4bc2556b3b8c8b5435365244ac35530510d4553e0aa9f5494227e86a129f5695106f4d8314fcfc7942576176951dc2b53d27e7ea951b1420b3f41c4350541d3d9f90ea35489523c8d21a54a8d6a49c4296b1912a50c2c4353d4167e91aa556cd) (k 8 17 0x1094d48695a9aacaa68a78293522a2eca423daf0568ad45dd574cd3722c87257232031514447a5d9aaf2ba9e91a96a1a1a451b5c8f5a9094355abb2028ca6a888535114aa34858a911969354b5590ea68c55295a88d4a55ab908d29e1a96a22a095ac11159493729ad722b018284dd23bfb52cdae3054645567f152769b87d51509b893328d7bcd93b4dd71c694d5d497c46aa95abc9497182a3288aa494a6a25d32369121069fa362a86ab58a538b6a324dc14416a2b6a6457aa53d4d52d14236a7a9aa5a9504adb51a2566a8cc544fe0e1b88e2b88d12c449f4af9b90e37b144fd2336a6259e2a9b93748e0eb55d88d425110fa12f4d125114683395e8d62c5441e228ccb425c8d4566a94ad4809352468d8aab5729f)))
(br 128
(br 102 (k 7 13 0x256af23cb929cbb90e53aac93a1667c74a915e568ab2b59f05056c15594748b6988b4753d93a168c8578da99c944954e47c1552133699528cc1559475a2b113b3b8ce5690e9589dcfc874554d518c12554d28454ced4e2853b1164aa1556c9) (br 96 (k 6 12 0x17650b24468a11f4696496552d5594c3433cab86c752d494b123a948a764962ad11d2649db252a475a2b5) (k 8 20 0x4142660ab74749f2ac82a3abb4348d02ed0a849752a368ab29cfa9e84ad5e4a4147d8e91a86b242dd0d82a842d267ade0a5d95d0774a9430d64aa410b155b9272dd575cd3b19e22e2a82a85925da5aad0ad11a56a3ad133e0a9ea4a96ac4156499ec8925cfa4a55d5f51a3695aaa8ad4a68a9ea1a8aa3a28c8f26d1533c4c5454553d476ca852ba56915a2a7a4fe4b3b6494296ad45a842c54a12d5928ea5ab9)))
(br 130 (br 102 (k 6 11 0x2b444942568af62a321ae45a3a56b4caf688a4a4b3934552b1119436720c6a92c50d56891436aa8eb3c1f50d2b5524bd3b8c9a6c9) (br 100 (k 7 14 0x214a91d519054a56da2ca8557632699b42ee32b694e254bb29ea26992f25f3b5bd3488c344c50a69c749da222c54246441a4a2f92ab716eb104ad6872ce96294abaa9429f42a2849dd6e1dca3549765362243542c51a66791e518338f29f9f46d5351d4286a57f3edb420e74a9afe9cd3442a4a9cd7676b50fa28ae654a765b9a6628a94fd0922d42ad) (br 90 (k 5 10 0x1529f264ad13e4cb5cbb4744ed374f8ad2549da7caeac4ab6b89f2ad764dd298eb4539) (br 98 (k 7 20 0x5b52d1f51d2b4912a4af28c4b55d4752e488689625093641a2448ca51927f095788eac546285095d95a106af4447754a7c20ebb509a25195a28d628d00e62b9b52e578fa9f2451d588b1434955194213f092455a1229f54a4c4fa644f8f63b8c614288c5488d6e6e2af3753d4d4cd354b6461275b48e5e35cad9dadc3450d15ea956911aaa3acf) (k 6 12 0x13f48e0e4766e43a7cad054976853ea3a46849b4d5ab113e318ee0fa8e95b152aea8d6caba93319b8aad351d2b4a6a1a56cc65e0ec4995e9f68c6323a6b9de462b4d79dadc2dd5a58a3acf))))) (k 8 16 0x649565d95e60ccd0742c64ced3726a2a4b12ecd32be7a4cd3b4ae9ac50a7a6eb0cce2b1d1828d1a657956cd16e4f94264982558c155545136a15d91d5785f1c4fa252b733caf4284a54283093419a4af21471569293256a292b9ae2991831d157110a312aaba48ab34ca3152a7508d328e22c966c349280924c982955095ac986a5a4ec46a772944494c7494a3a88b3c152d7234ad43e6a444ad8eac49f8a3ab867cf54550a7641ccf88b258a44491a1c918a73ae0c3152554dc53b172509824688b344a958a228eaacaa96262a6458a3a508ad409254d4ad54a1acf2ca8ea1a4ee4aaab259b09))))
(br 104
(br 147
(k 8 19 0x57cd549528a59e91a589a6cd0cd52ab264b7498a6a5db545b9264689cadd3233497a7a66ce54a4e4bb6a89ca85930d1ba183653661b2905a9824a612b72acaf6e8c12edaa212b8a959aa2935304a54a4d53261a87c04264c9869620b586aedaa2c50d34c9966c6466aa2a285593233491528b558b751914b0115648c255e13258abcee1630935422d566996e58c05271d212475ba0a5b2a5464a539b193775050b17657c7418d6e331924123a6493c808c9849b24750b43974d516e6a9ac8e9926a9e6ce26541294c9474498855db567a53480a951d11d21c8b55a4c55a1a9934d9b15)
(br 135 (k 7 14 0x304b11194051d58a5c13aa5628a13155a10b27622dd3151d58858b64a14a56a1aa34a2a54c442169ac45ba8ab65729f162528c518a42ac4ad2d53e47b4c1aa4cc46623562a60aec888b3d2d87087474cd53438b13b83d9dc5a98d534ad2e1729745b3c0b922d3d2ecb59aa53154250d6c90d2c542274cd19a99c5622ab) (br 138 (br 102 (k 5 12 0x7123ac523b0b1392b51d9aaa2319333f91d85a32ab0b95251d444a155926d726a9996ad3) (br 130 (k 8 20 0x1b23ca32ce919aea7aa6a3a9f09b4f9a69316a4d94a50b3c8cb54364af474935aaac277291e4ab355015aab4991220d33f92e57a7c5935c914754a1746d24d422671d2859e4c89f26529569195a9aac50a15688f33d575a8911e48b2d51155b2423aa6ded63a497b58e2213ea0ca5354c56f9d937ab855ef737a78bdd25ab2bc4364d6355caecee862929a9dc57a769f09bcd9577b1a663998999dc9f1714d6a2c393584a537b91adc10a99d24a1444d916caf9baae21ea62dd199189f354ad2ae7ebb) (br 158 (k 8 19 0x5db54c947511266a9a7685a8691a7e951239b91e4dd3ec789ca473711c8fa99232d4a52bcef9f1359ba329d8d991e0c4ed5342d4f50d3f9aa724de3b671091a66a2edaa64a224463a222a0cccb54e424e6e99c751948d2a171aaa0a3a64a2223b014242be67113648cd14b54a8946a9928ea22294d915399a6a9da17114a8cc2b56e4e98a5d91d5a95e13e9ca46b72b4af2ecb54a9048e84faecc588901648ad2edaa4f23a324bb4893b42d433f85b95e5dcd531ab90126b4929339999014e4dd5a8bb2d5b25d0319423b93f3348d6e629564cd5e2dcd722d675da7e6b06b93f359da728e95335c9f99a4687) (k 7 17 0xc50b73166a376533b1566796e9da328ec2c3651154509524a4a86a9e7e6e859012b4dd2d676404dd4267e2e48129511c88d9374b2aba9ca8229692525415366f11998a4926ba8baac7014e6ca0ff755ad631b54588cdd0b15d5354188cce3a27e83a7735264c98c84e9ba4255a445498ecdd0b4ed19c1a4695)))) (br 132 (k 8 16 0x135058976d541458b366a28aa6b553d9cc6441633310a12bcd995a630d4dc868f26288d254812b66a2dccf27cbb2b5aa2f650d372453b4fadc9a9ae56b1455b246490e5baee0a3546c8c94c4da4695b055889aa92a6a95052343a95ab1156d766c8c9c98a66a6a9e89ba56aeb753d26f0598c449da469f91a152b694246c14aeadb452b69f9b2579773d27ab1628872c42adb288c154aa6859d3f82cec52b655a51c2bece87175591455b9933d193056e92352d3d3661b290fe36922b7aa23068a304ab2b4b149893c79494ac9ba567f16d8dc093db9891adccd324c12c4ee25652e6f7b2469ba72b9a4482a6eceae745578a5b42cba8eb1cdd0b4ad3513d9ba567f1639ba8f8d516231d) (br 159 (k 7 15 0x13d2c458b3415e6cc652b1b2b2ca65e325294ae9625c9ca6695a53916d45f56e7a4aca566c342edb2b299229b471633d33c27cab6c864db57d9da93290be288ab3dcbc51d715a95241ab7318ca6e26a94cdc2b8ef572aa56a5c5a95656976d791c1416a6ca8b35293294e49d1725db54cd8ca6e95a66595813657355e1b01) (k 8 20 0xd33652b6ea7aa6a8a256a3a76dd9a86eabcc135cab4ad9b1115d6ea9a9ea8b310c188ca4294cd3565e9a85293a66c44d995a530d41c2d3355153d535aa2ecc1354d92d61a25f1126483a02b166c649ac8c9ba462f6b3aa61f8b6b51fd451b4cd306ca4dd2f3b89aabc77a484e98266a8b3728f0b4be228c897c461b1d12f52d5e52db2214d9304d527b0d15e3cc143349d2bd4a448b76e8d52ad832f052ab35d3660a46a9a9a8d9629ba414a54be8a9c983298882bd654460a58ca60e16ea3b74c515ecd19a9ec3486cc5290d53362301958cd2924dd4d4bd57a8a630520b299189f5fc2ad2f9704b48cee2753e436a77720ad5a5680cdc6ea624ea8a11a6ea54869aa792ad2f608ab66c463b33))))))
(br 134
(br 91 (k 8 13 0x1332530b69a5f01424999a64cc445267296a2a2d493a9295ce499c56022a52b2b323848d325699aea4bda73926685d443c8cf54cb622d50529332b0e31d3561282848d454588b143c9398e92a127b8abea6d2d670b8aae639ca4e99a9b2f6aa122656728a9c9539992996cbca980b04609aa8091513a60b748ab5491c15090dd93a137309d60a8a4ce2a84d94ee95860b749117695a4709355055086ece4c115399d2c41667452732b42e22c9) (br 100 (br 136 (k 6 15 0x2b72f54d4f1bb2b1072953133d5225ea94d91a5d9a66098b3325e1467754e6685d5c6c907548a72ed8262d2c2746758cc134e668598b45) (br 108 (k 8 18 0x809364192a54a7c13a9f54b144a87924680c14954fad42049f8f271404ee4a93e41d694c43d9ba2faaea3a0e6b91e4fcfc8b548a92555aa30876aa8a4a9234cd0182a521463ca045191a3c90361405315a92925e3c947311856125693a2b0156a9c0f626d0142532951a47953b044d9194e5313492b4c529cd893a66989a42759c8bbb92b0db271fc43aa49b3d89ca8a51d9d33136278be518d637cfd2b286a29528b97897c9d4755c3591cd7858a912b1942d3eab0958cada25e95939522a4ba2a443a0254a34ca254da142953a84f90e953ea0a1471926c4393651c9c98aa5aa5c5014c56a4fc794258abb) (br 80 (k 8 18 0x8cd145d89554c249d4549792ac1212a0b34b389e9faa64593e22c3d94b3f25e94d9d4f41c7f490a9539a64d946629765b27e47a526094a629dc465294c52384a2a2558242541668cd27493aa529294539a64d956c1314bba4f1c4c6124e89560a2a66852977274649fc8d1524e91a2a2919a62a6529a4ee448d318493a60a2a669694e455952679a651b3505a4eac549194a53148e126092f48d41669318a852977274c52f15662977234a6939d1822474950519669653762a4ad234c6138f13a8a8ad254c529612454c1314a56e8c16a8ab34ca3312a7669234a60b810b3a7eab2ee4e998871de5e2ed0754ccf1de464553f7309b67883a7ea95188b41d3f5597757) (k 8 18 0x27f254f5314cd0f48d52cf0a0c967e87a7aa5a6299a4ed331499a46267054dad42172526327465524c5015aa8c6ea0a204952759a9c86ada57551482ad26a8cf669dc98ac3390d54d94e4a88c274d54a662a0929808c422cd52354e6b9a66795611669a94d54d92a3f24a4a8696a9355212aa58d2294f2123af9a4731ed712659aa734ccf0812449d66aad8221e93946a951515628cf24a8292a6a91a3349560a9cd328cc52d97749)))) (br 96 (k 8 19 0x29ca92ec1dca922d9f60e52af932b893388a3a7914e57d9c97885a9cd72eece951432cb2742c99538976995ecd15ec514a5a9424591e12aa553452a64a95d92e24ca112e52887a9a5b28526535673d8a14ca554e03fa66879ec73af8c6c192628532a734d9ad50ce23b0193aae36433539ab64d332a5ba12f0115a539434126424e9240ae65795b1d2671166aac4b515475258098a257012ce52d049912e4cc932654e52a02d52671d4459acf) (br 93 (k 7 14 0x16b2f2b4369225790e8d0892851a4888d5492a51d075aa7c4c5524c56584879414a311236a0e91a5491146b526aad0954c8ea43a0aa96c898a139560d714142b6e2a8a62d9968a941c99ae2a520e414d39894b2d88b5441c876ca22848acaa28cb64545716ccb541425116a8a9424992854ac5) (k 8 20 0x80a128896acf156103014292240505509325487134ca915f5050b1d4ab5c54aaca3a8292d4552b4759f0103ba9507549264c99f111528894319578994151d23b015ab344c881809421124cc048c93ea127aa8a4ea91462033f82cc4698f21a701605023492250953394b56a88b542b4af4c8af23ca140aca2d60a88820cee20d524bca34f92310254a8c318dacd53ad5496ab64408ba5293219f6351e0a12250a94a9264cf1364f8a55195ad50a9529424cb3612212a0b54cd2be3214a67aa45295ecd10560d2933d52126a9669ba57cb45794296d16220a1949d49925b0544491a5e9fa56af1338288a9c461519194aad425c6d94a6a25e73ad906ad09f54b55b2c5)))))
(br 149
(br 128 (br 79 (k 5 12 0x5b95ad51aa50aecb52e44ed494cd0f475116496add2bd2d1aa6e90b2d51964976d9) (br 84 (k 6 10 0xc92c509465111726090a57a23250a521e99ac59a5a95a6ccb5351824253d4b61693a6a33cd9324c128e1edd) (br 64 (k 5 11 0xa52b4b1354b72eccf2d4dd2929d942c914a64885d34cd325aa5a9bad9) (k 8 17 0x2c4d52946e99e649b26ad74609b2649aa5dd2423aa52b4b5608af10acf28cc90e246aad9a19f3b445aa3553d2d52d6c92d1b296c2c57a6696c7496c450f6ea546a95e5d9725a8d5374b56ccd45595a6c9aa5c992374c92e59e3655e354875d85b976c9b04669ab4d16e439164b95e55b7496b3c3561692a333f4a91411c6721d565d95e6785b9aa3cb753f17647b045bb3d2a4f0a32447f5159a4e976445926c8af305ba2edaa2c49d2d4b92ec305ba52a4a5ab246494acd0d24294288b5466a6a6a96ad94a964568b955992365766786cb046c9829faecb523c971925daac5a9ba64adc2d65a88b3d2a63162524a1142b14459a4c9763359e305ba214a1445926c949444d96a8b52e45ab64a6a3a6796ac9354bb058a5e7b18ccf5395e5db052a6d0c90c62d8e645b054e5a91e51858b34b5304d9578dd2d4c933d6e77)))) (br 110 (k 8 16 0x9f28a9ea6428c48e829f6296e5c99ea5147a2a62609021dd2748e7651481509454f5316cb245ed695b864a554e19295519164fb54538a751909325566095e11aaf1fc5195e58b14c11469687929666b74a8b915646b04c52dcc625b0b23466cd425d6e953689729caf30499adcee3145199a559828b408b125a2652d4f612c507725d465393b579564c962d914b4c53d84a669cb253f1121e324b79c9822e4c127657aa4549828115253956568a3578c55b94b5ca7e132925a6099a999594f4c1334811925b9726aa7e1325262304ad2bc4898264a543252a778492da2891304b92c451692c9938304cf4b4cdacc44c9998849466695664a55020af2de124c97258b14b53253f1d) (k 8 20 0x528a3a962325067ced8b452b45a4c527e231d2622d298dc5832966321ccf96895514acc8c9fa489527e7627d3926651ad252cb742e632d0c567ad298cd467a633d8892d4cc2472d4453b588c133eb3099289aa1467a6260cb44acec28d0f969359cc454d8c89528a51cb496a7c4a93e2553d99c463ad50a92954e459462c4c923c9929511284af35c1c48d57a22509b42c69250a221acad57dec7f27e5290ea30af2871abd8a587946a915ebd9463f8d728caf549dc4790644aaa2a57256935295428114229caf6087f9198d5ee7e9584b34ac8a327daaa2a6a9e9354f59a24ebb2bd8a12a4693a2ecc1968a718295a6a8ad514759daa5dcd4648b56a962cd09528d2f4f992c58c84f902c59485d94d4ed3e954bc2565aa691aa32d2a9264a6cf4c92d22ee6260b54172b0a32aba689552b3622d9)))
(br 84
(br 159 (k 8 18 0x4b53d3254513525545315b26488d2c4c95a8a3a7657c634ee6ad951422c8326c932ec8faf8c64fcf5ab1918a84ca46a97b64c9da8c6d66a7b251455ecc194a4a91b7451d8a0b1629aa66977091494ed476296a5dca42ae3728c66a529116e925250a4a50927284cc676c9929b211ab51465589da489d50a76c92ecaf036cbd5f4ed2964a6a5786755ca741d76d909d922a724c891d562509256495ecd13e4999e495624c9aac58c84f51919b492853b538a79baae1433755b245696a64b3c29d92d509ba7cad33ee264b146a98abb91c146e92d25e4ad146ecf5358590966836b364a24acd2e4d92642c4c992abb414d5298c84995a5783bd5d3b29593252ed374cd3515b31053c95456495e568cd2856a5dcbc588b32d4a4d93760b01) (br 169 (k 6 15 0x1925c98298a72325434d5baa2c950113792c2488cb492c2c4d52d889bb2f1b26ea130f1b21774bd3753ccccf2ed923352d19b353261323) (br 174 (k 6 12 0x1394954b515414b5290acc95aa48e0b0920b1919a13ebda63336aa1e84c44a2a5a84a3288a0b012828c85795b0966a225c89ca5b19445b2989111334262298a7325365aa6ea0335) (br 179 (k 6 9 0x13d4a52d1bb3524e49d019aa530926a93a7a648c52252d4d5b280c649488ca5ed52b68cb65019ac444b62226a67ce63305) (br 184 (k 7 13 0x24a91a62948cd9ca8a96c144452d6693ab6acaa2a0b0925ab2a0ad90c9226724e662272a8b264a9489950612dd25a4460b010b96a95a5896a25a91c25416285db54c52d63294848e128cb160a25b19415b2809bb35) (br 189 (k 6 13 0x9195b350b94c66a87a224c5278c9115264ad53244d63294b650137429256ce6460cda4ccd4355d234de4a8c9234d61305) (k 8 18 0x1094a51125b0127264a030518a6ca0a6ea033521e426ca4151241e72918d9414dd4066b99096a8ad559612948d5888dd4b6025b5231aa699766c99a6ece5094b60a3551919e579dcb523294b1491b6505375019a866a5b053650120add1aa3b96a62a0a6c9ba80cd476364dd405051afcb16f3515624d9e5b8ab2de6a6327e8c928cd84a02425ba4f4dd4b509828cd464ad24687a5256b6456c15013766a8b062a13116a9723151943d926c9096ea02051c258a69a725bc150124a4ee22d53766a9f04c66a92c25aa0ea4f97648c2632649b280935425ba24aa09b298ccd4325b2f4a54b17fa4c8d194260b8f24a6e884a62d58892d809314a4d92ff2319a6ece54b4252d8292d4a5192d41dc6327e1294b148ca46d910948d19629b30540480b766b85)))))))
(br 154 (br 69 (k 6 12 0x33c444955c95a5899ed5051ae44fd235288d285115ca562a246a14648aa468ca560a58887a469f9469bc55ba0875ca7ca728cad2c5aad90cf5c95acd) (br 64 (k 7 16 0x4051133cb9162444a15c976a68518ce3c8c2b9214a11dd0e4c901264ad2c4cf10ab94ab550508d29421d3ed52d488a46dd5c8b5294155092e44317c998a896c554a955db64828b91e4b56e897a0a414878aa329f24c9922aacb55b2c503195aab8499e6a9bacd) (br 59 (k 6 13 0xa1444cf16ad520a88a5215f05848f2088a326d4cd3e3cc14b5589bac51191114249d4fa94d56294e25e43ace9b9234bd0b44519cdb1aaaa7d5e58b64cd) (br 54 (k 7 16 0x284c52e444461285725d95a5a941445095293258b643362230962388f24c9b2d5096aedb30514a569725a8cf5149d6ac046cb7428250a54b58a848d156c93b5c6224cae5aa8288ca5291a221119bb069512a87d9c878a9154a5234660ad95d96e698b912f52e22d96e848e128c96b051418a94184a321364ea94852ee22d909552d2f6c9bab925a49891c255d4660a6e90a5aac58a9f) (k 8 16 0x2c44c94210ab988b54b5087aacd584b34628b5274d580962dd0ad6696a4545f5d8b92ed051765caf71113f5d95f01528bb375626ab6442519509624e8b8ac4996a8d55a89dae3115c8a144493808a1274b111d35602b52e422ab988b15ba46491a225696a11aa0a229512e43a8e2a137968cec2c45236eae491859cd743a7aa1585418a85854a5ac552f15e52c8e0a0fe30cb49b2745193aa5a5eb925a8aa1699a5eaf88888ae4b58cb1417257cdca721e2a9883fa849511c9b29c8752aedb29f04f99a5aae5aa829ba80822a91a22a54aaec10f153753eb910546561545114f9aac5335b263))))) (k 8 14 0x2c45298a4bd2916a9cc95239d92548c58c650a26d1931542c913791a322c491928a164977092e49285892653542b5314bb4b6325c864ac4a72b4bb2e612d513d48d8a1632d8c86292d53573196a80e39d25a9cd3ece526b24ca8c96ace8ca54a698aa1a333d8a825592b511948d92b12bc8a9298ca46bb05dcb62a99a5e2ee468cb160ad91423ba768ca5285a4a46509495aa4cd4316a8ac652d4250b6cc045198a5a9a628d72314d52e6122ac9b24694992c52c4d534e0a4550b4bd2d34e02dd)))))))))
  · exact (br 130
(br 142
(br 104
(br 155
(br 150 (k 6 11 0x15ac2ac26aa92a6b153b14794a62356924c6b25ad4784db480947a4aa633d074865284d0c988a9abc7335e92fd) (br 143 (k 6 12 0x33d472c63d96348ca099e91dee2a2770956541a2a965aadc4254daeac65a99aa5a5ec5091aea8ea5a9aa289dd755319ea3d8d4552e92244c52b5495e6c248d5352eb252d7598bf533) (br 157 (k 7 17 0x29b15405410c6af343536122aec2a0a035d334b516f578c4e7cb5356c684d24b1d4c84a02a4a8657ecf4552c28e5bd8caf29b09a4ac2575535268254e62fd2dea5a825770e5b4fdba85348d4b578c53f61321) (k 8 17 0x156a9ad691c554b2bea1d1446c84fd0965ed4b76d774d852a13772f8a5cf9535ac5ed9f8aa964568a7ea12b7b18e6669dc6796e5b0b7314fd849323349b21290b14bd877b393eb70b5558b54556efda489124749264b1294b389e4fa5eb7dc92157491ad65596b2ddfb49d5abc848f24c84894a669474f1cc62abe7e8dd33d2327d675babc19d12578af37a6c58b5e9293132c4ab264a62092388da5196b1552c6bac3213345856e46d14908c58a99a9922aa5a8ad5242aea8a33cb7b1915b0a8ea5bf692bd0a49177b54e42ba99a5d54d336ba526c62de9616e45c868a486662b2af5d599624264b55793666d25fb65))))
(br 151 (br 140 (k 4 6 0x14750c59a9b494ed4b24666a7733) (k 8 20 0x2469520d6d7e96a66de466a6409b22636b528c91aea9640ea22d51ba28d55365a2dca3b3d4d7ed244cc6e99f03a8b245b4cd376f21ab453f693712a25268a668a6d265b6119e6e923bc96b057de57aa495723326ee524dd534cf32467a6687b38919bac924659a642ccdda88afb7d246ea464c967795b949324a9a37236bc846685bb74b333e4299a5b01080b0a9126d6ea3a5a5a92115eb54b59e2868096b45574c299e5acb54a2b5bb2912352d532f36d16b492f2dd90854532c4a976d5c42d6a25451fa5d25fb31)) (br 143 (k 7 15 0x12d505234ec8cccca0a5a9195d9d8bca475132559999234ee329e93328ebce453dd19c4bb19a48c69cee2a5353b51523848d35146ad465a5454b17a5b8b355ced454b5fb491895154b4250ba4af219263d254d54ea28c909564a897749969092d5155167a326a9a7691a9b51999454b682952128a8fe6988ad454b515335ba16dd) (br 131 (k 7 15 0x52485d2c2dab196b8f596eaa8965a2ca457e531b51c18eb3d24a4d0e164a58516a379fb49a3cb452642ae96a66a8a255fa96c8ca494b53d43908a5d2571969498acc40b3a4d8d75505318a953a8a8aa59672565b3b) (br 163 (k 6 16 0x14948d5d9da530946c2a751575453f4cd5ecccb394d46c63c8e9298cb43f5452d4b6a934d2cca5375859da8250e5a4b543524dd20e629e9751ba98aeaa699b512532d999294f63703) (br 179 (k 6 14 0x4f416e63c26de624fdc3a96ba95d3f54552ebeb1cec7ecb42eb152cd85376769eaa24f52d10e55cee9f0315e5652967aa69d88a9665299e43a76a9abd51afccc90a5abb85bd253331ebf1b) (br 183 (k 6 12 0x15f3362d1b48ca4a073b32e52d4342d3b276a0a7b4940d1b3bddc9da6691b1cd7123969268da76a488da93774ec52946b3296bb9774f98d7b5b90346dae4ed3340d8f4f) (k 8 20 0x48caea66a5a369184f5438a9bb3b4c53346d23db86ea633b52d1b48d8b50c5e4ed3148d1bd7885a5a99a7691a7c4cf1e6327699a46b316b4cd5f8da8685dee9e0af99a635f2376b42d23cbadc576761bb3b46e06d7923595334ec21e768dc0e9ecbb1c5754557e46a5a064554d4c54b9d863c8e36d72629ea5a15e5ea5a6ed0d455255f4c53d91880a535d31d4954c18f4962ed6a1aeaa9d7e762eab6cecab33c376775f819232535f8de1c91896ccd4b42cafcec4567699a9b035b891e5c9dadd2e1494862aa6cec9daf72346dae206afced0b46d8f7f246a597148cbfb0a59add7b5755331e6658d5352d854cd5d9d8b0a32a1ced4b54ccf287338192940cc78d863d7b33266a9d0c5ec8d0b27aa0a622ce677328685d94aeaa73b246a2d242f50e6493b5599e8dc0e9f77))))))))
(br 128 (k 6 12 0x1a685c856226eb36794a8698e8cb344ed1b4cc5253ba893ba1849a767727d6f2f277379093d2be5bcdd1942d3363b249b90d8da66d5) (br 132 (k 8 16 0x589329bd2448848d3b2d925c9a4692244972dcfe0775ba44bb27d46c518a07f62af337a4bf42894a2f74928d6240b34628a52ad2266b744eeee4ec9bb399e2954d34d4b324cf5b9ae2cf3b4b53d35e9e1495895acd324dd0bfda722c0aa29cac26eb146ed0e8e315394943168f3d8d92d375254f63f0304ec8fc0d22b76294140c3149534834b167631606915295a409232072512a992b5622bab17e82349962a3256ac59a232a8ced652335d23f0364b1c4dc9da36a9acc96a6f2333d8a335ba4dd9321) (br 100 (br 144 (k 8 16 0x2a751252cbd0cd3315b769c98a46d707740ed6b71299da36918835b5aecb8dd26c631066ea7d7b5b89dadd8f4f1236ba6648d6e63dfc9da3691869ced3346ccf48cab438489369f5ed6e2dd8e6251b1364fd44a8aeb4322c81b14d397ddc5194e6b8bb97c4b27d3b35d6e13eb731e9f6f06e99e9b2dc6eb165ea59519986ecbd6b8da1629f8729f759dd9c1368dd0d6d0934d9ae8dadcc5a495333c3e9aeb713e5195a6bb14cd5e8b6a8662e1d759dcdca783157aa4d0e4648d659ca521769b3166f07) (k 8 19 0x3152908b2149931e92915646c54f31e7685a4683a8694d44a7a3e9b9baba95a63cc417b5d8c8bd34e6333125a4854686c089135d6e6998b4931d7b1b29eb38a896295464dda4abb39112a8b126eac2a695d3355197867d468e546368f852cbcdda2951456864bd435464a12233d6244aa3492b4a8b746ea2aa8d0c6ed85259c9454e4a5456522ab3b57c2de66a3b3d1f8c85259a5253a29c83524dd9c8bd5256b4709127549a896a9ccbc6e97ac2a934f98c0c97a868590b3b92fc08b09032f495194a60640cae93948d2f4f5224e5034927a91e063699949605034ce630d)) (k 8 17 0x266968a749606cd31c81a6492d24d50c756892c0d3318e81bf481a932d2d58a46d2d40d492cdab2910366a9294b74819ba3f4dd40e6240d4963ce49517a5a8a0d2451d3359d5f2cd7b032d5fa5584aa4aaea3f03273332d421caf40d7a63bf56214781a92bd048e66bdaea7224c83a463bb1e9228f3b4cd2547e06b16693927612e59a9ac2cee8e2c6668fc0d0d6ac6440d9e5d8b396e6bd245b4e22691b33d0b48e924a9bb4f55448d5e9da5b372ca96c1d8a28c912b44c9842b4f23488729d07b48932b652a4b757a4282569e83de5a34dc4c84cb16f24adb44dd8b6112a2f532b4d55317e94352ca49bb2f1ba9195134d7ba4d3c524dd2b555a191a48d8a7ecdd9b21)))))
(br 132
(br 100
(br 144 (k 7 18 0x5898aa8d5cd991cd5250a8b4226962b2d5e47315bc1163baa723abd0cc396ea99356386ea4698b1d531deaf3b1579d93e5596e67c0c53e76a1d9d1b0d9a8a52b2957594d985885a338b1b44a95a98a64c59da373f16554d4f52e629492a33cab9f8c5376771f06f53c57a9aee4fd314f86299b113655791935544c59d8aba7656c8cdd5b95747d9f37) (br 129 (k 7 16 0x2ad772dc69cec27cab9ba96b79753158b9d8ab4ee7e27d570ae63a94872769f9eebe5b99f251436293b4fc5bcde63151375ae6267a7e26292cfd37b6b1a4dc5198a54cfc6ac54509a258a94cf569795b56155525aeca4a6a2ab787198ace33e7ea593f4c4cfa39254fe871913f295154f89f49ad631ca76797e4dd25454cf5bc6c137475597e6796d54c6693b911523fa9add989312b652928ab2de6f1f) (br 104 (k 7 12 0x4ed4d28aa38ab516765366b2313591a7e9dcc4919239893548e773726291c4459d5d15aaea7b354fe762c6a5cdd2388ca49fa6a9ea629dc649a9374f53548e22b9c6c4a9ba09520e44dd5ff169b87127e95216dd4dcda42c7f2c51934cb74dcae26f3d2b58b1f) (br 99 (k 7 20 0x13fbb93554f3e6bc8c858b16250b2d82da2a949ec631bd2327e7e49529456ba22b194a6cea9cec91a773724612b3b8c9a44fd35919234ed4742d3f9884f8de5bcdd3f13f3b2c50b596524ee32a109fc653591894ac61627c692c46f9bb649fa6ab99236cc6c1baa6ceccf92a629489ba54dd8d850aa4b791c440daa967a3210ea91fd19919199d83d8d68f28c8b26e165756f1f) (k 8 17 0x9b95653e4685b6491a176514eb3ceca8882464c534d252ed1b5891950a222467f2ec634a398aa250a8b3b142b8aa2d9276a599ea393d8dc453e18a92ac51113f9d9b24ee229f3b84e8fa56a55022c4d928511055cde229f45cd488a461fc9aa2a92b646ce3d6527f3b26ea3c453f5347c55d4f4dd3b9195f4dc62cee4a28b3b949314a622516362ad2333c9f1364997624d464face7713b8ca5292a36a713ba298d3693b4899d379f91148c2ee3e9193b2769192cfea6a9)))))
(br 106
(br 129 (k 7 13 0x2ba9f4ed2d58894a3f4724b3b56b144b9524f91f58b3cab11b9ba3eab89bc6c9dc951f4b69a4b6d21366baee9dcdd5747e2a25a92c7d5767adc2b539498de28ed34f95651c571dd9e4dd1f17ca95bacc2655a589aecd10e5591f5b9aebf) (k 8 18 0x12d4ed8ab12b4ab364bb0a334c9f21691dec9f93f71629565699a2aca4c8d7620c915b92d1773fb382926d3f52243b14ab10ebb19e6eadccdae8c52acad246bb336a6a92fc98a2262c991fb3f408b24dca7247534a9474e4ad2ed5228258a633f0ee5dc7cb7cc84715c7729d632dc9f2b4bbc785693e970d9a9cdca72df0a13e67cdd2311c24c3711e8f3f23e7729cb7bd91f364ab27d1b2dee2277294551f4651b2dece282588e239b14ddae8a9364335122593258ce49f2ee92b309b2524fa447f07ea44c6b1a8e4fa5c48aa56e1ae4fadd464a51b47c46ece4faf6b756888ded564452909faa3234651b4b946d71468da7c4b946ad5885491a629d49f0b796a76ad59891adc88a5a9f23eab21d76d1))
(br 108
(k 8 16 0x142c740cd109928d8e68a44a38de49acca719aaf20c345252858e4d9465999a17e931354aa32464636399a25aa1a5c932bda3230afc8d8f0b6b84ab1c63acd22b126a2bd6223ea543aec50891974fd5c56149481a3691c4451a458a27b152367b245a2578c529d664952d26b2351d4b50d3f29abe8fa9ec6d760713d94a4b8d650a541ed0a4a92e52b44b32ed629f1ae4f82469bb5da245ac503668cd29d664489ad1d03484d75f86ea7ed127d2147d76ab)
(br 102
(k 8 18 0x18b555c5630a92fd0b4d4b259ce4819a234526346462aac747d2585ab456a0683206a3a7251d6617520e6a98a4281a5a8fab4af12347d5a57a948d688ad20ca3c0d322bc7520d52ab0a92756931ca72944e91a52b14aba3891a068f91fa094134a16a95684b5533f52535222c79c90610655d1c3149b8fa2a26e3654e4685ab4a4a6a59ce542cf11f48e6262a3256cab466aa466fe556e24b51946ec6276c72ccb8aaa556fe149434c4e32146c486db1f18e81c946798f3711b51e0663a9d5a46c9dc648dab5499c9232630b0a3a7e9baa6972be4685a36d11dc4452d91a7e9ba16c713f51d835ad26afc0daeb1)
(br 110 (k 8 18 0xd29110ead5491f4e55f4fe0613a91153391d42a522a52b48111a3f936a159b3c41a728da469f892b3e0690829288cdd6719d4767a4566c509ba44ad51c54936af67b44246c542d2268923548c52a4a19c95a284a509b50a06ad1664392e4d94233906c504bc7d035694ad120640ca14893f4c5234a67240d5aa967b1c5490ebb0a16395218f258195a5796644576699a229c48d21509234569288cdd4714791cfd0b40d9e9f0a9a932342d8e5995e69a6423e8dd9d491dc52936b3a84a4a658e5256628aa4ced3727711454a1a76a4c8c3dc6cb8cc5a22a46395e4dab462aaab895e4da7c9baee42b709f4e66e33aae4dc91a76470fe5725ca759856b45215b857a5288cdc5bc7d3f5d932ab) (br 126 (k 8 15 0xa093f3f24692932c713e91ace63acc4a519495374f89f26f2359888d5450a7cb8ab58e554ad26e9f4ee42b1162465235489f13eb12b64227c2b52e4faa58e0feadcdc6731d2359b3c33d0b2af234ee422b49f264a163adc8f9664844684aa457151cf6b2c7c98c2c9893eafc642fa7627d5e43c8d6e26a955b455cdc98a6b4724298e3490a6b7f5c48fa6a8cd8c4b6469ea6290a329f0afcd52d4c64685a3ead04f34e3ebb5889aa629bc8c62907114650b147246ad9bb2218a91a4c7d9ed1) (br 98 (br 103 (k 7 13 0x16955c29347969579ca4227e6a53cababe7f2352c283494d4bbc0e8e4e4d1505234869e25d4731e7f1b1294667eaf89cd5d3f91923a7c2c3a8928e33f275490a2c6b12aacf48cd05222829e9c490c955a40cc741c7cad84fabc9d2a6f64b5493f8d12a41e8d2459531f44522247492232d1365eec71f6391f48d254d456aa6ae2a69b154a491b7717c732be4337) (br 91 (k 8 15 0x10e5293ea11e44b9463cac427d2e15b1f4b54a0919da7d0b8a85d9dd7b27e46d12368591b466ee4ed0b46ed24ed1b47d0b8a93929f374d4a4cee46c723eab856cdd6d2a2a5aaf2550d1b4651fbb965294529329f226d226a8cd7d6f59c9aa33775ac26cafafc6cb0aa268ad74355d1f8ac0c5693eb48ad9d9374b53b13f4f91c844de76252a4cdeee252aca22a4a6a90ddd398197763e3653d394ee462829ea44a4a433b48c91ab63e4a5354651b1464fddcbdc8e8eb3) (br 79 (k 8 14 0x27ac6a46969a7115046392944546445494b51b3fb4421d463b891cdc873fa244b8398c28d25c951d4872ec9b63894cdd1b15f8ab0a94ced233fa8492a7a1689a1248728d1a4951546d3a910e248e2234e4a27e7113ba7e253909ad6e8e91adb114949dcde5a08b26b1d2128ca90959c939389371135f51cd3929b6ba0d351e4a9c93b889b494a323d9e89134c653e89da4c690d392a3663a4303112a11855ab1) (k 8 17 0x569a45692e1bcad6b95eb11224b4776b942549065f93a245394b49d5983ea7a4ea443ea7a14347969d4679d9ec528ce344569116b95eb1122529065f83ba45664e9427b91a344889626dae5684a92250936c722457b44a9529232453f2b4a546c2c142912462469746ca128dae2592256ac58e2b4a4a228aa8696a6a91a95a21227b50448c2ca3a4648ac55248d3b90a1c418b32a522246722cd412255a5084bc0cb30da598ee45a424387721d52912528ca4a908c63ba160da971e6464ab5d629309146846a44d79e8c7224b340d5a26b2946c48a747d2b54a99)))) (br 82 (k 7 14 0x1f44d6b58d1b44dc9556eab4d26e4a91ba386d6858b57ec73d08aa8c509ec9b34d6e28d620b79ba367f28d66216a357a7c5b8b34f9641ed3d6250b27c8d5b9564f55e0f64fadc8db4d669125aa1a6a1b481d7caf9b881a6f2922a85aaf2d26f23c890b48cc72ceb62c52aad07b2349f13f2342d6e83) (k 8 17 0x9728c41929205225491f4ed234a9ec254fa254a1a6a7a254bb26e244ed2a20d53651365194254c2c268fa25a37a5caf1464dadc91a1c4798e4dc2dae258875dac448cb70db0b58ab41434b9432342cd326dae5195a5d84a8da4b9134d0bb63af7231294ed234895ab35ba3451d2a2cd1a568975eca32469fa1448d5e69a541cd2e9fa6291966ad58a4c3fa422371525a908f663c8c4da24578aa974a89ed252254849154c725a0f67d4b6421f52d51a15622451a34cb716eb3454af56a7c3da16468d712c9f58911454892357612e9127d6612e45ac41b4e214876adaccbb56aac28448a8e8d27d66123468ae85a441068d5968ea15b9565789f5892340d4b46d9b51c9e9c496aab7f47c2a63e48eae1ccaf2de5b3715649d6c96a1681a0d5acf)))))))))
(br 107
(br 91
(br 104 (br 129 (k 6 11 0x1292825895b64cf659663212425ac6c0f777909414a62a52a9a2be37830b54a6368ca1b47034cf658a833b50e4286d5c2829bc56535f) (br 126 (k 5 8 0x15b3d82ccbe63214dc98c2c4ee429aa171526319) (br 138 (k 6 13 0x58d6f09e4ecbb67cc660d3b4f935bdcdc4855d4d6775716755d359dd3cab97b9bd0c5355fa88ce57aae96a9f2326a96943a7a46bdc2c9ba471b) (k 7 20 0x26b112f59d5cd49244d30f69199cbb28a94a4652abc5b17b918f6529549194523512529847f1b47912351e9229489c7ae6b50abd6ca7aa34d9d817eaf3b98a8627c89514579a6a8d345dd435ea9a8695b319788925eadad27b8d8436a2c395ebdd5c57d3e462f65787b4fc8cbdcc66f2115bb38c6c787d0f6699264ed475b4f91b4348510b949b54a1b549a6a62236a3a7e472d)))) (k 8 18 0x8cc552d1116293229ac51f54229ac54c5629683cb255a27c993256a27cef210a8d262a92a5e8d836a9a3ea4a56b243ca864225b2188a54456324552d88937909194944452149492ac6775759d4b242988ad4c652a687d88a4aafcdd4727294a6e8ac6d930314f51d2346d03648c92948588c3490a1b0124224448c86229693a4c80ee7badc8427c775ee422468b2316b31274486b698c0c53d1b0ef233d93753d2350d1b4f85aad73746cae85c5592bd0c53d9128aa628c9492329684e66eb3a8f294b58b034bc284999ba5f214d622fd25a46d0d4b5254654d23296a37158183c8a64991a50956914657ad5))
(br 85
(br 104 (k 8 17 0x63d074bf565db26a99934fc8c51e1697c35370d941e6a4dc440da2fd3456cc4899792e64c45c2e0e18727e3c9f54c8ce4cbb2869adee462b6919c5314d49b9b96f59c2271eb393fab04ca39dc8416a714d49b90a33452a24bd7725e9b1373b90821af65dd444ba5e49d0ca8a7b3591847936b527c55d43bb9ab2332691a863aa7698cbd078ccfc283359b89b2ce4fd0d1927e4fcd4131359fd8ca39d8a1af67113f350d59fc66464ed7b2ee9daf75725298906ada934f13ec9af72385c54858992b449ab29aaf4aca6ab52ee422632f8c8bd2ed474be22fd) (k 8 18 0x21a9d2844594696a1b2113a3e9154aa7212a6d0da519174d1f64286b2464a944eabc26ca390a1aad04292b2164ac4203214a9493649f8f63ca153e3661ab5091cd5512352a86aeca886d2849122e329a9194e89ecd50b247198a848e5e9dc2c5acd421525a891719908892944ed23226324a94358d3b5b4912964a4d52f86cfc465419fd144ed539f8da4490b5850d4d51991c84a1a6ab0a7a27f238cc55b2bd16d4ed19233110a592a228a9128cb657a4c8112d94c4a15ecbd7e5696afd12342c9feac85e4c8642ef65184895a2fcbd0725f0b458c927e9194ad92c4468f225f3f3f52148a2258c6485962909238ca8427f51515158c9f57a1359fc8d2d86b344642763288ac57a2f5114b61ad5))
(br 106
(k 7 14 0xa486328e7648d4296ad4ad31422a8da5a9f13e9728d6a629764652f1814c4bb91a172d46d62d10919498a85a360fd54d2242a7cbb29cb18884fcfd1b59c0f73f5393ea14445a93f66ac63210a3c9fa454515a91b3f51548a7c48a4da2bd0bd42d6a66a7242e5b0d24a272abc65259d92db590d2731912f1ba390d496a703)
(br 100
(br 145 (k 8 18 0x5aa54ad10b21c796696a4eaf490a1656c34908f24ea7227477214a19f820a2321275391624e9063c95a2f4a1214e6a1cff5648490d454527539cf9394850751c428a2b6549318ee1d919315062c4ad35cfef648479274398d9358f73fc98bd2c4ad0bd2d4b14893ac51fc9fcd45a962b9a0e97c64244853183f0ec4b15c53bb90e3fa8aa7d0e369f31eaf81ec695e98e7ea98318a7434d49f96a42842af4a72d6371942c9d4f8fe8f08aaf4b1669222f4a52c4588aa850e6792747f4fa4c4e8734f89f4191e1c4a52b50e2b49c8839fa373527f5f318fe13248a9c9d284b115c16a58eec335667e83abe9da7c878c92185b1c1ed425894a3393a0b13993a939fa36bf) (br 133 (k 5 9 0x14763a1b254c52f4644ed53a789da8b2f55d12116a89a72f9894383c84af93bab9214ee9f15) (br 151 (k 7 13 0x6288b14549a76d35469a276d30bf62db46295a66a9b5150c3d9a2a7cd6b615a5a97ad398c84146c50f656a6c5eb4e4217ebd22cd18c87b62d3b5de4a2d4b124ca72f47e3449646469b16a2a4c4983619ad6a30e28cafcae1494eda65b4894ed8b2126213c6b9da871913b5dcf652c953f3f26a8c9a60e2699ec89295454f919315162244f22ca54fd365f8c526c2153ed32fe9f1b) (k 8 14 0x529131b41c9323292a2217b8ca4b3f83a9ea584c5119ac54286bd2b55d8aca49cc966e14b9fc65074446c8d9574b52b7459a89fc0c5a8f23f9cc6c4d55156e3694cdc41d4d4fca58da6e9cc968e9f0abc868613181927254867e2724c526a3c9498a7e4fd27219bd4c9f93f9c89ab35399889fd249fc65014c4b7a8e51cc5a7e7e98ce64a0b12f5898ccfe0e16a58cfc1f4bd24cad9fa73259496357539545458889a9a75b0ceb7d35312a23187b49d5d6706293669ddcf6c783db4d4b28d3f3f2633790881b1c8f2bea7314bd2fc3db12b2a1c26cbf3d98c6f0f69ca9eb2a4c5353d2756a5098e2330318b6312ad35e8792755a40cd353a7e2b3b))))
(br 94 (br 104 (k 8 17 0x1191cc7921448a9486a2a4aab4448d28a83d913211124c8aa8cd148d42911455197e88b24644a35b2215a611669c852d0f644b6485a228abf4f222a6f0f3230f2932848db4ca52352220e289ac6320c9aab2a3a3646d0b64e467b0f641a956a0a23dc8c91d7d0b39a7c8889fa6252a4e5e2428393f4c6328aa4e762a69391886a368918a44c8c91a771541c45a953e26a9da4697aaf212af153f616af123454de2b50ebb) (br 108 (k 8 19 0x2364bc9798a4fc6cf75b252968a79097e26aa79789d93a58c65374b45395e9dc942c65e9dc85262d42c4918ca36909b4894fcfc978c56066e9d8c7a78339593da9cbf2bc3c8a6566f6418f6c9a7c9314e5793f3b53e7e43535464498f64fcfe8a14e3d8629f5854fcfd495ac9fd0d5b28b2f1454f8dec0cdc1ee7e9bd64a1d3e3642c9550d3d315594953b96c8c459263789fd2d454b5114852328662c6d3e27c8b2c58e5dc1c4f64626a62a33234ed3e5d84f8df2312621ced5e27d3b4f56a27c952d617150af24c41a7d8a246c52a8959a8c524a95225157e9154b616a5) (k 8 16 0x2369ac552d13e1221c98f29224792ed4321274c4a2292c644f9428c93a990b6a9e81a4cc727caf2335d4891936841e4291a329331cf296ac4859121e4484a12bcb54cd4450a757945450a245b4835096a918c90b0caa48fa50a4b21053c8caf276939f8af58e3681c656211aa146622cd25e40a169d92f4ed264c66a050cfe6290cec4ee634716d9f93f5c6632f8ca4a15f3b1224ca7c9dd1c24512aaa3255d3598cbe22fd))) (br 79 (k 7 17 0x456924b4a194ad4af0918ab1445468912b49472d62c442da6d0b43d1127d184ad9081c537949119ca92909126d9684c92240ca56a4863228c4298a56c842b49b968fa3a9e48d9299688c9f642b56893ab112158c04fd2362972d0ff1b2748da473f2469fa9622c7f8db448aa370362851b155e46d2114b2d5894e28450a9c5292e42d2a50ac58ed9) (br 88 (k 8 19 0x2365db644a9235b47d081488fab6d352d6295a5a9772108d4652d4851b3d896a73232fd8a4854b062d3cbb91c6d0e25a949428ca46d9486165ab1c232970f2a3629a614f4de42c5498bf43c0d0107b9d8de43a0e8d89b28caf978af8593f2be46096a88df194c5114b5210adc6e8eababea9a1c1f51e27698c648d53c8ca5a430b63921365194456b12153e768757d1b2329ba5a8dd1e06cd02159d586db49224d94a53b4c6469b8699133b54d374bd2388849ade37cec24d11448ad98cbd0742c0f7514b52e47926579772390837a6e4d65f21a592f0b2ced2f49c8449977239f91913b4c52637a6f218184b46f4b97657c8e36d1) (k 7 15 0x4546395ecd12d62a5efd2468d92651976578874dc8ac2d232eca7639293352546c8781b64b540450c94ced3742c51cbd2352c91cfd0346d8a15b3b27e47c8d0b6388aa4d2342d5e4ec4b95f2342d6ad1))))))))
(br 102
(br 94
(br 100 (br 133 (k 5 11 0x546629dc65352772f434d948c3e8ca4487353d3b50c8498a4690aab15) (k 8 20 0x9d9469795667926a92a2546222a3254452309acec566271091a4351264a998a226c9f44c6669fa4644636a18a990c344d692b6a1a22a97a47519891546d2fa1a420e288d253154a84539214bc93a1a244867699a3641e4604e9ed4f3b28c6f0538d73f3d8a12a49d5fc8c4394e83aac4e89d54b3c11e3b8ce7b1bc8747d079d8339ed0721cbf9199e330c722cbf3d87b9d9463792541d5667916ee08dc449999a4a7bd694757c931425ab3cae0f6a728c5a93acf24cabc494314eadadb3f52d3b2db3346e5f19126388fa4c9125a89352946d3)) (br 72 (k 8 20 0x10b4549fc8d1b0ce439072f21b214dc58a23252a24e85999f772db2f5050b21a92a74898c847a6e929f489588bf2cc7d1670d225b2232ab28cd31848968d1c9092145519988d92c6daa296909a2ba62dfa5ea0a1644c64b12323ea1a44b6455946698c244b468fb71239896797a4a9b89d684d92c4891b244b468fa926e9287120d374945a2742e48d37494b263962575450c73c88d4e9a7332669ba5e8fc0c58a2268c6e8f9b21ac2b22366da09a30b448904e9c4fd23632a12a4b13648ca622a61b11a3889364d19be349ba4a224a12c433e66a1ab29290740e7691c6491a36d1a3dfc2a4b1136322fcd944a1a2ac992948934cb368d548ca2a888c7438fd2346759c929533726e4727687559194552585850c459f63) (br 170 (k 5 8 0x2629084ccc4b3191123e92186a322cb6428cab41b44b1) (k 8 20 0x1190ce43aacc733c448b693439a9d49508a9888b524c48e76a734ca94c897a6aa0c648cd247ec95b210e8386eab34c996884ea4a3eaa2a92626793a1284ea1c731a49b190e2a4a32d48fa50a648924a44b644655649a3669b4506435255042cc99a88f21c9125497122561505b319041d449d549b311233312c4519a64c966d11085e49d50c649fa369914e2691e598fad9156399a64cb44a7ac60fa8b2949d28ca92649331ccf2f8e68317832c94b0c34329131911299113310712fd524cc44d12c47a2624ea0c48d3133cb3a8872bc93aa113b539266997e59a242495154c44539524997e69a644ed4e29d7e559514b5034d566d92c420e672955659b4496107191f446885d45a15e48d274398ca842854e479a6679668924a7e867d4622a923292a92d92c4d12cd1d21))))
(br 100
(br 99 (k 8 16 0x46448c6d1f0d2588888e22cc95154842649d5396a58858a6a712751e5fc648193f40d358ca427d152dd3d8df3b13b17d1e264e62644cd1bbb85ba3a3cf657c733f906465162328695a69116b113baf8a720c8f19cbfbb9ec9629c8b2847e29c8b2b8444f634942a9294ad2c50f23054a6a8f2b4c68c8fe39816c775493a5aa3cf6419111f503294912844deee39a0d4e284a51fd161142327746d5226922429ed36cf2764fd739893192a4628e3e2844ca6cbf07b9f9369da3ea322e424653148e2b0b) (br 129 (k 8 18 0x294b52b49b84cacf7727fa763c90cde760b19dc650d46e8e2b89b0a94d9ed3b15e5e2ab3b20ccdcbc97a1a8d95b4743a9c44aa2a7a7e4e8fe27ea92d65eb585f1fd374987724ebea38ae53ca8cbd5f51cad2748b438dea32761fc6f2a65ebf1ba5685711c674de624c5494bd3b928a197e4dcc4a12b62a869335ad2f888aad448b90951142569371f43543a393f17c3d9633145632ab16a2232f07950c9dabccd1b59c2a65e8ca37473173f5394729d56cf) (br 134 (k 7 13 0x8f152bf2949fa3683a169b126d30a93b90e83a8c498ee318fe8591b4fd2342c49a2250cc4a2a168dddc48d079f93f1e4d399db4bc9b23ad6552a724a83a8a91a2210e83aa4819993f22e42ab0cf3b9564852346d2629ca36cad42864291a4aad) (br 84 (k 8 20 0x9dd26a23c88cd26ea6998d7b0f6afa5e77233672769ba6285a5e4ed599193588acf390cf99a5e85a468fd4c97a3285a3f4b13391a3285a3f4519e5397f1b0cfcb911b5aaa478cf2fcce1b28f9275518c8f458cf1ed076992f8dc84464539464797e33ced4713b5165ed9285070d2508679dc851b23280a630b3d89b42d1f34cc60a19da16a79192f42d232851f11f33d9d571433741d5611942d1f24536459dc4d942a76785f16a9b232b3a3e0c6a7a5a8e33a473b53d273f) (k 6 12 0x4d946431465a954bf0a15591e5f99d1b16ad315669946568e62ac9b3389a9a685ddc5f62c9b5391b48c6343a6e8b14234d3b588b15396a77)))))
(br 106 (k 7 15 0xb10d914950c45199c89bd251546e023a95a4e5011d6bab3232409b24653955531339193a9314dccf4bd2546e02569392444e491c9555338eab34c4928ea8c8e2b12b5533f036d1d6a3aaaa48a72a0a622ae028889cb6531444a14056656c343aa324195b03) (br 103 (k 8 15 0x85a869a98b3906d434b39c8d244ab4285554888f12d2d94257a1c819d4538665b4dd495454c48a930ea695689fd5ca2d95499caa48fa1631d0b48d22909215685095f3158e72b1147bb9064d90e57889315230e27ea4b470692350bac964a395e7554875aa931526722453958c642a47d3750da7a62ac85992e539562a58b473382ccaf869194e58a436c6a93a89c90249acca529cab2c429e92a08f658acec725e99a4ab1c0c54a7321489071113f9c8c7968bbcfd2d908a2a9f1b4653f59d530b5b68fea1c345895657825d9d66458549436d4c54f4996d50d0321979494b4c729eacc852524263c5426d512a693119b85945a95b574b50254c8457a5a97a4b0d31e1701) (br 88 (k 8 18 0xd90ee429b32146cb6a7653c64152bccb4dd8892d42d23989b22cc8b345034c6334725a4851f4eeaa40e337f1b2a3dc42ad038ca3e85a5a8dd8c48632aa9ba9898e31d3f4842ce3297a5a2acb392a164fe46409234452d42c9693b2563885cfe433b2c88ca5a92cec8ca5a92aad0bb192f4b50b46e9f391b248cab5bc9352c69aa48b46e92126548ee45ac719153319f93153c88ce440ced719094753d7f2629bced63818328fa5398b2307d919bc8742d8e9118e8592d91891a9e9da2499908639168dc86724850b1332346da2ad25a156a3aa44995245c64a3cb50b9f933059cee7245c652da4a36266a6c65374b50b46da221c5729c970819fddc29e7f3121615f3b42d27572773725e49ad62ba6f4f9098f01) (br 76 (k 6 11 0x6295a57b44435035f98eb195f1110da38909b4672b94e1a28197d3737539579064656a26299a3e85a5e4ed1591a1a25c8b90b455aab) (br 73 (k 6 11 0x5996a911b268952579d4245a24e95355152509473920c978af9ba77011a250a72ad21a548836c942989472cc916888dacc8dc34d18095aa5) (br 70 (k 5 11 0xa948c4468a17010a9345213652211f689523ea4ab52ce8e346aa465151032134602ab) (k 8 18 0x1154b52540480aaac3a721be6eab86991cbfa38d9404ae1bc7f15cd32fcc653cbc48a72122b32849720ca72bdb254a622b5a323048b158e5a95e48d15688af496030b08f0d281a45a21d5b290a7224286902d92160214f2f1162831981a5a9993318c9b2a523470ae445334b50d49519a3d8c45521435b298a32204a50fda35509726c8f204b5295b2246979166741c5729c4b509474bd2339092a3347999195dd3b26e5e22b512a66f015993742d5713b551533912e9bc055e2cd151ec8c93f54aa69a93386d1d5715ca75f9391038aa3e24269b490d2feaac86b2d124268c055aab0d1519015794e81862a4ad92448f285313450163885c05035f8893453540d5a5553923285c0429567549214091681afc25a34d64418e27968a7280ab55687)))))))))
(br 87
(br 98
(br 93 (k 0 0 0x0) (br 172 (k 6 13 0x875ac4553eaa95b2342c1494dd3ea0a16a99097f5c555689554e622cf0d92a4d14f8d156af427da2b72226895a1b294a428c9a254a7c41d5f4dd3f632b57a3456f3b) (br 177 (k 6 15 0x26625c5f19e6e838ae8fd4d835aca9ad68711b9bd7c61e528fc2cb70455193bafe33ddd672330725a92cdd3e20e9f54d0e40c5328d6f3b) (br 182 (k 7 13 0x30e81ca4889a46e94269936a90a152b64a8952a0a22096a95e4799092f42db233cb7338eb710b8a953e6796e8324692ae2889b23ce345a54d90a824d53788a529d8a56cd544a5a23484341c388715552d94b3d52ad) (k 8 20 0x1070dc5765c970e7372dc54a825891588852a7db21529190dc42462227d52294b70e69f68852a7db23d0579b86e43827ce2299629113ea5b896e4b10e4bd0b4f96e670dd9484495294a46427504bcdc8759d3e5ba0c24479366438d152a096988848c8515948a56cd546ca424850b5896f3907d2aab16a4b71a46c8d96896254a946ca428ce353e2dc753393f344b340c9195558a7caaa94b74888719c52a5d0755c81ade733b152a094a9ca42ad2be5ba164dd4913e5b97a8592ee227cb73389f2dd06c691136485ac4b79c9114e4d9aa8b126e5b915aab1a9f16e5099c83aae5b8cf399d867aa454b455b810a1c8c4cd1b43d7d2f4f888a7c671d48367a1611294a7d6e3671a5051109190a2b2913e85b66aa4cd4b40d3f22aaba9681a7f5516e672aa3494a759d8948f2d122467aa55b77)))))
(br 108
(k 8 20 0x27c932cc5b5835053eb128a0de58c8cab10f2f42c5590f7712655a179b6349795685db491a177f4890b24655a16913381bc8d48c8cabac92f25ea9d9c53e46c09563765ea9cdc85c1c549fa1fb23444a5aa85719c8dd9d07a794f41f6e2a4fdd492f2ad5fcdddc41a6e6ee34a1aa6838ae43ace4debe85dfc4dd2d496a63753f97a176d2669b94f21d079195659d7f21ebf594f95330643937496a69f28b0bb1af42ac9326522216abb1a7280962bf05287791af50e59ca514b3721d074f891a66b5a5e8719c338de41cdd56bb04f295415889faaa024897e5982ccce2b88e1ac8919c932ce0e438952cc89c6a7c2ce0eb38aeaba6e5393333d557b3b)
(br 110
(br 157 (k 6 11 0x27c90c042b64222a90a5e91a7c90a2b012b5a2b72cc4551110f212c4a94f8a9aa8ce34424cd354c855abd) (br 162 (k 7 14 0x6154ab642cf1528693eb72ec2b49f908ad27ce24a68298af411a41aa49f2ae425d86757340d3e46c840eeb727c935664252d057a890932ac8927d525997669a44990a9264b72955ab1921454fd4f8cf26469af5220d2fd2a4548a94fadcbd5db4490a1a99a5227e45b3e3633d665d85bc6da701) (br 172 (k 6 12 0x26c388d2a990b3cb707d1c46990a92a0af448cc4990b75097a5d9a7110b748e628697f1412a69f552ee42888a994b4499a2b01) (k 8 18 0x4553e808ad40539349013e9414e4b1405114894acf19eb307d6894ab70ad90932598a5245a280b4c264a93e8d2529114895abd1551a248a5254ab488ce5016782a66ecf598d15b8b75d8cf27cb76985892268a9234c85155ecc45ae6e81a3e4e4b72ecbd91854ad2a4a7294a2210e9f58a02cf19eb32dcaf90e5bb4c1a5a24ca5254962bda7e04454b7152bd34d3e1f4a53a923445222dc912955a4551b4fcd38091513254a535513e4ca465296ead0b726cd3909fa9fa2abb406637720214254a629f19c7520d550f29492210a9327c8d54ab5016785095280b3d6610168c851b12368bf453da3155b82355a4faa4a524499444b1405a62dca55d8694a448976b1264485411a55a488934f96248d0d4a662a95edb4c1907b595363d6b9884966f31af90e37833b3cbb2f55647d2546d6f63))))
(br 104 (br 152 (k 7 12 0x97aec96d8c48897294b75695725d072deaa2acb753d4b42ec65da0c22b6d4a5221625297a339076daa8b75d97c22291e2490aa5594a6aa2ad7616f154b52916f1fb1915605454b4a9b8cdc2e2a1a42fd535224454d4b5714f8a2af44faa2fd534a6a96aa2465baf57749) (br 157 (k 7 16 0x2531f16f1920e143bbb0e77af89a9131541d299b888a47070dc5721cb724291cdefe0e2598baa697a5a94b7f107bfa5490a4737c6a7c1faa692a9bdfd3e75252598958ca4624658a55374f89ba46bd2cc9f294964d5034dcb12cceb5520e48e6e20715535235b8b752ab413ea0c545f25ca55b93f534a55896701) (br 172 (k 7 14 0x2db8720d37132950cf2dcab90a2294a5a81a377f2a6859527edc425537909fb552670112611f91af50eaf841d872d57a54c8d534f8bd294b55585ea829f129b1a443f5237128355252ad4059e40d6750491a7d6f45) (br 177 (k 6 12 0xb35149bd4c4a62a86a368f8a54d68acf19ea99bc99a068fa1c8aa5288a3e8caac9baceaba3ea7add0b) (br 182 (k 7 13 0x12e83a6eaf96e3f5292a6e24f5192a499c6a7c6790d52894a44615ed541365bd0d3d556523f532252cf54ab42f5564f91527d6ebb2670125225c54c1c4badc870fda4a5254dc4a09719492db493254e353e265411365ba1625a9be1d45c6ca426f214a59e8daa4516537156915222a926488da58926f29aa92f42e034f) (br 187 (k 7 18 0x1a5712aefe23691dfd2a2ad719ba7c46d2348503bf89a244a54aa6ead135505114aa524a6fe595039bd54558fdb8d244cd1b8a91bb3a7f012929493359d9f52d3f46c7ec1d372a4a49fa54dc491a36436e39b4f86750ca94dd4d5c71a2325e93e954dc7ed245b97a83aa899246a92869eaaa81a3f2956815ceeb39234fadcab5d899a4297aae5266eb72ae0345) (k 8 17 0x3f52d2f50d26ead4041c555134954f8a941929b8951485375694d4fd15809f45053d388b7418a94aa6e3f571a491580a4442e2aae89f4058d5d5522b65aa5282948b5244fd2a441d3791abea9dfc57efe4aa6f8d4f89ba52a4cbc224a94a65e83504b9a6e3f6929faa89919ea929e646868fa7aaaca55a48ca9a5eab27c4489f91a2ab75d9332528da232f80d148da46244a93f6e2c697f4deaa2a56926f295692f4fd0b809293f468d3558646a9abe2a6e2c6a7c444995252997a824dd494fd545e9155baec94ab44853f97c068b951114a6e2222a0a5529aa8b755efe0fd4894b7155e9242e02545292924aafe83a7c27d2a65d57418fda4d5454a52ad16ebb25e99c068b8b2aa80834c8511504fdb4b1227cab294b32c55214aad245014c9a924448dc501a48349fb493221fa0239a645594aa94668b81))))))) (k 4 8 0x17e894649548c445694e5faa49d976b1)))))
(br 152
(br 82
(k 8 19 0x10d1064fc45232d43e95a9ec54a4a6e4195b2d0a3911aba9648d8d8734c8b276d224a56a168691f94da67e0d38fa53034fd0b43523a292524b0d4bd0b48e721e41a39b55571b689f42f1a6d5f468cf49d8ab244ee4aa2a228ac044dd498a96a2b65a2d49d2d28693a92cfc54925a1ccc88a1a91d14a98aa1c4559a8a731e1669c5592bd21686a5281a8a276c921b1118f239cb745b4a92657a5096a568b72ed62fd)
(br 67
(k 7 16 0xa964976dd092a470d64a74b12b4454bf3888ca7cbb2fcb724cab44915485422a29ea2ac92c5116eaf501092a92bf34d7afd0fd1fa40d6e69d6c2dd0b8aa4655643491564f9436d5e8ea2ecc76e8833755ad10fd4557a4542a8cf1f6893986b5433d0747d15242a4a14216428ab7440e669da0e97a328fa2a9d648dd589fa20c5f22294b754968832692419bad1435aa9b)
(br 62
(k 8 19 0x2c4a133d1131c3690223e509bb3f5488ca4b3f5e9452226ea4b3986894d148caa6979ba92ce492a528cd46064dcb529ca68ddcdaab5110ab11d642c9404b1947a7947cb92f3b897a16b733cab2dabd2f8c92db472691942ca8c8ca8c85154192148d294566e15590d4461455bad10a927cad264bb2dda25fbf46897a8893986b541565da752117655a15921296e90b4eb24bb2cc19d0727592ab5491f4855a0a922c9d649765ba1667a5288b752d2b5624d428c845894e9eaa50d242868d440d0d3d90c63a1b072256a7e8bb162b3435aa28ea7a0c56529484c951c9b37075649768aa5288b75a29b)
(br 57
(k 6 16 0x11109f20c9d21663a84895e9765f962434895ab25011574dd7afd15a51d571fb375e992d11a24e61ad518e5a840d0a4eab44f5074553eb513ab12ed922cc3392ed127296c35aa9b)
(br 52 (k 8 17 0xab2fcbb4eb2501214992a4b12b4b5023e2a5f9c49d22aa293a5aa2438952a137592bd0b12a4a15ebf455d371fb475e98e5689f1fabdb8883aad2317a9f5d93d1946d1d48537592d116a5d95a285155e8a3324bb48da22d4bf545398693ad509d152459d42ae724ce4288a2add13ead2069baae83a15925983ac84852b456c34b367856b253b122599ec9f13eb52658e0dd4fb249d2b4992d5767e864962b51746d1219b9066eab42ed924ba15a208559b3c284ad54ad4a49bac922c559666796264b443456a679930d2edaa9b) (br 47 (k 8 15 0x13ac90dd1d49d6496655976a926424d116eac48195263ad4fd16e55976649622acb15ab4459916648c92cc8b2ee7e324bb689394b61ad501b53b032f494a7a3a8da40d454ec3423c895e8da3a89b429c44e8ea651565d97a29d3d54962dd64a0209d2acbb4492538af5fa2f454946598bb2cd326e99e558ab33cb334ca7a8d7b770ab2cd7a2f4815aa6e6e96442d7a9ea1b296888aaf4dd264b1324949928acfd012926ea2a85a5e94a46d12a29cc35aa91) (br 42 (k 7 15 0x8198e40a1a9d0a764a2258b74b5115151b6a850d22add2fd92bd4041c4a15ebf4167494dc835ea7a868ca368ea3f50d4f56a6eb443753d5488aa46fd4f4dd68929564992a458cfcbb5e9514e61ad51394553a19294aa4b334cbb15729d92ab192b76e86496e5d99e85a5288b752d58849a070d1749d2256a7e89f31cbb264a9324ab1d4b11b458992b568864976a92cc5d992d127296c35aa9b) (br 37 (br 77 (k 7 13 0x5693acf2dcd32ec9e87924294aa5ba2428514ea9568a70f65bb1d352230d0f7034eb244850342d29445bab115224e1a81912b53f42d4ad444c92ed52458a922cbba991147d154fd19599514e52d86b54a389340d3b4b5294451f9b896cdc522dcc74185d992851b4b5a489f16f1543529445bad1) (br 106 (k 5 8 0x9faa491a4a50a2a142b8bf51588af42de2a2de3e91b44a8a730d) (k 7 20 0x156a92c5111074488a93d4368a710e4b7509192dd564c95240d0d2853a31c6d434ca3a8c74dc7720ca76e871194a1224509126734d0a2f453a06208a30d2256ac940417e8922290952712b4a15ebf4568c7ad91f2433b9b869af45de2a8fbf54da48a9264ab2b5061dd4731dbad1))) (br 77 (k 8 20 0x15656a224eb3cb734cbb27a244a12141c90a948a4a668590aa5ba47c4994281a3ea928a41e428521715568145114064aa92048b16ec728b0d42d1f14f1918f154eb242444a59267976a96e8ea368c940d3a96ac454a6a56a9a4e90755c9340e1a44ad4fd176a385b992b54189722a47db51f5692d2ae489168aa523263ead9b8679521456afd4b4429fa589b6925e449c552f42d0d4a5116eb44405664593e8c8cf2d4c922cbb0a18ca7e7e1faa6a5b4920c3262a94a233722a88952dd6893f545394b61ad5) (k 8 19 0x1354920d3705d5d68a8a89282ebda88bd4f6d2368ea329514fd0a434a14eb2416ecf2fc5dacd7afd15255a22588a91c592dd13e8aa7e4fda286b550122250a3222aa8889b4932bd17a4c9b4651d45ea14b564a022a45a62258932bd435aa2171543441c643f54da4c7da242d0d0f655c7d116e8649fa68a325893259af48aa1a8ca3ea11bb030bd435aa6ec441f6317e698ada6ebd2854d4f46522a54aa2baa8a9e9c50d6482c692bd4fd0d6a9154a53720d1f1faa6d25a22428aa233755c9731dba80d3c0b744942bd1d4b55353d103449429d13d548e2dd64a0217ad37e82f56d375233cd248cc0d211528ccfca49bad36888aa7ebd345ab3b))))))))))
(br 157
(br 72
(k 8 17 0x163034842a3216eaa42c53751d0719d3ec52b440cc52a592d92cc40ca964966b507725d625194e5683b8ce7b2256a599bad312a4faba4e4ad90897d351548592b716a5b92945606d51662ccc98a9ba09f5b95664c548925cdd3ca7e69b445096a568a6a7a4e9ba519ec3da16b764b1c9c9a65494231ca9649625696a2c2455452a622c95e859a06c54f4952c4a12a4b57e9254bd1f42d116e84f98ec529c63accab2c454b2444966bd6c9294fd0b4dd2f47d2323ed368a02a5)
(br 67 (k 7 15 0x13a519625489f4560ec93f448592dd0a964b6468b54d313e5195ac509728da23264229a8ab24fd34606b70b7649524fb1c6c91568854b14dd2f4d3069c465a97a468ab453e13588a92c5162d99c9394bc6ca72b0c944fa8b2313b1f222aca9297b02949a250c0c3da2250c55923455a324b72fe02a5) (br 62 (k 8 17 0x1dc4741cdd3643bb4ca713e63aba6293aa68774dd62508b52a49d53925444732149d24ac76e91227cc783b24155a26e8ce4e98e13b4d37592b7166284b15a9924a96e4a525456062031568b54274a92244fc1d926e8972dda2ab1625084552351d3eaaca5a226ed15682d4a99fa063cca5923441a6a9629ba6c850cd4d368a7d550f24e9b2c988831c6558932c52c2589425ab64225a15864a97a4650b245558a509bb119c896a7e85b4602a5) (br 57 (k 7 16 0xb51264fb44d914d4f49d5a942589294bd2541d5ac909f18d661756a6489f18e0668a5e2b4a73452685b546296a6997a25a4eb14b12ccb52f5b234d3f25b0b48da2364d12c6aa13ec52c4b334cbf2d4bd13e91a168fb468e09acb49d88b14d32fcb514e5896ad99c923136629a711584a1222919a6d1648c912934e2ad1568d12fe02a5) (br 52 (k 7 17 0x2d507314d929c8198e2c69ab6854c85112149d31d156e95a375159eb245a9924a867324ad819a2978c685b5455c90cdc4e8fea741d925985aa5da2ab1b268a16282d92c4a10a92758a6e9a71122291a2a9f9a6d14f8314dd344d3889118aa4a9f2aec6222c534cbf2d427d8a5896ad99c862ad25398e5e943152d525565613648aa4b39648d13255a324b32fe02a5) (br 47 (k 7 10 0x2a49340c5a962d1059c05a2b734c33b1442ab2214a92e892aa4856ea7a5151524b034eb241524e9ec632d440cf685add92c71a27e9ba2acb32c4b5345b2444b12d4599625ab667225e69c4469b44b1648d12fe02a5) (br 42 (k 7 14 0xe250a7d39167016aad45ab4451962c51a2ab08a96b0127da26aadcc70c58a9128388531e9a16e8531c2153990aa5256e892c0c6eaa45a96ec74eb24315625497a2ccbd2d5b225b114bc9ec5523689334fd15aa8d1584629a2ae93381c4549a38c52fcb5366724a45358a6ea4b1117b612845ab4592192a4c44dd4e4d9455252fe02a5) (br 82 (k 8 18 0x18a5a9baa9044cb4d362ac41473f2758a549625996a5857ad913753e5a978d38a9159fa46d10bd6c93f34da35504f577549fa4eb1622094cb622a91e4dd5896aa497a09d4fb15032a4ab2ccb12d4bd6c896a7d2342d1f68d1c24a91ac4992845e65b116296a12e3f89d4f946c529cab2ccb12d5b3390f63787b519561a292ad468a4aa99f9613c854c44b14e8a769b2464894cb5a2ad09aa872d4fd0b6897f01) (k 8 15 0xd12b4a72d468adcb116eab0ad2762aa68ad8389d6eb241e468cb4d34f85b98a639a69fb18ab31cb72c6aa354b7339212a55a16ed1354d98085490add41c7b6483c9a69f55467152ad0b7689aa6cc04219ba838f6c90cdb45a9a28594e6295a2d46ea7aa92b59222a255ba7910190a6a8ca07511926a99d2d5b844a0e549bac92ccb712e5bb45575912d689a6274dd2b4376428ca228faa592344dd34d66284c92c696b456e3258f45)))))))))
(br 126 (k 3 5 0x52489292bd374ad) (k 8 20 0x4048da4669a3e910898da5229a918fa1a5249791891308dab71015049f5bc54202855bcb4808a3c6d634052d27d6ea912d5baac54a2a2dca9488b78093ec71112856112346d52d1404da404a111b54b467a4552f584d1a691128559585014e4fa1531b48e1a25e91c44912247d22b014eb244b51f949924b6029cab4325a225a8f91f28eeac4b46529c8a9224c94a51542e02b509ac54894f90b34d921491847322c6d8da2a5aa0696a3ed1286522dc6d4b535a08d34b49d24427d0a36ade221f552bd04bd4754d2358d3f3f203355d9568189f40d6a4d5232a566236889529f1429ac8d0b638a34042a67a3ea5ab3152c768895504d15eb645493a0a950d3553e7f2342d1b6c8d9a08c941d0d9c8a9365399481932fa4c6d0b55e02dd)))))))))
(br 106
(br 142
(br 134
(br 94 (k 5 9 0x146cd22c4bccd559323354e4ab0446ea2a4983112625a982d1) (br 136 (k 7 13 0x4cd071335252fae857d6e67957334f549a8853d2b31adc931450ba585bd7d7133e36c113352d9229d8259a36cd14b4c4ddaf8c1a399e18d684da99b04d78be913465e25e91818bb2cc9f09b21ebea3adccf8d860aa74733e1739) (k 8 17 0xc9304cd169609928cc9c1829597a868da4e68a3339131544b360a330f20e51e4e5053591c2427b6958c93d2d8d6089392ac148860a332752d9a4c4c54a501ae9314a519a888131a62a7a2ac5b14742679bac11224f5834d2a3312d2a6c66724e455c9c544ab66c8e134910146539938c13463687a121232f50ca5a865565e85a4727202a0a631b24f09a49dc2d34960602306320a1a9b49a3c9d354a52b8484be92c0c049aa57098da1e854cc52a9a6e96a6683cb0e4ad432fe3669ac6c0abab5336022d4c52fcc98c88c8a394a72b5245516883768e67cad532eea69bb4341e1251cb31eccf0ce2ba0e4baac9e83f18ccf4a97e4a4d1524b69a73997add8303)))
(br 94
(k 8 16 0x4c49514e51932b88b4d1d2d589222a25891355194204b153889559292c54622d3f69292b8aa72d98ae44aea2a094b5a6621c48125e66cc572b894756481102b9b387120541818cd29a9896666a472b58c645593e27d765b94616ecf41d234c4b5488913484fa1ce62cca3245722d46d177070b597cc5aed10911f4f23f69240d3552632232851e4fd22c7d081a75455b98a858511e5fa9144889465496083ca74a33047d688b313145aac911229f151428da66a9ca35cc44ad1123c84f922bc9e52d28296cc57227ca72fca3949314c96a2ec9d4b4a4a821e8a296a8cb5069a49333d6883ecf4a733583150858892e4a32aea2918890346c51a7b1568a524a50a2e41e573114a42e61e204732554699b465a12748a5ad1a29314a4995a89524582dd)
(br 129
(br 151 (k 7 14 0x4d433cef670a8a45af4ad124f93d9cadc55d1c5a54a3449367a1c10f774d8fe50ece544ce54543a3899b049d26667ad4aa93a6496b455ba6b010b7334cf2d4b38098a19f01524a52cd72588a2a67019494f526722cda2fd06f27ccf15667a38ae304ee2b4ab5152d2150edd) (br 91 (k 8 17 0x14b46d33193589461de7bb714b9d8bc50d6251a7aa5ebc9daa6a5a362d287dbafc33d1543b164de5c9ca8a04e6399aa6a58f69593352e76d710e2593d52e7629b59276a34f4be178a52d49d3054d6b8238f667a1d6335f2f470c133d159daa6a5b2ea1a3617d97a3e1c9da964ed4b95a66257755646167695d2e8f7f0bf5d676a58556fee3d2da350e8e5d4bf52d434966652d35496377727695a7a0ab1fd7e51cec525619dd2d7546d5951c1dca35fab2a5cac4da773328a8acf6bf6f15120d0e6b8306d349515554f6764f4aaccd73a9a96504a2c05194268654509274d74ee568d8c113b45544b50239133b46d7bb499ea693b506ef0909cda4c13267628d56af90e58d9e33f424ed415eeef11101526764edb335e56fda3d9c8c9394ada229b5351c506537784a2b1f) (br 103 (k 8 16 0x2ccab2b4c1166244b94f91c58e8e8da86a5855966b152ccd9da3e929094466a94a7b0707f5995624cde2e4c1276ab338ab20c8f6716a4f88f43d1f22d6246d1f4ad662768fa56b3b39dca994f063a7a8e2daa74b4f4488fa5c9ac4654d9b5dd0f162a5a7a4a93f471b85a9eca798c93398254d1a3ac53d52d771dc58a7a14c7f4a8ef679da5c2b44a91256a5c48a3d6214b0fe3b20e9e23947b3a1e8fa5d7287) (br 85 (k 8 16 0xbe4fa9e534b359d3d3349e9ac5f9d8cd4f447155194d4fd33d1c2cd2a6697f7714338a32295fa570a52449db3ab22e5164a823e9b3f6cf15535a213680d9c9556a7a375622959a0fdbbb0e6d22d7e8706ed1ca3ddc2548ba3d9d1f0ff0f5c9665a8791acb160a5c1637750c66dfd3d10e33d9e76b78b3a7ac3ceebe28aaeceea62a33b514a1cb53da791950cfd50436a8a7e96a66cd47eca53da394753e1e22a7ea6b5353e3f07) (k 8 17 0x424e223ae48f172a320ed333469b2428d3638ab487a0e35e9625cbf8f8b512cb30ce9b21c43a8c83b5e8e9304eb39664989635da71f826cd33da5c5f12eee3383d895519669712e1f88ed713c5f1454cd665699c6b92e8e374c126cbf2d260b5d870b317e5a936599a6933bddc6b9bb47af85c84759d1c15ddcd32fc671dc5351551b5c6ba8f5f2b849acc1ed669b8389357c35ebebf34cc62c41fd46c90a7a6d192cec29fd46b9048ae54656a5c5cb4c16d4f466eec3acebf43cec255229499240883947093f4dd2022446d6eb25622124ea2ac95692d51501184a58fe2761b68e1ba5d7b589470914a2a7695dd0f4ba0efd2be1af5f43d47151ba43d2e8a93b4a60e915c8dd22a6e8dda392f014656a41c4719c770e649a5d669f)))))
(br 104
(br 136 (k 8 16 0x10b4642e4c92ac52b14bb43ab24a885c3cbb58885ddc5d992dd2cd470910f1ba91ce49cd75624d44d92e5196d4d5ba91ce49cd75724ed351ba91ce52a4cd0f28c4f93651af2b922495969e45999e2484ba56919e4494487225ecf80889bc843aac7928c1ea024393e424ea975898a2dcd726c4b93ecf22cc528cab2c4bb48d2afd13e22d362baa09e41ea04a29f5460a0aba795ca8d926292d22c8488645a5aa311651dd45d52a7b151361629b17c971cd095994652884ac55620eab648b328d8a41c874247326d769d040d2d364b9564e89d97a7a02d8cf335146d4dadcbb2752a2554ac1) (br 143 (k 7 13 0x4e55910e7117634a553716f4912aa49cc9899e254f62ccb5c1a6c154795b9765aa44438674b8972c4a32ed2a1ecb54d9390c4b1545321e46148ae416e5d9e6962acbb43825ca53da56b72ad2a256972ed0f58877534972cd2b51c240a3958f6b71fe1299a1e9384391e5bc9d0f85a6add0dd5b9335597630e91a83493745247d3ca73379e8959673b27abbadd4715) (br 150 (k 7 13 0x2e2a9a834d16ecf4c458a0e67a628720e91a625458d2c49a28cb6b90b583a62d714d41d234a89dc1ccf43945a58772aa536cea9ae295bf45b43d622174d51c245193e51ccf42d362ecab2dc544693cab49543894af2ad2048916e95306122ccb552b74252b92ecc5c692787a6626a93aa33b1679da4eb742d4715) (br 157 (k 8 18 0x51c54fd183090b15b8e64783cadd464396691c9c2c61228e2a7ecdd070b37e9bb2f1fa58e2a16afd49d15a88fd374a8c54f22dcc52acb32c61229298c552f425826921216709a2a662c5fa3f4975a93d8a98216658c253927b152a28abf4ee310773c8958eefd49cdd4e515a884dd273ba8e12608fc84aa2a2a667e98225eb3324b114652adcc13b9347ea3249d2f41ea2218b3166a33c8b309e1d8ee59a6e95a8e1241d2f6096c1664ebf4dd11285c26961834be19090b37e9ba84d2f561570927479518b526ccf304e693) (k 8 19 0x711074a8e30945442d4793a3649d1b97c048da2a84b74294952c4a384aa2247093068a5a8b7314b57e84c94b3d216a38a8dd18259c9d3946455966589470916e5a966fd14a43947154985292a589470954448e1260d14b50a59ec546296afd2baa2aa22c4c1849ba21ca38a9fa930a8c10cab72c4b51362facc1b612a29825a8b57e852cf4a38a9a446515194e458c24fd03d1b612a29825a951404c57e9a4176599326935ca521e7b15189452d484bf451a7b1528a519fa294815aa4c7f4922a7e90923339454a0a334528cfd4993435e5e514c12d45abf451c545a9625196693a496c9790e858b3838a3938afc6d2313e58d6e254b167a47371260d86625b3635aaa85a4727145546028c8b37ecbe9277)))))
(br 149
(br 143 (k 5 10 0x51a76b751ca3c9c374b33059348d6b84919123a6d45497e86ea446d28c91bf54b4ce2295) (br 150 (k 7 14 0x16f115858735c99d4549173411ba88cc46bb047e966225591e4b9889312cccf536322e44ed87b499eb120541848cf2ad4d375834714788867c24b1b0ae2a8a82505828cd9c51e128cc9c22ab988909408b4d54cf17311584fd534dd5898233e9337) (br 157 (k 7 18 0x1cc5b8aea36ac9bd8ca396e55c9c112a7da5230891ccaeb1b4fb49826ea478716948eaa8c9bb752baa49576f848b3c26c63f5474bcd7a8837613474be8a11239da4b3304dd5364e9505bda4c1375232cc5bdbe12b18b74bcd7a88dd28e5bace4e8aa045c9111dc1cd62c1aeb6f848c1adeb3c26c65a9474bcd7a89474f52fa28a34f62a9f) (br 136 (br 153 (k 5 8 0x6bd7d4721c53966cf2ac5ba04a89fa1af4f4f4cf4de2a9f) (k 7 20 0xb952418b69a3a6a4d69eb3a6e52537c68c151cb759d37bdb56c9848cdd4ad1d674df0e57535ba827d56c199f4757d37b7c245ad6f1578342e136328eaf95f5054f9199e5996948dfb512a6c1a8e51dfb4b0f667851c6d44da57b5b96628f095453f1b1ae4fa6a9e96653d534f559b3a6f15)) (k 8 18 0xab42d2f33d23147849fa9524eb31ae9f14761cb4d7d6f84ac64be962bf098d8b35be2a42cb72ce4f8f0b35ba1667a469ba5e93eaca39ae9382450a51a8b0946cb4a9afd4a93749cc621c9717b84a3747217273689751d275986b96f094553e230910dca351612535317ea2a514913f4c60d280c24fd454da48d2f2dd0225d4749d6616e62c24fd4553e310a7438e6a7a5e3f5639b9ae2d3090bf5661266c6e8e0fd5eebeab2dd0b938fc1835f842ac722a5da61266909306a28ab1a4251551927a293150501425fa4d091c24fda3a5e9b8afc2e4e4dc7349d665b1872dc8aa967eb5ebe58e6e42cb350e4e77)))))
(br 154 (br 89 (k 7 14 0x1274cd2f14724a5ed5a6d43ca3849098ca626e9fa42602b122a45662a088584a3209a349e51529697946851024292acd888a59633b80ae42d4f66793b1bd234bcd2425193b8b909f33d152d67697c05314650a42519404b549a3e99) (k 8 20 0x889695ed0f2b4bb58c242b6125c9a42ed0958c644950f316128c9c4546227910a2130788b2452a64446a238a8258bf44b89367c04dd1928c9018488aaeca74ecb72acb124b09404a8a8a8d8cf5e5518493346c3ca8e2ab988867a77090b3c55726e98b11223192165a2228ca135f0b50120284a5b710fd588e23cceccf49a7c7e99298a3206d3f4a343d514fac61280862a7d32771728c932648b17ea026e9394650921c511394ce7649b242973b5c622b92653e811928097224cb94f89f0cf4fac49d2acd313ebb334c52fc8ac0451d2f2ad3ec92062244467c25192065a8b)) (br 174 (k 6 13 0x4cd454b539524a5ab247d3b6350f5895143d9a12b4d4eccf2ac54676a6956679fca35169309292524855c853ae6224dd62fd454335091ce9301) (br 179 (k 7 12 0xbc8a8ae6dab09ba51eaa9ec452912a9c96d3f66e83a7666c249dae701093ceccf84a5224f098c88da0e9da8297ae622425292e53241c9e97f151cccd4644a99b0960836af70928cdd5892f16ebdc9d1b1a4734260349) (k 8 18 0x1073155f3f4609094e455bf5622e8fd4065e3f59a5f9b43f4dd40509588754254b4bd593c86f48d9a4057e810d34ed5184a726e9115e551505397ea02950735f9461659a0b7624fd528a54aa247327c4995640ad60217e51c25394c5290a384c653216ac6a8b01445153347319b09608853346693a9ca5a849b4a3588336d2a58fe51a8b09272a8946a2c44b519aaca5e93bf5155cd241faab57e2253d2f4dd079d8992c4fd8f9393351527284a2a6d0bf8492f809fc13f3b84a8c3349d255824c91980d14809325cbf693851094c5298fa022669b3f4b720f5f60e221e49ba4f4b4f484ad24293a60aa2b128c448ab6096280b36937b1394f53116e55ccd2f8891526ea7a8b098f93d29f774dd079d91f29d0f2db37968d3a3697adcb5aa6afa5eedb3e2d311a7a77372128a9fb0713784ddc5b95697b128dc9e9371)))))))))
(br 136
(br 134
(k 8 15 0xc928cbf06f9ca8e12d4f58e964e61691a0e28cbf99a369109ccbd47488bd85a0e17e9134e668da5a87266182ba9a73997a3683a6c524a525d235089748d226c88f25c67a6cbf0f649a9c67abea925699a5a81aad8218291a0eab142cf2fc5494260a9c99a5ea35e92f11ba3a726728e9590a5e9d497a8f015992f4ac3c82baaec669ccc97a0e95ac70346d92cd5544e551306563054f96a064b60e2a6add3d3166c5fddca9b36258ae37d1c988974c507a9931afaac51a7a96a7e6633298ce418aa545913575d498a9ec10a9a6ca760ccc549125b5832d9783799a55aa3535ec9f0bd2ad52949a32d9185dd5b25d0e3a97a4f53f471835c54a989712f5832f29e52c8e36d7)
(br 94
(br 107 (k 7 16 0x7b4552322444982b71164a892a7a3ec549543cfd4888d262914488aa0e3d8f244a448a9128b50879455a2ab0f29e89e4c53d4389ecc499c1c96a5723559194953d31576a9044aa491559265f982b110e284a93059a16ec12a67a4a8c12a562a7091aa636458f22247ba88a91b41b552b49e47322e5a7e8874f62a9f) (br 102 (k 8 16 0x216ab53c7333c539a66794646d254b491bf4ce46c830988724cd333ca31b2a4925549726710881a3667179454b5251e90346c679a6832591b3f4679a651a0cb3470a3ac32d4557298a3275156499a65f946c6afe10eab34ca3b1a4442d4f96a9699a36142989b2ab29d5342e2a6093726eab51d2f59899a5a8aa3c2e88ea7679314552d91cac54972244b91947d2849aa8b192ba95cc4ba2a4b91723e94250632989774e5dc67a1c439666999f63bd8cf238cf42d453990b4c69f0f) (k 8 19 0x1412362c4524ae822fca28916d7ea2a9ea847d37467a0e6ea2a33c891a7074568a4bd1f4cd254af2a20f0f16e51a452b2666791283a2a6ea1c5f9494cc4fd150e4bcf8a7216679126ea2a8728e53ecce6494b333caaa9295c8d07375150cf41d154392a5f94745c58bf5144a94e518b728d224197c2a49144869d160e6ea2a871a29a9cf023f55d3752513e368e6429166994e5997e51d1515bb84f94ecf2ccaaa9295c8d071237ea37853743993e27c95679662560e91d16da2554b166a30a9a2ca94f9a65394656d192a5562249f5bd66c648cdd454839ba21d074de2a9f152cf09e5490ab72cc3d96e91a2abf1ba42e2a59a8e9e2fcb72ccb134c6c8eaa327ca10a17e9b28aa4427ca134cab4394643c5534d1b97aa6621a22cd4b2fca733d1c69952455472b11221c895492a399469f24aa29237e8bf8aa4676b9)))
(br 104
(br 107 (k 8 16 0x22d565292b4fae44ad52c50feb70b92dcbb3065a8da4695043aa43d214c1176609e65a3eabaa292d4c5fb5926294a5a4c4b71fb4795a068783cab35f2bf9b5de6614a54954790a52256e98a2b2d0a54565ac511ac99da8c3068a2949db052396a6a4c5fb2f04c4db092727943d1baa93141c41d335498a4da3285a6b3b083ced2fb6a3285e545b5524da329aaac13c8f22552399465dca65a3eac448c52cc5155b98a26c952a4a524c8b23c976092328d31455764b5633d) (br 132 (k 7 15 0x1722e49b4f93a5d83aa16b92a4b7324bb3c8bb2e94b4b17225c9b2956e27695ae4c54f89b2dd76558bbaca1c3f5454b5355b89f48d7620e91aecb9325569515f3372b47d6e4ad4b2dd374f926252b92a441adcc9858a3a1681ae464adcbb565562e48d274c52cc3f572549565988d62ab2a5a7c469bac99da8c4c4fa51d4b4c5355245dae9314e8879369f2ee5a4ac95cb53507a96cc5fab1) (k 8 19 0x454b72a4ab14655b24b3254c11013249f3ba8e1e52d5b88ac05822748ac052e13a96a8d2f27227e5ab1254c1529014b52b324d2294b3324c13987927515202c1294fa4548aa9462a747913f2d43cec5996e609394b5622727ecbca49aca4ac4bd91659976a34d8b12dcbb43cc42dc9b42d190a35b9369aa534f09a94b1a44aa45b952949b454cc4112a928d3f3b968dd48d2d2baaa93596d3c6ea1696d653112396a6aa99c9194a4ae87a269299691a854e421f1a51aba1349aae3292265aa9a292d4654925627cb333e5a91d3c96a33952568c8b35c65a91e2c54d7196a6a8ce057714f96a928cdb453e5a95a33632cad0a03452564492b80cec28a5a21562bccc5fa089969e44595252cbc4b56e458674d976956088b215452ea3747d3f4851a6c621a5a45a62a2a8e2ab9)))
(br 129
(br 107 (k 7 14 0x60a5c4ed532c57264a1c8f03c8952a6a296ced725898aa32fc6f16218a439633b53d474d94629e96ced7e9325a92a364b51251d330f2b1cad2546d2d5293d13b9ea5ab12fd8224a9eced2b46d378aadc28ea30fd2cac3595c8a354992256a351c4113c955b85c93383cb5622c67a9f) (br 132 (k 7 13 0x5899a244afa0ec927e762beb7cee97254e413f3b9bcb45b52d9ba97290c52e4dd96a934713b5556e4e4b752ca8ceeaeb7ace61c556d69dd5d67a784b9a73b27cb79b8c52e4dda3cac16287a39475dd6e2e4c5679bb1b) (br 102 (k 7 13 0x1fd4f23ca314647a1c632fc6f1013264ab3a6ea7a5aa3a4c87a8e5fd4c9ba0e19c8741e764952da99194b507b592b4b68eab17e549624050f4ad664952d60cbc4051e254a140566608a92448b21d72cf) (br 92 (k 8 18 0x4cd6b46d2b4bcbea5a6eea467a2a6ea0fb325a979bb9516e5197e9799e52507237454384f97e8725e7c4f99e979cca3937a994597a6cb396e516ae83e2c57e664b5414e5354ce8e59e360cfaad15675865e54d2f9be04a395597a369b8bf19f7d25e9bbf55d2bb1ba2ddc57d3999a8e57d4795a364b4dd9792f57d779b843d9c35d2ca316667cbcbfa2db4a587ea4a96cdd2b46eb3631a62c44fa8d2f5995d3f5cb67a5a24ab6e152d609854dd354cd254b5ba2c44a962b725aa32ced7abe518be8727cbfad8cf112b71259bafe9fbb96755d378a82a46d364f24a9629f22a913260f3b11a6eaba51d937e8a3956cf2cc42922dd3065e202a3cbcc1998aea6add26f93276cba669bd6c99a8ab1a1f079695928cbf8a896a7cbf33e374f) (k 8 20 0x50b149533cab2dcc911696a8c2856e55a1c96a36bf27241d152085bd1c8ac049f4e6b22dcc9a286797e559464792f2b0792753d5b97e60c0434c9d6289551d2f5b99e9f3254a314a123c609155b9469b2fcaa2acb710764a945194a5fa24474e4be404754e4c92563060264a94d233cc9304bf398ab12e8aadca32564fa0264a94fa2a44054ab733cbf43844adcc92fcc534c47a74c120e928c13262a97a6d233b25e9aa5a2acb32fc9789f96ced4b4f)))))
(br 149
(br 89 (k 7 14 0x17c44ab258a96979474f1ccaf96e67947631ba9a8b98aaa234ca8ac6aba468aae4737e8d92e47396cec5b94ea389c9b2b128d7331054a6b2d07b5d16e629f4fd2756258c732b26ea4b3b4a84b53e964ed7e09f9dadd4709045b665f2bf6353d3b5581dca3abacea7a6ea3ced233d95722b8b2a269d8d3b53d9ecd) (br 79 (k 7 16 0x3752345425eb8bf52d245ba67a468ad3cb599f63048d72fd555359caa22e62a58ca334ccf28eb91cc8796cec21d7653c3665ea75c94f4b8914bd6e4cd4ba3cc421cb944b4e37833e8eafa6e530f44baac9512e9b8ee53e7d622dcbdd1d462e454b14b7172b117295b38a92accf2c4b7ac95351ccfa5c2454897cc51548d723156246d331ec6b28d6e46d33495154f592d7) (br 84 (k 7 13 0x162891fa9118267a464b54b1fb2f988594d998a472d57525acae49a93a2e4b1315faa88b921cc596cec7e82e8a655ae59e2558224a62ac55991867d2e630904968eb3a6e4721d562e4b120d2e1fa5f58c3da1667cec875389723da61fa58cc4a551b3428c8b42cab23d4a4b4fd3353d988635a4c54b9824e53d4b646d7) (br 64 (k 5 10 0x5b90e5f97651ae42eed22e59f2fe46609bb0911a429fad73342fc43a8e163da5e9199e8b) (br 59 (k 5 10 0x424cd35c0a547d6e878488dadec61bb0935d2d3f6766799a95) (br 54 (k 6 13 0x25c671470921667d8c29c975890e35946a5cc448cd333c975c8fd495625194a47982cd14e979464498a5d982d70cf48cc15c891294c919255ac45bb1491ae4c1848c125b236b99a95) (br 49 (k 6 11 0x1370be398ce4b90ecd53c21eaeb3a6f090aeaf8e6a78ce216a72fd0e4bcc44b8bf4bd56d70bf2ecb7528b7334b94b90b2dd3b609093353d276a7bf52d9185d957096e99e95) (k 8 15 0x11a2e5fa8cdd45390e67d7c5d95cc50fd668fd42e9eb1869ae52584a6242daf5d09751e4a9ea964f4cd16ca38aa362fd2f2c6ab334c52edfb491ba988aba9731a394f375318594f9799f3504b5136927662a932318a64b745b8dec18499e1faaf8e69dc8cc1276cf5c87eda49796e9db048491a9ea5b236b8bf25b232e4cf11ac166a54988a323cc12fca735e1697a4629cc13159e30466da4968a32314628d6f3b2d287374cf4a91426f092f8e643ac621e9e25aa5d1e623f4cf1e48f66897cc45f98b15305ae48cdd30460cec6090e51b34cf2e52a4f0cf43a6e3394e53d9ab192f5bd4f2475725aa5d1e62274a32ae124c489454c16b87e98a9ead266a94554c584afa9ea5a7ec8c8cb0432612dd33d2a59))))))))
(br 154 (br 89 (k 7 13 0x528d2a2a02338a1514d94f8fb3b1b2548fb310731bd2aa594621f2d21eb152ca393e5dcbca3a78a32974fb18a8c043c9b29f296679da62b91722ad0f4e4bb5891b2ed2a2ed0f5197f092365dc67abf6311c7353e1e12b4946451cb9a4a326743e72cd) (br 79 (k 8 15 0x1524a9b2c51f501284b709692aa5589562947d01c5532d528fa42ac58a152a55bcec26d765596f310afcccb3a931b438fd4a9463665e3f4d913967cb44cecea5ca42a7674396e8399e9bc569e59ca34dcb146d4bb1858d0f6725a456eaa312d51a66a89fa6cac483d2e762c6fd46cd945662b92768da1e7e95b55549252c52b725a591b4a89dd2d46315855b54f5243e94731256ea14e6cae483db58520f1546c96a3683d554923695b3c24156a32c53d9b92d99854992c8a8d3d2c551162c8cb67627b478d8a52ae5ed7) (k 8 18 0x2ad7757d0b24cb733c2ac9742e0e6e90167a5424cab2dd2eb483b838c54f54a67880992b920e67b345c99280cec5550796a36d720f094ad9c6792a4e47329484b3c549625c95707454ddb396438a62262cd4bd724c5422c58a2771f1bb2d4bd2a295074c41e54a839ba952cd4c679ba19a5c96e511ec4392707136cf5493cb48ab24d0b8399e6e862a947b5a49da17070e2329733133d526302749ab6cc4e2aa8ca9293133c5294621d2e3c98d42935a10e43594e4c69651ca4d95c8cf0d743962972eca32758a25a8dae433a0264cec555072f2b996a4a4be36d723664c245cb352a6d1b23244bb14cf24a8c942b726284a0ebb549dc21572849ae28ca5668a34bccf334b13145c98abb54a0428f0bada0e6ea5e92a3224e362c59e15697ae4cf272cd2c4c92ed528b))) (br 89 (br 174 (k 6 12 0x49507ac962a594f97ae53113e87976a5296ac93b58c244be1e4c67280b342e50927acd12e721fa51ae53e48d095da0349) (br 179 (k 6 9 0x9c8d280cec83962a592a53e5eb927280b34589ba1bb2d4a99b090b922acd426722e5094f88db360349) (k 8 16 0x2c4ab26252cbccd0b7558ab2e4cd3a9014e67648ebe951559dabe13e80cef5a811722ad33a393d9c8ab4be1e5daa43f51519b3d14e2ae6ea399c989569da8e4b9c90922ab94f93125e99a628d957a291b8ab360227cbbc8d095dd244e6769889dcbd4b25a952c5724e5236693b4a4b184853aaea3ce45c9629f139a2a2aa5a3699aaea3c04bba4e6494936c1abe2ee9e29e83a7c8ac0676256124ed4f48d9a2129f2ee938f27220e4ad649da9f2f2c572989455290f58d4f4e52351d9a2c4dd254cd8484edfa6e858cb2cd9ece45c96284a7c66a8a9894552c0491a6284aee9385262254b152d722c54b2561226683aad5f48d9a2be5baa6918cea3ce484a7c9ba67012ee937b13d9caaa4f931296025d89c97f3b4c42dd3b27eb2a585f16e9b4c44fced4f97ae499a0e9d92d4985f26d3b53e5ecd1394aa9666c26a771))) (k 7 13 0x4243258a94a134526248d3184a968d8892ab29a2d74244a5a292384a34a28b184a744a89a2c8e25cb3412e60b5c62a9458b366619eadb34d748e733d19aa2ad2a888d274cd84c9494aca9e8b9296ee4beb62e52927662b484bd3e48ae59e1366b99c8b27509629315d99afd))))))))
(br 151
(br 134 (br 107 (k 7 14 0x3048b4fc46d9280a3216e379dd82325013047e504c126831adc5d9bd0b48cb749122a489f916bab24d12dd522fcb77e89fb25196682d906a72dd82931fa668a6cc5824c5a226b2746e02852623f4cd8c9a242c6f2dcb560af41524590a5aa95a23467e91a3214a5a94f292f5832d) (br 102 (k 7 13 0x2db616054117b31089879069ca56a117926539b6a92264ab5c64e5e46149e324ad3998b0459c8b54c558ea49ebf3f498a92054221cee81b24ac959524e22cd42409222475953f022329ca92b3b886749c8b4fc5397f1b98b6450e7e3fa6628298aeafd3054387a1695a9e8d824c95599164d8935398c5127275126429424fdb2ab21e4f01) (k 8 18 0x4e6cf5b5344e5527e9b331192dd0be51d573988b19cd346d0e2725ab24a9183310a1608f28d94d9f93f98b64d11263490aab9426cc0459d71a49b25eca64e304c9364d124a94c0451e4eaba964f8bf87a369fcc6ee2033f0bf2f5b2689433148c94929364c593b042f66262b76da19268a2427e4f2fd6aae9417ea726c8d91acc493c8cddac86e89e24cc66354b45c9e9e9114728e7e9c8a721e363245ac04ad182a69bb670a75d9565696a5b8ddb38b7d198c252b71bd8298b6e770de5d8c65252d8594655cfc8b3068d99717c774989331a665b956b393939494458eeb3a9a9f9ba24cb72ad6727ac837456e3db7278bb3196645c9e9e9b13d315296095a4e4c14a4a1648969426ece5a21924c94794a4ac11425f535a4aaf3927e45bf6022d4408bac114249eae49e933927e69bf662a5))) (br 128 (k 8 20 0x5ca626bcd45c8a1adb3d5159b031aed1027eeea39ae9b235972eeb3d7e7e5b84db34b98189368c6c66957988b78dcac9fa56688b3d14d7a482dc9ba295aa6a7b1b81ca4688a498c6690a932dcd18dc9c51607254ec49c0fd20c9ca1b68aa34d255913b4995649cde5253bb891b51ececd2aeb95987eab267a7e13b3bdb47d566aa274cfb8a9a9b35cb96893b566569ac646b8a7a2e5627a9ca6b272727ea1ed72e5a30b) (k 8 19 0x17b3f256b327e95cecaa93e5e9475c94b51d574fe6a95cc4559365c90e177495997b2709dcae624c53f2629ea6b27688bd4adb29689ca56a92f65208b5c9b254cc42aeb936662a8a829ccd5530b998a8aabaca6ccac5c9aed1878d93464626296af529262d18f9274c49dae4d719a688cd1f68e5c9272e6724193e3449f6bcfc4fe764fe4e669af6724e4e5279d9396694d6bd245b99a438abcc5ae35d3f336772b8c88fae54f3353b81bf49d8bb63d0f3264f251274c52987a468f887ae53b81a82dd)))
(br 133
(br 134 (k 8 18 0xd915a5b9a30120e9fa9632460ce49caa49cb445f95a5a96f010c92dd23a4b1e5eca42cea392abf21d565495151b664e4fd0751c29e8ea68c92f65327b185ce2a5aa72abb245bc04d11565495a6292ed9ac898a9a22e8e9fc9c4fe4ec6a973918f324b793ca52b48e9e9110e29cb52acd1304c52de4e2ce9f8c645c9d15a7a6c1263ba44c12859256a52688b516f3922cc180864a5abf2925ba5aa321e62203274a5232844d55c2fe4e8aa46932169ea509fd966209555ab455ad4bd0be4aa4abf6c89125696ce498b258225664cfd5555d5125b4b4545098298ce63249cb9b033924f312732580b3417a5fca42d69294b246696b010f2d1938d124f017e89360493a968aa33499c9191564db465ad7) (br 94 (k 7 17 0x35ca49726bc54519ae9e8894552d22b75123912f244a2a96b354b5ccc4a909198a5ab13042dd235c9ae0f25bad6918b751ae4c18aca48a95628d152fd724c489255154b59ad91829ec94146b94c65260b7426243aacb1669462632b43c9e99a5fb5e2b19) (br 84 (k 8 15 0x2925092222662b90a1245315c99e2456e62963291726b8b92c662d109cd552d4a95a4a52d215721632b988b93149dcc66a48d2b19e9fa472d54491cd443e5b294c5a24ed434e5454d5314b424562accac58c8e93090b99892b948a1a972d5445192a60d1495aa73125a3065691d253f84b745c99a58b6459535564a32c6920eeb1334669472d19f3b95c945590e4d843d9e60a629fcb4234c95190f58df49d2469aa7ecd84a7b19) (br 104 (k 8 17 0xb716e6296b270832450f5199e55ae49aa62969069b24e95b5c1574d14655a92a54fcc193848d263e33d3f3065652cc9304b1988cf91c242dd2d26d7225aa32acb7324c11465b95660cc612dd1562b4ab324b71dd4622d63292729fa9216a5ca8c52982b71269daae4e8786921657010a333cb7304ab84c641fc915ed6e0be37ae45cab4c52d493a869fddcbda1c529dc4acb948906b70de4396e20d0f3bd9d460c9a4a632716e524834db5e7b15) (k 8 15 0x24eb135c9ea528aa327e9151af19aba14809014c672949fa4c632a10b929592989821dcb184909324b992a522fcc980a3228ebf5d529404c54f5fb49062a92b1306124253f51e324c5fb2d0ae3b92e53d4639b644e5355c89aab2b95882c69a9f94b27544a8c8c96a6a514b93145f98b499f8b120551918a4ac54a60cae1214b691b2c148d359285b92262983096e86ca946ccfcdd19a28b3b5954936672276a4d1539848d9534dd33e6b2b0a163cd995c3c304cf535359d9b249c960236491897535239ac244d613492133f26c64a469ab363295)))))
(br 145
(br 132 (br 95 (k 7 12 0x14755c6b8c935cbe39a7656e4ea799f53d5f35c730e6a09573b95a54a8a8251cd7959033f14733a6a24f3f568972de565dacc959ae35c9142853b24ad35d811af654989135cbba484c54ec951d2b25cbb2ccad6ca5b0d) (br 102 (k 7 13 0x7eaaccf09dd5d4e3faf67e8934b5ae55aa42a59e81095b04ad538ad55a5441a5629dae4b4ab3655a264752acd964c34436325493f434ea9a9494d5539c98b6cd4f4ec9d9ce5649c9aa4eb1204892a55ab3) (br 88 (k 8 17 0x9abf5252af2d1b248ab54d0cf2fa4e087ab9d89f2ece61faa9489ae20e7317d5749c3a9924fcec9da4e9135f924f1b2488b72ecd72d88e37992344a916e5d8936b96c6f32722177274ecabb5f92331a25ed8f1b477204a922c9d9b29f9a8d905b5b91e5593f3b1cc94b5e566b2aa4b64a8c95d4b4fd68a9235c9d9565392e569773515a5dacc296aebd9fa48aa41f4ad2d8da969fad12769fc8eec4b5659f86cc95554b656465a24b69233d3b5445d95a9d99e5b3f66a4b6521ae95a726495b572aa56a5b69244d93f6b3ad15d4b5a226f6916e5999f575ecfd3666a5652da484bd5d371dcd795e7c9ca5a29cad2ec9da7cabb5e6a2769f1a24e9524fb5c91a493757db353d3b35e57831664f92a54aca1532b9686cacaaba5b2baea9a5b4a91af312aec51b3199a867a766cd752d5369375) (br 53 (k 5 10 0x489832b27d0d4d4a4a1a5da361ae48aa6f633cb7958ee4593f59) (k 8 20 0x4344ee566ba929ad045b992a090dc09c495a9a536924b61ac1276a0a72a4a9a86a4495a1ac1a922a6a20e2a535e822b4594089f488fd245a21829924e59aaca8a4ea3d7c5993f3b26a8687720cbb2ac3bb5ef64593e59a57834a90d35c6499e810f27eb44689522561aa4a44c1cf8d9544529af410b2811fad12445dcab27d76294915b8bb264a9628731a566294d724582950b983525515048134456a44408ad48aa2688a52456e6296660a544a2dca090268acc5989f5d95f5356e95198449a2b30fe7e8aaa913e5b89f2acad689922a58a50566166689cc9160a54822ccc50d27eaa435f062ce9aafa7655a549e177413644aa448115ad12ba869a2c933c68b1454b04bb59))))) (k 8 17 0xb922c912f52735cc6a569c8b0ad2d150539304b4ab2bd6bcf407968a829c8ee6097b3d6b93c182d79e9ac59afc64b342fca76c9821b2bf255926889e97f2929249a52c927ad16b8a0cf4a0afc9552893afd334b4a598851d2b556b2c095ba7955a494746e62d9133548fea1d04499023652250818e4f494cec298a82c966c348a962dd139505293462a0bf2cd9ad9504d186bf47e9354ac33a0f9f10d4ae8ec3a0f8b159a3a92555069a90d2a59377668950d9a3906a4a726495795a6acda293513f3f19a689924fc5414753956a0cad9a68bf67626659d1d1b0a0b35faa2cacd14d66221a5f9664f54da485097e6cc35929cb364e4349fa4e524a786cf45c8938692e24d52cd2365c8ab24cc92de1abf2c5af19))
(br 157
(br 148 (k 8 19 0xa5ab20d93f53eb1545319a898a8cb15653f9597e52d515046c9fab128c92afd6649c4d9576310c731372e6ba27d5a2ccc92b5ba27cdd4fe5aa326e6ea5b4b25ab168c2414b2feaa9a90792ab4aaa6a41d3f92d7458982b0aaa68cb613032a2488ee6095d3f52d8197a0b92dcbd81a575f1a25ed9c68d3d2743884aa221a5a99a9e04f67939279f96749f06d10b5689dc84aa296a7f0313e5ba4eb317293af5460b23bd7c6baf4b35fc544697a2fe7e83a4e16a62a065b9669b13f4fae481a7e5eb5d2b7e833ad4c132433a564ae6ab949db31916d3068ab4a7a206b95252b2cdfa9389a9a259d74a2aba92ab4dd3f61301) (br 143 (k 4 9 0x93a6e2b53d6897b1541cdd3f525) (br 146 (k 6 13 0x4e4b96053f1b2306ac9b29f4acc9589391cc9f566e20955693eb116917d6283b272227e63091836455f323b784c04dd) (k 8 19 0x19c334812567ec927ca394d4fae46b85993f395caa228440c644099b395459258d494653f544792a33d6885ca7cad4e5b3150d19c992dd2724e96a6c94d6b95753c6b967672ce9faae59d6457d67599af3d16e559665cafe2b0109ea7cb3087bab462aa5a03312ce98aea40531aca7a6c99afd0c93462b070bf2ce02a4949628a310b7568901344a286cac4bfc6a74b3aea405625fdf4589a22654980d34cd8c91598c2428632a89a246559545b26e8d10c55d5072dd3e204cf19849fb2d0649a357172b71a2d753d671b3378a9314f4d97e85f99952a63158098557d31202c8aa29889d68c56132b06bd25a26c84ad62a8d54599569baaa95b4468d26126e9fa292b33442ad675b4fc9e8a32fd671580a0f27))))
(br 160
(br 148 (k 7 14 0x2fe2a7ea03450b78c899a5a8725aa32fe1a16ea32fe2a80962d71071465fd551553483c360643e5a0cf51eaa3bcac5c8a32feab038f961554c56cc2440515ba8b34357e172bd424d95251fa5cc44b61a8fa36929b26ea028ccf45e851c550168a7e4068f27) (k 8 18 0x10e5ecc428e2a9293780ae446d374adb24560649c248aa5692b5c53d6355e1e40d19958336ea59a7ab3c566e4650d22a92a32d95244250793a4c3662a95a0e8ca4a86af49ba0f03af843937158f88ac3d194952b0cd4262a83a4b372132722b1fc19374c4aba6f074353343c84c9d2547eeeab1072ba6e97b59425452fccd4f62a98a56928d14c63f5326246cab43d3149d2b2aa3354b8c95a95c0e1296a4a19b1953c96c24d14c61a6e91943525809277ed1c2e4c927a3cb462a9293149d2b49602869fa1672722b374ac2ce368ca2b034b612b71721664dc34ad494b13f59a2c695a9e8ac0c934b612cf))
(br 163
(br 148 (k 8 18 0x98a8a2b2b6a62b95ec3c47c58c1d730335d2718aaa9632b30761c9ac3d2752da2608d1a9a7e0c16e9fa98a7e59cac438934dd4658b463e1224dae4aaa5aa6adc25a9acdd2bc18a6b4561baa8c5dd5baaa6a96a9b4b059a8c8768d64644c9b698a2e4a3224b4b165a5492b4b6ba28da2a6ac6061b535554c558459cc5b3092568fc94262915498213f93a45b209e45a7e59c9d07a4845c9d074da5a528c1107689832d18349325ae2fcb330428d4b689832d849092846797a872954b0b72ce12a34f6070d09697a54a93594c572152629265e96f034adae1af3f22cb3939a221c499faa4a5ad71b33186c649a9454650d10e26c4fadd4658c248ca1286b5e06295813f5314669301) (br 128 (k 5 12 0x2726c8b321a59cc5774fe13274dd0f212a8a725a9b32540c19f0f4fd2b849af19) (br 126 (k 5 7 0x554a5434344b18493987c9d2b1314e55387a071f) (br 110 (k 0 0 0x0) (br 134 (k 5 8 0x974fd9ad93445856366c644acd9a89514095728da3090d993a869fa0e8ca5731) (k 7 20 0x9f9c4a15844cd57776049319ab0d153109f8d712eaeb15160ea1b0216307409a2206bd90aa496c2b4c5556063490a09d24d3eb1a4866c0c85525026d514d9346361a319162a8b661e3666206d58c1c30707439565296667a9b0f9688db3ca52cd3153e5625687131429a2ab18aa4a6268a4ca6cb4a8a6240b664e0ab5889f64a4c55aa298b664b09))))))
(br 166
(br 154 (br 103 (k 4 6 0x8ca02b94c440d6243c24cd) (k 8 18 0xa525298a32929fa80962d71b2a497ab90b12edb281c24cb9ae3795719cd729ec64d91f40d0e4253e26695b5c99a6c99a574f256ab9af6320e92a2a8490fc9c9ebe43d2b47d3712b213274ddb2b9a075fd989fd8d4f1facd4c5274274e29f2b4dcb1c7c8a9154051958c68c26b240d7e4ad3749eea53d27c89515d5495cecf5fcd92b43d1f25684a0683a7e4da9e998a8c54dd4950d4264f5fc78d75154f56d4341d0355c87a4b370d98aa0e6ea4a86a132747f062071541d0d4c50f49484c9d1926e8fdaeeeab22a80a0692a128da324950d4cc84c9d1b4651fbb849d7c84c9c84cdd1fdf893c552546d194251fd3868c550d4051924f09cd88dd7d4f4cc84c9d1fc7884c9d434dd031732b47f0622a86cad0952d1b0a38aa373747ed6b714535e1e83a4a98a1a2e57526d3d8a8929a298ace96ac495849394c5254259b53)) (k 7 15 0x8c9aeb14f4a32065ea1c499b2c0915a488735c6ba4d7a81887212b12fc435af674f6d6344b1d252b40c81a3f6bcd895a5a87b5c80d3c99cc48aa67274271e49d0f4dca7a8b2b40d1fc19492869340ca5206c923e9ba7b6bbbaac81a1a35d319595f52e66454fd2730d4264e25b099ba3e1aea7cad1f4ded6b723e27f0935d629890f4050da5a7a35cb94c57f530b94c5094391925b0958a7acf))
(br 169 (k 8 18 0x64c350140c5a4b32dccf95ab681a7f094c507139524285b29caa280a7f5951572566129885eae5315fa7a256a4a72d9205511273132509172cf66c54988abcdd2b4fd4926e9fd4458f0419aacda57d58e84b9a0641d3f64a93914c61213755e96acc24d74c6026ec946c9a298a4b1f013e67a9f37acbf421e025fd161e14f87962b9839366ba629282fcab9f94b99a56d78689fa8a27cbd2ccd1a7ae45cafd318a89fa56a1a6a710e35115a914049aaaaae9032ccd147d5a7e83666e8fdb49ca868fd565ab112d364cf9babe95a1e8fd2c58a0e96a9ea594f4c63e2631f95a1e1329) (br 103 (k 7 13 0x2028da4a8c89c93f80d662a15957e73154069eb927a58cc44c5158c962cd256c1a0e9ba7e4ad734550a46e92335262aea7caca5cfe06564cd52cb196c2446d2b47d72455014369e47e129888cae57a23e96c24fd4669613f8a90f4e4917ea0284d642ce2a8fa1280a1b4f12d84ac6a7d2cf243d4f4052523e8190f52e5b09465621fa5ecc67b29) (br 91 (k 8 20 0x4553340c5c64ea7a870d213254651b1fb1f11593a668da3ea7a1c8aa328fa06ab232bd055519284c9a497b0d405154264e8da6e425013f606425198fca498a028ca1249d3346d1f53d0e46503425565e83f61a8aa132746d1f40d3794d9427b154657f2126bd9d2995a968d82ce525ea7b1546e6e46495a07098fdac8ca3e8a91b47d4f4391959d1f52d4346d37b593722a9ba8681a368ca3f77c191f455565e82a4d1232bd15d86a2b4993a6681ddd1f1034ae133794d642c6baa7ad12ccbd8a9453250981864c9d3142495c554340d33869092ccdd9290d8d92b46d3156cb38c828d7a508ee28d3e599822ea553051b68c550122a9e9fb190a1214bd5264e81a56a1c348d9374ac7b2869bc54c181c26535f) (br 175 (br 73 (k 6 12 0x98b16a526d4f1524d87353d29838ad2b9035266e53c245897a83a6ed714914aada2a59cd64e5ee7ea1813839079b884d0ccd55d3f4de06ab) (k 8 17 0x1156ba136b06c6be0c2447d93a124d8a16baac519625597ea50d7c1903b58d940d56c910a6c97a818d72066cb249e962a54f98c26eee4f60e9b9ae17b2724e4dc1c5e942d7559bc8489f6b840dae9f518a335925464bd374fd589274667a2f4b35f9ec28e62455254650129d7219262a144566e53b644566e83c0e12434fd10b0908551c55ae4651543495a6f015cc1930d4950993919959099bd242ccd18aa1e80a1a26e32a1136a7886acca993a6ed922a669ba83a4a86a32bd26e2869b43d4f4fe0f0355cd4526566c8c9869a25153353d434ad6b5e93381884ae4849b2c9292819b2a54f859e86abc3c87aaf0310d40692455426c97a1385ec54dd2790d3f501b3c9ca4915509195e94a819bb2b22aadccc8d859ca787a67154ad074951946d7246d2b9888da5685364a1a57038488a94b2b41d336ba7e6a87)) (k 7 14 0x13109f40cbd51903284b32f59a4c4d93367b1520e8796795c6443d3f376624c6331f2328194f2c60e2034f56e1e405074f66e8f896a3e6ca06b123f752fe1329109466aebface4b4dd4c69e83ab6a1a7e9b9154663e21281a7e4fc4364eb70753c6bace81cac98a56adc3d1f4de5359))))))))))))))
(br 103
(br 126
(br 94
(br 82 (k 6 10 0x22441a54c54344a98a914b44590e4799aa92b4408871153cd66224465e25244a2a7908598d333cd2c2b4f32f98931107112e92ab9) (br 102 (k 6 14 0x12f47443d034fd124752f8c892a2682b1044932a72c4af2ce625492a4888ecc48124692b915224572328af29d2a8c94786c44488b941a222e51124e3b21) (br 92 (k 8 17 0x566da929c4acd84810f2912c248dd48ea1f4b23a85cbc5693eb12768aa3e949155156123e91d56ba23a8acec4ed4b64eab2f4cd2956e0629eadcb5854eca9515619ac444b59143aeaa591d978a5cd5332b3291594eeaac8afb2f88d2426f3551cb7585598ea1e85a468a8a3a6e9f2ccb788b442552f3992f4452328e29cd3ae8d71d4389f2471d5792948d2f4ff164bf025550f27c99a5e5bc7499a5311bb9254a44aa4b1db694729c3291a9f25f1d9d9495752948c4b62291a554ba2c6442a2a92a6a5553555c699164fa1c27d0ec5a764f1746ba587327c2dcaf554ca419a68721e4f89f147225d1ac4e8aaa890a27c559a9e53f4665e29c912b49f58cc42aaaf2aab34893563571565770cb6d4f88aca5595689adc66211a9f22a69ab6765dc3dadc9db1ca727699a164d65f670d356aba98cdc3793791c1e3b21) (k 8 17 0x1231d23204a9e53e91132b72cca78e9031109548c8f22c934e96e568a38f643906459664dc87498955b8df1d1218ea5f2342d22d111256888acc8b23c4a9163893e53a1e3ab111656aa4488952631d0b320d2a1252962a3298a462226e9f47cb8aa22dd37b384accd37ac8b74dd0790c7441cf220aae5b8ba3589f4395327d2a22f072311d90c2c489374f95a59c41add378ecbda25557158c9129cad54889344c52541652a2554e4ec7421ce645a7c88a628c9164aa4562af))))
(br 110 (k 8 17 0x3449ac84486e2aaa83251032152d5c9a30f103526621e467668b14d6430113268c342e4cd908d1486124861a8ac8c4ec58cc6422c427e6b215c858ae491688a5504998492180c2c5295e10f20d0245d6457a7cb31a74b4bd7212d4fae44557257ced3990886a1d4b2833d486124c53b2bd212d60241d0143d63292020aa3e89f349324eb44c51169d9215753e9aa06b126e9a9328aa53015792125e8aa67034893b277034d50d31d4a1595798e5b956d14042cd322ea94294d181a6ab1166ae87758a466215e55a64525414e52159a444c60690ac59a2ce9e99aaeb1d21346121628ad3d311799aaca594ca42a2ad121e3393eb32b29a83d1a47fa589b3599ac71319da668a8cd4c54f97c0c4c51581a444dd35426aab88699cc857311) (br 104 (br 142 (br 67 (k 7 14 0x20c751252a4884fa55321e4934e5090d649a655a4eabc8d23ec72229189d2b48d22291d14ca1741252e378a2329a4992352a15e9d254ad2648d9a9671a5234862ab92a699a1625448d654b8fa46154611b4792468e48ebe2bc9108e5eb709d3a92f9a85f628752b49f2352ab1) (br 88 (k 6 13 0x7d0732bd419bada80973551112bf063a8f6a0cd42252e4e8378f47527d5e22c7b5c875274fa26cb91f4a22bc7d1844b8ea11a2c9d558b946a5427d5e3089b31c9927d163c8af26d2ec50972755eb5) (k 8 19 0x1354b537404bc933412671916a314f2254f626475255221d511266daa090f51d2350ca4cdf0615e48a548d2e4b50b8955044a254b92644aa448d1fc4a972c70eab5198c516e55a54b52e48248d1f4cd372782455e2891a4f956952d45aae45a8b4ba50d4726ab1c7ca3c8cd75909962a6a5a9722ad3b53c569cc19cde4f8e645abc9105c830ad314af4b98e9b08b20d5e6396a774a94725b1f16fd5907b18e6819233b35d9c2ccb73e8b51e56d5c93615a5c96a7948a822e46926c9e2e44ead4ba27c9d116c7314932b4b54ad2c578579226296a77b396d18aa292a911fc57ad56e2b5315766e22e8f2f2469da6648d3b2cd6e4ed4b50d03638b2abc57a13490afa9cb511183b7aa6a5cee6e29ecfced7b52c9bd0c9bccd0342ece4ec4ceee21a6aaf2e45ba6e5e2925cd0ca4a5b3752e0f21))) (k 8 19 0x51cea4fa03110ee9b96f2f132409625049ca03111014ca73352a85765f1125f351193a93e2bb1142e02b122a8cddcfa24685dfc88a328aa43012b4d2246990ea1a53e41a031110b4fa02b1b684fa02b12464a90a994d44a8552a58a42a0311ac91f43515b1abc0694a95247d124e8824c8d6af11f5798e878893d91888abe6a46d142bcc74e962348e65696a25e9e962af3e95b5250f3110aa68855889da628fc2d0f4566a4e53126290c1d194564625ca7a6335514bea9a4bd1980b421a479bc897c049f58a5490c542bca94a9748a9155153b4aa4265028df54d2645d2c52a9d9b4879064b559456028509f42ca3a1ecea58879793258a7622b911948d0f978798592351531a091a911554b4b95353d8f93710f5950bb3cb6229889ba3e9dc46424691116288c866a8c94d2aaa38972ad3e4d55ab10b11a55a48c864709)) (br 102 (k 8 17 0x58c0452a825c93214e55c0d621e5530f47c598a92cd4758c648c94a43d2180c3431e829893f8c89da648d07557ac64224a98c251986c8c868b12e4834e6473526e97a46499011272121252d2566173214652a283094853126242a3eb915d9d84f8fac50163849662a0ac52112f41e4298a8eb928e14aa3a24b92c65f01818b9265412544ed73214266b1d047d81aad648d16b7d5942457280d3457a7741476422e45caa66a2349aae5014a88aa4234cec9093645c7c854058e4053586c2c48a125c862cbd194c552585014f51923280d757123a8ca3f4963898a9f3b4f45495e4c9011f56262898df5732f2a257cce06524953223e952d2afab99a858ae257952c55853d2e64225e85ce5474061b11) (k 8 18 0x10b455192931108194a322e8ea27c81a462229e25869c453e48c849dc0d62af0951e5524c91158a949084fac61611faca5b3920f4743e525294940c4deaa96c8622455214642664263c2c4b64311c092951c9f43eee091acca4b113994963211554b64281a9311b68456b329446c64bd234444dd2e5aa7c88d8d5511141d254fa474716290a9a4c92188a441a652a68874bd218899e76b905d1d44aa955244532206a4c457220686c45298cd142a2611c4915c8c7255414644a89549632494715b653035884a8ba35c0c2e4a54a90ec7206b18881c44e56d4b9a695a7a5e244af9bac45552a27cba8888a4cae6431d04fca458c8e7e1624ca229f162a091f88d54ad2469dc76422949d27cad2a46b25ab915b212233d132548968795a4fac58e264a59631d484a9a7e90c8d115992343e1b09)))))
(br 110
(br 142
(br 88 (k 8 18 0x40d49314b33444a90b314d38792934e672d088a9280a526d96da49cd440f3750645a5393c894313a87a0bd3c9d6aa3298a4b4c5248694a84da5c554c53cabc952a92f2ad293242e6c29ea82aa912b4a72752726492d5ccd446992651a65555e9536c849885d30247a548895ea4d541543588ac2c590892aa25257162c0c62c86729112a254fa485014890334d4ab5242089264e63d916a71168f2ae0626c8f23566cd) (br 128 (k 6 14 0x890c744a6aad16e48a942e8ea2946d2551294ad428b0956529568fa4491a4894a2956ad11035a8d12d4875662a29612990cd31d5a5289b1fd562156ec9) (br 104 (k 7 14 0x95036a54ad4d55e1d5355cc844d426c7157a5642a8875324ad2245515e56a56727915e4f98e558511a529569925e84a93699a8aaf4c8953e86148573150579d46511b454555a3e91215e4ba1d215c85c96e57a1d4b0917a328bd3a92121e2a13e45af52a455452549b5787f2350b4254a9112a50c7f42d222dd5e5c9394b54ab5) (br 100 (k 7 12 0x8a9e4610878a9b54522a8522298836aa29529485558ab5c9414c55acd18ea9a0686aa30909f5c8a7254a56384c62aa2a7ca55ea444f93b2e54e4998a13148a7cb95e8a75b9514248b5589ac0c43af55b21) (k 8 17 0x2ac59b1444a923ca2a59af49ca16a50914f9665b8c727cb35680c518dc5493c90e91528ad66c242550d5297a428da0d64aaf62a29caf23cab668c52dc26d0b5293e5696ec715a36acd0d84a6231d0d94a649597a9a96e4b5152d5394a50925a8aa7284e0cac9225aaa29ca137525a8aa7294a13673c888a137154d491b53527284c0cb326b312e818485b3922c712257a7c52c0d352f451ca581a6a4258e4f97b830c7b3aa6244af4fa065ea6b752724892942d650e4d5534ac9ca63032f65e1649d95f711b55318eaad253511688a130312246acd9a0eb2d215494ec176b2a0a6b030d68d92f110a7638da4f966392064f9164518e3696645879184318f285196ea13e792b62a4a68a5a9a4a4a069da34539224faf642b9)))))
(br 136
(br 152 (k 6 13 0x68aba574a763a1a9b149575664f8878a751e5eb312292ac4af8197a86b4c8aa725c4bd9ea9697962b725a86c2c6c49346d9a3362b35) (br 132 (k 7 15 0x324d1206639ac9ca52968b7324d19e8af2dcd1ac9e42ce29a7d715c94e5796e2dcaf6884ad2d51d3b42eceacadc9f2563fae58e25696a36b92be0687172a494a62956578a1599254b606cd03a8f35519485277255c8a0ae5222dd7550889244c9284b72cd8b21) (br 102 (k 8 20 0x4f45c94e58a1c5998e86a429b0b32c58a3f9361633919c9132501b98a3cd4762aca5314b12aa174f0ce2c8ea4c96241a02af139546ca3d8a710f57137479789a98b0348562858b15952f42e9e92e7c5952343473cf8b929cb14392d405364ad5e4d4a3b143b5444ad722c592809550ba7e544555d598674058e4be063261a24e423149b14762937a742e9f8b16280921649328684c92264d04599ecb12036542e9f8117243503a38b9294b1648b987a037708b95885cad2a404a1264a529d8e28f5134cc58186998a579632b43d399090186d645291eb58a0ae5013248a40cb32848f2aca73d886b4c57b14d214eb3236a3a5b035890f4550d85d8c6393581aa2a58c951e669692b326424d4c79ca473b) (br 157 (k 6 10 0x34c99aae90cd499a425eadc4a5424eb143caa2496424862a4850a4ccc74eae45c8358b659abd8a266af4e5a685a444b58e4b5a24b5254549d9a939326429b0799c922428959e4854065aa5) (br 71 (k 0 0 0x0) (k 8 20 0x2c41d5424e9625e9333512258b149b083264b19597ab7125556422be5a9c965554f25053326e2a07963a672d216a88ca9a98b212428510346d0e979629d12140d39aaaba9124315a791b2572d1553cce49a90b21245152aab29554295548a2b59cf92d2aaa8d64326428525a6d24a3c94faaaba9125a9d141acc572a14f46e4355274aace565242acd74aaa532524315c590b0d2a0a174b2829aa17212429693a48ac44955d45522455653c91542d670212952541aaa9a92a6b212369d456ee1859aa9aaa98a48ce458cb4aaa9a9692d9ac844d643150914e6aab298a485515750a8ad66da25a48ac54b27359456c6b912d4d5490d29d5c842e5ab942922a5))))))
(br 151 (k 6 13 0x515772073153c2369a96a8a648a2abe6b212432925b0b1455654a4887946d2d66c3c909565b8a92d53916b45528acc05214a494a43315785995ea5156c94859b0d054b359294c951f) (br 145 (k 7 14 0x484c90a124d92cd24218e5b94f4eeaeb79bb1ad4f9fa6f215c829d8e86b2464c859b152ae638fe488c52b4a72dc4fabd0e192a0a52258fe872790d1e5491c57120491344ba2dcab2bcd6216a526e2498eab8ff4118e86b254d668554c5a0a3446aaa62ca4aba76c990c24b1) (k 8 16 0x48490ae4cd11f45481a08a0cad4f4fd4b33495a3e989e54a4f5454850f4c455aff1f45525648a2cad0f4c5154cc24a0a924f541526122c5499092198a5b0119a52c348d89ed166290921578689924c92b31c714c4d12ecf48f94b4f6565a46d9f98e7915e47c9ea96af95967284691dc8facb592172d63a1c47cafaa8ca62885c7e8b21848a2cad0743c584ad4e4875ca13591425e8bd525722e68b218a895a8e9fc253121287c861b290d131d0e21c6396668cf54b8496228a9ec248aa7e58a973129b1f4b5290c74ae125ec961613eb95c52b4e4d1325091724d99a4954d4a6130b90a0634d8925698a5b0b1625a9372d6532140d1580cec85a06878cd13b2be43294062a92a1b35)))))
(br 128
(br 102 (k 8 17 0x12b18e9eabe95d3c81a9296896a7b03a1d1c639514952da3863cad31afc6c54d4390a5663cdc5155157e069f8b6abe4ad254327aa2a5b03878afc6e5640d2b9284da8654a4ac925ab1908a92daa1d04a1d642369322cab548fe1dd36c98697d565473247f103a2903a5a5686a5b4326c81d7e3a4852b476332f0b1514c99094a14e3bc0ca3a5eb3a6eb34863b3b136a89a68c91b575194c5524649525a92aa6564b51b53d6755d371254b54f548fe8ccad8e2bc5165e87a769592b4ee4a96aa44398e7f14e549424591e4995ed328a92c660634d3928ebbade18e60aa4afa7c6c46d2d549372f86c4429c972bc8891a6494aa916a7720496a3a42b46c6a565620445ab2b15949db251d908a0cac52cb521325114761a484855cc21d8b95a42a12ea2bcb443e57114758f0b) (br 104 (k 7 13 0x4a5352c5094ad0f46c87c2c9098296909564993268a424ea26f21172a298294cb6ca2bc934b66a10f2d10f092c54b1d15e4894a40c2bca55bacf2f2373705156ea5ebd7731e075f0b7515195dc9381a5b478ead44a5112955e4bc874863a84c349d94a4da7aa292b4ec123754acdc4ed2b672d42e4c92452aa513d95a768726a9b96b218ea7f15) (k 8 19 0xab1f63a950489371d2bc9095f0d4ab04a1042e1a9f91d4552563a073d24b4b13f4e464a73452bd4f4761a81a4b2f10d97a1640d2d8ea76956090ea50a5255118683ca949564aa41218e98d2f2948d8192a639524bd3b2951524216e871f53b16e5610e954bd2181a1a16f0363c7592ad1098e936528954749b12a4dab582b105b91e5392e398ef034846d05bc0c7748b1d0d8e8954355e234c74354a12b4c68eb3a5ea7c0c3c962a564ad447525528955a85cd3b8e88555e12ad0ab8190ab564881ae6c94ed1b27657a5b3712a0da9564c462ab9)))
(br 102 (br 136 (k 8 18 0x5ec5796260957575a47f09b5c9511fc9b50acc5383fa1e2ccc4a1262b93151b9a8abcad0f9689ba8f2b9293557525a4aa45091510b3f89db8cd57214a99284a92cc9aac58a192a92e4b192b1c98a5a3688359cafb1ecdd5ca751e5617262974471cc8ed3e76293354f5318dc0c9ea6a96a6e3152595ae264a3b212161525598e2a58a4093260d1ca3d8cce25b473164395e2a7024d6625056f59ec64b1473398e4c9823d14f85a5e59959394646914a711e45289d609565ea04539566398a9941897a0e8587925cab246c72f68e4cd0bb18bd2ccc595aa48f3a939464528c15395657a663a42cc74ac60869a628758d4f1fd522a58e25ea9284c14d8a955ccc28ea7acf6334e6685a474528a55abab9a564c60e306670309ed15774768eb7a5e18ea9a7c6c549825597a4c9432164c3491) (br 132 (k 8 17 0x31cb31626498f25484524afa091964c3415ab15058a2347fb6cb4a4aa69fa434d2f6368fe257691b47f81a1e3153d40e42083629368cc7c775952115a5294f034b58e2b44958aa8a251928e91ae5662334748d2b4953986c74639521cd661664da326d2c6a0962a8b1d218ececaa95757e5615e9690a75324ad5892b20cc94687f26f5ba993753c53cafaba1e822b46295ab121ac915e4292196ae63b3526a92857ac69721c670af21d63aba7ea759c538ce959928ec847f4586489795a2cee4aca52572514b2d12556c53c8d3bab95769c67bf957bbacea7cd496cfd5225a9ad5c3989721c9b1ac909cd63abcec50a5b3f142afc8d0f0ad294e64653645c7d8f0b) (k 8 16 0xa925e99304262bd97c6454a321dc8708da4c8b549494e531699318ca9cab0a93b95a559429b97b244acad978549372f64854b2672a53163269e57895db54f2eec5a9e4db253927e8da8b3116d50cc5bb8a74dc84aab0a62c665f4109ca85325e9412f5824ad732f5398c8b514e55a9e4da844854e41af5930b25e858ba2657a4bd2350829d454c4ad43b66bb916a78a9204772853655cbc53c9b5097b0b64cd499a1e9c9494943d132a4d05194e5822acad254bd909211123f916438a71fd8f0316a7710353ace438ee93262a49a685a3290af5931d))) (br 132 (br 98 (k 8 16 0x88a16a94344856221cb9244a52c52342d424fd219d9752953d2c49ea3b21888b1486069f09089a8193b1148d5221d4a932dc17d5b4de7a4392d9088fa1f2d5895f43d2d2971f4ac8fa42a4a5aafcde3a21cb1087486c283a731da992d12696a7283c768e23a9ea2a714dd5b5244dcb18ea568ad7d199d8969268d2949d2769695e52893299a88f94995a433d07d9ecd51514acd90f17d632d1625998252c7443a76221635726c9f2569f8f64f936c729e8fade162bcad2a4852448e9927915e2a8be6490743923210fa4b91a56a5a8eac646d1) (k 8 17 0x3242ab1d9ea9a94992ad12543592548d14b5252dca988a744b50d21a54a4ac99ea94136b756cc7529925390d54891db481a0d5b24a9ea3ac95685695291b253a8705155a52b463a92d2c106874f54b0ec7112543a7aa5b255a6b26a64a8215a94a06c98684b5034ed5ad12263b2107d1c5315295a50825c72958caa512e3893a8d48456d3796ab5a2b109a429252151f56890a9729534b120427cea9a8a2934af2c53b1d6890b47c8d8a860d2b16265688d1ba90b1d11f68c54475a25d4940654ad0e2ec75a34b2c28a9e54ab9042d4a56b463a968c95261a3450d358c910b0d49642136a52b562c1)) (k 8 19 0x4cd5e9512b4506d5155f2121c27c9a93685d3d2a23e9aa546ba2a42b94c44d9554d47526a3ace5035c9395993340d564cd5e29aaac6415e792c5729ccd50b9689726c75136af4f52f264c931cab2ce8a2e58209d5c9825589b42d5e9512d535455552a9e9f62b1d17285826d0b5ca1cb14e8956081952d8eaaa95a1e4193e64a5459d3d96926878aa94485263e852932af2748b23caa13eb93185c94247c850f8584c926af132b92cca12956e2754530632bd28234a5e1d44db252b9d833ce48312d4569f2b22a90a7caba676305b96a435909d455214f89f2767345578951c44ca7a90c545295e59a7452b063ac52e24d672b18abcbd21b68b52232160d75bf890a7b234d49ccbe8a4e55921e2bf233d16a56933210f2368ad4ea1e3a12eaf4d8b54842fabc9cd6c9b98897a52874755925f312c6ac8e2a2a3ac8cf54b0d))))))
(br 100
(br 136
(br 132
(br 110 (k 7 14 0xae5cc2c8d314a3246bb27a51adc5d9467705bcf49ee84d9544c54ac842dd2a2dd475189dcdc8759cb751e7a5bd47a593b48d0b41d0f90a7c43d2347e165b93b4dd6760d3d16e85c84cdb790b2dc7659ccd484a259c51d6e539773d3352133b1c519562ad235d84a99c7f1846d28c791f4851468d2e56ed113b27d72559822429f2958b03) (br 102 (k 7 12 0x27685c551b2a6a390e919232e453b052a2849523cd328cdb2b1dc42cc14aa4721125c88b2b08e29894209a2acfb31254a15b483c966aa90a924a98cd49a98c6f54676495612853124a98c561626ea6c95612853191b1c8aada26aab1539aa833b5754d98ac214b3b4ae4b03) (k 8 19 0x54adf3d276bf5c48789f9b956858a5d7d079dcd45768ea5a6e2bab7aae9be167b2b09d5367695c0c68903344c78392bb4a46256b913d9aa542c44d27572b0a4a9eb1caaa4b03043b1ca358956d1528a52072560c742db75368aa9a3758e8d155525a693a1534ec9b4fa16b930447d2b4d5794aadc712845193a50b46ce17685a551b30ab7b1c42d2b2b16e4e95f27576d19e89ea54c72373540d7e26e4f66a9512a9f12a38a4a50a6303172d1428b6a4a954f4a32fd0317f2b27b354684952a498f243dd4b79426890e49d9c49cf412363d756766571afa6a81afd4b1527a90a4a8d97e21cb12548eb448fb1a92aa57154cc2cad0352885aa6950d99da368595121d3d95aa69f1464a90e4756e5db4446d6e5fc0e2a276a3c0c28e4a8faa469d4c28e3a8ab445cc8451e6a90aee0e3448ec8646c5)))
(br 110 (br 102 (k 6 12 0x26c87a1b0b049a5ea7818a742e56b114628d164dae403718d3a33a433542d2a0952a8ce86a43353050b3690b45aac4388187b3b42c7f4d84a91a91cec87a430b539424ec6f21c8f5194ac7) (br 152 (k 5 11 0x40c29c8346e6a4da16d92445ba16c112fb289baa9555bce44897315) (br 142 (k 7 15 0x28cab256955249e848cf4b15452adab4a27aa6a170a5b42ae5ea0d453d42eaa9a85e9765b8c3511468b46d8b21058933352945da54f24d4da62923391768195652463ced0747d0f48d1b438a72acd22f4bb3989f2aca72ed1b488b98d72128d1b5cc54589765582ecb14ac84ab40c8b16ec74d8d229cbd31ce62c522c1) (br 82 (k 3 4 0x9d21431666316733b) (k 8 20 0x24a5565f030a31e5514a8ef2127c29ea3adcce289421449151982c73445cd3546e42a6aca9d89da4a9aaf721ae89ad753b4e84d93a9dcd54d5549a9b56531521246721519da8c5055d54677218a9212769d10b4ed755190b90c572a2728dd54bda17212423290b5d5952524315c586166aa6aca62923392169ac844ed0b5195d5564315c089da169aa4b212744ec8b42d4715bb93b1e55118a9124285206a8a745189e358f2438cf15b691b27648ce42573b51c56c6b9))))) (br 128 (k 8 20 0x11b034d52b262b4a3626a85a954da2881d36a260c744ea568da7613ab7b38c2388f24c951448da16e4f9569523d0a27cb710ebba8a29e9d4756e55a769528c4e91663afd724749da633d28d3626aab26ab76b84aadc8b27d2b468afa7c4daac9a9a24fced4b1527655a162be9ba9f3b1465ca8b47232ab4be0646d25262ad983035493142d1563b34a286091b1d0b760a62d7182a5156979a6cd998a5364cd95a1625e4fd7d7b34c8e9ae54ade370d) (br 104 (k 7 16 0x214792e49d0ab1368ca0e91a555513952e0e8da67355153a90c744ea164cd0f46c98a9a91ce5458ea942ac8b4a9462dcc72f5ae988d31c45192a329e54d12a6d1d5722ad36136b94284da16ab2f413ea328876438ceb94e88595634c7649a8c954f54b1509f2469ca2a36946b72c5ae4e9152763a1365521c9305124d462ea746d52b142baa526d3a90c34919452749ca064be8a8dc354a4f67629662a9) (k 8 19 0x262608c1a3aac98a9eae9829c898c0c6d1bd5b3069634cc1a28a5119538de2b97e55b066690cbca3a969ca5e60a432b2b66089b2fe5f1b13355a430713d60a0e28b3153d3555c98c65214bd2b9cc2c2a6bd98f7554a322ad825151d4bd4f57e368594590c8c4d4bd28b251f4891459aa0695b154a1034ad8aa5a7a1a0a942d2a40d1b0d2333518286c9440e4a44a9413695aa855a46952f67b1508b2a53e21c93529465fb15ae495351365ec35159884be0695a4325454b6a3692cd42a5514ac714864a9a93417a3c90a71929649293146e6b6153426b3138a433d05155331539367d29a9e8918833de0891c94e276471da84869ea2ac73dd4b3a2a50bc882ae7a5924454b2ec4a1791c2925bc854a951541eda952064d5459893b1f69a83a47191564cd1b42e624ad2146cbe2acc7368551e51b4864648e0f0d66b64b9)))))
(br 142
(br 128
(br 129 (k 8 14 0x22a436b25fadc35e6695a362c56ec713b608c1296d24a52ba693b4cd356e95198d1c9db264ee8f870bf5b98e4cd2b2973b4d68f7f29652e765fd43a38bf4ecab2a260d1e668dddc4f8b1224bf1ed6e5593b50d414c51b2765598e5bcae8f6f095c554d3047b5b9164998e26694a7687558b4a1c671bc932acc7182b7a3d9cc3aa650e7627c6734e8e156871435599ece26c51ad4c12fc936b9335051b4ad472875363d3c4854b516864c455b7455b06a21577759ebe4c4dd9a8b512a34b056f2f) (k 8 19 0x6e982a6a2a951dc9f704a2a2ac70ab27dc195dec95a058516e859564fd748aa5f53182988b7a6a2b2113749e2a98cd42be5593294b064e848b9cbd3749d0b90921a99152d5a24dd2f49e6a930a2b74b535ccd97a6e8588692a9598ec11825299add182b0a5f699392f10ab727ca3a4268a4e362dc5596f3746c5bc9e2b4914a6e893ade97e3cc3a1260d9c97a6f5325e9b9de42214b509d439a655a6e2e47d21d6e484d328c43a4aa6a5e5b0fd4e952be979de564548aa626ecd4439ae97a6e04c853e09356972558ad2acdb151f48d3742c4b92ae12a52748aad5a33b))
(br 132 (br 143 (k 6 13 0x232a8ced6b6149da8eb742c52c8d7b2b2a588aadd0bb3b44a6ac22dd2342d3b63d4c639a63056e55a4651ed6b0cac4ae8e5baa703) (br 129 (k 7 14 0x16eab2eed38bf6396f3b54d4b0dd9d86eced8e6bd3ca7dbc5b9155dcc137555466764ee9f672ce454ddaf982559155bcac2dcddafc6c304a7b76768da829c862b74b7306569ad1c9a95f53d679c82e5464298e60dd492ac454556cd09336e8ca1d47679d8a8ced6fa59635456909126cd35298b39504a0aa33518b29a389ad1e3707) (k 8 16 0x58ac2608ee40cac20f352946d58902b0a7d21102a094a295622049eb05411275153d4952960903652478186848d62a8cd53e2b4ab4a50b49d1b48d376890743d275953790a4c254ab48ed22d94640aa21b4911baa3514538dd939a65156e5196c5bace28e6e3764e770dd4aa065622a91a548d1f44e5855dd4a2cea383a46c512b51a8aad2e44655d5352b51a46b1126ab68895375193453554c57ca0d9d2ab784a94e83d9f32c792359da241f0a20f5512ad1584a7496ba9aaa65b04ca7b91105794aac2929358c9a254dba776384a98aa2b754d306433b))) (br 110 (br 96 (k 6 13 0x1552540c953ea9cbb10390a7aab20634ac41fd4e732b44aa768692f2ae06458b74ecad40d8e9b15686a5656962cd) (br 102 (k 6 11 0x292a096361d5122d5651c0c5594645a3721097c0c951dd2342d4e40d572b12b0d1364ec6f42d5a5194a2473b40d4ec7) (br 138 (k 8 18 0x2dcbb2ac8190a4ec6133833a16a248d160f4ad14c7f40cf28da1c518bd2ecf2368b410f5158d0a368ad254c52f4f28d8dc33a3648471345313c8c2410c72ec8543ab22ec8b1b6423c92c5b976558acd243c912a48c339112a48e2309034115a4492a4e6ead14c44e67693a0e87c850e551464d94e48d7621d565f06d4f461a0a72136671b47f2ec7922e4268890ab662692766294e498a2ced464d976730e28591a58c6722d1f40d564993240d365d48b1e546638991c58a2ad4e27c45aad1f5da36911415650e40d3b52455922854e6422067922d46b9) (k 8 15 0x30863491c4458cec3a36635452364ee0749a8aea2ecc726cab5d455a5465295a24957598a445589f2ac83a368712a5190a5f1a451a167310ab910b4f9721555155a457a107a8916e2a36856244f8fe97885c2a8b615369210e5ecbc41caa218ce45aae0653d039dc8429e0663a1a6892ac69034ecc734495436ea12aa2c0cd14352213ec6a5e55a8b034ec921223f95a62c0ca4c3452cd4aa31cd124449c34c240d3515495244da525034ee4339)))) (k 7 17 0x5f46c7114a98a0e2dcc5296dabf89a38c0c691dd650b59093a38923224712968abd2464e5454855643855b0446e9245ab24aa82a514993a43234c493a3634e438f29381498264ab60a43494c6ca16b2f42cee34d331a71b14530693274857a0ad43d1c60a428ca6283aac90cbe06cd))))
(br 145
(br 132
(br 88 (k 6 11 0x31d0727c9f8ad1f49d9a8e22551a8589d54a944851647ca1638ab98f2554b3410e9daa66a2ba3b8db352848d2b4915b93ec5) (br 102 (k 7 16 0x504a1087aba8e9bcad532573f040932d91a5654ed565c89537543212a455898a42a0aad430d24224e9b8ae43dec3f937909528b55a4c286426c9262ae1a54b5c0e228aa2959a96590826b0a45d5d694861a484369163fc34a95084a8cb2112b0d6c92b4fd219da9c23481264951cca52e4ad2d97e43846a9ca56c8a542e3e07f234e645a1d42c7) (br 144 (k 6 11 0xa6a143ab22b6a5429b51aba762350b6ca53450ab6cd5427cbf2ee8ac52ba56cd4b993f49cc5b28dd27f65316ae13f4328698a7f19315b30d) (br 95 (k 7 13 0x506322164693a952b6569f89d63c5423ec792a9456a3ea90a1264a54fd2a4d53f54b1424cf612294a4d1a55e82283572689aa62a0d5f0212a53a4cd212634b04468da814c6ca11a4ea9cab314ad6c8264c1a2a9a9aa82952824693a52a9d430d) (br 67 (k 6 10 0x1252832b4d4509230d0abb76565546ed16a615b2b54c9f8a98a9a9454654d4d5a2049b28a9c0ae6a10915b9569315656b661b59) (k 8 19 0x5056d464a9d554d514a9494c51195347d50cd4365825354248c34255ba9a8952a49f62863a6a9527e2a364a18689524aad2a6959a2dd16e56b142b5b250c342e464276a7cad2a68b75254d44f95ac50ab2b5b2535430d128aea8a94b7495c9535454689430dcf8364754ab753512a4fc54509b30d3146612a56c35150d912234c552add31483592568c95a92a6a62935868928d91fc7553d2add4d49598e9ac5450c34c5ac93c4ee565b4ad4966a30469244a18689dcacc7344499b20ef2750c34bda362d8f64f94e499763306cc34d14aa4a9aa2a5698a4112b6ea6a8a98a2861a4face0c2ab2b6e95a5498a928912861a0a7b3aaacaca96ea325295a9534468b14b8aa72514d508a16cc36b225515494c71430d347065d0a14ee56545419a868a1a4fadcbb21a6eaaeb26b))))))
(br 110 (k 6 10 0x6c93a18b5948c9caca9448556266ab6c926494a124d822858ecd156337212f663d653d438a72ece610f211ac795c85598240973214ac4854155c3421d424793b2850b53b1d9b15) (br 92 (k 0 0 0x0) (br 104 (k 4 5 0x16e63c9c2757a49b5ca5) (br 134 (k 8 17 0xb098e13a0af7b8da9cc72ecab43c9c9aaa6255213189ac6d3f274794f87929d0e498b5254ad244792755625487638ab1fca92b57ed7106388f63e90733841eee4fd439398c0deee2f9572373f939ec2a50bbb8bd1b4a193a0c26abd31a16c59cd4e29cfe2747914109ef6a9a56ab069506f71b438d92f4a11b250b0a49ccea745817d27a390ebd28e54d415eaac5590ea14792722c6721d470bd2a67ea9916284c124f315045a4fc54c848711727b0845a7f279aa9d2612a18c7b2ad4e43af42ad7a8f17b5ea565b091558fe43b64318739faa6936b9254d4952941ee662492290af48d8891049db089d4092298b6453a4e2b90e85a8418e4e8c8a3dec8b8588b1c897c9c5735cfe935f86321c4655f2a4f69aaca50ca912e82595414850e85af429ca921c9d34845a9c8725491274f624ea72ba16d92858ecd) (k 7 14 0x189a2b343368b3508daf5af252d44fb1499a7f3b4c4639459f96a62c9ca082b53e539569521c50982a0cf5ae29cc721d3d9d97e4fcbf4d4c79388caaca0a9d531194acd453a6f2b0915394256b1d9b1501fd354654e6393ed78a919314739d8fa9893d52425487539265f95645c659b21))))))
(br 151 (k 7 17 0x494528a9254d127ca56e8a2c859a277214ae4b0b15b4c4d3305ae2d6c1669832b62dcbd6e982528d32dd5b1dd9c486eac3931524bd4e9dc809a28b9389f4ae72156cd26c29cabad9812f717274ae7e2d4dd2aa6296b2724e9296a9116a489829ca9416a93aca92cfd31305b248602d794c351b47c1419fa6260a730d66ab26b9729d849e1ab53153b4965268a0319) (br 133 (br 128 (k 7 16 0x4c4d72e4a513f345354864e98a1e49e5227651d14792ae9da8e2fcf49dc850f4c49ea4298c9cc0ca61227b0936495d150f4d5314a54add28a156a9ad7454f5434ee4287a62505212ae586773d2774595a32cd2ba94ae2306561b2a54c498c3e6a24cd915b57182adaae47cee43251254d4146ca92d158128e9ad5c3996952d2466b64a1938a13665694927093366e2c194228556cd27a98b5e430d) (br 134 (k 7 13 0x26cdd0a31ce9290a525e8bf12aab06f51a6c731f5b3272624db444a9156897ea51265e92725521455b2d715d539465054a5a82ae62c7c9d214fd8149893a4a4fd4b90a4eca4d4952628cc549c956a7cac296729fc9c55ae321509151154ae7ea7cc54b494515319fa0ea7c84a293514e5ceb6b6dd50749663275e84fe724e663271319f8c74d6732b4949aa57190bd2ae7e45c85b2cd) (br 110 (k 8 14 0x29cab29e484a3242aaa56769b1564c93a538f25192118c7722c9e92a5196ec7344674dc9c24e98af5592b28517aa15184da14a190ae490a5629cb963b3428ca91dca72de560a15396f2b4a86ccad3e51d3f1426ca3ea31859d9428fcf414f3b95a4a8fb3493a7a87a2a8fa558e2a26ca53451d4c2ada3aa54a2dd4c517d9dad63168294cf48fd5447c8f316764fc964216e93a1e98a3f3d12aacaab212ca8fca494a629ec55a309) (k 8 18 0x24295cfd3927e90cc525314668e6989af35036a5449916ad284b515ac727dae12298916a35284aab4c728d360959f93f45c84d1a6b2b0e244af4519365297ac766c542a4a8a56568c91947d8e14298ac3655053b90890cfc4a8e25c97d0f13b3667f194ad312966a4c52b3040b75d9daf66ca3e57d5751d65366563645720e6aa511f4846ccad82ad928a927d531164d93f3f1524fa958a142ab9b20b6a72acb71dc8527652a84d94acac4ad4c9389aace3bd5d654ed3949d2b3f0b712546535abadeb3a4e9f96e763486ba772b4d5314a527508a32fdb2c713d95aa6a78a34f67e9f8ac24252a326c9f5296e2536715b75142becf62ad1)))) (br 128 (k 6 10 0x1214642953e5a9565ba8e426772524e40d5a424c15286ba7cab24d4f49ca55ac3446d27b294a2d8b73b926484732969242676dd) (k 8 18 0x4c45e890a7d5b3b15a5a94aab27698a425fd4c4cd3f6393e27d3b5644f9e442a73215c92598943286639368dadcab93b7442a7693a62d12065498e6089f13ed947c63a6a4f8bf549a6a1cec6ca3f472ad4a5b8935340939d9b29f50546ad235590ad9d96ebf8a8d314242ad66cb024fca5516068aa7c6c94581d1c2c5214f9365152523546455454955a27c9b41e7a5fcecb7628a3855b64b751e569d887a9a7c2de3e9da7ea90879d8ad26ca128d3d5b89da1d3d28d3ec716e4993d52d5149e7649e3ed1145a9a3e28b1f3156e9dc85bb0917a10e9e946d94d84fc8b1e53e49956d96b94a6e9034fc256a5a8683a1c6b485426ca069f1baab2564d451a94c581d1ca3b1648a06b7849651ec5ea92b71b2a491b4793c348a883a2a9f4c4935152717a62a7b3b17aab6c97319)))))))
(br 133
(br 94
(br 110
(k 8 18 0xa3a562acd328d232709924490b664e60c5511242948796890a4492149c5369244b45224c821d32689131552d214b62260858c8511344992426096b58ca4fb1d04fcee5aa8922a789ad3e420a1a5a8b9a98e62c84d30754d44531642939e490a155124293a444d643458ea7e26a88a2c9f5ed2b4fc4394e3666ac7afab5896888c75b8d7671467913e4ed3f3e8a7a044b48cb7a1adf218aae45c9b22564fa3a50a632d24622a5)
(br 126 (br 144 (k 7 14 0xaab44a92c45bca95baeeb3aae83ae45c93e56cec689522b48acad7221cb741d23311312bd5a2bca9418ad5c8a316ebf345222de57271352d5523a8ab4888926492aa57995b346292f54d4f4ad273d8a6c9d4f16797a8694ddd124ed278a95552d4d53ca5af73549e6226b4354d4f1a74b83b5c49aa6919892254914ba18b741edeb9247112c69e246d12e64f1d) (br 136 (k 7 16 0x145474abaa287a82a5a8a8f91f1b5459aa525556196d3453ccd97a6a4ecaf96d6c44972c88ae9a2b4a1b753a8556ba86cbccd42868d74b99aac651ccd1172fa289aae4a28ea42a44cda5a5b3115d51e8a4b6624b5458e88ed159b231466b94f5253195a764eeae91c54ceb0a22579364cab692f2fccd508791452f6452d2857222b494a91d5052f5ed5348d2d1465fa5f2b629234ad294b61aa5) (br 104 (k 7 13 0x8e9ae6692b5b64f79115a0e244899a8922ab92c69da9eb690d5b683690474cda0dfd5bbc96db492d5cd84a0b6493adaa0afa9a8a359e2a5ad6752e3b4926a5a8af244b94fe5e5891d244b9a58a32ad6d2e59b31) (br 108 (k 7 15 0x9aae69266dc411b9194ae29124e296cea58914a57e66d84b118e398ab27d3b5295e58555494652b4896b99b41112a6a7e514cd91d44cdb02a68a3b5acada5711ae5c92257df52d14f6b92228c915cdd57e1ae63aff2224ca510eaf28c9f978912e4a524c8327ca3a59550a528df439265715354166842ae47723c48ab56331) (k 8 16 0x12f98a0ed717e9d9ae9126240a94244a55fabc3155e224d317e4fabc44b3492a4443ab4a198ac428d42588a5b12358aaa12c491bc89fa8571244b1b6a4a455452537528b9123acd2c4a6cbcb1aeac88f249c4fa86c8d2ed24ed8fadaab35169554a5a5eba9966a4a68a22a4b7108b3368a9696235cd32dc8327e975317e97a96319633f9892d49d3f52ccfaa696a7eba93f5c69731b0891db5250cd4b68aba97daaa2a2478518e5124650afe6a51d5fa99479fcc6a21acd328ca8923754bc528d69fd2c4894abf08b2445b5256b8b222e1e8e9239f6457e5bd4549d3f978b729c8328c9f18e973125692b9))))) (br 108 (br 134 (k 7 11 0x1466396721d572710e52d458393fbbadab19634ae622969aa5f5558cad4ae4eaf0bf31ca3a38a32bd354465621c888ee43a8c93222aaa56af41922cd0c197a6294a5648d070bfa3a576328f31968932ad6726291afcc79392753c9f4ae2ad7) (k 8 14 0x1269193148d554adbb59e8acd15f3515e41d6d305ae1ed072259a3068a596632d2630f056c9d2b29f7551845a1c9f31c93a8ece1255595a5ab5ca4a83271355592a56946b926b315f935644b94949aa6292d0448d565798e51c659b1513598a8a9d883a4c814d5236b84fc8b56a564fabc5592a569355a93ed718e4f89f9a896b594640ae4a6a4a4ca566ba1ecd8ac849d86ba5f25a299a1ee6a28f3b33452d4a60db4a9a6b4528a29b475c99b672ba9193ba5acea2a4307276a298291cbc54d2ba3cc65a2ce5f98e5193f3b48e2a156cd29455ae498847aae5697b5cc727e1f11)) (k 8 14 0x92b13655044ca3b1913f959222332b90a8428b3129741475215384b24d5e4849155b04464a394ab18c74ae62a92865b11242b1857c8494c569e5284b541b6aef21455ae52d214b490db6628e8adadb692648925e9eca45a9225189a2452d2f929b6cc449aee978ad91a528ec864e4ec368a551d1d2f0d79dd5c9ea5a9a9729da3a66c8490d2c51a42ab89ad3c9aa7aa4d5e5691c5421c675591e6b9a64fc3e22d111d9093a968d74754b43c8ec8622c5))))
(br 91
(br 110 (k 8 19 0x9ad9529215528692b014541f56256c744f8991f5530921a54a944b5314850d4565628c9e1daf613258c04753b9152d63a454428fe43a5494ab4a98489526449d478ead423a774260241a8d361063b93ea321421cab4a61286aa48ea1ab552b442947911121506a3688a53f55228ca94fae41a2a59595a808aba772b26292a536326a348ea26d3226e530109b234a55ca024cc740fc874dab64e474b927c4aa6c2d9ec42942404752fa8c28c9b2f8bd4b1373d0a30ba979725767a384ee8294c251112e5ac745c896a38ce8e9ec3a87a92a4288a3aa38fb1c2573b53d15476220f25093228c7b95896338b91e63ac727e1212b094749f90a1ac512a68a1a639212561224286aa649d8f1d18f0120d360ea418db214bcd12a572c1) (br 126 (br 83 (k 0 0 0x0) (k 8 20 0x1ae8ec4491c240eece47ea622497455239588956d1548c9e091504b1578f296a04da35d1d424ef21051c84b195a9697a46a3a7caca52a0a421731f55e222947b25d7748e12c70815792235e230d1591f509889272e562a092b0914aaca629b486a0220c96dcc8136ebc6264e97e4c639466296a271121123f5748da48854d57223602350852d6ce1daa6424b96390c202691f5122c535849725124ea3889958eea998e5fa6831e9b3b24288cbd3d4d6ee504b912d6ba3a2157247e134d3d9214d457cb5271ae489eeb62145cab6a4cd4ad906752b4b5988a3c251d2b6a398f271532d8874f9192b2ce4d6569ed3d2328298c9e2ad1)) (k 7 15 0x9b63a950d21aa91354756a5684d64e8ea34ad2942854b3912993ab298cb61a8c8a559d274c62a0c152a3b0d48413e95d3d2a91c562221c43d3457a5b291d4ab12d52a4698ab4518a529a812569ea9a96a471125b1d4a93d56c5612d10af96a3a15e48a949a8f2639228ec8c52a3ac18492912ba7a47118a89b295154b490c9c88c761ac5)))
(br 82
(br 85 (k 8 17 0x28d2f12250a024095e9f83fc250112d88a3a21e1280abda21a24aabc79244a12651186895a1d522a49b29d6acd025e56bd89721d169789751ace21ea6a4a7e952226eaa5b2364a91b249d4721e56bd86ca1c6fb3a7ea356484a3a54a552f68ae4869a254893a8e88a0ed1404348b24cc34a96682659b0d20488b44d92a65e25b0d4fd15204a9364f2c110d4fe024c8516029ca5a6d60a6a848d7548a97e972bf) (br 126 (k 6 13 0x28480a2250b1d3f4d4a903ba4a8fca4a163929536560af4acad5b88b14b522227c9795a7eb91524ab7421d3e172929645f1f47723ca12558e6695ed9) (k 7 20 0xe23b94e44942c710f4ad8a98a4a4daa4158da222948499ac258a2235b0878c711969c56d66822c8727c6d63926699365195f09274cd8eb44b5304204a32be569f952256cd475a25c97e29c88a4ac7254a960c0488a4e9f84fb4602dd1724d94625a98972a5b1d350956393657c244258e4995e4db064a4259a1a29f4accd6e96ad9)))
(br 79
(k 7 13 0x10728eb393b83a2257947494752ce4ba8ead0af4bad5b24250711a6cbf4b52b5aeb9097a8ed95cb749fa4a25c8741c9290a4ab1dfa5a81ed019a8ea2bd2a42bf480ad4ad68844c248e95e27e91a557f848a7c1c9fa470920f1d38a4a2bc6944451212a15cbf58a12125d076cae4914051d2d43f4915ca3ac534dbab1)
(br 88
(br 110 (k 6 12 0xcd364c13144d5256696a6c982474a349c9b62c8411721669b2629dc4593a2b50147445195465a8872d49369b444d8c153a544898a30602a9) (br 128 (k 7 17 0x222caa1525092a2c77578da8ec8492a4e9084b9025193a45dc4875351d9692588942c712d156aa5aa4a88aa4a68255214ec859fc9d0f4452b7e8cd2565a4fe6a3f5355a9218e95ad123a2764a2d4ad4fd2a4b5491a51163952c1) (br 108 (k 7 15 0x689d4854ac6898e54cd41d5239acb42169a2666b2126a84c9495a42969319aa4b11125254b2256af26c28612c72fccd3a863a5709285312ac9b18e4d95695ae4cd3461e48bf44d42e57f9a90afd639354a5a22132d4e468cd52a26ac74ae4a0db2d4949990ab4b5) (br 126 (k 8 16 0x135214539f463c9442a4a8908fa2e422158ead26aa1025abc9b0eacd4ed090521e8a23ca4483a4e3b92b1d2b64224ebf10e4b8de93abca395847d11284ea1788f94297568970912f3b12e2464bc252a92c742861288b358ec5152638a931d9ab51219a856a2d0a92848abc9b28d3f6297e2152508ea5c99284b287896c5638af26c87b1d2ab912d334a13788e0be8fc8d312250e43d1d254ee21cf60e25c96a590f4ad5191d2551e4993615a87cd488aaa509d445952952d55624da6127378ee554b90e2754392725ce450d3b83aee3ba4f1d087abcad5ed1) (k 7 18 0x109085474daad14b4b50f4c66a3290a31ca93449592d28511638ee2b502475a21f53d34553351944ad1623b2d1dd1f639521d5a22b48fb1c49a3ad12a4ca2e4d12b66b5511d2b51668a142b4d7638ad9092395c9612cd060e5a9da228fa5c8b11f4bab444916a115aa36386ba1f5b5fd255494b09b6ba572d4750f1128e9352bc9391a7f0968b149f95240b04b5)))))
(br 95 (k 7 15 0x12ad7245314cc352d49488a7490a3a234996c8a140a224fe0212a92b6519505014751186b34445428092286892b5d6719b0d18c4693288a55b2fd09984a1a80843a2db2ad1ae21d5e2552224f2313331141338679a86f3f66aa490a7e1156ba4e43a55b23655a336022226ccad494fd217e8cd54ae4808cd869b240952c1) (br 96 (k 7 12 0x1364462a9296add3644fd9a56a2a05d4897249c5f27c8490a7ecd6e9b28b2024863a579112651d669b30d10166a1a6e819d0788a02cd2b4aba5e9fa42dd3a883b34ad2762a20f2921b1d5ab4466a02949baa9) (br 102 (br 90 (k 5 11 0x994aa62d9474fd4650110248a3a80c3424e3a24c7f2450246b447e9ba12e9986a02a9) (br 86 (k 6 10 0x4c52142484ae468a1286a0281115689023652a5c8fd90921848d92861a991a29ca423461280a1b1d) (br 92 (k 8 16 0x7ec444b4fd88e146b92e81099c086e266aa475fa24e8b5ecc62028b2aa92c24db2108e99435554754951771243670aca46a3cad1753141409333f11d908aaa2dae87909475112429fb74b21b28b3186b8b229cea28875a18fa8b36cd4849117ea0223a88c2501222fd908999f88e932484eb09465112f292a46fd9aa54424759a87526c952463a36469468fd454af4653225421e5687d5c3cd9c368f3470da4593246b5c8ac1e22d110943cdd464599a8ea4c49741e22a9) (k 7 20 0x22a83b44345415b5fa9688a92f3584a4292a1a8110768a6296a428ca124c50940aa48510227e98c251568a74338da839aea112a4584acd5a250d342ba0e4b84bcfc3b339536ba56990a154a321fa951c4a16ca3448d156b8ce4c5154391f26d2e4360f1128288c0422a83a55a24689526d331d)))) (k 7 14 0x93a0eaf2449b1353f52a909212555a5a95212b1d26511155651112350687cd51508d265fa8aa126cab457ad5a2b926a94a3a264af1fa90b6519115235a3111b28ac242d53568a3b015cb5c4852f28e83890a2d5928c9143a5ed12a572dd)))))))))
(br 159
(k 0 0 0x0)
(br 136
(br 91
(br 128
(k 7 15 0x5960663a5aa2852c0c4aacc4b4b152b1cd18eb042568da553781895598956383eaba5063a96a544f236959ac8e9e44e52b3d23a9da8da31514a0d75f8af4752b3312b392630328ec1abe264519797f1b2632b60c346b9728c93b96a3a27b332671d4b69ea38baa7b159b8b91671d9589d95f5b2ce5efd25ebb93e27b154b4c19d9a663858a6e625284accd2d5441d67a60c563add)
(br 126
(br 110 (k 7 13 0xb10754a9624cb4490851d95152c5596892b47d23639a6b914a438fa5892125690946c75c92b2e55e295212e4876981ac8524d5e9f164871d44fa8e9b68cec284b9215156897626d8f3112a4c84a946a129498a6d8e28d4b5c9660ea169425cb164231c9f484815d9a64c56548c8513d909064fa769ca5696a46952e5a309) (br 104 (k 8 18 0x2eab1a5a95314455324098a9689946962449f45898a69093516a69192368d375255b97891a5e9fbb92329f1525edab189ba9f2356d4d25eb21d52b1378a92e91a7e762ee9724297a6e41c8c273674852a5e98b158e93d564b125eacaf662af13e15396d34b32c662c563a60d0313f3b47d2f578b198a6c11a89146b28e579134ca5652f28c55a28b19a9218a92304944d355b13459d02348a3152c52a13eaf28d7a19c8a91a831650ab928a3e92f25e559eeb651caca7b334de9a277212771d40c9b9754f6bf3312a4f9432b8a89ea1662d716635eeea6a768eabea3a6214d9b9d51d2ed394c63e2929a967694c65660d59276b2c864709) (br 92 (k 7 15 0x224accc5770ce369464ec544fa9490c8c2ad0a25625a1d3a518a327522bf112254992950a4c55e06544a9552d70a52772254c47bd8194f24ea9512d30512749125d2a51962245511242bd2a43d4d7a4e529464535712cd099dcb51f48d8e28e5294f58cd7426ea54f069528ea30fa27e4652966b14bd4b9589728ea312a20dd55913d4b4bc50ac6060bd9ba4697a735564433aee6ba12a11025ecb642c5) (k 8 16 0x2bc911ae1228952848a255f4919457895164656bde56d58448cc4256916b95f0d15e6bc6413e44a45192edae63a844552325d0e21cd22cd3658c9d528bb28ca56b89528c872fc971858ea46ad95e465ae529649b94155449a48d235d32aca33772fa8cca52229eb1a8aaf2765fa944fa425eb5d425a5232d22769591c844c94abb92191b1c4b8bf48912b384b1417f3117ea56b98ea90a352855488a34d84ac8503578b331c2452b218489b4249a12f8ea732131cbe2ceb6b1))))
(br 132 (k 8 17 0x2343d4b49687d21caba9489bb8a35988ea5a9513c9dc858226e9dcb6d24b646c515d4752d0b9664eb754a91f4ed46191288d296a54c12867a25a950512852a96cf4a352c545a47f28c5529469449322bd57608509564ddec9590757183692a6559fc3f95e42a9411a44cac13d9c775290a509065da8da203dd7d6f59ec657a9e51a8f2b0a36898a36ced234f9474ed2d0f2439762f94a4da54509324d94a278d63c983590a54ec9b5093260cf44d99b958959419ca3a276749527e768fa8d8e2848d274b93442765ee567d6093e9513ea3599532a78326f2352ca7a971b12946e9ebdade9ea972b2573b26e34e768dd9c9bae295a771f55e42dd) (br 110 (br 82 (k 5 12 0x44a52225299692d99a36b926485639a67909f5c9629d) (br 142 (k 7 16 0x26c7d0954c9623c912348952c6d23455f332e409f639a6753145ea1572588af1a58926cb960cb40751f52a796898e0d222a92794d4d35c98a07d2e4ea2ab44c7435833923615347e7296a82aaa92d131457b052a2f4c52e499ddd464ac95d7d23ac8992f4c53067b150bd314c12c6665c45caf4ab9ba562e460eb48a9a69ab45819d8558d253b04b12e487918c534c62aa299b04aaa6a99b449dac65f21) (k 8 17 0x1213449f0992c43ea56696893e4a4892657a2aa27e727d9d89f4ec8697a4f8d14ae767dc5895cbd232ab3bca8692f49db044f976b113e99c089093a9f0764fa36bbbb862a7cbd0550ecb1264a3688c1628c12657b4fb695313f3bb18555a258c842f69ec12428693e9d98b39456b2af10a86a5a5893a608995e8b1274c14d8d12f49b43cc4b2a6a6989da8cb129f2f0eabcaca58cc44958e68d665aa88d12f4a34bd0a10e51b1cc527d3a2b28727c4f906bba8e2a52c812cc95cbd8229f2b12ba79132f4e4a7a5e9f13e53c8ca7a4648d2f4fddc369469795134e569ccee42b9))) (k 8 17 0x16d48e76b126f39132c11752824fcec4fddd835187d21d2d9e8b690e4daba529ae9d9b46bada2484fabca54c972285892e4d23c9f4a49329ccf4baaaa3c93753d555268223ea4d05551e523c8830abc3e92679518c89e5415567a4dccf8d69990c744d5579da472d4ac542a94a1132d4f50a5a4b9465353c8612146d12a7934cbb2568fa76c1a8c578fa528a54ccf62a1127d6056d113455653b146b913b8a96691a5f1d908950419273d4cb5c4090a449061e48349956af29582bd0c16b945484c14757a25244cb5391319695e8daa4c152c341a44f8ea5e8d34514544a728ce04a29154fddc8a8d36d18296d8c909835913f3b5788925b4d48c4b646a6c85391422250a5e9031509e264494552d2252ac16b9291469e90f153054a525391454aa5a9788d9089ec11414b52a4394690c563ac5)))))
(br 85
(br 94 (br 110 (k 6 11 0x10b5590b0a99ae51d1555c93729d5751e7651ca78e845ae4c75111d46a675f4c44dc8d6c88b485155c94a98a3b35) (br 104 (k 7 17 0x12acd2e4d7262454a54c4716cad22ae555c9155d5694cd452e69294833d8caf19a57b5d3b159214b49f2c52f1c9454848e22cbb274c641d4d2cd1b3502ba2c8719c6d28d721b28b28d491244a9e59a22a989315144744cdc36916438cf67107575788953444ab331277156bbf44e98281a5a334a314665a289d2bc8ecb5459a90748d2b19) (k 8 17 0xa915335247510a93051999d1428d2f549832d4844964644ad25984fae5554f4954950d18e6a14f3da2a91ae53d2250d469314bc98ccc47e67452626bc3c2cd3166973038c887ae4438ce6ba6f3117296a43231ae43a255225eb94f5314945c912a952b642c4a34bc97a2b3110a8ad6451a5f455ca1a21c6759d375792f28c955282f6918d5456751ab908d5c953491942a4ba91a848aa9291a544aa8b191230d668a721eaa931958898ea1c26621a1e8e5399fab97cababd7e434a2ab28e92fada24509228691236d344a84a90e23a2c852a54d5ca1aa521e5051d669555d53543d459798521555accc4999559dc55aefd))) (k 8 17 0x10e46936d12fc26d35928b340d7222d038c8878eab30ea8b23b0324aa9849654948ca1602474318b323d521d4fa49cd42a66a150952d12f9aa628ea5a21f354760e919542351d534eb65195a2cd2544688d56c46aca752633511d3aad29189d4fa55a22124de3a98a6ad15d8d11b4812a4b340d211163190259a428521e9ca3a3acd59a5fbf499a4255d377e93698822c9721e6a4d91ad9244fd5ca3a3f422e726147d4b6564b4938e8931acd46509b4e4fd4b4ea80d944891696a43256689a8c74f234fd245314757626d82dd))
(br 82
(br 94
(k 8 20 0x2643d926a925ed306bcbc931af3b48d8a2fc57a5512343755149d4a515226624bd2324e1a027da696cbca76b9e4952fc5fb1c87a2acd2ed4212b2258a224292656d1666286d041e51262a1ba52524591217f29224753ca852235c8f2fc4398e5fa245197ec5549154d444e1458e536d254919449da469799443aa62553e97a472d18aa15cbf44bc875c93d4952a1941958e499764fa1c3d9264f906950834f926a326a95a072f6289f0fa448459ae5b5ca1ccd5494d09521f0ac5103c8af22b72d5154d5cdb44b5235c99b611469792f44cc5fad913a6689f35caf2a89f31843a149d0b9969751530423ca14cab22cb35a6146d9147150ba9d62b4415f4f0c59692299cec634c5b2dd)
(br 145
(k 5 7 0x62b44dd3644b5a2609b292aa46698a5f896b155d3658efd)
(br 79
(k 6 12 0x12b2cc9da3b031429508b42542b9054ced2996a9a18f098e90ad14950111d59859cb535629a2dd1ba4993625653ae45391ec77e952d9)
(br 73
(k 5 12 0xa72bd9a699ae6c9825fc0c809fa6caa45353b669b25facc8ea02206cd475aed1)
(br 151 (k 7 12 0x13b0dc629827735c60a9cbf18a5f9765c9ba6c88ea76a335c45abda2870be699ae5397e40c6cb450e57081b34d73054e629a61dca7599765f98cafb06948c69d89d9127715eee54d2b5df2e474634a43bceece4ad0e335774c51d60d29a39ae6f) (br 157 (br 55 (k 5 11 0x8eaaa95a02489a66b97e1b0d18e8b2809ae448fc8192a5f98e87) (br 49 (k 5 11 0x2e47122443b5c63a3c3da6c6692e489ae639824aa9c5c94ed31479693a84a6669accbf) (br 43 (k 5 10 0x1332c73517e2b182a5a129cd7c5991c6e9c46eb1463bf4d3) (br 37 (k 4 8 0xbeb335c9b34ca72fc5397e35d8e87) (br 31 (k 6 14 0x1b2689d45f94f2b0d9639a234656870d13a8bcad92a25b395551d4ac4358c7934cc13d9645fc0434caf689b2d7) (k 7 20 0xdd16629c8f63abe751fa6988f29ebe2d09b2f88e29c77afe3cbf10199aae405fa246137719a4a97e5c9ba6c8819647523ad7688c51cc7716c5f1fb5f63a1c4d9a635c9b23ca7af97e3444dc0d2b34cbf0fdafb1d0e1b0d7479363054e1665f1df1ebb97e28c1523b4ad466b86e0b91e218be2995e5fd3c7e98a7311cd326d0e33)))))) (k 5 10 0x20663952cd2ecbf2e4c510356d9a274894263ad11a25d92add)))))))
(br 79
(br 94 (br 110 (k 7 16 0x123458e633cdc90a2a91a677759d0724aaaa6aae8546aaa68ca8d29ac5495359086cb147925f359693748e2a565034552db1ae4368f2519214cd1526aa8a969690e99b65075790a314a8c552134d233b062aaa4aa4642345492a889368a8a450a0fc839ac5247923522558a8c534c8596c748a9a69692331) (k 8 15 0xb94a66a4be3269cb50f5a45c8e64390b4526a69c845153d4855e5c9ae15ea321d0f69c548694251c5728c91a2a871311566eb390eaf6884ca62275292c4da449459192128e2ab963836a434d25f3112aaca43156bbf44845527515578838f690a147322d156b820d723990e6b95e5ccdb4d12257c8caca4235d066994315122b37eb14242c525afd24aa2c653510e9092a51a0c51a5e511157e9152ce6a496327922a369122560e8d5c8255fa4ed4562a6a54889469235153141cdca2a5eb39dc41a1c4ed8a54a33075788395244d045791654cb51908362abe7e9529a8a44895e548cc58a42485063d242589064725e2a6425110e978734aa34469fa8c9e5aed9)) (k 8 19 0x59cf49493657883967359dcb54d0654b6131d29a38a464a857a552e48c6d095439224dd5e972124da858a2449b59a6225cb3166714c4a76997609762c253163bf412e9512b485034b9661ed42c57eae43ea124d65a699262cdfa9d23b0149447566475312e49b4b4155635655e98972fd172989a69d6884754d496065993b21e42912764dcb44b490a2d724ad0357bf58add1662cc4652a94ae52e136755944b5724da62499773515e956ea4ad9))
(br 94
(br 110 (k 7 11 0x90a5aa3146bb31c4893239acca706f2656618a9a9a637cec3790f2f519154d54eb913bb3a6e1b296d3c54e4296c748ea426c9233b4388da5a875ec43d7c4cd1b48b1646344d31a69120c60848b15124cc7526af26b31) (br 108 (k 8 16 0x262ada0e53946b9262a68da83b3444a6683b5c8a8bf2cc4399e8e2bea719cc759c7ed1d4f2e65622abf29ed3a8cb3488a90893da9daf3b2a6af15e4ea622bd765193b11ccd51c7759823aae4cacca31dc87a9c2a75b4c54ed73d81bd9a57acc9aa33312b88d60898a9cc109529d9a29d72b32ecc629ca30bb57a2454a333143cbc245722fd9a9585ca1d06334990ee91598aaa0c98cad4e5d8b108d4397ea908da89528ca9dae176959dc6735d0714553d763390648a1d5f231520672468e87acc992c4832a487906a728d9a0c197a7691a9c44aa5ae0cf3755d0721c9120ca9a2a9da0e91b5d5e93) (k 8 18 0x2ccc12a44be6228cd783a1c4c4c197966931452452b4955228299abe8ea0eabd16332317735c95a66a4c769a14ebf28ca2b3444d2d5998ab6152508e6870754748935cf6a734c6697248a8c69abcb30cd539a65998c5195e599be7635c34daf3b52c8e99b1f43c28b315359a6bd1d2647453926a7aee9d94f4ecd73dd6caea1e336ea1ae57973575754b9a8b935d19aa89d47ca5ca68b3114f4359a37926b39785dd0e49abcb310aaa8b1264b329e3a2a7474ad5729d7224ca757afc589064748329d72c72a2868c232aea544754a9474768a8ab3646fd16b519ae5a53130443a8c28d5eb3978518ea8735cb39d8b323cc6146b934c669a63a8ef3b1729da1c8f35cf628c41b34b30878ea5e33906af0af9da0e2be5ea392d48562d7498a11ae98aec930bba1dfa6286741cd749abe46d1)))
(br 145
(k 7 12 0xd74ae5a8eb144698a54884a5ac52be54d95a2cd10a3a843aed2a2e51db29094ec4a92f1d12e37acc931218eafc95abd8a24454eea7516657b159afd0d1262a7cadfa3f65a90a4ad911a594957e84886aa9a928724c3bacd8add)
(br 151 (k 7 15 0x5392598837d7c539d53b5992b60b3495049abcb3689766997e26b3126ab366bf4ad99a474fd59982c509aa4ab2b34c153946314ee334c1314d3958875797651c6f0de572628e9227729c62a4d661424dabcbb2cc21e6aa31765995c630655990e519ec93688499b260abca72ed2add) (br 73 (k 7 13 0xa72fc6b9772bcd7a6921365314ca53372ee87a065f9ae43d3d0747c3063a98843c0cd118b26e9ab366881aa72d334956bd1c4766ea5a1e8dd7c6e921254d13f63a10962a4b0310962a4b212a522344c12fc10e9bc0e4a9cb360209acb5294858a8eb4501255af3b) (br 157 (br 55 (k 6 15 0x5193a4715c7741c9120e9b23c9717225922c70ae4bb4cd72fc31cd74baee2fab6afa62449ba8fa0e87) (br 49 (k 6 15 0x42425154f6328688ee3aa5cb32448f4290992a02cd25469881cd59a4abf40d743a3a84a5da27e9365997ec5166dd) (br 43 (k 6 12 0x51b44b331c6884bb4481484c742868e152d1f4b39a90992b34950972bcb3688a32bcb37eb144b91e53892c0cd9344c52550edd) (br 37 (k 5 10 0x9c9dd0751cd71668f18ac71826ea9cbf0d140ca95791e6b94e5f98e87) (k 8 19 0x20f1d5fca74ad0135c1a66bc0c954b89735e56279664794e3f4c118259b158e5fd1c48a122458e4d9ae26cd7478c735d4e5fd7c344dd8e91d2c8c71dd22364ddaa903809af770578f64798e4dbf4ea3f4b26b8c75d495a3a6bcd52566853dae959128e8b2d103db4a9a48ab6fd41d8a335256c892c0cd92aa3ab44c5255ba870916394e838cd255ae122c734c9b35c8f29ebe0ec63dbca955453c04d7bb97e18afd37448b6454d0331e7295a3ad11a26697f0112d68a4a8ea024ab5d0e1b20e174474e4a33b9ae3f58e31c9b35d1e304c735d4e5f8bf19a6c98b4d1b25f13966cc5070af34e060b3351d49b6898a4ab750e3318e344dd8eac6376aa19aa39d6722e6561a263d1c6e9a32b438689d45e1fa4a9831d5552b19b3953c890c7a3a56872c88e95e4ab44c12fccd80866a429ca668eb4495405ae3f))))) (k 6 11 0x12d404535095a55b4c5a2fd494638d131cea35c8f40c45a9cc7428a91f4ada9b2d9a92b92b34256d726d09475a25355b7eb148d89b688cd364d18192add))))))))))
(br 134
(k 7 12 0x4bd4129294c84951cc911a69384ce5e55b063250cab34e42cd314aca52988c18c8669829956460c65214a72230460d45194a45bc8450e432313290ab28ca524d1265ba465fbf891d4498c8452b06da4845aa24794a499305bad1)
(br 138 (k 8 17 0x1375b95683a4e4cd3791a77212425fcc4546cea0ab22a2ab34d272dc27caba79555266f2329ea4a4f3b9089da1f2198b744ec9f37642a0b1455a46cd1374d589224692465fe869bd0571286a0d86f2a8a6219d3b50d6f10e499565ba8c9d956b59275bc844d55651b36922dd2112691a544aa1ccd4c92158450cf21ed4531146989457249c5b84c9c5272dd46524f36728298dd44ca929515aa88e2244795c912c493b94835a4c84a8aeab0a6224532246933d6eb44247594a54990a7a4847d4a8e62ad22c1) (br 140 (k 7 14 0x1123da0e59a468124741246712ab310c5b8855a24812cd23a88b348c8164571388188e28565662b92924189ab68e22246d2cd0748d315ca4483898cbcab283230cd61d1f91ad2b2d1eba17ba6d1c2e471428ea5acc4b314e63c8e5618b4781ac4afa5e3687749cb7598a496b4725aa4a96a2ced4149e0e09f458f3475053b5bd3316ea3af7515145ba8b2b918cd2c4a599aac96355715956144d2e662d1) (br 104 (k 8 20 0x4b449d3591c84126af2ee5e2e6462bcb32b48d264b92956f1b0519a72143a0f0312d4850e485454b452ad53f0f0cd44a5a4bd3b4ad3349e423232b257675856d50ea26249bde549a08651d4da09f24e92526da771359795690a833714997c9c1d522b7599792765192666a974926e8fa4e96a8f592a6a5a4f21838254835b65ec1de4255512c55e4c8e6488d226f79245121a75321334579665b8954d642b90b99799b712a25cd842d55e4df32c3a5a50ea359093a6f799096d4deb266d06465e49bd649916ac6aa2c29590e6f24cdb42249d1a56ac2a6b4904ed552d32ae662fd) (br 102 (k 5 7 0x851e4752d513312aa329554a9559a935146489335564662b9) (br 96 (k 5 8 0x1e48921e83957294c4639035593298a4473242939238da06af) (br 98 (k 5 9 0x27d4d1e5072cd6252bf4244710927958844a1cbcac29113e49e9a49cb727d6627e4683ae5fb21) (br 144 (k 7 13 0x24663a0e48a6ead224aaa54948bfa49234b6f268440a25312cd23aa8a8af355ba93148d2731c4cb5d0a2f28918f232cd074a84dd2763c8cb34c66ab9161534ad0d6aa328795666a4a96a4a4fa24ea8c8d592dc91aa269a4e5bd5430a4e6996f45035588ea1b49299aa230cd57249c8d10aa2ae522dd) (k 7 20 0x2866996e94cb4b55144c57e4c4c744844a0e875692a41cb3695255146525a92ad25a52db08e25fa94274612045193acaa14184912249d92b2a453caea09d3ca14359a95952caca963182b69528a51e89f0d4919145fa94a2295352d34b5d4ca2bb2f52cb1171574cb751629ad66aa0bf19d59aab2a9aa14266aee14f20f263e14bf14b6a28a6aa5c88855d4625595c6eaa596cc572fd))))))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, true), (127, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, false), (125, true), (111, true), (127, false)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 112 = 0 := hmem (112, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1.main
