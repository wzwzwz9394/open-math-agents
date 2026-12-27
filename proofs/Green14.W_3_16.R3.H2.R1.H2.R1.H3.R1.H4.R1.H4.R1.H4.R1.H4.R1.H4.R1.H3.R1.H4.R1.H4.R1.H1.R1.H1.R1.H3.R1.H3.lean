import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3.R1.H3` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3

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
    ClosedState 114 238 (0x400220000000000000000000000000000, 0x10400000000000000000000000000000) ∧
    ClosedState 114 238 (0x2000220000000000000000000000000000, 0x410400000000000000000000000000000) ∧
    ClosedState 114 238 (0x400a0000000000000000000000000000, 0x1010700240000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 139
(br 146
(br 168
(br 108 (k 7 14 0x1871d1a4d3324619766491270ad46b976709a67d09f5a986539324e89955b34478a0adcc934dae105499a8d33e86493e5dacd12a514a3487d35d2d275925a9c269a54b68df1be6ba8c8f25cd32cd4a325261765a93a59b7c8f25d867084bae68f5589d2956ec5) (k 8 16 0x4aa632d5351d16d4752a7d1564756e61a743c871528a51f4816489724ca733cc344889468c72ed32cd0ba1294d574954eaa49c93e4c9264498651d3725f0325e618b781d5d4925e61cb4a39531164ab44c8b752952468c94752a1926199a934455ae126251ec6b692f2a4c94e6ae2691319244a735734864af357c78153414c6af7962702b2a9e1c252c349d334ad19a4e9a692246a3a5e2b51224de4591a4daabb4929f390cfa9a5e61b265a2ac8d33c6bb24b6992b781b1453547506da89a3a48d4d98862aa4991352a66262b25391a6ae2a471c09312ccd7b286687252c34ad1a692b5))
(br 178
(k 8 18 0x8395a6256d47b145ca6c255726c98a59b4ca937c15d48a6349262c09229ce256d62952315724bd414c5794e459946b92d5ae1aea3a751d2d5b227e3fa9e97ae5a6b716e274ad699522dc956c99a990b931cbb37d6e172b7214b5255b26999a9f16e2464badc9fdec2b50a5adb5725ed6d2d5b26688f1277d48c3badd8ac304e92a46add726684e93651956892e448aa541628428856256e88ae4c569aae2e579204a9b6b3c30cb36692a2dd8a31c952ec8d5496a22539264c32dcbb1115b966d33155a2228d2b572e1)
(br 163
(k 8 17 0x37ca5264b6b3d0f10f9a8c92ccc769896a22c92d4d95b95b1669372c3b972632b634cedc25590f46c7119a6798ee119e63b4c4a9aeadadca9cd86699295cd4a90aea25926cb4cbca629aa724a8d25252db8aaae11b36de88d919b355b46495a6c8ead32a75a9f0aba769690a34a23ad0d39b5c8e14c8c754a349c939ab8cd2b6922747d335b22dea7aab21888cf1c35b53d6d0b221d5cc796d043653e9fa9e678bb334d331ccf7094f5fccf4ff2e17263b4ef636579b69be5e51a4fcc7548df25ab9e34a4d849f9bcc762d4c57672c09b31d)
(br 188
(k 7 13 0x18b49505314dc88aee97949575619da6216e6199f5b54d559bc85571815deae55d616c957a4ac65bc61a3c698fe4a9ae9f37e769593b2b6a6b666f1b0cf548c92e56e26e895ed8b030bdd6d734bc97d8d57a095b5acd9a695756e929bcb41be8799f53555575058a2775355456d25577093b55d374756e1b266a7c91a567f16e8eb3da739)
(br 183
(k 8 17 0x306bea9a8ecfd3748d5326aa694f4fec22e6825b53534ed21525cad321ae94f5a4a7d0636575530db4f9cceca9a729b96354d4d5856946d399da14242bead35b9d93b4869a4ed215c6ba2b73b42aaa87e3c2a4b54e93bd08b938642c693b62a1f8113534d9a568ad1a6cdda94130d53282a993561a4c86aba669dc2961a669a58a1415861eaea3690b14d190ab734c8dcd53b49095b06b9b66b5cd57b4e8c9234c55b6ea5a4c918acfa9f494ad3b8da735712b10abbcfe92a989fd358d2745bc36c24ac4351d5b9529acfed22ff614d51daeaae292a9cbd371be4cd056987935314e12bab79089a9163e9a75d2bab4b350d4754155e72d925e35e7629ebdae6b597697cd61eab9a7110b935cc733c51b266a324c75485cab6cf31c5cb65575b8cf31cab98355e5e46add8a15262a76f703)
(br 67
(k 0 0 0x0)
(br 198
(k 7 14 0x2ae8da7695d553913b40eae2ff57b1a5e95d046ca765056d9689d58d2d81d3c2af394b5314bd92bea8288d4c5fccf53d03b1af62ab21ba866a6b21b493b61d03ae941ab94f54d2b4bd37878d955e365c49529ab8b24a0b665b5b)
(br 203 (k 7 13 0x5fe7ebdd752f5ad2b58d6116340e7eb5a229da575535e69b3691a0687d3ca489f33c96a92df648d361d7366efa88d4c87a428da5a16ec92ecdf13e67b349da228dabac34487096ec9236b95a7420ca53a573519261adc2ba655352b64aa53a2a74927e8d9a463ced0325e46cb58a4bc9fb0d5327e8daeb8923781186629ae5bc8496a0687c4569475b35b) (br 208 (k 7 13 0x13b4ac9c9a64be5b4f11db9b02b891340eaa30e9f3f2dabdac2b4d044e531648e2c7b4aa09a62e4d94e66abdad3572225051d0636067e90a37895b91d2dc4d366da334bb35cb53652b9a8aaa62c9223a9624b925a9ab65c24bcb936496d058b5b) (br 213 (k 8 12 0xb5324679be5cd864d59233d2f69854e24d319acea1a46cd57bdaa24172cf30cc99a8c95baf646da69d15d4851ba493950531ab93f5755746d219d897aa69b68c5b9be6799259968b781b1452952539a634d264c8a7709734bd864bd415bb644b5c25def69a88eb24bb37c33c66dda5ec32da9aaf6cd448a0a57492366925e98a83572c69faaf3b262a095330e932d40d8a2d4cd282126916bd414af12c516e61dec649ae95cd53a26a97aa749605115a45ba6b41475b35b) (br 218 (k 7 13 0x13529ebaaff41103a7a23715cc96a629c92f699395066abdd5c648ad5c8d366989334c94e97d2b58b5512b86afb6915a6c93a469895ee5a8ed84649126c86ccfd1b4856e2357725aa6ac34121e8da4389628a4a62a0ac33f4848b46c97a76a0cb5c24c52b4b6f646d3f55c86da66b5b) (br 223 (k 8 15 0xb92b4b537c9a94a91b347096e9ab24abb4c58d35a4a82b6ac241c9ddfeae40e9e25ac91377da994127e9ad246921f574ed0313549c6c5296e558d24991ad18b263cb6b6c5192146cf24c8d1ecc32aca5628c908540d11ade256e55d41524195925d9ae95d6e6a20688a5b5bbd9114eda69d0c99a9a614b611ec931658a27d2f43c8f166a77089f9fc694bd8648d2f5b85925aa0b8497adc43ec2504b2bbb146bb3695cd6b6d9) (br 228 (k 8 15 0xb7294a92b4674959ab2487ad45c9865a9766f8a4cd49b3859a2dda63856d0c36b52fbe99ab6cd5928915a5b8a4a9f355b56a709345a9922dcdf34c45b25126109d234ad4b5724b592709d4a992d55d039c97d4b56d2b5922dd724ec59548d34d692c52c2b6ad29f9615a59dab961a0a92d91865296a5c9766f8c326ca538549669353856d2dcad475925265a525412dca919aceafaa6a1a95cd5b211bc4adca927e81a36ab94ea0a57354e9414bc9a886c324353135a0aa6590cf296830f2358b5b) (br 108 (k 7 12 0x64cd459972d308f52926c50d34fa1e1fd0f4b89553b84ce93f3fa5ec329eab98697a82b710a2c886d8cd729ac94ae6a1868f62c9facd0d7089730c6bc1c61b7d8a27e9f29b414bd6e8ed6c57692b6ac230d774be9e586821f48f3150dab8e12a6a7d3) (k 8 16 0x1864dae4ad05ba22aea9ab99ab3c6249fcbc4fb0ca4ef55d5366ac912e6796e5d94d574989f459254ad2dd92a90b764888b25be6bdec2acc92e4aef4e6acd08896e4c94b554c49135d7259a3a4f95a2b4b747592d31be48d2f4ad535ccee2dc8d384c930c9c934699d97b5b46796e9b16e6f8b5a3282a99bc5b9be67992599689735ca49524ba74919fd262b4c911ab7819412ba5067e8da6b49236691726492f5dcc346d35a4d5c4bec6525419faaf3b1615c531648e1576932d19e6391e5bc0eb64e44ad53b8b0e9792a6b95348cfe9319e8395355dbe6b9a45bc0fa6c5)))))))))))))))
(br 134
(br 156 (k 8 18 0x21495146b70a32dd4a3e92acf0cf5bb1cbb30c4d94e409424c8611543d5d6a234c6f96e4cd4472284a52044a33c9a2dc30aa2c737ccf30f1a2dcc737c6f96e1cb3cc3bc84db3cc7264c358af44f9228386163488aeb51639be5450b618c730d62ad09a96f496793f156ae9d98d2c57a5d844a93352dd864edaeb5067d9d2b1a685dfce21a7572572d2f2a7a571153896abaaad44752c499a6c5599e5ac93445625eb4c28d6335a482f4e23fd445eb4d0b89b344c56117a244cd96a6695dfce25d86fdfcb3a63914185665a9ad849697b4f4ad2a23cc737c9a94f96abaa51865596e550c38da669115acd26658ddc5e96e61cc69237cb789b145445393e9fcd50b5e9a6509355d98a20d4929c53a4d354458617ad3588c34b4bb34cbd3156ed9) (br 111 (k 8 16 0xa5142c32ec2366691a5a554bb43e6a07f418deafccd1d48d352932d63af4a311a5ba165266a12a790e449204690f27d25a99a857a4d952cf35c6b8bd2dccf55e6287a828d8a4952a128e692f66606abb35c2dca538d1c294bd3c8822c91298ab65a1642f4b72969279204a3976a99ab1451d7a5b98627cb32dcc3314a4a6a3caee665245da8f359f93351d3f8da3a2feb9cfd3544e4613ea3af45eaecd73165ad9) (br 131 (k 7 13 0x19a2ddaf4953448a8e418bb334c53f866d54bb58d479f8d9334c56bd3f478b12ecbd364cd6bd9f4fccd5f0d32f4cdaa98a1fc9f4fd76a389fac4b5315af352825e93e6683895ac4b1458b5cb2b125e962cd3c8bd348c32f430cc251ac6922ecc3334c5448b1976bd176c6b0cb16ccb427ec65d8c51a68e2d4c520daf31) (br 136 (k 8 19 0x145189366c74f16fa8ac73b2c6a3aaa5dd5c419ae34ccd2dcd79d8cfa3866cee831b54c515b96148117a709766194d6c99b7f4f8b3ab7515756f0cd4fd0535d785e9766c986aea6aa6a7f3ec78cd31ebe33466aec5493a569225daf4fe30c5db651e0e23d91e9f19c589c25b9d5711c34767ccc51d8da8aae19f49998d92b69a5253357d4fa2c8ca7a8e15a66d055d998a52b69a50cac26d9a0b2cd072bd126b234986186b1448c335cbb3344f96ebd255b32d) (k 8 20 0x267491ae992a45a559524b4d1e7eb8889aecad51c6cdc555999454fd559a8b12ced95663a9885a95a58b1c4f9b2bd15aafa9e9fb14bfae248aaa0fd559fb4c2c541a3b3eaeb713e55eaa879ae17f4faaa488e256d2551536661ae67cd559a3a9e28f359f8bd28f49147a496e4c95a2b57b33a08d98e81a6412a57a5a98666a7c8f2924aadc6998a0ef49254875bb5e7613f6ba1f495c547147a4ccc879af35918bd13e19eb1546e2a39af49293a9664566c2ce9a46b99e7918a2b562890bd4f9af8916e6188558de46ba8ed9969554754f1b34d2b2c497a4cd06571b)))))
(br 152
(br 111 (k 8 15 0x2ad0a3aa247d23aa68fab52845a93aa90a961976559ae28d4909f4d96f5724254cec54d022c8da31c9ba4a432d64ab49f89da8951b693f51e16549ab2728596ecf30ca9508a32f24ca8428d06a93e9610fe592150b2a4b710e5ba66c75693559af42193984ac29a84e926245865995a639e4639865990f1c5614e9a43895a63aa57a4d87d274ad4b42454649af59224cc929a3e97aa928cb56794130d0b4bd1325a5697a61967910c3ad8fe6b8fd6ec5) (br 131 (k 8 15 0x97a1646a6acd2ec5c93a56b4ca91592a722b697246b14ac9269ab0c24d3561a7c5c9762e5ae1dda60ee50a25594e4b962adc2356631a93565356196e4e5722cc872dda6635556398ae113e47a7e274ada48a6adb492669faa4a8a2b359d8c315634a7d53ab84ea7cc396b24568912b58a2922ccbd925558d2b4bb3253927f33638326de339bc64abe7f292a0a8a8acbd0e13330b1ccd325152753e55539176cd30d4ebd) (br 151 (k 7 14 0x62aac992ec5db24c30ab649425c8a35e8bd5d9c215a934d58617aad384cd69a7c2e66e2e4a1a78b52a4c93151e2f4c356b1c5258a5c8b969a6a17256d2592d70cd3255654850ad4a9314628fa4daae50af5465cb3c8e9c2509525c969654b9568ad2a256b24cf1415cb4d7a15ac935cd330c9fa06254e8c8af4ad2758a18662ab49f2ecd74751ab7) (k 8 18 0x334bb34c47b0cc515f53c9fa9972c90c533d1a619654d547ad8c733cc5a096d31aad1a69f18a67d1cc9388a92ecc730ca39ae4f91ab92b467b2464aa2c5a68aab14c933630ed246ab45b56a5698b4dba9656246999ea39762e4c5a6a350b476d626ab9324c50d34f8c533e8e5d913aa89f64d5ec2b729e878aad3d0f4fcce21ed7324bd206c7b589f30eae15a4896ac92aca734cd712ec533c4dd49678cf53af54618abd17a499c261ab4f62e4bd081485925e98670ab50a324c5106c894e89ab51e334b932485102b508344d652e53e8795126d0b4fcc353af5321366794e50af4b2912b48bd35cc32d4c2ad15a27d7ab92ca61b156f39))))
(br 131
(br 98 (br 170 (k 5 12 0x13944c63a82a6ab2b0a6a9ccec9ca9b6526a9cd5c2a642a0a6a44d379caf4256724dd9125642a1) (br 182 (k 6 14 0x46cb893f53cb16496150576a395b2d0ada0ccc96d454d26e96a671529e4fe5a2a4b935cd92ee824b4d999a9b2113b4b4bd6492d5d9af35) (k 8 18 0x2d4e12b5391579cab24e5154b5b27114f4de72c49b3c1097cdc9555d679ca845669a3893753d679cae4aca9a8aa42564892e57626aa52b2ab2c5aea3921535512f6a79132d6497d2e537276abd749b965accb673610716c9922b34d1c5395c85de357129a90aee9151cc94e6c3b525e2bb3925b21b082355d96a428aa6adad852a26a4fe5b612c3735c89da5f7f68c97ae6ce14196aa28aa8e8da424ee6b6126a9daa3752b6b61932d4ce27a914f2dd359c992ac864d34b3ce5724dcb925542564b90b396a9ac918e4ab5c96abadaa6f39b0e74a895aac8d92b2bd29f2d55e7217b355355954515276ab93f294bb5ece4b19ae5d9519ccb6c3912a4979be4791b486c21b25e9c69e0e2148772d177334bca3c86b6152ad51cc94e66e1d4bb176c735d7228f39545591274d272a6d062779))) (br 92 (br 182 (k 6 13 0x27cad2ecc91154cd3f649224cd3f58d714f976b317627d67af13e5d9373ede457eb78b14f57d3f67029d3e5a8aa7e9da36a9a42d7) (k 8 15 0xbd22a60d159693a2728acd521be8639933534eba5e9f43649f599422dc8d6ba546392e30d421fcbb4fd66b39344e99a2f44893e5d9945d9344e97a4fa55665687f4bc4a99a56a7ece2b460e5ed325a9cd7c6693a4acd5af490e14d4bd31d3e186bd5752d9c8b36489dcd49b5d91534cb757dae27c4fadc5d99aa11924f976b315669a6ad7a4e742ed39ce97a11a7f27d662ce9227ece2858b0de4facf6a2ddae324c72849691ad74a92d5754d33567328d756e449fa8e9bab24fd474de425c5a14566a55d2d594b59c8e109d5b94638accad12f69abe9ab5e938513eb7abe9796e2348aa7296af469a749ca8e8510a5e8d451cbb468992357a5353b851521e57a4f976ad2c8619b264c2cd3282e12a4fa0cebd176c3216cd5085eb246719266a7cbb598ad25ed357daf79)) (br 86 (k 8 18 0x2f4be2692a53a26594dc445c26f9ae5d99266a2489a6ea11c21c59a18e7f27cdf5989992ab3479595357d2b2c9384cdaa847b0cdf2f4bb2a270b34d3b392d25f394ed1b485af4919a1fc9f37d662cd1e193ad3357d4b6ce4b5ae384bd336aba907097c4d25499a9d134dcb2447524ed112a51244d421625ea94cd22669992e1a4e742c57aa6a2ab2a42888cd24499a769ca6f4544521454184a35897b2da4e444b59d599426b8c6962a4a2abd25ea0c46ab8510646eb6539659b94f5dd3b193590bd52e545ed141e4b127cc92ad3669b345b9a664a8ee1a4de48d0668b68f18e9f37cbd99a362f55724e7e5453f46e761625ed2559216cdb125256261b2434d6266a265a214bd24c5e9275517a7d2ce6f6d) (k 8 17 0x2ba5b4b1214fa4453ac922a5889d649bebd1625b93ae11395eacaabb4c2775d1f5924eb5c294b1968a93684facca7384c310ab16696a1925995266d553a16252d54a71922edb35d1ae699b29d0735759258cb4649b259af52a274e12c414ed326d6270986cd2d4366ba2d4d94ea5a5ea549a3352d2755517a4e65a95534b24b45d986cd1a65b55daa8bb37c9f598aeb24e12c49d4b51e95328c92a49d2d461b340b32d2f5926998e4b4a5274d96ba54e34916e4a9ae6396a7097a2f46505ece4bb51ccbc119b6719a5b9865e98e4d254a8b12af92ad7a48b12a49caf4e108d2a576d93345898e5a99ad7ce8bd33442d51386924d11a9697a6ca546caba669c25e997224452d1c2274d9334e1ce95f6bd270a08363af4752149d364e10e270b34d716e6b98e272c75e9c361bc85490b26cb72a58ebd3849ca42cd35eaaa1))))
(br 137
(br 98 (k 7 13 0x29f2d48c324692e65b4d28c9f94f2aa20cfd6e29eb74787f4ac8735c8f5bc8b2f547392824095a1af4926f395056e548b71a641952ad63cbc3895aa6973594d92f56718e5d97a5b94647d242f54d4b54ad48bdcade5559c8a4a6f2d848bd16eb129682df) (br 92 (k 6 12 0x9faba7e6ba66536469badc6b8a33850b4f8ded792ba7ade16ed7265559fce453e5a99c442f4a9699426c8a942ce16387096ec931d3e2beb706f5596e63b4daf2f) (br 86 (k 8 19 0x1110b3394752b4dc6997666a24589ae66a84698c92d4bd2eccdb392f425414fd3929d2b4deaa37cbb31d1e162c75089badc97a5696b4c7f6bd244e5c56edb125b9316389273755ae922fa386ab2f48d2d888bd6fea42ca224a9525e933d49421a65ba1670ac470a129d28a669c365a4e742f5039ca22216c92f469a1670ac45567284a5b5159693911a6478d31fdae40c64a928eaf43865f11aae140d6b72356225a91d5c4bd555be0d2b648b2b1a58aa2c75e9761f56722355698b7234d31fdaf6111d48d2ba6866993334ad23888c92d4bb282bd1925ab5dbf6d) (k 7 16 0x19270ce470c751116a2344448d4c9be23b555ba16bd25a8eb84a91c2b522254db58e272b76c85ece5714754d66a8428d61444733591e6b92d1fc709525ab1c88962bd36451b35422f4cd5545e8da4ea5a952c8a34448f17a7099a6ca84ca1515e9c23ab1c5b94ad734ccd324e20b15b8fed738412ab72c4bb2965a4eb242959254962d33351349))))
(br 85
(k 0 0 0x0)
(br 164
(br 155 (k 8 19 0x2c4c930c6394e2c4c96b8c94ac529024a96a544c52c57acf21ca735d463850b3918930d0b5ad65aeb3a544c342e5a42d7a2b2b6b1485a463b952b929eac972ad4ee9ab712d5458e26aa892d85a56cf5194f28aa6ced035456f2f0ad649862c661e8ec51b25a8debd21697b24a7a7e978c23bb0d6e30e1e13a5e95ac33354e25495b3a336f2a11392dd724492b552728aa9a555393d87b2e8a330ce24e5473256ec5678c507b2b4b54fcb14bd2a59adc45972cf2a2c96bc6c19cbb1dcc32d4d9324d72cd6e2f4b5276a22554d5493630ca935cd9324e216a6d4b49d448852f4b516e51ac55a30ca55650909160469c4b7a9c9b451ecac8a4648e2aa092358d9d9caf42955d505092e8e29d0a349942244a54bd7aad14a48ada5aa46a0a72acd34425129ccb58a22aa2af4b7a754d4b5475466adf) (k 8 15 0x18b2d5046998a708d3314e12be70df535518ad57d35478afa8f0699ce451986152c92f4c33353e15250b0ccd186c54b8bd3354e0fe42a6a971bcadc3d9e6b858ae4cdb4649a8c4fab5a71b11b649ae668b13255f5486bae4899a89f29ccf334c7708598ce519aeb91333fab5a71115f20d16ba94f69862d3a3c8adccb0ebadbd81878c5dbd5f2be61d3e3634d35a2845d7d9b34d4533cafa235d46c57d5db7c3f2e57d872751bc1ab72f))
(br 167 (k 7 15 0x2c2709a64bcd34e66a548e134d35c2ae4699c254ab428eaca82a6ae4ad88a376d0549c2b98895a34ca92b57a9d9435509cb3d46619668791e6b98e978bd56b14a3992aa98a569550b750aaa5ed74aad6551535090952f572186b7628c356cb46cd063640d2d19e6b98e568bd5bb14cea0696d8481ad7559c8ad18e6c9923658a5ad3baaadc5bb5c4b565629725096e63b3e5f37) (br 170 (k 7 14 0x5145098b3926aa29339cd5d8f18a50915aba9b81152455a6708b1274bd2129cae4899ac449c8d3314d797cecccb12a08c5586b2634b7a16c52c6723850b0bd9c94db6a3ab71639cdaca0a735951eca23651ae4a131462afebaac2b7142df534acd97022d685a572fc785e9425494162a6adf5358f0b7a88c56f9af2f9d8bf8b2d7d6e51a1e9fce42dc7721d0fb1aa651cbe0737) (br 98 (br 155 (br 182 (k 6 12 0x2b23668284aa251d3b9aa2a96b7c294bd324b16fa8c4255117b41455be439ae63ab49f95936509325beb72834d) (k 8 19 0xcf35c2f52d4ae72a327e4b672b727296ab44e95a508a15eb024e541b2a5adf2a2a0b032f2b34d084d75652a38d2cb2d6f8365be95d752d2f5461bf5d20684aa28ae352d5b941978b9a075d5952d9c8accb515505212f5ad568b932559a6d844b6729794156a9a20759424e24e595425125357228d4d4bcc72728496a61adca8a729a8faae93aa6a5adf20696b5aa6ab6c3cd0716f961519615b8a897a96d865e2e8bbae53b2a69a1b281dde73c1282b5a5e9ca9a545354b4a0cbd39536c3b5282a9856d667297959a6896a2ab2b7ca32b4a0add2f2deb2ce4acd36c39d2ea568acaf5034b67297a9a4b5094851525b39536c3911be5868ea9a5ea88586ba5ea5b514862a2f4cd2b68250559a68bd40d651032b4cd4b6a2a0d8d9f33a66b1b9525acec267379)) (k 4 6 0xb95e44ba1e6bc6c9da9a8aa6b2f17aad)) (br 92 (k 8 14 0x7f134b52de4e6be9799ed325ae12ba96afaa6a5e9c947352a4978bcd05398dea44bccf699c24b66a54e444bccf698446be56cb51a7094d9ae1429ccf35e362665e35d2f519392549cde56e25ec735d5a1326bc6ca32dc6bab45b99e6bcbf524e4ad19a3259e6bc6c5ba1e679af2fce896c6ca9cbca6ce7224d52d282a3ab3392eeaca7256d352fc2cdc33d354ec5e9534122a58af34d888bc9af4155d1526a54d36362b46699e6bc6e6f6d) (k 8 16 0x13e3f91e9dcb45ea774151454d34638c64d8c35e96a2f592b59654ee9a2f4cd426373705e9c26c96b8517a90e746ca136d9b8e10992c4b52cd8e2cd92325af37568d34d4639594e50933cd950cdc9a3844e5595e93a4296a709b3370bd2d4d717a95b24e19bab4b2256bd384d91c2e086394f375ea42ad388bd46ca3136df444455a67093935cb54245eb24e19bab4fa35c2ee6ed92d49b9a6ad449474d437d7a599766b96a70864b5d5a6ccdd2b61))))))))))))
(br 129
(br 103
(br 159 (k 7 16 0x26a4d6ae2e54e2bcfe468c929d5212f9aad4a93151f2551c58ca92e42829d5b572a6d54d74e40c7654ea5e54a9ac99297a8593d4c46494b258e89cc75252a61ab70b79ea9298a825942fdae5bad420c9f5ca7444972a52e2aaaa46b96ec50d7b18e2cd92a8e16a4ec94b18ea9afd) (br 135 (k 7 17 0x4aca1c75291579a98aa8957546a659541474aba3b53a18f72528621c8b2d546a3acf2f0535455fd4b5493f773b87b4b94e58d51abb0e29c9755d5f1de864d529a39555256755d4797b2ca0a724ad499a94997a525046f29d299e84ea7ab93364b11) (k 8 17 0x2a7972a7874cc44686a4a1b7713388d9cc721a267772c2a4ac4ae94e65d4d41262aaa7b1d23b2925a8ec34a08b6ae50d96a5311a1d1cc1b1e3198353ace63870c4488d34d7b8651d0e8f2b12b52d3388894d0d1d424a1cae8f5f15150e4a1eda758e56c1ad64444262265cae8ea9d5ca1c2c4ad335c92b506aa4ae922525c9c27d28e8b9e89f1faab156af0c93153ac3935b1aa3572ae4f9465799c478b64195ec717208a4aae4a5489525a85ca629d5352d64adc5296e639465495e87929775558b12b338ee43a2d4110e6298e244a93256f25909554f53104aadd9266c963a55d4122d434c52185cbc55e6a4958ab39254ad7352c324b94e54b92a6295d3d674868615e58c45293f4b752ebe8e888a43434368ed7)))
(br 107 (k 8 17 0x14f5bd5f55cc723cbb4fc0df2522d8a5998e5c8ad2cd929327ea795f47276a3a1c234c59d93644526b111195a528ea1a4ed134fc9b929351fc9b6488f4fca326cad58a7c4a6262bd7316e8650d4925b0d16b2f93ba594b198b35f8b72528e96c4e7e4351144d354b6be2625fc4d434d50d4ed112962d97e9fa8725ab94129c2e6ca9aa76a08f646c95310d93264b294b494a830944c57d1c18a9ec24fd2654194d7e6eb7) (br 99 (k 8 16 0xcb42cb717f3d81aeff4b14e6f338a0cad33658bfa5d4b12a6f5ba7c4c4c589a564e51144ccb4ae96b98b1214ad32c9f41abc9e9726493d525311be822dd0b0a189d54ad22690a6a85ae45fa5694a3a85a83314c85f9635270e57c4d0b5a9350e12ded6b7acf13998c52e4b50b5238b637adc5ba6ac992cbca0a664f63a84a16a492d32d114ae1b5f033a132b4a4a5c4d3e1514ad9252d6f2509312c6327d06198b60ab5158c673f4c55fc4e5e85d5c3f4cb44d3e0c5378c55f86fe1b0f134ad3114795c85250b926e22929ee5f4f0af20cbb1314c95aa0a1ca0a9e7b9784c532a096b2f498af5bca096aa5cbd6e9dabe1395bca55324d2b4ee1225e7b21c930fe578c54c53b97ade4a3f61737) (br 135 (k 7 16 0x38c951123d564fa16bf294b9222bd08f9794351a2210ebbaac9f26f2f92b342b44fcbd116697257b844c556858aecbd112ae9792f254f89f4382a53597a1c6327d0b5fb24a1a165f857d74b59792f9284954f2d6aeab42d5f0e1979dc971bd1ec51314e5114d5214a68e9283ba8e9f59c8f2fe5ecb) (br 95 (k 8 18 0xab42c2f4ad4397715d4a588a1a1c439fc4950ea94d50b6483fa6a876598b2f16a24a5c9429d2d4bd6c8ad52448c9531649252d58a2861aa6259c951313244d3aa097a5ab6448a166c96ac59fadc8ea56515634f55542d1d4c52b97d9c2f56e66a9c898b0cad494f432626a1a3ab72576797a175f062c94ad4ae76283254c5295b9352dcfd3149de5cc4abea894a2dd5f6499a7e847aad8b134a52b24a6499b1197d5c97a5644c314a9558c695a232fab94f4f25c0df8f4d4c92942a592628c725978b2a6aa0c95094a513286b1cbc92a433b0a389d7d6e4e4b12dd2f3f61737) (br 102 (k 0 0 0x0) (k 8 20 0x1132ad4f2d50b23cad4942c4ad4950e1dd3ecb0ce56af492ab294a7684890b14bd57a2611aa08d95067657c9492ccd3119709b7a16227294d489cb4d9af8578ee5493e9cae49ca528ead498b0648850d3ab925454ab64a496ba2874923a90d551359e662756ac9306488914f666a096ae1172899429895599a7aa096abd09d2d4a51c64a9e8995097a09f4e8bb255cb6459e261bc5d992569ec569923913c3993d5348e5557f4b4c958e96cd8d94a66e9192a1612298c952942d6ac5978a096a4c8b52666e2e5512925cb14d9172c9928c994a16326232fab889a6e5aa82999b242d8b2fa389891342d319bb246ca1285ae4bd24a89abe0c92d556555635dcc937a97254a65e85a1ac59fadca7)))))))
(br 149
(br 103
(br 101
(br 155 (k 7 13 0xaf28cbf92a663148d5a96253a54b3aaa2549d284af21cb128d8a284a3324fe12eb9565292851a8b24a5a871215254e894a835d3e8da314b52746dc68c91f46db688aa8b2f55d259e925515595069a46aa453d4162a6aaf858946c51f4a18daae2e48b324b5b0a72bd) (k 8 17 0xaca469a91a40ad480aa43497e51b24388fe46952b927c2d8386b321424a6c8c5ec44ce16a972bd9c5e952589c2a714e5a95ba096f92857f031b526ba49492a8311a587b12d5346e66167c0ab371222a0a4b5b2565a5852da2d1c3d94b13abf3191b5373627ca725e46514a7236b518a8da5b254ce8f570444f68b548b1856a94f95ea585491a6498b7756c53539cbd7d436dd2e27c62a86973399750f4e3144fac4af12a57926c0ad45f94d549925aa5c468d260e828493e77b38af1ec930dca325c4f9dc91e6c494b54266aa6ab261ddc4bd7eae235352a4b13854f0f1c22ca6a4798aa5a8630d414950e2bc8730c4715cb522341b3a9e2f55f2a55d53c70c94c321eae4d54353e8f2f))
(br 136 (k 7 16 0x2c45c962a91c29aa9c91b1c286699a4a3bb8709a4d3cd9433d9352a4d328d62a0d1c58a86a08672a543a791f671435cb4e53ace6383de6d41a3d7c4b91e5898650cf6dfb4e5dd7bcda46336d6a7ca31ecb1a3d5c2e549bbb0251cc75269e284c22a5436193da094731c69d5e4b2f050aa4aacd5434b96352d5f438c326b09ab8a94d4e15393d556cf0f1725395e64962d7) (br 71 (k 6 10 0xab94f4f27ed760c9fa9f7712317e61a47579f80c77730eae85a7a5b2512d25d57a7926a3152496aea089fc95212ae69c6e932f) (br 81 (k 7 13 0x84ad4b119a3856a588a3a2c95628c51f8629628b2549b490c54257e538bf669292a5815a88158a847098a549929308b2549f11d433856a509621bc7d10e8b4358aaf125a394e6baae9bcb44bc43d8a96ce66e33a8629ea0c6d43a38b553eae50c8daa5394b54ebd) (br 151 (k 5 8 0x27b491c357292ab98616b3719d4749935429a71b) (br 141 (br 56 (k 6 13 0x314e12e443a6ea3af45ea4c2dabe5de8f5732e18b9b5068ec1d242d55e5397e54972669924989f30eae2e57a30e9285) (k 8 20 0x12d29e9f87d555359b846cdd0fcd8bd29eafbbb064cd4f4268e4d5436ba1430d77ab95e96c9453a9296ce4a486f20539508bf9697a24a5aa543fa844bae45648130d52469a6a735d0a2129a9285ca5caf27cc324c3d98669a9ca1b5d0a9c8ac27cc617aa9235164748d358a526f356189a992a3af44d6be5de8f5714e3168ec1d252d3d8d4b89aead957bb89715cd7c794735d3fc18fc18697a7a7e1a495a3a6e50c6b6b896a5cc327c4ba4cf64914f5390e2e5495566e204bd4353fab91d0c5a497a96897ab9ee8e29c97302af18757bb94c0cd8312c93348934f91a8e8b961843aaf5f11a8ed1c5eddcf65d11d66c7ba3aee0f747ab9ae50d5b878bf385473167e67)) (k 6 12 0x21f7721c9731cd751d4f0b99a8b9549c2a189f54da7572aa6b8a9384d3abe043856a5493a54c8d5cabc709932d)))))))
(br 107
(k 8 15 0xb92d50d254b129e9fa3422caf638a358cbc47888b1d0d2c4f6434bb31c8c459665694e504a3c24a758a1c5794e2bcd3458c6368ee8699a2e48f2bc47b158e598879ec6723cad34cc528c4acbd62931235c96a6c8952345ccd4b3435629907ea748b2b445a8d726c846ae4a14356a46c4728c4bd5a2b6364c946d358a7c22292a7d3b24b4748c4f97f1b2ba38cbd319a89348c1168ea1240a153e13d4f9172542526ad29e51abab1051d1d3eafa769facda628e87a1d2f48e8628cad22d8ac9)
(br 135 (br 151 (k 7 13 0xbf27c649765285eb2d3e5195e1c29f2cedbcd4c550d7e7757c324cb4f87723d7631493578e12d52515592cd4c55f8c5338e131587570e133535314a4a4b435f926254bd5d9464d4631fc8d57cb138470a6acd4f856906bd314e157a1c5fb2e314af9a9c337) (k 8 16 0xaf29c9ca6a1f4b359d921ed574e5b242447a36568cfaf4b165a9c6c9969720264a1ebe9f064d0d5a2ff6761c54d5e2255d37929355e50104fb2d1b9a85ab2d1b5498a970bdbf9675be36871559a9114d56f709793147b0a6a2a5caf21d523157b570972bd965ea9337bb91132d1b0a92f57f572aea1a4ab7d4f1e09ae7d8553aeeb392eabc6c22c9f14c7f4b97a2f4a91354ecb10e24ca553ab6be3153515caf23c9aa02b6a7c32d3e57a2250d7a46d2550d115494323d66a711b9aa23770b39aae26284c9a5522e254b2d1b4f8499b2a927cfe15266b2e8a97c1b0c2a50d11e33a7d86222c35e92527b116c88f30d9262861abc5797a4f99c4f95e7707b588de5e93e2b4b12f4e12a586a70a9584a2a2c9f61a5d9723)) (br 99 (br 159 (k 6 10 0x3842664694a428e90b2f0b95493d709a662c94a3a4a978a961ab49192548e7644eae51e5a315134f692fd) (br 155 (k 7 15 0xa94d4af94997b26ab921474f6439674a4c54f646fd1234b5fb3925aab8b34c993250f61091ec832eca737c8d624c92f1fd264bcbf1fc4cabcbb4392f24c875eb2c97a462f53248d6264ab44b64a9c95ac3) (br 167 (k 7 16 0x2a6cb494df232229295e26a54ac4e165a7c579252945ca82a4a2a94c4492c8d477e8889968b1e437986af58dc224b752bd639a8bd3858a29694c4494abaa5c56be13f2313e57856218d75324b3b1924f92c3369cbcb3) (k 8 17 0xa742494a653e9190e1f8a634d352fcce434a9234f7111324b55f17d232997f2bcbf3384fc8c87ab888a76a4d754555d2d3dbf455d5e3d97e0ce9eb853e0d6aaa7cbf64c9413299a82b1334c52b50e234a9314f62a47e9a69a952b14f95f1529f498d35ecfd2a5352f76f25a99aaf5f25a5f09f69952bf5eb2c5291e5e94923d163d8af2a5961c2a18889a9527099250d5457d35aaae423c2b57b312e5a64691127288ae4ad4c4a57e8a12e5317095379405322bdc71dd67193154a4629c3134756a1498888b2be2a8e93d91bf55f222e14d58615a5cc85354468234cc54d45253558d3b5054a61a96fd19262c864b2f)))) (br 151 (k 8 17 0x1628b4fc459dc8315c4598a2f546670fd45cdc58c8b51d1b4fcee46c8b9b8a7d8d114951b4feae15256992589c28b2385eb14e1339ec3f4ad314ce4d5011dd3745b0c659a622c48a025daf4471964c97a771316998a315c267091af481234b13858a65cdcde1525e8ce58b144c94ad3499370c53b926a92ce11e6e8b61abc5f8bf48d86294bd24c238ce31916c30c93848b378ce61afe6e0bd57b0c5724cee7f146588c51dd865d8ad146a0b14955e9a622c77255961ec6493acb1c2529526495a32d4298a02991c3410de3862264a6a2b4da3b91154b0c90aaf255fa1c08762a94c94a843afd520eebf15d168f0b53b90e55d3f46c8b19c88902528c6872deaba369fd1dc2236b7a7f4721ca7d5d256988894a3790ec334dfa454abacf1b4966a4755759ebe142e130cbd1c29aabed90de4ca4a98b4d5e9f) (k 6 11 0xa91419295a7eddcbbd9d571524faae13ec3b3d7c929a67ed1c4950dab8ce56acea3cec7ea4a65884a4259c96764d4c524a90a36a92369caf48dacd8737))))))
(br 145
(br 99
(br 107 (k 7 13 0x23dbec52d4b907b6fa22b114a5790653936570b1888b16f9bc3b94237d0934d6266a1c2352f1a49126ea4ac46548d1dd8a9ea62a129dbe9316a569a65c8d358a6458a7c16c8534c9b5688f27c9b2b4855a962c9) (br 155 (k 8 18 0x125192b92b5012bb710daa6a025450956d24a4a032127294a7a4a64a8093355c9297280d749ea039915aa2e3c64a3a9caaf852bb7b5c521bc8bcc947ecf501e0856d5caf24acbd79f44bd5a659fa2de024bc4f4ff5f13d3f33d012c89ca9aaba76ad3f4cb3ed9c90890de5991a4b2a3aa2aaf39243591966f95b09b0971245152f3395c9395349cb7cfd2b467a2c719e82f672a3adcbb15258b7c66962ada489ea9a8eadc9caaea6962ad80a849799699864a0351a99fa848bb406ae07b57676722af53bda8a3f4e15b64215a66ce497d1d01a49012e66b31065e65af55c5894a7b14a3d2f44b9c8cb37d062dd474bc5bc952237c9fa5eb71be99af4e15d93337cb729484ac55ac5) (br 111 (k 7 15 0x434a129292b0c9914f5095ab7142a509fd854257d4f51ccecfd359e84fd3d6f43750dc44f5433951e9253cb75b4aba8e97a9f535ec9cd25359893d2ed3f1162f85e2a54ea7d1c3ca9234922b4dc51d86af45092a548a15b8b74996d5854951d4f27f0d5293967b1423d5a23d2a494ad44cfa23c90ab662c915abc98a9795d1775b58a50cfc239972f14f474d67a4f4c951e9e23ca3976a131692b1) (br 151 (k 8 18 0xa8d4d352ca4cc77315afa99452e4a9604c9aea6b3d2ae5a4a3e04aeea5952a2a3ddd1d9ed9c64a8e4855308e47cd6034f19230d3361d5f478ee2e4e166c5f666c3986aeea595606ce2f2c9a7a8e5dc77302619394d56b670bd335864e5355ae2c2ef67478b250d3c52b037980d24a38abaca3bebc47a990152d5155e9e17ab29975116532ea2a6a8f756dca8dbd691065cbf418751c6b6f574e6ce4e547a4890c04bb9acc4bc98a52535988b8977494d51e0cba9a6b8bd799d4c4c5a7c94abaea3b88ea78a3cf45c88e47d854fae94f1535db885aea33155d5d2aeaed349cabb4725b4fb3880ad2a39679ca8aaea2c55e729ea9ea2ad525a496159d1d09ece4a9479faa9d74994967f13) (k 8 14 0x9299246add113f44871632cb755d1359cd79254c72eb3e7c4cd2565997abe3d3e20c8b6ec2a61a90ebc45dcc659dca716a5390d1fa95aea1367579874250d575af21a98e5c65d9ebe1bc9f1ec889115d561589c2cb69c3d9833785e1ec73279712553e18c5357ade9e3f48691a3149558a3ab767d1c2d61a6193d0af2855b01435474769a4753216a618b55bcf45ba274940489a667226438b1ea5b3a8f25a57a938b23b0d15ac59293d1654b67b3933a62c9547475fb3f)))))
(br 107
(br 134 (k 7 18 0x468a726c4fdbe379dd3ab7040873494ec912bc2bc9513485aba769910a40932d92ae8e9be895bad40ee892656e34a945bab42d46f2656eb114e4a94a56a4ad30695ab3c19f25478449b2b55b95a37826b3f52ceeb725dbec523656a22cd) (br 144 (k 5 10 0x3252aad1bec52e4324c56fa9f4916f014c46f99e7725e989be9f) (k 8 20 0xb6a72b0a9ec55244c972649b24e8c954f1aa8c944b5395ba5e3664b0110a2dca737ec23664b3d2025255d97a7a9c8a7adc66a3cabaa6a5cbe4a55d8b5ce3625e57c95316f98735a2dccf34cea4784109c8fb0b223652dc5c9415e5a9b264c956e69dfc2bc8523e4b6d5cd6725a2dc7b46d575448f92d3c2b4365295baa2b533ccd2e64b4916e56864add6d12657d464a24ab7234d397c4c5356e9ca5e2e4d992aba5469f3d0509b33d53c3a9b3255b91a15f259ab7e7e9f)))
(br 111 (br 134 (k 7 14 0x15a418eebd05498d5c66aa1d5c43c9f5388723aaf5f08b29e87475eb2c38902bc8a8a7b0f51cb7a491251c8314eaba8f0f0d2bc8f31d5e85ec3c7517b4754b3c55c771354fa864d5435da1e8ea9c51ea23fa169aa0d7a13ebd2856e2dd8665b6428ebfabd0e2ecee4591e4992e6598627a6312656cfc4fd76775b99ec5) (br 144 (k 6 9 0xbd36464ab448a6e4dd0fb696d276acadb37b09472de9ec515d564ad5b58a4e52f43c48ab347a1d241a4bc8e4c6935655e94725cad2ecaf2dd8b31) (br 154 (k 7 13 0x1255b433ccb13ac93664a950952dd934f21e9c94d92d245b4bb62827592c54aa93370b764ae24597750e1f3d13943d37628fa9eaf432ca93664aa4a7c1f54d4f49d6491643cbb5e84991f5725cb51374eaecaf2dd8b31) (k 8 20 0x8f2b4a153c5091e85d25131425692553d134f53762a8e44462d7492a637d534629b258a74509772c58b3d1512753d6498aada4aa496ac2a7a261535e66e9dce5154b54f44d8a25e8753cbfade50a86bba9ea751d3709cb14d95b94e9ba8f3f12f43a9e53a6e29e7fa30faa1a7e4fd4262e6450e72ce9594fd5a88e14a3a6e5dca74dd479fdec9f98a4dca71dd3f1aca1254c5458a7e189520cc56cdc67a1b22f31158539674faa193916f292a5433d22a14258ce67a5b6c2a7a8621cb789b16ba15b792f39d11c4a8ee6594f4327256a8e54a8610ecb1dcfe8596ea11572386b0dd3b438246eeabce50f3b90b4bd6ec5a4887a729be8cc3d2c6f214508fd57d4755d37568a942d4e21d371dd8b5328e89abe9b94e55d47a4dee62bd)))) (br 135 (k 8 17 0x11e56cf51311f2510a479325686c9928529a4ea7acb1928f16264c446198a64ab69213f61992ad44499a9aa43250a14f671dc63658af2eccb29d1e4c8a4a3cb9264bb364af12ecb29ccf4a87721d7729d1632d2f0b5334fa324a73351f254f43364a65cc53f3513d4c4ce444a49492553d9ab2c8da22d953853b2cc9314ee0de6199a6ca9d771dcfe1b2a7438a4a0298b0cc5578a4a6acb2931167af49aada15b6d1b26699229d723bd84a3ab2b6c04c5a19470cd1bd4e4ba8f43a792f32e4bacea3d0e9251c61a9f4328f394be63211862d4bd38450d352c4b553b64cd0a75dc8761c950a494c32eccd478cd19b254c82c54ec313ecd5682347b475c24f85396b575e9873108bb598692cd48dcf4678f64c9625e8a761d0d970d) (br 103 (br 134 (k 5 11 0x14f1b444b71434950a1e5965ed6f4724a14f42a9c7749602b3a3a4968e0b15aa4b014756f3f) (k 8 20 0x494fd16d3258b3164a29a7ead2acd95819ea8a17262a034d5f480d74b3a7e9ba8e62cf44f9c25898a64a7692202cb4fcfda9aa4a1851d37438ee53a2ca1aae671926d1e4a1a6ea79fca193a8514e4690649ad453a6ea96584a87750ad4a74c5331922d65e85d256e4c5fa1472de5e589873d88af417a4fb2d1b23c4a97ab764854add2525ecb80a733519a2447520d393249f5cada4dc64d3d8a28e9ccdc9fa489996f4728f4f4be6251ca723ca7a8ecb2de0321)) (k 7 15 0x186659929a850b0cc99faa4629969512a98972569b25098a65af4a48bb4e66a32cd330e4221c406cebbaae9b8eec336421d5ac55e869a7e950eeb38c99a96750ca19faa44d4775753f4c8d914364a54a15a98a18a50cf666bd5b854adc2dd5233cfd2122d1e364cb34c2f69216b6723d3d495319a95d1bc9944d2530cd39f8c34c642b74fcbd0d))))))
(br 137
(br 134
(k 7 15 0x51d1b57cafa9ab72630b0cb2dc54a93254e53d4c51da385bd1d834b69e2fd4f2ded655e16c70c5a9ad623a6c95a58adc8d5b4c5a39312c52d446bed71772d74f60c1cd7ec38dea5cfc0973f5f931629af5f5b85e94b5f4f92d4e53153e16df03159a6cc94cb4751b4f539a39314fd1baf8558c5499c24fc95454f6a70f)
(br 99
(br 133 (k 7 15 0x149a0a9b3f574324c56f9fb5327f6706fd2c8b34d8729e7eaec1c5b9fb3728aa8a9a9685fad4df506922834937ee21bebf18ad361e7e17e9b9a7392a499aecbc2b5713265ea5aa71514197ace6fa968396f52c97d9e6ebd870d04df4267e4fd47192dfa9cc44dd2d7e95d9c9bea3c744c8fea497e4f54997a962ff074dea729) (br 91 (br 159 (k 4 8 0x11d4e5250c657d1d2d24d83133c388f2bda72f) (br 164 (k 5 9 0x92ad74f55d831633729f4719220264dad4737b364946f698b55066f2f) (k 8 20 0x1a6999793ea792f999be5aaf434e5e96a5497a62a9096abe6eada66aba9e64d6361dc366cb5b273717247b4e5e30ecd9a72fc1869aaf2f15f4fa3d74a3898a4ad397edc83818adfb3dacaf9bb06126b5b36c9cdc99a4ad32d6ad9be5e4753359c69aaf2fa3eb49baaeb58b1cdd9b2ba4aa6692b4c6f9782548f1ada637cbf07a30256d6df17c6f67caf9bb064f5252e458e6e69d9e5e2bd2fa3e64a7b064ce8e4dcd3978a3a5e99cdcd3b3e3c40447bc89526cb9aa897ce5552ed476291e15f3741d4f60c64e6e2e53169cbc97ab747b3e1499933a79be8490753d8351c4e4dee1b369b9a72faedc42bd8f9ba0ea7b077b))) (br 151 (k 8 19 0xa09be2e4e12945ca66ba576e2384b1326938329250932528d35251e3f88d264a5578a52bee36b11a2f45332d8a3f977532ce4dd9b61cd31c26494a47ace6ba6f49b58df2666fd9c662d67fb8865af499152e10d3b5ac6ba1bc3314ccb1ac70a6e5b151314a95e9c27f26ea68708f19541244d320d624fcd354d3223d4a648c5384c9152d3152569fd0e4b162578d354c7f4395c428fe418d3479224693220caf5e899295c2244d32a49b2344d95269aba990fd5e9526998aa5152e14398c12f665786312d5d1fa6f1763599753d7949574afcd84c99688b842ea2252bf4a9196475f9335e53124b494fd5d69a7c2024fd457a6697258898972bd172b17e8911fab120cbd6299293) (k 7 15 0xa0a4a316baa4afcaf1376face57ade17a58a6edf5beae3f4e1495374b51d9f88ecfe8e06f2a4c99bb7d6767caf5bc25d376fadf5751ed647a4c2392e52c6f2fe7e6bacea78a53253145529838568932be4a94a67571fa6999c98a66709334f5292a4fd58b2e8e9f))))
(br 94 (br 169 (k 7 16 0x314b52ec9947461d37179a8abe7ea655d53cb597afd3f17e9f29c324912ee5e858bb2bc6324d0b27eae17f57254a14fcee2ed0b27ecebb8d95396b3243b95e53a4e6edf06fb165e56a728ec3ca4a8e8a90fa289f37d3f324c52be624c6722629342e6e2be5f07) (br 159 (k 6 13 0x11d096d5d615b9fa839338dd7c5ba4cab18798a3a46e67470df98a729ba3b0b0c5579415f86c98b413256e30741c38c95a855adc771fc9f41e664f577235671ddbf2f) (br 179 (k 5 13 0x13353cb52656f2f0995ba9e7f0cb32557839a69f2bca715e53cdc283495b93e85b7c4f9570f) (k 8 20 0x4dc65812cff374cd4fd58dfabadc37abc1bd6e8795e9b24c5797e87aad0b0b75445fbf65e4bd574de162bd0fa39dc10ebf1263b97f370c5365639b8eeaf41e5e15f2f53ca743d5615d5be5ebf43ca72be8e8b0afa5ea3b2cc98395e5256f5f8cb3261e2becb6fa7c1432944541aa91b4b57232d0f808aaca5414b58a10197ccd4753cb522c9f2bca726250c1c97b7c62abf0fa4e3c6c87d9eadab0857cbd0743d722bcbf43e02282969fb8f1be879068b62888ab2c094a5c88e166037926694d545465e42e9699a8f3112f42e7264a1e37f1e46c8dc3ccb37d16c5a4e144cd29aa9334b42c8d695406f216ecb3354231f2f4b53321e7e9966fa2d8a1a665cf46599aa12729ea5a9ba1eb91755860e5fa1f0131e43c8345b16bb710df63cb550480d751d5de6ea7a0e2ef4f43d3e29cbf37e177b)))) (k 8 20 0x31a84772bd4b5aadcab25eb1050a1696c1d5652885d1ca55382868ee12950b5f8b16b926cd16e2bea2adcd7429254cd4fa494f9690b2ecbf46cd734926c91ae29e9ea152d5f8ee57b4cafa9642c712b4378eeb764976df1075ba5e55a16404ad16e85b250f51cc64f56d3f4ee19269a1c9342c83aad1609d2b5be5a916c9192bf34d3e07741e5ea3907558952b56e2ad26c92e42be5ed316e558a8cf65ed926ec525e9bc2e7e13f98a535f24b6b2530bbd89fa6e6fad6afccd0b28213a8b3f45694262b7e932f1929f93f62c9529b887ecbd3f4dd1546c4bca737e9333b3892b64d331414a5d1b49d6c8b12d5966998b49ae93f20e545453f6932f4dd150bf648c951d9662cc49eca6a6a9))))
(br 131
(br 151
(br 144 (br 97 (k 7 14 0x11ab1aa73720c45aac48a02569063157a28685a2c833189eaf1dc41a6e4d48344493578eea9216614de19ab64cd5b54d56306ad93d3f2bd0687a7cb5b2ab48de9aa224f8ee8f2dc2b6fd2b735385062d901c3a6ec7) (k 8 19 0xbc9425caf49f172c93846b8d732d3e6385e98c2f55f532c6a9a167ea7c2548d579924f91e50b1cde54d671b87ea7d0b2ac35ea6334b92f4fd4f8a1639bc8a0af23ca137b1d5359ca618d5326a7ea7c57b1c3f53e639f4c34f15a5c9615a56598a024c4b94045e93a3692b61b596153746284b940531ca8aab1c8f31ed099240a234fc3866ab432d7a595c331216a1c043858e669ae4fae6f22e6ba990bd284d932eaa316f25c93550e023f469ddc7090137e06933309c9c379628c5568e126e65b16aaa4d042e4c53656e4f8b72b45c98e6c98aaf708c534d57251a665880ac44e58aa126cad6385eb14d932d5e479ae20d0f4f84fab4b121c8f34ccd31c6cb15c22e457af4d31435c95e62b5d568b)) (k 8 15 0x2d4e132cc534c336224999657a5a8aa1e85a7c699961973342d3e8b19685a2a494b9888c30d6ce91e98a967ec952942c61c3e92a90d3314c39285b976578ab619b222daf254f861a7cd7878d342d2d9acfcae8c9a48aeae4a1cf4ad0b734e72a5d5445992a199a699874927b35888bb27cc91964f9a630cd357d4c9e8a1aedc434cc9aed9c619a662cd62a1864d9475357541186b29365ddad4b58c645652b5396296a50db2af2c6a5b2e9aa7e1ebd2026495535cc9aeae216a9dadd332b699a7ece173012ecd73252d9a8b92b4c53344f922e1276c935e9bb0e4a1926698b2594870cf5611af252bb552ab8f2d699e1492dc454d3e5ba6661d9c9c8d399a9749173358895d5c535155ae895a4ca616c7))
(br 99
(k 8 16 0x17716f136afb5986b70b131b6624b6b56c6b619bc30cdfb59ec5ba4c30c93b5e3cb5d7c3795ec7abe61d4c163596d6a9b0c406a69f186b790a5215f655048d30c62d6549aae579875392cfca7afe618f637d6f4fc94aa2929214967e47925b7aded60cdd711e9f8c3b36b99a68f5bdaf1e4356752d3e4fc4b8dea5a7ea73313d94896a7ea51725a9c29314a9f26ac90f6a0aba52e7e4fe6ab707d55579ada6ec3928bd5b4c916ec52aac69af3115f354cc9acb62a18a9cc94bca4a618d2accb61b3b2b22c5599f8a0cfe72aba764f5354c5492c661cd3adafeb698aa4a633f15f56d7b5fe7eab9faa8992aaa7337949314a53526b378a8aaab6e1a926f16c53b4c53af22b549a0aba29c9b6fd2c6f8df5067f5325e430b)
(br 94
(br 148 (k 7 13 0x4f4fd26a326ba4e5119eea4326aa65e441927d9e9643ea7e9aa86715e46c9a665a87492a6a3aaa5b89f2ed0f55586136a1d259a9ea844f94e27ca76192143d96132ceaea9f6496e2dda6132c357c0458e7e1c47d4d62a4d61f3114746e1e126a1a76a32ccbb1425994a54976c342dbe0e2914e4a3a9e559870f2ed5e1bd6ec5) (br 144 (k 8 14 0x2bc5f10637a96df18b0f2a6315665183395ac534d5e43d8f5bcdf1a7474394e9318a18b4122d5e5385ca72a7669926faac549fa9a9922ad4b99a1e4c4df3f57b2a4c93668e9f2869a89120cab37854ab4bb2ac932f89bb14ad5789120ca92ecaf3b89fd0d4f56c4def69f9676b1535315f775396b2d74321eb7d4cdf18aa1c6d334384d66687ddd534fb0c619412648b37c56b1461e7ea1b0d5e2bd5346c56a034317c7f438c9334c34f8cd24c8137d4f0b2ca9a8991868e998ae3d8ada093e5bc6987f4f2bc9fbb89985880a1ad942d4eb7) (k 8 18 0x4ed7114e5b8b754d3b3fa9e2dd354f9434f48d4d4c56fccc9acdc57d479c939a4a2a4de7a51e6616eb31be7727d8f143a4a737b9d85b987394cd15b3861a9f394cd374f67e27a649a69514e57ae4c59ac6c27cb7998cb316764ed43bd8b7b39013266b3127658461a87498d89dc566a9fcb44ed67525152ca9ea7eb8a93392726493f358da8a3648dd25354fe5a98c2c5a932a0862d3d4137c62b0e7213e6919a79624a3a9e9dde430e169dce44fad65b8df85a7661b665a28e4fc6cbb9a93b51cd34b55399939526630d28651c61cd53d8d8b5c6e6e26ac398c3c69a6a28661cf461d7265615910d94f5736d27a95285610b73368ea1a670d4d65b11)))
(br 134
(br 150 (k 6 14 0x42cafa7ca1a6ac30c385a6a4d91a5b9764fcaf69939659416bac424d0b29eab2dcc32c6f2248b2348adb224aa4aa518691335319c9474ec45aacb730eb2c50b13149d618acb14b12756ed9) (k 8 18 0x32c61d246196e629af41276499326593e3156e365490d33b61ce430cc535e7669cf4a3a961865dac76b2d2a0aa353293479f85bd1e721b361624a9283791c254a974915643926618c52d4ad2956f399dc94334cb63ca95268e9d8c337ce124ab5b34d3314d78dcd427f6b6193e30ec3314cb9da8e14ac32acb71576b51ca4cee4b3309327c2bd8a66aac0d255e0d6b9fb0e4b0f179124695a5392a58a314995d9be659a64f90f2b586276ab32d9a34cc570cc4998cb61854abca1558469525bb0cbb34cd73156224a9cb0c9f42d47272a2addb224c2bd12ac8b2c524a62b64505334c68e61aa6cb34dc242cab28662a16c366c842ad472dcd399a8a4ce8634e8219a69ccd4192a6b11))
(br 144
(br 97 (k 8 19 0x4dc1ac73a1a168dab699d9c5ae869ba675314e5bcfc50d3347a7e578c5365be50c4b94e43d4d7787acc9b9334dea69f91416c6fa1aa699a7e879434cd0f4fd524f21e6fa7e1bc8f087a9aef0f4fcdf599644b90e5b84b9be579bd7715cb721d666309621ea646a2210e53c3cdf4fd526d1be1065d9933f549dc26eaf1dc889269723f4e13dbb2bcdf23c6b37856b7c7723cae43cdf4394f56d1b4cf364fd370c52b55e4788dc3d2e4cd0f6bc79434dcdf15c6f1dca1a1c8f4ceee1be57d0d4f4fe168b1734d67e8d819e92a0ccd876bcdf2374f2bd0f516ee14141b0e55cfe16135339bf3321e55cfea69f) (br 133 (k 5 9 0x162d32dcdf0b9579422cb392b5562bcd9708b35bb1450a5a6c9c2cd1325269e2a4ad315bec9) (k 8 20 0xaf2ec5f43cdf147659ae599531beb162a4c879be51d5d37d26c918a4fcae52d3f379335fd0e12da08f6c529c9fb34df2cac915ed3a389fa1e579bf4750d33d99652c54121e6fa7e2cac557d4f4e15e6fd1d33cd8d7384a928e878af4b68699b1443cdf4fea6c92eccdc790f2bcdf0a95c9be64854abd652858a4fd9b53c1869d24a11a65dabeee12a59952c9284af192b92ec4987123c672ed5e50b144b87f23c9721d1651d66cdb5aac4d9fa549352a49695248d1d9232428a655053129e8ecb70888a5ac915a96b7cb92ec7e936d755a7cbd9419f967a78955789929daf11c6f25d3e2cda35ec629a66cd3c2cede8f1579f5fc4aabc5d9929fbb857d1ca3c6c4fccf3614f6566ca7a7ebcac54111ea795f772ee53aa41be8e9fc794327e504de53d1f0665450dfd69234649969519664aa469aced6b7)))
(br 159
(k 8 15 0x35c668cd8094242e7a62ca42ba4092b3b62d4f8dce429e17370c518b6d5553d8dcd49a9414d676a3cccb1cc414f4fb24c335ccd316529aa6e98c3cc493ba98ab3242d91ab70c934d565ba3cb88d2d78a69b95329c8f87956c32ed6618a5a9c26f992ab11a64adc5396ec3548bb334a5b0ed72766b90a57aac364af5d9aeb70ad10a54aacb36495e6b8853659b5321eb99575c573a99731bd8b54eb660d5656caaaae76c34fc94628c90b646add4727cc392a6b2d)
(br 154 (br 79 (k 6 12 0x21eb93843eaa2ba887c95154e94924e3696b24a391161abe8795ebb07d26c954b5923257658b7c2744e9f4956486189d649f5315c90f58b2c8aa4aa9a962de36d713b32c59a264a969255ca62cd) (k 8 17 0x42c439112bd6e4552d55a177b16e4555685d9c384d332c43b264a858c92e6228ad4c5d91baf8fe4952d45464b0d0ba789342d15b79be30c934461e202c3384b934cbb35d5eb313a578ab2bcd75d9965b8af5c8df4cd62708a39af4f57d6f43cdf2ecaf5998c9499634912274cb28cbb2dd925896a7086fcec8524c66c452d599b42551ecf8be3f8b542cb330d5e6f862a2a6b966a1aae1e7713943d8a5d9be699964c84ea5a95648c55291b43d11588b732cd37099a811a665892ce50118b0f35d668b087976b92d58643d47709be0fa30c8f4ec95294551b6491b11b3e8da4eb2446c8b2752618671579970f186bb62880906af23da6a9)) (br 164 (br 79 (k 6 10 0x16a53b34b72ec214cda79832464a2ed6ac937c8aa1696a3687b0c5a9bed723685a1e88947204c92955523e4a9494742d0f4a662a9) (br 74 (k 5 11 0x1fb2949412e6f494b5649c26f9b246d2569976b3) (br 69 (k 4 7 0xd2a2ab6c351ca39ae66aac619a70b) (br 64 (k 4 7 0x32cd3192539be698b566976b3) (k 7 20 0x2150b26cb125292a637b26294d4d67186509526c90f44562968649625ccb54a7e8d734cb12ace12ed3a5685791ec315ac92ecd75a896aacc366acc0675ca5c93284de6b9b22e5869294a7e93a236c36695a6f92512ec316256b7d52630b161996649a61b270b0c5691b35d6ac914a56b4c8db34bb599b469992708c92ecd75a93a1568f1fd0f668df30d5277))))) (k 6 15 0x314d7324cd087b24e127caba3a9e314cd21ec921e9c9bec353e6e52ca7ce6772542c52d3b92a731106c9869f53d6f37e4b331a6508c9314d399c54384c934e2a2be4b31)))))))))
(br 133
(br 134 (k 7 20 0x46d434f5394d4a1a731d4c52d11d9c96e22cc32de5ac725a8e8b706ccfd4190a7a526629a96758d438d93996af57e5dcad15cb76192d6393f4f5394d5311265bc6cc32958a4e5354c56a1395ea026c8bd4f9872d4c51bafb7c48531475394b4c716ab79facecf06caf45eadac56f99e8dd5c29e72a2a96a39012b45bd55634e67e9e8b79da62aba6b4f) (br 144 (k 8 14 0x17a6c9430f33c2b6f217287d9ec222dabaacbc30d6e37cb93b8df538a7aacfc538fd2dd439f99e50d39878cd18ecba8e5bdacb5b478718e5bb0e5e10fbcad229e7234952bd0ad4b6b626906c96fcc4a39475e9472dcb96cae637cb99d88795e6fd1c972dc67a9e634f0c74594f43d86538bd28ec56f8565bf4717745a832f2d687cfe87490c3364c9878a75b8bd2e4b716ec329ec918687b365e2869c96f4f59d0f4bcc36784c9872f33cb7139b5cfd8e2acbf2dc4b562cf31ca12a46395e7d30c2acb715c9751d9263986ad2344ab65bf01) (br 99 (k 7 13 0x524c5554285be9c9fa628ce98adf3f6933f4ec5767a62af2aa955316932f13f54d3b3f5be4054997cc425a5ece56e26531979fb372624c67e2ca9da8f31576726f84fd7a9db7c56a8e6fce67a37e031d1553251d9b9fa16b2f52d534755a326922cf2f9892f525bf15) (br 89 (k 7 17 0x4063a8dadd770a99f8bd3f8326929fa6b1b1358d9fa9ccb53127ea9c749c9fb295f89aafd2f3726eaf29c097a4a7e5794f1b54d354a66f4f13b236a9a8b374d52d4c57f4727a2933950451aba47cf51d0993166e51a7e47a87358da628a9494c6530f) (br 94 (k 8 15 0x4dd572dc5bcfcfd2922dd3daecbc4e48554d359ea922dca798b7c1934959c9ca7694cfd355f93726ebf292874045fa7c69ade5e27264cdd2f0b79ca833f4d59e27f3d59d3509fd9d739ed25bf1b1435c672a4a7ab393d1454596a619bea1d24a1cfe5e554c54f48da153940450e5e991439ea9edf9a8b2ab73761c15adfa4d9d3f9892f25e9ccf497adb374c6530f0c99b96eab9316fa1e4c53d5849f0c59b942b0a7b5d2b65f150a1a727eafe7e4fd9e4f5394c61e28e9fcf4ad27f316f955406bb1d) (k 8 16 0xc4a72c522b612534f236a7a5355109a19fb490cf8da1e978fd94cf494a5b012aea3a5e4a52d4ee024ed395153525e9acf4325399ec752d0c99eca67e4a5354552fa7aa64bd3b237354b49eca515a4887a533f98a7c6c8b530e92ae8992b67e0b59e91adf27e9ba93432932f26262bf6520b5574cf2c4e1314c99e8d9a0cdc16e69cf537a4cbca4a86aaca462869993575cd3b9e93d3f69258d4732687358d9354c50f4be2aa9))))))
(br 99
(k 0 0 0x0)
(br 151
(br 141 (k 8 13 0xb9192c514f4ed3962a82276c5626c222d67aac8490aa2a6a2aa90bda795235d5553677490bdb084ae0557aa94130d51a4cd451cb743cdf2c90a4d96255c6795ee1186c53f4d39f861903671c2619dd3f28eb3a6e6ba2c554d75c8e12d4c95a4fa9f9a8879929db0256d255d181a495a9fa3b5127ed332a554999ad721c48aae45ab25693e96162cd57b3d2be4a5495489fd542de92a11f4a4d9d7a29e9988d6f986d2ade4301) (br 144 (k 7 13 0x1374c4a4a4a19e589933754e244c52530d8b97027cc533eb6c5d1ca5a8e8792a6ee12c228f8b65cd74de4a5acc337e63350cb2f66b011be6199e2f4d944549438a0d9ceecb8a4d14b0ab73158e6e5d5312cf634768e2c4c933daf43) (k 8 16 0x1be2ae4a9d6348d26eb3a875d05cad45db1a873d1314dd3d137b1b16c19dcb5ab749d189bdad831819ba8f6356d165ad434dca6d271e283635acb5a8749b38a1cf4546b6a1d26ba4dcb4a96c0a8b49a9aa49ea8615649a3c992b54754cfcada961c2a3d6c92a7b6357d539f8b4aab25064dd55f55569abcc4276dea8d2437e62aa8a3e2e4b63125c5a7aa4aaab3d4e6a9f0bedaea24c53d62abea58874dd4767d8ba182b5112d67b5105f977376f986c557c4f6ced3a8e8ea6f43a98aaacf01282c5524a0aaa55d4719767b596bc19574de973111137cc32d6c73d292afa96b1b16a2d0e6a554aaaf29ca8665b1462aa2a1ab74926aaf981a8ab6a1a733dae8a1a667ebd)))
(br 153
(k 8 13 0x3dadccbaaeb3ceca1d7c4f96eb3a4b4727ecf90e4fe762dd3bb5826d6e538f6438cb25d3f0d04b5b94e43d0ebe2dc7b27e8edf062cfd6f5b86ccfeee2fd7f5dd0e5ad2e5393f1ec598b7b3dadbe2dcdf4febe57cb58de19afca71ecdfa3cdca3a6aab8a398aaad5e7e55d3f2d2a7d1d1d4e61a4fc13e9ae2d6386a9f47a483187b18d174753c8eaab3fa184757f326eeabaab3f53e7a4f492aab21116d1b1f492866498aaacfe6ecf)
(br 135
(br 97 (br 155 (k 7 17 0x46d295dd530ad6296b214992b4df50d251937754d532111b54cfc0bf458c6b3b2c9937d1bb5967cd83ea7e62acea9bbaa73509a8c77b63c6f90a9c9328d95e5f90e56a2c90a3a9ad9d3fb5850b7cad236cb4e6ee093629428eb7cada9af48dae6a592506f9a8472fd4aacb7cada9b1eb3) (br 171 (k 7 20 0x4c9be9f0a6a726fa7d7b22b8f27aa7e6ca7ddd5f9aae34b29ec7daca5d74555493149eadab0ae25caaaa4a7e6b1b0a733e6aafd0d67253531539295a9c9252854994a6224a854a531264ad54cfc9c94954d3f3165250d674fe62bd) (k 7 14 0x1674b11bc1ae73f15f59d0d9b26aafa7f8f0bd9f97bcbdac2949392a229ea2a8ea53531014d53f90a7a21b394fd554f63a5ad8357d4f4fe6367046f073f406424fe6294e1d7713d4d531b3847956bfc96ee4c70e8da1c37d119aa8a59aceaf9312633559d0db5890a2c98acea9153a72cc2cca990e0d5fa18c1d0e362a4524af9293d88ddc88d9ea697))) (br 103 (br 159 (k 7 17 0x152b527454a424fb24cd1494f5524aae4508b63b9265e9499c94924e4a26f6b17325152b54250a24ab5a12851589f2d69296a84a146a51cd71f8774dd4735c925ad5f5dca61dd3751cd72e89f29cce2bf8951c4fddd1d504e31b) (k 8 19 0x3d8b946ddc50e36b124aa2a7a5554950ca088b3d8932bd1b259a9258888d27a36d265219688cd62a5044eadb49988445419ac56cea9067555a5c9492cc5159a8b6ac2a3aaaa4abf358da7ca6a2a0b4aa50a4fc9492b7d159ad4c9c9be315394f49eca43166ea1cd6364a622287358a89adad4352c9ba8f2913ea1a8d3998a3a1be80ca51da9af40a75e93b3723501b5a9632d79a1a9a5ae721173752ca4d0d4d4e6ba18a53cdd294d5438d827596a6a72b90e29ca9ac528e8227465b1426b24cd9282e489a0d0e222c4a12348d8f25891ac518a31662bd6fc84287414e64215255c85356faae4f535a99432a48537ccb15262b84cd9293d4e53557ca3b0eafb1f431419aa869ed5e370d)) (br 85 (k 8 20 0x11da1e5c988c78735c8ea23670d7a1d8cc3ace6bd6d57159a18d755c4856f6bb0eaba134392a8a2867098b219ca7a50cb7c966a287358a93d4963a94d4c5497a86a4248511b3925111605499aa52d761c9ed9ea74f2ae27ca731ed792815e4b5729cd70fc6f4791d56cfca7aceb1ab64a51d0d92be9f25a98a7aa725456ae55c23cd792dacad9fddc5495a2633524298a3b4326259aa492a628eb85921435f95e5994a5a9765cc9492a729ec451d4a5b224a889473512e4f98c8d0ad86b859a15f2521c974c4ad4a58b47) (k 8 16 0x4dd21629ae3148935d92df139536429ea2aad444668b3649c3254fc598629beb34b85897c97658ee1163bb2c568eee1294b93354e0bd51b155e37d112ccbb1be238df3894abf38437d4656b145eb3450d57a9858a2d57b59265d94628dbec9438589666715c972bc7703bd0d7b14d575ad7e57976286b5afdbe87318a7166df2bc5d98a649be873784bb2c2edb217a90afc9728d9266a1cf74715794a7298a1a8ea369f9451966c9356494a711259a9358da9e6356c94a4298a4a4957959d312b592a91015e99a92a628d13f555794364a32e62e1a389aaa23d9464957952567456ae80b24e107b92aae55e22d928e589925eb7ea69f))))
(br 107 (k 8 18 0x5ec774fcbd8ee9fc342fcdfa3aae871374fcf64689d2233d5884f07bbdd1c9da8f3f59c4a98c929b4779096751c5f9a62da8e9d95f3f1626293c379a6630af5a94a62a5461d6a3798a6f9de1a24a84afd671fc21ab115d67b5a82aea7646aee90d3c4d56256b7cbb87326c7f2b4c9366d69dcfd66b713d9fa4ab38deb190d29292cfe760cc836fab627e2d4cd86a433ba7820cd32fd5b92cfc6c97219a64e2e4b3548434d519fa430109f95a52afd6e66c368e9f17e2c4b529d250af92ae69fa7e6a15f251165fd0c325173717f3f9084fac4c52d45056b1f4a79aa4b5710a57cfe1acf) (br 111 (k 8 16 0x30d3b187678bfb59499d8b99deeeb719e5fa9c9aada33cc92fe4aaa862a6b0da48cf2b4d92fcc9808832fe7a12ea92343d84f43b16fe61c832feb633e874705fdad6ed393ebba7625c80a779b2b634a3abfa3d9c13f3d966bf11c9717a9fcecadd1ccdb5ec392f775b93e4ed772d686a5d8621a9721a5e96d734fd9f4f139a49669aa7e314ad067adc97ada865868f39474a3cfc3a9475053f358689fca5152551d4e52d2cd0d80d7c4e4a9474c927a648a15e9024ad26f630d164ecee524c3b39392642b93d1dd6e37abe16f3da3d2566272c52fcc916e64b0c6f16e7b24c80a3a64ceca1d1c476f6dbb463bb3e420d9aa9d4484bdbd916b3986c9064b152561a0e6a18b6b0b72a6d6c32d6cf14e3256e3d97b68d6b61dde7f37) (br 103 (br 155 (k 7 14 0x5558f51d013241eca3404c9475163251dd191dc793951c54a92a1c04458fa5ab251dbd89ca3aa155543b8af4bbb1e316d73f13fac9921fa8b6dc61abb7b4fed6c798fa0a3a2aaa198b7b1ddb718aa19438fa3c8432d5752521aa99335) (k 8 16 0x494d3d05090ee2383e2d8de69ddd6b135cb88ec970e5ccd3bb9812fcd3d3939b5a9c9f84fa83112f4cb3166a315554fcaaab735928c55e435aaa62aff2565e922aabd2ab3f117218099b505654458f4b5af13ec7a7f7f12e2da7e25d6bc3d6e1a0c6972fca096abcb0e31decd9b0626a4b458c78fa1d1c9fa5a09fa4ab3395958f4753f4b61a4a5354fe875f17a495695653d868afdec35a1a9f63e6a4f5432e66989f5fa1b2557c57e8e64ae3359fd5c92a7a4f54118b2d50d7a28eaccb53d554458c64fce61a50d411161baf64f88f475ac444bda1ddc458966193ea706337a4a53ade4217eb755c379a653ddc5be3e7f4f)) (br 155 (k 7 20 0x1350ee7b27e4d516598b3af8a48ec774d5212ce76c30bd2cc6299270c853543d1c619476599213b04d631bc77b7b3ec7a9eafb0d09186a75992a474ad16ac9364a4b157a1866f18a658b359c776191d9d9fcb5966618219dafc4aabe42095aa9d44a9665497ac99a8364271d4ce259436b2fcc50672a6d6c357e7eb7) (k 6 12 0x17a1ec6b2cdb249592424b562adc2f4a13648322f0625864e2d7b3d9479dabe9f2d64f89f5390d16654dad6e60eaec79579dabec3))))))))))))))))
  · exact (br 100
(br 138
(br 131 (k 8 17 0x15146d3d2f437d172657a5a9434eae5550b9132814e96a890df2657abeb0a368df2d53a969374d49d4b6da4696d5c911524df2d67a952ba2565a2148f2a4d330d3a12a9f12a3baacb334d7ad117a12b1712ad1485134784ac5d3d2de49cd5214b8bd6fb149ba5aaea5ea8a424c498af48d18e2d1545e91ab918ea5a0b722f5571be5ab6485d685297341d08a0a8d134f72a575532625aa369bd24c3486ca30cdf2655325f17486b225a9b85a8ba436d6548baa690d66e230e22ad) (br 136 (k 5 15 0x4f4bd123b3b0e0b9b3b0e8b1bcc39ec3c7755cb731c91a36df1359ecbd27) (k 8 19 0xcf27d1717262a6a31da2106c797e5c95a629a2bd0bd5762e45ece478b7909a22e5376797e63cec2fc8b34eb69bb666215956ae2c70c7a0842b3cc72b6e2d110aabcd67a15a989a29eb1cbf89cbc254fe4d5495f92e6798e5688f2dc5ea7696b1e5e4bebeab8cf2ce9e10a3b91eab92ea34be1f4326a132bf5ea5e4f9a218a5caf497cd422d4697b449f6788f1469f09751abe6b33c4f9b24799f2f0c5518b8cbd6eb392f378bc6c9dad62766cc5caeb44c74d65e31eb25fa42a995325ec712a63a6335146d121f21a19314d4d155e9e24ea7dd51b091abe95566ae55d2387a4343a4895484654c4c50b95e93e9098e2e5a2850bd254c5ce9c42dc932ad7a4f8b9908bd2acc56898f751a2214bd6394990ab67a2635329eafd2463b44a7c8626df)))
(br 142
(k 8 16 0x27a68c3d3f47c8f17a9da06a39038fb1ccf08f28f4347d132c33d4c58e40d7e67b049f13f33d47a1adc17eaca976d8f8bf31cb79ba262971f4dd136886894661ab461a1442b345e9a2b59885696f3f2f4d14867b3928e4d4979b9a22dc974859e2f4d9878d19395b4ec8319e68cde2f1b18e9fa4231e3e2feb5a544852b43aa825556639462fc7c8368859d1f4e67ead3462631c2553e4596e559465faf42566a5ea749f8bd24d3b90ab45698e5aaaa9ab467a4d4850ca5b51342ab451a26a1ad6620b79fa7c5ab452112a1449956b1e02df02545f56b1d358fa261476fa82bd57cc7334ad47e7b11)
(br 150
(br 102 (k 6 12 0xe260a54552b531555351475f8ee9b92e17b371dc976791163a4e8b0c73a8aa52a6b4130c8d8b94f98e67883a269bab4cfb695546d459898317) (br 98 (k 7 12 0x9baea89a8c8f46c24ea39c91e11f5d504c3978b330e36bf13725d3d4c546a192145e36cf16644d318ba1261adc4fe2e6192156c814c45f1c48ba55134788ba55214bc1c8fa76838b12dc812b64229641abea314a9cafccf5e91322698a248998683a63398b89ca8ca52b5a2df) (br 82 (k 7 17 0xa1b7c8b1bea0a2eb91c4544755c9f41464aa970744d3e67b45010b347a06113254ae8b18c6b1cc7f1ecc32cc8992a618f68f6388b9c32f46c5883eb9906a5c1c63a0f134053e2548991e3f92a3db1c9f40d2e424df30d7ead) (br 78 (k 6 11 0x40c5d2122f0334468a079524265606689112ed5481d946557d23e2e84a548b8b742517819d42e5beaea2ea0827d72df45cb245d4198a0225535215a2bd) (br 74 (k 6 10 0x4444f8c18f8412e60e9bc5c45d8e319565fa2cd111718cabb6917344c7abb7c678e66398231d274596e0e6a3116ab20e6ca7dbe04b134dc5329275365298b855b7c51b3da2bd) (br 86 (k 8 18 0x1a1654b14444b97a7912e4d9625d184227951771288aca890452f55dc4a227d117504c39792e524592f5bea1a2226f170b688b1d031416fa2297c841c48d6faf28b931a0af4484bd6f98749228888a29db1d172cd0328321524468f2bd1288d18e819148b9a63da83211be61d246b452129ea922aa622fdc2aca2257c5ca13712ad17384849a375be971385115642a5c559444e14689e8c2df45cd15e94931c89a631740cbd202d15672a276c72cd1740c88a2f852da8b8f7216542ca4270a34bda288ba7ca4acc22a92c740d21344bc9a29eaf6aa13e5b4bd90b7c47b445fb0eca851161ecc31f4811368b2249ea628d23c555316f98685262aaab2b29351163811f2b8fe8b1ed174db1cb72fd7a2de0675) (k 6 11 0x75514146755462e07742916a32349f6fae44f9264da6a598b35c9f445a830108551883a2e854d53e08342a8d9ed1)))))))
(br 154 (br 102 (k 6 10 0xb98fce52f46d074f42fc9f31e5e27e0e13f2f56e3660cc447d439ca6241ca33067b290e2c89434f5415c89d1d4a798e45cf52b11) (k 8 20 0x20a12bec04b91461738d97cc4235464a9636d262809a35d12a97842c05627d2764a5094292f5251f388952cd833d2743481564ac4452609f4699e93d2081f67b11514b21beaea833d4dec2255951a4e244469a48ab33c51a6cb306515532bf0ab4d96627d7e7d98943585074f427dbe4862e3e8bf484a34ccc46391f41dbe27c8524cd32ccfa4cc4572082a325264e6220a7c51b3da2262a331d0727c2556ab7132a0afe02bd162ae88fa0eb9525291468393e5fc057aa50b75ea069d9394bcdf46e3e24c6fc7cbd8383e973610d45c9a23ea167a0a34dd9e28d7f2f25c2f65eb719e5f92e5bc6c2747d8b8b724d7adf0abb6a6f079894a262a4a6ea1a0f750bf4f662aca8a46cfa8523eae97a2f68739949314dc9dd0d034e612c5)) (br 98 (k 8 16 0x1462f59e3b91e5bcc408b51af662df0c390d0d5729237d7a5d563909a739052b7cb75e8fab686faf6732922e548b781c242a67e5e91b2dcb3a491b37da227650d163ed3c569264d96e51a52df2929db0cd10b72e87d3855b41908548df5ecfd3b34430d4f346cb219893f54e133d30e6992f50d614e66284a524ed65504e116e1dcbd2e8b741ce2484d12f6732916e83cc5099ed748fa864bccf2dc5ea42df9886faf47d576522bb3937d438495d54c5cee237d4f30ecaa0c845ce43294246fb467b55) (k 8 18 0x1434bc5c9865597a4bd4631d2f56a873128698ca497c04c123e89c4419f1141e4241cc19f9076390743ccf2a28dafcc70ce4457e3bad651d3e63a2c45abaa298413e91aa4cf2fcfa28c912349f2757248c51cb790abaab28c9d4ab7c444c13aacb4113a4f89d2adbe34cead15e887a4e83c8457516a0986c74fc05fa3a4e9ba2d7e8389092f486228b63965a096e2eb4528ac0abb655042153e49946a0cc5be27da2bd56cf44c65e94a7231c2dd2a41a9231cdf2dd825996719e8354cb3989a233c60b1cb780af67ab523d09))))))
(br 103
(br 79
(br 136 (k 6 15 0x284712e422ca71747b47d7a7e99a4d5033e84a539a2a2abd5085cab2df162a74acf412abd9ea2acbd2491a6a2549d284a52a44ab34e18f9bf0d08fb366a54a066fa9247e1b19) (k 8 17 0x1154b4465316697a47d31465218693548e3a1314659b3551501063cc5019aaf51597a648792e438cd2acb18b88ad5c66a2b1719a8797a8c868d30bd9aa02668bf0fab88fd5d0f4b83da84bd57d732d6b9ac6afc3d4955d2d538bd2d4a30b129ca969c348f8bc6c10b350af9a8d33d28d6a15e42cd52a58a5a52a3a1679ea2a5d53d4963c43e63350a753f0e63aaf232957a23691af4af30ca925cab12a51ad61adf24662ce3b1669a9691b1c53e1c63a937f12386aaaa4a63971dc5ac8190a7a9aa6291a3b679f93f52d1b45523ab9a70a55ea9281a9c86a3691d5c90a6291d9e9e26aabacf3d2cf4953cb3cc65e0819c2954d67aa4a1a98972b51794aada3e8e244a625ca644ba2c918ce239714e52f4f172a488e55b463efd))
(br 142
(k 8 16 0x1118ca548bc3447d3f4aa4281bf48f90a2471f86847ceca72bd1f6389bced1f4c62e24eb753480a3e98bf606b512a4e83dadca350d1b5aa840a180a32c745d0316e51c3562a50852d49529606255010958c8ea37e02a54c58e143191bf1f4c62e575412373f1872712a9eb7c58c5e1a404957eb044349540d2d53ace2730d4f64e16b0d4fd038fa1e9b98e46d4d8bb348d93946efa7e90d486464f622e11be37d6e37d4a27f0d4dd312baa5a7e93c045154d5053f86a6e98da53228486a6226602b712b354471212a50a1ab714298c8d11bc85b90d889fb7921a8fa6e50a63893c856e6a8896f0d4dc37d6f3d4c6724051f37c5a955aea8293a2e6fade52bd08da8ca7529fa3aa6a12afd4344ca7451a955e55821d826fa94af63857a3e50a8c3491a955a8a561851a36a51464aa729ecd57ad1)
(br 128
(br 102 (k 5 13 0x1034850d29e9d97a9ca1a9ba6231e5e4ee422f646fd21a9f92f30e431b14a4a986a2a1ac1) (br 134 (k 7 12 0x27ea08fd46e7b2311631a7f390bd9faa3350bd30637311a32d12abea9a4689cd3d7a2aabd5f55268c84294b14d575609650c326712cca9335162529a3597e97159559294998d8a798668cd5599cc9c93a6296a42df) (k 8 16 0x5ac42a045949560c8cb70af2a65e252979f54359d31608a1ca539519415bcd44a9468d9725bcb46389dc842565a57b1c9aa5297a5a90c0d6215e9d92181ac55221495235a20d65f91a4a8fa98a8a9915e25642969034b64f3518e81ac57212dd49a56d2e454a727565585143b2a144a54998b2a2a893a64a95ccd44d4b793a5a8dd5448a557afd0a39396e918bf948a32dcb99689692a57b1cc114f5264f03182a90954b4d6a1af43eae4609525ec8d1b7ea9498afa28e52a49522dca3233432468cce49ca1e93a332f16d4295edf9a90f4653149d2fa28aac0cbd215494f5390bd40e8640ef22f717291039398e5ecc44fc8b8190a9d97128698d26532f544578955ec8ca497a68c6dfab5)))
(br 135
(k 8 17 0x287575248c9a298c7c4aabca1a5e4cc0c5f6529092149d67918b19499794958e36a18df5ccc4576629ec866a12a9acf6224444f6229491b98cd6aa26b3156d3750d5525f4926288ae4a1a6af488a461bf194c5491292e662a492abd9ad148497aa512f2566a2628ca5284a73355183b97b356f9295044a93d5b48d57a073553582213392ea33ac684b7c1492ecc5214d4a551cbc8bb068ac51354a93d147312e57a3051181829d7a4bcee81cc5198bb349a8d198897908a12bd572ae5ea649baaf17978b2cbc486ce4bb0eabd0d3d465be2e53d3862315)
(br 156
(br 72
(k 6 12 0x16e9887d88af40e6b75ead44ca22cd16e28cb746d8a2f52a2365bb148552a224453f31d9b2d2a6a48e25ca621723e9331f4449e9132950d318184ba4f1f50d31908bd265a2fd)
(br 51
(k 7 16 0x5bac457946204464fa84cd486df430e1a90a135923296a7aa4d356220543a09454f496d0c69948a370b142daa2c65099aa7a5657d1634d1625f947355061ab511f48553589274848fad61a12786ac67aa4a627086918eb15058a68bf445aa614e50962a0c367e54d3f29e422830d554a726b194c62e29d8ecd0851cc875b9625785fa851622e8b0f6955385fc34d14c53229698c0d5311f69a62cdc5d46bd)
(br 44 (k 7 15 0x1114a5310a370a825eb144457a9525a4097aa6cd48ca7a96a224666acd17a669099aad41723ed5561224c53463e2063eac4cd384b9445213467aa495d345499b8bd98bf42c4552f54144535ca8824d42f66b95163113e893a36b5284850af1752a428a358a82c5346b21635914f3526abd4459a2f6630d) (br 37 (k 6 10 0x1371a25ecfc6327e4fe4e3b90e9ba2c86a3e98a6ec729e5264f0329e98a3eb992d9bc5c9b8a755cbbc9d379f8c648d271dd37458b9c9e0623e9ba8cc329e2e83) (br 30 (k 7 18 0x294385355065a2aea09a63ed768a7ea7ac5135345fab522e9098e88b3440afa315493466aa6a8288c34509726886986a6e98af48192f55ca312d2f54f4ed57bda069f95e4ebb9032392f15661a07573b92740d0e15993a5b0d4654e9b9352f54d23298a6f2d162acc362e83) (br 23 (k 7 14 0xef5711c8703ba071faba469729c53d2f4ee0655d3b4bc9e318df53c81a3ebba8d2f45a7f272ba3ea9a5ea622f531968b15661b172929fa2f371115ea6a45d032f65a4d4e12f52a26f2d34496a32c5528bd5a851af4a1264850a358a945197eb51214f5be51b14d18684856217e58c7d2d4858a5ac353d4c45eb45fa12b271dc9729d5731d3713260c5d9a75) (br 16 (k 8 15 0x99344a7a9c6f96e4cae496a1a7ed248b9a33721a8ca62464e23450d25a66c652a4654e3f50da48cd2d57231d494fd173466fb717a4a94a5a917969311f4d17e99a52493d6e1b9b17aa6a2253895294cd2d5724b50d3f6924beb76327a4ed59504bd3365a5054d4461a47d214b523595fb7f2065cc5ccaf0d4f53193aee40c8e55d3b49d2f4384d9875721cee14f22d3f93a830d48d314654e0af4edfa96c0d214b9494fe6e4d4bd23298a6f2d14626562acc362e83) (br 9 (k 7 16 0x16e2f5be4c9a2954c44a94a868bd5a8e1345fb4918e4464f5b1424a94a5a99a4cae4869194c67eaba9e1be68c353d938bd8ba9c4b5598b9a33723eb7a9e37e4e1391f2eeaba77275fd2f818c137d2f318df215032652f3b860d9747d46bbae6b7c9d6348d2f458609facb9bea74bd5749e7e246bd9b88537ca52d4992b26fc362e83) (br 65 (k 7 19 0x1bea7ade9da5f2721a68a4e81d5c2aeb1a771f49e1a9092781a5c4353193a9ea7051a9f5b37d1f65c6fa9f835dc6fdcd6f93ac697a468b05ea071faba46b7ab69d93d40d31979dc8c8cba3ec5adea0a9e8f37d2f93aee3b8ab48ca7abcfca4a7f372b247d499a8a3295355e85e94697c7d314de5a132b1147755661b17) (k 8 17 0x149116538eeadc34d148449d1f86b1c93aaea5a7697c0c5e93796a1b1724284a223153d29e9ea9d9117993ade4ee9eaba7f5b223498689eb150d3363225a8699a5ea54b2abea7f1caea2e68a134919ab98f8b28c6bd988fd264bd4fd173466fb70a5b8f1f4f54f4aa623f50d444bda493116b3d5c94f525314654e5666e4dc86b1c7725a86c5c9bad691a2c9dc0f37d311b4861aa185ea2391111c89345f26b4922eb98f87eb854d2dcbd98d8c222bd9e94940cbd9693d524d17e85b98f3f55c63c7c8ca931753e1b7f))))))))))
(br 72
(br 177 (k 6 10 0x63a0631e432f066cf4d194cfca1a7e97a374f14f4565290a5b4945cb396731e5e9f897c562e96cc42d65284a4266a222636755dfa5750945e5b1f) (br 191 (k 6 10 0xdf46e5290a233d0b762cb421d8a9e9a2a48878fbf49ba331505bcdd3d4662a6285ba36c52f5119699a55c8729cb74ddfb55) (br 198 (k 6 15 0x90a5288cf56518a68bf45e8b73f58b2d25e9ba33151fa12b15314cd4b4bcbf6d619a62a8d1b37cfd13b1e3f4b14a499ac8df3f4de16abd4a4995b8c53354a4662355) (k 8 17 0x19a286c52d4cd948c546c5d8ca233d0a3444b75e8a32dd8b2d149628a940e7a2d4c55c8fa68bf45664eafa5e9ba33150b5c558f444b75e94a16e4cc556a2f65a2b34d16f2d45470a158a2d4256d65baf45eac4e127a8197b117e8993f59b5519a4e9fa4a45196f2d334fd628fd444cd4652a5a959133374662a1315ec54b9384b1132b510ac50b75e88562cf45acb75ea7aa08bd589c288bf47eb36abc512d7e91b28cb737c68bf48ac467a8c8999b898a6e9ec54c53352d16270bf511aaedc4aaca668cd429614b4cd6296a1525eb14951f4d17e9374662a2d69eb1e2656e4f54988af4a52d52d10a3794ac53342dd7a4c9622f622fdaaea42cf2f57d4f9e8999b890a0668bf52d8f89ba924a6628cc54c516e88cb45ea0668bf47eb36ab9b))))
(br 170
(br 51 (k 6 11 0x184791166392ab150450a2a6896a991fa97b84434c758a2b110853caf45e90a4c9fa264cd3f6b22f4fd138999a8de6f90d132a4a529eaf5153862283) (br 44 (k 6 14 0x2648f095345325897afd05d5eb7c5e97270a2b1121ac796e3f4ab132b52544a8f2cd2e4c59aa82314cd23e96bf5625c5414d58f174b75e86696afd55c7ecbdc221ab1454b92f62275) (br 37 (k 7 12 0x37c66cd486ac45caf4e117aa09c37510d9a90d5897a70a144290e8b8876f8875b8a15191f4d21a66a64708c2589593491234532fd12a4293a5094a96a2a524955e973111464c89aaf4e12c4892e44394e997e8bd264a56f8952f4e12e62283) (br 30 (k 6 12 0x275152f4a53844d4bd384bb9d14a5ea8270dd45e99b4d19a990891a4b7b48c5acaf2a4bf44ea2a5c94a5ec44575464c8bd295be1bd357e9152f62283) (br 23 (k 7 14 0x2dc84a8cdf23c5ea8270dd4629a270a2a5297a8699a8514a8aa1a2dc695e99b4d09563ca566a645e9c2588b53453234bf45890a2c5497ea2a524955e8bd524a54657311146335322f46f295be2644ccd46f7e90d4545ca8a50a1a9eaf62283) (br 16 (k 7 12 0x21a7e9c25e9745c8df3f562a09c26f1faab9bf8f0cd8d9154665e6fa945c57aa0932254a958adc265724266ea482a50b2f37d9d2643ca92fddb84cae549b1cd486a2a2a57a5cc445e858ab2a313a6a52935335322f4a56f9351bc69265fa0d30d4662283) (br 9 (k 7 15 0x2ea2ea68adb3b352f4a51a50b1b05721c5f255472f1726297a4aadc4366aa096222c872557adf19a99089524bd2e8de1a23e92aa92644aa25499a8c55bbf44356252a5a8a9492557a5cc445ea6a5290e295322644c9a3591333509c6f7e84caf5be47d1924e6fc362283) (k 8 18 0x10d25ebeb1eac8955bac5411be5c8955baf45665ee11378da5e6fa945e8a7524bd7ea2b110ba0524a97546254a74785e96a5d5b975625be0536755b9a94a5ec6c90a2b2f14edf4290d25ecd4c82555225532a4913350992252a9ba925d1326f2ddfa29eb12f45ebf51588edc2e9fa2f6224c8994f7224bcfd4469237cb7265115c91b55cdf445195391b55d2f9b93d6444cae497d24a716e4c9fb37cdf4c4fd175392f2fa3e133591fb694452a17a5aa2adf22ab7265115c888c7d3fa4d8c26e992c6b25671e22e5db58fd26e99384de3f4bd504995b828e6e8cc54c53350d529494650d47d4f88dfc2d4b117a5749c5ea064721d462b3154c8994a42e4ba4caf4a56f8b12644c9a359132b4912a48b130d7213cd4938ee53a6e6f7e85ecd54517b3d4645897b0d4562283))))))))
(k 6 10 0x9fa9f294b4a7c55210779a9169f95725e069092f2d62f1f29a21dfa565351598aa9a47d039ac5c8797cc4207574852d4ee3e2ae6fcb5314867e5ac952ae9fa62df5362f0d))))))))
(br 97
(br 139
(br 134 (k 6 10 0x5ed831bf734e46f93f470ff3b0ab5fd5f47935a782958254a9cc761cb79fac44fe0e5693f8d982cd) (k 8 19 0x23c90945c295aa1314a0a769ad1c565955a6b6265296e95f53d54614c55565aa0a728adfc0bd58a5f5b9692966a72515559095b4862b792777315596a8a66a729aa2a90db4628b1234c5968b1cbd574d62b6125ea3858b7d5f23c4f91e5bcbe5a9ad9c6e851d3b4fd7a4ca3adf10f9fc6c9aa2b074e6422cedf4e45a5276f93e37d3987d1d1b167565bf3b4391b41d9a2c6df2aa2c6df41d07872b7af16c27c871dc8fb1aaaab2fa40ab35f106365ba2f4a124d730f4e65f311ba2f53b9a92f3366226b074be2b4f0b1294bd96a7ea2a5e9da72182dd94a6a5aa2a28e9da1d3913587a732f25aa2a2b2198d244bd6e25e9f25f7f121839326fa4497c3dba25f355156a13e9fc1d2f3059a2c5593363b1912e15aafa1d39334fe4569e14e5bdee7e19d1b236b9a5e1e554ad20d3943e5f37))
(br 144
(br 98 (k 7 15 0xa9284b95e91a9a94958d1c7717e378df3b91e1be3ba374757cfc6f8ee59adca18ee43a32479475796f2f25e9a93d435be4b9311dd0d5bc9ca1a4e97a7e3745f5b6aa56c9116edd2e68e1c4b99c893dcd872ad5b0709723e362c4b92a5be1633d2355b0f) (br 138 (k 5 9 0x2e28ec9ca7a8693a626fc3d19276a1a9e8ccbc6eab65c8bd2b43b95b63a18ad4be4f07) (br 154 (k 6 11 0x88a0eb48df46d079888dcc54341d722730768863cbd431330780af48e91a4e9115c9552e4d15e90109380906b958bf43a88b2cd3a6889727449a2cb35889f2ccab29d7add2629ea322f52d4460ecd) (br 66 (br 162 (k 5 11 0xb6ab429ea75b60e8895a97b351d15add10737e7aa4871868a9568ad6e96b5ca3abd) (k 8 18 0x25b3153c9fa5a9db46b6c3468cf45e9fab921b494644a5ba49edaa48bd17ca71fa96db549142708ea5ea52dd3394f52d474bd0fb58cd15ae127b11265292689ed1d278ed5498a7a53d074f6da5ca928c893db4bcd243f52db69296ea926719a6ea224ca524d252d5ad25ca7b6b2869ec76abc51476697a56919b8a72878d12877916f4f1627097a445329499c2b5c24b6224ca524daaed44c53d2e549a3919b8a7287a3a51d274bc669ba9497a672224ca524d28e97a1f6b28e93c76aba514749d2faa8dda799a1296ead6b6d560ea4a339513e8ea1e375492e47213add2e75e58d394750fb685890f0727e83b1c9fc9d0f5383aa84d9384d121a8ca92b12e4a927e14094a2249d6ca75b4fb3d5249eae4205655c67aad3457a8c85e9a256c1cbf13f8396f270ad5eb7e1a16653af559385116e863cfcdf2870f49e3b75)) (br 58 (k 8 16 0x6fc352d162fd2e470a3a58b744f682ad156418b92a55a37498a5ab96f9fabd116639522b5c220e67282df126ad5e8cd4ca5237d0f49e3b551194c69a7ea5a5252d9e90737d4f49e1a3f4ad3347e95a6faf4994a6abc51a26c9722c5ba24caf56871172df3f4548f25cab57a51d591329497a670ad5ea524c93493a7b1daaed42c4d12e5ba468a7568ad15a9dcb51d1baaaa3adf1a2fd5e99ba511b4e4df86972163756e92d285fa1c45caaadf3f57a66e548689d1c4a16e896a1b4129d5a66e14475396895a969b241d2f46cad37d7a2b59a3849d2dc995ca336523a262df535434bc25927075e99b45) (k 7 17 0xc7589a270bf44ec344e8ba5ca3a68a5217e87a2d62dd1c231d628e932ad04e98f07338dd434b96f879126b92a55a2830d4c8d95a5298eaf44c95acd4641064fa1edf5353950d2f1069c93f072657a2f4b18e863ae579525391e44f4614e4995e9630d2925ccb49ea031d56837c972fc8f505165b966b12e413e49a2c7f6faf4505162f58ead6e84cc1d39444ad6691d15add3346b45))))))
(br 104
(k 7 13 0x55c3c99a465294565ec7052b1e468ea374753c11c8745b1e3b88ea2aad3058f3719aa71826e94a56860a9cad668ad6293946cbd3663a8ac3c14cfe3791eab93d4c65e2b51b55d390fd264adbfa36abb343fa1d4e4e52f87c9c969ba8c92750d374652943a2a21cc71bb194a456aaa4a4bdb8a6b1551e5e17c969bd5f26a26a6f5cd5f429fa4c95a9f13e8706f57d4e4fb1d9b07)
(br 134
(br 131 (k 7 13 0x4d51b26a98d1d270bd304ada49528c8bd9c91b49d4343cf493a86a389ad267a6b292a08979ca7a28ea1abca1a3c4e4d9236b24e6833f969474fd3953e6a888a7d544394f3911e5b94ead939434fd354e632b10bd96a6a988e14d6328895f53d3f2b64ecd) (br 111 (k 7 15 0x286929caf48f31452d6e52e4eb78b7a789ec9ebe65d3da389ec75114b519b3854c9cc751d3dac9ac0abb3a9e3f1175f1be4e2ceafa7f27466ee099284ad5595e67116b391e8e2b92e5b880a3b672c68ecfceebf25a8da462ff4b18b3d2fe8e25a98d1ece26b835ec2788f638c63bd2c446ce9cdcc5ea9a8ed7cbd8c663d1e4e87) (k 8 20 0x15f2bc33a469f13951e369691e4b55a4b5fa25aa4ce5354c51948d8f3f13d2624ee3a96afd239fadd4f15a9e88f58837a3c7f43844d1d1d0fd2dcbd2951156a7257eaa53e8e5543fab42e53d1151c9b4922219dfa19d5a1f9674fd4f51e3647a0c8891e7e96e295112de3add1597e93256859c6d6e9cc057e2c48708507e998d8ce478b35bafd2e09f4f4fc4e92ebf1658da72c7a5a88b26cd2be8723d4e1fcb7101588ad43a7a8f28e9ccfd8f27)))
(br 99 (br 159 (k 6 12 0x4744e65217a9cb3b3d4de3a296326b2528ca472f1726e8dd8e8dd3051d5291d569274a52f5e9e4919fa5296a9aa12948ad4f63a8cac44f5fa244b327e0e2855acd) (k 8 19 0x992e5090cd156ca429074dc6e96319529194756a8122237d698eaf488a32a9276918af5ddbf5bd5f1be6e5fd5b15b37979374b53d4bd11a393b4dc6eab69bcbe0f5d05ecc64e25b2397a0e4be6e232adcbd0115a5bcdd07aee8c263019394791a3251d198e92f9b931554a548d194449ba8f1d15a4fa3b15aee646fa228ca0e4053193a4697a6e334b12228ccbebb8f2aebba46b78b13366e2b49f4e65e4b68e1accd8389ea632751d070b5c054791cbc97cdecf852762de6ea3a0e2ff2737d1941d37b3dec17b014464e216468e92f9ba324a5554748ed1497a328ead497ab29ea3315aedc44444fca5196e8b92f43c97a5c98258a94a394d2f54193ab65a27aa3a029cc9c4393e405711de5f297e93d8ad2451d633aa722e44ca52b514a599326094edd2f602096d9e46a5cbd0751d3e4de3b35)) (br 94 (br 159 (k 6 12 0x24e53983294d494c748eac62b4c1878df43e8e2fd4e29e4f3121e57aae53d0c8788ec6cad5fcdc0d693205359492958a5ab399a97a4f07) (br 174 (k 6 11 0x4c5354552d4a4568fd2b57f2f27ca72626ea024e5014755a88c3c8e95751d672a67a27a3bd9e62df08dca67a15b1515257ca4afa7e5e4459b07) (br 179 (k 6 14 0x4be6aa3a9e2953593a228eafc46ca79aa228ec3c2233587a7c12f4ee6b1b1dd274b662889fa21f354b4773f6864f63adf1be9793f07) (k 8 17 0xafc9c774dcaf41c5f94e2fd5f53d0f55e4e83acc98a02838a725f07a4b969f12741dfa4be5a8aa964051158880cbd2743cdf41ca727e6bb726e83a964dd072c53d4594e49d07599074feb49394e2fe6e284b34c60e2032729c60cdd079ae8c4dd168795e8394755d3737d073b94e1115faaf272bd0f41d6629d074f94741d1d13e6f9828394edd21e539664fa0eb91fa60a0f0120ec59ae649b90749cdf978a75893729d7e66e3c5998a358df43d0727e5e27e9651d3129d274dd7e1be57a2d8f2cd624a4939be83cc54913e53a6e83ae44fa0edd18283c0483b166b85088cd61e17ea7d250f55e4e49d871479acf5be4f4cd83dec9490729dba5c8c141e02628a7182a125a88893cf54b8aab47eae46f9fac52da56c069371)))) (k 8 20 0x1294743f4df8ea533127b0f23a97a5a52d554f52425e94adc9929d5737d0f6ea3a66c64968cd19baf2e38757c66aae524f6370716ea38ad13294ade6e5794e4dc66a9e4e2b55551e0e29e1e43d2910f3c8b55fa94e14446e9392b50f62ac69212929caf42cdc8ec3c9ec9d07465555248e99ab51078ca1ec5456e24645fcdca749d0f41c93a0e7ea1298a3287a2349b384793e57cfca713288c3ca4c1ebab31013066e4054f4e64e13294c6c8a99b113061e838444934eb7441cbf5cbf4992bc850bf6ea2aa547443e7a23c992e65e5fad437dba2fd115ca2a4bd6a52b644c60e979113754f87a7acd4fcd45a8b11be8396eb59a858cd4b34e8a4abafd5295a03ad545cc3d479ab7d073f4ad6291141d0f4d62a41cb727aa1a82989315c65291bf50f2b42452751dbe83a1e56b167ea9)))))))
(br 112
(br 135 (k 6 12 0x5ea8c44a12ad3042f54e4b97e4bcadaab342f59a5f856c0d172fd831d11d4a557252c1444cd5388b936c14851e4f8aeaa6a944488af445aba53c857edd22f15) (br 95 (k 8 16 0x8590a5a8ebf49da124265b1123a96b042925ec84b5a832d4a51d7e896c75476081ed4e4ca832144c484ce27caf29ed74756a373f2268dd3c7e9471fa37d3c9cd0499908dd548fd14745d3d412d57a50c1be7b4f265418688dd9c18ed7479f817427d1747b594a174a55abf44ca131163c7cac94e4ca825a94a4c53d47c8fa5add28e8eb1dfa1d483475822d49928a7ed3d419c9314363617f46e8e94a734f21abca9ea788c9c548a38ee93a2c7d1fab54fd7a57499143a3d3ca0a9f4928f31465279084893e8b042a7cbd295fa60ad460d044a94a5aa32445ba8aa658f2f0fd304609fb49598b329c7b9f95d4fc52d04b529d7a272cdafed0b1e52a8e4c63afd244b3ae2a39232f3058f37) (br 99 (br 142 (k 5 9 0x4363ea38dd2f6c2a6848e32b5585319cb048fa4f111795a489aaa62fd) (br 72 (k 5 9 0x314b54549e92786a5222e2b074e54715e49d4e84c448aa1a99) (k 8 17 0x92484ba4350b070a583d0c90a62990b54992147d2db5afa2d6b2fd14f11424578713045355dfa306863f4af14e5f1bd3f338435319f95ea1a9cb545d0a242fd4c92d49d1f42622504992d45aabe5f470b92f49fa06a4ad44c8fa98d75417e94a968b126519444756684a8eac127b076285c97a2bd6a28531aea82fd2952d2223ab34c5178b296a4f5313abf52d25acd182c51e85092a439322856d584855897a29cb55cbf4a54b43ab34529424b51ec5259294851116a4a8f63e90e4c83ecf5615897aa0bf49fa3e97b352d04dcf54560a0ec533ce45a96257d5514b8d5c57314f4b2b25287ca49264295e6f25e0ea3915435329689eb348f4b6722433f4ed154b52957d5711337ab22d4a94094b2f06790aae97a5b4708e4b93269c7dfa264a3a52a7426229f))) (k 8 18 0x994751b2e4d312f1bc7f519571dd3634cc147c6f5992f18b41558ab19a869b28aaccb522ab916655b152e2d4b3364d347c1c1565e9195ac1c0deb58c3072d4ad4aab6b3668bd16b076e89fa3ecd3665e43495146cd3762e5c941424599324c6371722f2f69a7c334fd5995a8a9ba4c56a5c90d44515335315e982111bf94f4fe8e9ca3ac129e1670d2f6be41e7ecd0b32f8de90a7e47b4e4e25aa3a3ac1206cd34e6e12a52a0ec13355723b398ba9c21d5a0b333a868dd1c86d5d826c9096985eb044c5830d454d908adcd8725cab45915434de5ab160e4547e9525ec7d039b841d163b9024aa7e819214fcde5ab149925a5e952c134e5eaf))))
(br 94
(br 99
(br 139
(k 7 17 0x34d074a54947d37096ce529436feada4ec7845b4d379f97f5ad578f84c4b77311dbe34d9b4fc4c4a90e4994e34d3eb129227e522925ca4e9bcb67237539206629a8ad27d318acbc4bc50b7cad4753923b362d91f1263fa3ea9c1da7210b629c9f83a5ecd)
(br 90
(k 7 13 0x2473d23f0d4d4fd4c51522a3908d2568e44d156253e48a3a691234d60247d4144e1a2dcdf4363a1accd2fe633909e8f94e5793e287014c5fa4051d6081dd2640a847b29cbf6f84f922a125e9f93e955bca42e849abcdf27d2a27d9a254af5887b27d7e991364f83e488992dcaa26cbf2dc863f5354351fb1aa2a9)
(br 111
(k 8 17 0xc5254294f229d525c90d4f4b94c6720a9498e63e8fea12c4b9254949628baa9d410f39099a5a461328b5fd1d4222224d4312e474759d07538a3a856e67172315424a96e548a4a72a12a499868a9264a56ea2a9106d4fc674c95242922468a38a9bea1cd61ac5348ce648c5f19c48ebe9791c4c8fc2da4648e7247d5f48d328708e574588711c4388e735b82c4968b53ab486a3e89a6225424c7b3c902a7226a52dcb1bc91f44d0d4c712349134353d4c67229d314f4b1b4a531d1294c5474bebecdae6524712e45c8fe4392221d2a6b14e4aa4e9625ea3cf549087abade97c4ca3cc6469f)
(br 83 (k 7 16 0x48c7b0e242a22a18a1a7321475113dafc33a86af15556d4936b3144dfa5acbf48c999c92344d8215d7748c3fa1cfc5fcc150e7f671fa56982a189cabb11525434c43da8723a3d7c48d3e57a269a9134d5299fd5c4a53945932ab8ad3f4f6608af13d27372be278fe21a93578498974b4fc1c41e7e2787b3f8889ed7f27) (br 160 (k 8 15 0x1829b1e4bf0f2ad15ab92226083a8ca529e539568ad15b431ed075ca2c348f25c89cab450ca556a0eb9459821b17e5c8aea2d5a549822913e498b9458dc5c97e2e55a5491414a8b1655a2b5075c96e589265494c26286c548fa955a22aad2c90117e612c493328154a5614c2baa2a80ab4e23b9314343f93e8fa1a87484cd4d9155ca6480a7262449e2a809629922ab918b395685c975394344d4a5a58a563ebe9f839827d) (br 76 (br 174 (k 6 12 0xa54541ce3a4f9222231d4e4b2328fb551792c545595558e91341e2aad22a9acc44fa8e48b7425281c752a6e9214a5312fe6b01) (br 195 (k 5 8 0x11153545334a3a6f1d09fb3a431543494a42889432dd118e92f41e2a4c61b79) (br 202 (k 5 9 0x4d51d23a9aa1ab121b6526289d4486a3b0145448e1a80a424e480bf63a41d2f8894598a2b79) (br 209 (k 5 10 0x4fc7b41d2f23a9325f232044352a3cadd111319f9374465e4de0e4fe3f6b) (k 8 15 0x1cc9f2469ba6c7b07312c5ba597e6995cb12fe97a0e21d6e3d91148d622e47d1dd26371214a5317ea8a405318e9116e93141e2a41e1a8b05f438ee3d881444fe4bd474457e14a8aa84952e5260e73f17d6e5313741cfe5b94b48d3e57897a0e9fb4c8fc8caba3e9ca7f371784a91d245267f126670a11e4d33fa1c3f87e3390e39adca613e9b9cc7b1728b2f89ac7c9799a98abf3f131a583f0726aa9a729fcdd3627e33a8e632bc388fa42a7c33a5e0185f2bc362147e444964fa2cafa7e97a6e7b5fdacba90d4a6ca4a8932dd11aa9295289f4762a3f49ba7e88c74dd24698c345c95288cd497c56d7cd11f4371a5891d8093194a2a4347d374b9254436e28ea534523aa2a52a513f15bcefc9487d2e50a474b14a45ca168a44565405294a92952a2a4c53525298cfc89cbc98a529ac7ca5abe69c1ed7b1))))) (k 7 15 0x9f1ec592a4c122a80a62bea72ad12a25267405425794a4f9374d9015c89fa8e9b9e52f53491a6e97acab98738fce49ea0298a42a6a2ab95683f87ea12bcb1272a4892ad608a1555432c690c7d530a15f9a7478888fae5292869fd7d9b5cc1765e2fa26a9b4d378380e481144912c55a388f64d60e2b62260ce47e8f66095388ca6ba8b)))))))
(br 91
(br 98 (k 6 9 0x5fa448d274a3891c54fd0d9a3c352224c733644894aaf28e7224d5adf1461f89d2453797a7e11c5b28dbf17) (k 8 18 0x4890a4ea5e7f262b7b46b3a869796713a1c165224390a28424c342f4a9ec4c9ac9ca8e8e922a32925c93227d1d398a7264a10e60f88e9f2b4f20bf3aa9d012651d37c9f51871204409a44fa65495a8994fd1748453a0e8b97e9f0a3538ad4cc0552dd2023a8991e5298e939254899434ac75bec1046ab49f4c62a8ea6a809ba0764f9671522a714d46523a4fb748ec0483c353227c4b65e8e93190a26ad1dd0d24251a1ab38b8913742ac93b3a2ea98939f93ead0a3869ba7713e9c922b96f8af4bc9f2fd6ad91ba8a8ea9a94a2a6c7a6abdace1d8ef3744d4f4fc44d7f6de7e4d4761ba9aa8b3fa78ad2460e7f15aaf0919fcbc9f4c8244fe1787e4e49f4f2cf6f2269f0a12e62644d214acfc5553796a522aaad9893127e2a9acbe2ed3))
(br 111
(br 95 (br 163 (k 8 16 0x2ee8b14f46d5b458fc6b28c1a4d91573915a508fc991ec4e93263458d62744893aab0fc7b4195e670b95588eaacc6358ab1e4a12d4a53d87b5191c26a6e9d4b1205164c89ca92408d28b27556274a510d205169f89e4b4198b53c5cd16bdb169fcf413a7f313da9c2449529cf63195e16b0be3eddab73f0ec6309f7b41883358a993d46572d2274d658d06604909e4fd04b11c43b5adea1ae64f6c7672e6cb969a1edd1615267e3e9dd9cc60ec9127446d5a4f61e265228b18c3590631abef64d543475270fb311ec5258b5798ea687) (k 8 16 0x13b296b9adeb5ac6a19171f43cd19172f0f6272631ec8b9f87b97a1e2871f1393b9172f43d0e21e870961f90e830c6439fcab28c6e5ed5316397a7e879dcae14397a1e8b54c2bd0f1fc9d318f67733ddc22d563592f4187e2589dc7d5f4bd5325e8fa2c9a9ac87a3a632f62ea1a834388310e8b10e508fca310e8e98cef6712950d1b295314d6aa9c8a55687b12a5722694dde7e2ef3fb390e15ab5a3a88a2ca31eebe0af4f10f434f61ea717b2d5bfb3a96a79779f8aadf5b351496c44969534fe72a52dab0a7259eab35868529027520c912b6262535543c43b7f359890d21e8ecd67b27)) (br 98 (k 7 16 0x8e87c5c20d5f43e2ebd88fc3c4745a1c43d4c438e633033687d9d1343c5d06af8fc43a5a4587e4f04f419ec45851e2e8322f0f52cbebd84e21c7ba989e5726a529dc11c6b3186312b393b8471dd074588b1dd4604731d1c77147bdb468741abca58792761e16c6721ca5c1d5e93) (br 96 (k 7 13 0x10d3743c94a7d14aa10f22ca72ad2c45248ed0c2b50ad1a0f3d438c4a0e87a58752b51d898ad5888ea1e7b22d2aa705f869ba3e8a55095a5881e67a6e9f5672849ea262b52b0d27a89cc54e930ce19c8b5389641c4699ca721c43a5506344ea1434c6724cd1c45906a78e84992a2cce49ea63492a55aaf) (br 108 (k 8 14 0xd6631228e9dc43aee3ba0e8b067bb89519e8e1f97b1dd0e832b6a79163b852ab4911478b91683c38a7a0f5e0feab95c7724ea3a1f361dd532b42950656a1c4ba5856a1cafafa8c2b69621c8d88b96a2b0757a4c8a96a51c86a4ca556843b7490a2e5196768d1743c3451ac29ccc5064441c68a349554e6da48c3443947434a9111233150caf5caac4d68e8da3a9ca7e4b53fa5a462734721c779083b90eb59276710f2e9269ac5c20cad2e47d64d4d586cea7a5f4798898a5227f6b67e4283129519624ad7ca0a229ca7698d2e0e9f) (br 110 (br 81 (k 6 11 0x9f20e15b2751ea259c409df0e264a9ba90c4d5315c89f20e522630f57cab549328b093c3d9b57c834590fa985721d074f8814c46b3b9e4909355c89fa489f476532d) (k 8 20 0xb3aae3ba1c43a0c4f4b11d8ee7b14e3fae61fe460ef3d878792a483a2e7f418831dc871a49920e439fc670a541aa42b8ee33ad48643c438434294e5a9233fa0c96246a91b4671e51122291a44919fcd61063b90f33d9c19ece17a9ecbd1c96a2a9da6a94c1cc60ee538995a8fe8348c48e7b0f39a7c53d47afb36b993f51d174189ed1cb121d1787a462863ea0e98ae4a1205895e5494a49ea52a927ab39e4a4ad234a5254a1c239424d5450fe8683ac43ca554e8b252488671dd074a44c5294f41d2350aa73c885294a12b44295aa7549329312212ab1a7e912c8852442450252da4d227d1d948458fe428672114a50974568be48ac57210e8324552ab)) (k 8 16 0x106a9a1c5712a7b14a9a89d9189acf61e2e47f254c612a632187f24291a1e7b2593548cd608789c8c55e7b0f398731324aa14792924ca74bc9fd069f0ae43a261072121e0e0f33d10a9ac85132554e8b07d29506918b55393293139474c648d4741d3e2586b10c4b4386b2d94e41ca721d2625e4716d160fb3d5243b94f1310e83cc41ead234c3506af22e21c3e204a551d876bd35239531dc3b90e9fa5864e63352871526b3d878b5254a52923c8b2296525c904be96a8a9024a94b7941a8c2d67a26b496249227a1cce6f2b48539d440a55154d49ad24f226b395a4b2294879224f907491e4d20f25192a4191b350e45d48ca55c95b5b49ea3a7120ca129e52ab))))))
(br 83
(k 8 15 0x9e55d3c83a9e7f0f23f8f6339329f0fdbfa36262aea3747294a5cd60f3f13583cdc1fcf6938ce4293249d4688afc284711e4b98d93288c3c9a90d8d90f5189f2960f1711a254fe2fd0a339278889f20c678385f962b920488a0e7956842c3d072369917e90a02ad54822da31dcb38d947a193d4a6230f26a88c9d07518429471b41d6add12712c7b4de9e0cda3aef7f46c51d9b079f89ca3acd1ec874dcfe3762e09998a227d254a140498a3a4f65288b761e57b041fd8f27d3f98a922b4a389866a968992b3f04aaad4b9f9394a6be5f14a4fe6a7f0a521d134196649a964d5569f83852b1e9a9fd4f4fc45626a5c1e6e52d2125513579a148c9aa8e9194a55d3c9c93256a0e8dcfc7f9384754655983430aba8f35518f63c92a6693e2e5494a67a8ec6c9eaaa9ace61ed1)
(br 95
(br 90 (k 5 8 0x24e9bce48dca449e1a9928e435464290d1c53140532d905195c3f2147b8da86dd) (br 76 (k 7 13 0x2d698ce415c87a38ba52bf511203351359ba631510d4fe360614066b314a5159794721e8647d1343622dd29eae865375452558f258ba8a8a390e9bdad5d5066a40913127bcc3622d92aa0aa712866227f6b5054f49e1a1dd72cd) (k 8 15 0x1a462a1e6e84fb646933d1c61e5eafaa630e57c7e8e87a1c19d1b2b4963d8ad54d0f3714a47c45d1c9ccdd275189f28e87a2c812955a51d0f49e220ba52b14cd7e8ad26ea31b96710e9bdac43636979fb47444a522845d1ca1a227ed9c569fa9ccdca7411b29ca52147374a43f4d3438eea928e9490249252dd33423b475691388b65175d2922c9b23c83651145c851b13d515394d4fd4c5171f2828d8c6c395f2fa389f2b91b18c7b15e6e2747ea5e8d90294b429aa22d5a1e8b93d3c528674f85094a2b8cf4721ca390e549ed27888349023d99c4891c37122529025092a7709392d16418fc3b98aab0ce1b8ee9f5186728e93a6e51d3c53e23792950a49c671524f92242a1a8ab6496a2a52b155a7d)))
(br 87 (br 105 (k 7 11 0x2a44e546ab95a6fda38db444de3688d04a3d3c90a6a8ea646c95226ba74e49e90f0d596820fd471f69e454a321c4a91f4990f2123f4b25a98a528ac4da22c535455330720e439320c66709c57c794715c9921d3e41d7715d572667f2f) (br 98 (k 7 16 0x11aa32b487897bf440e5ead50ca305c7e9463f12e6e47d2f46c8fa6efd15a3aa14ae46d2f15a4ac3d0e28c853b85b2ac51a460e8b0ce48907106872baab53d46122d9204491647910ea95690a7d09120d462631f4ddfa10f2f56896a1ad91a56929623a6e2dce5292ae0e2b61ed1) (k 8 17 0x2e53146ca4a625ccbc86a3a2424fc565ead21b11292989722d61a20298d74a4d065b0743c89855a9691a7cb38faa648c55cbc9e8ab8fd5cee28c472ac81899c391fabcbd0e4344aa271d4d49922691bf51b08e91956a59332fa38fd46c48d4b15caba3aaf2f9f89fc753d55d353f51b346b8a6a18ca315c8b3b92d3f53550d311df1e81cbe6e21495252a528e94a72486033514b9ad545289cc85299ad34419661327d2e4b34c5265c555be842a45312b50252a6b1523630e4716cab20e424c626fd13996a628fa3690c360e1294e66aa31c4992b44f6724dd5a8dc7456c561ed12527ea6aa1a6219c752b44ca531d8f9133f51b4360e4a53127a94c761ec1))) (br 135 (k 5 12 0x4f65e4051747d15aba9aa326a8ec6cad27a509331123a8ab642629ecbd468fa22dd) (br 131 (k 8 15 0x274ee45a2f2f117af899a5c7c2b6bea59fc888afa77172868b8f877286d1b368b45e5e1f4a12b4feab26ecda964bd1f1fd56931168b9569b14645c45d67b1a969397956404912acfed315a809112944aa45011b260ab6fe2b535406de122a39c5492563eb304cd2c472d5b2254b9668336c6cfa369693cd79fd5716a3390d528d9498cd88e1c295356899a22dbb9b0a54d5a24c96b4b0d1334cfb748e374cd0f8a544497a52dd3370a5ad7d461e5492e4a90952d4a3275a3351019ab743367edb868ce479524ceab9014b5bb4719aa093a30c45569f) (k 8 14 0x336ba7d5ad4f19a919a69930e3390e8b1a226ad12d55659825513a3a92abb454f22da6fd16612ad11f49969c6c344852d6ae9f95728d1b2b8a3b44d912acd338a499d3f14169d5cee3650f3921a28a2c61ad32ad35146b0a9ea4a4228e62d9336721a7394d53212d505394c4a541abea3162b3a62d333637170dd4d662558dd2e4a3aaf4b10e8bd7c951ba8ba0caba8e51f1e55e6a9189ab44b57ea228baac375492545f3396353eae8bb4e3f2f)))))))))
(br 91
(br 98 (k 8 16 0x2d42eaeaa68b5429fac7213030dd177121ba9e926ea7ea548ba8246ab22369a4242d21d175356212ec740c7714252a044266aac962953a8a0a5a8d25a86ac45ccd5092cd1ca6a6a40cc72cd6227b6d0e250d65314084d8f64992ec740c529dc40d4a98a044355d9a9022bcc158a52953a84a87536966b159541075638ee22e6d4d4d32914196a8a7ea947a0af63ca5410eea518e4aa06b12cc96254969fa9aa9a2eca424cb925d8e818df4a5172d52a59ac4aca04b3391fa9c90d2269fac74d46823e2ebecb54111796d34fd16a4b62f0d5884fcb38ba832d3f46fc354a18e8190259cf54d13459a3427e479be2e84cb46fbf652911b20823ca7244a62813668209796a1b1742463b7d62424df2bd4aad) (br 108 (k 7 16 0x8b93e54b752d2951513e54ab4475398bc3423a4f8ea996e90a309be9694f5ad5d13228d3a50b7e1a8a8283274fd66819524fa64df5684092e3d9470d27d035aafc9b09fa2e37966b5a6283a7dba56a06b9) (br 105 (k 7 18 0x9522213f1729d0996ab456a953509f4c8de53bf429e4e63859cec56a3b3f2a61a9469f53e2f0d083cfc4051ea395a33d3c7f4dc88afc9f539074bcc7254a53785095ac726eb3202a927d32254772ae97a7c6751c96a2a98ab44869b1d8b88dc5e12dd1ba598b353ca77e89558d352ce2ab912a4e884acc4ca12a9132c78094a31d27263178ea1a43672c1) (br 95 (k 6 10 0x1412a4a72229aa64b52522ac5b1ad0a2434d46e7696cfc9a93554a432f0ad4b56654cdc1573550ca14a84fcee42b74912b552294a94748eb04b52b61adf) (k 8 17 0x12a2563a9ca030d2a4a09be27a80912df505fa23446c5d41868711fa9ea3b014347ea7a86937405138e932a111d4a626252fd2365e8921a8e897809494490d26e49c7542b123a4991d23a48a0469236522891d8b8df23c6f27d32955a9371bf2d1be84cf4fd27e4cc348e932b5568a10952863ab54b449d178ea030d052ad6028ea82fd6088d44456c553529a568932cd314ca76fd5cb1c4363a4752a26e8bc7566476c65484caa50d26e3f91eb38084ac5cea2647b2cc4992e3d9110f6a5504b92d499aa9d423488a84a9254a56fa8223c951cc850d6a1378b9254a54461208125c9321652a126c955a9329f1413f54a2cd3288ab425cb594a9a9aaba4a61210ea52d4ada08a1127132552f4cc045aa2e9d8ee4984494adf534c19694345d4d4554288c758edd)))))
(br 82
(k 8 20 0xa1a3e5b2bb592731d4445251d2493784d355a5a88f504a749c48a724fc1d011124fa3ead8683e89f4494e59847a05424ac0493a030d28288ab2ad7eb1c1ec9f2558e31dfa9aae4dd0a74341546b4792b011d44794ead63936519a6c110e4792e4d9a6518f623c9b31883b1c9b34ca3aa8b32bcc737d22244932cca3146af122a495edf2583d966c704d639468f11e8194697141534fd63b7d5a2bd0687b14d90b334d3e1bc9f43d4e29d2e2d444a5e851ed112b58ecd182569fa97860d0488a6b091113da9cb5638569f46f4258a10e4ba3cad6e84b8f6c72a5bebf0a32b58a5a982304dd34cb30dec51666995a6098a8f83823e0e879fa56b14b92d52e55c59c1c4f23d1716a8ac3d4e1467ea0e87b14d336428d2f68ad55e2e42b61a97b05be14f0327f0d2cc66ab4a92e4c129e84b14304ad8697254b7d7eab)
(br 79
(br 88 (k 8 20 0x4056d47d132153d27ea710a3aa8420f4561d2f88899425171ac8b50a06ba97325c7329d1742ab429c977e95a951358391f7ea5eb51137e95a4d622485354ec94a6b110852ccc727256c35114d54f2d838c7979456453508751a0c97c4e3e4449928cad47d0187850c1d4d28d2f46c8fa26b6ab62ecd0228eb45133556694f41d3d1ee6a4e92a51535255fab909522494c04b97ea3a4755adf222568b529ca3839079792f878ad2ce2edd08dc7d194bd0743d9ad9043bf49923cad8f8699f91113248a1d039788fab48fa14952d4285fb3f116405fa42a6a5752a5acbd8e8d88699d1921a8725db2bf09713284acc8dafc478f90e0ce43afe5e53866ab466c6d2f3762e578854449eaaa89a5e8fbf48fa2e88c358ed3) (k 7 14 0x1110ea4aa2a56847a0f2f0a33b95e6ca046ca35291fb1d5a8b559b443390a2e5575854656a22254d12e488ab494a264d63eb583911538ad21c5ac1e5e2b5118789493259c1cb90995ccbca32b62ecd0ae3f43e8be4ab34a119aad338a3a649d09d6ed04a12a5093b97244539272776c90e4fd4ebf1668b94e9795ed3))
(br 76
(k 8 20 0x1561aae93a5687b1528e9f440e4e5f10a54a44a76eafcaf3445fae437d3a69a8a14ebf44ca36e9fac12d43b92a8b84aa1a1b8af672424fe1a2bd1c8197f4be9ea0c9c4452aa75fa0e5a8b94bb3426a952b5fa4e96a5488091150c75404a941d2a49d0746c344352a49e226fc748883d94f1d4e52a24f575cd032be0247d3548d274061afd053c368a2231daa843a7681c752a11122d147522281a55faad638256024695ac75c8808809529523a8d8690d7eb1d82222a737c3a92a254fd2b52f8189588afc40d7e51ad4b96e815e37c7d072cd2a5c8bf80bf422c835fa2e8392e53ab45fb75a60a7c9d3f86a6abf6c8ab40c3d8ad2851643926c743c63a0687a9d9ab1)
(br 73
(k 8 15 0x629ba5a88f1bd116088f698fe5c83795ac51fd2f0703a90246b151f0f0812348343d8a5497220e87b15828883eb1509699b2af1a666a1ea725e4a946344a91a254a1a56a1c56cbc79609b2df0ab14655a5d0f0a92d61e51a3c5aa825489143c8545a12af15e4db7d8a1374362e83a9cdf21e6fb15ba5c90129a50a031d12719d124a91a83a230d0ce5c9454d4539be85252b50a243a56022863afd25e6f8c11eca9ad29e99cb99c8df43522c563837a5c49c6f60a9caf095215fa469228e98ac7699b2237171179f966378b387a9c475fa48b1d9ab1)
(br 70
(k 7 14 0x1168191e255034355ec537462accb93644b95ed312ecd29c7e8b56f98237cfd8e93d434c51164762e6f8fa539e4314f2492244a9795053d62c2442a224b94eb9568df445032bcb548b1c15a48c7c1f95a80a5c7f23e0e1b260a228f87860a0ec534d5e3351743d4e152c10c16e95a96a1a7e92a5ab45beab)
(br 88
(br 99 (k 8 18 0xa94445395250843a2c43b7c80a3aa74a8539166fa54ea1a6a12bc7525c808ea8eb7c1f8ce284ea287011d51d94a9d0afd08f21c972e65a2731d4454d4284890a22ae290d651129a88c76aa14e479ec874a84b48d410975cd351111284a731da282294e852547556453c4541272acc767a574a107240896df1f54122281a9dfa0fa25942439d4439226522e852561aad12ea6942116df1ec8541cfd07b4a9424252f3912e458f7633a8df2141d52ac1a3812c6f9ca546fa1234d1657a8437d0945d425995f473384d41c8537d2245c8bc352d25a9ec24aeab26fa137d25a9ea1b4d0f65251e48d055ac506f0fd1e0de2851f1387e8f398554252e2144e5fa83a851f4588ea023aa3c9122c973d847916448f64b952fd37cc131ad47e88ba2c91568f62850e4448bab47b4b837922569fa50cfd4ecd) (br 102 (k 6 9 0x1464d967172429a96a19c40a8c7b46cad8ba5d0f0a127f2d4456615b0f53d1781896a073f4448897d16a7) (br 108 (k 5 10 0x8d9be25b2144503568ad37e3a46d3f49c4463f5d868df5aafc2fd035695eb9) (br 105 (k 6 14 0x97a2e8e93893a566a86952599094bafc2a521435275fa1c59857d63458ad8bc7c96a226f4bc1c3751d445825190a143077e95aa70ce42a1a54946af) (br 98 (br 89 (k 5 12 0x23c89214fd5592a54922bf0fd43a1e9712f170952e63e9f8de2b51f07) (k 7 20 0x7e359065590d4a5211f5a12d5355064e1570d4d4a911e8e4d4a99bafc21a54a6a8b505095fa1c1ecfd2b57e9745c19d2e4789756c1c5092e48887cd52a25d52df12e9b1fa6f91e1167524467838fd1f53d4b443e7aaeada96cd52a41cdf425521831f16b078686725c8f81abc26adf2bd0d45a0640d52a3)) (k 7 16 0x44a55357eafc53956b51017e982a945c4b44761f034454e2a4956f91b37c86a5ec11216f875245297ea5e56c7c21d528696656cec9fa5e4d52a4fd27869672d159524794a489458ca9a844a449d28e8ecd52a4d51d49e1a59c444050f4758213593c052147c917ea222554556c0d7edd12a5693a28aad6ea06b9))))))
(br 136 (k 6 11 0xc1206aa95a435822fd662fcb35ca0edd1be54a2a5c85c92e8b4355a59b6457b4c25e44e4eb3d3d415f85c95b4f838a5a9ebca730d4d48cc3c59c1d4ecd) (br 142 (k 6 9 0x2fcd30a73757ead14e5f95ec118361146a388f2bc978fd0cfd23e5195e22e871e5826c8c12557edf) (br 148 (k 7 15 0x9143c304d16692a5aa2a7e88bce58b592aa556728792280df48b92a314d9819a240c952a4d1ac9d45f9be878c5336b24e501d090725c8aa5a7eabcdf2fefa5d10737eaa113555b4d19ca0237e1f3548c17e9ab14cd3f6723f52225ec5254a33351537e1e2fe0281) (br 154 (br 52 (k 6 12 0x6fa9e90a2e364b284d1c6299b3918a66c3d011a2305be43d0148515a78c58ba1217ec5435153f4cd274b51c8cd3142394ebf01a4675) (br 46 (k 5 13 0x20c6296a7e99b3918a66c3d0105aa8d5e5f92e12a389baa3b14cd404b9839fa6f98275) (br 40 (k 5 8 0x42462a0c4268e591b2669826fc3d394045f9a65c92f41d8a2a58275) (k 8 18 0xb5334b94243068a668c55ca137110da79beae945334b9b8a13b90fdaa8b5304b99ca0287d642d60e479be7e9834127280c8c6fa2e538551b36d1522c8ce7d33509a38304faacb14b5424cd3f672364bf13160b14cd87a028118a66972848609f45a98345334b9426e20c1b8a774f182df57490a72c6ac687a03954277217284d550143eb25745a98266ce50919b0f405021520e429822d5be7ea122723ca8c67214df304fdb88d137d5d1be68abb714277212e4f34ca7454de9187ed552321b394050fac90737cfd30523a08d91b2594246299a8318a5aa12669fb391bf0f405022d2122fcc541a72334a787a02214a941cdd274fd304cd2e4b53a8e425c9e6994e8a8c12e6b22e6822a4b52e47214f072fc8f37cfd3044e918cd5b50920c3058a5a9fa66ce46299b0f4050245)))) (k 5 7 0xfd434cd0b24188f2fd5a87b146fa1a6c98a66ad45f9a715)))))))))))))))))
  · exact (br 92
(br 99
(br 125 (k 8 17 0x9cab281285514dd2b3045d854a7c674e51d9d92951cb195c6453d2b1825fc9d378ec8427c675552b2ed1d16e5fd1e3260a4a9a8509031d9ca431f23a2b689256a4d349729690946dd13e95cfe52608bb0bd4a9625fd1e331b14aa6a3a95847f26732a4970f6b697a58ab53947458cae5260c2c2fd4b9ca429a9294d54947557183219b921a18b397ea5cd52114b6ea9b298d89cca5578589491b55d0f672bea6aef4b14a59ac46e96660c865711) (br 97 (k 7 16 0x5548e90656cfc50aaa8cd7c8d84e942dd2957656a728c93b21c5eabb4b8ec7c446969da3220d1d2b6372f14b9f84990ea1555679788dca4c148441a3a5dc65391baa69913863623b4da5c463f2b4042769697a7a47c58cb52b4e5252971d19e9fcbdc2274a9608a5a7b2b256b3cbe024bc97c763209b275ba59982870c1a5a9ea1a32a4a8ea2a6a9ca3b4d25ee12f6a5b3e230f) (k 8 18 0xa597695c74a5c449ca4e9ea5a5d54b95c3d2f4ec87a32908acb85194ed1d8d901859354fd2f4ad27525394a51d08d375c31b23697c86f225290a6a8ea771b4bc58a7a9a919979194e63b0f2529c97e9ea970ba1895c2d214652f23a469630f59894cfcc15753928f218fc941432f2fe3aa69592fd3b4bcb39515949da58f29797eb4ac31d4e4268724ecb48da5697a4e8fcf5c22964fa725e55b0b4bd2b15a2063b1f0814693e49a571b94894a4e8e94ab3c2d2b4bd0f809792ec565c297a76224dd94c6d1f40642b5)))
(br 94 (k 7 14 0x10e4d94ac30e6fb23687a9c9ca424cd193ecff47c80a330f1211467e91a3252c6d8623a8dc851962887b0d2565a7465a0254a442ce664e5322cd4e0de53a6c4dc9cb5a3a6b23afb42d9e29dc25f82a4ab29ccc94a3a85bed8aaf21e4cc4c942a73ee7e2569a1029926c9f0ca3693257a1c951e56649596a3) (br 89 (br 97 (k 5 8 0x4bc453f13f4cd2f1d12c4752e674042653a6096b0f) (k 8 20 0x97185270f2894a8db1d5549d2ec304811163a1025dca4a2a682ee3a8cc8460a1d3227c9d157330875d9224289eb052e4bd3a993ec999321ec862252962c509d88a168ca1e13a53c45225db74579117f8ab87a4624f2b4bd1f3fd0b10ea6c3c9592b70a9a94ccc90a57951778714643d7660de485a676b1fe878a32ece1536675d3783fe66a317697304a9308671125510e46abc4855e8521e7f95e970aa8795ebb10f8cb0532465111632312b4393255c3c51c2d4e19c5912388aec9f1495192e429771d42df6d5090c764e7da3e85a1e26cfb12a439279ec2d5e24640c9cfb47d0b43c93a16af4888d264b1385114853acf)) (br 84 (k 8 20 0x11b4fd2b4e48dc8495c650113f6a9ba6598b0f15f231aa6e98a485965f9844fd5525f2b13f25dc23890349304b193f95977212949797f118d9214acbb8ca0246d3f23699cac95a5d474e4ad242bb8f8974653f2edfe1c2792027094255a544469a4464638481235599aa1e1ec326aaea56b0a92969ba5f98a60935908a548cc12fc4ae365db0c90b16223553f1aa4e94ac12fc3cb15218c8d5304bf85bec08e7f1ccbb43c9761888a4285b84813eca16088d9fe8791c4688c46a844450efb6aa9c46cc32fe525290f405c26e98ab5) (br 79 (k 7 15 0x7d8c24a4de4caa6a4a42254b10c236cd54948576488fb1f73f525211359992b7d932a4a42bb4b8a6a7e91ccc9957b549e9622ec9d2d56990858abe7ec50af27497465f68f93343c5aa5c42df699abe7e3eca71f6af9ab3c4d5764e8bb2764acb) (k 8 18 0x1272fb2548d1d1865ba4e60c7c678d533ccb378972ed867dc4451ca467896c3d2f445870112333e3a9c9065da020f440a4539404bbb38af28cbb406a62552704cd0d378e922aac6cff1ab1910265c067e30cc133c5196add1126091f67a549e30cdd33caf1224cb0465a8c1aa99385824b89d2bcfb4451f67a54b23546e99e6594eb5156af0c125c9d2be3a2bd063552232d7680a54c6314c10c16a8916e996a30af67982659aa95368619566794eb528c1ae3697a4e7f8d58f942953bc846e996538e1354a7609233055e13539a4eaf070a46c13f8e6ae90a23a9d4a52e2ad6a2148d11f88a1c5a9fc247434b63e3f9dd76c30993ed765b89fccc42a655ed52fed79212c4b22ecb5b3b2d2b2b))))))
(br 96
(br 144
(br 141
(br 93 (k 6 12 0x4453b232255322c4e1265524d57aaf08b2855e3b9bc4490e58942519224c98f1c4fe11db3932952f55f6f2b22f4994968e17aa99aa771f045c451d439c22468b25532bf) (br 84 (k 7 13 0x4f549246be9aa4c97aaca2221c752f66b5514e618fa4ca229e8aaa32a4cfcbd3a8c31e841af53b2584c9aa70cfc6ad64892cd1c2929bb8461af68e293a34fd4b47c408d26a93347ac93d888a71065392ac39a8c39db5c55d5d58d31978992f68f2b) (k 8 16 0x4097aa322c5ab1c5fd5c48d2f3425bd1c45a0cd7cad5e63d2b5fca3a572f2feae63c571dcbf4acfe4bd1f2fc2654e5b97f3f16e5f9ff26730872fd4e5b8578fe8f97f6930b791aea3a3b5925e539465fd2519ae93c95a628f92b51c9f97f1d316d22566b9e48931cc5bc9695e53227f65186b1dad112feb5cee9251c9935eb34b1866b8861224ad9d7b4fc28ccb4ae3c53812771c4bf39870d75795acc31c2b8bed251f661a4b8f162712fc9e11940a8cb52c4a11e82dca332f1e11891389cc32d4e61a4a4f09fb5d4e5096265986518f57b6f15e8f84d5469e9f6819f8d74748a5551d2c89ab5c538f71d1d83eecf6f28f8f1f73f47c9e475479593d444fb0f244a329531826502a3274b1132a7284ee2d57f32ca70b391e53d1d1d3a9719598f5fd3f419aeaf1429ac7d1651d1d4ad8e97)))
(br 127 (k 7 14 0x1935a6964b95f2b4d4a3a92aac9c2ad85a4a9f3317654a9693cdc22c98a64c3495764b896aed554ae663554624ae13564f1f2823aafaac895505322ed3f28d275e84eecaa8a8f415e458576a76ac641665e952e1314c35d84cb84c5489712f254b84bd445af151565e82cd5531263894c865d55612969fcdc65cc6b22644eb56cbb42c6acaa8a2c5192e939dcb3b494b2ed2b2bd475bd2f4fc4cc9e931d) (br 143 (k 6 15 0xa331d3b56467aa29aaaa244d751cf2dcb52cc9434d537b493d4d5696a5525a537254812a5994c933acc452d147ac8c7979ab19) (br 125 (k 8 17 0x13b5642fe48a05552ee92bcab230d334109bb16b3d06baa7aca96aa29885ed5e2f4955dcdc9baa3434acd0b06b2a766155558565bec9c93cbe92053555b5652d4794c4b6b0abe8bbb2a2ac6d24a48b55f6ca98e253227693a476f13b48edfab13749edf97314aae858d26e91a776525649d46d218f3748d2facc7435ecea7a3a15e9998f6f15e5193263c5448d2c6baa4bb9b8a59525dcde8631c63a66abae2af29eb39c2b89564f18e999bc99aae7f29663a668f9589bdbc9bd5d33918b7abc51d2c67a3aa5cce5f1106ba572f5ea46293554acbb20cb11329d96e5eb5c5db0cc5986bb9aecf256c7a0899cbd6317ad72eeb319) (br 149 (k 7 12 0x6baf4ab60cd55c4e105a6caa3d3e9252d43526ba53d4799c44a58c7c651e4655e595795a69e9fd04506d251d65c4963574b4d3caeaab41a4c74a0abb3b15e4053d4567e2026e9576194e2a5968b1966190e97a58abd3d7b2bd7723) (br 151 (k 6 14 0x1334545bd5e99daccf88b6188b5e69e5e55d98a874b2aa92a62a498e9a989524a3c44a4c7696111bcb52c4a2d49464564747631d3526b232f2a4d2cd648cf623b4b375355591950e7727) (br 153 (k 7 14 0x102bed04a4a6ea1b52a38591bd356bc44379766b837af46eb568e9dc649ac051d2d6b2a82ac8a78c996a58af2fd195d9222ed5732d3ba38a7a7e57af499374ac97a9db56024f6222d7552638958432caf67d663b23) (k 8 20 0x5eab24cd3e028a9315a4995663a48aeeab99f5dcc3a3d2c30ccf0ee9665dbc1868ba59fc31696ab8872c5192657e264a12cc8b3799f30cfebb16b72dbb6ad9f5ed7626b5745abc2f4b5b8a4a4c84cd1d49b2899525aa2f4796646f225259a854ac7555b54b29f35196a98cb298dea5d24255323ed0e221572eec6a9d24a4d55252473d4c62a2d2aad0561306a7adea3d2535293438e8bd264554d7a095db2d4cd5282506a7494c4a09ab4317f5b555a0a62a1997238cc9c9193248daa264bdac9594966a2b2b4ade57d3d43287278e94154c22d4b32eaa8ea029ec8e2a50451d1680c8ccb5ae333f2028ca3a4667e22b4f55c7f5ed7626a92c0450692b0c7451d7a4fccfa0c664f3b14f31eb38ef6f15f7b5da7e4d51d525191562f576658cf37677412a6bd996a5d3c6ba02b54964f37))))))))
(br 99
(br 140 (k 6 12 0x4ad2f1bc4ae9a5ea231b10f95af69dab6295114ee36c313b4ae3aaca372523a2928ea4a9faa75b5eccb87860d62bca8f2795d044ed474194a88a3a15fc1aeab10bd0f52ab6d9e56fb) (br 84 (k 5 8 0x4ad1f45487d3c8ac0497a568091b88a2a15b1109341cc63ec3222fb) (br 164 (k 8 20 0xc1a8f4126aa5a565e88915b4399eb8a049a9445d1a41a4875351eb3a6262a94a5a4ea3c74a58cbb7a4ebda08a311e4aa94af12a34ad5c30f0c32d4bd87c044bd31a58cbb78bcd2d4754d2b257412963d9be4f1114193a9a9eab6296adc3d7192a3a9fa6e9d9114ee57151271863ab8830c76c64f52d49e1ea3a5649d7f5c5632b5474aca64c4c52cd1624f414552b4b6f213ba0c750144493a03311418ec552bae870a553d2fd6a28681474a1af2a52f4e128f3192c2c5a89530cb527469225c214a5f92e5195b5d30e231b1274ed374c63a95a4a4752b8aa364ae22fb) (br 172 (k 6 11 0x1031d53487ac4bd21ea523a54e4a8aa769ba5e7dd048ea8297a6ea9c44858972a6579644ea261e47d06e121e88a2a52e5f01) (k 8 18 0x23a93a5a97a1e54e2b41137b3aa65066b312629aabaa09f7112ba5ac042f4e19894743c8dcc45297abed44f2116790679e5175d23695b0c98bee222972b2972f3ec4d57154e1f270b15c4bd87c9495c4515a09352951180de447662a8a8aa6a5a9ea6a43d1da09358890b8090f47485a1e8ecc48e89770d4487a5a43d3d929514c63b4114298af2c6acaa889a58c44574c388963013c880a9495114b116226af4404671cd162b5114390620d2e69148529146d2f4a0987352d48e935624e14766238473a890f4951da0895284b188a02791c870a22809146d1629ecd4bd0ad1f66a228a52cca13692a5e9e49221e96a4a1e63b41404959624dd2b3cc44b2135349625e9c33110b3ee3a929352f61f4128219d167dc4492a1e88c051369)))))
(br 94
(br 140 (k 8 15 0x153574cf065e45761e991548a99fa4e2ec3d2a52795891a839133eba51d3b30693cac93cff3eb121e8d8af2dcbb17639b0d1521ecf4a89543d152e8c335ccf3584a9cd5d454a93c8732aca92ecaea1e5d952c32668fa1ecf58947670a33b91b4596647d0fa991f43d1bc790f11fa39ff5dc292357cff43d1b47d3bbd86baeca94546bd76ce1fe8da3e731ae80d751516251aa67e4cd1b43cff47537a4d64938d733ebab391b3fd0f49e929588aa646796651bec4ff2695a2aae952c32c9874cc2dcff6b94667d752b0f235cfc67946998b728df659c68959cd2716653b5c4fd634cce6c3378399873f27ea949d5d1532b5891b4ae3f2f) (br 128 (k 6 14 0x69224995bca9978a7cd64e8aa4a4bc954968f0f0895666aa6a62494aad64892a62b232d252cb4dd52f93c745894621ca38ea6a4d64b0b) (br 160 (k 7 17 0x5d54b098d2d279aae2bdace9faa6151a5ace97cd6563634b49c37131a4af6a9ab76f16fa4ae29594b9ad0cb4944b786e52ea7599285b696a3a4f494fe3b0f2b249e9252656fb29695a7e564a5ab3699a9594ae6213ad0aeb691124ed663b232ce1e4999fb12ae8a5acf0f4ed3749e924bca224f49d892310f32ea7254ed2f5749d946fbacc542bc348f24ca8ede2d24cac467d2cce2be870b) (k 8 18 0x5a4a924ea9a6a455894c887a2495a1e7947cc4ae315bc90f46c666fac4a6a791466510f91a3e8ad54438f251a85522cea59470b21624b4b59e6a9fc3c52d679aa762df0f91c6c449323c9471db4cc40d72eebaa68899acc5478d9f646d47918a1a368f8cb98cd61ea291b43e4a4fd5d1633c96a9faa7318a83ca249fc563b592622623cc3d452630b494beae2a6c56f243d1547498ad4511941fe8eace87a6aa9cc4f2494ca28e4443e62a2df6b22573154d450accc586bccd525b4d44a6a36a794317197abeaca9a9ac6e6222491545f67f84ce6b0f4bc9560d759591b51d359384392a5185e66b4b566630f928a8da4a8a9ab51124c8eb551912d65e4392a51b863a079194b5a5aeab3cc616079c896b595c62b49))))
(br 89
(br 164 (k 8 16 0x155a0a672714f297414ce4e2e26bc9e5f114b4888c1d3d5fa5a5f2b4f44c9aa99a6a9d96b014942654f2d470c9431f4b4ef074193880d2e571d0aa9766bc9d33a0a9a8e86e9af274753d88a57152564897625ea0c9c1e69697a4f3b4ae3a4762a4f4a5a3a51cbd3388bec12535cada7abe47a5e969592b9f9011413863a21c6f25d5a6ba034b2033d23a56a02bf938bf5653d5791d2b50151c2c9e85a92a990999eb14a5b0e82132af95741536b22972b4f519297271532f1534c8f6a6ccc4caac95a3297a62c388821dae7517498a04af8ba88a9ac32ae6a21c9925ec33163b0f) (br 154 (k 6 12 0x186559ab7938487a3a9890f4951d809c3590615a48b4a8d753ab229e6280a4a70a248f93329cc388ac2ac9c206bb0ceb0f44602a9) (br 159 (k 7 14 0x4cc550b4748ea1f69564aaa8a2b72b554d743e824ad5535d0fa6ab2354c33163b190b143e335110fa086ec3cd7ac9aa8e90b4551d2dd4e92cc4ac9235e51943d276a9af010992a5598a857cacad859695463ae1) (br 174 (k 6 11 0x98c9d3d3eca0a7a98c8d2513349e231f15e51a4f0b2ab192bf012aa282894f501c4853c452540531bc93159caf55cafa9e8fd2d3db49114055218ab14be332b) (br 179 (k 6 11 0x266a5c452d25b4121eb1aaa6bc648fa173124685c04b89c23c8dd98aa243caf2eed2445414c6f21bb31548b10a96aa54a0a66dd8c93348d1d42e032b) (br 184 (k 6 10 0xbb43d010bb2d2c3c9e22a09598790b4c5232ed27808a0cf457cbc88a54b195a648aa1e4c44acae222c602a9) (br 189 (k 6 11 0x42d1923e87a168ca46a1a4f111634a9194097fccd0443cbf49e470113d8894ba0a02445523751f2be8fac6332b) (k 8 15 0x1191af591894c8b14be3225a80a24a09c288a64889c3592462e913195a6a6950a19e91153662bc8b14be32159a2a7aa6c444a9bb194c6a65351180aa4406f244ad28c89ea9a48c44e121e44c652a465313750f2b501549592a5194094b4bca091d5153d4b6d280a544ac648ca0657ad0f2b4a3222499203595a487987194a959409194c50154e8c4050f548b1a6280c44e18a887ac680a2cab42d3b938a0a2298a029912a70ac576222a08bbc1ac41ad895e622a8a833d2af2f95e648f94b2ad0b939019994162d5b2ad0b878fb42d275786bc9d0f47d6b56d0b519011b4a9255764644bcda4049925f194a95140901445538910254944a0a228c9535595e3c6a94d50d2788a6242dc244488a169dac52f52e5785))))))))
(br 84
(br 154 (k 7 14 0x1234bd4312a6ec7eb30f11699c6c95a468fa1613745ab2bcc6d0bae8cc946acc3d1fa786a962bcc6d2b48cff42d4e0f258c6d2b16f4f61f233fc41c7d8731186538c398a9e46e5a266e14f6567fa4e85d24ca8cb29d5db8956618d729d3330d55a492f27450cf4b1cc94b59ca730ed3110d732c1f475c4ac46925ea58795f4cd5d93830cea52c3e4650d374bd2b49e2301) (k 8 17 0x35481264187233fe1e85a36b11e42c4799892a0654c723891626ad544aa844a8f3c9143999e93d2aab1a6c44a68f29e93d2aa6ecbc790a587a168dac53b98b849daca2c69a29a99a6ea1aaab1888f214e4cd355d515114a91b43e5f191622230f618b16ec044be329e897a1e7fc66b24f5151325398719a685f8bfc8a7a751b443ab4bba54cb15a4394b4ab0c49cff43d2b4f52fa7a66199f627b16224ad274b53d1112c9baa5a5a9ec6d0b4c5aa267114ed2f4ac26533556229dc9d2d0caff24e8da5a95c2c95a4e98a5b0f70d248fa7a8a8dd3145f915cab8470a94b8eb45f9637d15a8da1f5915587a3ed59891b4f515a4847e8e28a0d5543cd72046ba1ea514e315320fab161865d1d2b43cd752d34539ae5b8a551b563253458b2cd7596033f))
(br 149 (br 64 (k 6 10 0x2829d9c295095a09c298a64691e43c8ad2aca74f50e35853c6d0f9782b622d723c88bed43099a5a7ae14ad24588d52bca732d2b19) (br 59 (k 6 10 0x3c9328c971baac444a92358f34b0f24ccf4539ae55cbc88a7670a02384a5a491b30ca74c8f20de53962c32dcbb14e3563edd32e3295) (br 54 (k 6 12 0xd29ed2499464890873985630cbc57a7a9791e499866b0e11e94b32c2b35e4e7905bd2ca2419ba3845bd2d2f2c852384d5449413554547525524e140532294d54ec99385273c8d532e3295) (br 49 (k 7 12 0x2229aac4870b52ac8ac48b29a9e42ecab588d697a24339266a9c2c2a6280a642acc332cbb21c6ba5a7b4915d58a5e2ca93191aa445691aa659af51385014491d2ba8aa3a9ec44e1405324746b9f6a1c45010b244b86924745db54b3a86dd32e3295) (br 44 (k 7 12 0x2b4cb3064792e4998665ac4709e426549619761e4b52c5974b111385014ca923ccf48ca925691926515578af6bcbc5e6228091d23b413849ea8228c45324451d354994f551406d20fe754ece13c8af2ec9d2dce12d4659324e9765a96f4b4be92186b1294b3c451d354cb4be3295) (k 8 16 0x98a2280a643cda458a5f1912558a2421d32bcdc44c8ab264f23586b2d49921c799e8a72bcab97d243c9120f34b4f693350ea808a72d5c29d92521f411c22e9623ab523871311405122e23ab32aea2a8e8d73767b11282e14053252d8d25f35404dd22a37a5e29e966ea6450e96baa243aa764c9aa79a484ed866f6344b87d23cfb2dca76aac42c51161c7c50511266cea18d58fb74cb8ca5458835ac4f21ad124c855ac632a489a9e489264144f235d2696264aed2519978504ea70abca72d41d4e188a028929aa0a02991015069697d242c57630d6e3ec8f53997194a9149a875505014a9894d43854d88a02954489aac470a02950e12ad3daea6a3853b4a9e6d20b14f6e36923b35224d221e34cbc790ca3898a34a1d754f4a5b1a6e8e1448d54ecf295a494d4bc315245752758b1a8f94347dba65a56324f)))))) (k 7 14 0x1415341e622b8ac243c87a2511a0a03791128e91f8893d70da491a3a4bebe0dd2ca5e8fc3d1b23e79708a52c525476035925a2870f8e870c3e4a4454135d254051d938a094f1d49d25858ccde533494a78d9274050b46c324749ec44e150c521dd675e4b4a5ad723a85a3692d0d1224ecf4ecf349)))))))
(br 88
(br 140
(br 98 (k 7 14 0x9390a5f0bcbf09f4ad21aeade17c632050a93dfc4f97b911165ed6c5ecdc988af919125295724e57c8c89296fe3fc6a88b4c91f2313f2f8a34d4c49a14a8327d331064fa777143f224cc9fa2d1b1aaaf15f0fad933184d5266999b899ad687a2cc365aa441933106559669923d52c888b132a9ada5c9ba5e37865c3e8210a9d96e834ad9156df6c7) (br 110 (k 6 12 0x32cbf12e33d4635576b3093ab68dcfcab5f9965daa497899aee465064e48d2f8dc84999325383b8a633aed8665cac46cff49d7e5192e5049124b1b4ac9f16f235d9012ed8628d96db) (k 8 17 0xcb36caf31d5d18e65c9c93a3649d3346c53659765198e1961a886a9574c72ed87311324a8ee5091e419365395d132539e457a661324d944af8daa5860468f24099d0638936a94e9761554c48f4594e99aa5272ed9723079244a9579565388b29d9632d763ed252a58e4ca24b315e8fa1e48cfb245014598e518339f64cabca3ae8459329d2bcc793b3c8d9462f4990994860287a8cfb938a34287da379328c159324ae66519f72745839c8c5f29439a1ecf2dc8517a5299e5bc9d5e484b74b8993ed3323c2655e7dc8c408eaa710f539568921e91a6653b2ca525cb32dd524c459a4628b2345dac1549d3e912188c2a8a43412626d97a5052951e5647e433325686bed76d5)))
(br 136
(k 8 14 0x992426dabc4a47795844a532746db6bb13246d59116a8a37295d922176db4855ebf2b24857648b2c24edb485965b93259a8c12e93abca390966cf13e80a1e26a69123a0a1a9895f9aa249aa423edbac8ca57636c6e94253ca44859e7957879243594e88b2dcfb0f422cfb3a93b551e552d531c44902102894a642186a15061a283591421ea827da2425df650ca58e4c84ae9e4c9867dda59112b485164c897619f60ad5552c5)
(br 128 (k 8 16 0x16ac72bc973549ea8a266829a8691e45a9ba6aa24992a65f0f1695e4b587cb452d462a55e4b8b563ca4a0aa6978a99a94f17b4118e6f2565ead49985c9c63a6a5e97e6d8a3658990f3595a61e2664f2524e33d5e4b84fd3554ab25ab2c9f2cc34912579324d552bd26a2a65661b745d996d533e1f231715a98e659ba6a93d30ea7d0d4b2665252d259a85eaa44c9b74b354266969d0cb3756a54c9c458b64d9b6af0af26d9e619b6971354f54b4593a9695ebb918bb4fd279d85da4eaec8e6e054b0ccb5e85da6f296e9ab239989b04c8aeb5356968b4fc6accc9498e6e9aa9dc9e5e51d530af25eae4be969fc8e5721) (br 144 (k 8 16 0x18ea59473b4bc30d522153a3552e51d554ad7b2aa95cfd5e5649727696254cb5dc8c628c541929389614a955b6997271125999e2ff3f33e8e97c7c4cad24f652aca6a2b35597929b6a762f4b72ece132c9da5ec5448c518a89bb8e12ecdb3549db152e17f629969f137a39d49ea0c4bd5e4be34aeac294a446a8c1cbd9db2a6b551977119661aee4658d87152bc93371177595546594e9bc8d2b26f2f9882773f6589ab84875f9aaa9664a3a776928e5da3e32e5729225bb1b0a96a8bb20ca76198a4c4bb28d9625c893163eff) (br 148 (k 8 16 0xc5056cfdfe3fcad31e5e25cbb2bcc758c63cfd57958b1a573f52e3e14f5055e32d775711fa38ea9595a32d774b28e5a8b59595e56cfe462c631d7b1acdba395a5dd3c5dbec33d9628ec5254bd26291b2d225dad64f0d4cd2528e4f95a122b530ca74cc99a7f31495b604ad2d6a5d952c32be4f976cb17665b5454902c5958a925c47e56abaeca39a9250972be564f976b53158e0bb99a4a895ec6c51a365785f33c62996679ab711b686967a91679b634408aa8ddfd226386dabca325cb8b1d1b1ba428dd5491bc0d8d3e31d5a152c718a6aabc6aa5e570b) (br 160 (k 7 12 0x25a4c8c70b53c969355124ccacb8cb6630f2d226f314493327099565c32510b5e9662569a9670f98c8c9884194e2970f48d2b25cf331bc828e637934844cb523176d494b2eec6aecc6b2247314ad330d) (br 168 (k 7 12 0x2f51b2ba5e90f46e6a9ea1ae123646cfb3fc6ac2d1f988e14d65a2f25a8e253cc52d47e1a26ae192a245ea6a9e9355c65a8689ac3cfb1669f9b70b26b1b436635916f52e162f45166a9dcc63626b3187a4b69) (br 152 (br 134 (k 7 15 0x99152639765f1328f12d54ab34f26a07b7d1448d2d5524d4c53c867d34e135430dc532534992a479c488da34b52468da1f2dacd6c5a97954b72d48a9c4ab24d4f3910511e48d2d6b22a5c9c88611e532565816d772710a367986a7053986ae96a5f16aa52ba515491b42cff16a5dc8eb2cb) (k 8 15 0x1352e22a45d35454b84bd13e5697a7918e5e9b6285aa899a86acd6b25552b31c574c354ab335a68b7abe97b6cc715a376ab3f24b359d95d2bb552b4495b77117656cd6471b09f2b6369389fabcb528d7a13f712b56315e5ac9d2d1164ba3657c8d256d8bd33cd525caf9a8a9598c532e562575b4dccb4958f0b0cb33e1642cc3ac8acaa56947d25a3a5e2a41455248ed2acd757a5985e9aa1dcb52f5c3230a9659865dd7c28aaba96aec8d5244d344f4b5619ba6acbe566257156497d35476385db545749fd3ca730d525db2c5792ecf19692b1e6b0f)) (k 7 13 0x4d44fcf449e9a48d374cd1f46e7a27e5197b1b47d999a90d4fcc74d65aa914591a764ee365365e43cc746c539f661c365a25ea1a9f0f3ec86c8c8797a7fc7d1b9a90d42c9fc6e7a43d2f47d1b2f4b34d64b59152b8a5646d2349d2b47cff9a827e7e9ac6d0b4ae7b69)))))))))
(br 112
(br 99 (br 84 (k 6 10 0x12743d2128e9d9156e9431b13e7912a2ee368a90b8089587ad447d373ea0288a1f4f16e12aa6a229acac4bd1cbb8d8a12561ec3) (k 8 16 0x449468b21e3c95e59b0d411364a95e518a396e57c9d1fa789bae8c4a8e98c3d0ba08b727ca3928af61af48da2a879391124091eaf2ccbb459154dd2b4ed2f47e9e10147d2f3cde48fa369ad6487d248fa1e969bb3992898c3d3b4dd2b15f2f2570d45495a1e9c99e9ba2b27a0a9447e723c9122a68fa2d2f4dd2b43d3ba7845de445da44be1e8ea1739ae893a530b4352b4bc22d7a4f926529770fa090f1a4599e4809babca25293e84a90f1b1e41a52a438923cda438a7e8ece45e9770f61a844854b4bcbf2849c884958bc508f4bb8e94d4752f0e4495a42863a4f94b959772913e5dd642163a29696939e636456022ed152e295c763e15d9ea92a597f3911e4a8f25fa7c1033f59d4994a62969295c64b012529caea3c97f1d0a4dac8f9ecae162973925e4d8f359040cbd1f4911faca561eb5)) (br 97 (k 8 16 0x10d0b75fd531f3ed1d23e4fd1f3f8a942a5733115565495e9424c95a4557b2622dc9b9fa2ad72469fab4afa7e33cac4993641a474754c6ca492b4553f5257a1ad495661a4c850a0ca72b2c1ace4c543979e42f8da4bcf6a6a2a872465267e8aa55530f13f43e7222a9ca92bd374d24c901454bd26b335ec8ad5c4ae1b3f15a98a468a92b3dc6c8d8f6d1b221fd3f58d1bbf9071f12a3c82fc8d15438673dc3d528b086a032347caf8ff1b10e1ec534ac3d520cea950a5c27e8bb5af62dab62f483474ad8d956243571ba8aa5f1b9592f48d6f10695ac70d0a9958dd56c6d1d7d90d0f24aaf44aaa61eaf17a9094f55caf959214ae3a12f1d8f9f627e4bb5ca3a472158cbd474a5a2a54cacad8d92b809492545092abd2a61eb504c8d2ad43a423b84693a87484a15e91f10d4ad219191f43e221b47b9aa1d52bb) (br 103 (k 7 13 0x2554949c4aa2ca791d9f89923486a949d24aad93a6697a8c15b0b45449e17535992748d1d9a88b29cfb12f7d94ead15a42a649d29ea094e4cb561a24ed590abc27d5a90b2c9389f5693242d114d50d27d4a9ba6697afc949328ea3e99a1e7d88b2bd2713f1ce4e12b3f57c2c91c751f5988ec2d3314a8ec9d2f11d85a6e97c050fa49231494aa46598ef1d3ec9f47e42b5) (br 101 (k 8 14 0x42d1b4fab4a7354ab2824595a53c35212b2488f24a88d0e5915a4793690b49d1b52af421c53c8452a8d7a28cbf2530d56aec42d274355a5397690a5c568bd27c954348f53a9e29e661e50d254fa27244af4dd29ca3294ad45a7491a0288a1e9591b6653f37555097559e43ca7a4a97e8bae9154ed374acff1770f42e9e247154452b0969fa765fa471b29aa3a464aa970f9985d92f23445374cd2b42c4ac3d4ea9) (br 110 (k 6 10 0x236fb29c59952bb504992365b94a444ff47c4fe4e33c2d664f8a94b494c6d2527c85c46922a66a1524ac8d1f46d1135642bf) (br 106 (k 8 20 0xab24685a4248552a711b485273da8c93a36445213fd1b5189f2752e11b51bed52b708b12b414cca75e932af0ff5192e549395250149c90a2c85a427fa1aa30f22ca027fa16af5eacc59853af4b309d9a8de47d4a47dff670de52a224124e8fa368ea5288eb47f91ba5e7c236bd294b344a5254933912223d9ff8329286dd50e252274bd4a4998da1eb22f4ba2649d23e8daa45d9e90d2748da1ea92f4b35192325cb390aec535214fd2a254a1265664e499528509070d132b31234a967210b34a94e9caf55e29490ab652a8d2210159a6576bf) (k 8 20 0xa527c50a8d2113ead29e254a3295f64c94ea926655847c3d0b539f61f68dcbc13e959bc4529c794494a952368ac855e1eca719c8f26c9f079978794aa42af459333ec4a65eb3a7290abd2229d1f22b2121c7954af4458f657873245250a19388ea35bacc27e5f1ed69456424552a254a35482ccf34b0af26e1e808d68ea368fcbc2f90f49cf61743f1ed669522a57a3a8dc857ab511e17d2a5291b4fa4242d6623e8b5ad5b09993aacff3ec3fc2c455171b548ab3ec529331b17a869670b579114552143486a431b14afb2969ba86ff51afc970a38da027fa4e28e1e8fa2a52e562449918c9d1dc8d9464c5153fd1f5faa61a0b598a2aa9909334ad2517e9e94690c9d1f5981fa8633a363da1c46c9d43953592367fa3e8a9223da6259c857abb)))))))
(br 128
(br 106 (k 7 14 0x4e48787a1653e4e27c874caf460e4649d3285afc2264eb71214d646858b327c48d632ad3321678a722c4689593a644c9c57a48c8142d6eaf2429585ba52af91a222be1687a445b966970b38e94f4de5204cd059e99accb732c40a168c932bd938b327cab232bd32e1ea30256428ec8d3248d122655d2f5352461ebb) (br 110 (k 7 16 0x257414a4275355f96e5d9965746f63a571117e679865d93a15e5fa965996e5d996db4ae229ac8c274a14ad2788a7636cbb18f27a0c545485d90263aa4c324eb54be52102a9466e295ab3210ad2a58e5996a5d8b56789ace56913aac92e8c96a816184ad5e4ab0ca94cc3c16741574a963852b1d6a4c8a949cb528cc75f82956a48acc974d45ab1d9f0b) (br 162 (k 0 0 0x0) (br 86 (k 6 9 0xb331c87b0ccb2351d0b32561e8e8b3679529918e65830e2aaf2a64612992942c72529c942a32a6160a963a1c9528ccf32e1ebd) (br 84 (k 6 14 0x91ca445a668a9328c98e26b332ecaf26630ebdabd332ed3f9085923e2adb0b8b66c3c85194592752cfe5d9336db2e461325aca42bdb693c8d2b858a71655b15e8752d3f31ccb28e1ebd) (br 94 (k 8 16 0xbf2d298c8490ad32524452e829da5f154644da86ad97eaf2ec9793b4bd474d64251d358ea324495ecf242348e28a921226324551950b1c8c9024848744b2c2742749b33a651622cfe5d8995784ca2c2857e53967331294788f4496e4e5153888d4a52224a98a3532af0992cca757a9ebb6d82253a4fa2c911212fd3a52c9c90aed9622c4fd3252c9c266d64dab6298ceaf67c8c5f893a72814951d2d69951912579251224cabc94a4aa36d8b52bdae28d964e52909f308a64596a89112bc9a44aed29ca5293aba5aa858f0b1424c89194a8aa7499618c3198992092229d9e26c5291227a858e57897d05254d44cb0ca495ecf286bc91e50b1d2a1424cad29d2ec44942c7244cf35d0e464a116797a4ea9a9a85a6a25522cf10b40b2d470f) (k 7 16 0x9529d0f35c27f294b5254748ec552f0af4ed279fc8c2173f526b212a991eca3296830f6797609987d4d2947586b304aa64b31c5a5a9e816797619e995f996116a5936994ed2918ba58b3224954ca3acf2dc2bd32bf2ec25d028eb2e47212969495e5d9232561e65cac12aac94b8ec2d2b4bd21455024554a08f3c92ab8a045d2861ec7)))))))
(br 136
(br 110 (k 7 14 0x13abb294af0db5d95ead09fa4a7256a3252afcb313a5295acf2521fc46abe4e8d895977272d25e5124851b4554b9489f2954351d379cbec1d8a2339268b2d29cd058e36c5998e4e85d4d4723494b391764b88d57ca494902529e58628caf6aa844e986a9856e349d9593e29cad20db65b85542ce4f3951e922bd1bb8a74a5254a327d7e99) (br 86 (k 7 16 0x129164691b75b0fb639b645903370d28328a57a66a79863e93a458a10f45124e5e09bbed3343946b218e59a1e961a451116756d8755faa448d1b6da56598514353a21a9d13a874b88725e5fd546da5e5f94552990afa0952aa9424348291) (br 98 (br 76 (k 8 14 0x1cd67271155b94b1b12f4ad670f04ea37495c5b621cbf236db8691548e420fa9d59aec36d566551d4ad0f1cd66528bf4854924e8db6c3ed7e8facd2b43d768b1665b94a13adb22cb348576910db5996e5290613a8d916db2566da429f2cd76970bb49c4cd3e3f98647c6db6236db2cd53436b211edba588d995559e8b315659b6e5e145a52935522a65908a5a2c45afa28a8e5dccd2766432dd4a39869d14ba4ace4c61a90c6d7ea9) (k 8 16 0x2ea90a7c9b0a54399e9d25c5983a8cb3912428a25299097eaf15e3e986a78714593a236c31f54f236fb4ccc797899aaa97d2443c34c7ac8b4aea8d93a46c9d4cca287a5897d250d1943d13732e56a798f559e8ab1d4d5186aa9443d1f6a794b524c3289ab69196421632748bbeb228c91928ccc4593b4f12e63bec7fa5ec36d9333ec6dc8c2cd168d95e7528e7d95e4e944c30f647a957ea910e21d525f9b610d57cbc8727ca931c93a36db2468ac85060ba3a8d252ce422b39515f6144696191630aa45598627d0d579955498f29388c2b1c5fa7c459f64eb6c4f9b6811b663aa44be468ac866ea1)) (k 6 12 0xbb274a508d09b439b68b08d8da6659a1e91a9caca969e946fb5d91b274519b6fb2bd6ea914625ca75497e52852add5e2fca929d66a1))))
(br 140
(br 110 (k 5 10 0x2dcc32745f90232cbf48481538b0ca48199aba2fd32a904eafd3291) (br 106 (k 8 17 0x1230b3908754a662a711b908308eb314854f790b3909234a663330bb988bb254e2fb1295d99e4e97e11f5999e556476b2b2a4aab3317faaab2c891b5392b79909a3242bb25c33d27d1abc5ea42a33024a8bb146423889530ee42cd3a24687aec7349ccf57861485465924e518c24bddc5d94662a6e821276da5690aecb333c94af49bb166299133136adc9d5e4b927274735e98a21ea728c7da66c517ab890e53932af2cc53946cb2dd52810ace55520fb1649b6d90ea928e6228e82a8a244e96e2f5465292e14e4aaf56657859abc9d5f8af4dd8aa1) (br 84 (k 8 16 0x13fbfa9248e6f2164490dc454d069bcc4998a21450d654ea3ec6da5e43a647d9a5221657da66db266871e50250ca4116b1976b5a36db12746d7f2f21c9bcc5334d083988a240843a652224561b291e65a943d91e5c4515656b6d94d56487dad966b893b6cd7242acb2ef294865c8d3b4bc36cbb91a5e87a3f594a6661365bcbd474ec458672fe7e4bd594a55e51b6c4f93a5da8ec712290942c57d9312941cc8b28d0619c872bd3647933164713f976db0f29092240b15321fe7dc852f2468d875bb85f1d47bb0936db2fc5f94687b2d4e136db262bf11a388a27911f1e4e24e9376121c46cc74ccaf6d8f243a0420ccea125e3d865d1d339193b5262a07b4ed07a35256d32c71ac89dc8ecb2161af495) (k 8 14 0xaf242c35749795e90ce5272fc1e47f21ce6ae8af1fd832fe4ed70e695a2a54d69113279c92746daedb0449cd396ba2a10e7345467967274ea2c19e4d93af294856d3b1ed9f274e90f08f2cdb6af8a8e691242ac92a4c54148490924916daec41a723997625e90c9d9e5fa8c2728aaf56517b5537286d065e22c7f46d7eac9655651b90845a62a0b6d5913e59afc26737526b2a0c85762452108390a752ec517e5991b43d8625487d044192afb30d8e2cd22282d72be7fb6d76076a19663db6cbf518af31c3fd7649b6c5c57a4cc8431e5eba97e6dd6c5d95e63cdd8aa1))))
(br 144 (br 76 (k 7 16 0x61aec4aa6e6dad425dae2ecd75e88dafcd726c8aaf5b6a91764b90663446eb27f9592761b9511594a5ea3a467f8796e5556472a450aad662b711d4acad291967652628aaf552c506bb14ab2bc236a1a54db1a6468faecb354b54cf) (br 84 (k 8 17 0x1374bd2b48c51d2b1447b9fa4644c6cff47c48caeba90216a92205a1524a30d0951e4a3658bb61a341b661ca5598a8fb9591530cc797a8e11e618bb86936cb15d4ceaa9bb6e461165dc549891e29e1acb1ae47b6c57a2a65b0dfe4ccb731cc38f89998e9493326cc79da5e890c336e7e7b2537718694c8c91ab297cc636bd195565496b62a86a3622a48d298da2c3feb26113a4d942c325e91bed7a4fd23246a39474cd238dca4ff5c4eac512b2ee3640a3edd0bb255162d64f976579965ea9ca3a763765f5d0dd5d9965dd7b338d8bb32e4e21c48d7a5792e59a2c617fa3ed50cb4cc4ce7e91a62bd8d96631cd5205bb35) (k 7 14 0xdb12a28adcbf282c712a8a85a8eb0c638951e586810fe8d916253150b3939f71d46dae3fd1b1295062a8db5d762cd4622cbb618a0a73154a4791b641a258ebd2521c87538ae20c73ac7515a087528891907292528e892559c5020e445922891e52931d7ac51392be469892e29c972bd66d5123585334bd3749e5216b29252bb8d9aadd))) (br 134 (k 6 13 0x2045f90ebd0875eb0c285f62356ac702ed2b4698471244bd2056a61b2c3489e97f6132aa1605f63eef26196a1d4914cb142edf653932d5) (k 8 17 0x4ac38a858632ac31f5025252b7d8914c89f24c989e4a327adb0e248a9a98d249e8f2a6cac4cc9ecc5236d946811ae5f92a51a3448a656a0876198a6d9ed2316a7da257a126b510efb4cc2d58e81265ba23ebb2bcc532c36e62509f6b76ac6c2458a4a9ba314dd0d75f966519aa6ea2e9e102c531cfa36cd713f57c9f6d95e3c97ec51465996ed512b63b75f614657a36bd17edd2cd4e27c992acbd1ae1c4991455a95cc41f4d7524894c5b651a042577d534d25ea843894e2fd964aa456b0b0bf4bcb73fe62489020f6610ab6d9ff31204f250846d7a716441c57a22b2b3117a912846d942a692a3c9444f8bf1e4a3989228d17a3c98663a0440922995a8584914c5b6b52fc875a4988e2792843c90216881229454d2f432ad25aa5e438f2996286598e5fcc4659c4a12647d96a8da05bb15))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, true), (130, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, true), (130, false), (133, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 0 := hmem (134, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, true), (132, false), (105, false), (102, false), (126, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 103 = 1 := hmem (103, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3.main
