import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H2` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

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
    ClosedState 114 238 (0x120000000000000000000000000000, 0x8010640000000000000000000000000000) := by
  exact (br 108
(br 115
(k 0 0 0x0)
(br 150
(br 75
(br 106 (k 6 13 0x4c52566c5c30ccb2d4b18b95f0905aa474957566548408de91b3427d3fa1c2531476428b8b56dc1c8fa468ea1305186539465795a5890e474ad28d236692127d76ff) (br 102 (k 7 12 0x71585154a40ff172bcff55c451d12a3f936489523fc9b55a04579fe87111548714056a4d85a997173fc2996a68b5d568d07f8b8de7f95e63a4c88a521d63aa8881455119a91f35caf28cb531d1a455252d5529f) (k 8 15 0x25246b049f2845d8932dc9f948959b64fb1c5b956bb26a4f84a4ab462231cd11a2b74696551446a5562ad089cac5b36c3aa2a8ba7cb1638db22cb32c4ab5d8db2ccc72c5822dd4349c5123488cd5a31d0d118e658b144521b29d63a08148612aea666894f1daa8cca2290c74a9344b1a292a9d49423a84b44c724562579965485649123586a92c4b30b16ba0e63b44bb32d2a0ff46aa45493e3f902a13e8cb4ec14599b649a3e5b8c34f859b0dae1a27d1569513e599d43a9445d9485796e83966c332cd1186d7828d745cb72ecdb27c51d236bb44acaa56226cb7304d113e68895224b7304d13487fc85012c505028d70cdb44a6264d95e7f9ae93905cea027d16e25582485355f5652c50568c251ab5)))
(br 80
(k 8 15 0x46d52c336c4fc6d4cd235bb44b124635d2f8a952c722acb0c12ee6a2ac9f8a84f9b6c730455aecea2124f9b6c7344c14687fd547558ab42c6aa1b481484ea272c72a47332e0a56a7440a521f5094681b4aa84cd471166499fcb6a128d0ab579fea98293a90a544f883b0cdb1a26dadc938283e9d445174559488bc1d2358ad49aa4e2bc8f47d1741cff2ac9327d0220e2891544b0c931eca32ad1acd0a72ad8612761aa49f24307578af29d665889f2bca75a996d5)
(br 85
(k 8 16 0x3fd1f1dc2b66a2f4b53351546952d70cd47cff0ff62962872453e3fd1e3fc872456e1a282ad4b12ddaea31ae256234a99fa628a966d70bd7fa9d174b10e0ad989128aa2dae244d75b81857a5abfd4f3304767eb1cdc669ddfe978cd4753f13f6289f56906ff8b8ff4391e3fc9121d6e18298cdd872de96539fc4151961a3a668ad2546718a66a4256a1c8f12a6da7f477f8952b4db538ff21c915baec23e8ac1509446aea396e2c51d0ee5b90e8923a6598ac17f88d2549d2a488a0abd1135eaddaeaf)
(br 90
(k 8 16 0x30cb328c9322e45e0e36d2717661cdc49977070bd51c5cfeff13f1ed237f89fbfccd16309176c3838ff30d1b8ba7c849273e8549b668c9d362834d129908bd356ba8bc1c8bc8c5e8f658b05fea708fa2e54a8c9b2ee262331345501938692355317651a7d172a5fe27c5364ed11464f976b14161227cb161adc4152a599521a33f1cd1b28d3e23451c144ac1b9f9369f2b2a95b81ed3e5996e48d373f09b23cb79f96c671cc83a333320289a328bc6d275e94b4fc9f0f660952a346d62d70a741cc34a9074f9b620e60c4d1b2b659a0ea0a9b211f6a6c940fac17fa2683c657aac8b336e5241ca6a0e59d045350730aa36117a2f67e9aa570182879144690f32154490a349d242716a93f256499064597ac141d62af)
(br 125 (k 8 19 0x36c5d9625e986ff1275d99a6d9860a95196693af4cd1275e90e58aecc383a3c519868dc5c7f8c32ee0e8ba7c49ca37f87f61893af46f5d8bd4a5152c582a71629897a1074793f41d194f96254af5156185197620e8f54af4ad66b1c2b29a89c938fc9aab32f20e53a4eff0f2288b65718e939bd7a88a52334c5107a093f97aa6182952a48f61af502152cd244c129d0531483ab69f98249e62bd46888b35053150e253273fd07498b322ac16d84fd8a5dc1c9fade4452ba7a36c74f9114152527562af) (br 130 (br 70 (k 7 14 0x44a8d1b20eaf246839123d93c5b94e5893a1911331e7e46ca3448f636e0e918ac2c52246eda3442757b018e8af848f4a4a569a9cc585094a67ea6a46189a4c75234460f4b080c752947d099f8f6202a89a27d4a429f6d27d7a4ec4491282688bd80c760f5d2462926da3f0756d3fb68aea3f074fd233e8d148aa4585116295315) (br 55 (k 6 12 0x9b22c8f17a59a7e959a28913f27e9cc1d235e9f47535428cb326d7a6a98a950a324c952bd8a6aa4459844abcb3629365748e9af4b23b395b8e69d) (k 8 18 0x273071ecb34549fab644d1183a2b4b1fe6bc8c59949545294460f3716256d074fd375e9aa2a4d532d3a3fd474dcc762844902bd1d4b15ba0c26ca32a57a3a8a34dcfa628876a87d4253a133839fe8f8af9fa6ebd3549bb149d418cc59ab61f60e8a8a2af4751f45eb14d5276be2255b4548ea8b07a5a462cd079b8b11024aaf4751f45b98e9bb149d355063d1464f95228292cfcb09625e682619a28f95d88c1d232cd7a20daa470444cb5d5260e9fa46598bd126519947d448ea489a22b2a2af475548a95890720daa5128e222bd5249336cb330cd121e0e9b91d424c3638bd2c4d130dae2a4b12756e28ec747d37266689870735cb74196c24489629aa5142cb527d2831d5e93f2123e87b5d1cd3a79))) (br 70 (br 106 (k 4 7 0x6292145cbd66c1c988cd90922ff13a5699b09) (br 102 (k 6 10 0x22a22284c55354fabc4fb145193e20f655d495445355791163af457843a0eaf4a8f6488ff2230754936c3) (k 8 19 0xd23ea1248b1c2135525562d1146579b658b04538714452a41d3f247952a9072468dc043d12a2a9854b49d193488387380953652caada9b194448895385223753e85747588b2b5510154d9662bd13330cd1246611cc68c9d7a186b2abca30c2ad0c756b445eac491328639225898660dbc3d17a610b75693f4b49cea1feb4a22bd34431d5ac19ac745b9315e9521bc8b3446942429c8b49c735e98e659a254956aa3445e994a9ba87349ca93aa74898af17aff8e8ff8ca362549d27e2e17a939416394168c74988a73f0c7aeca46198e30c5e0e18f273fc1f5123da62ada472b24e638f7532b73545e2213f1650745d6e7f91e49c7363916a325449cff4fca35ba6c63a7c5056e458894fab4c313f41d5b639164fabe12c526a948c71fc9a93e4dadc639164fa3e9794d4460eaf6294e548c74c5013055b15))) (k 7 17 0x162c726d1f3fc58b5c4957a56a2a6a9a258982a732c8a98ab70a730506204a91e441eca7fafa88994752a690a5745227355e94d2ce4a1a47d20c3d16c654a868af48ea05294d44f95e8f9fe8323b0962857bfd1f41c90912a89e5aa8a8838a7448ea224f240af4d1304911135ea54888bd2bcc5305069d13ad5454df19))))))))
(br 138
(br 130 (k 8 19 0x47509629425d9529f15e54a6454a6ac32cc4d4b3339352cceebb935438599534f2653330d8f2f08d63a9c4ad2344d1a59add11062a7cd52d4995791616aaf559965d91e13eb930cee1974f514c30d532e9ea299d1318652a267f163618b9a2a2677ab8db18a5d9726191f3543844586a2a27351868ecad2e2569d936b1abca32ec4ba473f16adb16aa95bc7c99a724052f4e45f5733e8ba468c38e89dd65498fa5e9f9f8a1abc9728c8ea5f3f23b495988d2dd331872f4642658b1d639134e53d14f1d2771f6dc1c27c752166a0974450161cd54a5194e4fd1b28e5612f4b4fc9f28d5627c7d578b95984acb325586a114461984715a895abc7328cb35b85c946539868d4642851b352558ed7) (br 140 (k 6 9 0x276939ae848db24e859af2b52d3424f076d92f639ae95ca46b93b8fcd49092797a7a4f92183a3ed5) (br 125 (k 8 18 0xb92224cabc53535579dc468ae33d5c619fc27cc39aa426da1c43a3c5d95e4da5c6da222a48d3546a932b3444db988b698a12ea18c64db0cbb3153f3f36e5244461ca53190a670708f21d666da422949914280973351864cc8430d4a4cacca90b94d51adb57c9c9985aacca91332136e4ea70564a1a3eb9a4b639fb0c61b0460cc4db2cc2b59a5c8f260a8c2ce7eb78de47c9d2e06793a36c3304b9538b1ab28d89e39b0c9715aa3167314fc5c30d354852946a224f884afa8d1f53215e849229915e8490e9f56846a129f2658a142aaa648d5348bc459ac7) (k 7 20 0x3351a5494a569662a53361b5ca72dc14ab312b2136e4e1b6a55393e2a5295b92136d79425495c4511c4a526497a66d519a529b7295a55f8390116654982a526a8d22683ca5aeb545d1f060a9cb793a5e295214d51d6b8ad35ccd6392f35d1f898db2544d67ea7b1c9aa6653527a1a57170c74ad5546a3ad784884c5d2747e2323))))
(br 141
(br 107 (k 7 17 0x23a92c051113f4850b44d09928c327ca545c8d4a5231324698261c266a2c49391aa0c05299ead44e99a4754a918992956a9ea8426e89af5114f5099a93a92c641fc9b59a46116479365194e28d6a58a948948c5a93d42acda24658e27694a954748c630a5b6af68d0b530d0a2f6729b9f8cdb0aacd2c5a54aad9599f85ccf4bd59dbd399a84dd7a9ecd51d4fe5705) (k 8 18 0x47543094650127a84a6a92bed1110142d6660a321665ea566dc9d6a2933d3352124f351669aa6252c95f659c894ad575de0a1b6b53ed05a7836d6a8cc9d05a384052993ad44bd2993aaefb28f059fabc1ddf643a16aba7c4754549612809111f4af49d011324fe4280a22cd3145e8bd4d59b257d87dcd5254263209f2366b0944d014a480a271d508afaa2234c29a90a9c8c55d9522eca921836d2cbb4e4a9288f73f17a9ea3a84c8c9e93a8eace0ac72124d4b5263215e98a48cfb1dd9a438b54794e24e66a6a98a433d6a82f4b16393158d3efb2d50b9293549d0b8ec5c5a8bd2349d82a4a3ed3721c829425a93549cdb8cabd4a294f6415254853726f0b44e7e27a9293efb42d13989831f))
(br 132
(br 130 (k 7 15 0x44d234acb325699a2657e462554d48cb39b891ab737ab89bb03235747b2ce9ec70c395a6a92a665da46898a34952325d662dcb93149708d3165689a6b5d09f62aed8f3f11d9f89e598e6af21431d572b2a38b52bd6f3f958af858b31fcc791b5c14b56cab4b976d19b8af9766296e9ecfd3336e3a12ead94322e7e999b64ccc568c76564751959d4929abecd49fcae464ce22ff) (br 106 (k 8 14 0x4dc95c6453a57232428c9b71d1234652a9582956a2d51aa721c5a96265a5db62d56727097294b393814ab52edb69296695a3b278c956af29216a62977276d859c9e7e5047f93f23247754dca693abec6491a828cd9642485330bb90a9299c8d13a2aba4663b071339192329d335594d4ce320ff9acfd339b8a34ceea13f5be6a99cdc2c6829aad519b69192334db2812f3541cff9bcfd5749eba065a5d073fe6f3f4cd274663b17) (br 146 (k 6 10 0x2bca6962fb1a2b70d13163b190ab172971f49d26ab54856f3723a91a3226a99256b15ab5c7da32c7) (br 142 (br 140 (k 6 13 0x194750b168d14850cb2dcdb7f9465d95e9995d4f52b2ce4e2ce0e4ce2ea524e27e6e65893a2e63adc9f3fcaf41956c5) (k 8 20 0x4f93a46d54cd19a469829fcd4264b1aa8733066a10b40486368ba751952e1a28b966b71a259a2f431fe8bcd50b0cb4b96727528a5514fa24ea54283fcd5431c52742d9a10b4bd5485d153a0ca9721453946a53349d46cdcc5034521938e658d55423c8caa28b724c5d2c49f13f63a4e8356945194aaa8a9d4b8fa429552ea42ab51a4cc7fcfc6d967271a307528ad27c9b32cbb2cca5668c721c8d13f63a965da7cff41d8b231a25983b850d6b5367f373f976d10bb9b88d4b91e43a2cdb7f8671dc8725d3e176ff538c55782350b4ea5d3328caf6b83344f96e45b166f3f4ce2eab)) (br 102 (k 8 20 0x14144449c75a0e148ba94b51414a966988ab20d23132a11214cad48d6b89fa665dc8d27485fe4dc4c91b23127445474dcbb61bed8e27e93a6723266a0ad4265794c67e63adf378bcd448d1144d472bc91bfc91a6f179add493a6eba96a26e8993744d4d90a844fd435ed6f55e2e89a66579feab12752543a094268a264de42b51ff4b3ee6b6d24688a62529494c499976639af232434b1fea3bee6b6526e5288baa298a4250cdc98d04fb9ad7420ea3a468d50e4298a162364e5288d264294b593abc91a7c2648d919f6c71ae9ba4e9589fcde42ff9ad544edfe9b9ae83a4e26aff31d6549d074ca6259656528ab8883167e99cde2f3d) (k 7 17 0x1595048d4448b88ba34758ca4e7d899c5c93976c79191749cad22e95a4f3d24229c9f8b92a6d8712646294edb938a30d23790a3da5c4f9cc4fdfe899ae8bdf5a28d17daa98a26ea3a86ff4cd0b44d2723293c5eda2e8d722e9f1a2b756893e8517464713048caab21a69d4609199e9a130468dc551a6a956b35))))))
(br 147
(br 125 (k 7 13 0xc748d1742c85cd44aa7e8ba168fb549a97a6698e0bd9aabe170108f5a90aa284fd235ec051709faf55f0b9a85557a5ad3545264a29fe8b98e9ed044ca627f91e63a2f3566c840b521545b6af5414a67a2d4c527b174adab1909d2c4b52e45aa9e2e2c58e5055e2f49aabb179085398f1780a3e17a545634ee6a2f499908a56cd8f4d55995abe1725) (br 140 (k 7 16 0x4a4b513148caec1d7b3d1a29593a5e8b32bc578f246af468a74c583c742ecb59085aa9d7a29c535454f5fe528674b95eb56da5699b541974d6aa7b1749445d4a4692a215550bb528afa6967252357a5151715e8bc958b1116d45daaae85154ab4c44d55064b13) (k 8 18 0x52ccb2ec2748529452a363a6698b074c52923a90a6a66c051718b132aaa2c442755f2a4ad4a4cb53b5468a663fd074050b4d66e4450142d1752945254a54d48bc8d9a3343a9114050ba299a9ecdc66cd495a0891a6261c1d292bd0147d1742daa2a7114851f3550b92a5c2268badad5a0a72918334c189c85173fe6a45e7a35535808689aa6dbfc5da766ac1d0b09d29e0e7fa029a99a3fd076ad04294d5838d17fc8e3aa117a2825051fa2c1d1342d17145839675d6a841ca759a2ed59486aa9691c845552b90bfd17a68b345d8a0bda092394c1d179e92306bcfd2389a7b21282b4abf1f45cff9a9210c14fd7a4a9664de428b852af4ad91cd4cd0a76aa6a4ad14a0a7e246bd90a2f3d8084d56f3f35c7b29c972941324bc85412c4955794d294975bc2c4fd4da0c7d1722e9f93590c064ab5)))
(br 144
(br 142 (k 7 14 0x16e9abfd2f42c44d4b4f5334adfe63a2285913525438b8d583d043aa2e88a0e5e89fa96ff31d2f45e6a2ac75695554d42af13452f56e11b072ad174cd11a1cdc13b5527f4518e5daf56e266ff297019a9074bd3f4468723) (br 106 (k 7 14 0x27aa1aaa54543a08a950e6e26eb552d41a285dbfccd91a6307186988a732cc311f83a62af15e9728c2f56a4092a54aedff191354dd23465ff170ff41d6a8b91750d894d66e1769abfd3b91c044fd194c5237fa3e5ed1983c4c8c8af97a3e8b855abe970b) (br 146 (k 6 9 0x14155488cdcfb21659a96aa9177d88bbed119b9174de32bd1f68596642d139a84fe3f13a088fc2d3f45e9ab5) (br 102 (k 7 16 0x24ca32f4b92adf68d06392a8d445f7652227facb411f6a148c8fa86a4a962f60e91846bfdf6b50a1a8e9ba470744c7dc2d7a2471326cfb42e821673748e2252e534516a559f6859fea08ff948a3c1d4148c2f60e63becff1af0ba6d549ba82282b551555a8911a18fb4451f505373d035e7f4148c9fa633727e98abcc747e2644d378b82ccc33fd319f98f177d94152c57bee162bcb35362335) (k 8 16 0x3ee3232d947fa33551196ba3e8b9f6465514fd237fa76b50fb4dd23839234fdff45123a2c441b4b35155d655234ca9a465233ed551865d916608892ccd22a9726d3a83cafaaaa8291aac54a171915e4794e63a2efb22644f2a3fd0142d1735c9f98313b6891c4d193ed0ba2ad57a0d2209726d574146a77f91e27eff4fa3e6b98ebd42853a2e63bec60cdd410af988f6a69831918f2308ca3eff42cd24d95e4de7623e8bdb62623ca72bcaa1fe89a5ca72bd72b546812ec3348972bd728d0d72cedaaea8a99226182559f6552cd23ca87dcfc7b534b3306da464fb50d0b4468a5caf52a28cbb15e4dbed232968990144cd72e4ea2e51a4cad55b35)))))
(br 159
(k 8 19 0x22f354f5233fd070a52f55f42c42ccd2f6cb4313e89b54c59b86ac4c8996e629ab371357f96ea098a97d2c5b95ea5c2d563454191c75550a4ad365354c59bcc448d07a69239a8bd355079ec0435d1f554c718f2389866a63177dc942f4b331cafd74a1a769bd3c5bdac83a9ebdd05134be3a9a9f62dcc59592f9492f2dcc73ee461514d58f131af234dcfb9295d17b1d44c25e3a95a27374d52f85c142ecdb2f63a91812e5dadc4eb163a4753b1fa47056390547a5e11d2a58e4bc14b5579ae28c2ae5f29556c3b5eaf15e8f16e978f825d2557a5f057d84b96e6b8a32ecc52f4db9ba471d7f89ba031d26f314f4b54d46296a9aca5238b89ec15554bd314a60f33)
(br 162
(k 8 16 0x257054f4d5335010d14ad358c90594a022328ea53073fcd747ec6a31fe6ba164760e35c7729c95cdd2f23b07459474dcb741cc14bd2c18319405314a51d7f8ffa3a9e4765e2c7193ed138f88c96abd5260eaf11d4c5297fa5e7d89abfd2f82a02202b525cfb83aec3163215f194d60a809f6c726e919374bcb394d48c975bc7e0a16ec3c7d3735e3212e9aa6292c7ca731c4d5878fc65f612ea6c15394d4c14c52f4ad292929aa532326aa0a6e82a471d7fa021052d57a68a829ca631f07dd4d5e5bace6b9a23158f194052948e0f33)
(br 165 (br 153 (k 6 15 0x4bd4f2dca7cdc9a84ba6a5396eab4de3a5a94d22468c760a9791d4153594a46ff17a63a32d70d73463307) (k 7 20 0x2f5555b4d14d53d7f98e6b9059dc64fb0c58ca5e66c1c4ad4948d7d82ada51d4f9a99b13135356330b1ab310d15054f838d154d3536dfe232b3a92a1bfd4f9b9055253597c744be172920e9ea1701153a3a6f25)) (br 168 (k 7 13 0x135414356329a93747e4a94a0aa320289a4a7fa3e83abc8ca0e8985ea5e59c653548d2982a0292aec246a7a4a9d3160a6697ac729a9a8a0a469ac5e027da3e314a55955d4d6228c9114064a18e5eb0c97cec36cbd8fa524d49d2a54d91bfe0b33) (br 171 (k 6 11 0x26e6ba471127b074bc5b53d5246dd060a2d3055052335e6a98c7c88a531725e9d93d989af1911f575aa629199e85b5fe6ba767dc666a5353d4d6522dd3728c9d9ff19256a7a5f134a445c8e0b39) (br 153 (br 131 (k 5 10 0x48c2f60aa4a7298c7d19354262bd8c9193ee3e91a933d1ab17) (br 130 (k 6 20 0x4d443a954d0bb5292b3469ab748c959a28ea5c5bb0e282a4a7a9a97668a5c872dd878f94e34452af63a94a46ff51cb18c3a792b4a5237f8b725e3f3715f2f24651d2ec7) (k 7 13 0xcd26a6698a2dc5e9b7433166e3553750a471d27a9aa3a50c52c74bd3153d4966e4d4c523f1d49632314cd23f1d49647111358b98e6ba8e9785ba871d3566e5a9351b71d91a4a4dd2388c0421d3559c9751d3729cc788a32fb))) (k 8 18 0x94c1ca7aa69bc5cd72264de3a94bfc8c8fb9bc7cb1a0244d3140529474fb97894cbe8e13b9ac652b4c5014a51d7f895c64fb44e3e10b233638296abd5260e23aff51c7da271f1055ea927dc1ef6af12351dfe83a4a8f8ff247074584ddfe2f4d183c64fb405314a425e0e57d3553d2f7fc752520e89c7ec64bcfb47c5260a4b9f707579820db82c65014c52920e68c752347d25c384d646a9bfc3064692aa75f53d4724b1fbdaec8ca4a41825eb127e326d9525ba760a9a861c65354a8475132bcde41c14fb6299a22719495011374be0e91c157ac7))))))))))))))
(br 132
(br 87
(br 115
(k 8 20 0xa7e2c599534b2a6d18ec529aa58a837350c35696a192c67a6c2c5aa60aec9094298898b34952844bab4b9469354c5aa4c94a588a1294d52c499ac93549d3d31d21888c782c6cab1694c461cfca59a982828a0b1d3593a86a999efb0cd9a93e4552d869625aa425b972484a52c5826a99e2c48b5ac8ac6d8f1304ba62cd2e4a5304bf3548b9a93e678b92d4bf3056627cb32d4b7304cf2fd1550e7f0b24e969194b5259aa7a4e8a94b5259f965264409ab4115244c46420a953d274391946962fb1037b5ad5b51c82c6d8f33)
(br 147
(br 125 (br 109 (k 4 11 0x8ea7eacb0535264a92d49d4c4a5) (br 99 (k 5 10 0x18a5aa0c56a6aaca8211aad244a13063a5ab0c30e6a2b4b98e8cd2a465276829918a5a902b1) (br 98 (k 5 11 0x187713848ea6a2953f456ba4d4da3b98656cac4d4aca3b5d4990e23636569864d4e152acca9) (k 7 20 0x9a9075363a8aab44aa6254a94269c250a8227aaba76a525c85a6a9dc55319588a92e98cae924ae7e2969dc754112abf8a52fada92cd44994f4689a3c90a405313854a50d243491a42d7712cc352cfd66186cdb1285cd53b565414cd52133554f485494b3a7e99aae9dcd642cd2c449932385596194a58ad42f69595a42b711a2e932b914a484a961aec8ea5a5aa2a25485454b559952474654f4852d642c1)))) (br 140 (k 7 11 0x4754112e529828aa548124a628d53865a8e8acaa325958c5aeacc488d550656a923a8aa5a25cb32c46f235aa354311aa65dc4955ab6c9695916b4d8a9595058a8eb1c2faa9d547d535aaaea7a5098321) (br 90 (k 8 19 0x17b51d2b42cdb604a9a566dcec355b690935564d5385664aa5c4ba4245a0ca98932349ea645353d61a95663552590892a6ae12652a5894d4f5b74b27a264b14aa42384b16393546db79b10753d134ae6a4d6929c93f20d7752e4a19b3536d6d5562b9127a4d6562a69746d476d84d54d469264c8c352a9f4b0716a93297598832c58f7d1254e4a5d252b598d5909156de1c9a8935643497238986d51556aab28aa6a9e9726ba64a559870cd515564b14a8e12c58f7326a126d51aa99186a5598e135642384992c52a495354f5b62c58f6911a4f4aacd4959593d1826a9969751d1b6d94d63d7c11ac324cb736ccb3866a2cd3f669622a29a93ab3484db6a861b569b4118e6d828d04714052a555414066a08f59b0ca4a34b731cdb708aca549da56c730aa492edb588b34d5ab2d) (k 8 20 0x993866a22b349d26a60a543866a88a3a8a8fa428639531536c854e92a589534d412651b1cd52ccde28ebf2b2a680a6a9e8c7254c3ace565b2bec5935b992ca98b7afed9b072b54dbbaf91d54ee64d49899f2b2a7360c589d7d73c5a2cab92b55d2a18a6adec9155ce1224a0d3d66355152f27f1b49154d2c61d3b59a6c8a9626ab6d1a039b14b1334d746a549e83890e0d93a2da365660d535cc73258a9c55315371633d8b2c51665b1c52c8b4698a58aa5062ccdb0d5959666dd5c2ccdb2dec44e95b8d15a6d0db2ed156a91a5995a914bcb4a5))))
(br 127
(br 159 (k 7 17 0x1aa2ddc32d276a1cd45ed2b4ee5b331554f4851f6a0a5aaaa7b3566861cd54d2dcb9384c136ccb5a85ad052d235653861a21a80ad5ab213150510765d8725cb75590761d2b2de5a1dd8725cb782c7436d2e5b8db33cbb9dc619769718a67ade0a1aabea0aa68db70d1c6299a6d976678cf4be1c70ade5a5346199e6da5c6761df725) (br 149 (k 8 18 0x5bb499f4710f672dd7728e33b2ebb9774b96e73232186bb91ccf4ba2cc58c6a194633cc14c49ee2c51a3290ddcee306772397f2b9692e452b14c14c4cf5b9774b911a3d2c86a42146a5304cf5b92e376909b7975dc67d9c5fa1edfab1432a29e9014f6ee7715e9652d2e4395f52e8ecbe7c4f58f66cb7b392e38519bba8e28e470ac972dd770b7a9aef97b7e4c598c11827f2cd0e3395157d194b8c3304975b8a52dc97a5e1cb2a025957766ece54577afb1ebfb0e43495a39835456e2325fa1d4765d772dedf7b0c130cdb2bea8e1d2e338ee30482b3d31a387da0a770dba1b1e4e95290a5eee30d6f33) (k 7 14 0x52ca59365d957354f5394c4b590da5cb51120e9e90d4152d1833527296b6e329889ab344cad496a6267b56428885ba8f6f92cec1cd7b8ca2292a6218b194451d4c60e334c5a5d0c16ea3cd64a96835436a6ab55f9765c99f25305b6334854f441d474f59b3525b251826dad47096a5fb5642484b716f358e8d52d46d99eb29626a9c32d25b254761b33)))
(br 131
(br 125 (k 7 12 0x25a98b1c5b9725d9824e8953859a5ac844645a9732111539916c7ab957a5cd44c6baa9a923166a1518aa23354c49a9632dabcec2a62a96a3208d9ab34b590ccc1c261cd461d359aa085c9766198b354c62a08d6698b3556541969633f) (br 140 (k 7 17 0x474d53145a89aa3ac1708455399d8965597645ccd866b93b67c346193a6ba5a2edaa62aa430e765da269f21a18b354752d4ab46b68b533d7b2ed4e68c5da9e76b304e952cf1029aa9a4baedaa7094260859b54c130d6b21139455ab67d579da6625916c7) (k 8 20 0x26a4366715a59318982f37355d659a8e19e8fecd35cbb2dcc15049d436421436696e5d9aa6098b4b8eaac35486a6a9fcec8b56cbb2d89fced6b22cbbb98cf2ec4fb3467a1ad5a58c709b4fb342d89645b0c4693f52e3abea76a390db2ab2a0b04d5378b72ecd731c88b3446a82a919e66b54f216c4d67e8b08d609ab3b13b31d1a45aa456d134ec9f67a6c8696256add0652c99b36a5a2c9b2dc6190e4f9624d96ebb4b8485654566a86ab227ca9889358eb34153214c59ad511166a3a8689a9529523daac32c4b73055603baac6f27d4b88983351e4a92ccc711b5d62cb4356829a94d4349935431e662ac979f84fb34b713ed5306973521a52d6747186639ab41182639ab2d90941354a4a42639632d8982b59a5c8ad6a98262cd43566aa6cb62ab5)))
(br 107 (br 133 (k 6 10 0x534c12f6b30ee4aaa6504b54151959d2c909631b1494066a4867a9c85b91267c1489c665757166a094b51e6aa9855c15412fe574f2575f) (k 8 18 0x9ac55114642ae6aaf97e82a224d511486924a905445215cab72b16a8297bcfb2630f2d2d5050de13afcabb7aae624ad4c4bf2ac8aad6674f2cea78cdcd5414155795886b0292aaf2bafd2c31eae4448296a55a55251495660a63cb35566aa9d5e57430db52d826794990a625353133e4a10a5ac3535494d58ca2211a5a9565fc352524b114146aa0a92c66562925cda5774c4639b733a1d1c90a2a28e8d2dc5b962ab968ab5ad475dd7e47531a08968b570c95211564b97f1d21a90d0436d59a18fe2ad6f0595cfc10d6aa34a93846f0de51a646aac57e11a70d042cc893068e9f93f355a9254e49b4d5574ae0a4d42d61a928cf6ad1d050c1a3d9e331b1528caa25bb1e25a55cd4419fca9544b71352df1f4b9f93fc3890a5b3fbf852d3e1399f3fb794120aa5cfece0b796a5698a6b3faf8b718eb52849898f054668f13)) (br 103 (k 8 16 0x1351652961a14b0d4e8a94352b2cdaa31ca962c64958af92654cad8e2849d295b659c1428258a34a1414869b697958b7cae772d26a36d4b09792a6a9ec6c1dca3b1e470bebe51e9657cb74bcac46eeec392b46eae5bc2cbfccc4ad355362767828cb18ab71b6c70b76dd4755ebea592f2b256ad897bfcce5a46d334b52b19795a6b0b18e4bc9466c84958bc36d2e2449920c7336d8e470715ed352a4c56392f7f26a90a82a6d9df73f099a96abcad472673b4fc63a7ea5c4e5a1b69a98f334fc63a371316e2dd1b37abea5cac5bc2e0a4cd3f2fea4a032b2671d2ae5bc2cab88b63c6df74f) (br 77 (k 0 0 0x0) (br 99 (k 8 16 0x4c4c120a5ab6c628c2a2a1a66957ad969c9aee335219888d26ac0ad4c52b58212643afc24c9e259bd672b23282c4cc0a7231495284ad2d582bbad2828b4aaa82932bf59c6c36c6288a9168d2d8f223aa3a828d378a0a35072b9692145458a832b5a8cb2c481132409632b36d7e22a51a3adb22c1c49d368ad2a4c58a8c58e9672b828314da2895f2f9670511a6d90658afc8a9629cad63626a2fa7c61a049da364594661a3427d526092b5aa42db2568d9312cd254866a4cd2baca82992c5f6162b514d469632d14795a766d8b636ee64ad7b36f0e4ad3b36c5b2fc16273f) (k 8 15 0x17757db6972bf571256dd1c7726282a5a90a82a905dd1d77bdabed59970d097868b312570c34db57ca93168e36cc52cd25828599dd5f314978ecacb39b62028aaa27795915486ae4ad314868f3b2ee62986334b590a4afb07728c8f2b8de2a6be0ae62986478ceb314170c344cd9a62a0aa936e8e2a4af9070d2ccdbab8812cc6db84a9066618a6afa352f1b04ba6290ddc6f5986299b2b4d52146d524e5314d46a93240952a0c868f0b)))))))))
(br 99
(br 115
(br 88 (k 6 12 0x4cd114344c596359171711a8cc6c67c4c1f68ba36afa5d312cd1e1cc8f13e9e5357d5067e175474459f27) (k 8 20 0x5b97e59b049f284ad2e42b512505214c4c22b4adcc49a9ecd456a7a66942a0d6432e4e8ba260cb93ab699a2e8da7ac115560a0466a7a96a1a89d052519a54c85319a8c1b29d445d8238a6286a4b4d122c08e2a8a620febf24298aa49890296ab4b99a90d25a6697335be8484b34c54d5495a89134b54549db889aaa49d2e4b5b2a342551a177274cd373ed1346d152668acc55a2a5254e8ad50a7a27ca6a2aa92fcc32ed9a0be4bd34cf2cd731104baa6368ca5a89a4a44cb35c91b4b5132cd6b05))
(br 130
(br 159 (k 8 18 0x15aa9a828ea648d24640ac42e646b730c5697b5885dac44b976d122aad5b846a4531344b162a6a2be6297eb136c9badc6d97cd730cb62d4d11224eb14a94d42a1c5412b535165268729eb4448b1461aa4461624556ab72a5351622db146244ca3a6e7317c58952c335c7f2d0b3a489f55c8133cc323535568c54d65a4e825d6f4551a56a9a9ed2448a832d5a89d9465da7cc3688c520562690fa4890258848aa4a34a8a92ecb72cca368854a55722a53a1ec8d16eb133d63629dc4dd3b4e53d4d48d8d89733e5a16ebdc4cb39589593aa92ec46a5b494e49ccd646264c32a6ad2549d234b913e228a246902a8aa62a2349bade3aa1) (br 107 (k 6 13 0x8aabaaac6d4748c2d4adabcad4f2573724626aad274b59b9fc91a8e46d114966e89d44a7a8e9bd7c5092719) (k 8 18 0x549635b36d154945ef367dabeabcac5bd152d91639b26c3c8c92a469cc6c0dead27622349433315388a92658a7ad625aaa9eedec9a66abcacfb46eb62db1d4d51944e9a32c55d3b4f89fc79775fabf671335469e55ebf492732b1962dc4597265a7eae2b68a8dcd6462476f58d1b27254d3c56e3691afd661164fac4a907349962968d250a34509f455eba3165aa9a742672b888a925d424ad5b96ab59e26b2344ca9a5a92a333398cdc998b33272325d53c78b32db23b793b25a8896f5a55d56e765f58d41af92b4953346d1309e8db6e99b26178e6b7c8c88b5eafa465fa78c546487234255714651a2badd4154cde0f64795d4cb145ac648cae2ad8d28d4d462b6c4ba365252b91a4d7e2beb91269694234a345c96254b14504692c62250a5aa9ab59f47)))
(br 90
(br 112 (k 8 15 0x14d2349aae6afcf5450cd4c8cd4a93a53535334d33b14e5b98623d524e93e1665fa5ca72748ba7cd229c619bd4f4fcbf1864ba7c2a23c9f30c971189f12e3c9224553d4f9a46213a692a49f1f8b730cb12fc56d2e8f11a5f92ea92dcb4afac6a192b46d5f2266f27e6e57c9fab88ba7692cf69e2cc9709f4f2264b8e66f1628fa39158384c9223c9ec571824aa3496d044198a4ab1e3d9667f316a38d6959b68d96227d3c46b36bba8258a3e4e930faa6889a3293a5c4ba674d163232ce5a24e8da5d4d2cd079e834aca2ba4c91a649f668a913f2d464bf48e2aa1) (br 70 (k 8 17 0x24842b089528912228e22c922549a290d3422643350739d9f6534952a4976188b25db6545414c8c30734a92e23d522551993cb5625b0493353d0a2389a260d25999a93b86a2a484c112e39a4e66d05150c13366a8ad965a2b497137b5a6a91af6ad9f69da7c144c1358962d88327df6b7a69a49a94f23e4e8387d30495465b929aaf8fe5f9a75a1b53e4deee34441304916872a49d254dd2d1a290982cc97335c48b9244549125ccd4c1be9254dc23d0d5f5a260a424853f35b880d31768aa290cd507b28b327449d139aa5a869449a8b2b8952868843992ec117e4793f21a084792e1f97e732456293) (k 8 18 0x54491122cb4049321aa112b27ecaa7b3b24ccb8698aa2d04499977122a92d949e89fa46b4eb4751745babe27fb54dd5593a8654e334d0a9a3c9f2fe9b9532a54854e8581a6e2493df44aa868c8c550d196887da2f2354d944fe4e8b91349d43a68d74ed065a23c99274c34f49f923a386052b3f614a954cd1a6953accb424f4d96d249fa6e91b2c939293f4650708abeae2a6dfc25e54ca8d53d86ac43c9125b9b61ae8f0fe9f36cb7508a12dcb6658afd047b27d264849394154c9f668abd049f398bf5c907454454ba5b8968f61a842247b66972930331ec574b8a9b36e6cb4c82dcfe832cc891ec5097644b6c8b29c5da2a9eaa6485f69f16649e9e4fa4c31490e659a3328a8caa14855a545210fb908e28ae667a12d3d86a64d335)))
(br 98
(br 125 (k 7 16 0x264b151c4dd074cd278e8b1ac9274fe825466b3b093ced078ea838113b9aa8258dcca3a7e83d943466aa0963571762a59e2dcbb2ccde3fa7e5f9dc526468ca4ea08b4ab7371632741e3a9acb4378569625496ecf48cb39b9234b60e33e8f11) (k 8 17 0x569bc7f22e8f091569264eb3c32e6e67a7c58a824de3a9acfc24499599824e91d5b93e4d51156962344c48822892258c74305462cd3a0f5624fb845196256c4422ab4b12aea8d825693e88cd65a4d49d1464f95a4e99b2da09353352516e709623049f9a93188cb66e8d15a9693a5ca3a7083484b1a52648acc952645065aad1c2ada8cb9469e423a995b94633d665484892a2791e49ac4c10d23b89e47a8c49a7c9d2a506264cb24c4c99eb320cde24ca09b6b711e67accb146c644ae32888b7aeec9a9288a672b9b8a4d1e464ed7f67d6356c9dd752b2d2ada47478d923276b997788cdece246adcec5f58c8da56c9aeeb1a6737af888cad3348c4d64737ab8a491195cdcabc8d33a78669a4469324e93e58a4c4b62b118b858cb45896c589de7ebf))
(br 102
(br 125 (k 6 11 0x9511e46a848ea2250ab488aa45197e27b074de2220ea3c449a348ee11e5f8ff354f51d59461a55429911a4d566223355455a187111d4baaab4126a8d26552cf) (br 95 (k 7 14 0x45446acc45542972244dd3b46c6946a8c8e91ab92745491a594b28d3436448d9a9358e898a47354451d129654f48a147354451d2364a4fe2a991464b89ba7e7b595412355228cbb4c89186a46d544523ab2cd446c5542e111a2369da5696a47352291735e2a46e4a9f) (k 8 16 0x1595ad472a29e913350944ca23651664508d386aa6513a950a92ecb32b4b99a8aa1ae6f33ca0a3a7f27c446a235e7a45508ca1c31d4a89332c3f9521fdc24f8e12a52a384caa1aa84aa84a330c2554288aa51a92cdc50834a22a18e254a85861fca94f8888eaa928d2609f5491527d7659a84438ca4993e5094625d669d70870aa4ad418972a4a128c1fc8f5992e2cd3a509469314154b3c50a7c445525093ec346cb42353233c224b949a228d08d35d0747a7e8354846aa53e26acf27c46a7e6793ea95088d9174f0b645dbc22d1ba7a853f11acf25d664444d51d4554288a6450a7d5a22a9aa8422a7f25c8f50a647b21c3fa7d7723)))
(br 86 (br 134 (k 5 9 0x5493f51d0746cec5248344eaa235419aa2aa10b134942bf11506950a02759a9632d) (br 138 (k 7 15 0x994449d9328e8a91862d8d291b05351029196e34a45319692d88a344c4912ec9f33e5a9708196848d5fa4b5a40c74d2292b0b5b1d23ad6a05b9aa92dac95327d2313e43986a8ae6692d2dca34b9abeb4a066a4b62263cb321d32a12e21033550ab24c92733d4f20f2d8e82e69ebb9869da670788bec28532bf) (br 150 (k 8 17 0x2431d142209218ea342064e25d6e46ac430e22c49024456233cb1234b7aba3ed2e5da66b72f235cc158b2f278e949344a9acd5449c619fc55aa824d549146952650fb083348ba3a90e975b888bec973f95220439916b1505111a51a9505091a5b93e754442ed864f9a76a102348d455142284c14b9115497675d089511250a4e5d9f688b0c548e64ba4e88b3c9fc6875142c48d32114391186c13443ac46f21d4811cc50b0c50b3c2211288b0c9f1c9a120434c859144468442349a1aca424089f33e22750d2c8ab289268b730c9f1344518220e24390b71fd425fa047d9864f9a6033517e23ab727d114b8b72fd76222755496345) (k 7 18 0x1452fcb79432deaeadd3526b277d87d14fbaa6b6f5751a5fcec50d59615454d52e468a2add43235357d97f111765655f507022224e8da40b5aaecdd3b5246793e1508d2dc76c2a868b8d44ae6e41ab69da93232feaa17755228ca2ed5d445010dad2d266aa1)))) (br 134 (k 8 17 0x1151cc650935196e2bb551153545542c1494285c20c24bb051aa2883285192fd598aa4a9d050b4b354952d46b443124ed498a94992aca21cd79ac8c8a8d19acb42866b1905b2dc93aa8879ad051aa903ba355299096926970934199719284bf25a464ee499428d3288d92ac42fca158932708aa8aa4a18229cb727d524ccd4232a317e96a85824c953154951a7d13a9a835d1aa911ad12c646234fa0a14eb855914235d1ab14d65a75035d268d5493e4e849a349f588a911ac15084393e58a846932d2e162a90fec1173478df478c88c854d951ab15644693e34cd65a95) (k 8 17 0x384bf2e4658ccb0aae95562688bb142246a72ec872c5a255485c2344bf3048a5cd547d9271e48d13d6f2ec97223411632d3eeaa751624986f25c795b8c13f888a5c504cb4e5424be1565709171a258c9d378ca544b4cb4452e7d97e8cd1432d654456235da3250d74e8fa11d9193ee1508445350c388cb52aa94682a6e150a76327d97e05bcb4cb4aa5ca112753ca14a9b667becbf1521672d48c7724ca14652a8d12d46a325fb8489a33356088d474fb1428e9329d2fd7315))))))))
(br 93
(br 115
(k 6 13 0x4d53349c48d194f92d574ad27552576422432314690c9d662469acfd4753e1ad51354f95259afcc10954c9374f9234d55186b349fade37abec3)
(br 95
(k 7 12 0x4346d967470c6a70c1316336709096a54d9d773390e4bc8c62a6a869533315286a429989d8e6a7c8ece7d862ced4f8d847676a7d9f0e21b233ec4950d9dc6e8e3ec5b1dccb4b43bd8d1b4bcfcb3966334a167ccb53e7e33443cd5214fc889426aa7ca98d8b352454967670c74b7fa6737)
(br 127 (br 101 (k 4 7 0xc519a8698252a846a9325894ab524705) (br 136 (k 5 11 0xd1668d154c6f629b7331a27082ce6a92c85874cd9a2acb362cdd3b19a92a5a6d98b27) (br 80 (k 6 12 0x2c49f2d50520ac338429aa0c850d5a93a52a3a82b6c25532619561667f4354a3851e3853ecd14ac1) (k 8 20 0x7dc752520eb54146aa0a92a1a8e9822959a62c8c9c90d91aa71924e9aa6698a42137599a31d485f6a091d3346a9a2668b32da5e4648d33435214c52516d5648e0b490cd908c53055248e1a09ad5314c12c5664fdb619a619b6971c27946458ad458aad05c7859a3292a433727f2313f7d92e5ac9f56162fb16e97162b541427dc28e90258a0a850389a9c24da5c6f18261a9c91a7cb70a8aea429fbec4e9c26096256a5d051aa70a0a58ad46daac4618a6099afb1aa609223e95a66a5c6f1c24a962b54148e98a44a0240a7a58a0a85188afa5d4741d4b0e14b8ce2ac671be8f3f1aa43957232dc2d5526dc9c7e19a4ac846a90e6298258acc9f26660b6cd248466c344391e5baa44ba0e93b6c25daa6d8d536d62b32dcb44ea5a9ea1a4dc4c9628f0856a94aa70d29f1a252add6a35492b152d36ca6a7a4ec660b3b)))) (br 131 (br 80 (k 5 11 0x58a824cad49d294ad4542651e2467f484b526d3ecd0ad2d4d14794e2d53ec314ec1) (br 157 (k 4 5 0x4d4d14342cd1e5393eb5) (k 8 20 0x90cdcaa8a23cc8cfb1aa9ea2a58a6ab550427c91a86a7afeb7a663ee7f659a96248d2745519ac8ab4dcfb4663a21c8f4fe8e23d3f2469ba7f1e47547c08db1b68f28f3fb9a147da7e1aa66cdd4148cfba49dc0fe4393ed55048127f1d55846586b1a4e4d90e3f93ad51aa4eb3426daa913045bab52e24268cd48cb5453e6a90c75f61566193ed55a8d51b6b52b50d58cb4474b15684faad9a619b609f55cd4b336d8b11))) (k 7 15 0x196a94849196a92a3a25d3f2852356b44c10ad6893ec50db539160f652ad46d9bc5addc344c66d8eeb73f8458a16d9a27faf86d9a2599fcfba785296eb53ecbe12a4dad67e1a262add1e4383b9667f0d56d8c368d7c6a93261a3c6d8b568add2f27)))))
(br 102
(br 115
(k 7 17 0x478635eebea78995f8bfb3911266baa954c3549954cfc28cb58d8a32d52342e7e9f0a3988892ac9d4f68250515b8971506b21724cd5661d05653a931a693328d1b49e2214639a36bf2e4b546898a8ccb13abf2adaa5753d28499a4f4126691d64d54cc5c28250a0451174699ab124d6fab88bf254b92ad1ab293248e22146b92a4ab6ac84505024c88dab4cb2adab0d)
(br 95
(br 141 (k 7 14 0x5095b3542ce10ab96a9719ca39b88751d67a78a325e7e2350b445aeb307725e7e4d4b528c9da22c557c9fb850b9b8a342dae9f15b2b73735d3f9a89bcee4aa90a154897305c26bc34508ee49b02ab88598a54d949a95262d5cbfa7f49aaa224fc97b984cec69728c9ca8298d3ebe56d314466e21c549ce4717) (br 153 (k 8 15 0x50c55b842949d272ab05f559dcfe0fe5291a4e972814b8d71c281518509fc3b0ee5b0ee4b9acc61dc95d5c23cb926502cb36c5c53cd71ae773f877166a2a188b9fd6d0ef5126a7350cc64fc959971770c347d9964ecfb2ac7b284cb3f8a130ccb1dc7b20cab158992aca51b87d8f6770fc4d4b4a10c358d3f4ba9ecb218c3234ab2793735c1fd5b32d86972d88730c8d11acf08d888ee65a94e6264a523546a9) (k 8 19 0x246ff1738b99e7fa8e9b9371aa88a869bead9395a96ad896c5d4b4346b4acb61c24f9531717721e2f23659f75728e9ba176f11735a96858f6659f7632ae58e6e58ca4a5a42942ab1ed5b42e2e6b83b942548f685c5cd7bd92b4ed3735e9642ccb2167d9965f08c15b0c284cbbb90b32d874b0f6d7216599f7634b877247211662ccee549967f2185482faacc342cef174dcd719642d86b19ae972792b4dd5735c85a466ba5cce14a65aa50d45c3da7ce73f09be6c9baaf5b12d4c567ab95fa7b0e5a4c14c5779bab76b2af7b8b92555e7622f5f4b4889aaafcde567da161ae384a9545359bcad3b3ed0ba58969435b0ee4f952ab2d63d9ac96a8ea0a3b2b3ecb1a9e508bb9dd479dc2e7ea3)))
(br 103 (k 7 16 0x11d222a4cd5651824523ab29945a51699a425493e3f8b32a4c15184fae4a3142a930428552ad4bcdc20e276959fe4e45a34469e56621aa16098a56906182a927ca315234ab52f2d09b4f90d27d5a4452d2848d5494a4345093652aa58262822d1ab3a432708b50cfc35cb650c6c6759c8c608888ee50a5c8d9429b1218d8fe9323d521114b94b49ae4a5315160ae238cf3f51c4d4ce249474dcb690c6d66fb) (br 107 (k 7 13 0x27cd512e93142a313f2309fa4a2227e5a12f274989f9fe46d3e9744493918a7c9c973fc9f50acca0a5a8e89f889112e84f9a481508f2284954c8908d24a8f32d6aab455d6f58d2e53e4e0be7fa349751b04a0a42348969d53e1444fb550a2151a50890a144d93e4aa8532b51fe55cb512e3b85f5996c4799e96484ad2ae4910a1fad67e284b52b6660aa5acd46a96a4caa4349fe42a3546ab) (br 131 (k 8 14 0x2d48d05ab54fe378eeff0811bdaa49cff26d1a971c24ba1c93a228ba462d51e43a944748aa2254a948d7d9424c89723d6a96a8c4b8b551a469f11144d1e4f91362cff0b33f9657f93f572976f4b896c4d472b6a9c5d7b5184da2626b2118b1d45dfe7f0fe218ce5096a8f11d7f8774fa8c45d375252d475fe89936979f88f1162fbfd3f10e6f1dc68a1a2148f8ba7e3b9fc1fc8f8b8eea989b9fa5e66ab02ac7b56e5a9b9217dcfd2e1354746f23df6974ee4e25c27f2d4baac774de6626e939bcfb4393725d3ec3) (br 79 (k 7 14 0x28490cb4b59b8338af23ab8ef3f1cc5586b59ac6aba5c9fa3a92a569da8c226abb1af661842cbe659862b5bc6590c1fd3755ab63da17634b84baaccb458e610aab126958a996ad42b73f9689a1f8ee49a233751837abeb5131a4a233748e3717) (br 147 (k 7 16 0x2ae4996623d3f65ad4519972d1972316a0f77b1ac5853daba7e9bbecb9a86d5aae29493b1886bdced2b3f8fb48ca14386f16c8f2848305721d6660a3449932528deb5518b92d427ed548caba8e937d8b9d5d4764d632d8d695acd2e3ecb52842d4d1b26c1acdf6458f62852d4465697618529a24aad596ff) (br 71 (k 6 11 0x16a5094ac32a4ad15626ca95ab2cb328d1b11732ca33ee7e9189f9871759d160ee2ccab30d2b969433f4b96751d3b48e962d4c50975594a5ab0e66ff) (br 67 (k 5 9 0xad55966519fc525563ed7b4ed2b518a915a8b18252a8c55a5e6665bfd1b) (k 8 18 0xb32168db0c16c8b4cd0b558a54dd86518ab30d0bb183baad5b1c2cb42e7e8d97c12a68ad4933049d2e4ad2f95659dbc1de7e44c9b17d4613689cfd962aca52d49b6193c2556a609564b4b5111214a52d536ab61848d2bbfd5c91cfd667f27e659664ccb3b7a366f222918428ab509973f27f5752c55cce6e050acc8b9b9973f0a1215562bccc8e15a629a245aac55ab6b324cbd956a38b8a92d444a844292312abfc5eae11ca1cac27a5a7eab1172066ed792bbf9062fa8c1aafb0b6b0d6ca4aae460abadb3723a1a8e5ad5b8b88e8908daaba34952b69269214a19f8fb4ad46b34b8a324c5c92a51a5c5a942c332cce1665198665cfcada66519271719d7b5bd4b15659946a5a5cde19660a9a52966ab166a1121abbec529323047d55942518ab5c87da573f22eb5a6e484d551df75759a5ceeff))))))))))
(br 96
(br 115
(k 7 20 0x2cc5b89fcb55d2b53d61997350755f55d2b53d9a8e43ea828a9144f47d9a9865126b7126b59594157174087f4fd65909744b50245966b8ab26953432e7e598be5fac48ba868c96e49c8b65952a50a32e4a19aacacf)
(br 98 (k 7 17 0xdb2a49532c3fdb66892a5499614b174dc8bacc9b41c234a555adccb33e7e384a5ab90732ccf24cbf254a92ce967f0d14acdb2cc55a6e3bcfd6e272ae8ee49a2ab78b9192cc5596b172a5fe069468f6b32a57e1a236a34bf2a59ea30e14694a06924d19518e68d0fe49a0c4a9a2b55b8851dc834389334523464a967c9c0fe51acc5296a5993adb2a57f1b0a52e4b13eca967a2e8b) (br 134 (br 141 (k 5 9 0x41cd4e14057f1729c9a9622fd358e95551535a093b8cb3c234953b92352d0a8c96ad7) (br 81 (k 5 13 0xb517e5acec29654a2a1fcd51a269624553570cb45292a770bf8ba7689a5644e96930cf2fd1aa1) (br 75 (k 8 18 0x2f8a13fc5d670fe5bd5d4735c96a42918b526b2d2a53999bfc0bf336d996a39aebf1337fa564cd23a3a26cf22e4cebe6b83853596a73337f8cb35d7e67eac70aee48ecaa98ae589652c78633d1648cb5464a132d2d99e7c28eb5cb4a17f896a328ba46ffab891b6ccb35d7e51d2b44d9f930fe2792d2852b7f8d75f8ff51d1367e1c36ccb8b8b1958b296270cb549284cb99a276f08cabf3354e2e5f99e1632d485196b88ccce8e232a0a3a9c97f17a1a0e89d8c38535969425a8a1a097e45d16384d12dd075586b99f2d2d4a1ad91d959973f12d485234ad734fdfe898934ad134fdae35cb329c9faae0f4b) (k 8 18 0x6794a61a346899659a84ab2566ba2e65afcb50a12d5fe8392da78bf33cffab8a11bccf2fccb106c39f87732ca1214559844690252aa4409c235d5fa6c55393f853afcab284ad1b8295b6568f6359fc830509cdb6b730ca72accb2184b5415b90e61a3519284b52fc6795a4d9966190a308a5548c38aa727f2d8e12c4399528d08da6a6b151946d11a7d214952d4cf3310636cc332c932cca70b55b95a5994e49b5cbf3fd2c7f94e27f234b5196782ce5a8d1bcb56b849b5e968b)))) (br 138 (k 7 17 0x2845396eb5059b0cb74b9428c96a9522e43828a2ec4aca95274142955b927230d242ad5196b8ab12a89ad5198389d2b57e26aad67a3467a0e538db5f8bf48ccb30e2ea51b612d9fb6e0e53a9e49c6f4cd2320c59a85ae3ed2d2b59e36cad57d7e20f2d8bc742d5ae5389ecb5238b8b54660e22ea535d7ee1) (br 90 (k 7 16 0xdba0d252105b93682135b649a54d124268d946d8bf146a5ace4214e5face922fcb7368d73fca745b84939465397e10a954b916b10c324c6dbfd2e3fe4e136db2acc3838d101a5122d6888a8d1b49530d6e0d21f90a8d2ddae538db5f89336c6d2cc9570868cf49ed348d1b43fd2e53a2d4b35) (k 8 16 0x15290a34e1312acd5445ac470a2668d1425dc2851a24ec68a84ea484d1196b29851b52196a760ead1575211a542284ab2fc8b554e93b344385b6599a29da288b2cca11568b9b6598bf2ac3faf7a5655029d429735953b4b43864240a141d5494b5a24590242ab51b1d16212d6b90e8d20c970cb4b90650a763a950bf2ad264288b50a761264b9c2d729c204eacf2fc4b8444a8cf30cab3a8e4559862a59e2fb4155792890cf3a8549d5124ae346b99e49d8779312618d30196cd465850a467db3c7dd3d3f2665192e2864eb727e93c1c50a4e99b1a4e996ff6893b2849332d2a19ea7c9c93c1d3f232ff27e7fa36bf6d8cb26651c646da3651afe2ea5))))))
(br 81
(br 90 (br 115 (k 0 0 0x0) (k 8 20 0x9f95244ad22c60e4062b2d20e8a96c83a2a7f952a11ae4648ba428ca4e52d1949cd34d16234e557d1695ba4f59968a6ab3272b242b5e4a45c4ba7e47c9cd72148b94e5b9564d9af7d25b0d9a94d4f4ad27e3fa9e3791e45d3e538975ba4f2d12d215ae5bc95c226f1749d252dd4a0b789a328db5e0ad12e42b27f1bd5f3492626e7f15249a5c59a9dfe4f886d55371c2399372d12d4b96c9b89690ad136c9facd2e7f9a62e4fd4b4155f53c3a8f6449622cc974e52734a2b2d2b29a93536c4dbfc45a3e5a5b1b67f8892cd159692dbe826b44e14051a3e8b14861a856bb5445c8f2a4b37f8498df173fd3e12796a773f25a49c1d155bb14485aa2e44d5053fd0ad74f8528e28528566548829329f2a58abf)) (k 7 13 0x589f6d54350511124e0a4452e50b3cab10567ab4559b652a2a8692a11a8cc35aeb72e42360a8694a13ead6bafc20b3b5b47d97e8aa4a82c44853e882ced655248524c4dae8ff0f30733cbf96867c14bf56b146a8fe4797ee7))
(br 78
(k 8 19 0x50956b72fcc532ce707720d7e50996234a15b936539ce2fca71aeb732ce73f8b72ac8bb2ce727858afce732ca09625091ab726c33d6e5f996739fcb62dc9b484e7196739a26a98a7f33ccc4394e184599629fbec8d2859e8b9ae73a2c21abf2b4b167966235215c9c26b81d56252c35112b5a211ecf2b5aa2fc9b22a969aa90c5d9673a5c35e2a234fb2b4cb6a98a73c9c25c469425f8ce4bd1d4f678d59b94e8ba4e17f0d2b515494a16b9cf1b16e49c1c45924642d516622e8d2c48f2d89f538b183a4ed12fcc5968bf12196b5470ab24ca0ac53491b12f272fcb74984bc5cb714e5b8d53fa0aff2fd9641468a2ae1509ceb5)
(br 75
(br 90
(br 115 (k 3 4 0x484b335c9f) (br 101 (k 6 10 0x6a9265b94a4cc9c54a1a6892b3f08f2a461cfdaa26f3f5288b164db2a5324f5154b64e17eaf1727e54a6ebf) (br 73 (k 6 13 0xd11bcff22e3ed2b7facc16692962ff4ad1768aac9f22e83a4eb72e4378fe49d577fa2e4fb6c0a7abc5db6bf) (br 80 (k 6 12 0x7151cff29c484b1a68418ff45967359ea5a3fe0a2fd0786b0c59952415150e14596658cf586d708f5883a90b3d1f4ad4b66a35cff82a1ad10bf4c94ab9) (br 150 (k 8 16 0x434952a60e4fb0c1f7079fac64fa96b329ca0ab26a8b1548c3afa32485699ac5c6a94e58c9c11ec329e2e7fb84242694d90659b6c2bf0d2a6824066a489c2829621636921ab092270a344ad49a092270a4235232a1a6e95d4c9ac9daad706b1ecfb4f8273fd665486b9fe42a347f9ae7b27db6bf27e16c9b61adc03f468f73f55dae51c7b0fc8f1bd17559662c53d45d3e2ce6e11f3355d37539594d4e14156e3546a9345ba24b18389aaf29e9c28d11a47ac64ed1) (br 171 (k 7 12 0xa9cd436cb33fa7ed51356ba4e8bb0cb70db469f6bf155344759a9628a9355644066b6551436c544d5ae7fc16da294fa172389a280cd5052c67a2cc9f2aca74fd0709ada48d54daad70fe46a6abf8695a85) (br 164 (k 8 20 0x26aa28918a82eb5e0b6d1b668cf45fc34ad27a83a8e1aeb39b9074f94e29a56b564e27eafb55375062e41d864d515434db5b86da1b3f45d375f9a457e4e8d92735cb79f8d14797f731ae4797e4353d22699b5cbf41cb79f8d742cb74dd07a58bf36cd14dca728ed78d81c82a820d134986b9c9d1baf95f278db35627b5cb79f89fb5d0745d3e21b3f45d375f8548394e35d4d4f66e9389f2acdb8b96e5c98635d375f88c688c32e48bb467a1769a0d2d12fd153555a45cb72fe1a311175393e559b636e4e1b73f1bc9f23d5f6b93749c58c1d865b94b5f9723f05990656b55ae1fd075393e3549f8b89549d076196e4f439a34fb5f9350b91c9b62edb46d9a33d26b0d2b50a4d099a35694f67e5c923838d530e6e35cc336e4e0d29bb0cdb3462e5b97e5b) (k 5 9 0x2fcb90d14066a8c8bf92a0a4d62a8d242809a258a0b3d))))))))
(k 8 18 0x1c2c32e4cb058cb4a1385866584cc914865ac32dcd1236958f6bf24d1b0d172539966d8619665c97e771864f96e59a8e539725f9b71124d1b051864f9564353749441c157e41572709a22fcaecdd1749d962350588926a50752349924d9e5997270886adda2ad045eaeff1ae7f27d865396d5754d679568684f3fc8f5988696757514915894729cff2ae5ca468dc5eca1f695a4e8b88b1ec9b16dfe35d173f8fb4fb0c4951249d36539373bb3cab27e7f91eb32b65a19e93a0e7fae47f2cd262da2eaba96a1acf2ac61a465593e47c5d96d50ab4ccb96594e569665888da673f619aee7))
(br 72
(br 84 (k 8 19 0x8d0d59696c5f98a77186569565999e6297e3ea1482a1aa132ce70a55f9cea7ade9f865ac47b354e71f73f4788d67856a1a8520a46c445b98a77284cb39cfe14e83907224d56b9ce7f0a7429423bbfc4d94ecf15856afcab284e71b873afd4f4fc5bbfccf0c51f4ad4350a268ee50996739fc860c59691a3e95a86a144694b1114a8698a7732ce7278e732cb70f66a99673a3c9b10d618f66a8cf2ad1a739fcb62d467c14658dad50bf968dac539c8cc34cf3311e3b90e538c3314cb9b8b52e4b36b88d2859e8b8cf1dca132e7e73a2c6a98a92a320feb729c8f3fd6a7d9420fecb35cb373c9c5f8a23a94a888e18a9aa35c7d5b64a1dc7f21c8f16d2848d67a7ca78285ab5d19869cf1b) (k 7 17 0x11570a0a6acb5574ec6ba0e5fa14a132ce70ff3f8d529505688a5264b18692a73ccc538a743458966539365a25a869a46235c8f2d9424999673a2c6191a4c859c954a589211aedb6a9cf271b604fd25739fa669cc8d0b4dcc7d1c91a8f5720aa16ba2e939cf1b))
(br 69
(k 8 18 0x3b92a8d20cab619625c88365b547d12d41d1928586679970d1f655a946194e5cab467b14619961f54d4b42ba359e33d0e4787f21d3e166cf32d4f0513f13d8659b9c4fd276198a689564b4e1354d12ccab1967f7f87f23c9694253d2149c9c3fcdc42869464ab96c5c9692693942ff0be3fa2e7fb6cb914f23c7f93a6e48d057fb2d4e06b6d987074dca746c46d865c9aa49c5d3e20a8d4f459a7e9ba0a2345d1b50d3494d434ad1886923ca727eb32684d9b6559a4b74922a429fe2dd5c485019a9c28288ab84b2af321112b2d05aa2ac9f415a32d083a7cff619b65c8c34ca85ae434a72ad212cc9f35dceb5)
(br 63
(br 84
(br 141 (k 6 14 0x43acc4719d77052986bf27eaf3f166499420a167c14e1315255f93f3729c869a26ac5d2704cad51916a832fd0a50a22d713526505564a5574ad435864993e5a9aae7) (br 147 (k 6 15 0x111619c2679a2ad494d596a468d0e123cd52cca726e5a29d0a4987d65ad43fc8729d866d92d688c362bec3455a5aa84e7) (br 165 (k 5 12 0x19e62bfcbf1b63bb5ca6cdd0739c5b93e7f8cf9b82cd1a4197f2d52477102a16b8c5839cf3f) (br 171 (k 6 15 0x629dd8f36c62a1a6ac5c8ba6e6ba1b2b39c16655a346aa04831669526c9f9687fc1495354c53b8d733c4494abf3150a45495414b550996355cf3f) (br 177 (k 6 11 0xe720e771fe73e3c2b6558d6c35f98a5bc5c679fedb17e7f99e2fcab2956e2fdae8395b284cb44d259b850add0b44d37829f62ddcf3f) (br 183 (k 6 14 0x6b4acfb17e5b96c41cb72d88c829023120e3f1ae83a153b16a82a84cb1aae705fa3481414678fc82a165a20e5b1f685a490745e22344b5508a79d996355cf33) (k 8 17 0x17332ce74ecbbd145ba2e839ce6b93735d0745ce720e7392d284cb39f1bc31cea2ec473c8457ab08d39f627d8e7d5a72414e7c090739e8a1864dcb4a132ce7c68b54950d24655b54e79096c96a0a32e6e918d745d7e7d9ce730db2d4a76b936414ad688ad1ec9b679494dc8ba6f2d4453b618c32accf6a907629961aa65a775f4fdcf3314a6b9ce1ae4dcb53b20aa132ce7d588396f2d2845fceccb39cb61aa2ddc282cb477187111fe83cec678f65aa84cb39e679f14a739ae1dd3b1ae83a14a132ce7d58b745c9b41cd739c32ce7cf8cb39e8a494e790f6cb62dd452d53908c418c47717e854eca132ce7398504e146902629aa82cb45f9f66798a851b683a2f1108d8694a8298a7722a8696aa132c9fb9e67872be285118b8d7a7a0e45d21525ce1966899eb72564d8ee50b5c50c5c7dc1c6ab9e7f7b)))))))
(br 147 (k 6 11 0x354cb3151b0937f9b61551b539ae62942b31aa23cb724d1a4d4d552b444054d96926689c24ca54e7) (k 8 20 0x619a5652fd3b284cb39c8b91e5f9654b4a16ba0e73a1441d0a9d942659ce3d1122fd3741d0a9d9967393c839ce2dcbf32ce73990739f87b712a9d942658a72fcd741d0a73ccc26c959f9ce7db2a4167b3922e142d73ee7e839cf150ab16e9f26c959685ba0e5f9a485a4a762fd42659ce32c4d95665b445b936539969536ce799dbc8b97ea79ae83a6e73892d245ba0e3990542a728acb4a14eccb39e7f631866b97e7fa6e839ce48d134ac5fa0e739f7154e67f5720e4dcbf13e4ca9250b5c90a2662a2b079f9cf4b11719d375f91e17e50c5d4e524aaa83174dd7322a2dd5ca16b9cf1b)))
(br 141 (k 8 20 0x12735d1739c9b9ae5253735e7e73d1462a0a869ce6708929d7e73850b3cd745c8298a56a1a50afce736d5c3157e509ce568bf464a186ccc929aa73c844d8a55f89b4dcbf3b8294ad4357e4d926cf0bf24d9e1f89f4f438cf3148759d1e93a2e234832848f2fdae30c93355ce5b1371374f942675f91e1aa5c97e6dc5d4e27cbf23c8ba6fab14f4dd3e378d5a7c895f91e539342327e479365f8fc2fc464fcbf1f99c4f9664d8578f5cc4f9159f82153e449cd7f5715a9e8e18aa85ae36c2f91e59942abb5e4e26c7b20d4f17c49afc8f2d9ceb5) (br 66 (k 6 13 0xa732cbf36ce71064d91e29c831ce8f26e5a16252a3c9a2e8fa23d1a568bf32ccf86aa47d9428caae99a42738354c326536d72cc6d9ae5c9963995aa739d6b27) (k 8 20 0x354c539c14249b44a936c58b2d6e6196683825a16d136cb91aa2f91ecb5386f0fc5b17c4dcfc8f285576b9ceb511e7f99e9084156e4d9aa6598a8f18662bfc7d91acf08d384a110ed75694a2958abf39e660ff4dc96c9c9bd8da26298630d526dadc12d4da17276897265a9c538a79fe9b23c9530ca7968c358cff50b5ce714e6dafc9f5a8a739cbf1fe234fb6788694a629ce870ee9d99673a0ca75faa49fab8cb11e839ae65b449536c2dca74851e7f99e19e8f39ccb0e747afcc329c7fa0e66a927e96142d730c4b4cb23cad285a286adce72fc419426598612c6b9ad2b36ccb5b93673823d6a56adc9b35ccf39e4ea927e7e73))))))))))))))
(br 102
(br 138
(br 115
(k 7 14 0x31c99a2e89c850d27c6293685a4e8122e90a1a434ba3a9037d29e8b91793a4c9398b2318aa8898ae2b0d55692d4a14cd6453e6691a4e49ca4ab2a8aa49527e561532b46d27638bdccd2347d2790893a57495442fe9295a3eafccc619573d8bc449e8930e459d8ea4a2e6f48c95a7b11468ba1568d348ea1b4952234994d34609865f8a12ecc32d44c64ea8ab58e1769b42e1a31cc3234a898685ad656c9)
(br 125
(br 139 (k 7 16 0x53c771ab570acd24a33b935968620dd7730d421467739cfc518e71b04a8b92b49b559871f63c59952bf5beae292771565f95361c7c5293659986a14b67e0a9c7b5ebf5fd6f1bc50cfe3623c238ee5091ec393a5c28cb330e7e30c7f28cb3ab817c4fabab6a343c1c5089aa3aa132ec0ad647c453211aa9986a126a98c4592c7) (br 99 (k 7 12 0x9d28446aa4c327691a36b31428b2668dabc5a95a2355e619764b992297354752d9d88d32667071862a3355dd4f4c51a04aa34bf2d55e4ed21508ef354c8bb986a111a56d4f4c66b3b1467764cfc408af8e91d4d5324d5235351a1dca8a7e4eced9327) (k 8 15 0x16713557a9296a5c4aeee25690952afb392112b2a55f354bc7c1aaa9292b33b85e2bece25efe11aa8cac28b354455157c84618af1fc8a6aaa63f57116bb85e23ace2ce3fcaca98f91f5f0598af33b3eaebb91e256b3b3d5315f352cd0f4f0b38584991e9fa34a542ca4a424192ac39a88d30c59a969a19153c8952cac8d30c9912ba7b4e44a54b0cd44a9329a88f49c863b270c23c91d9cad24e56952481b88a2ccd4b888af2b4b52ec939359fb0c88a628eaacc915ecf1354455e518af5dd564391a11aaf3048f67a2e42444d50cf859aa3d8af61cd4a592f5304e1f9aaafcfc2866b21548af050d3d63438a6d24954795eb3a43270fe51cec4ee4e9aaae969493b9422955f3f59c1c4d446caf28eae4bacc26a929dd4aa99f9352ca4692561aa63ebf)))
(br 145
(k 7 14 0x8da67174bc9fa6690a2ed716665977271429686970a9ab2a3a4fb1c1be9e92b3c4fd7e27e972fc5fc6d338b892afe5e384c9286549c29acbcd59c24fa7b3f63864cb4a8956692671f24dae4945497f33152c767c34c50d74ae9e908aba9f434b53d5bc9ea5b1b14d9eaaea4cce2e53e4e29aa4cccbb8fc449299e29e92b1e5e93a3e4fcc749daf13)
(br 150
(br 136 (k 6 12 0x2b692b5c61c9c55d5b58d27a6aa29995f564c36667b1722e0f264956951c48bd6d6d32e9e16da7a3b074ed2ba1cd44958e4f62f53) (k 8 18 0x325350e129f354a58f270c94fd8e29ec79acbc4d56b14c6f20d8e6492e92b3c9fa6b1f25264957b5a4ad7067a5cd7142c094953d815b6a3176a85869e99d5c19f3330e6a9726aacc5d0222f35545434ed134be5226c97d0d351ae6797ec164813ea13258eabcbcabb0f1f0b32a4bfaca52a8c5dc30d1225196a192951c42bd865ad2566234c94c494992afab34912761c758e565525ad3313eb5027ec329349694a51a2a4b36a992a12663551d61495235439115761916998fa53d795acb6ccec2811565a9927112730d1a6a993511922355259b066a266d5040db4759aaac971aab516a29ea13066aa8ca4999865ab261a1669715664ac6a32da98ccc64b1e2f070c72fea64353f97899d252ba6895a0ec9b289598f4f256c34ce3a1932f49dc301))
(br 100
(br 165 (k 6 11 0x49d6f53c4054963cfc202a124d3b63cbc49cd74bd8e8f0c793a7e9708ba793292a66cf10d9799e9fa1688afc4c52fa78c79993b55d6b07) (br 170 (k 6 12 0x2372f4a5272d72125e8da664ce4381186484774351397a165358934d5cb589fc352150d9495a5249d892362ea9883a034d625655655334d245fa562d50d44d8f3b1435262ea6a7646e1a89a1693) (br 185 (k 5 9 0x227575bd2f19f272ec4ee4e8ba5ec72a69f91142c8f35d078b93f46e1a24b014444ec1d8f5f) (br 190 (k 6 13 0x33ca35bc339114593ac716b2717ebb101435075b51350c9aa4eae24eca2d67646cbb8f89ac5e235f) (br 195 (k 6 10 0x8b91686a573312fa892fa19c2c719f2725e8fa4ebb13b2867e436669391f33d168d9763846bc048d22f1141d8f5f) (br 200 (k 6 12 0x22e86d8d5124e5d9e46b98e67a2c90a1a9d0a335eae9fa9e4ee4e8f917839334959e1870d5f84ec1d014458f5f) (k 8 20 0x49c35d073f888c9d1e8f99e971335ed638ba16bf10751a665daac2c6b328cc335eae9fa9e4ecc393a5e4351323e3e4fc8b96aa7a8d27838ad2e4b3679574fc9746c4462e61a9eb35f9764d4e12aeb2a93010d2508eeba93b072a24ea3638712b2c458f5f1394c6ae4d565508d79da3e2cd174d62222c45b1cbb18f99131ab92688dd42fe425990786d8ed3af2ea0f24e9fc8f47ccf4b933494a52d4c34192f47d0d42d7e20ea34ccbb558999af574fd4f27661c9d2f21a8991e61c7c5c95a86966cf2ae9fa4f0727e4ba3653d66bf2eca4aca596224be0e86b1ebfa5176858cf4588bc9f324bccf2fec622e97b1cb3a88bfba855d2e998de8dc5d4f49d2f47c35eae93c1c59b3c51a36bf2ec93a2e97a1a83b1ebf9b)))))))
(br 95 (k 8 15 0x1aa9ae4470a6a792d4a49c2a12669299e61a9e6b95724cc78bc04a798e4cd1b8bc449fa9e8ba230b08d24a30aa69aac91770a3a294815c430e5e99a2ee1157a19c3298693f1871846f2d67ea79aeaf46e1755155b69066584b90ea7b0c65c5e162ae65c5e028fa237d0e150d5f187019799e6b95b2accb8ba3e888af25e17730bb31c86a43334d65e56ca35ed3331e2e8f917888af25e176916a92986998ab8e163cbcd78696735c9785a234b) (k 8 18 0x15725e1315659f9fabd7744ed62aea4cd5394c52fa78a9abc9799c1c4fca34ae9e9294999b5c49d5e6ba3641cd7418e1152a5564934b886abccb24d5644d2b21a85cbc89ab28092a63c9c4850157a7650b5c4ed575266a4f5574ed33b5c1e9659ca7a5ed718e6bc9c5aca526a52d2d5eccac70745f3613e61ca49356480a944860e8bb849fa1611aaf46eae26abbc4d594064e4d53949d3383d2f222ace1534d520e6ba2f6b20359129839ae93893a84cb3862ea50af32e4e93c384f899639aea101f92f4b8394b235ae2cc959389963abc2be4e8ba4c5798ecbbe889a02c72fa2592752ad70711ad70c797913254c7938af4eca16b92114fa8a422bd3b5272b3526b6b83d2ee6126e12655929a70a94254c7938a16b89aad6af2860f4bb48a4a7650b5c4d55f2731c97c1c5654a468af70a9b55afa3eb5)))))))
(br 141
(br 115 (k 7 17 0x3dcd53d4e49a9b42866a9ca25214b49a9aa9715b5166a2a48b2be5f31243773045fc8c2babd98a4a22d955e5259a84fabe5fa8cd78bc2c4bc89ad8bd325359fa470d12b13f5b6152e2a4c74ac9ec5e622fcbb436471104fa5d2f1eeb69d8a33258313) (br 134 (k 8 19 0x33cd71831f18e8f9356798247c63af4e115b1ccc12acd40c23caca60e35399aa5455c97678cf25d5e8bb568251c8723c9727c9acb51731eaaa10c7509af4b17633d2e4f8c79789f8b9ae13ebd294ad305072314696a460bd37a7e4c94a9b22c5f0e69f28dae28c9f47851c5d3f4b86bacc972955e4b63e2644c9c4a926a28912bd63ad428f3567a9e9fa5e4d63e8b94759d574bd3f63897276b1b1ebe12ecf858599765eb1c63cfd2f47dc2c90be48d2f30506a4a4a14aa4a0292b3c90cfc8894ab30a58887b5e943233055222e97acd1f3049d92e579864ed4f3068225cc14f6973f15953e2e8e8979fa5f237094b2cc8b92e25d062fcfcc112eafb3e16bf) (br 128 (br 139 (k 6 13 0x2d4d721cc327c85afc6497e31cbf13663a7e46554a7dd55d546820d5594a52d5c225c4f28d1abf31df618ee12350b9bcf442ce19b9f6a0c7425cbf63c63e05263b84e96651afc54b1c5aa7d7b25) (k 8 16 0x8ebec52ad52d166909529585653ba3af42be8eb324aa955e7ebf054987571dc875fa7c9712b4849fa893f4adc24b54554a17370a3a3aaec6a6e51d3727c972a67e0a35ed668d146ab90e4ba6c9527ca9a49474de42544a995b3c4bdf628a51acd31968b32556a32461a4ab3678af9f8cf5492d3252325a224a55aabd7b2716a49d6da093d594a0cb51d06d2fef69baae9996b5d59d7a548af1455aa4ab32969ba2ca2a5491a3a4da7ca99f891a6ca942e42d727a34a8a88975554b5246c2aba9893195cb464a23450cf96a467dc745ea3b259385797ab51d45ad145fa471d17a57c94a4abb2d708811d49699e91a5ebd44552c7)) (br 133 (k 6 13 0x11d2628ea9e88a3e33d1f9291fb994f4be9622f2547d11afafc6b92e5fa2ec905ec5d2792a3eb526a594bd8b9a233cd7122518b6bf146a2926978e8598973259e5fcd62337) (br 125 (k 8 18 0x11f0cf5167f3559d370abb3eb3a8b3f9aafcbe9922da70d5d4547d379aa5a47849d5d675fcbc9bc8c186a2cd67e91b1c6ccc36559f62d8158d7e2fd3f63c5c9f8958e633d1c871873725d9e5d825c3761eb6cfa4695c5d6f57c28a735ecfd1f5f89aa1407b33d1ea92586e61a4ebd19f2d638bba629f93f4c66b272fccf47d5f25135314c717eb7a5c9b8b83b90f6745e5e18a9ab3c8745c973866e14528d6660aeeaf48cc793c7415b5166acf18ebfa385159e98cd53d8f9311354b55262b3c9747e6e4c43157eb7cf498b3ebfabeb1cd62f11) (k 8 16 0x68e7e6493fa099e8f93f33e6f3516a64d149aca5310cf2258e60a6a90a632d097639276ba3e29e93b1d1f35d924853b96c949b92f1d093b3d5b9aa3a27cc753d2747c31d33549864d53d50b3e6e19f37a58a3cd54b2764d5492952133c9ad6e8b3714fa08b333e6f3d1319b9af1d5f93749d1f35c63afd3d64867cad4f44d3729e35d353466f5b24e9bcc65a28b49344a2c849b9333457b26dae67cf52d91c443864648d7e48d92a098a2eb3d4c5372629bd949513148d7ec59689892b2dae8bf263374b66b17))))))
(br 144
(br 115
(k 6 10 0x93a46bd0dac5957352d231caf30d9e15e67af58233c9f91c4cbb146579234fe864bd235c56524729b688fa26bd356a2355530d1765788d1d6d2c99511d70a08b93abc4a9275cb1ca330cbf67a4711)
(br 87
(br 125 (br 128 (k 5 7 0x16b4bc468fe54bfd2724a3fe9abea045164e5f98e679ff1d) (k 8 20 0x282a2d5d6f29aa293b9acfcbf2ae43cbc9aa8a9e93563eaa5167f2716a26d273791a348a6a5e6f7093209570d36d6061657424eb0b4d4f4854091f17b644734292a2656ba1134aaa5a5554b55ccf46d958d11a5aad33d1329791a4393f61c9c28a4e2ac995ab84c8aaa5ccc45e96a96d166b0731e554aaad6c2a5545a1a6a27295515359392733cbf85c744d527a694d5a52e679822a44a952c309eb0e6ab8a04cf047a366a93952bd0559036f6169a9e8b59ab844cd5747e6a9ea660e14dc7ae69e955a4c9e3aff11f4bace0378f97697ab8be5fab60dd9e5998e26b4326b1f25a9acce0f11)) (br 150 (k 7 17 0xbd5345e92ac133c274892069a5456db2837a8e7fa34d516d3feaa819484ed35655e99b2ed4b0c357742da955bcaca5555d94db45eb5d459ac1c286c34bd4b83c74a0aca3fd3b6a8d5948ab1fe9770c344d51d9f97b3fd3fab99e6b98e4d45ad2d1d4a60f1308d1443ff1228c95555169a2a5515b6ca348a1d350294897a5699a7ea2d0e3b010cf2cdfe50d4b44d475160f11) (br 160 (k 7 13 0x5b5450aba19c32f4eca19c32b0cfa3ccc49e6a29a9fc9d2f35d6a4fd7e25cc155c2d1d12b4b935b49126099e19e994a46aaa4e186a3aff15b304cf9aa9a8e9aa1324697a8924e6d13e975a89f9267fa5d1f30557130cf2ce6a4a97e35d5711) (br 95 (k 5 11 0x18355195c224cd73f9530d08da89530114b58e5e25cb55ae7f0b47d11) (br 90 (k 8 19 0x35cff31e85c9c83ab69f9725088d24d128320e80a1a22d6b4adfe6ba5c28f2729a6acfe267f84a91ebd35445a645966a7fa7e0e2f60286d2c2af3551c4c89534d560e5550d27d2eab16b2ca89a968fcd4a5ad6ad956ff83907434d73fd664d56b24d1347e9b9b24e2869fa9689a4ea2cd4a5967478385e93f072cd2b495fe26b0720e95c9e168fa022f61b910d52f602898b5d54ff83a4a2d7073fd1fa68ff2f61b8729a38912072b8a2cb31c4a16aa5211b071b4b311a47926895e825e6a94a8f0720eff47d0d4c84693238c1cff47dc37d24e554aad14aaaf2a2b47355ad4783852e6a94a7ea3c1cc727f278990727d254f4b37fa3e13ed52f602354bd86dcc389121c4ad13ea16a85b60e7fa3f3526b654c90d3fc83a0286a249ea4a8fa1a7fa657a28e9a8a238c1cff47dc369) (k 5 10 0x23b3f44d47b592f51c6f1427dae897db53199c1c4ce0e95a7e60bfc26b0725eba92a66d7))))))
(br 147
(k 8 15 0x1354f51d45d0b44465a028f9ae63865cd5458989733e2212ebb83cdc67ad212f5ea7725808679672551535888cf61cc3898a32cd2530e16176a5a6f331f5871669b95ac38398b42e2ec90a6a6aabcce0e4760288a2644d11a08c735e2f2326e52c9b27ebb30c8fa5e0e2e264a52ff25e021468f89a1642cff8b86f1ec54a6430e9fc1d23505368fa2e85a26bd6b95158c65cfc30cc95dac69fc1d172530163ad44997a29b49186518fa54af49ad5e0e48d1d80a1630d414ed0b8f849acc9b292c355cbd8b923286abc5d1d4058efb)
(br 99
(br 154 (k 7 15 0x63d234c4cf282ad88ed04d12d5969da4b3f1419fac7470972d4c92ca64a673f428cf30cada469fc4caea96aba278b35d454765a27ea2a5ab548cc95e896a7f1350c1cc5a262dab63d99717132c5a6214561b3f3f4c60e8ea76fb1694b9134cd9e598a13ecc95460f11) (br 112 (k 5 11 0x2fe7f3348c2667f134bd3747465a3b171664fa2f1116a648a92ce4707) (k 8 20 0x50af4b516a9910d51652a689fc357a22f0141d3b6493751525889fc4ca622d49924a9d284a316a50b0cb9898a8d34adca4b6e24b6a62aacf60e2552588a3a8d26619294cbd5751e1a8ea2e7d9450be399ae7f838955152588832d144e90b552552517aa0ad43a25ea09cd8b30caba669fddc97a2e99a7f1d4c4d74ec562cc9927cbd2e4fb2fc4aa841932f55d4786a2ea69f63260eb51c85ecbd574051d45c5ac1cfb24b11238bd25eaba8f0d475173ec3fc1d112a8a10bf2857ab53884f56a59c1d3b4451b4311345d0d3ed075e8fb234ea40932246bd1747528e9bc4d173ee8226f650bf9ba0ea3d148bc9622a9)))
(br 93
(k 7 14 0xb54dd1112e478873ec971aa88993513f8919f68f47d2f2264b9fc23d564b992870e643a7e6a1429f31897bec8748c4fd552d4fb61a3a2d5aa9727d370712f1fe1a7da02bf11f4b90e5f8509570751c2ae6a4d5326aa5c55932872fce21427d99307096a467dcd60ed399d771422d45b1bd233ecab9a89fa0f35b6cdc8716660a5cfe12f0d1694b84fa5d7759d47a69831f09f4b8f659c45c2ff)
(br 153
(br 75 (k 7 15 0x11111e5b49b62c874c557074dc25aab83c7c6089ea4a8fcd45c8fe869a351384a947556ff0b5304a12a5357fa7e1562da56ff8f888db5312a496ad4a118250b253783b0c4d4d24c90d446826aa3ad721a8ea2e2a48127622809f6bf09b4ac8b888ad305f698a3a2b4c32fe1acf22e98a02cb) (k 8 19 0x9d43afd0733cd718665a3c378a9679969b2ae43a6e7da228f8a94462e182918f6ab23ccf7f88ba229b22ebf6b83049d7f93643aaccf839fc33d362d49b61996274ad5f83bbfc8f2fd561f06ba6e8ba227d9fd7e222cf45d3641d562b1113fc70a02889ff3b4acfb5f9966192320cfb4d8ff23cbf558dc1fd2b1ecfb5f9866593f17f174ad56430cf4d9866583faa49d5f83bbfd564f0a11ed7e4788f47ccf32d362ac88afccf35c1dd315599f073f96c86a3abb9f655c877f9119ba3e3fd1126e2e26aa895a549568f1f69ba1e0e262ab354c926dae1530d25aa5a6e6095250c1d9ea303fdb5774c55650883a2e4389e1067f2f8de3baadfe0bd83a2e438eeff5193626a549470720ec326d1e26c2872d52d7783a62ab6b85ea0e7da3a88a6c46a8c46aa4b9142c3679968b))
(br 159
(br 75 (k 8 19 0x53480d547da2e5fb854325351282264cf7da6e5f94133d3745cbf29a4ca82fba49dc5aa6e6497e9196b56d2b42eae24b4b22f23e384dac6a29fe5f99f357d8fb2965fa467f9177dcd461a2e5fb84a599e5fc2f72355294773a384c92fd3748d4b1633fe6afbc78d54a4e15150d4951dc08c94dd4b48cff35cbf0e1b29325fa02fbb9929474fba4a148e8fb44e6a3ee86708a32cc9f1f71735ccf2fcee44c571867dc1d1d118cf4d45fd0ce1188a345cd733d6b1ae9b20e9b9ae91a26ab52c83a0267bed2b1f92916d5151d8395b899f73521b4323ae1348899fe7dcd46aaa49b2d1aaa1867c4d071ad4b5ae6a3555233d3641cbf859f6a112d83a8295a2e898a6b02a2d061618717384bf0ab61947077da6f1f08b10c735ed0b4062e45d234057ecb) (br 69 (k 7 14 0xb3264ab30ca59f62f4a15588baad1e1fd8620e7f5999645c7f32cde0aaab23c6b30c3f8d6a332ceeff47c32d6b4050b8b88ba3aff4066e435378f8ff44c2ae5a9bb0c898beb1a8e0e9f1f60cefb48eaebb86e3ba6ecf25a5999241883cd5432a5562d4d150525326964da56d7) (br 57 (k 5 15 0xbda271741cfe338eeff47cd709b5a90651a7c49592919f6cf30c3fa028b81be2ea37dafccb) (br 51 (k 6 13 0x4055723c9f44cff47c475fe809665f9f73708f5593f170c986a2e7fa26d702b10d835ed4b7fa26599364f9af0707d8da2faf455b249d97a7f7fa3e3249b6b88d4f8fb5f86f4959ea3) (br 39 (k 6 11 0xad558c35f9371727ccf19e5fcdc649065fb5c6bc1c20e7f7fa3e21717217074f8b3bec4b4dd3b17d7e4d4712a49b6b99ea3) (br 33 (k 6 11 0x8b956838eeff47c41cff5a9569f1f686afccf0ff9a952d71012fcfb47e6e42cfb44c8f0852f42755bfe2e0a97faac9f0fb1adfeb3838b52f4833248f33cb32fdae7f) (k 8 19 0x13745c7f8c6359364fc1cd7156619961f680c5d574dd7e45d1e4f99e839af63186598c64d9ae1f665956ff47ccf22ebf5dc5fcdd0735ec7ab1fe8b8475561d8c6298f6ff58d1326c9f838832fdaf7b1fe9b8b3839af4b1a27d97b22e7f1f6bd957071ddfe8f8b51c2312753e2830b22eb3aeefb4353b5f88b9ff351c4a926dae1bc9967a8c9ba0e6b8ab30ccb1929aa6ebf23c9f33d0735ec641cd7a5841cfeff23d1f141859f686a76bf1924db5ccf5187c17c6f7da7680a1a6b9fe838bf4f86f6789f33cc123e5fd5c809f68f97f371566196312d7730d7e4fc5c45d565193e4dc1c6497ed73f8ac4f936839ae2fd1735d0713e8b9ae83a74839aec11591f45c41b5c3edfe4da266bc1ef61666bc1e960fe388b570952ff47c55b5c3eeee6bafc5597e85a7c5fb3d4637)))))))
(br 165 (k 8 19 0xbf3fcd71ae5be0e1acfb4adfe9713e24695a5dfe838d733cbf156ae2b20e0d5549f65599685a5ce14e8ff33cbf2a8ff4dd4741e5a37095a5dfe4d50b6b8cf35cbf9b8b310b4ba7ccf8390c678a9b1e23af631a4695a5dfe42dae8396c304cf17795a5dfe859ae13e5f946ff35e6e27ccf8399c4ac4faf6a37f93542dae839cc42dae33c4faf631a4695a5dfe10b51a7c632cccf839fd2f011c5f55ac639a7c60b3e0e30e5e262abacf0b4750d4ad1329a4ca3a55e6a4bd1d969030722695cddae65888cb53d11a319073fd445e8eaa09024ca226a923bdaa2a91079ba4697cd4479264f92e65b85fe8b) (br 81 (br 183 (k 5 11 0x51d5b4ecfb47c8f97e67a0f371134ec877f8ff44d474ad2e9b9ae2ad374f9375f99f57) (k 8 19 0x13b47c33ab683cdcfb23e16d7fdad5b41e6e3fd5b7da5c17e67dad0720e8fa62fb56e6e9d9fc41d418fa6e47d3b4adaec799b16b8ba6efb4edfe2ac974f8ab1776062efb4dd3b4052b4450d5f89922d9f570fb9b8fb9d89ba269dbfd0735c4ba6e9f0bbb36b9c5df69ba7695afc45b3eafc3192559415a97e5ad9b4c47b2ad0756d2b9b8ff41d1f23cbf7dedc16b5ddfe8fbee6ead8ff42cfb9d8b5aa69ba269dbfcd710755a7c3fe2e6ba6e8fa56bf33eafab0ff2fccf9ba168990ba3a3e4dd1f3ed2e11f7dcdcfe35d8f27c9bafc51d5647d377dbfc45b3eaf9313756d3b4acfe2f4752648135552098ac32db2b0a42d44d555489c951d468cf4d88ba27574ec41eaea4a8a92cdeda22695bfc7da3b1741dc241e178721689ab69d94745e82aa89f3fccf256bf1fe5fdcc5f9ae67a5755ab88b9fe83a17574adf77b)) (k 7 17 0x2fec7987170bdc8d563599685a7d2b4dd4710b4fb5ca08549c2ab26ccb5ecd71af074ad0d9688baadf69bc7c83aa69b9f635a8e1c2595419a9a49b8cc5c92a8d5584dec6bd916d3aad3e47d372b68fa6e5b1664aaac4e5418ba6efb6195b6bbfc35888a6b1750c8b952ff48d017d99695afc25a8b8f8b6a3a86ad9362231f50df691a5680a1a32616cf))))))))))
(br 153
(br 150 (br 115 (k 0 0 0x0) (br 128 (k 5 12 0xc71c298cac6b8a0a52899f8f64fd2ead9830d12f5061b2317a27e97a8ae163c7507) (k 8 19 0x5f8a32fd0e4795e544a91925fd5c476785799f573b85d97e2b55661bfc7fabc6ab0f1f2aecf4b92b4ed2f0f697956254bd6096d495494ae7eff276cfa38bd48c70a92a0a5225d873f2b69fa472f33d8e2b69197e55af430aa238922d54a438982504c19ab25af0d12e6ba6e5ec74a4894981545aa64a5c64b1c6495691982d70cb4ad7ee1112255825470a91a7eff86a3b174c47fa2e12bb4bfcd745c95cdd2e1634bc5cd72beb635cd1574c298b1722f3798862cacc71524dc34a3a56ad8c9a7cd59e14198a1b1791c4430eabb3c54aa65ebfd3788a3efb14956d378b8c9594bd3543252a5e96a3258253d3b509a3351619aad6a48ff53ccf94a8f432a422dab5186a62053d163baaccf3252b352a49aaf43f97ad113b51cf62accfb29355b55126ca961c344f51e7fc5e2307))) (k 7 16 0x92a8a24ac70c392aeb2b19f3564943114a451692b3c8c4de2291c7450d3148e225aa3b1723a325234762f0113b5767aa29523255d88a6a4de53070bd8ea462baaf2ecc74ee0283bec0bb64d347b4c4cf48e22e7))
(br 156
(k 8 17 0x44d1723f414dd230fb4dcc935c4bb3e168f94932d1f4ddfe55627254c445d1341d6a4ad499b91731df622667b56470109dcd458d66a1bfd0b3451731df63ed4191c74a08de92a629492b2ee3e919f6e7186978839af3589a4612783cd53f8f92341e2e45cb34fdfe17a7d9a28b895a49793166a91c1c45cc79a8c745dc262c4ca0ac253e6a4de4e4fc91a1bfe3a24f135649f8ff35e4e63c5c49cc78bbee4a0715a92b4113a2852a12a4f97e891d66a811463456a4f49d508a15faf45a4951d4b561682be85ab0b415f6daa1823f95616f3416d4c12866ac916a3a8c1345539a91f4ed5b41e86a8ca4204a12453d9f85fa04912853db4ab62fd9ed5869414a470c4c94c9d2548c91c1e0226b1349d1f495233edcf2d)
(br 159
(br 150 (br 115 (k 4 6 0x48ec23895f34335a09230d) (br 128 (k 6 10 0x4a54138470952a1bfc5acbca0caca090226e9a64897246c74dd2f49dc313192a3a9a94c1c2bcd75591a4d9c238527a786f174ff5ac61aea831d) (k 8 19 0x5ec4dd86aea9e8ba831d0ab32e82a4c94b0a76be945346b2b2850b25592068245daa684b6ab6a7d046baae63d8435e9e61a2ec118ed10c3b089520d5ba09a2559a82859341564813543fd1f53e82609a3353889f2acbb32c5793f1f4ed2f1354a5495652e4fc5d36123a094260af49aa0428cb5a0942b0922d5548d151c495fe972f65f9971719697a7695a46c7708a7d5c97a56c7a1c35310d19a8d2a3e64e8497aaf65a09414e8ab25cc9bc86b98ea7cd49b386c2506920cf64a4635dff4118b494c64a604c13844b9aea298f412be7098b494c63b130a14f9a2183353162e31cd14ee4e0bccd52757ed2a4a52a112e579865eb0445ebeae986a198b8124eac929a4b444da8662a3f318e86aac37d50d65286c9276a2a9f351925866a68d64ac992a1d2440982508a1304d19a94f4f6872986c1c5a531282bf31e2efb))) (k 6 13 0x65c5d079ea8b010af32626808772159350cc72f5f69da3e9bc94858bb47ccb41d0b9ba471d03795e4d92e679973585a52928505464bcd5298fa46e7))
(br 162
(k 8 19 0x73a3a7da0e07daacc3839ae679929588857c452347d533522292accbd05ebed4188a02c713530e0e5e9f67086297b074a4d788b4455ce7899f68f8fb53d4788d4c80a3f2b15739e8218e83ad483a8e579aeab2fd7a47ce726d43071184e7a098335648ff1a261c1e2248d1f55c9731dc30d29685a566591144d079692b4a5351665ec451340459a56ff129546221871180b1d9244c94a6b0b41d015a91329ea0c464627a0c1a4a5ab32f5fe4d4ff4792e4d460bfd5e63c749ac2d3123a5498f017d9291419aa7a94c2d2526a959771f48cfb18e54c45cf27)
(br 165
(k 8 20 0x5e98f4150c052326a68a7a1615255f2b15ebd8098efb29a68857ad64a80c4c49531474979a99e5485aaa6af5e9a30b05cf069da7afb48e3a98c1c33e6aa68c7494cf53e6e14f6399f3519f2564a47110cf4d54d4c4a988a467d8a954e16e712393a6e97894a4b2757d6f0a4a5661a4ac748d873259eabd3c5be9a30d9e98cdc56d8e54b9e267d9491ae9bc749ac9d2948dfe18f2b4d4a9d1c25d1358543a6a624ad3567a47270cf2cd8e5fa62a9cdc5493ea997aff889110c71f4bca2cfb88982a8cd4475519a9029791a5eb45852deaa9223ad24b51163e96aa4c060e1ae73c8c7fa5c31cd797a56b312e5f9aec12ca64a869a854a7e22a8c1e1b2d)
(br 147
(br 115 (k 6 16 0x13aaf324c52e4cb88cac658ad32cbb11698abe22c72a492982bd48d1f12e88a626593626d466bc5c4d5294a8ee53c7d495315e8992d5520dea335e2f0b1313049325c9b8ba468f976fb) (br 136 (k 7 13 0x679673553435ccf9a991174e132d2e2953525e3a4acbb384cb92cdc30caf4b94f2bf2b405370d6709764da5d6635caf316628399e0e13f8d26bcd46519e35a565d9969550cb41d5294a94a4ec5448ea7da47fa2f7312b414de4a504b19c369322bd9c38d6d52929f519a8574bd5993a61977251d495862a9a2e9526ea7b268399f3596b248b9a2a08d18ea5b23) (br 128 (k 7 15 0x8bd0485a2f290af958b330ccb1235998665a5c8f1965eb1c5aa46a4b5e2e31e0f3d02cd172f5aa576ab415085ec31174e159d253b0a557af51731df691c746b87daf4cb8b89dbee3b2528297a522f5531f6c712a42cae3a5aa469295d29f1d0bb63ca60f2d) (k 8 17 0x41c83b1c41d8eb514996acc96b444ed8e458c359b249d9966b99f375049a9a32347c68a46ff166bd9964dc5c5a992a09a28bc2c33c9763e5a31ccf6485055eb533c59a626792ec9858d18f8bd32d2d8b8b1a87494b4c712b4d55f0b47df62f4d10a353569a4870accc53265a544d15e8bd61997177fc944accb7f8c72b2bd2773534450bfe5a25b2b12996accd1a0a4625eb30cc983494b56630e56524bb47cc36897aff17a2cda295a5e2cc9b2b44caecc383a3c6896359d6695a5c7fa76294ff5e8a7a5e9dc1e6a5bd3d50e56af1325eb1df611e6197a63beccb16353df72d35e2e26aaa8cf35e6ea11414f5355792e8bbee171d))))
(br 99
(br 171 (k 6 11 0x44d2f45c51cfb30e564ed474ae6aa992b2fcfb8bc4489a5297a4683c04918bead9134b9662f4c9838632a59f0d21ae7) (br 189 (k 7 14 0x67cac64a5713256ad9f68695b91c5c4462e67a3a9da4680d7cb2a6a9d8a7cd48b47652ada9216b3b56c9dd3e1a4ed6f5ac8b58d5b89a4653d5b3ee2f071c288a4a9187b48c3dad665c462e48df680d1c6949762e26e7) (br 177 (k 6 16 0xfb25d314de2273c5d29474adc350150d3b0b99cf5b33e1a8ecbc4ee224dd4d4be2ea4a1b0729ec5a5e2d97665867a6283b5ec39ce5b25eb713) (br 207 (k 6 14 0x12512f134bd4739c48c8b839aea39c2979ce89c3473cac89d4c2fe8f1725e9b9118ba3a45cd74bd3789937809f621b5b5acfb839cf6f) (br 213 (k 6 11 0x25ede67a63133ec9ba56a9c5d5f18b35e8698a2e89a6e9dc1c56cb7c8ccf86a528ea2e83a032f21ae7) (br 219 (k 6 14 0x20ea1d6d9b3eccb4ac4bdc24be8673907628942cd2395ad665917475f7c3222a3a1a95a2e7322e89a0e7d9ce8b20eafa8e73aec2d2892cc9748ccf86a3a4de267d92333e224046798b1d839cf6f) (br 225 (k 6 10 0xfb48d2f52488a470739c67a4683c34a4a57132bf1712386a2e33e267d8cf45d238896b2ecfb839cf6f) (k 8 20 0x51d2f23b1739d0714f535538ba5e9ba3a80a2615ebd33e0e7d9ce8b25e739238ba0e50d7553d6b2bd2b32cfb39d164312e45d525688e986975095e838fb4596c8ba3a809ce1cecf25e267da0ea30c33160ea39cebb226888979c33b1accb8693739e563ed2b48d474be2e45d0d44d073ece74591348d2b4dce751d2f45c899132bce7b5996959f68b159110d665c349b9cf2b45c7da563b99673a2c8644465c351715a57cac39c8f95a0e7da2cb644d1741cfb51889cbd5f18b0751ce75de1ca49114748da18e76288bc450d18aa339d5244dc228288aa4c50733459186a2273cd44bd2b86a3a9ba2688b848ba569d9ae4055b9b9ce83e5c86a0e73d0edfdb107ad9cecd9174d5f63853550e5621caf659474bc56d755251db7c5c7da7707398d11f51d4051345d073ed4644c62a6b074dc869f74739d77cf))))))))
(br 93 (k 7 13 0x10d062c7511688b53449f5e89f12f435461a29e7d9fca32d42d53e4bd5c559425a92e59dbe6b070c148d13167114766a41d531bd4723d7a16a61cd4e186bfc8fa7610d2f5865b3ee0e978ab21cfb3fabc47d2f86afce7) (br 87 (k 7 13 0x35cb1c1c83a3f47166a98cb2ae1a95e1ca392e59a0e35d4741cb32d8dc9588b3ed63838ee4adae7f23e6ba2683a8c80a2683ad44babea79aea396f2dec3a9294a1b4347d474ee0f7b25ea3a86929f695b9c9597e7f84596b2f50d2b868ada773551d0d83897956a9af4e74352b8985599695aba5ac35313ee3f57) (br 171 (k 8 20 0x2fc2fc567d19695b0c88b4488bece71567da264d9977b186ad936659f76309f3261a809fe73ad44390dae913a089f2fc978b89f2fd6a12e3b90f174dd1f11a4097a8fc1da27d9cea30c64d91f2fc9f3fccf159ce2accbbd8bf4dcd747ccf41ce7518dc4d8c326c26cd655a56d7385313fd13159ce3ed0744c9b32ef632cfb2d4e7b1860966ad99f0d44c4dc1c68c45013ece75193c6b91f5f99e2ab1744cc34dd0141c1a4d586a0e7dc7cbf1f6ff33d2e7396c4349f35e3e5f9fe7399e44d412d4d113f173ece75199c679ce4f8ff35d0727ccf39d46730b334537558b6ad9368984ac5d354ae2216668aac649aa6b23e6b99e9b4ae1a8099673827d564d97f174dd3b15b255138b8fb5ae6e9da5667c451f0b2aac9b83a269da570d404e7519fc2869baccc37f9ae35d074f90d8f9ce6791f45d0727ccf39d468b) (k 7 14 0x24a98a0e2fcab26d6b39cfba785f9ceb7d3eb64c4e7a9c5c33e1a8e9ce839f71f0978f99e73a0ead8e73fc8956cc133d07a7c4c8999e98a2273a024c5564451f4c4e77da0e1ce5fadf174d6b73720e7d9cf3b))))))))))))))
(br 99
(br 138
(br 115
(br 136 (k 6 13 0x5469eb59bca930d2515262ccc99d7c56952fb28a98af22a4afabc9d99a4b270ada4a664ea7b1718699a2eafa4f1b) (k 8 16 0x5498b5160454a44712849d9318ba5e15ac128539464aed469ac91195453164df456952b08b538942234c1214b52625b91aad64dc48c8adb8afa811522355d434ad64d943f9135ba3359119598a35f9765b8aaa626799327545591f6b75697d12aa8d350d2b5422dd274cc2456e49afa8d12a56b256a2fa5ba44714c45d22e5796e5995a8162ca453461adca34a90a12a89b228ca8cfa22e7120d13133a6a52955082cd8299c5d3a12e45d2ab321451afc61a84bb2dd925745b97e7d45d33628af284be88fb5a3489a2e9f25653e26b706d1a48d4ab2493a368ba4d6a13f592268116ab724d52e1093938c129eafcad3f49d135b830a05a12dd1a2149512a89a849c9429d7084095e912dcbb2cc931f68b8af45cad30a7c40a758b1d))
(br 98
(k 8 14 0x22c989f56b49446ad692c8c94896a969f2dc9370932b50b52eca99792fabc64215c24a55e4d499a58489f53345cb596870a529a932b54ce330722e3492a49ccf91c4495a4689a6654cde22669262b0cb49d9dc16b2b46d3e999335babe7e16a67933132e4a8ced1d19731978358f74f5ac8b27649a22994cc24e26b583c1438622a2afc9d9352355e2768da6aaf08b2cd5e2db3e9ea280de88a8d3e27d1a5babe0e44549277078e91125b1d8b894a6a4b4af8e8afbbadc8ea664efb)
(br 90
(br 112 (k 7 13 0x16c4f96e9186d4ca84852bc930a14b5234d65e246a10da469b72d9f86d0adb72669e15253cb420d864ca864e49c4c24cafcd85b36f5e275531268dc392e4bd3ba592724e97d2ee64bc97d56d2af92154d352dcdb8c85b13a932159307) (br 100 (k 6 12 0x12ac344cb91cc13b3b6ba2661972691132e52e479222cc894c86d1c52a85095618ae934956844a91a85488a210a91388c3246a280cb48997293) (br 130 (k 7 13 0x15f354b496a6aa5aaf3b4cc4ed07a8a6a6d89f5b91a4d4a936cb7236260d2612a454a44b316e59952a1618a9235733f1424a92648c54a4c752362624532133352a68a234939d8a95c854df53561cbc0b938cd441cde2e9fd3e26a91a7c7b8c891a7d1a4d53d4ad1957d071bc751edb6d7) (k 8 19 0x53d454ecb903ecb46950a0290982c336c61a4e33982b724c50c89cd4348e64895e7d9fd194f84b49c285f62865b354658644c8dabcb949893a7ec30fb83aae9fabc93c4d6e4bd2713e49abcd72eca4b0922c0972244b92427d15a3ecb4a20a291305215b5812e7722e5b91c86f27d230ad32d22b724cd22452320e9315e48adc55d6ec39482e443a1242369a42465a5fa327da4729ca848c1c36df7272e4c324e5365e5567f131b6d7c48909f4b9244608e25c92329be9071f727149a6b0cd7b88c335cb912938a4313186fbb281f60f3b0fb2735c656a249d3f90c4c49cc238a4289ea44a51960ae238a436d296af97e7dae66a8d2325fa96918619b4ad7da1a142ad4f480a74899868bc36b20b77da1aacabcacb0ee22b489a349db28a59f68cabc90a028cb0c568e246ae66a99))))
(br 86 (br 130 (k 7 19 0x1873f4bd0735c4b692b8a5f5127ea8db433c5b5e4a29734d172c930ad2264322842867e6ba5e611885853157a76889847a44cb924888993454ed312d71335cda29a9f0f4491ae6d159534bd4f1c88535c97b0cb923cd4508b25c85b2cd021a49917e348fa8116440a54c22146d8248148a3499a6227cc32667e4b53383896cd52397aa425abdced3383aae186a1266a793aaf16e7eb7) (br 95 (k 4 8 0x2e42cc631fd328890eaf222d7) (br 125 (k 7 15 0x65144c923461db446d0e4f95eb925691c04969422ae7322d5e18fc3a9eafd74a59536754c5ccd49aa5b579d867ae4468e651916af99c1c46d2b61890cd44d70aacca47d4b676a292940662488855c93b285933f13550d3f62c96db5774c5865c8b6a6b2d8ec5c2852961aee3d92d6053b1019688357ade3a12b352e25c92ab7468aca6a94abd5f4fdb623a6da6a94abd572853210e42cec61a859327) (k 8 14 0x11716b89a2230531263075456524e97a0f290a4c4d82b4aa33512254c450d96a3488a2e4c44fb5d1396a5c89a1a4f8619ae5ae27353a9354088bd24830b7d08d240c05138e883524a4a6a549022d8a9204fa45c4c89c351a40622474914ed0d19e4ead71335e46a12e691a5a8092125b010a1368c260c1c47a1446d2d93a0f1161895a2d1b4b4479464bc1d0d6b89d215010b7236be2769e29d9f115c93f4bc4c94e8d08f20d864c94f272de26c9)))) (br 130 (k 7 14 0xd74c6da97e05691244095f6bab697a449d061a3a46cfd074a93f2655d27c8d4eadc1f501444aa1687d4291b352266189944c88b0c87254da30c6192a6dae86da68952448744c752e843a84830c39f8f65ca5c9905d5653e3d90e24532853e888db4871f491091618fa4cc4cb910249acaa4a2296cc51a13e46abc8725e46ae53aa9061cb56e8c8b32eca32e50a2dd3ac9) (br 74 (k 8 16 0x2852912e2668badd0628a471d20407d066db296054d0b383c754996a340b393942c31eccf0af16c4596942aaade3a16e6d99f1d1c4ea154af99ea7a2f1d2527d46bec44d1a9ac641867d509f63ee224c890932309f42d1f691c451aa90a125d525396e60886a849d186aea664d5324ec1d278cb84a799e4f9258989d476024d49d127579824eadc2bd82888da8d2a5f6b914e6091a0ba368bb2a8fe5bc9d222cc9d44c93adcbb438968d242a22b3264bb1192a86f53d6e47a84978fe8ca9c538da34a358621d3b24d1124422e55ba9161ed3aa71428894ec3214c127e339824eaddc208d86a0e57e22b3113939c23f85546a9c9d14ea36b8149c2c39546d0ce9fadc4869ad693345dc25ba7436a2224a3572c9) (k 8 14 0x29eaf12ec344c5195e4bd0750b8461a2735264308a160a422645997ea122ea770a262ccbf25cc32e2a76bb240c2e144d65918e15fa324c9513066aa913288841d177dc4449df71d2228d11a970d2aca22a1202bf5c91324e5b92146c74815658214ea91722e51146c8c9724e99a7e8ba1a204875665e2359b47443cbe462dc93a5a8429d4319709114bc4bd4e2856f2714e439765bc4c99932284aea43272765765a22d432f45d4e6089945d6ee10f69d86948d4f54d2f9389d9b5212ca97d75c244d114688d5bae45c9462bb2d2854e5fb5d929d)))))))
(br 147
(br 115 (k 7 17 0x12b5e55d5052f116b48c15a52da0cd467c95291255752254d3a2bd531119e88c8488a631b4748d9162bccf4be829295113a62d14a988c64659414a535bd94f958959968daa49d48623174ed3f2522f4b1204c94d62e50e42534c12de3a2bc98a9a8ed751748632fb) (br 98 (k 7 12 0x438c12cd5f1917a578bd1fe371d0af5a9f63ee3a2ba911f658a3aaf96a622bc5356a46a5a954de330709129a91a1d3f96aae5ec5c8c8a6aba3a95b292656a16b4d45d2f15358a5f593842bd824499e83a4729969239a82359e3cc64384da26512b54c64b132463451747523968c08e1b4aa22490a45d2548cb51b11) (br 90 (k 8 18 0x6dd05372ee4291a770746d173ec2bcc383a2f192aaa48af4bd824492e2ba9bcec8b2ec97b6e0e9195d4ad53565694bcaea77078c9298d891ca53f8b91b464af233592f5f6384bd252c11c264acd3f22648abe9fc8cc5a96bdabb0780cb45453783a469f94b2ecdb2965d9b65796948d4165c4c2f4cb9fcdd3d4ee423049741d2396a2e8da562bd2d46df648490c8c2eccb4be7e4be471317abd8d62f52f54e965dc1e033517a5c95e4b4af8d841a974d15e4b4da2888352cbf3f25a4999697899174860325) (br 86 (k 7 16 0x107514a0abb1344424735909530130a6d97627f3b25c8b36cbb839354fe4625c898da2e252550aa34a62792a49d1374c5ae348fe851d40f25564a4646ab248a541a441ca8a9b6cd49aa464bd162241d2346df60e65b90e61b249a90a48a843e94e48a5cfb80cb410a6092294cb5214684eac6ae89196c452e5553510626a6f0750a3625c9a90aa180a2e28a60abc60af4ae9b69aa2f2d4edf71d) (k 8 18 0x554852bb2d2e4bccecaf0af58a425c9a31114291a425c9830145c6897257bec61a9a919925da8a11b2d10733c9596a424ea8523888c99289a98290aaaa5c1c66d634ed3752c8383cb490a5a2e5412654f83b3f238e93148e360da42cb4a91c29d13d5b6aa4a93da2a5b078c93148e2e182a699e64c853148c98a8a9195113a95215458ccb42149d64a33258993512f9ac8c9ad046093a91a831d061abb355544766aaa88a32b04952a49d50cb5252429a829e6aaeaaa6d28c952748596a4ac9808c14848ca4a113078ea028dabc5391a6092a5d9624c8c1508af53d52c32028eae5f6bd)))))
(br 150
(br 141 (k 8 19 0xc3324afa34afd2d390c92468d42a735120a809f63eeb291a22a2a76988c321c792362623522a913982a22919f6c520a4446fa783268a326b30d53c5ec45016190d33d69415239d821525469770d0d186a74b53151170d1c4c5234f82727d5e1f57e2a4aea969cc351141460966afa391d17a11b232fd62ac842a35c264c3491a631124705a7b5c8e92e53d82988a4b15357dabea3a0218a95b03694c622256c34d5454749ad6e0b370d751e92ad9454759e35ca957e469ba6a58c56482abebe48d3d4518267cec16b41564bd5494b4e66a5a632d728a9ab861a4a44d4fa53986cf19e37d6c9aa2626226bd57d51384db486032f26a30d7a6292e182add8d4f07d565522a55132702aea72d7244215254697ae186a3a1525aa4a5eb0c314bd9ac75f7171f68ba1a7090d485174495f4b8fb51d172fd5f60a62e7) (k 8 18 0x16ec13849192530e7e4c53f9b89fc4d454c4d71525db0c45abe0ea38aba469fc4e2e4dd0788861aba35d524ea84af2fcc98084f91e8ba7ec32bdf6bd1868e854a8ac32444a5654696e2be6b1d23a64cc49a952d7838429526b923631f691a8f454ecaf26f1d888c34c497a7e4fd6f1d808852449513a8badc88a82a90bd42a8aaad445a66e345019fa2f3589ab46496e4a48cb25ae488c3a295e17f12ca6dbe9707141abaa71712930e0e6093f3711a54a9a2dd929a97536d4970cfe262da4fb5c912bd1351529226c98089aa9a94b0d3b7dad41932f44547223074ad863268a5452932483c65ae48c99ac7471b6919932f70852cbba0952649c33f89c3454a62e7))
(br 144 (br 115 (k 5 10 0x4d462e6a94c5d1d2dc60c64b497a6099f1317a709530d0cf2cd7230cfb2747b574b34355311) (br 134 (k 8 16 0x95afd415bcaf2469f044d335bad7414a4a29af555a97e5b545244d727694b85436498950ca895248c4c5eb845499270b5e473f33c6b93f708e1958e14fe8a4652b5ce76464a0b84cf9185799ec4adc48a8b51386274708cb242d6825ea52af18654d2e76a28b516a42c65296b8db30aa2c8c919664c982bf13b1dd4e5d93259b25c23863b2f15225ec90bd216de97c8dc212f70c8cb5a28c9465862d4a15785bc8e3b07) (br 146 (k 5 10 0x2bcc32d5452322aa4192f3f1864fd1a895a8b5505198bc4c4d4b58da322f4872462e9dbed11) (k 8 20 0x14533c1bca323c9f4fdc2a2a625c98657c1cb18e25bc0498a2e9dbec5792650849a7675276e13245c89d95f3f45eda8d0c3a3a2e9fd355d8987d4f6022bd3b7d84fb5caf16a5db0d3748cb93248d23291d153114b2a67e2deb2d2d3f83a2e27c8bcfd3133e6e1133f0a19fc1cc12bccfa09414fccf6494d4c4cf16fa5a6f0745e325bd3f27f4191c4cbf2965fa464fe26b19135ca62579870119ea697f1108f4fd456189fb0e629d95efb5e850b0cd758d3b45c83c45012da5064664c4c8991a4055e2bcd750a76b556cd46588528711568ad107344b93066f3526aa5e248ba036d223431079aa967d13583a2e88a348520e60a5445d6ea1a75424fc5e56b5057a2decaa4c1d1b26a5bc045b88f70c46461c3114fd175f85251b430cf46cdc9b9fc2b4bd9badc27c8db3e6f3517a9aa86a4c5df71d)))) (br 115 (k 7 13 0x15f51d2f45d0d13a22e99a7769133b4cd5529c96a890c345d1e5fd3e5dd17446be971396196a2049f4ecc31ec6197c9782a2e5153d4e5294d5f73f0bd2048d2c511549114be8a9ccc44bc58abd1d2d626c1) (br 134 (k 8 17 0x19eaf12e64b0c3460a919411a4a3c14bd5a8af1eccf2f4c320aa097aabb5d1145cff51061d545f90b6d608a0db56a2229112260e04a0db563302438fa48cec5ab0d13a8a34688a4a76c32964bb5c44966af5a91d32545545824fca333d491793465eafa2f734ee7335097a8ecf52c8920cc125cfa5a9221828d1947916cb311a5697abf25c17e53c8c9f5ead5ae234bd44427e7e97c14972d5861736796705166609125eafd5ea908d27e97286462a4a1304bd5f89d28592e115e5dd239d95d7098f1c4cfae68329c9adfcabd9dae678aea72d75653b3865f19) (br 130 (k 8 17 0x1111fca0ac248a7a92b15191256ba762cd5e324af12346ac49d11aad13f57976c548d4442826522ad324a8af4793f951444d19a8bd8c93b450b11ae6195ebda894f13b1d4ed136291330d3b8c93f9ace4209861c6b24f4a7ab3494e545349235e8b6b5c4b9675953d424fe7630c23646bd12ea14ecfa25d5711aaba32d74eca1489262d33d2b48d31572234c517ca4a5e262357b31535184308d42d8e2512be62a6a194e49a91a85132469269cacd5eb519e4393e97a7e12653b3d3f48cb3a783450a5097a5d16a3e87a5697b5917b35445864dd239d84f9f4c308d17a5b1dca13e9724950e61b3c24d9e4fa8e2867e978991353cc307729c47318a621cb649b3c97a7ea3acd5ea9) (k 7 13 0x9a92eb532462bec0afa3cfc975a94728a988ee43923377dc9415ec52f48d4d5f71d05a9375ecd52589c6492a3b171865c8b570857afcfb32430d7a2ca5eb852657ad435cb95ea764aa295a5163b010a3d158a2f66a0c59ba6a6bd163b11))))))))
(br 138
(br 93
(br 115 (k 5 9 0x4c9c28eb14a68ea70a22a93243264e4fca130646b3183211925f85396ac991a370d) (br 131 (k 7 16 0x13f82a5ea69023ed4a2624fc155549e22a9080a5552528fb22ca12ad5a2856b351f68cc8496c344d840c14b53ed528c854bec972d5194b66a3ed192d5668691990b547db044065a254b94c513908a73ec9959825d594ab0cb5274a586b24465053ecc92d66a4b5193ecb54f8b559b14829162e51321d56263052ad322ad4e4b8afa5e4e91ea764839c4ca52e56adb) (k 8 16 0x86ccd1b3ec7da36970fb5f8fb0fb339969f23ece3ed1b1f63eece3fb0ebf4390d2ba5aad6618ee9fab83854b0d1aa5f9969f4bc7c999f61b69f8c39a8993392f0512f2d0c386c646197e60a424bbee3eaf1572be3f4f18230d52868b5465b690869474c3cf94f2d4fb30f262d4c932c869f7531a4c347666304a926a65a7c8c95b21b18c9193059fadca706a95661c3632969422ce0a14adb2cd212a49d2b4b505296b199da8a9a9520ee928792bcc153a95c30d4157e4349f2fd058fcbc7d95a5a95225ad5305664be4227e952a56e25aaba9c87445b62cc599fc8f4fd2e4663e3ed5f27)))
(br 136
(k 0 0 0x0)
(br 87
(br 90 (br 109 (k 5 9 0x97a36d75151f0d596a331312b5c5615451b6b86717ed72269da7e99ade3f050ad4a5592964efb) (k 8 20 0x85a0242daa709726098a65c9d2f35ce70c335cd2738c33155618238a027d1a4b939d1a18660b9d014d5c2498839cec32e532951296187d97e8d9a9ae27b0739c11a36c1ce74a906c32e4d72fdc24d4b939ce12fd322529ac9d195a53f4bcd76ac84538ce5f92e609865ba3e30cb73060e1f4d52fcab2ddae7388d304cb2652b0d2ae539860d5a4a4aa7aaa95c2d2d464fb9386f0fd2f465054b497a4e2da767db0e0e7390749d7225ce75f846b84e724d8220e70a4ce730d056290138450946458a35fa94e76bacc46935829194b50544c52dae82cfd1f232a599c9708b4bcaba593696a0b076a88318c51cac41c2c9b5b9ce25cb727e7dac7074bd86235354a4b73841f7293867e5c5613866b0739d8a9f)) (k 7 17 0x6d85ba6a8d204e18680fac0c36524066a525294ce3a8d4a98b2d11f4be6a3c89ac351a08d999870d42ca770897a86a28a1b8545116d79994e41d4561c3486aa493cacdb5298b191351ae37a954514ae153e1a8594ebf18a24ea7972954a4c54689533c2564e67916b3c84b324e5f99edb8e85ba554f29e61c9c4fd274a97edb21646aa54afb09570a4259952484a9408914cc4ceb28ca54812a54ae7))
(br 84 (k 8 18 0x2456f1326c9939c5ba950512d8ba4e27e0e05e9719c4f23e8b9fc9f5b9cec31cee113e53ae42671761972739c28d88fb0d453852e51afcdb10aa4ac2908c32dcb9509510e2e7584914054a4057158461244e71169687e73d351a4b55d45c4d56b61a465bc4d0742ce770b5c385174b9074bd174f8489c2469fc8f27d2f45d4e21a854651f05b489c32d11b25d3ea16bb544d922829cec51865c8213e94d117a6b2a868f33907d5f9f673a32bee84292a8ac2e74669a5351a30e1abe9444ce464057e738fa619f789528ae9ce22f232fc3eb9e9aa5b893b47c934b5021ce5f97d135f6652571917e8c838b9e9a51ac8bf21a89c8c565331454a4098a186a58685146c643eb2a408169471321481316b32d9a85bc8d2d11732c854861a53afc1f43e99475968654eb9dc2c1) (br 81 (k 8 17 0x4851723e4165673a7c404839268b90ae139d2d4a80fe7642b5c8f29ce75988f90ad739d16c91aeb915d0fc47e0ec92e49fa36b8ac3056bb6c909194b61a6d92e4fa2e36d212863ed50429ce9f6b8e759afc385174f96e5fb1449d6716a99d7d5753c2ae9e5aa673f25a499c2649425ac5c36cc97da331f5b8b53ec969f71747d2e2275f25a3edcc64a0ca7a6641d541dc93458fb4b23ea125c22cd20f6c9234e12de5a508958fad48fa0e89c65ae1c27f21b5f53d1714249b5d4e1c30d2cd7e43447c9524d1653b249711fae8a2c366653c641f52a56a1aa12fd9e1c3272a28588920ca71dcb3255c31711744dc267c85cec1) (br 78 (k 8 18 0x242395c4b888a39e42509a43131d5c48a9093325c8b44e1a8d06928521312951663a751ae8987f1ce914cc96ce5218ea04aaa5a50d648d9b622d2b36c8798896997174fd2b36e4e284b729dae89b2425d6e29d5612eb332cb72adce8db8432cbf3ed2339e2e45d023edb611b232fc8ba72c91074becaa6c661aa50a132c4f916479365997e65921384cb468a132e7a7d9fe7e14285b5cb741c90a5686c7d174b91736c47d2d6b94a4cc3666142d725ca745c4f91e499364bc7e3620e7db6c52932499b66098ab316e49a564e385ceb5) (br 75 (k 8 19 0x8baccbf44cb71f647c9a046cfe0e7db0d1f384b641cd7384cf5389116c855985bc74c950972950fb4a8466ae91986d729cb72fc5fa471f41e1a20e85a1ac92ad233ee2e45c67bedb6a5156266d733cbf6d92a59ab45b8ee409562ae2e59a42e709f89a7a96a6616611adb2beb3254fe27942d712b44d2141d8641daa499b69fab89a91ac336ce144ca14b491a0a63c275dd5fa493d11a9ed7c2763e5a50b5c50907619aa6da7e7e6589f5b85c982b34ac950de9f982db10b3ed66c332c95a4242d664b48d355b6d71c26dade4e0a158cd73867e969269f1056b9c2db18670acd7e35cd53248299270a1a95484619056b9968b17e618c38da7e3e11f2fc3f96e85cfec64b63656666c323e96b8424cb7649aa61996968c32dcc17d9b7278b8cb2aca74ad0d4843059270a5464982b327dceb5) (br 72 (k 8 16 0x33ce720e558bf3ece73f8ce39cfc07f52936771f440a14ad869193ec5b39d2a21a7d99e65a94b92b4ab6d8ce29ce745ccc908fb4b62e266a52e4ad6d8ad3156633ca7458649c295234ce2cdcf270db2e4a12cd7e6794e73c6c508cb315ce838ab16e9f18d0d17e50a0eb339ccb1c239d927da541a51f285ae658d727dce8b1b6739965b97e739f83ecfe73b24e141447c4d285ae5399673a2c5f96ea29f682b6e6607f5993636cb94fb5c6198a8f085285aea71ae339b6868e1314674fafc6b9b64797f1f39e3619630566a709359c1c23d66e72dc2b51b539965bb6c16e5397473cb5922dc7d70a564eb5) (br 69 (k 8 18 0x465233ed4a5cb3d170fb4a95aa7042a94932b4a764942256a52cca18cb5c30d4a5695653a7e59a42e7127619666288d2b49b46d331664a8fe5691e4d9574955c6491a429564a95b2d1928ca0a55c7c16695a426f4fd1f23d864d8b32251726c7f23d4aa16b9961216a9b624d2d23d9265c9c414d24785f23d0a50b5c44daa6dc1d4e2851f0e14050d4853f6b8ce83a2ec336c50a0e8ba5a49b54c54f8234c561926939972b524619973f1ae6298250acd0d1af2127dceb5) (br 63 (k 8 16 0x30c4dcfc73c6c11ad75b92d214e7618a76598a951c29f8cb2dc939391324ce18db6c0d2528c342a6c89234ad254a16b8a124d7e49ce153acc959b608d9fb5c674bc529c30729d176a8b745ce76289a94b172dd860db2acfb9fb54c33152fa5a7c1c23ba54a52856e43a0e1dcb3538c34859e7389b30c47c774a94252add07186cf3ecbf142e79f830e6a951dc39d2b2b2ccdb04aad56e6597e568955096655cfe9629c53a044d96a679424994e950a16b94eb312a59b6e3620f17061a9430d4ad73bc3407d46a4e70ad435a84fb5b8e73ed4e65936950fb464b55297e4490e6593655b6e66c1) (k 7 16 0x12d14e9536c2b4529de1a33ccb39c7b21c8ba9d2a2ddb6c113524a6648d193ece7908e78b9b6598b724c8f32cc319260996a7089285ae53acc5b9965992653b6d6b2713649a2e738a5234b92857e45d4e24db6598235193850b4f8ce4d966d718662a3e8f1826da9c338469c29f19dae53a2e2e4e16d966bf39c24e6f0fc4719c0fcaf3f17d665f91e7396d6b1b)))))))))))
(br 96
(br 147
(k 8 17 0xb52154b514fb16aaac04a0a1707113b6889a7b6da08e144d929195e52cdb44d3727f3d2829bc7cb9a3eff45c48d375ec0444d3da092fa5c2d6a3843aa02bd4a867b248d284af1ae5395eb556cd47f9294cccb405079b863d866dabca14ec409b67f96ebd275f641cfb4f533406471d12f45d1d47d13709ae67b9c8e828a9ecacbd8eabd1f29df698a2633d852bc91c7453926599865195eb55144757a54a572d80a323ec6bc5cb544dcf1b)
(br 150
(br 141 (k 7 20 0x26ea798acf2d497b5d1f097acc8b17348e5e9b28c70962af1fc2c55f5717a6da46589c264d3dae135348f64398658b5d4e2bd2e35d35204c93857e0bf58d944aa8b413249da26a2cd59e1474d95e51b5c971925166acf2925aafe3f0d26a90a56e7352c09224d5c31719e5391d5f95e4852b475cefb091a5ed729d371233eecacf5e8bf649378ea5301) (br 115 (k 3 5 0x67a3e57c4c89a6b19) (br 134 (k 7 13 0x195695750fa20ca4948faaaa042279352d6a44d0a6908db6d940d23ea34a5af56a17a3e9af95695654ad0423f953e899a7e4b9f56ab2882aa84ba7b8934b24469295a8c94aaca910b5525922cac9a0d144e86baab335aca730d0a1497fa7733504cae1) (k 8 15 0x952344b92aa2976b750ce128a9a92a0fa48bfcd7515318388d26d353863a1529abfe2e33d4b19f3f14ebb2be264754d3848ec5df615e53a2cb3254a980ab45d8b68faff58d454c60e4d445aba579465dc1e3a4d52f14e2bd86ff8c899bfc7fa8e2e0c33fcfca32ecaf8992f47d1d41d177d94b2a4b29928511a5099230d4b2a4ea0a94b2bcbb128c942cd4899ae6525602bd2ba4292e07b4b946d72dca72be26097a58e15195eff8c8974fd338b8db17ad72bc4b96e57b0c57a7f13226910a32157a94d160e4bd1f4a51741df623495166c929641d2fb6b52ca8d720af602b5))))
(br 144 (br 115 (k 4 8 0x97a2ee1102b592691c6d1d33c8ba3e5799f13) (br 134 (k 8 18 0xbd7f95e6be5420ccb3e8de45b844cdc2899a2344474a999a2633d8668a3414273999468d95ebd23aad2ad5422cd14e91936941574d1328ad3ea3a464452ac22682c95ed1446a3a30d7d106a592e8fb84911468d9761c2ffa5e541f68261917730571b68280d15751c289da4a18bd32c9370a8b55648539665d996ff41c8eb3cd79184ad924697aff4ec64d147fa5e8fb8632950d734646508708fb3329d7e28b65256a1a76a2b86328511f32dfe9d8ff2de26b88d73fcc323291dbc538f4619af4b1fea1a82b4aaa8cce4b8b12855e835d2e9c9a4235957f9af4b2fd231af559485eb5c4696e8c92eff32c931ae5b92f1f41d92b5) (k 8 18 0x3846b9d46ba14989c3551429d8b742ce12669cdd4bb5e8e132c3ece62bd1bd287d95e89add4338696ae976bdaa885d94a132d3b26e91af50b1d2163ed3748d5550432e829d8ed145087fbec8d216a15ea5447d5e8b9ae34a4b955855d55d214951f6a09569b14983a029dd0c839ae5fa2e89b850b8eab414e999a269b292657a7641d0b44d2f13328d5646a462ec8d28e32ff13f47e26709feb723250992cf27e999138db5c263073fc61c4d3d8c88d47513a0abd7b35057b84d730e0e8b9f68086d9ae578af619722bd4b4cc2bedb3f70875225514a68b0758d3b28a5948d6848912ed6a9a757fa7b191334fdff1746c142b725e7e578a78dc4c18d296b93f89a76a29730b14b3e8919928bb6972a2c066ab5))) (br 115 (k 5 8 0xbd4fc53cd48ea728c92ea3cac4f6164fe6b170bd28ca79aa928e8a4a8ac34e51d2d65713) (br 98 (k 3 5 0x2fcfb4747dc5d13) (k 8 20 0x1af5d36c2469b5b50b6b99e57c045a9421b661963410e1504b597941abc6428e760de9f8fe9b5eb24428ee378ff236b923324a14392342d2e1418c8bd2c56a4b992d75383e8de53d946bd04c9266308faa0b857e2be85b244e676a2c6429daf232663e94ea0afd9e276a09c31909b28dae5d92ec906db5d4725e82b5292a096abf8f864b5ce18bc35290af33d7a899572bc4d96657891b5d4f2f0c948dae4bcfc91b3c8c96a64c7c468fa5a94ebf45e1a94cd442c67a16974bca745d019b87094f0d42d7e35ca72fd3791937385172fdf71d))))))
(k 7 13 0x618df0518a538defb28459a7e54a424fcc98693f2e51d8289ca5a5ab84a980a22bf2425489ab16228ca0b370a14f89b90e9f528b3aae9ba7e7e0d54fbed2d44cc998886a7c82b5498b44c94b8db485114357f1f24a578c33463a8c8c588a028fc9c9a97a2a4b5484bd61848a9c9927a9a93f9da3ac38690d11252aa5194d60a435218897e15298cd44e8e270a62bd0b69b47d5493b1162992e7)))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(113, true), (124, false), (118, false), (117, false), (116, true), (114, false), (135, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2.main
