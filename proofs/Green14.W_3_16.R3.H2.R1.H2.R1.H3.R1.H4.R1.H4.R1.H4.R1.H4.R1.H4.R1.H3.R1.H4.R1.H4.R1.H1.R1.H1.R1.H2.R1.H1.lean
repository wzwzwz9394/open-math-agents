import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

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
    ClosedState 114 238 (0x60000000000000000000000000000, 0x10490780000000000000000000000000000) := by
  exact (br 109
(br 148
(br 100
(k 8 17 0x93a547127666ab293ae450d37669275cb74528d523cc1669bb3116197a366593d50d1b134cb4b58615652b059a2e4c32373d374cd988fb50c65cbd1b9384c61f1ba2c654f0a1cc4528ce3da725998265b0c1ed86559662958247b34fe13b3fb0ca1b36f62634353d7b21c50d8298a764c99650d3bbdb0ce2454dd1624c94a559761dd1f599bac10d94ed2d538fa4ab541febe97a3ecb938cb25ebaa87315644bd96a1a3f2729281a3e96b36330d08dae6861bb0d45e4e1873d4566b210c15352f9892a586929c9ba4353f40d1546e4e11c5998e5d92e5a956c10b92465e4ba06a321e8fa7e586feba91797b2e331d)
(br 84
(br 126 (k 7 13 0x1a47d35ca527aa4cb4dd25e7da662bd2d6b84bd4b850fac137450d86a9a833f9383f91ecb2bc65b66631905ec664e98a77232330117a21c9f2bc3492252d3c214fa56d658624cb34b4af2d4d52f5ae1869306525d82af14ad92d45047b4ad2e4795ecb1966c95ed598c3d39) (br 128 (k 6 11 0x494929850346d1729c45d374b9f6c30cb0d3254be1e81a3691cc45ea068d90398b5c29aabb043f95e4bb2e1e09761b12a0c3e4a3130f374bd216374f2073b) (br 140 (k 7 14 0x32cbd1a56527c58e7a268b55ea5ac31066e9534bd82c8ae2a0aa21173fb05915c551c589948860ae2a0c3d0324702cd0654c8e2518bd60b5c8f9176591597933609158dc9c65a369e88dd74fa6e87b23d9b31) (k 8 20 0xb5262dd0556c695a4c47b2cbd66897578b327e4ba9aaa9676312f6b4cd8610e4bb0cb90b4a5cb3349baafa78932bcbd6b94f5cc47b2d49364af169c69ba694ce630f0b187a62669af23141545691af4b87c7c2cd312d61e9192e6e86592e4fc3d9a6bc6c2f586579ae3766291a3efb4ec66a770313e255564b9ba3048150d7125b512449bac90f244fb25d5e5281fc9f2bca5b1c3d433ec92a5d865442f5f655d8dae524a0ae3252ae51b76762ac668fa95c3cfb12b879f6ad0d2dd989311f6915ee4f15))))
(br 88
(k 8 19 0x1726199b25091295822b32752e9a2de6226c5bb0ac105152d349396f312cdf650c9b276b7a09170b757abf274b8af24e9b55a5a0d298b044da4ecd6ec346e88ba3e9b8687dc34dd4b56e1f65a9bb0d93c744c5271825bbecab4b61a8b97b544ab1f7274b63b032431b05bc6d1791a6e1370d4d50349523187177d8af2dcbb294cd6e8afa6d57011aa35caf92a4221aa4c7445e4a6aaaf4f1bb312625794b3515e5294fa8d7ce22b466a3ca30ced1b1258d334d59aa58d91a4af4bb05370f0af9889d95eb51e497277412ac98c3d2d869272edba30c9690a5ec3e0243cc392a462bc9130d279092d2d4dd8d8af365252563afd)
(br 108
(k 8 13 0x2ad234b42a2c392925546b29aa625243064a9b8ec3c8ea8a2c35d4f543989239393d2f55d32c92c748dcc61f1915961a468f8ad98a8a9da42262a2a7ac14bd258cbec495615255961a621062dccb93a94bd1515297b4514b318c898c650f8d8bd1064b956a58ebf41574f1615aa33272933b4758249d594769a0fb4c96ac347566071084ea308a2349823cad45a8baad98c3446e4e98a4a9da1a25d895055149c92c663b03)
(br 128
(k 8 19 0x40b0cbb2245d23691a6e8c86595ac32bcb331e1e31df622e8cb2cb335d563f4852b42b6962dcad4ba06913c8ab44a9461a761f70d4dc619670f46d2328b1952a64659269d92a0b752d153b4c8af26d3b4488da468ca2ea55db745b9965d8c332d32d51f66b8caa7a7635d3b559babd0ad1e4d5245363753748c91a18cb495458cb3416ea1ced312729fc85034944297b177da3645d319189ac866e1869b0a7d7d31aa8a3890f2712fa3caaa42cd42bd2e292659e43d1945162696fd87887a4686a8aaf4c4cd6e87d294bd2925797ad714acd0ddb295f458cb042648587a46969f643d2340d214d84dc3cfb2a84dc3d2d3ec91aaf1246d213192346d6e27aae9965ed652d33460b5d458c88cbee86b9)
(br 92 (k 8 18 0x6e96a91c952d05b9373b22ea4a57594c497c9dba96923525274dc5bcad571514191a5698c7c4b62f1d12725f156e96b1b12dac8c1669ae504c35764e98895cbd2548c38a3f438bc645e895a2f594dcd718248a82c7aa250d519ba7f3b29257cc45b98257c9e2a49c96c5e428f8a7a8e97a4f178e91d17a57c94aeb029fa6293cbc5ed0d2d8cbec4d94e4f9254189ba2f154fca54c45b95ec17d9154752715e3f93e4de4b195586099696c6493c756b03038b547dcbc8dd04c327e4a2634b215152968ac75210855196a5995a455325291c92a4255a8833b04992b4a328ea5a6661b2c496826193f5f4d857b02a4a3ec12654518242941579415ec94b49826ea631b13d336628fb2e330f) (br 96 (br 129 (k 6 10 0x13b4c61a8ead498a3a55a4f4113f92a62ac90d6b8cbadca4d463a25f0d45d1f93bec2ad358aa4f3715eac95f6853f46e4e9891f4fc9fc963b19) (br 155 (k 6 14 0x4eccd35ebe55e6293b1e49efe8e842a5cc79f8ab97c543e8f6ab8ce53d59a891d32d154f5254bd318c8b1b0cd753d319ac3c98ac24aa922bd2f4fccb4c63291a421969719628d2e1efd) (br 164 (k 7 13 0xbd4f497c746ea3a4ee4657caf4864e95c551b1226e84be4f8135c449bb59186b2d1632908b52545a92b195063afd23a2790a8a8852647e9368916a518ea951c438ab526334a9c743acc4ce4d4fd4f53122b1923add2b6b20915569642a2abd1443763275c2c3ca09270713f61e8fa5e93a4c5116a6ed0cd224c6750c558ce5db34914c8aaa82ab0aac9f268eb4298ad5ab0d) (br 101 (k 7 15 0x9da3a97a4f0d4851545c439064b9565195f19136448cd49d325197a1274cc34fd5795add232909274c51d1444ba9499868c328c91296362569731e2eb515759e8ea795197925504af2bea395ec353e96135a5cc5554351947f0651d4f186aca9f4bbd94f28ec7d2d2fb98b0aab6353d0d47ed60971dc8f255fa8ca94ad28e362bccd958cd52e670f) (br 110 (k 6 11 0x8a8a347c955b91f8ca4f1d55c4fd4b4ce3a9391d9da6c49d318aa3a8fa327e8872dc7d1126924e9986abc86a2a23d3546556282992047b4d9765995acd) (k 8 17 0x87c7487a3afd19b15554651562ad2642a3f0d09b5a97655a244990a8fab449a3f192a27e893169868caaf4ed1f2b457a768fd55f621eaf4ed2e474995aa463352747c8ea148eabe329504493647d2a63ca232c6453cd74752757c34ad7da4623a89434ad14b49d024ca556a21e91abc56a4d2e5581fb6352d86569572f4fd1746c8c8858695a348ef6555c8ea4f1f4195715e5ea3f270af8c95aa1a3ed724e51d414fcfd8ca7b1d0bd2161e15e34aca42c34bd7dd3ce37f09a9fa4dabc4d9e48328e1e43d3b4b89d95f0d43d1f45df635c34ced310c22792f0f47c7ec6d175a8bd4ec8a912af4bd5650487a2e9b0fb9d95e5ebf45a92e55ade3a19a61af466a14a090f8eabe3325)))))) (k 6 11 0x2bd4aacbf48ac347d2f4529baa8a8248b346396a2cc915e99a91b5c5a9ae658329e4b55e9ba66c9c8b8c2288cb1952345))))))))
(br 142
(br 108
(br 129 (k 6 11 0x6a99660cf5494c49291649682ab0a52e6621f5252e682a4ad498a1a9aa4e62a82c927e14e5c8de4dcfd1f27e72282a9ad73f27e8fc9d47838a0cfc8f27e4b19) (br 134 (k 5 10 0x978c520e3ed45495656a49d934b13641d1b988c592951998c597c3c51d3d5265e304c99ca0f19) (br 126 (k 7 13 0x55986c518a4c50eca846cc4ea9d9f491a2428291adcb114ec72cc23682c131662a12825390f61d24629662858e618c72ccc3528874ccc3504528eab58de61e0cab608ab11e8d5ec6443cab1c4814e912205822ac795e96325) (k 8 16 0x4f5315245aad2a0c944bd2346e629e8439c64b352362ad9660b146291b4be628fa345ac7b6092547852d352565a6c879514856a21e5996ab9a48874ec539165ad25422767d087146e249d2f9da867a29c8b0c15c54daeb2ab52a25bd3cb6a9b41988608ba9cd0490a62a09f48b136b56285e9630f17293abaa4aa2b592c1c18d8310aab6592f6095130447d064a56d6b1bd2529c9ba8a3045d5d539a08de9294e45a1c4c56a45a4a7511614298ae4cb5396b712724e6e2a08a560922bd83c6498a7218298c6d4d4e525a0899cc51b53d25878a6a7331968505519fa4e95c944c6a29aa7b2f28a99ce63317))))
(br 100
(br 140 (k 7 14 0x4fd1f4dc5296a5190347e2e5e87f11d564fccd30e72c10bd45e1e23e3e9f8c326b61bf8ab21eea9cb2c2e4ab2f4c12ec87d04c73e8ab31ca327cde11e499468727a91af4ab49df6538ab5ac1c4aca708eeeb1a4e304b541c5194efb5e9862a33f4d5394f62f2f) (br 98 (k 6 10 0x25c9f16acb055bed3112e6f839968713946d4615630d044fbecb58388b21d96b90bd27cb583907989964c6364ecbd32e827d196c3) (br 147 (k 7 15 0x13d46c8399660a36978fb504c13f8c3434b95aa8b4904ba460e58a828dde4a5a6e305f620f4f5bd1fa0d846a8fb4550da4d64609aa41d15a4d4496aa69190da2a6739137505238385396649c1df68ba1b21) (br 154 (k 6 13 0x196ab14f9fcee0eb093b8da5f310fb98c853904d5084d44853a8551504c14c50e61d2446cfa6191fa0a9245d3b988ca47c8ba7731524e33d22e55860a350e4c54a484fadd) (br 70 (k 5 8 0x1973b838dd2269b315e497d24989822f51797898a44a521a8a996c3a690b6d) (k 8 18 0x13b83a1e8a92f8b90f3119641e7a6ed0452a66669873910721f4d98a837b2629593b2ac8748e0e277077d887292ab2f61e3ed1f2f6064c5412c298a7b392146aa3cc18b9fca6a768b94d22b3b29a97c5e625e8bda4a7241ccb3044fe2a81aac7da2a81d34a0a467da073b2f42e4a55190a47983173f83c83a5e30e9262579a0a724aca690e91c1c83bec5590e5ec3c5ec0c98a829c983173f8741c54d1465d98f3921455c1ccb5c845cc54153d074ad4a32d03277073e917618ac30cb565a723745094b316083fc5d4d6a87da9e65a929ca833b16665946529825d94e87838e440d07508b228549448a56e91732d0341cfa5351712f8ba9b312f48ba9e7da0e9ea6739524e24711716d9d957071bb4d4e6624e4ab2f6925526240ec2a6a7243d03658a71fe0e63))))))
(br 96
(br 140 (br 139 (k 6 11 0x4fd0f47c4c5514cd1e5fd413f933878a0ccd458fd84478de5463e93a7f3919d3167e93a57251739fa6a9c8c7d6d5916e7b2f) (k 8 14 0x139516ca9298a3912549ade2ccbb2dca333e847da4a998f6489865109e48a042cca12ed1a408a140ccb5954a3f459ad451bed2530cea284b52ecac9d45d2045a30c7da4a619d4a0974811f8a130c81186a51f6929867528e0cac902284cb3f5399990f618af40e4a54481a0887c9446cccc350461a665ddc94a2fe878fac690fa8d052530f06872da959595ad955a84f5b52b929632cdf640d2b99865a06a498425207513153da0aac2256583aa224efd43c7d9995d2041aabab6bf42be970f40d6a2aca30949b0e435ea24d15e59a24205566e96b3d929253f5862a6a89515a6932f25ea3cac7eab3335148fa5eb5cf45796e5a9564d947257d9254e492a725856b41d3747cd7c693440cbb49e0e92cf682bd)) (br 156 (k 6 11 0x21a62886b15434124ab5a068a9695ce2e998a12e495a0b744554122b6d0ceaca2fa55b94f47d2f0eb6d628a3142c74cea2515034ce4efb1414960e8aa672324f37) (br 160 (k 8 13 0xd52f462ad46105a4f5232c90e314a26aa542696a4a8c262a84618c24d5628aa341c45992ada5089ac6c5a9bb259e8732eccd6296206150c1c5a9271b3f525a49a4b697a6285ac942dd630d4549da3eb7b0ac518aa1256927908be34b1988bd4c5179e93da4859585319292545d616e94962d64c6a2a37452985b509439454509bb3d5b98d1feda3ed176d44d4564e22a87a2f3d534dd12b25a88a126c952445aa058ab9) (k 8 18 0x43d3548c45d4252d6a919f7312c286aca9a846872b89aa31afd40a24c2a4a226da1a8826eac4a7a66928fac559444966629eda45b5233ee624f43ea5652c9746d0d40d6a3f5f652d3f53e4a99a2f31b4a8a6916e93ada5b51513648902c51ba91ade62b926e4dd7343ca2bee0e9588d9aa83a848aabc5096a3f66e6eb2c494915ed33a59f70398d642ad3b24a8745e6221f0d1962acfb48d0fb48830e56d32d433144843d1a6294243d6a45d4d7da466ecc6b24ac878fb5096a6ecc5735110f4bcaf534629376b23c24c511d54262bf4b97d8d72bc869129f9fa970f4b91f69ba47275a8b96194b25d032969ba1e30b0695d3c97aa26a9717ea9afb5747eb0c48f063dc966349))))
(br 140 (br 72 (k 6 12 0x2621727117b612145cac37522f2f50b2ca3097508a197adc315f63e8c5a094e5a8a2a4693a62fb504a72d5730716a6291a1cd4b49d7afd) (k 8 15 0xea5e94a4ac1d390eb252dc5292acb3425d94a1a4e2374558de419a4a514a349c6a2851766287b2cc97518732e4af18e6297b395b88fa5e57a1ea51365290abaa733f0eaba8d29791b3116a97658bd16e6397afb1614e57a8b18a58579315395ed04b1a4e43a9c3aad60e1d4659ae63a94c51360e58d1d4c5d683b14482bd7ea8430a821864a3896e4284bb14bb2d451907134e21c65e5b91e7eaf4839179c9fa6916e3d90a979fab28eaa5509e46388b6586bc1c22d9638a949e9ed235e96349cc732cd72bd6a35d8a294dd1f681adc458bd7d94ea096b0720657c9447e0e2f93f988b552b2d72810a79c91f524bd838a3928c54c5962a27142898ac22aeea1aa72cb196fd0af659fa83a3ca30cb52a154289)) (br 92 (k 8 16 0x93862a4e819ba82918b0b14b7b99415468f074ac282815ce0efb05ea2ac51fc9b839966ac3c5b9771b27b1713b2ae0ea691797a4a5199632cc60ee50850a2cb56a98f0728c8796a52a7ecb4d8b52aca10bbb0a5e92a9aa30c69fb2d8a1229795eab4b45094a83a968aa06fb48cdd5bcc4455468399628463986fb15eab22a5eb756e4b44955650c1d1525b1710a97a4a51ad6fb28240a62177074c52350e258a3746a98afb1f68be7c509f68bb1d33a892319658d15214ce4f39) (k 8 18 0xb72f451a363156e65976939242b2dd248dd0d512226c3750bb348f271075a48c53c9128517a2258abc849df6bd2d4dcb0b37a4bf49ba4687b545158a8688dcd56d314fd1e662374879ba96cc6c21faa6b14dd11bb085bd2d5b53e4aba8897e9aa3f4b331b4826cfd494dd316d231513313483ee0ec53752b4344d9035ba6a629fb31ac87e9aa9298b3109da2f6998a245351798d66a246cd508dcd4c52dd519285d99a48c1d0d6a8b73156da6cc692b10a4e260e8d9aaba84e87226ada62d25fa0316d3253f6627929a90d242ae627ea2e5ed6563411ba6293631ea22ecc530dfa35c9ba8286ac4d52f43a9762897a5895e42b746193a5ea264339))))))
(br 139
(br 140 (k 8 14 0x4fc8fa5a9996f611233fade48d1e57e3f3911aac91fb2d0c50ecac4925a09921378f13f5565e92d8c4cc848725e65b26b2b91432f58265a7292893494b732d2dac8ada672f4e6da17a86ce53f43cb297a6394e6ccbc5e9b3251b2b7b1b0ca0a8a1577767d8b30c5eae7639792f5cd0347e865156b564559768fcbd824d5715054312b50c5b97899a57774bed643d65965052d282bd4d64acd0fe37ade9f8cfb1e7f5bc6f4fd822beb78de9fce56e4cd2b6596351d5b4fe4a16e929827f1be86305853753f62d433ec5b9826ecccc09b296acb5b97c9ca090d37582c4ae2ac8ea9a84d5974130d922b35b4fc9fa4f41545350d99faa363282a8cae5e5cd5f23c3666aaccfe862e4c1334c30b8db55d4b4ddb2a967331) (br 128 (k 8 18 0xd51c4a3311aa4c91ea51765e99a7b0b7264cb28c8f52847a6c7f369358aaac5899a5d986971625e98e06d589426a90d2b54d528e62a4fa53522c131e621aa6098e7f2dc90a6ca95c8ad2ac971575147f92a7a9d893216729b31d9a16f4f1b249a9e9d96e7f286ad96f2f61bec146a598848aaca9659365898e5e8cb31ca0a7a99a6d9a2af635cd2f17b1b4cd8628298a669b2a5730f1412c56e559762f5572859a5658611b55ebe47a1ea11865689ad7d6e63b666227292aaf3f50e772329e063a853b5b9625dd154a3044dac4b713924d4a9ab1c56aee6211a54a944e5828d95aa2a1ab15059add) (br 134 (k 7 16 0x9db129cad223e9b32cbb66987412d2508b28d2b8da54a6aa9a44a723051b49450a76968d35925eafa5b392768958cc466865b0d31a18a332eb2282b6a9a35a86c4cc53b25ac35651a6292d938c3276988fe61d0d2731672c91434b8e630a4e25cb112f4c5f64192e26a5aa72dd86d9) (br 138 (k 8 13 0xb1ab2fb282ab374a08b924a9ad8d1f4e59a43d8613992cfd1f4bd519db045e9972725ab88a9164790a99e99aa532ab294ab9a090f374a92251a1f687ae5aa43e6b3118ab1a4e28c8faa9f68f85cb2d4346c5298a5ca8c4ed1f4494349d72d524e4899a449bac1988978e26aa8235662b9182cd27a98a6a5498ac39cb24a185cbecdd48e7621eb9618a0cfd6f4be4e98865a626aae5270b94c9aa6092e53b0d9321) (k 8 17 0x1232ac8928258b746e9f61f68796ac349c9c8c54ca8a46d525e9760ca9b134c558847d525ea729b2ece2cd19a3eafa6e97d2ee7a349aab9a0b045555946a9a3a9aa2249aa8244a9aacb04d516e5392e5db0d2712681a768fad2c4a6a10f3cb04adac90f44b35620cdb8b2aaca4e61ac67231a62d04694d47535423d3653976939865bac5522c559534750ee8f996d55ccc41969724c9527a2ea5a3e90ea9274bd24696adc3892ab113f13c989027f4ed2f215f6a7618d51d54d56487af4b15cb64a7996324d51cc6114e4c597274894f5bd1f1392248fb05626acc43fa9e65c9d362b429df64ba822b65a91a1eb12625894e29d23448b7274bd62b64539622d4b162b25862dd393044fdf65aa1e44982504b16ec949fa46609bb3d10f6a9933125ea28a8becb5324dd9dad699c7c64a8261d736e8a6a15274e5f691d0d7321)))))
(br 145
(br 128
(br 157 (k 7 11 0x92add3927e35d5e4fcf2505ba3864db56af4fdf7570ab96c2b2ed5e24a61aeebeb7d0c2bd865bd8f1fc9f1cdf69fa672107f1dc8714a66a5cbb27ebe27f1e5749ba86c3b7c6c2344f27c6fae89aaae5ed7e4ac7a8307) (br 152 (k 6 11 0x2b42bd86fd266c118666972d50ee2c4a55954196841a66a5235b2505431b10f4be8292c1c2ad620af2e5494b5629abee9a6aa6721) (br 107 (br 187 (k 6 9 0xfb594a09334915d4c8d5a0a667da842ecb326d1a23cb32ed427d88755af492a723ee5e3ee863eeaeaf) (br 192 (k 4 6 0x466ba9915e5ea5b2522a90bec5ea5ac3) (br 197 (k 4 5 0x2ba993ecc318f5ea5b25) (k 8 18 0x87a5e9f9194d57bd5af4af2329ad249aa9b570994e682ae9f661d9446cd5998d5a08d57d9574b64a524bd4b58611b5752446a842ed427daf4af4cdb48793ea3b1e54e7e5052597f6c5091a5d541b9846af4ab23383b293759eae41c994f6925748ccccc7a9296d048a9aafb29296b0c3eeae96c96da4af44a191a9a93f8c84fdfca9aaf2f25f8f12d46a6a4dc3ca1a7292a9b3fb6f1c4fd2fa191a5266a4fe3220f7f63c9ac3c8ca6aa1cbc6aa4b3fb6ef446a3641d1ba490746d2fb292fb993750eae4951546497c8492c1d1bb6ecc469434dd67ab94db98c35e6ca4f6925748dd0496cccfb25ac32ae96c96dba9125b893252b124b66a6a8fb61cc3b2925a68fb5954d5255d455352348da0f192af25ace7ca1aa241d254d92546899496329a8469f655a7250af5414d483a943ed7aa693a46a649ca4ad5b692b95)))) (k 7 13 0x4f93a398be4395eb70fa4294aa697a56d4483a6d430af4c94a5ec64466663e855af52d929197da8217a96c94fbc585ea5b2522a569aa58bef025048dccc2ad7a2f58942c94a1a2afbbbb34609aa5689e8ef49594d915a1b24e99a9759abc2b49b4694a7daf6b2c3))))
(br 138 (k 7 13 0x50c7d98f511c49da366a9af411f6928dd638bd27a4fe925ed649ca86aba373b15f27a0b0492a364bca1a96a0c951b59549ac92f4e525b68c146ccfcbe4f190fb5ea6a6a9162e48f3568228261a4eb94c9594bcd74e633210d55c8c35059a46e764be4ec9) (br 126 (k 7 13 0x27630e5a549433126e98a4ad94844d922928bd6c93d495314ed8290c1c609b2304bb528af5e82bd3fa0b04d93142f8e25957d366b69baf64e2f58618652af46097a61abc2457b45ac84f55e6cd06631912d224af0c157aa4a198861a4a62cc5b30f) (k 8 14 0x276504a0ae67250447a5e8f89b3499ab10b533562a91aa58ae6622833b25d316c9413ecb531e27efe3ee5ed70a1dbcde3fc9c2c4c94d5f6bccc6430732612735e7a9aa6461a62b7978c928235d7a2948f30d932f609712e35d3357d505359c8aca8abd2929cd05353664a284dd524bd0a0c7c48af4d952d144e57a304a14866a5251fa09355068a524bdacb5c5e9929aa4acd0ab35e5e56c9b57ca09672f3f84d956bd5058f4bcdf2719a5c8b59b8c9505358f9416ccc60f192a24ba96ad91fb6949aca8a23f35504813544d98647d9a57ac46a91f186af58aa6621ab315c9350af2e5ab316c85ab5cc32f2adcc6430f))))
(br 157
(br 128 (k 8 17 0x13936427e4fb5539505f66e89fbee6a50d4d4e48528ccb9689aa5b43535579b8356824caacdd97c54354cd7d8cb3368296857df5575a457cb5371fd3f4be2b2b0c1335f6a0a5a57d4b5ed2b169af8a0abeae2f67efb286bdcdc5ecb62b2525e4c5424b87eb046b972b10589faa9b04cab4d34535824e94225cb721562305b28d3565b8c22bc873990a2bd694fe2abd15ea7a7f357d8bd534d92e65a0c1a6a3460942bd2049994eb10af5ea45bb211250cd92cbc4fcd5375585ed04a097b25969ba50c1c4fa9e549fa4f42647f528da4b94f1fc9f83d054230ca75346b9966c99b4119ab12e458a84bd9685897aa5335bb1b) (br 144 (k 7 16 0x988d248ac4995f4a12fb6514f4ba63591392ed822de57a9efb4bd04c90912ed6264b74aca826e99297cb425e9acdd56534b91734115a5ca7abd4d5f650420682b94d5ba24e539f6b94c465982c364c545f562508c1a09ba96bf4325869b850a5afd6b9731b) (br 126 (k 6 11 0xc14e4d91b2a4a732725624b4152527609254b5b30d06fa58618fa4894ab5a092f9b9ba14e48cc4c349d6214a93a85b31b) (br 138 (k 8 16 0x14afb52c7dd04dd1257d9ba26c194af3347d4c952b927e15ea31fcc78f87393bec9f95e3fa5c2e4c597a4eaba0b04aca9254941282fb4dd4a182fb1ba969f63ed4b415c8aba96fb4dd4128296ae5aa9acc43ecc3488d5a898230ccd5250d3747d91b27c7f47d2fa192f556a2b90a32645d9c572c51495571abdc9e82354c130c86a943ecc3a8955a0ae67218f4fe0eaba72a1a36a094665a9c32d4e60d742e60eaba866a982fb0a5448ca659726295260b0e62c9) (k 8 17 0xbb6a8c51765698a63b5c7325a4bb34b95893508125d369897293d05822c45cd046eaf5354c6721825e95262a4e2f4ad3150efb18a5c8b9a4a62b56cc1c5aa5a6ea925ca726cc6c7d9ba16d32d426ec7d2b4948da668fa57791566ece452e4b49a094f13eb159449682354ad16e5a6ed643754d589ab39282a69ab4912d2bd2f4ad6235692911f68925aa1989312634f27d2f4ad1f154354cb28c65c6d1faf9fc4acff5907f30e87392874925a9581b18d4a4392d61ab2a4a34c50c397a72b7a3f27648a4a62ac94ba6ad457a4e99a5e98a56fb0d52347998b0a3560f2d0894c497304b161b25b30d)))))
(br 160
(br 151
(br 85
(k 7 14 0x8ca2aa51b8659b281a44962a519324fb3122a908afc3d21b1a8ab908f27d7f87a023161a81a2a464c510d65a064bb1b348690d26f1940d15989155ca424868aaf051a963292a1a29b4b5cd5b83a422e62a59b5c2dcc586a434f2c68aa0727)
(br 94
(k 7 14 0x6098a5cc3d0737449cd799922519b230c5998ad73361e49e0f194b435c9149e0e8d8c32be1f211513663262860b5d4f2954550bf441d2d494fb43dae5791b668fb61a9f0121e234c96694a5790f4b5862352d6b98d4864f15)
(br 76 (k 7 13 0x43cdd0a15c9ae87c851f40d1b1595161e8da7290bf44f4c3314d733582176c3335930d27a6e8cb18b6361853a84770ca59a4caf47dae315516689ea37492bccb93c642e61e7d9ba30e330110f618b93259a4864f15) (br 166 (k 5 14 0x49c98a5a8da028aae5694e45aaa4d91f65ab548aa9490982404c1549b28d0a586a5a49e2ac9) (br 49 (k 8 16 0xada670f40d2720296c6d1f1429c9494e5830d17315127dd8508f68fa35351a4b759a6e49d594dd03191194e4b948490a336d1156096290973816b8879728ca2b5b22a8fd2d032beb9a6eaba9661c6c8cd0e622e4d94e68a4e50747d21a788cbf5074b5214951540e4f7119a5c8cd2e4c311fa5ae6adabe62364b9a29336ba4e2e4809b25ca33312862e663815b49cd1499a068ac9ee3b92368f8c186a2a24fbb0a147d1a9a8d25bacc814de322e56d237811196197252d7347d0350d5e50daf31232c0a2acd29745296add3c8da068ac9ee395) (br 202 (k 7 15 0x334334dd8ca5a80a1a8aa9449e7e81a1aa49146c895609745c9b260b3286a06a49a460cd486ac486a2ad512d3764a7e9495a481284c14e61a8a95d68d994dcb6e150d5249b9a53530a86a06322e4d92725c9b2b12737d2726ca5a8c9ba5a97490a1a9c9a53524a96a1a8aa02908cd316326ca3480a2aa51b25cb56e251) (br 40 (k 8 18 0x11b1726ca3e81c948dc0460c351518147eba284cb3667e86a92495994353d34a6a285272bd813651f40c6441e4a96a1a8aa7290a021aea9314cd40632404c56c90146573712026c98246479164a94c5013651a365012e4ba364d29a8a33f457b054a435015890d455aa4c46ca349c8546c9a45ca725d2025ca426ca72b115e66cd45191e9c9fa60a946ca725cb56e3cb09d93a624348a232aea8a7ea2a86b04a14c521404d9469812e4cd1b25cc9c6ccc5452e8cd9a9253f4aca7266c35211fa45589313f50143521455abb9) (br 106 (k 3 4 0x1251930d40515) (br 100 (k 4 9 0xb1cc545334c349d2d53c61a9e6299b0d) (k 6 20 0x49caf3342c69b9667710d854fd618ca5a46e0281a1a8aa946c972609146c88312aa5609745c9b29f982cca0686a92690d98c9ba96a028acd480a1ab1))))))))))
(k 7 18 0xa7ab26b99a5254b628bd95c3c6b98693c6d070b187a06839ab314e44c61e81b64a297d576c230cd72b393296afcc636524bd2cd3f3664a1b5591fd335144ba7ed74c606495f6304528d23898a54942d7324609933183c642c61e30462ac5ae57a4f214b451a1e9c86ba4e61a34d51273e8e2a56088cb35274ca42334a564c5412b87c94dd49c4f5ae6194b1b60a72909b2fd10f92a5635cc38ca2b01))
(br 163
(k 8 20 0x4042a2fb988fd3161b0f2632b2027ec6c365394c61b2710f3f6620c761a8a669730f808d783c946b8dd80a3683a1f21161376b298a72be8fb1865a9f6b0d643fb88fb4aca2166fb558b6b5d272452b10154499a96b996c2f2e6b34deda35cf63ed2295d65323ec83a027db5c3b8ce6388d3f55ec3061dc6da2acaf142b34deb2b1b347e96e57c9d7a3357758cc349d3131cb1a628f64c64a490f3ec2db2f32e1e81b349ca86d7273454c6322924068a284cb5259a98c660ea78a2c665a959fa2c6a48a92c4dcb64dcd5d493ee6266c3c6b8c166c664a1319ba7e99c0426ec34c56f516c70f41e42464484fd5161ec335c21ea298f814b5038ca72cd8da4f35)
(br 166
(k 8 17 0x58a932519681a0e8faa415598c3d1b92b652d4e43ed12b4a724c898c3db32114f2aed70cba5a9f3128a98cad2d87a064b6430124266a4f153243ed72989ae15efb61cc387a3621eb1265390d5a49129ccc432d8632d039388d52b2498a1e2be26aaac952cfb43d863ed0f57b661a9685ca930f21f2113187956d947ca48d9989af0d40e4a2bd492a493a1e96956d94e46ea5b217e85455f92a92292d79aa8a1525c9b32598a5b0f40c4e4569b2c32f45e982d72e5f6969336ec84242c3294d77d861a34fd879316ec351b80901325210afc061e9ba5b255762b2f)
(br 169
(br 154 (k 7 15 0x3052f1af071776b8cbb186b95ea1ac8a19434e5336bc0c5296b07608c1a2a424bcb750d3932d8626f0750d2f98c6430e32a895129592908c198a4f1525a9793343d15619394bc22cc78ca9f0756c7dc852d6ba6301162809b296a564061efd) (k 8 19 0x9bcc5454e44c5278ca0286a2b5f08ca2b5fb199a4566293e9c8c91943db24567236539108b44c5278ca0286a2b7122a86aac466a2a2a726ca6425a7ee547edc63293a2a8686e9339eabb1949c2be32fd514d9232a2a030d4e48cad29ba1f2140c335272be3290a73154cd648690d2ac9941e4287a3eb124e81a5a87a3e4b6428ab5430e922c6cd196c349e324350740e7249d0747d03988939570d9688cb0d274c62a30cb949c93aae42c927aa29fa9ca0e2bc65b0c1ed664789323d82b48a5d667e83b5c2d4a74cdae66987638c88ca42fd93a068f9632bd5d25ac349e2abd))
(br 172
(br 151 (br 140 (k 8 19 0x6ea15753f45aa667daacb98b759a6f5f15ea4aca2ba80a436514aaf1725295e93a84fa524af7e8a14861a2e5016e8a1544a5a7aa1abe5b04565a922f0456594257d8d3766a64ba9fa54501285214c9a443cb53f6969995f5c4dd9e98121b65a18fd9b8509f457bf450a430d37460ae248b35327514235d3755ae2af89fcf55d3f4cb434dd4ca045585a28a027e982196c31f45a9baaf28450b5ccd4ca34b2a92968c140586285494b59a98cd441ccb28cc10b6be0d4c13a87d294a11ba65ae450b353219b7758d3149d56c90b97d8b99996a2e64a61991484a141d01624ae96a61a4ec1584a8c9493bf6da15250982d7166732446b8e6a51aeaf1965395f270b335d8254b0c65ae49e1868520290a6a8aa645c94654c9454bf44ca84d240451996b9244a52bc80a1e3796a7db0c7dadeafa66a5a3727c3850922b92bd6ebd) (k 7 16 0x15d87cc5451331f699cd53187c05074ad2d4e52740c52d5156cb9879076c8989865c99b0f80a072502ae96af9f687ac4d598a7221e83a64d56c856d6393b2ec4ada7f1325550c8d315930d192609ba325259890f376031521a5990f4549198a8a26a5ebed1b4dd2d3250f455862c6a1c1d1546d0f5c84956383a6e8da2ac550cfd43dae58d074564f21)) (k 7 17 0x2ae65d2d3787a06959258d943310988b161c94a187a06d94b4c921e99a37210c3609666ba622b6b5cdd3f4ce425153195a0e81c0430662b0a7280a4315202405252ba9e88d5eb05ae5155e065af53d60ae290c3cfb4058613750c1d4311acb49492a6661b059a5966319))
(br 154
(br 128 (k 6 14 0x9292f4dd3364d86a7a8a30c6cc9662968bcd153195c3c999863ed554e52d6ba632125e2a4c16b8aeb06631526e4fc575336098e61ddc52e0e97a676d6b865a94d9304d730e8b19) (k 8 18 0xbca928d9a4b1dc61e8f8bca928d4be0e6a94947d1b19b0758cc45456d1373187a36d92925093349582b08a1a92449c497a868da0ea124a999332660657d3f4bd4383b05ae4fd494956113f60c0ca5aaa4ce925a45b1fe06cd3eec624a07db1d2d4955582305aeb093f30c3d862723345299ab2af6c226539c0a8499a0ec1a28dd0a5586e2608a2335935d16b7914381a9c97b0c296c935cc78396efb98c64a28a1515af2d0a7adec9d8cb1a8b6b8793d516369388db5d6b2b72783c84146620fb98b35270d598b0d921618ca72cd545274ca42465514e5270bb2a6dace97a9e8ca464fa56b0c07dc4c65ae93aa35d60c5446c6ccac5890f6cc952798887cc69250cb18391b90a72fd))
(br 100 (k 7 13 0x49cc50c161899c9d4366d241d499618fad921a4f5516b49eaa2b18ea55e84ae87e61a3771668c1264ab28652cd9aec1c558de6194efb93c6429727b88619f7718c87dc354fb294f55cc44364e9891b43d872116354586aea425752193849ebb712ae6315) (br 106 (k 6 11 0x13152498c952d1861b2b2912b1296449630f98c3486ce42e48d98a5b151151fcb73f556235513f61e1730f495037dc0487a5b21) (br 94 (br 178 (k 6 10 0x21f214e5034f487c048089cddcb32029ba92c141c5998283db5ae18290bf4dd30f0793c64485398c9ae66a4f15) (br 196 (k 6 10 0x99305ae3ecfd93ac71907136632a8c945c632a8c5492892a37333edae61ac6a7c044552d6ba8aa7a4f21) (br 202 (k 6 11 0x1213f45c4c5605636b951669254b4fd93c649091952e4f15143524c3b6b0249555b18dd5269f0111555893c651f4854339) (br 214 (k 5 10 0x1fa8ac848aa5b014e457da95744e51fbbdc4a8a879f62d816b95b4cd1b52e4f19) (k 8 20 0x4953d4546b99aa7c053913349492ac29958d5d6b96362cfb4cd1b56e4e1f692b5ccd49cd2133576c6d72432740c6449d632a2a5a42a490acedb561556329c89cc654596a0618aa8ac719514c1485397e86b99b193054940e4a25a92a0e90a36d723690ac292d8d4f809278adc441d0f90a721425c982d7151b8b34a1a9652cc17d9fb278c921305398a892a66d730d4f80f142e3254851a3c96a0da3d96644a0f19454c113d5763296a4b49484c0ce5ae465254b551455494e59a296264c17d9fb194e47ec851b40c8cc564e4e68bb9))))) (k 7 14 0x30d6b2661e83a2b013f411669166024cc345a91a264ab1d455ddca8abe9caaa9edb5ae1bb3d55539545439395d3ee6319232d921a3f5564351faf898a429cc352d3f487a0e90c045cad250e92a8a4325b89393f45aa5b2115149e42969fa3f499809695264b71d0830db29cc352d2429cbf490a5681a0e8da1f01152a4c972a21eaaa5a6cc3498a5a9cc048faa32525a6ea1f21c48a4a730d24f21496fab1)))))))))))))))
(br 106
(br 142
(br 108
(br 134 (k 7 13 0xb709f4d9295664e2c46924c79204c3102389f56eb515926d132bd6aa103e95eb52148924457a86be5891b5364ebf122268b25096a0a39ca52c14c45a96250adebe20699add2938853d22a74ccb512ec3a595946ca499707535294e52193b246595353d3d544ff0f) (br 146 (k 6 10 0x4c43e95e5cd053704fa0d6f2303e91f412e56a47d7f030ab919355fc4c57d3549d7e5056b17131aeaa20af5a93fb4d44e22a2891c66b0f) (br 164 (k 6 13 0xafadb6b4d53914e4596a2dccb0b74895ea72648b2d54248c8b142a72d57229c9f2f513070b95a49d2257e9b8488f2b996a8229c5b95e5f9834122c9950bf4449565f96a4d97303) (k 8 16 0x2723892ba89235b9fa6516e7e9f42deb2a6ad2a8e749ba0e5050f8f9379cdb483a724e521bce140a33fb24a551ebe324b55b91b9691b5368246d419a83fa9caf2469b2360e6a75059296a461f4af23ca55356ab78392f48d4d41c5465e83a467f46c97a468dcd61e15696a469b46d3922e8dcd62653c5c87127452944fa44da4144fa4ed375e54e3729c8c59d46e66a7a84558a2108623894243d3748ca1489126514e999872d09db689a142b730c8dafcfa32a9b417ecc44e96a14148d6e5ac1c5056e5a97f031925aa831712f9ac3d4257d2723693d049d95f26d829ba465793b5a97b070cb304bda08c15fc0d1316f52ea28dc3cfa23f4114150a465ac1ca0c5d1343d733d))))
(br 100
(br 154 (k 7 16 0x196a5204b12d40de7f2da9e8c2b72c4c14389885ab689a872a830a1d3a1825893a26a7a30a1cd210a3889b314e54a2933d66a8426258a0e87509866508fcf68227acb4ee4243d2114f9eb06adb6abc917a8b2c5453d83a367d91b8bced1f989f45e517b4aa25d4b6e758928d6146e764fe3e0ca2693a8730cdaad2a28fecda48b1304a352542998a2d267289) (br 147 (k 7 14 0x1614e5294845397250855af6fb59d1f2e45052290a860e1765f972fb2851f818a8986ab274b9484275228da42a18ad241725ad25218393b8b9514862b3d2c2aea7ea685fa449eb04bb2dca12c4b5097489823696b4ba484893250d26b22c2d0ccc6d2c5b19ca430d) (br 91 (k 8 15 0x4397349284196539f662123315093d6c52a25c855c84a972a708552d225cbecb5a494d90c1c0ac8fa829697e6228295a5eb6a69314f67e1965ccc46921498cb51f23efb23e7da54da2858317049a9c9f489020e2552149d2729091fa489d40a1d4261896926811f649a5a8f996912845191750a42855cc5441d729c84a5f6911a4592e4a12d693032629c9174ec5a9438927f5f9e860a7295146a12687d0cb3e8ca9110e48a56522064aa45630d) (br 182 (k 6 12 0x43d07455795245c92a50d049e93f575334b6624c6d2b0ab245d034367240d0da48839f687a4696cc441e7b41526a27f) (br 168 (br 42 (k 5 11 0x4543541ca1ce871268ca41cfa32cc731142329073886a1c4c326a6349) (k 8 19 0x14120f61115ce822a24a12d23fa6687a2a8388a7126838cec5c8e2a147cca5a50f3ed3919638c1cfa43d2d57438c1ccecbd392b665d343b3122e87a0e1f42890e2ee76a69c4b0a0ea687662908cb9ccf41fed66553d9c89fa9ccb2ec9da9e43aae0e06d16d765f942659c607492c2ada0e9584d1173ed0f2d73a71284350e261994839f6625ad0713b3894331485399e9072731530e922b2c20a78ba2a712848ba0e7d1966222e28a76a6cc5214e67a41d29454c3a48e4134539947d25e7da2a839c66221f3141d2b5087d10f3ed07989c483a56a1b087d14240934539865a9466519687a0eb928291a1e7da0e719e8a11c4559be5dc1c38c0e92472c2ada0e958a6c5d0f41c9dc85399e8659beaf99d5754d4e65b173ec4fa46276a732cff0743e6227b39122304ff0727655c0e9263)) (k 7 12 0x2f230a730d179a0ae44cccb43d1fa0cf45854f86a3e9b93b9eca47da7a4aa3e86866922ab2e54246d1fa09071469ec5582b0d245c90628d3f60542455334e51b2d29ec1d619d907436928f897c3d0d4e5961365b31))))))
(br 96
(br 152 (k 7 16 0x26e9197f3b25258abc44963491365b8a89628927ab926e92a7b299d929c09292e55e13d5296f298f8b11b43fa6a7ea2475a4ad45a8b1172b54d9691659116ab90fb59525fa9a8f409a9eb02691d6d2d49122dc91d4672a4ba21a5494e443a24391d47da733dc493d454893f535b8973526b2a129211f7d97e8796a7116a7d94851a1f154f56d26d7341) (br 144 (k 5 8 0x41d2b2a30d1fa9acdc5260e8da56899fb2326b0f) (br 148 (k 7 13 0x1492550d2bf25312939fabf4dd0f236878afd847186a6e17e87aa2715864a26e95434aba485f90e55c0d1545d0f5cd04b5a8ea89fa511f65597e57d7b52d3792a1a47d251f50da0e94819512068bade4a26c17afb38972b79e8af86da42fe4da2653c35a9388bf94e89c3499b0852d415ba8eafaa2719290da484d8fe93c347d136a8c951249493cf572b5) (k 8 15 0x2dd3519f5f5f60b6fb21d427f0fe6d1f7335144db4258a6b6910d5b8bf99a6aa2d2c89a8a99c8c8aa2693cdc5e93d5084d96e40e6aa8cf42dd5f9e96385b496920e879333db68c0ae681cf56daca721f5b51349b45426c9a8ae344ad1f81a6e83a1f6d3425b4d7c6a2b8510f2697340d425add91e4bb6663e6bcf57216e754f51520e156061e8ea41c9a2dd274d62aa1058bee362dd2781a5413542b3b42fda48b4ab29ca9224f4938972fb21ed7172a4a731f9290307158a7b4933258ada30a65391325b85238d461b41))))
(br 92 (br 144 (k 6 13 0x12b45d0720e899fb231e48b8994ce46a12a25b9237eaac36b2d4a5fab511348dfabf49c2ad0756d314fd237ea2a93cdc93a6e25a9ed452783a368bd0498a7b0f) (br 156 (k 7 12 0x1034549da8c8b8a556d3f81949585315062a2c298a831531d7c50a5aa0a7e4d847e2a97ab6fb48f3e99d4450498a3f2d8b89ea5ca58188fbec8fcb52325aa3504a4da62ab749c5b6e61437398a9e968a148d2d898937d93153d139d94d225792e29fcc5618fa92fd) (br 160 (k 6 11 0x1f66f24ca5081a2e97295f68aadc52a2a9b26e8fa7b275444fd264fd0252ab245d150c626a7e52c1d6e45cb496b074553731) (br 152 (k 8 18 0xb545c8ba5f1525f0f48c17d262e889e3d3f4093b47d2d5293d5253f0e6b291896a95294fea224c8127f592d2a548c94a4a9fd474a247074bcdf46f2e2d52d48f1214aaccb4fb4dd23bd8919264d25aa54feda7f1565a9f65fa4641d4b2fc2ae0efb4ccb534317a898c2ac915a4a12d60e2ad238993b8a8a3cb62e9b23e65a924a5512bc91c7cc8d253b32855a473b2bccb526d25a45ed49ceb2ab6a9b5116119503b505d5593e3892348de49195648cda1e885268bab11ad536a25b6f22fd62a5968ac98430de4206a22514932d564084baad2689044dd5951a4fa224cb295a8515c42bbad5d6a239524919341cde4b150bf45f83490aa4a3e65645f620e7e9964605b4b92251becbf48d4219d535955b6a22876a214a51744d58bf44b94a9fc5d072b2a9c565ab7) (k 7 17 0x264b54b49597a8a9e412b4d9696a610fd308f2411775a52b7e86151e4e5106d19451694b5a68a6bf52744b0a26cb7b4a7e26d272de2a25a2896b4d5a495cfc146c315d89272df429111f35e7e528b73f6d37126e45d2d5b8b0bed2b47dfa93ac4586563ecb543e4b51))))) (k 8 16 0x1159ba5a16a4d9e5892dd5149c5aa4e994e67aa11074ad3746c96a6efd44d434916e93c345aa929c85b89d5a9436d1429a8d45916e4d142651359d95f2521e5a8b52ed3609b2d1453b28452922b57e91b3f4a147e6a89142448fd2de5b590b75d8bb2dc4da6a5b95eb5245218389148551868bb4d627492425b8a17ece5633112547e0689a2e45e624a87dad4cd8690d255614c549a893f525311f647a5c1b48316522bf0a57da552d5b87dc3537939fb29)))))
(br 139
(br 144
(k 8 17 0x12d25ac95e4592469692d98a6c0fac9264910fac116f451c67a9288fb250f48da25692380896b644d48d3eb253998b0c91898aac8fcec8b3f9014953153cc623e98cb5234d85067aa695a2369796a46830bdb2f2d1f4ad98a3e6d08dcb53d536629cac7335b8bf2853d2b43f9378b192a2a1e91a6533a1ae42f4b55ca522733d143551b3434c6464c427f434c597556489dcf525a0c9c2ee462635548caacb66a2e52917a50c8cc93664f13)
(br 128 (br 135 (k 6 11 0x30c28cc12fe626199a2868a7f19a4f97261947430bf1ce624397a668d961a346c8d950d2332d3361a8b35) (br 125 (k 7 12 0x1291394d4b98188d2e5422e5b3450ab4c8f21830312243af65240ca12f572516722e4bd2fdb3270894a4511948d42834da57915a5897f392e5422d4bf6ccc45a97625eab2e4a71065592ea527db253c9f5eb0c50c9bb48f2bc8bd5c8a12ae859cb345454349d3536861cd52f0f697c9cd58b681adf165b52313eb74d50653d2f27d333b) (br 145 (k 6 11 0xab55cbb214ab8bf1cd422dcbf6ccc4575b266b0c5bcb72ecab4fb1e10699add514d57e26b559fcec17b554c6525ca766c89b30cbf4ccd99ca87272ae9c9294e64f13) (k 8 18 0x9aa1a98e246593d576065eca437e7ab913159d0d469394d542294b95a8a52056b27698986b754452a8f2726261cd4536528daa879263294e451d35948a530e725cd574a59c3651a5acc50d27a9ca6aa10a55aebe939274c4c39a85354b39245892e56e4a51b55cd852d7c98986b71314fe5295a34594d92dac66fc9c61cd72226261adc46d44a3c9c55d4aa3b1e46ccb2ad6eb5d7f0e4e51546d354943054d9c97355be88da8f2727294a6261adc8d061a5d96b596b24eb75588151c6f5ad164e5338dd7ee614298a8f5f24aa3abf512629d8bd5c95f61aded2bf0cb2f572255b232cd94c9622e529365355f9351b2ab3c8b71c53526d06364d12651a40c994ec4797ed94b893adcb12fcbd0fa2697ab9172cd0a55ccc5424ed451876949d891865eca53113524f3d6354ad92daae8df9eae56b41)))) (br 138 (k 8 18 0x1734f132bacec92c9c21eb9a7a46282fb286765064ed10b949e7a58e1a2a28fb0c96ae4a8c9da2c90a92edf6879122be54a4f8f1575865a4b61ed0a82a5142aea7a57d659695da0add7227a66ae48960868cd42ad9a9381d4f4cd2746f48972a11771066f16543731714d487624912e6ae8521e9a893cf53557682cb2d2c3ae6dcae22c90a2bb699aa833b1f665a5e2c757af9bf1f2be47c59abcb5933126266a7a618324fea6a834f58d3b25a3359331142294c998a8249061bcadab092d326626d142b0a823258959663695c8b72ecc929eb913b53cb97da46c31422e5933168866a7aa68b6fb27ac9505236084953d27b515b69ea1952b91824b4a95ccc49da5a98a6d473929e668cb216622f4cb3264e16e5d986d1434cd96a4729) (br 148 (k 7 11 0x47d2d5dc96b34cb0fb6c93f658b0d4e5b2705ba9db2428c95050f65cc455d3949d925fa5b1317e9a96e2dcaeb64d116a87aaaa0ae68a28287ae49ba78bf48d9a48c48a82d91354bd3f7da8255e471f32e622fca2a729ac8e2725) (br 150 (k 7 13 0x4fd230cd4da4e5c541b485196e69123a8a4ea39dccb5c8b79c95f15c832c5533112398951a2a764e5319391f61a26d917254a4e2c56968662a0a72d1093ac458aa6621314eda2a9a08d15a6721862c527236e255f2b312764ec8d5299b416485851b495228998731545b30d) (k 8 16 0x30c4ccecd928aa7a4e4eccd49c48d9a93aa4b91439da8a102bea8efb50e4ed9a0c9446ca550e76a793b47d9ac91413ee769394148d0f92a26d10aea7ac17d969304b15f93b44e463ed692da4e97b4148d136c9a23352744c93bec9dd04afa865ba4ec92c4d10a927cab2dd865fa26d986ce46885a6a2a0adac34ed136ccd49c93f4e491b42a3a6b573b844ced39344b64ec54982fb6448d2fcb55063e21eb96589d4d54d505b222661b64b10b14f55750a9a4f54d68579658ab2a44ba452744c8de854d6c889a9ad9236a1039d0a7abcb2ee69db244d989685955cd42429519d9692c6ca0a964b0db2fb1892a542b290a658c951db30f14264a762f2c965d061b31))))))
(br 145
(br 128 (br 91 (k 7 12 0x12a9f4fcb38bd534858aa0e4ce42b92ce8aa0ea5141495694ce762e62a344b590abc1d89e4fada8aaa6c31869a95eb797e2827f1bc90afd2f1d91b27915484c62acbba995d5067f2724aa0a4e9996f13c6368c9f4be36a9a564ce4331) (br 85 (k 7 13 0x4b19a47abc90b0c90cc483cec9fc4c285ae2d62630caea729fc4d313fcd44ea6ea68d792a5e4c4cd8793b3360e90852e6a9094d4aedb6b41e268d0ce3d91e2bc8f1fc9f214cd31f33838c34c53b9085a93261d2c5b89a6c4c642365655b4bd485860fb5d1825da644e5b25eb0cb58989fc84a5c1e76fd17f23eba23f0e2b299cf499cd49dd060e18697e1c59d5baaa7a9acce422e5594852f6262b27) (br 97 (k 7 18 0x14a5cd34752649504e6af5f29b951f893b02a52e4ad2d521948ea35c974c82c9328b3eee69316a5697634d248da4e898ea4c887a94952e69ad913e5c88b2fcfb2ed5a2253abd0ee13c775f8beb79153ecbb0fe6bc6c234fb16a6b434fcec9daee98a4e55c530d629dae268a898a2c9f87abc4b87722cfe3786fb786ba34b520d3e9b) (br 93 (k 6 11 0x1ae5f13d2f0994692eaf2fc5e9212fd5e899bc4795e4b17e2fd2f578772bcde5709d294d2294ee4297a7b0bd2beb6978bf3ed2a9f) (k 8 20 0x3345093658b044baae9d93eb5050a6529225394f89f4792143d26bd07da84bd4f92693ae49dad6236564d91643ca125cc78d6a59075ad435be764553695ddc25ca698aae2da869d9375f16a458d6b5a572f31841d9d7b20ea1a5e631424b9072b0cd4c4c68b10731a6c4e31e29abe15a5e6359c6b19852ef650e766313c4ca82929a32b2561b16a6697a8b276959426b1f88b18d2b4550f09b3f53531a0c9624266abe304b1335428798c60a342772725e42b52b825c1c26b8b83b361fa2c48516b3d0c4c4cd44d177b0a13591345dac52d3751d6f2678f8388b5ee869b2272b3785c99a5e9ac5ca6266a2c5aa6d3eaf22aa08669731b44ebe43c5ac86a235d312945796b139a890cc4a52bcae96b137e8458714dcf61c5271b44c9dc864ebf))))) (br 138 (k 8 20 0x27aa4a4aabcec92d64aca93270a26453d40854c8b2fcab6fa6e7f26cb750a8219a5ed24ab97aa4c953d608a6b05524ed4144cda1bea1506d33912d1f5855ca4a4caa252527a08895e4711f5412e583290a0cb55d5b57217e55b35132e542334a544c49e8287ae5399eb24a187d6b6b256a6e898ce95a4ea84b9a485ad729bacea4a9b3b44d279ec844e6be3aa52236a6cdd434ad1f2539d143a8a433d27a4e969aed249ca53259d92d285510c94fea33b12b4fe7739b6850a1ea915236ce52126e2609d48893490c9a49b436d055129a97c864ed1) (br 126 (k 8 20 0x13e978d94b4511d53b6192d5d8511d4c35fcc4989a34127a9dc842fe7a2fe63290ab27cbb2dc9dabe1a5896d4615e53d2c556657424ed2dac92d2c69ab998854932af12d2d662b96893d505316c9595553190c1c29ab9989b31f1a22bcb95355f15eab0d9419562ad7268b0e620b55a57230cb1c8cc6520aba5aab98a52b9224d1acc3c9e8a12c4b9aa8c113d5aae4a915227d3b5cb7c4ed72c39882c53b98ae56d276894b5454d53dac85d987310df27d0f2366359688684c2269129eae4992a426572b6a62b1142d19c861cc5b313) (k 8 19 0x2bcbd0372aca95557219aaf60cc42c551aca8a5ce63290712a55e96b44244b93066229655cc586d92b25597e2ee5aa1e55aa45591e9b234a5cd6622a49b4d4469369acc5a21827f1828d10f366964ec98deeaea91312c4d934696b4a569dcd6525b4bf4d673132d626b3136457e96a297baba6b294e6271f0e250d313f91a9a8bb29a5367a2b54daaa633529a263534fd5b6f9a32789c84b73ec4b6629c8d74c65230db21b2c335e1e50e431b12d274ad334b72a24d89f5bae44e99a4b54d5b4ad33572a92ba66b06621ae5d95ea91ae9da273516a5da3427d5e5cadda2544a915e25c9f5caddb20bb4c9355597aa6d14a18fe4da6ad70bbb2a8a504df9e8ad2554daa9a32724e554ad3466b130d137d33a695634579c1cc64307))))
(br 148
(br 138
(k 8 20 0x86905795245958443e1b31262ad14a710fa5a4652f32d43ce214396d84c2296820ca71145bd0faa0d7454b3662b90fb3faae878fa9292f388b596e49ae48d2968286ae2790e20feab8da87d84511c5722e6628915e112936197a2ad6e13115791084ca289033cab47d17e87b3443e822ad0f3caf450cb7bcb9adab52ceb22a0aa249cb7566c32d5c94a9115a5050f5ca652110f868ca2dc87c3482ceb0a2fd0f504fb4def2434e21f687a830d1c6c20d77d97ea0c3471a485fa1f0d21a51a35124353521e5eca3ae99a8d14a54a1a66d066221ecd53572c112222693a44cd28646a244d504594861a2270d38855d4e41a26a494b1bcee65c3429cbb2953544b36623352d4c58557572c91492150315db4a1b3b7d93b2767dc9d1396854a869397649d035bc355d11386cb59225ac34be1ed1)
(br 134 (br 150 (k 5 13 0x25f4f44cd90c95649b3647da44b13464e669276ba9e484c0d84aba7265a8f792c37353e773f) (br 135 (k 7 18 0x1470c9558b6459967d83069a43a4c4a912a50f25d12ac954864aac5b22c89b2cfb0fbb185ea693133592a91c8a9b0d2f51c8e3eccb19a64996a92a9135ad5953cc75f131262cb2bd1335d4faf9c49891f264d934455b0489b2c0e93ec9afa344c48d559595ac1c4874994a64aa586186a91c54fa3dec618c3196abd1e6230daf51182a397e65865a946f5ad47618c3364b12beb22d653b0d47a78bf30daefd) (br 125 (k 7 16 0xfec11a33f0bf15148adcc950e76324d12ed0e9586cd2d6997cc44bca3272b712aa93f5439da94525336f84890f492bea1c0d6e091325565d96e3990f4911e5da7f03156d9a386f9923eaac871828194ab72ee5e5dcb9cfe772702dad4c12fe7621d2781853946c12acad2fd26d72d21b3319f9ae9ca9e24c7721464d945496ad993893a72a5304a8cc4ac99297cfe76c3) (br 100 (k 7 14 0x23f574fd3340c565862549727c8f29d9a30626244a598aa447d86899c44c54f44d552af3b27ebe8d0cbb1a3e9999aa792f55d33989319dd0c6c8a4b64cb9985ee7f3b4c55961adcbd9135593365a761b28f94498983a36f44be7e9ecee9653d4353465acb31cd8bae8cd1d2f2264d4d4c70e22cbb272a59453b486e61229ca94652969d97652b043652252d36ab27) (br 95 (k 6 12 0x13b4fd0318cfd32246aab2724eb724e7e96e7914a2ad2b49ad6a38932354349e764c5275bb0460c844a95e61a26d924e7e96eb1) (k 8 17 0x1234d122c11472dd827d27614f2735d1308b3b188d2304692c4a926a955916e30501b49275449b2deaa51d59152a51224d99657a4c57b0c9f1223e8eab75a86c9a26d16a68a2455b04ca44c609b3273f4b70fd978b1305564f9866c96eb53785a99a8910149513559766bb04f22769b07952af6a9262a7a7661b42fd12f146629d986b716ea89fb594183eb04ad22495264a93644f8ab665570e52b608c12b451489326157152498d7555809521b5b2b546d2c28ea991ea7d2d3b14fa5d7e4e4ed4b8f94b3365640ed29729e3067657d6350d334ae622dca9265212c43eb055653ccd16a609a331378d7334f230d2f27cab68455a5f8f1fa4b1747e9bc2d53f9d9862d662b7418608fab51c4790ca60a4521265013451a32c5595f3b1af1f0b59dc0d2f41)))))) (br 126 (k 7 16 0xd97dcc4950a2b05f63ee63491f73d50413ec796f315c98258afc9ecb43ee9e95857b04a92c248982b99e82d4655ca4c850655c97ed9256af089548c35cb2e630f13e2e693524bd7da8235c98b0d7e262a7ac235d5dabaca9309729d86cb2f4af29e8587a73010b2bee5eafa8251d7e96c9c2befb32e624a898bee929e95f30d7e969451833d27c61cc61f1f0c14fe0296a3f21) (k 8 16 0xc323e6cd14af95f8f9873135c4cc99ad6a94d48d559515ec93234a909fafaa359071366624fd8268cd58629e9895ea90af549a28d29f35a395d2ba3999a7f234afaa65f0f0cd8f957031821134b29661af6c12769aa8f315a8af9319aaaca6982c329a60d1e1e3647f1568d5fc4c9aa4e24e9ab04abcc4b49279ea956a2ad3549e6e2ac988f260a344698c7127c98cd460a63275f8a530569595252aaa5cf5ad13e5bd74ad2f430d73498a1d152735e064c6925ebec9d88d1c5864f93b4c4c35b8c14c64ebf8d84ca4c9fdac97a7e4ff4b5910a57a9455a5e4f9744fcfa989ae7da346692e5550a57460a5f4d27d1a39186a9a5e4725e2149f46954bca626b9f610ea5174934698c61a5e4fa8e7115655e8ea99ae3053161cd61f01182b4a7ea68c0ab28da8a6bcd61e1833549e2721))))
(br 157 (br 151 (k 8 20 0x193075dd3f1f74d0d9224b164b06929e9a21b2fb9c82959216ec99fd053996c3406b5ba84d72ae825253952e1b014c4a08b764aaa469faa1cac68a624191a52e0252e0636531405f69ba5b2521a9ca7a4355f989929b8b54ddfa96c6c1432dd9341344d94e61a92c7c172a5a3e86a85392d2a1cc68268941264a946a6e15f50e1b41564b88c311bb9afae6d4ad2a594b37eb257d43a0cc498a5686ce5923453996c547ea029ba5b21) (k 7 19 0x1625597e7dcc452e269b9f6d934446a6ea5837c89b68d8a773a5b6ba32cc551262a8a843ecc3989473d64a72569494c461bec9e93ac968c542953968cb4365394b626938346633752cd94b636fd29616e5f986fb44d4b286abcde2a9891583a5641e4e2655f5653792c042b26ca630147d13181bca6264c566e46e5b21)) (br 160 (k 8 19 0x87a06c136487b442acc34c8ca3895264a929c87d988d749d3168c552d1313663696a0e41e4efd115619ae93ab2a2c84a996e2a7278aa62929b21e4d987a57012965d95635cb6cc55556d373ee4a649434c5572f4cb344d91b23997266c061e496069c88d142b7263278da3e9694353d5915e46d25af969526daa1cc42a5a11853d60a6258a024c686cd18280b5e1a26230cb12f5b30f4b4286622854a2852d2f5af1b21f0731e46f4645a029fc9dfa1aea2a4f0743d0d908a1a3ec320264b345591ad70b934521509359b91a969934f23e56ebe9a8c9a1cc490c9e2b2f) (br 163 (k 7 16 0x187314b42d36d1a27ec3d4349e621765bbed2da49279cc344c53d50d518794b93c049399b032729693d5152d525fb1b41c98a0e689074de022a5012354387c947e96ea8a4e64a6e96a1f2109cd2c99a4f554de2644d4b4dcfb4e5019293134492a5f0187852a8ac0a62a4c4d074e5fa96a364dcc9302a795f0f10f4ddb264cc44c61f454b64335) (br 151 (br 144 (k 6 12 0x9cc54ab18241cb9aaa9a305fa8fa365661ab51728aa361872750d6986b2422c634c54535e8650ce25151a30ca1cc4d79ac3c83a7e20f4346e8b2d) (br 128 (k 7 17 0x149365829f94a989599cbec60a7e9894b4b0a4a7aa2bedfa5b8adbed5f9386ca674d5151a112fb508baadaaacc54d51539a5c6c7d9313361b2b103365f7252733709ac969650a6f072d24ca4e9a8a135d314d5439bc549a93faf9fa35ccd4c49a916d1aa6c3348f24c4d71155e996c311aa1b351256486b5c4d69639adf454c886a62a9ac6c32bc856c953263512a7430c398bf5730f) (k 8 18 0x1f7314f4b50932145cd2537286624c5379e898a6afb6cc6c98cac346932d5445248d28537989b24c4d983a5b1f05c962932145ca8495abe629685c95e61cc5354b5b30f4e444a0e57959365692b2b4cac29ccb93aac364cb52e4e50e56c919254a9a3f9fa19365365593f67e9e8cd30cafa1c3e622c4fb2d42ee0e44ab69fb2455976c11129f8a72a4ab2d582c308941d2250d64588e254a86cd2bcd711b56d657d8b7684c956696b4cc6922566cbec40d3315658952d99396ec901fd875f49cb7649b32d9cc3443db281a3e8685796aacc3507346921352a48da5ae6a1ab70f1266c8d983bec2b2b1365f650e1f0d47e63250c387a6e3433743d7252d5d12744972c32d34f146abab216ea124ed2b9a3e9bb7d920b998c3c57c5bdc53598a4ec9688d1434618894d59a5cb242dd922d8daa8a6b4b26264cde7315))) (k 8 15 0x21e4dd3f3ecd78aa5692c04d93244ce26a2c843666260a72688668cd25d3155b25393462a968d94e4ab7e8ab21d1514d37e26aba873141c2ae66a7a2b0f22a9cc9d2580d7c89a3e87860aa250e62c94e4d18a84c5571321d334ad15115364bf89c3c87b5c9f8084dd0e20956348dec3d375a4fb131329cb5d454c52790d4c7d95618268c550148553939015292d57adc56844cc45a5f696a1ed10a75c487182ab98a720a74ecc53968b25218a9b22a22754d98a3e8db65394842b4af47e1ed13ee4a2433125ad17e86ccc4c121e4de631317e9bc9c1328d644651e61e93a6f15226b1ab6ab96ba1a4e999319bc8602c3)))))))))
(br 100
(br 142
(br 91
(br 97
(br 138 (k 5 7 0x524932931f0814aa7290cf448a829ca42c512f32eea206726298331) (k 8 20 0x2769699621cc4658b29712665ae49509796b149d92ac113f306765dc7c978c126692b096d9cab24bd335ee62304911265fd25592929cd8432e36aea729fa2e99cc6be4c55948736129a5b6497d24afb2ca5a671fc893b52c98ab2b09346cd24cbc38b15855b2926cb0521be91f32c2ce5e999398fd2ee64bd2932d3f45d3347ed206b516963d976536771f236cba0c349796698a4e99ab68bc6523272244b59789ccc453b062e2652745c49cb73b86830865305312447b42d2636fb))
(br 92
(br 131 (k 7 14 0x24255a449d1e4c714fa5ac653d2751e364fca0aa32d9d8cb2aed6506ba6f2629083ca5c55a452131e824ec7965f0e18f41bc89d90e5e95741466d610e3ca5ca118481ae9f44e51f246a3a77c327797319512454f276a3d05219f897b2d3b2ad1bb5a644f8fe23e81cc52f49d214e75a2acbd1263ececf24e54158c63cef2e4eed6fb206509262853a4fd46a7) (k 8 17 0x13b0b4ce5415352f9daf73129b5b13b5ad2ecb1313767665c7c6b597a6ad697a532b242bc8cb37d2f4e67a53539a49412651737ca5a83394be3e2bea5cbd7598c5428c85244a724ca132f3b32d29988a0cb4bd4a656505391be53ab69793b32e2e94cc52b8ac6cad9bb1914d5769294a6214663a533b52ca4a631f9c96556ca3a5eb588594d246b6be4ca84a0a42bd8d91f236aea733113154e728dc54dd8b897acd2337e32fb1be9ca5e0a33ca7f3b276631be8fa5e8711b4894642ca4ab10e625ac5ae7655b7c98ce51b4b88da5f315251f4ae2a26299cbc98c6d6703))
(br 62
(br 131 (k 8 17 0x16a6093b48d44a12a2c5434c4af2d093a3098e51d6346d279e8a8a3693cf52a49cd954547b684d184b6b65ba244b53658a18d26af33b4f61b411822825096c731b4791fcb0a7a50a74c1b48a72a34f575416c90d4f4bd63ce4a5ad67d89f29ca15e87d97727318c71f6914c87f43897aa7271224b21d57190a1164c55b5614ca9e5872a25ecb4b55610561374a15ec8413437126794fcbb177c753848a9cc5b68538b4bb658cb29c7e2769fa9c276776d32cc65b45da9d0e17683176a732d5731) (k 8 18 0x24ca1282949416e98abd1399d89dca43927702091256c24ea529ccec9a37c8da673156521b293b594d24c48da4e971ecdd65931564b9b029dcf4395943d92e9d50939273418f860ca48da67314844c93b396cc344be3e349426c91f29693cbd755acdf23e49ce5f696c6417e320b5a8a422fcbc5d90a2fc6cdf14e2f98b399893d43465b228da73312726fcfc5ae368cd6d2e237414c52112b47db2bca85ba2e64297a8f9419dcf48f8a73757a252568fa824fd5b8c91f98d446ea326117a8fca4436369c96a435324bb658317050adabf47c54d4edf56ccb0cb949699da2f2f2771b0d95093b399892a13b3906e4fa77292529daf73123741869313ed8a4ccb51b2a2ce44d53951d824b94798b7e3303))
(br 57
(k 7 15 0x41c93a8e99a2e91a0e8f22e86a0f4f041a3e2e8183f2f20e5991e3f09d8b9665393c868dd16d07509963751e285066292e6f2068b906df12f40d4e6f8432162e839078c818c87368f2a745c5d234df11b98a0e599941345ab088631a9fa9c99a58ba469c61a4c50d4650341d8a1bd3322a4bc5c24cda4ea9d4291)
(br 52
(k 7 16 0x3147125438871a6895428a16098c419266589532ca1304c73b06d25f221b497469831711e4e8ca4344d2752a50aac52542524e228632bd05f23d2f0da608de2e13933a2e49c7c5f23c7f2b307149a7c6c45d031bcbdf64e52f46d1907627c1d0312f46e625ae3e9592786a33170da6ea0efb4ccde06a60a84c227a8c8973749386a5458b15be87)
(br 47
(k 7 13 0x41cdf16632c8f2ce627114e5991e6f86593d0337ccb0d0fb37d178697a4d09d3197a19d3232c711f7916ac8d8bb14292b0a330347d2d1347da1652319038ba544989ca374925edd25e4ecc44c94659b162a19653b7498a3e7db148fa5a958b8cb2969c9befb8c86309d2d0ec4f5ee0e2cc7d967191065993b318184898290a6432d034cd044ca825319681926a723e9dc5c4997681bec81b7e1a87)
(br 42 (k 8 12 0xb348ca6a526d2d445d0a5e91aa113138a9a4c9942d4a746cb325e8dbec96c1e929508ba56521c929584716d4539bf652694240c94c9db30d08332cb316883cec4b53cc62cd32292712857a8bb14375311b69e2394e46d5b0dfa4a532b1429ca5f1f1be97a73318a88f94edd3ecc508519542629bf318b8255225d946fb0fe97a9c358973189e6f0b35098a998389881da16c2a10dfa4a56065bc49d3d7f12e819fc489332f0cb4ca668bc7c81a3e62b7e1a87) (br 37 (k 7 15 0x28cc7304b323c598daa88e290982991e48518a4794eb106f31cda304ce45c99428fe9512a908c258a740a47b364126a78a9be5aa064294629d6731388d90a51b17f030e24793c53b7e1a20c7b2cd8a0537319642a5290c6d2a91) (br 32 (k 7 11 0x5e9330352cdf4543892a45d8a45d436322a309be4b89737c474f11f2f4a1a49b241e322565290c9c4197e08cd932d4e434fb4a5214a8c1508a13653162cec0d697284de2332f5fd4f539032f5be13aa1232bd21ad925f0337eb21327d9bf0d29f1b23e98c544bda38fc0cce41c40c95378559bca7411426ca06a71769917a53a06dfb790d485314543cb74284de6f8f29712a50b062e87) (br 27 (k 8 16 0x4f9b48545cb50ca59c6413cda2ad17268ba4e8df2cccb0d0b797efb23d1fa4ac2525294861a2ad2945e32950a79d86129cc155903454615ea2ea11318aa0e11e42af4633d966c506d4c69e6fa5e081a9a56639b531142dd23e6c9422eb04b3868b3166fb8c94923697a84979028db7459b148da568faa697cc62a2de6f47c7f2c6b7b56a59475307f28df653932b312da4a637b8384c94258b746ecc48fa5698c544a906c18b86f142599971f1328b89e53dbc8694b98cbc435192f54e4ab7e0687) (br 22 (k 8 14 0xab32c930fb6292a508df86d3c48cab4a69290895134658c94d585594a521869175098b2718a50871194a1316620e33131495b49074c6c20cb3131495a89b243642197314f50d94cec0eca313e0e2861a1fc8f1425193a2852e6f8b88cc5cc2106479ac5b2ec6eb2d324345dcc51907f9d84798c4f8da5f0740d15156b3538c14c4b348e664c4dd48d151265097a81c6c6ece4908a71d903ac8a349c1df613246a0c4e63ea7a5486a9dbe87) (br 17 (k 7 15 0x29c8ba54a11328bb143294262a42868a783c9c4c9214350793ddc4862a2cdf683a1b4f10d4a94253cec3594f559156594f23e368c83b83a06998dd304388b23c90a978b86b09e1f8fea12546f7d87132c5da55323148f07f4bc6f2691ea10f68ab2c4b96250b74c2232bd244950f69d5386b23ea7a544ea9dbe87) (br 67 (k 8 15 0x10d1423886714c2f8f8239664f10650ab22f9791e3fbec6e83fa5cc129c5c45c5d99d5917ade47ebe18e9e254712ccc12847e2ec792449d4787132cfe991491c58a1153fa3e979348f509174659625c509f659dccbd2327de9dba41984609224e97612ac109e91274bba789d2eebe518910da218a6a32ec184da3c8e24f13a5da3e5e12d3d96c332ac81becfea725e8d91f21a620c84a9328531c792eca36e84d37519254da254a1608912147927446d1f31a067f13ca38382d82e96c4d14cc655a54659ac268c24293aa14b9bc388d618a912648d4182c476299071f21b4f4a84893b314354edf) (k 7 12 0xa1254c50672ae9290a528b8b31be658c8ab45ca4d85594a521868ab46c308debd45d4245d8b270972649f2fce249c5a9c54e29cbf19683c34ca2eb31435494841eed631cf5423eca4a5290c344f8f6a14a846a5c3197a7b48ca8c1d8b3b))))))))))))))
(br 98
(br 97 (k 6 17 0x214d92768f9b32f10f031acc8948d2258a268aa1f494ed0a16685969b31b11727d724e8774356a5f82152e459231358b7c439134c8b5ac28da5c4ba0d6a2742733f89a2e5851787a5d56cb) (br 72 (k 7 14 0x18f15d4122ca487b3ec8b8c87723e82bd22a83a3622d62a32841cd7a458ee27c8741d1b51ae481ad45196a970afa7e363daa61f7079189991f7da1c7f16a7da7e5eb31464c93a21d2f22d72258c65a8f6cb15f4f9bebf) (br 92 (k 7 17 0x2767d9fc8b4f8f25a93a58b7c6fa5c3ecfe9096a27c875dc1c45e428505f44d1b8ba761bcb1258dd17d071642da567722d0e2728c96a4ad4531505211f645ac53ea309997a362664631acc28c870be9390e978b8998fe8718e7622c83a1e5ecb139585461fc9728d0aa683553449174850a39ca42a0a660e1fcb50febf9319fa1e89a5d96ab) (k 8 16 0xbf20e6fa7c6f933230fe08d38d05510c5212844289f9cac5464b84a92e4cc845b1be505217d8de4ca8d764344cc3c8f0bd7da1a8ac6c1c4957d933075985ea8c4e8f644a0ea16588a87f9c8b12269aa310a4e92e3fb2c1dcde428a12f53b7dc1d568704b52b2151442a645b5d92e1763fc1c8b23c9d25d6a45d2f22e5aa74992f5960bb4f8f70713183c8c98a471b0b54f91e4ccbd661ecdf5f8492c28f1748390798a144860e99a8b392069906f23d0f4b89740cfe21f214c50a4c4495ab2d567d))))
(br 140
(br 131 (k 8 16 0xb314e4391354d962cd472d8d63d9f64b4df29ed6932c68196344ef65ef5612f1635937ad8898c75fa59474d55b4f53947df651d1fbb8fb16abbb594b62d6b56c6b3eea69f14b32ebaa9ab654df63175fb58bb56ca9becaf9965ddaca25acfb146639bc9f5e8b32ec1fd664f9465dbed0f2f262a0941a59be37cbbae8a5b1cd937e722ecdf93c8c9fa469789cc8d474beee0a73ed413f94b379bf5f54ca9cbe4e29c93bed4137c6f91d0e2d4a75ae26ab) (br 111 (k 7 18 0x565456c486cbd7548a725d52f4e6a25d539a0cfc5862e619334de8e978a39ccc40a0ddd3f67d5f99a8e43c0d56263034f91f49a5e1022568298aac9f2ee2e89b74255864b8fa4789316d1732c24496b199a43c0d5619aab5e97640d2b4dd5f334874bd4ec10932f5565d8ab5f8bd5262723) (br 151 (k 8 15 0x32c559966754e61dac56d4b5995b98aa75d61c2ac87478ab508afd6d4b30cab59ccc52d5b16acbaf8cb21f06292a72ec65a3ea52cc9f948b51865aaba99b055630e99ca44f90f83266ab47946292c16c4b2d849eb62a14cc3423e65cc6a22a7314a4ada63594b5519fa6a33ac99ba98d4d3f9c90f0a193d6d5f24f592b7515acadaa6acaa3339ec5d2316a2ced65ae46529859497609143acc245669f24e43aacbb4787f17a8b89649a9cc32ee61aacbb608add4452d744394b394cd46fb) (br 101 (k 8 18 0x1453753f8b84b44c692e48755987c515625a2e8990e45ce661b044ad2747d262fd8f31e8f47d0f8b85cafc7f23c8b8fe5cc3d56304a5a1b3156d876115b1273f374c18b9131a4b921d5644d5b618a2931a3a829ac5c7b2a6aea4e932ac98ab693b0ec3b124e99a3e87a7e20ca7618f6434a123c7f1865cd85560bf5f47d0fa70b0ad4a7498b529d565450f49d3f8b893d85879d156498ab51ec68989fb4635c5c7b3990e44d862851f5c8a0b1e479418fa1f1717243aac98982adb0ec393043c6e25a276b1a4b95590e57499a5a98a6aa0d862e47d3161e244991321ca0a669ad853f8b8b1a265549c7f1a4b921d5623ec128f3f56d877f15312b39a276b8b8f645d0e5c93f18c2b1fc692e487559794353161dd449898d7d7f23cb5c7d3f8b98739) (k 8 16 0xc32f489a1a8bb1c81aca3791e8fcccdaa7ab28c224d1f2caa12f6c2e8b62c8a834510e9198622643b3aab24cc348cf648c5592661a467bc48ab10f531268fb0d171866726663ce72617e9c9771722e95a2699a7e318feab127499568b9174ce735348d1e45d472fc5257e479173faac8fb0c6194e1f5133348730d5739bf8ab28b1730c514c74cd426caca81ce6ea2cab9a925ea06ab47c9326b1723ec31b24de8a5951f99ce6d6c10bb8b95621b630ab22e2f7717c4c9731322e7326689a3e9ba1e72a3)))))
(br 147
(k 8 18 0x49aee8f1fc91afcbb29c1263dadf494e5665dcbc5cb0c1419096a52559bdd4cfb52d563753d1673ed565dd24d927e6cce67614f508bb2acb97d95359d24a79f6dd4f65e1beb7a5eab23c9325cafa5e47ace4707030d22389834956551485be30d9628353564a4d45218393b30d598d8dd46e5297c5453d828dab62829f87e59eee9caad3b0b3a49b32f8391b95a3f0311b15665ccd3b9e92146eb61bf4195c5c32d4d41cdf55859d3d3337e5e29d339d9298b8df0a72ee9290a532f30d1715b5ccc397a0f3b7d8a2d8581304b119733272d9126acade30f0230cdf9fd241baab4ed8229b61658cb2a65fd25bf29af825e8da0ec12656149ab25fd2447e9a2adbe53e5e9dca6970d)
(br 154
(br 110 (k 7 13 0x11748c4091213271368bd2acc12ccfe2849a14eb12f4892a838ac47f27289264ca2f4bb2c4989c4c12651a8720e47d5b5851b1631318f079c9b258662a528230902aca624e54143d31a88c14c6ca304fb20e7dce5127d162a8913b0b224e4df30460a248d266924e68237e62cd) (k 8 17 0x14663ad30745d1f153b4c4c309624e98341544839073062721206879215053758d5d43d036591e518c12974f2469d9375b556fb14f9d956a9a9d410c13e8e232ad60e57cafbecb553cc329e7d986ab45e5e2066cd053b8d88ba9481214cd2d41fd4a5a93a7d195bf311629796a48cbc951305794c8937da1d1219660a25862764c97a4e8dad84854e49a89669230b32ae0e8d8fb29c9953e5e6588d21582870e2a0982692c297a72608acc1d1b5049acd50d2445d3b529025a8c10ab4293a871a460961a09b2a513183a5e8da82cd5084bd0e34a84ca1fd1b20e6fa37215e41fcdf58e43690fb90a1e99d8441d2f98d448ba768d9c55920e65b028fd04fb3d))
(br 70
(br 168 (k 6 11 0xa322589214993052f12d4399a48c1c4bc7d7da1e32e262c4c183b7421f4997853ade49d25794b60ea11ba23d039784394a5acbd4643cb69bb4d65897a9c9dbec97d3c38a9a48ad60f31) (br 189 (k 6 10 0x6ed2495504304cba4a82a11be949b2a4ab30d0b331c9f21636518bb6589f48e0f310c3a49496fa0e2770745e636d) (k 8 15 0x1745989ac10b1a491f2ce82dd1f441c6fac4c1a4a542150732cc1266925d4c1a0a8497a765f89db05912c6524a6b2a0c343888de759351aea113509bb1b42889ced2345d2f5d58245cbb46d9610b1b16f449ba42b04cba684fa9cfb2d60f310955952d9089fa430745c5e4b1a693260c347d256821622c4e24c90a60a1c6f99697b0c484c1264856e89a38a46925254150871364dd224245475191f2f22ea6b2c7d94e5a912304fb0798db44368232cdf5e51b948952242ccbf60c344ca869229ab2a5b2121a608fa4ad04214713050e37d2f6187148d24a0a86da3044ec858da5f5f1f63794e3054d0b4915ac1e63970a14b491a4af2b48dd43682302baed49fa1b6529a44de49d45662484a08e248d24a0a843ed179787d2d48983cc6db89)))
(br 49
(k 8 17 0xc1b5b262990a3dce44c5834d1869d93b608b3429331b17753d6625a9f93ebda073b27691ddd57071535ed1b83a068ba1adf20e87a06cb08f98a922fc8b2f4bb2e4c327661a9cb565931254dd0b530d4a21f3153b2e9a2ed322c29fa5657d2d8bcc54950498a3f033ec48c55be0c125d263d93ea72cccb0b6bb504d98388bb6672304608f6fb23d0f40c8193147d2b8bb7ccb081a935f37d3f9d8292a14f5564b9266598f3ba796687a3e2acb391c1cff51)
(br 42
(k 8 16 0x22eb2d8430a2b4127359272b2c344e61aa0b6453e1a8fa6f2921a4a94214e45946b3304c72f50e2f886a4541284d23994166915435874912f46d8246d0a0f6b32d4ab838a727cb56f8a5519973127295827d22955b44d16465012e6d5da550e34a26398a72c59a32cdf4e52f3ed86710bd13513438fb4852241d9aa1a4852874050a4cd19a4d164651be839967d0a728d82a6843a9cbb21e5296aa397853a947d2d59627c5fc0d17455396f8609768716266ced4d839c66240d233ed0f41c48d829789f3ed156f996839c5bb51)
(br 168
(br 35 (k 8 17 0x56ca741c83d256d20e65081519173ed036f9962acb528c990dd3f2960eb91be65a06838cb41d727d12d48d0f9791740e726594183a8431cb39792f4fd3341d5643e46dd226878cb4e507498538a32d52e5f97637b7d4d226cb1770720e939d881a1e8aa8c51b7c5ca5a87a2aa720683a1e96ace5e2fe4617e3054e5d8df5896b311be890cb60a72b5a5ea11134f546999415ad3965a5e32d3b2fc8b2edbeb98b88fa2687b2c4cb7d8671) (br 28 (k 8 15 0x12b52531197030bf81bec979316f93160c5c9898265c3c24c9f5c96a60a46126a7bec5b1ad670708729546524aecc50f30c98c5c98c5487a5a85978378963b94f171725294e5ea4c5194a53976871ecb514a5396ac36589c9b33d2241b45d3349a1a8299e885296db3110edd6093147c48d3fa497548e62bfa73131ba60bec4bd465293f1505299a32da55f98a52a0c5dbe073338fa96a7c3ea5ab79ec6096693177230cb3ed72146fb1ac7b599821b4a35da1e0e71) (br 21 (k 8 16 0x65ae4a509f48c931ee762f651ced4f55c1c83bec24d72659665f931525570329a609970f30c9ca624bcdf5cc5c4b9465f87d37cbb28c539166f976519be5ea38ae1473b5352b47c19c6f6f8dfa9a8f132d2bdc550f0c12e54e5196707498bf91829cbb98912a5176539325a9f4cd07dce4df22546659164c92e53926b98b92f2f4b51f48ab7c5ca9b071be4c53983a953e4bd6b1bea6a72659325f94f130a765916bd977173ed8671) (br 14 (k 8 19 0x61d253d37424c95285964c5865994ea493e4793230547610c332e625cd3422aafdacfb40e9294a623ec609f68199b31526c2df2926ea9696abe2d2afcc4d94b62e147314f61e166aecc62b2f08729513519176cce421e5e176879d8de172674b47d4f8bb2ce462c4b349c1c91a924b6564be62262df305398b860c5df614aa309fc590e29b7c98a3ecb8192f32e1e2b65253db5cbd1f4fc1f6be5ad31366d2a0a5b3b13b5598e59c8e0e7f) (br 7 (k 8 17 0xdd4550f40d171867da1e8b8b1927315248bc3d036591e1f687b05464cd845b4b3336624a9ba16b3165d341f68751976455666190f40d155391f2f0b49829fa47492be91cc6267d89f48d2f8a897cc62ea0b7c3ed1729513519176cce44f92da3835a7c4b1bc7b24e761f687a1c519be5e2ec932ce470726296a3e4b65691896cbc98b7c9ea3e98b062e3054d14647983177d85997252a8d4d1724a90e29b7ccb8187dcbccb878b5ac6adcbc9f47c97cfc5596663c8c40d565196a5ad729fcee0e7f) (br 63 (k 7 15 0x4ed2f56d4f23e65d2491a5b2b12fafae696cc44e67a958df3655f4b6631724695a9a5853d4c52f3062efb047d339ca6294a7eb929546a692b47c95a3e8714dbe4c51f65c0c3ee5e65c3c498f64bd0e54ca55ed5b4fd3e4bd534fd5612a9e93156d614f4fb5f2929fda49ed0440e632d9d84bd0e9daacc72ce4707) (br 189 (k 6 12 0x51d1730c61a76197318b93e479324ecfb45c9f51d845ad7fa4857ec291c4e62a09f627e068bb7c336626e93165d349d8c3cc4d94fa4707) (k 8 17 0x11f29296cbc9f13eb4a5a91c4c29cbf9d8f64f932a6a726fbec25b614bd735366294a724c5397da831722e4fa5e9192f536d31513197c3c5365e17769504fb4b67691c1c98a06a49313753d5265e3069a4c87da6681a8cd99c899cc54f47c54e62b5b326cacea4a7f130ef0f40d9622691a2f313edbe4c4dd1be538de439f498cb491dbc5393e589669383d7c40e26a7a3e9fa562ecbf9da5e2770737d394f93124cbd3652d272fb5050f8b8b32fe4643cfb61898a06a4d849ea2e8aa072f262a0b7d4d4e46e8b329cfa48d3b96ade2cd2707aff3c4a5395c92a6c84fb7c96c1d3920e87cbc9ca5ec3a481763597adac10b3608cb4d4e481a2edf1762be96a9e7707988bb2ccbf32dbb97))))))))
(k 8 16 0x44c344353d2956b4ff22a127e3c89fa4d8227b6b4ff0a96d244e9371e53fa49023ed83b12cabc9022646f90a4ca4450a1a30912c1a4e049ba7a969532f25fc34b293a40c0c8dc5e73611614f51550b6240b02608a1584c1a4d6417ea15661a4e67a24445932a11ccc3a4b6496a1e8d91f4dd3d5258227b616950246d2258537d891b23761c888f9bb491f46fc3537c0ca43093a27f074dd1f5c8b33ed1f2869245dba1429d6d44d1849da7f8d1966fca61a41d6137ccb4ce7b411665097e5a887a2b2f64c531b29dc6d8245c529425993f1b42845e72baac2a6a1e4ee36b951897c5533435176f92314e63ced7b16691c6c5a9ec456769ba4696a1e10b3b9faae0e25f0f4a44ed8b56e5f3f2369fc1d9731))))))))))
(br 145
(br 138 (k 8 17 0x292b32fc8946ada4ec653d3152d0c33ed6e13a851258913abbce54d6f83298add5349d126459662253ebd4cae410adf0bd9ea6572a51be28461b04c75a672306324653d25add2929c9322650ea105dd3f436fa5e8ca36b9acb3455986528bbae4a52fcbb13e5c97e52b0cab6f943524a0cde36294c36089fd24a4a433d23e9fb442fd5f16e86a49f69fa56535398fae56f3b0bd9e8a5a765b0feb791efb1ecc32ee8618743608a11a2a52749ea329baadbe52d3711e6f9765f987493448cca45de869ba97418d8b297b19282a89a33d97c9c8f84899a5c94a9f24c9730c1ed425c98652afdbe14a5f976df478df30d8313) (br 148 (k 5 12 0x11705ca4ebd47dbe172a2a631b3056b172df7dc653b24e10a49afe5e899abb7e329cc4d0f) (br 150 (k 4 6 0x11b98c5d07024b156d4d5bf13) (br 140 (br 137 (k 6 17 0xee5e98e9f4fc1ccf65c8a96250e27a5c99a48952a12149fa72d8a6abd2ae9bd253e2d5264b82f4913d926a12a57e2154916a4597e9361b7c2a5be16a52e26aec10abb7cd12d53e4989f6395707) (k 8 14 0x30d2713e24ca12f442ae5565d893618ab2ecc393b7c5ca4e61adc5299a61a4ec12362ed825b53d1828dd1586574bd17a4c899b6d657211e5d9872f46c558ab1ccbb4797ec101bddc47a1d56df668cd29430eaea9a0c5292266d6c55c7360a726fdb46f8932449d5bae6622ac8724cbb17e5d91f1b0c32ee5ea2a6417c8f2fd66b3a2eb70c32ecb797b045bd0c1ed415952f559765bb7c484d942ce64efb089346da2cb6d48b229b8c1a835d374bd2cb6d2ba2e8da4ecc53d5c827d56599768717c730bd285565998f772666fa3f31669530763d8c6a08eea991e97aac59589bda82df0ab97ade2551eb311e97a425aaee4f07)) (k 7 16 0xc32e450c2856e37583314895534460cc4534c146cd19d9b33d618a1adc5ea7adf26573171865cc3c6f9561bec7ace1fade47a5e3baac9725eb32ee4e5b4bd5346fc9d3d5cc1c4798e9a8dd344a113e5a8bf5084890a9f2fd7ac513e5a972630a15d932499624b8a15f96a61cd45a987276f8b54d5276087b0df4faecc72ae0f13)))))
(br 151
(br 148 (br 144 (k 4 6 0x15122e8aa1eb9172a2a768ad0c4fcdd86a2b27) (br 162 (k 0 0 0x0) (br 140 (k 7 14 0x2cca5375151596090d3ed662b30d2c67dcf52d9f90d4b62a59557524cb3651fbbb0c45d0d60a7e4f5595c5415452d6e9732f52d8a9492f51fbbb349fa2e5cd8555441b0cb9ae95d554fa368fb9e8a72eb91122439613054acb296aeb661a295ba2aac123cdf2151f66cc49ea5a24c55b652d1ec48ab29890e529bacb22cbb86886a7a4ceeeb32eed0b05312bb3f7d8aaa878d67e2b27) (k 8 15 0x4e6a2a0ae495a76d12ba5c99b312869ba6266b7498c9c6e996468cb37e6222a32e9731a188a943609fc3fb2cdf12a52932659be8d14a57ca7658989fd0f4cd826faa58637c8f18257dbe47aa59a2d46190e49b0460d2c8b12236549375824aaac2f94b60accbb0914cc3fb655624c7b599768f25adf16a2ac7b4888b2ac7f37ca7618bb43b2e4e524d932c999434cd031eccb206fb48865a44fa32c7b2ece7272864553f93cec244b531e963dad64c53f9d8b34565a8f82a54e35d2c7b4edb24553165b0d6f0d)))) (br 144 (k 6 10 0x55545534aa93b2edf63063212623b2e872718a8f9a2316623063296b0ca09ba376e687889375f63156950cb7454dd8f85ba4f4d515159892d1b53137632b9) (br 138 (k 7 18 0x4ecc349c3154347d86277435551f5c99ab18a1e364f4117286d64489866694a43d5f4295f614ba6086296eb6a4e46d554357ca1c3c24952334e246da4d68ba6691b51c483745dc494b5557d0fd083373eab98f552e68faaf5f5a50fb896961462a4e66972614e3890dd2ad22ae9865299b752be93b06825a4dd57d0f9acc44ad3d5ca1a1d446ebe81aa2a59896931d86544a94d59b39) (k 8 16 0x65b0c2db9f93a9493b3450861e2596aba7655c87b2d3ba6cc45a59650aae9d9279cd64b0a9a60860a873b182cb47d8657c9daa54352850aa54366d043995229cab3ee4e4fd3156586d92a6a08567175b50d539fac64f61ea885d1c4548e6c2a3c4f66a851359e9b246a1ac14e55152852982cb55c55cd9576b6a8aa6a1cc56361899abb59374c6a72a8941aecc456d4398cf5721565dcfc245322ea94dd4c4619c4559725d986850bb896a710add559865db0455986df66973155d5d8d531896c8ab5ed6c27ad92f6b78b1ba27a912d4d94cd51ad893a1aa6cb22c60ab6c1a86365865bbecbb93c645299a938c36c8cd15b2ee7ea8a7b278ca9b2d))))
(br 154
(k 8 15 0x13d3890ace9833149d390cb37e6260a72c313d13682a8a62cd0d165a726095b224a5305862c2cb3045753d6594e5d957366b6b19f6c39889fa56df28b3989861a72c11564f986df66c643359d98860a72cd6e9a22344d1f5154b54517550d1a45e7a369bb311478d9bf130818ee4297a8f9f4dd60b3633291554f62609f25dbe4c88d2c58212e5f8fa8d65c4e2e454464ab2d59625c6d4556e21f314f636465be60c5d8721)
(br 157
(br 148 (k 7 13 0xab84aa363654a721f698b7caaa63574e6a21835519aafd24d14c45cb768613eb930d6e1bf4346e4f1508fb3aa965946ba8cbab8a3374cb3367257c995d51a32ca3a182ef4ec15d44fd655dcddb093f456eacb50e4e2aeb5a448f93145596a18c1565159cb0d6f0d) (k 8 16 0x7fa1d04554b4aaa62abb43a0ad71f28637cc1aa8abd0e9f1b4ac316367dd6414355344c53763e2e4c1334a57d8a595ce4317435cab6a788fd351562ac216e9f29a8aaa23fb0c6fa2a18b4d55d1b5cd04c19e8a1ce45ca7ab0adcc17d89eadc8546dba50e4e89c84a68b7305397dad21951d4c3234cdc4ae36911aaca7252d54a1bec5d4dd5b9966fa8660d062b310b728ccb37e62a08c59cad6a68aba366fcc6422365689cb4304a3186b7aa9f6968c146d432daa1a94cda0896d04a549d13b091b49eb26c88da9aab8a952a8666d04a0e1c11b3f2fd972d3ee630d))
(br 160
(k 8 18 0x13952987451bea1b35591966fa87270974ad5b6fdb45c99a618d0b064f554f42e4cd8fab22e74306eb2e865c55d5be373d93c546584f5567d976c128cb710e5c986cbab83e9735d28add5b555b092717260d768633447e7a469ba66e248da065b9be49d4340d97752be55ccbbaa86c18aa9b31262c4a72a6cb455e32083aba4ca1346c48e63e90ecb10ea7b132d988586629cb2c659616fa732d47d8611f60d5c8fb7d1b4b59b0d11b32ca19329cae4c1a7a32ac91fa29432873d3ee4f2114f5c94a2e59a15345d72689baaad0d37938ae9c4b9334dd9891b244dd2e4262c11c49946afa2eb319eb0c60ac24c9becd2c237d1fa18c351e372710fab8a3987b17163645d82336eb458c8a7c5d51515271871543e421973345c5b95f596c2a689f57e8643d873129296d3c2076350d4f6083eb05329cb361b29)
(br 163
(k 8 18 0x1130d96096e55d4d6595f6fa5b310b0b0d5365aae96ce444d6149d43a993949d5b4b5864b55b4f8d158461b055b0baaaac2a191b31c489cac293a875325ac31a2ad939608df4f5434e66389dc8add149ca87272c29ca873127a9cc4f5a44ccd1969c8cd4cd2760a1f5312dabac29cb0c9fd09615ac60a633950f2a2c2a1cc5632732744ee213396a57572ba86aab43586b3190a6a86659be911cc6ca5a7d93896c9d4f52899a1ecb1964ab643ee4e87d252d6194349d39668cb29b274e6262d6cb2feb5b7c96d0c1c54a599bb1b1319e927336ba96a1437d1ba2aba86a644c4a9c4cc3abad6335135dcb730e36a1b045e99a989593353186b02aed86332941c3764e9592727e268da1e29acb4b4a2ac6a7962b92329ea5ac32aaa6a7b2713d8ca9a62a4e5a673138ba0f21)
(br 166
(k 8 19 0xac99b3949c091afa1f3165891262a5aba3e10f3ed23315a53930db30d4b493b2212744f0266d25914a9023882697a668c327f22911c5555caa21874f22e7da6f2744da232c998cb87a3ec3186731868723e98a9ea50fb48aa657d6554cb155a2e3994a1b34b2725bbec6ca3ea4d5587270cb1ec71264a327ebe2a5036f91737e4e9cc4e1aa2ca48a8a99bb2786a1e8989737c2b68fa5ab699687b145998a7a2dd1b32da2c31cc3750f989f64c67a8723e46cbd4b58aa88aa8ae87b1469659634c424c99658d67db0c41a666927cb15bae41be65d552d62aa260c4c143a998755659f66cc9e2f21)
(br 148 (br 144 (k 5 9 0x53c8aa1ab716f6321a8d545451f69f9ba8ba2b271153764f13) (br 134 (k 8 15 0x23487659bf17043b2ec2a1a7205721d965dd4c8d2c62f271826fb3454a2e22f5393a73131be37d3966a2657d172be8bb2c65a9296b7d754e64e1be3ec9c98ad6a52a6cd8caac6c893a4c8cb65431771f1436cce5824cd1f1fc8d23e8ba6698c649fa972723f4324f396584b8cb5266225d82a916a44a64305968fa5aa52ec45d96ab6fb0c44dbe9ca7c95a6681a92658df5d4cb2aa8bd0d399386fa7245597272ed6b3ec96ccc93c7d86b7) (k 8 15 0x334898df66d24710b4902b2e05511149f5ea5a66ae427d515cb749689f6eb441c51a6e99b3122e989652ba44d575710f44d3347eaec3061aad2babc5c8ba8a55e276b0dd8bd0d8211321cb9b5aac5154a93a265c90e0a598973571736b50cae2951349d1b172ae29d1a45e86b094396b0d965dc4dd134c53f5f1314f91b1713189a5a8ab0dbe44d310abace8fcf5335261e5753d7d92d8ab0e3612250d1a8baa7271033ecae454fbb29154c53eb909ea931b50df68ab0d6f19))) (br 138 (k 7 13 0xa8957af95fa1a362dccb15fa1b7cc4b631b236244a530d9681dd4c1ac85b986a199a609436fe26a629f574f4ada9f1bb8cc4ac92b625535445675a2dcea52b2b315c83155fa9ae571a78c16691f32d2d46d873909edc57d565862624cd653d5c85cd0e4f21) (br 134 (k 8 16 0x11b0a2b7458a5aa54fe4e0ab6096ed932d1f4b58623f435b4a949d9a6253349cc589ce465953234b8a4446a964e4f95b5b57d58d71565863059b190cbba89130d13b09133367260861a26d94b4cb2e94349d195291a25b61286a7dd4ab99696ce6b24e54546d5750c9cac3591596594660a948ddc92d55cd919696ce4b4e74abdd453d1b96a86b497353eea9cd645ba86de91ac1d68acaeacb27248adc96b7c4f6b31bd095356c48a4e52aaf431b2b9aaf4f2eab08c39cd672a32cab9825a6731309ccfcdf2fc99c3d9696b0c60b371331) (br 150 (k 6 16 0x2e54553cc32269889f23499b0e32df26662845266adb0c575fd955f59b624df8c8626335746ad6cb113a998666a4f392631b) (br 152 (k 7 14 0x939436256d31527b8aa73d2db552da46d64a1943c689d6e8df6695758539b6866d5d6757cababeb3ce4abae6b3abf439e9855b55550d61a98a1a72cb28646a8ca1b7c5b59656dbf3d1613167e9ed56e219d9eb2c2df535ccc39eb043493edf1a5abe249eb12a8b3b6d5d555586b319) (k 8 17 0xd127ec50bd37686bea3eb94cc56d775c6aa7dc9c60a6624f559cad31305bb058689977624dd93cf45dd854b8996267e6e975265393054a4cc99a7345619392668fa56c1669451966fcf4a9aa25bd6d5467e9993faaa8b392a6bbcae2637ccb2ee6915531543659b2c32a2546868d2aa9ca8a5568753939434e48fa725864ea5256c4a7293ae49c8a1aa6cb3664eb6b0c37d279e96b54d559c95ba2c4c4e68a576da24ec1aab375a4e4dd2949cb0c30460d1672cd153585554fe7299953546571319634986516a72726690aa227ec25bdb42d66ece4c18989f52913618c166a4f3dd09435ad75484a1aeb5128a93aa661afb610aac4d2730efaba99b395b45c9396199b5dca83368b3355d6d57499860d54dd57686b0c9ca2ac2aa9bea8955a1cac29589306673dac89399aaccf493a7a49ccda19465bd56e319))))))))))))))
(br 97
(br 142
(br 108
(br 126 (k 8 16 0x56572a0de56d10f4b63ec0aa260a83490f2489823e891ac4c11f6d21f51aa0a5a2148d2447d5f8ca5589d2148795646d2f3c8b19697491a957227c7562cc41eafa2f49932860c3cf2122ccc8d2e0e70f25d27a08bd102b9134a8902c55589d15694a44bd2a2b923e26a82b15fc94a89225c491149b8922714e89f27491408429495952d48dc55112e91a057226c752ad82304ab4684f9565c98a4dc8c539ecc0aa2a08ca55accc15e8934b448e156d0ea1ecb3949f54b19) (k 8 15 0x12546c495395ba362d4a765afcab11b98cb45ac5d0c1b59c45594c6707d429ee4a0fe449293898b254c89a8fe62c94a59163dcc42e55660cf65e52d2f0c5a5dacc08b51bcab294a72fe7eb3d8d960ff5f113352623ea344c996c58dc3c22d639c8a0d6cc19294b12fb1b2c5450a52d3360c961f19071266d22453112229ea298a149aac4544e248962999291912e1c56a55a33256091913a5f94e5c94acb23255b04999c90f2d453afe37132b22dc2dea258a643eb056a4e45896a59afb1b16e33da4cb5f93308d6098a4cd344c4fe62c9499c6c4698b2f878235832f13a9791260ce6330d))
(br 96
(br 140 (k 8 17 0x7dcbc97c3d6b37d390fd97a1e6fa2e26c29c87979be93a274b059d2d3d4e65e87beee6932feb5a726f8529326b0ec9b1ec97bed2677043a15411d45121a44a648d33887d1c6f2df0a214b51be5d334fd1348dac84a9125ca645127e93a46899d4225665a9368d49d244cdfa2d425eda48b06fd1664b8ac5b9664ba5936132fd5d82de8a98a46fd5ad394bdf6294b92ce1e3ecbb8bc7c25f0f44e962df36bd876b5894932b520cd65d8a509e3b966750a6b595363cb39794453912990b397ca5f622556af08bd848baa72f21efd4e662264a521c4ba9c296a2b289aab2be1a54c5acfd178fb2c264ab598851fc81104ab21c995384699d394d996268d72ccfb43cfa47d1325efb10a65c3d12bd) (br 156 (k 5 12 0xa23ca827faf93b5954947c852bd6e4864ea8bec8997aa09498ac8cafaa293a6aab) (k 8 15 0x8da46939128aa8afb43c93cdc525f69bae45ad4d584596253238a925ccf497a36b4a1f0d1326585ea7a712a299928bd2bc92e04cbac91f322dc8b52cac2994a8fb13665a541dcbd7d9af1b24e9196f1518d4ab4230bf692075a4c54cb45d0f5c88d1629eaa23ea661b4111a229225a94ab2a7a3e88d1e45a8fa1c88a3a91b46da51243d133f446ad25a935456e28911ab4a830da4865acab50f4790b5a495e65a26b20f2a51f4852d48ad043f56aa09745b9d5733122a8ba264c432cce4988d294893ea830d46c8dc5d135a9314957f2ff4f1dca7b3e3f95f51e4ebf8b73f50d97d24b595397a9e8acecbd276af0b97ea7b1f7d8cd4548511b32ebe8ba8e9b1125ce2419658a92974d90a71125216be57e920fb5f98b128d2625852f4c549a59252e5614c5494b838a350a8ad44928fa988cb52572fd879153ed0f49e6f29)))
(br 140 (k 8 19 0x12e3fcfd96992a24e45d86532d726697a52d442357a52e04195726688d24cb95e94b71585325114a288c53344aa953237d393f6821fab34bcdf32c991967ed6ec2610614b96a4e8ea528cb28cc432cea07e97bf45a8d6cb528fb5e8498ee65ae432d2e32d06a511a9caf48bad532711326f8df2f413b717ea9429ca55857a6696a993890f4e4b737c52bf6823f47537e627912e918953f47d5285bb2d8a5e8cb23e6594e5ea833f56c659be978a3311325b88b2d596a523eb297aa0c8d728111f4c5962925ec4dbe4bcdf4953914956e5eba996929339cd4497a722cdbe61126578b54e57a811661c44995e811f6bdb48bd32eb7614ca24174bd7e898bf65e2cc974c51345dbe21d2925e219d5175b897658cb2acfb0b92acb5978932be4a6f96eb30971c56a599567b0b97e8af89c8c9796e7ea953291) (br 76 (k 6 14 0x1fb255849525e9cc34b708ac7c93214bd7d8fd44cbd45646214cb558bd87832afb295a692244655a8bd545174e682b918a2bd3f43e1a4dcfb2d30f50465ad57321) (br 144 (k 7 15 0x4c5fa6f96e584bd6a6b2262fd2dcdfbc8b2794e52922687d2443e92951136fa248da72a0a1f0d18a1371345dbe43d515b527454bd659234bd174f5155b8a7a5e4c5498da4efb12e5ec4cb52fc98c8dfab9) (br 156 (k 7 15 0xfb434296d2628fb3165a51c5d26ca72949d314353c8b2fd31c16253c4d27262a4a4aab0f232afab4a5abf11f56d25196da1631f5ec8dfa8da825a4c78a8ab5062e292fd4947ea2f1f09d7ea2e9346c60d6d29c657e8b163a15f6b923e55a6e8994b505373ee4a86a7b29) (br 92 (k 8 16 0xdf26c47d36cb49c58ae2b09618f8b392bf4a69663aa2a52a3e92a7ab711b4da5e45d1f455be2ac87a2a9b659372ad2343d156292f16a37e464bd637dcec53d3b8d93bd38b13396d6fcb497c7c5fa1e206d22965acb7e9474fd1f2fd1552c4ed2d51d2f7ea2a8dbec0fdfb235bcc443e3e8aa261bebd32cb59286747c17e5a8ba2adf27687aca42cbd250715292d2eb2c5a5f6918fd3ee5a8aade635107dc6d6e2dc15d7d97efd43cf20913cbf4cb2895196848bf4df5a97515989621e5155ed244a65ac78bf47c934962e4c51f8a887a5d5d52d274559647d2d2f515525bf41) (k 7 17 0x25a8fa76fd2dd1b4bc3b90a53e3f2524a6f9365b9317ea4f290852de4ab0d45592366fa245ba548da5e9290a448b0a9b2d2beb2c52a2248e21f7295b9128dc3446a3624a8695f5b4e24d98b1b0c58dd348dcbe626f898c35235bd2492a62a69be25a794a5fb41))))))))
(br 148
(br 139 (br 138 (k 6 12 0x5ba4e98898ae6852f4cb54a42bf25ea99970f10d2549929ab9346ca3bb025ebecaba4b2311ba7a1b2d) (br 134 (k 6 15 0x1bf7d2dd590bba62acdcd817da2643d3645b16930df8ca822a57e1be5fcc66687a26cb1625596a2ad826597e306325bb651f29e99a272d) (br 128 (k 7 15 0x11948cbf06fa867b1ac87e76f65052343d3655d232fc549370f6763629e87b04aead4a97d9232fd0f17f1b11afbc0a4c27d0f16e4cbec8b49dccab0b63051a558c15a97ebd11aae97a5346b26b315a57e2d5732ad3350e822fd2f8c84da5e1ecb) (k 8 17 0x2ba8f97b43d3f47c87aacbbabb04bf94e3eebe5c9768f8fb5bd0c8fa66b09796951fa195789b2c60aee9f90e32c87ac94398ac72f28e5f4b9574bd336c62f52d9988f97ab9a194365860cf53525d2389b7c7d9195044cc8cab46cbf14d8dabea8ae62873144e462a4b15f93f8ca145ce4689a865f91653e36c5a4eae2827d8899f8c0a7258aa35991aa44d8df55ae4919639fc6448d135591a5aa867db057a22d1b2acaca8afb4c5b21aba2a6255d73cdc8d8b504bf2c697bee3e12f0f2fc5fa828cd0c8cc4d972525a25a9abed0fb088fb0449e9a969625eae6aa0b74a972fb48d0f688b74d47da472744e7b21)))) (br 128 (k 7 15 0x17a50d323d97f6096f5933428eaf7ec9c6b8aed25572f5774b4b3af64fcec52d93b3b5f27af9572ab3b35ca5aaf3128ea5abf275f9652f45b21c5695f3fc9d77bfc6c7e97631cb715a9fcf9ae9391b3f57f2114d2ae9ac951b3f6b22ceb2ae6932be630f0af43caf95f4d60a7313) (br 126 (k 7 14 0xab9b29dc95672fe5fcf4b3a4eafa77310afaeaa6a097a2e6ca5454115e9fb068a17292a44616845cdc45990643d44c1ac854e44b998c652113f60aa2304b998c7c9e857c968ab3a3e57c57aaeb9c941f4a55495a504ad58e4459eae8fae6630f) (k 8 19 0x2353d2f42fe57b04b7a2ab3251354f5276f89896b37e975f5cd7f07b37ebf454e4afcec2a49bbd8bdcc54d4e6a35715727ebf47928aba647b063d5d5ec12d6c3afe93a6e27eaedf8cc4caea7a5e95f2bf7f5de4a90c6c37c99a1a6e8996e234952e4a4ab5822735150417f57d1aad196922bd2a37d72c1486aa504ba87aa8a864fd36c127656ade4a0bf2bd5a8d96eb8b429124b515042cd3f3f89e57b055226a57693592372744e3215e7da7f3b49c56c4da31505751f5cd66db96b46d3e63b5ad193db887bc2a7f5f13150577abad699afe5ccbf68e8e9f931af8c15254b4f6277b27e6394b57c2ceff57ac9571ed1f57e6289cd4a5a7e4fcf6b5aaf5192860aa268a7ea0c962b0f))))
(br 151
(br 139 (k 8 17 0x10130531484c5434609325497217331152448549dcb76597a5cd560240531869b21735590ad490a732d16e2daa2a651b0fea1b0460ade422b2a5535412f67a29b019c90146e6a0b95bac5351734d5269d9b30198a5a2b2a8b04b92a45b8bd60c049acc42264e5490a98982d99289cced652152d162d986bec14f634cd561b2b297a4fd0ca2d4df6435315153d3152d4d498a03218d9434ccab65c3c2865952dad9ec9aa24a9a86484bd7db04419966895b5cd57c793aa5ac89f8fb60b1e49af5715941c58f3b943278fe5ba9541938c120d3f1be6090d52aac2f4d955ae75bb186cadcc1157576b6a1ac74115fada867dcd66319) (k 8 15 0xbba8ac54d4b72422a4b96355924cd998bf44284197359335274c935505599284c957412f582504874d49949d6e504595252dab9d5caf4c91a52d64565725658abd16da0cc5fb1916da0a6e4c69a2f4839ea7249cd7968fd49f1e35d594c6924d44d70256d37b7a725dd64aa86cd6d539ac9c8db5e4217a49a64c1149398af5d85ea4a993f697590c1264fd5ea832733633012b256854aa3595b64a49682a18ab46e7aa2853696853047b1aeab46e62968b6ae6a6a8aa0a869691b9ed646cae657cc5fa50e430f23e265194d521b68b2969b9aaf1917ab9aaf014e4a1c86b212657acb19345412838d4864f15))
(br 154
(br 139 (k 8 17 0x11f10fa88ea069b49124296f546b3572af1f58cc53905f53b81565022b2b55a6a25645929d62608652c5699893f5845948cc14c682d91b28f92e32e1ed112343d5a449316284bc3d41608c53053243da52347ddf523505b211f5b95a8dbed0f68c852d11f4c95249a5a6cac22bab699ab2a265ea64d99c88115b48d7a42926992dcacb442c73f48f02b696ed9929572fc57cd198a8b43089484d1aca8b3328f136589748c4997a6c9964f0b5af90632c9b4b97c2f6b624ccd2f5361ed567f2c232e8699c3c65c7d8215bb1a267b25c40c8d310abab9268f9965eb05bf192829197e7d837d23aba8689dec8b3ed262b44696ac15e855b04b76c85656b55287414650f658cb37cc113e2dd7e60c8c4fbee77010ad2dcdf32e0216e56a36fb25d414b4cb43da22870f48d8315) (k 8 16 0x1410c1acb656d17b66eae3658ba5a87311a254549155596c8df98c4c4e4df89c84b73ec909a22af595b46ccc52187c6d2d0d94ee62272d11bf3189a424c5398f8346b2d950450e4ac8a27315161efd0d9344998d8995b9593664a1b268c949cb0460b7e2719282227194f4ad608ad31642525515052146490a5d0f68c54a4a5a4ee86ab8af2b67257d8f2d65aaaea1abc6f2b2989674c6aea1c3d82464d92ae2bd5787d64ad4c53b9295949d312f298b32d797a2fcf71327a36456af4af55eb2364af98c3dfa4ed2715e5fc8457c656f01))
(br 157
(br 139 (k 8 17 0x3ed4347c1f65aa651b2dcc1a095991b64a0b44344c12c4cda097b391725589c98293e9d5713eb750df6173415f860c4d430fe6f97e5ecf6472111a5aaeab6ad29e9735a49cade8fc8d4d928bf55d3fa094b31046c94dfa08495bf315bd6709cb154d92cfd5505bcc4c592a374f24b133ed623657a52cb4a885597341608a0ae6620bd5cbecbf1732390850df665d04a54b5a31516a8f92d5bd3f504c1988fb689b30d1af59dbe4fa9e2c49f2f44c5be4fa9f415a893b2c98a66b737cac8a95b69a46834926b7588cb5ed557e16ebf5bc9f7d88d8935ba7c62d335bafe4701) (k 8 16 0x37d39063ac66325282a484aa4aa4973416093d274c52b4bd2364213f5ba4a3d98341295a31524a2c54d2f4a59c96d2f53d90863ac54d98bf44c54150d25b7b1e3f858cc6be3462b1b0bd5797ea088dad6a6a869c9159295f609bc7f2ae7ea4aa1abcbf3b8b3abc5f1fc8da2b5f0b78dafcafe8c3f57aa6a838f27843a0cbd106772f62cebdc6d625ed7c2956ebf1d8fd50d154945e8d74cc6c5eab42fe3690add3f01))
(br 160
(br 139 (k 8 16 0x8ca1afb22cbb2ac48d2780a7298a5a2fcbd4b62a86c6c969b25e9591f68da4c80972bd12e2ad5b9fa46d947d33250b17d9364855748e362b2629a32543499aa53924ab94865a495435749f9ec6b2431b6c8fb50d33262a7a86bb8fadc98919234b55fcbeb79454c4fe4c5238aa421fc38a9a908b639bec1fef69b2ae90a1b1b1f77349858c953127a46c65b224aa2bed4f2ed438f8544b14dc951f24ea7cf539485155eb04a2890a477bac87b46ca1a369b4985f973193057a15b9294b314f52159d0d968bb8fb7c9e98a9c94f98a5a8aa428685fc951543498c651b21b2d24aa7a7b21ad9254550d46486cb521b9862aaf194e53d232b3cc498c352d48666263014f50d4b521466a637d7f53c4bac30f2fe8622d3350e3ecb) (k 7 16 0x60a365bc65314b4b6ab25b94955cbf8dc944f8fe5f862a64c134454d5eb29b25ec9d6d2fe5f9be9fd646fcc63246642fd47c5b5451a2c2d64b917b616b2d9928b6b0457adafd98931344b996a430f17a2bd0f4c5fa21cd746559ab8acbf4bda18fda6a7221e6cbf5599290f1434954987a335949d3246d6f0102dcaf306af7f2fcbbb7d6f1830f2733fac8a1b04a1a971b37e4f15))
(br 163 (k 8 17 0x1391824f5494e6b26baee93c049ea8afd0b117f5935d2780a8b210a4a7aa197ed7971306e7252869ea9afd4b6b29087b2b4c155cb8d0d650ad45956a5d342e5fa60a9662a2c3c928b9344c19c8aba9a9caca56ac4c1296622969cd5e0255e43130c1b2ae255959524af0ee57a7d3f37d322fa80c9450d3faca4ea2bf45fc6c57b04df5ec64938b098e58d645e8bf5569a50e4701929a23ee7232cc137c9b68cc70df49ac42a5629cb12346c59f757ac9966cc96620bf56cfb58cc539364bd968d911a46d263b9b24965ab11139196a4fe1e96af44f53f87a664224e8da4c80932cb34539162d94b61a37d3f43c9f196a1a724c90f60a9448c5f92290cfe4a4fd0f19c87658acaa4996f8df43d8256d3f3071237cc1b2af63317) (br 166 (br 145 (k 8 16 0x1312729e9822e4c5194d1236631316d234a598a7ab4c6c98a7a2b4c124edf898c17d8b12f4997e9175153355cfd8d855ad6b7b049ead71b87c8445cc5aca923124b6b2b122650e1e8fd248b90f2dd1b45d62a92e4d9988abd244f95f3113e9fc5ca4c7d1b68c945667a99a6ea4a724cd579091b52539485ae9686f63d0f2fcaf0af608bb5696e7e8a96ca34609fa750b15b95a7e8ee57a04556368ba966209526cd15ad525ccb5494f5374e49925a9e9369ba62ad89c04608a195ea4a96aba735935c56c4e02939273149923642265a315) (k 7 18 0x263014542d2accfd45909a2485599ea2a869458090d47e72234a56946598bec80ab24054a469392357b55162528d92f4a57daac554b99085497355296623ed5586ad42a2acd0e4aa28a898a4d95665c867e2b34f5cd6350ca59893199c3c24eada9eb1346622e6426c8d95ea7252a2b2d)) (br 172 (br 139 (k 8 16 0x4c52748c4e4ad37d26272a891abf43d966cc052d1530d1435d56165898a675724e9332d6160c6450c6cc8d6f0d9a1c3c9f5464aa78df53e4e1828ac946cc8e7a21ecb5953d3650d4567e2ae65c650f514d9486661f757594d91b2972accb9ca6437d3f516321beaba4291c658255e7a232c12e54f4f64a24b1996a2a4952d6c8b54f51949d214ce02202bf4b672bd05eaaf439083464b436ca7e998fb9c846d947755cd91514e54fab9b3259882b6c1cc69ea2c965a51498cb53f4e61a2869ca8a932f602b1) (k 8 20 0x2d53919480a7290a2a5d1567d0feb7a7e879be9309fa4aa5a869bc66ae9ca428505d2d4cd4495a44d0f68abc80a424555a66d24495498793d5253980a42d913d899f6879398089f2bc90982df8c9198ad94488f68d831572917e93237d1b14346d135cbf64211259937196092524b134b4fd6ca7215e49b04ad3f487a729980af46f9fa90a022a58223230982fd26e9ea93014e47ec8454c54cd4c9d43e92613b194e5214295e494fd4e5216c8a1a969fa669bc6444d3792a5a7eb64569fb0110155ce57a811153f52560899b04ad3f6026c88c95a68c4d0f3f468a6f252327ea4b0128715365328d1b246d1380a72a29570fa5cbf4b2c6cb78c9313665a3057116f014662aa5098bf49924298b7cc114998a7263c96263f5f64c5494cd3f5152d4861e4c457bf53949602b1)) (br 94 (k 8 20 0x13f3050145424e44a0417512911364c9f640926c18c86fa1ec12b4b9909334e6024e62b7d2020fe569beab9ca5a8aa9426481544c18c951184c19c8c146d0f4b692588892b44cae4fd908991fb2733513809014553909cb7e326c9828086295b397e9393064b1315d8d9be9ca5a4b55d4e5fa90a2b27202cd516e2183195253924a7e95b0115b211213651a4053932a1e3c96a99242b122a9c88ab7cc12b5013f460c9626485159399aa2dc78a102489322ad831924ad922693a932113246d393f64e66a2701dc87e983192367ec84464ad7ea2b3911b3f64e6ba2701d68fd2428d9fa549831924ad91275de369295a7ec0449d4555913335275157f39d08389134092260c648cae43063296a4ad91326c982a4c84265ae3f53993a2701ca9171396f95a6cc4d0f4b444e322ae7290bf490983151393f5439399a89c06cb23) (k 8 16 0x28a89c652d1458ca5a9c95afd139939ae89c0414475809573115598a462fe722e66cadc93a7287a3ecb0fe8fa1ec18c93996a7e2d33118339273018a91986c5c2db391fb215242aaa2bf6e331899f628731485498788d91b3ee9299ab643e869bcc5514e64a2929ca275f484ab28699a6e2272da4a4292dc6020933eda12de7ea7842d5e873123ec11567d95196ce41f65aadd8363eaa37c9faa32546e5a87aee5552d91c8498a5a92a730d0909bf435153949c062eb10fd44e3296a1e8a91380a62287314e45b90f60997191825696e6f997011bf0d8b83f6423f672a4a631340448d0f5552d908fb80c5d6353)))))))))))
(br 139
(br 88
(br 91 (k 8 17 0x50a467db44c13145f92a26286afdb27d8ad6385664b314849962a448692a628609b25db74c709cb1662949766ccb4fb43c7449df64356a9193996a526f9ba5d880a5a94a3edd5f9823063a6ca940be9fcc48f37c3ec4da789086226d3cbe4990d9f9bf3b6e89c94294b7440e4a8091f2848390a5c34872249253ca028693194ad44351f969427da8da23441a50347e4a24a733147450a5a8fc858a9b0831d94246d7e25c8da75ba4ccc52aa2fc5fa0d8b5563662c951f9686ec965217f313751f8e893141364c54b9ba5fc95291bb1d47c56809433146ec75019584b5472110e51906c737451b14bf7d881b451d4052128c9127536b9) (k 6 12 0x11d23a5cce417e55c9ca992b6426d1d156cd2e64b291f69188d1c450954c51a6261572748851956c549d722ed1b29cc528d3644e3b2113b29c9f2ad3648a262ad234a5414e59a5c98f01))
(br 85
(br 94 (br 128 (k 7 14 0x16e53c9f4db744895921c56a465e296722a699a3d5f10347cfd3912256d1f2f122bf65c9c4bc6949492a464ed90916084e6328f1bcbf659b31311926cb72a4a365ae449c7f2048d214a92e64a27e7b534a54559625e92c64fb43d82cd) (k 8 14 0x4ad41103251364894a14792d04a166a26c10dd505134b6731d0659466fae502a09133340d63eb7dbab9488cd172df1126f94b6150826d1e43c7497c9c29e5e4d51d9c91d49d9692b34448896588959e3adf089094411129ea1e3a28a8f32c8948933273274db74122dd23b6f63ccd47abe334ff1360c6422d275c91565919668b0ae5416e88ca9e9ea4b1d2942328ea3dbb131138c89ade51992b348ebed83291f68ea262dc93aa28ca4adf31444b2d721254653d245bb2705da329aa3d4f1fdbb132271d24a8eb7d83211256ea4696a528e8c18c9f61ba8f224ad4892528c47a46c108f9295a918991d0d6b72b4a35c8a744cdd2e4892b54ad9)) (k 8 16 0x276a92e44d8a511e41a44b52b493a660212319509571b515244a784337a5d7209d80c9d4f1f53b24f1912eb954b2c27650c054a8e89128572df2ec4dac6a289393893495032e5418e91d495019d81a6ca1d47d2349950a771d13b6fa9e17869124a12651e37a6caba429d89a1fd1d2652647542b96eb04609292652210650b049d4b450a5a918e853907194041ac8f20e02af8851b47950a529688321c97c9e32cb2b54a284204854b8976e9431d4a4a0a5a958a18ca02a55cb644950d48db21bb1d8c91d49483608478dd284dec126536206c13e83fa5c952848a8d24d9464a8d9094a30ba3c8d63e9fc454bc74285033fa6572c5))
(br 82
(br 91 (br 142 (k 6 11 0x4b90acb31c37d195f9f623297275960defb0e64db758eb92440914393693b2cbf8c9baa10fb2349cc64b563b045048dcc55b2824fe634f2831f4adba3756a4c52b5365a2b695cbc65ce632d9) (br 138 (k 6 10 0x9ca525cafd234b4282fb9d9354a6629393949c995088fa7e4fcee46d125268a5acb2629da5a9191ac7) (br 140 (k 8 15 0x344b4b2cc1157389324a557ba9632ed822ec54d969740c2e89260b6460d76862b699d948fa674127ec21ba68a46608f634d9460cd47d936b1d06734525ead91f21d2f1cd9632d7248897548b96e826d63ced5db128246b5ab6dd4a8ac69fcbc28ae24f5033968839972cb244a15f857dc763c8f4beca50e6aa0b2d2b6c93d2350d60cc45da5a4fca9a83614e45ce672f658658d6379f72f4e5a2608a195b97b2ca1cadb327) (k 8 20 0x31c9c9396e8857d96ad105eb05615d6b2548868712656a46a9acb2f450b1cdf34682214133454b9334296a24f3325cb554b2c9aa8a9384bf3e5acc49cd14a0c9d3565b6454aec3ca726c8abce56f2ee8ac726a2a5394d64ebd6e94128454a725cb2c5ca72c5aea99e6c98a839108d65e1cc2df44cd97735a45654f514b965d7c46b042d47f5490a5ea8add5f827e7681b45312fc5097ac77d82858e6c97f311334f8fe9f97f3b2872791c046593260a3e49cb928a5f92e2656acb1a25d9965fc0c374c19393ebd80ca4ac9529ca532d)))) (k 8 19 0x991a4d92e5696845f8fe27d375913b49d6d4c8fb2fec2336eaaad045f9f74d2764fa8297a4f351352a5274edba918a35fce43354231dba5049ad644e56150aa2a0923452e42fd3f9c93f9ac4c9fabe5fa732765823d3f65c4cd9518146ca4e6829a9b34519b591965dc9c1ed429a96b13608aea7a9aa82cd1965dc9e5f19099b764e6098e5c99a24ea2b2cc119b2f8cca497a732d136a89614e5418c922048977614e59632d8e10ecb3365f1946d4218e122a12d59719608a36cc7450a1e2fe025052d48d352a4c19ca5315))
(br 94 (br 102 (k 7 14 0x8aa84548992a5225449c9be32d134ca246faa26d56d4225e2e64a9ccfe824945c9414fb7e471910f1e541929728cca45494e4953d504b92a5291c6369c9193ee5e29d0a13abf43c4a67eadc65970101bc9347c65154050f509190ae9ed2b8ca72795041ed2b8ca1e8aa02a112f8ca3a8aa02fb5388ca85be23f193eca1264379f650a9d76c1) (br 92 (k 7 13 0x196629b30f48c27cd9569465b8a92dd96232a3274a913ab76fafc4644ee2a918f2b7638b71e4d962bec658fb283394062a2b29da565bb1d1b2fc22d7edf91a8424e8ed865229e9293f29474e237d42488c724454adcdfa08ad126b70b74f97edf908ad2dd1d6c8a72fd2f2dc56d3e5fb7e32dd) (k 8 16 0x1436ec852d495392a44fc9f6ec04465b2608d9629ba284931268b232b7658c53046e9326293a54aec932026ca5a8c94237582a71423763296b2d0e1ec4cd824c96a50adc2469dc85824494254aec21ee6a7abe27f19284b6cb315372709cb74b56084f976df31c6fb746eb2c5cdba91b064224725304dd6c8d931c27f39639ba9928c48d3f5f9badf2a66e90ecb15f48cf661c4f4695f246a6c18c850b74c12b52309f6e89fb1cd99197f390c727dba5fd36031307da651f6e94227ecb37c9fb14629be89282dd1675393663976518a7659bec10c14fd969798aa18c8dd14e23d3651942a0b067232cdd0465ba9b5b86ea6d7624a7d44c8753946c1948dd3ed61224608995e5399ea85139089fa9abf2348943d2d07bad91229d829cc64968894e63287b141827d185414854e5f96a4fa2648b75b31d))) (br 92 (k 8 14 0x6e8844da7c126dd4b63624cd947e56286d131cbf7d88aaae4fa82d130536659a4a7ac64f6629389528f7e29f2b3eccb49ea6978d94f8c532c32e3250cf58d0d94b94e4f93650b748ca7294a035d2726295f3164a94a432da08a0a4eacc8ca093ebf18afb26253d3149e52dda6a048c88a9f54d174ad7d9424a5196e84dc7c6ea328524ca163850d0521143196291953596992624c9826cafe9c94132c65a8297454c111fa0b7d7e2633b3644dd6c5093225c76259374f09727db3254ac5067695c7dba29a53d5f4ce3646ef646eb625d3665cc446d4d37e632b96892a5f2b56c629ba63a6c4bb2e324ed1f142505219d94d4e65ac70a3496725952d90a32c52fdf71d) (br 142 (br 108 (k 7 14 0x11a9728c4b94ec11265192e168dd484723a91ab5081484fa9d2d660a5e8d8aa21c5546a845c5413043892c9da565f6e96a990c15057e4389927dba2d632969a4234815093a0fadd4c9cc274a15f9258c8c54645d9693291) (k 8 20 0xcb4f48c8fac52324cad450a452910a8194223cfb40c93284a0a4a7dc7d36375651371fa789340e4e1ba50ce4999d83ed024288124d3b6e96a9b28c752848ca646e285731371f40d3b208df1bb1f2733b40c4c93685259594e529264aa11926dba930f64dc7d032724ccecbe284bf139b2a768f9395652f50932dd348b29424e4999da3edd0dd8f92681943192fce64644bd258cb142d69b4ae324a97e9db7d224e48daa6b2921508999da3edd16b26e3eb983a9362291ac55092681c650ec1)) (br 77 (k 8 16 0x1314048095968941404f206ed0583318c886b45015a69a8d0d18c9194046e9832723250e068230480d06d29c941142ddb1891404c1ac8fb3746e9a3013069e4069a810692343e90a494fb4651b316898e6e8d14a840d2d24d23938ba3d93ed131d5a344c71a263a4495408b19632d4d3652cb5912749d3d4507b6ea828ca475740d1f60ca4429268199699092d65a2344f29c87d93f91c852d4966a48cb5375320a1a0a4292d6449531a0da53913f37dba91a6492aab35609412645f0b568cfc9f37c4cb2e033b) (k 8 19 0x86af2d1305013648aa4a549638ca026cd04a0a464f6327dca45093a54879304a93651aa68cb9486898265a52dd46523176fb4c8608aa98d048c9f72f0d9306b2989150229a9695214e5f93a549f6629b38d1bd1a3ad042b48d659014b6367dca4629191b54d455966ca6522142929bed10a16ea32cb314c11b268cc11bc75a08c5364cb4c8d12328ab2cdf94a44d22849db44bb11e27b2c232cb37cd1306524ca44e6464fb48c50952455234c8ba3046f348ea2649696523411ba49515304dda0a34658cb48ca462cd4fb27))))))))
(br 108 (k 8 16 0x40923190811bc854892f2ac6ea16a258a832505ad44612444dac54192a642bc5998e57c8e4a62c7b97956c10c59ea5e9bc6c48a82126af27c2153623c995793e52adc42a8c3e8b747a9dba28e4fc64c526e1e53ca75a55d0fa60d044494e489ae38d24429831946893b75250e2449af492e2a0859d2c9b56d83194856b071724498a24c9b4ec57d875cd4151a7ca724aa098251a56ab6e8ab46855c948f46c9f94159add7e1bb4124b295a8a0cf5271565fce42acb52fd6ec194b4cebe4fd515053f258cc0c5789b29c99184912c47114e7b1269fa3e4a4ec4ecab6ece53f295462d4d748d3b2ac2bca32adbb3960824d5e3d9af472bf234ee0e4ee37130e24898227e820de62cbd4727e1e918489823069289162b9315560f296a9e45a4448e048ca92aea9f7129c2c8cb412c57e0659991653c651afd) (br 140 (br 96 (k 8 18 0x5bc4f17d7f57d0f166af37c83935b0a7241c3f13c5f22681a4f7f4fc83abd0f3ec839f665b7e8e32c35d5e51996599bf47b58fb1be579466399747afa4c65976ad8cb87a5614e5aa4a99b5dfa2923ba56a9a9caf28cb317653b7df72f07d4794e1fd125790e62d5b59d5314e4395e4dc0c99c4dba529421bc872949b2859628491214250b351234754a59aab1ae6f98e51d53089daa8e40d2ca2d74aea832728339838b518ec59af254e4df899fb230fa5089b29dba818a7375beb7) (br 80 (k 7 12 0x37a64714f92632d561c647071076598eb71274c8e249ec235c8f264b728c4cb15f65746599a991c61f2f0c751532518cb29cb8d754183a66316073914a5993a3f96a5d84cd74b53eca75058e4884cc8d3f227071328962883adc932ad96fd) (k 8 17 0x196514e4234825c8499e8623caf262a529ca64505ae505ba669962758d5e529504a9a52a0b74a0b34cb4c9c44c8dd1964ea529938d847e848d2f6e8b37d84b48c7b46a64a235c53a14a516a48d394bdba5b99666a64e35127acca7248ca5376a2e09951f742675893f539c88ddb0939a0897a465bb7491aa2639be62becb54e4794ca0465853b7cdd32ce224afb0fd49497b34cba8a72714c83c97e9f0e24fa4c38cbcabb08df1f65a9ba9940a2427c5b599364bd4656d495b8af24c9b28cb34952f6e8932dc716592f41d8e6687d8f2c520e4cb34c732c28eab27d136fa1e47e0e97b757291))) (br 96 (k 8 13 0x285f65a92351e6e87879224e3491272dd35839378a94748e1e89b74878851e4b51c6922d5333d09196f595093d27a58e16d227a269be79266da43d0709afda484ed232de922dcd2a1388348b23c9c64a4f4752c4b0b12546d2990b2d4942b0d648d8fb59d1f8ad25bb410ab1e51224a895aac2544b73e8879f67a12b3eadc691cd2f45457e8e55c4c97c3dbb2909387d5b8d22827754d1f438a7505370723f03133a89239ac4dba575235049ba47134546ea83032ba91a8289d154339) (br 148 (k 6 12 0x9b545613f5271c48992f87a4edd17e968d72d252afd2d7ea368aa2626e1e14a8ab1cb31fa93b5df62569ba73152a24dc4c4dc3dbab9) (br 88 (k 6 14 0xa331d8a93c1c4dc4c559be5fbf426c8d49ca79f6a0932c524e62b7c62b5cc783a563752d1bf238992f878509472aef2dab522873ab0b15fb21) (k 8 18 0x284cd0a151e0e8fcb43152d31d6d83a4b410a550b42b8a833707eb1cd7335432323e7ea2a89afc5463ea0a36b0a6e2e2acd84510a3412860e49d514951f818519bf5189b744d90e3f5ae4dcbf48d419c8fd31ccb2eace915aca92389159cb74d21c489ce56111651a8446d136e97e9191b3f5f6878fb1a72229ca326c6b46d4796a14599f65fa1e9d5c838a4edd314d70b36b98efd1155b907939237eae4f235cfd13d5b8cba898a504a1939fab92d2ac8dd5c9fa6928339408b0c1d1b32c6edd539292bcada62a46fd0c549e0e3ecab7e8ab29dbe65ae51224e8a92444ac3751c4fd1423ca1e5597e6e996374796f840d3682b94885a54932b22a0bec31e928aa7ab08b75643d96e671458a65a853321)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, true), (127, false), (136, false), (130, false)] hsym closedAll (by decide) (by decide) hr hb (by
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
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 128 = 1 := hmem (128, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 1 := hmem (137, 1) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1.main
