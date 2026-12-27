import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H1` (p = 116).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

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
    ClosedState 116 238 (0x200080c0000020000000000000000000000, 0x4700020000000000000000000000000) ∧
    ClosedState 116 238 (0x200080c0000000000000000000000000000, 0x4700020020000000000000000000000) ∧
    ClosedState 116 238 (0x280c0000000000000000000000000000, 0x124004700000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 111
(br 136
(br 96 (k 6 15 0x61cdcff02b9acc34c66e4dce6479352151f949577f8595dc85c59ecb154c20397152bf53cd194aa68e88953cbf3466e5749726f4f47d2c26559a28afccd354e53154dff5b) (br 103 (k 6 11 0x13a94a8aaf95b58d5f939319b9ec264910ec5794a6e5751e30d3b4b1869889da5a6e9b0b59b8e686a526b) (br 95 (k 6 9 0x58ca50d1527094a295635d14a5884c22d1a588fc58936adcc4928a92748b2887e136a92c4c62a4b1949c2c3) (k 8 15 0x694e49ba8b191c425d228940424759224d64ba64a9136b128ab0a1a7f8afa3eb3b16abccd234dcf6435573fc9adec9aead374c4a9ad6b3aae91a6f8b45826b334e5c25794a9d43457e66a9bfeb64a4ff1ed574c51f4dd36315352344ea6ce128a32a1b5d2533114e9762696d11354a44bb15225644d8ca275124bb153226c8b54cb525c774a5c252d5b2323b0ee4ba6c49d22aba2d52137290fc9918d620fc9b2654ac3))))
(br 127
(br 94 (k 4 5 0x90a3b2b22c4cd2b709175b) (br 96 (k 5 9 0x23b3755d2323a70dad532c43853992a46989328ad6c90a3ac1932709632b) (br 97 (k 5 6 0x26a94c05210a94589925d36b10ad9dd36278d6b9) (br 92 (k 3 4 0x4a51d2c4a5) (k 6 15 0x9f4da563d8eae120299136b12a499894aae919459bded163597bd5b3611a58c9501436b6137bd88e4bd3d5715e4ba63432864cd6d3648d434ced64853d4d5294c49494b0d2ce3a8f72595b451d)))))
(br 142
(k 7 12 0x3145d24c4e97e5e93762b85210c3949c25f98aa929490a62ac8e118b595e94a14a9b25c8361ae44181513e4b23270a96aea62934787091a54a321da4c54d652b9495912d3548c6b2cea7cace648c99564c32a572c1)
(br 148
(br 145
(k 6 11 0xa4a9aa2d5d27233630b12f4d15357f516ae8b2de62f4ec796fbfa3ec3aaea2d2c8ca4afb0e12a6aea592f2b)
(br 154
(k 6 14 0x29a4eb442353d6893e3cab4e12a436ac424c9d235a270952b50f64d96295b3c32a2a458d63d858c0696c31baa2a428caf48fa4e15aa7a7a68c9696234e12c656c1)
(br 73
(br 125 (k 5 11 0x5854f2b53d4642d0ec8ca668f0922b92e86a428aa32d1374ae8b1988e12c55abf) (k 7 15 0x2cf3347d5709d619ba688916797e235512c40ca690ec8f5a8f25892e2b47160b864a11a3eb44a92fe1b4b04971e93a1ab50ecdd2744eb124f95a8d6894f1625f33c77618b15fa6c9ea9aa2927c58e12c4a9a59ba2c57e8b))
(br 46 (br 199 (k 5 11 0x2a4b5374b92f4bf304939ac5f97a60ab531103305c22fd364f63233e4f7d) (br 208 (k 5 13 0x1191a4468d6a5b04b5384751ec60a7cb91324e96a54b3c6099ebd08d56a62bf) (br 217 (k 5 12 0x468ead106354da2992a4b1374b52e4bf2f49ea2ac1) (br 226 (k 5 12 0x27c7d8d6a5a566319e5e9ec304bd465432a4ae38a1a26c7b5fe6c27c7b689825fe0d53) (br 235 (k 5 9 0x232632968c93695e6c7d8b645a565c97a60e0d53) (k 6 15 0xc12f4689c25896a5c97e5e9835d1163f3366b232a297e5e982ad4c49711a318ea5893e4652b1ad4b608f66e96a26d27384b15c97a26d4b4ad9e2b57f7d)))))) (k 7 14 0x53b44a9304c31867b27ccf136a1a4e54ac417325455828cb842b4dd609625caf454972609c25e8c1384992f55a2f4e10ae19ab4d627cbd4b84bd2c8b13246a6d86988e44699e288c14c97a708c12e4c333c569ba8c972bd1ec96151863d9c25c8732e53e6788d374851ccb9588e12e57a30c248ae39a3490972bd3847227)))))
(br 134 (k 0 0 0x0) (br 166 (k 5 11 0x5245eeae93a87211c3252a470860a726d296a89529128c4eccd4580a422764b35) (br 169 (k 5 11 0xd12f55912b9aa6ee14c4398ca47af64dc8f7d89cbee6a5ca572152c30dc2ca99f01) (br 154 (k 7 14 0x9b22c80a5b4b1c2608b12957a9ed8470961609637d0a319e8f1ce025664253d3d50e333701435d2b59e5e9334dd86e127246a6ed12a6324cc9130cb50eabf1c2b8b16022c64a9d27218261d7ccf2f632969194e64345) (br 138 (k 3 6 0x9d2a2aea7aaacdd49) (br 146 (k 4 5 0x17258982bd2865c8e6e1) (br 150 (k 0 0 0x0) (k 5 15 0x17b5ad2b27270d5d4327a2e4893149d5e8bdca99ec493d556e22f6ca3a9375151a2e53770c6531))))))))))))
(br 136
(br 99
(br 85 (k 5 12 0xfc67094a735949726a5ad62d667abd3c8b07eff11656982bf) (br 133 (k 6 10 0x17d5cc3d1c9ba8e4948b2d51f7f02887649d1d3757e7c18d1e23c9f8f14328c2fd5e6661d55a3aa6ff145b3867a5a4659daf19e864b521475294d539bf8b51ae6ecf) (br 165 (k 7 13 0xe10e18f99e5f99c3f1264cd0c8f99e5f91f2fed62fd1fa1851215554787e653262328635862e648f2593c6789ea7a3e5f91f2fccf1f8cf2eebfd3cce344a799e99a188b47db45a9861cc8f4d8b52bd4f358af23d169107e2bafe1c28f13f1e57a86315435ae9f57) (br 77 (k 6 12 0x51d4f0e651d0dc3090d3cc3a18ceb5b779311e5ad8c9692aa2abb570c24295da294f4de5aabeac4d52daeb264b50b7b) (k 6 15 0x345433848faae7fa34c515e33946479fe1517f95e5fa35b317e4723d8911f3510ec523e47b86d68b26aa1ac622eba57726266aba2d0b7b)))))
(br 85
(br 103 (k 7 12 0x1dc571cc5a90a3f1374ccee1f88e2b87d1a49f244b616a4ca4441296a3a4ec3278994947d399ec4cebecb823c9d8fad877a58776bcbfa389915b47bf96b0720f8da5084393a799c4886296d6a429520f8568f) (br 80 (k 0 0 0x0) (br 97 (k 5 8 0x5692ae1132c56ed570ce1f8ee2a4f6528e12c4851e49d56afcff) (br 82 (k 0 0 0x0) (br 108 (k 5 11 0x19d570a7438d24d9228f29e48937af67c4d90e48dfd5f03f1ed166092270936bf) (br 95 (k 4 6 0x24a7d07d6093a548e1214a92c516c5) (k 6 15 0x4954f5fd5f3fc9f0ad19cfa4d90e0dc8f19c7325d3e23ca70f87b10a54a3c5e11eb522d25bf97f1f88926ebe21d5f1cc9e1cc9a90a5893643a3e9e27c429528f29c98a5dfec5)))))))
(br 77
(k 7 15 0x10d27473338f6214a31ed7e2b49928c5f9ee3e0e63da655e1e4851cd3e26e98d5c5693242d0c7b7fb4427cb12661a264ca264e622c5acdd1e23c873e4d92c44fa668a1ecb121c997f93ac52ae1ed293857e1ee3e7fb0c429322a49d174ad216860af5e15c5fd0f0610a54a64c31f4ca264c348842d0c910b9372529bd2d630fa730caaf3d843a6443b447d519251847b2651ecf)
(br 133
(br 103 (br 155 (k 5 9 0x5ac3533584d146410c3728e66a78d928da25aab4a796a6b) (k 6 15 0x11956c5254d99a328ea6a91a4293a7249f169d17929aaec95553484e122b52647d4a94348d4f8cca499ab6918ad5869652e9e9c94f93d14575455dd4f6ae870d)) (k 8 15 0x23b490ad94c9519116384b116a892a70a264b52a44cb125a92e89cb8b561c7fccc4ec955a22539384a9137a590a991feb1a789acdd532724cd1632c52320e74f5fcaf23c52e9e42a647b62b65610894b51d4a88958542112b0cb51d12b29869331fe8924f4f628abb0ea3abc5f27c94a675f53e32c92529b99353c4dd0e53d5ca5a92a3a6e7b12160d57a7dfcbe15b3724ca1a9ea3a6e9ca9a90a4f0d15a449525a9851f53264ca48c92652a755e15b372d4398923e9c3292425a9470d0e6708fa52ab68ca753e29e2169aa4ccd29253374d46758799ce49cc85fed1))
(br 69
(br 98 (k 6 11 0x894c8f66503f4385f55c3fa79398f97e57c3410e71266d617cbf338f6c59cc53d1f4c8f64697e9d0ea588f6709328f) (br 97 (k 5 11 0x2fc57a3e5f90e7b23243d5c5f85ca8a323f2523d932d913ae109e2c4e12b57e67) (br 100 (k 6 10 0xf62bca947d46652d63d8bf58716a99cc2663229d3398a3c46945a6a5abdca42fc7d4b5c21eca34689754bfc4788f9ec8f264a3549571eca32651b0d) (br 104 (k 7 15 0xa2ae2a3dad570bdb066764d571ec3deec3384ed2d373de2d5baf97c9a9c256cf6b59463847f1f1c258946bf0a58c8991ed335ad5293abc4ceb6bd9454e537266a9b597b386ae5ecb5a5298b855b1c2714d47eff) (k 0 0 0x0)))))
(br 165
(br 53 (k 6 10 0x731a297244c13245698229da31f06299c3453a7b4fe3c24ed1324e2318d110ead62abc86ac2a2a6e55e5270d3ca284a8f2e118c71948792b8e6cf) (br 61 (k 7 15 0x27433cc9948c386a6e891254e8ca5491e4344cd158a13a9f47c8f4ddc2152cf6c9294dd8218b9483e9ba8a2bb3d8f4351f61ab4949299296a0af29618b530e6e3261abf1035c55b5159e538cf47c4eb858621aa49438d24e70a243b64d8498a8e9aa3e13e44b848d94929b08d93988da28e1235614dd2918a46d1457a7292a6f034e8c51c45fa3ea92361ad1) (br 29 (k 5 10 0x338a799d4325e642588c33e861594f3393c8f0c1314fa11a439c23f19d4368db45f98a53c9757) (k 8 15 0x6cb12618931cc9f13acf53d0a5691f53d834310a274a925cc10da85cc8cf2fcc9304c34886797ed130eda6731e4f97f570d992aba998999929119357308c1314c919c70a534f33c975a8c553a3c53afe5797e10a6091a730cf4f98c6899260a5ca71f893316ae33d1f14a9f1dc9733824c8d265c2c129e5fb244f9624cb142d47d26522b6b3d1e5b0cf47c9f24c9753c5ba187d25c6896a99a9eab92cce18c69cb69729c7721c7e0b0778fb1e1931faf8be6797e1dc3b93cb612c46314c94788f186850dc4296d553285f47cbf33cc30ce15d2e2fce63b96c8fb691f63c39a6f4f2bc3269e8f5388f21eae2b))))
(br 173
(br 53 (k 6 10 0x4d4cf53c5947ca7a3f0d21b6111f86d4c4c94a4698a709b247d869d26a30497245c2619336490325d8aff) (br 37 (k 6 13 0x234244472a59e70870b3d1f6c88d628cf61a746793ec7a3f0d23c6893e6297e61992ff266ab92312557a2945c58b8b16aba76c2a98ae5c4cf478a530e1a1870325d39575fe5b) (br 29 (k 6 15 0x12e9d2ae8f4344b93eff286b5aae33b0c1522fb3c69234a52fae1364c523ec34e8a3946cf27d1f8691e15eafccd635edfe7b) (k 8 14 0x5ac7e20c9727c9133aae33d469d0cf3668a266a6b0a3c30e4a314cfa8afb0d0971fad61c49927eae47bfcc694647d4924f35127c6a3f451274cd4367a3e68d853a19267d1467d851e24b434e442ac264987272731f868a9145afb442a58ac114abf30c4e63e5f98ae12669cb25fe7b13119f27215395751e206832ba8f1f939215035185723c68a744ea1a16a99c9ca929d1e2bb33475317fe3433cc53453a1a2c58691e264d1385ff2513a8691e7fd644ea8cf61b0992c4a52fd6133d1e2fcc54ea1a324c57f85791e52d142bd9e62a74629a28fc344cd1f51da25f98a64bfcf62b))))
(br 61 (br 197 (k 6 11 0x12756a8e61cdc47d84236ba4d64f4513f0d143428c4ccd2d54abaff286ab98f9babe5752d5354550d37265334964f7b) (br 205 (k 6 14 0x33ecec38ff23eef4357c99a8b1f287230d12655a19e852a503618d73712d46563a1a8a90a3a9c9459a8a3bfcb0a72c3d166628f335ed815d5634854514399a8b399b9334dd398fa476b) (br 221 (k 5 10 0x5164f5f48d3308fbb9ff4355c33d47364c530d3a4cd394b5fe4e55715fa1aaf2d869614d68b6b) (br 229 (k 6 13 0x49d572ef4320693d14abc342be86abbfc568d661af299cdc8f11f689862a2a4ccc999471f475214e52d7f98d22442a3ec6a4f3315293dec4d55b631ce6e19e855dd1f86847964c694647cd68b6b) (br 237 (k 6 11 0x4dc8f3fd451374cd524cc56ae92530e4f8d067b0cd19b9433fe6685266a2c7c57e4ea1cd41668a4cdfe30e6e8693743454bfd0a4de3e5166b6b) (br 181 (k 7 12 0x324629b26194d55d2347da224a90b3cd9346c29d0993455aa38cf0fd7f2fd1f61cdc51c96ab58ab097e4dd47648a6a9333565211c3256889baaea3a874d6542d18a9961bfc93a92aba722ef4355e5a2151f9bc346c8ff23cb2535699a8c9346c345) (k 6 15 0x29aa2ccc8f193afa67271694a70e03b3383ecf27cbf23eeeb3afe4b53347c5f91f777fd0cb1a8b232475710a31f33264d1568d62fd9f33d8f3fd8737))))))) (k 6 12 0xa6ae249cc5579c34f15e51e3d9f18b7f11a70899629829f15349da2649831f192388e16888540c9762986ff0739ba1acf)))))))))
(br 96
(br 161
(br 133 (k 6 15 0x2a2909b2a795a68c9492a8b234f4384bd92ce453e433526aa2a7a6d46eab4973664b292a537125264d1b795dafa9f19) (k 7 15 0x14558537384b92a691c7c40d2727d3caf0d192a02ff081a4eaf15f6f2fd1f94a6e26a91992af47929405fe4d54d48ca6cdc90a33611399ad1480bfed67b2c43fd4d57d4792a6a4d66231cb98090f57e3228e64a3c709327c992ff3dd6ca6a62b0923639729babe1728fb44c7068d7d675554f9a8c2b84d1be88f2bcbf53eb22fd1f91c94c9949254dd394d4be98691a6a63ca5f34b))
(br 146
(br 104 (k 5 8 0x145216919261123aa34c57fa6446a5627c990f651a36168cca44685196a8d949ff35) (br 98 (k 7 13 0x27cbf10eb88f9ac899c75c25892d5f13d2b5f298d3431cb925c2c1cc7d558ab2658e27d722e47347085dbd1e1624ca3d576391927d732314e464f6858158a7a5a66871cc8794e3d9f55663cd44adf290855afe62ff) (br 112 (br 127 (k 5 12 0x8f5ed5b57ca35ac98d5c7b47d232429ccacababeb68e65567333) (br 145 (k 4 9 0x3ec52da3abace1ed0bb7a3cc72e51f) (br 154 (k 5 10 0x27a4ba5dbc2d51eaf93e5f88f3eaac1b4a7a565fad4d9a5a669cca455946c7) (k 7 15 0x4753357c63c2c1c8c2a629cd2d2b4cc394f6524a69a0e56131cb97cd642e5294f87328d7e2f863a34a5aac228c2b127d1e1729f17cbf1cd1c31eae0dc6725cc7bf972558b92acadb58bf1583685609f575a8ad6c8794ac3b42c8963d2c278be33f0c1b4d9a590c257474c4ada5aa29095752eba4ae728a96c4ae968aa4f7b4789f47c2da3cf693)))) (br 108 (k 6 10 0xbd2c45f8b52f51e2c58e3765231ce3350be2f55e24d3547c2c47a169a9732707294a469a91d4a53548d7b19) (k 7 15 0x4d4b95141c5794693d4ae161a5595e66b2949c4e42f6a2c6d153d8e94748e52264931f6b29ac652111a2fd619aa4f311314848ea9a55ca394d451abd8ab1f36b19c8f28cb19a89ca3c4f17c94abc9a9632185891a649321cab4d4f98cb1c46a6a8cb0ca7)))))
(br 171
(br 133 (k 6 14 0x12b0a12e5619ca8a524dd5866e919394ce7a53e571d0a7a57493763a9eca4115a7a46a2ca464a47372baa2caef6d59294e4a951947c9870d753d2a53999c6495946bdb264e66721) (br 140 (k 6 15 0x11e55af44fb842aed6a3a8a51d6b99a622bcbf958c99bc74d3956c197a4ae8f5957c95d4c55a66ada56f90992f55eb797e4fc8c1a2bf43d4f958c331d5729) (br 112 (k 6 14 0xfb30c55d3e7a998b995a6f1d48cafa6e91cc4ff08f27cab2629ec769619ca3c58f6bda572927a53a9e4c987150fb9ca2b21) (br 98 (k 5 10 0x14f4f4bf9c9b229e631d4044f96a539234cbe4b1) (k 6 15 0x12b344fb1123e9213e5294a9213e542aa98656a0247501485296e9a28d24294a8a9edec7da9655d7c3fd9237652809f2619a2a9)))))
(br 156
(br 81 (k 5 9 0x264d126e7fa527b0b94649f4c94e68c2c475291f51a859528c9c2fb) (br 71 (k 6 12 0xd910e9e8da3e5927fd3c3251f439fe9eae2324bd3e45333266450ff24cf62a4c548e963fe56364c5859569910b2a5927098aa71b2639154659231c5b54646fb) (br 51 (k 5 10 0x8ea52d931d2151490a6668a7c5f0c924e3a91a529ac7cbf) (k 7 15 0x264ab1f668a84959569727ca3a3a7c8c7366a22acc79a84c9cc571ac87628ad235c21569aaa6a3d3cbf8c89f47cffd98e12bcbf2391d25ca727d19456162e4c70e6364ca639265cabc68aa2859c254bfc8ea2a80a427fa462b45b9ac7c49afc576b11a8f97e13254abc7729c5f27cbf0ee6e28b214c519454ca3854b42d2b949454852b42dfe21ce13fcbf365567b))))
(br 181 (k 7 12 0x549627ccd49aa5693c541ecab9a945858e32113370955175926ec649b91e7f88f4ccab2e51970899b8535639bb1d061c066a4f523515354cc99e4c9ea92a2dbc619a3279084c986e1292c93462a545674855952462a925cbe63b4d) (br 186 (k 8 14 0x4d4e142c4d547949567f9353e4ff42c619c31dd390b244e12a45b2ba73bf8653fcab23aae9cf267b156384a942efe2b48ed64a3e350bc988fcccfb344c3d399c3866a27e8e4c8e1499211bb193e5927fa3c8f9531eeb634616325f6a3132ae9a247df661a9e2d4a5956c33455d2434f20290bec688c72d6ba7d85ca79a22ac83619f6498aefe485013e51d3d9335e55d53d1518a6ea644c6428aa02fb29d1e56c469c2fb42d474d) (br 191 (k 6 10 0x1273fd5151458cd47da62619c268c549ea8a9abe45a899565a27dc849a952859c29ec744856aae921a781fd2c7b2ad8648531455a24c52345527485f74d) (br 196 (k 7 14 0x3eda330cc1ccd2b232384919cc386c2398b439a6a9187c9aa463b948d117f292b95b62d2351d2b42dcf7f8ff2fd0f559eca39331cdfe558fb42c5f93eab13e9aa3f29232b933e4c1ba9eca50b564709bb1d499934f571a38a79a89ec75213e5927f93353c4cd5d8ea42b52528aa02fb18aa7a6a3cad9158592147d314a4b7b5ec7a3eb3c8df6a3) (br 201 (k 7 11 0x15cbf2acff266909226c9cc328e67fabca58f627d56252c1d3d0f959f68599c2ac7b42e6aa396d475927fa3cad933859f6a30bf2b91513dfe558ca23a8ad74e62d499344c3192fb3388ea42b516b4f264a7324fb4790b3ed474d) (br 81 (k 5 7 0x1a33747d2323e91a663dd6c8aa8a8ca4299c2c859921629f53c8fa39515ed0b38646fb) (br 71 (k 7 12 0x42cb7a978b17b3d0b5dfabaa7a6624cc9538c97dd3499ae22a48ab85263e59253cb529d339a9fe242b51929929c70bee9bbb1334f6fad48c97ca1e2df8b4f79e19299242b529c64bee9bb1162ac8bd2c66a1d4992c5267f8f929e43c7592242b53eca712a6eb269b9d1455b53d4754e4756a999f629d333ee9ba7) (k 7 15 0x15f43f1651ede4cc3e5bd47ce8762bcbf47caf292528fade4d51fb09cc95a66a2bfc87aac94956a29333466a7fa163ecc38e861ca48f97f37256c5ac699bfcab1ce9a2d54d344fb13752ca940c2fafb5ec7a3e87cccc33388fa57291cd372ac99bfd23192aca6a9199c7fa7))))))))))))
(br 146
(br 71
(br 127 (k 4 7 0xf90b19095a2b4b998b14bf22a2b52eae96ae1) (br 73 (k 5 10 0x13a588b129d6b4743cb8572d909b4ad724692a3653a484953856a58b1c5a9c2cf) (br 145 (k 6 10 0x2628cb147ca528cafc0da8b1cc912d6dee10914c9f2988b5708ea12b5a946e1468bf4acad58b1c2d5c22964dac4b598a32cf) (br 46 (k 7 14 0x588e15f50b1c2f90a72d5c248cd45246d70a8a7cdac2c4c670d657a8eb642c438a868cca51d6cae4485317c8c5adf47708e1a694d859313863a0da6c96ae1be8e13e4b15f49d9ab14136ad2f4451f522244993653a5a8b551b3c1c3591c31d534f92c24aca5322e55d364ad4382558ae1374f9274ad46962c7) (br 154 (k 5 11 0x3163767a36a2cb529d7ad916a569c24697a40cab58b3c464ab2d5c25bdf2588b1be93ac5162c7) (k 8 15 0x70ca45bf363dbe50b0fb5c97e70890af4e12c5b26784eac51d2358f47131466b24689eaaecad1d71709475dd715a5f221ed947cbf31ccf948e15c63bb32628c9b227a5691b475c5a770867ae3477c8f9385718e947948e12e69ba10c549df294a3231cbd7093131d7218b59464e142c3868f29475b38f0f9488c533cc7708f942d29384d922cfb29d6251d0b90df46c91a314bf33cc77088dac8e12e69a3643096acf314b931c708e12d59e63d35f21c2d931e3b6b))))))
(br 81
(k 7 15 0x4647ca16ff4a41374d42c4dca5324389f47d1a2169f47d629ab44235a2bf3843449d4c9c2384ea53c7543962c726a344bd246875797ed909d436b626a25a750d4a4f624657246af21d36139acd0d352ced7a9e42a733348e16cf)
(br 86
(k 8 15 0x9caa29a8d248d3598ac458ad244d34a689dac84d95f5915672992f450d8e4d9ba0f68d50c4b96a9b07b34ae33511534c2da3290e23cac24492948868ca561be848ca6e231cab469429a97b1913a6398a919434649b31cbf9489b5884dac66a123292ad7ad90912bcb56798616acf2f4c35587126d3a7f93526d434658e62be40c2692556a9c87721c9f13355d4d3e5295fa2d562aec207b3492b4b17a266cf27aad274892e2fdfee1)
(br 61
(k 6 13 0xab5e926d92549d19e7fa8494b4452444a7a4653b59055429194e92329385a25a92138494a16d16c88697d1f48cff629434a56b42d1d534e121a936797a99)
(br 56
(k 7 14 0x4d5b32e461bfd231629aa9a8e8b97ca336b17aa6a3a7cd5c4e9b25c9425e94b42d6252c9b7cd0c8e9f24352d5899c314c37f91d57a3e24d9e43c4f5acff51c9fab91d18e3eede288faabd1cc2ade968fa42f26abbfca2afeabc8c7e48c51ce69cb264bc2d7b56c709f34b1c2afa9abda525ae965b18e5796a2bdb29ba190f27ccf21e4f96f67c8c8fdac67a4cce99)
(br 51
(br 76 (br 145 (k 4 5 0xe12562db3c2e5370f1a29f) (br 73 (k 4 9 0xd130cab31e9e4f47c6897ccf) (br 46 (k 5 9 0xab22d0b28e8ea5256616cf1866399e5f43c68a7d1f) (br 143 (k 0 0 0x0) (k 6 15 0x42c455351d31639a9eb7a1e4f99350d9f4709f33d0f55e8fa119e878c54fe3c49cc5465bb474e155d43a38e1a69f294df43750bac9c2a6a527c85431e8e8599e3153f6b))))) (k 5 7 0x9d10f47d732924e8598ab11724e9431d18a2f99e8f93ef9))
(br 46
(br 161 (br 76 (k 6 15 0xf93841a5a230922909625ea9a70c2d7b0d75b1c27cd2c68a42708f9bda52534f9386965b2424f475224c54a5a2588c72e5c29b) (k 4 7 0x2a249a5298ae427652d12962e616b1)) (br 171 (k 6 12 0x7c962c72fcc324258a62c517e8cb640d28ca07595f5323a9621a51940e52d11a27c9313458a16294b44d9858d9252d18c8fc2f94ee1) (br 181 (k 6 15 0x2e4911b2b13447c8d1385fe1f2c72d49d678613455e48d1d8f83652185a47595351d234f90b529c97315fe8f99ee11c268c647e15e6b0977f88767a3e578ac0634426d7d689c2ff33d1f27c2e99) (k 5 11 0x1551b30b3148d1c27ca3a94abea5a3e3ed5fa3896b84c5bea4699))))
(br 31 (br 76 (k 6 15 0xcf2beff47217430d14f90b6795e8fdac28b514e5a26ca527ca3270c8c29a94c2c636896a5c9ba5e986257213458a12e48b14b52e49eb45c217a61a2c832aeae2bc5e98b0b16e86ff) (k 7 12 0x3150b6cd7d1b2509a33529ea3a3eff173230f93458a4761646a336b2969185f9a2c542c8d466d7a728e2c4f9284d19a88b42dfe17e68b146cc2c8d466d7932b253dfe91a8e4fd5c434ff2e4c78584fd6cc72d8d743)) (br 161 (br 36 (k 6 15 0xa1344b12ba3ff268192351c35bfc931feac90d3340ed64a523bdb163fd4748eb6384f9a584fc8c68a52ff24e1636f6b49d035ed8b246a3d6c7cd2cb699) (k 8 15 0x4eb4411a3aa329168ca4f92847cae490af4366162dac431cc32bdfe5ed034989f33cffa38af66e462674757d590d6d5c8ed621eafbfc5792f2351eb6163293854d3e69617263d656b13f2309b6397a62bfc63a4e1623e87973232b64dbfc932da646890b589423fd470c57fa8f5b2467cd2c0ee2fbfd8e31d9e4855e9b1fe2f95e67c2d322b1f25e96231ccf16a9f2bc2baf64986cc8d4735dac91d6ca69c27cd2c27e462f5fe49c2c3fc9fb5af6c595f534f951eb6384f9a596d3235)) (k 7 15 0xb119ea13447ca8e314dd133acafaa69c2d12f4c37f8d157849d1c875650b48d9e3fc938fa6422c835f8bf2fa1e5794e4f891926af1569f29d3257c5f1a27098a5abfc11c5721dfe53cbec71b26198a10e9968abca72fc561a31957d6d1a26cd44264752c5a2639b30b1624b532c513ee11ad5c58942689473e5230bcaf18a6196f68bfd1f4c88d3e47f8ff638d15794e4fa66ae49))))))))))
(br 86
(br 166 (k 7 12 0x1fe9ca6a9494ad11c2638c7314bd4c8e133cc7287b126a7fa8f6b618c537462a86c79988abfc9d31c46a8a81ca5a2314dd31c8f7dc0424cff5ad861c2c3ae891a78c724c949567f98ec39985d1c2ff24d322fcdd0a9989c2c531c6797e289ba63ca56af913168a02346530d) (br 171 (k 6 10 0x30cbf91c652d4c44ce03292b6f92530d2525e89d31cff4a602314dd31cbf30d437c8a9364bf3161a2f491b863339) (br 176 (k 6 14 0x70cd5470a36797e6198ef94c52d2e32942cb4c546c97a4c9c231e17190a585952a8c349a9375254593a629698b52e528583e9454cb3c51b84d92fc67b0cc78c9292961b43) (br 181 (k 6 12 0xc79ccd44dd5b9cc8c38672ff1699b899478e14e899142bd0c326d3a22c9755a6ee19cc64559454dcab57cff80ab32d0cf30cc728caccce724e66a8cbe43458e5197b152cb0d) (br 186 (k 6 14 0x7fce49ccd54515f9a9c24ca4e14a34956b89c3359c8fb91c653116a26d0b8c97b29063d0d864c96af929e6894715061d0e52b28d12851b0d) (br 191 (k 6 13 0x94b45312523168a6c98e51c0455a9e4c986f92b2a39fe5a6530d14b55646a8a72a2a4e2d4d1988ff968b529701949292c4a554d4786867ca61743) (k 8 15 0x1a33ec8fccc369294650b99929435b2a29ec466666c93331c99d1d3518f2942ccf9315270a9e31d16404e14c8ff4a51942e667da3c85a9e998bf458bf7da8c4798ea39f27fa1a275591865fade80ca4ff0afb85595153aa39ff5b26aac9feadbe50d3d8992f55f565ab263473fc6196b291326196af90c331cff9494aa3c34a298e7fa1b5b4d93548d2d19e6e9a26397a999237cca46898f0da5867ca499a9e6e9326298e33d5f53c9f68c661743)))))))
(br 156
(br 71
(k 7 15 0xa286a9444849b1d6125e324861ac914a69d92ac962dd21a6ea02d912e1f68c8fc4dd1d5d63ae46ca461c4d91e49748592bd27c42d8e4e952cf21a6e88b274a9ab8e1233219e90e31c58da545484039188b2a592c513699a162f4bf3246495d162c4a91c26e9b3572326ea024e9525fc55f621645b254ea3)
(br 66
(br 81 (k 5 9 0x639b264a6485ab73313633e1694b442f5fe5fa2cad8d24b95e3657e4fbeca7) (k 7 15 0x46485802b88d25594f8ca8721062dac7b50e42492322349b50d199096c6199e6e9b48091923e671ee439f115485196897a4a4b96498b570ce48d57628c546a8662547576168cb1c85a862a50b6788693a3998f4f2fa3ed9))
(br 61
(br 81 (k 6 15 0x143465355dc5926ca90a11346b6493edd3844a5931f099b0a3e6e916ff3643255e4faf4459f6adafc9ba6632532cf) (k 6 13 0x9d24c5e9866789b948c333cdd26e1a3646eaf4cf398dd364c32f4ca3753aaf1366e9b2cf97a618c924d9e5f24694c7ca58e64d9ba5e99e48ce12f53a9f15e4d8f25493a6e986ff))
(br 56
(br 81 (k 5 12 0x10e31c9d679fe8f93e99216adccc4ba1a55cd62fcaf4da16d129c8b0d94c55e384a55f93efb) (br 161 (k 4 5 0x48d290f254a6d4b25a94a1b0b) (k 7 15 0x24263abc6498e61bfc4eb3d1f08942d2e90a666c90b4e86498a734588919f0b63845c2c2ab84c54677648cc92a2858c970bfca5d38fc63a427f94a484d931ed79308726c8b578af1f8be21dfe4fd5c14b4f27863d3cbe6793e67)))
(br 51 (k 6 14 0x9b18cbf27c8ab3c2a912acaa6a69f2948c985a8642c41926ab1065b28c6b67822e6ea993a3998f4f2f862c74f94a63e384dd2e4cf3248599ea326d3e99) (br 46 (k 7 13 0xc5384639b290c2c629c25161633e323fcbd0d6cf1a2a8abd1f1597d0cd67544f9018a907eaf33d1f27c2f6b2427098a31cd9232869ba6d586d65ad0f9307e31c9d2a5fe344614855e4fd5c25caf35a52a593648617431a223b19384a94c94e1fec72bc5eb3cbf17e57aaed14d8af3fcbf458cf344e12c49f1c25ebfe162fc5fc555729df6a3) (br 81 (k 7 12 0x19e6b0e135a52d14cc469c28c9529929c6797e0ae43b3d1f3fd3222a3e90ecf2fcaf55da29b02b98f192349b578bd7f97e8b08b29d925e899295a20e5152f47d67858aa2d12f4cf4f8b5a66a796253b24e12f5ff0b14a5c99231298b2501374d92e44ca6a52b455e384dd2e53e3249f22d7efb) (br 161 (k 5 9 0x1214b9b2579ad2919e2fab6578f254a6c64a467cd2c8cab294a430b) (br 171 (k 6 15 0x6d458d626c359865e8d263a2c872345601abc1ac63578fc02e6d19516538ea3e92642c93a797c49883638be1ad0eff09b578f29f) (br 181 (k 7 15 0x5854b31c9090b275b263abc4cea27088785952ff0ee1dd26438d6cf12691c7c1428b708c92c4bd384d13654f27ccf8589f33d8a33e323f10b06ce63b8663590e18eff10e35b3c7dc7c3593649abc560311a1cc9d2e4c7158ab3850b26ca97f99e384c52a5278f93e17) (k 4 7 0x12b3ecab18e6cb855131464a8e7fa470b)))))))))))
(k 7 13 0x53a062b953294dc9d434ff26a4d4a8c8e3248d4d3fe5a29c852466391e6ca8f6f25e4286dac8ca6aa6a8e264a77c89d4b4f686d6c31ce1364398f6cf4c899a79312628cc8c58cd43daaf296896a9b132565516894e91897908c092f219e8a6b44a72d66a6d5893655d2a4973fe5a64d815bc972a6524a61b0b)))))))
  · exact (br 97
(br 86
(br 134
(k 7 12 0x1492e5595954d58cc4a911ab09622c4a5aca62b2b44ac9be4c69b011371c662679432628ab44cfa694db095150d279c8a1b44b99284dcc4cf455bf2925a49c68963254a4c7a6834b14a99884ca62549fe48b147d29d1226489528629369924ed12244d946b113651aa59f11)
(br 136
(br 128 (k 6 13 0x54e2c9a9536747cbeacf4329a96a6a1d93540931a29454e89b7f956c5116224fe8f8ab3157ea7b84a2a6e49d4b26e524c4c526d56cf11950cd64d94b8fa62c7) (br 95 (k 6 10 0x1443f45cab1273ea62a198a58952cf11f1c4c5489021fd52cd2a64c45f224cf8d91b29645d36529b88b54c8933d56e1) (k 8 15 0x464e10ff3da364593609a30a04ff4a49d35845a9f19384a946c464d4a93846b670c1948c24e9f4579fe2bd4f3fc63a2f930e94f2bc660db4d53ca548cc166867a75292c64b43063a367fbf94531ccfb795e7fcc431d53a18a59a91b7089b93c7caaa6a40d5322c3b116a9876579b832a44812c499a288b9ac871fc8b28ab7917bdaa645a0c7c99e9b29d3a10e53c7d6f33e3610653b06512f63f265fe33c4189e539fcff22d56c5)))
(br 138
(k 6 12 0xaaaa2f947d3137cb10dfc5a3e98c04949328ca0254bec21562b8aa226e4e9574d55e024067246e322c5192a662c51395449b49ca9a6aca408852066a232fb4c6525354ad1)
(br 124 (k 8 15 0x71204914c423298d94892c63649d391c4a3d36520ee6e55b849ca9a9291b4f7161271b4953998a86cf0e240aa22ac70a74328f2819c855aa7399e8b4a72812c4e192845aa4a716a9b988e126aaac6d255c48dcc5518cb14c71469998e3166a9e89b4ed4ba1893a66b68cf9ace53d466d621e6798f4347ec2384c5ab84e63f3545ca1ca53d0ffd2b2228cc69a60c0446e529883797f1b8c8b59291952c42a6d8eb9) (br 128 (br 111 (k 6 10 0x26296ac440972a526ee1274385729b93b4d0cf4c502565199b93b3523ea1aea9ea9a10f4b26d9e4ee624ed8329126b5946ad90645936ff) (br 96 (k 3 4 0x1fe8d25255b3cc7) (br 161 (k 6 10 0x1234d54d2c4a69b4a524e26ca74e9525a90f51b848baa6c52a6d287754e6e2a73740b3c7d94617ca54d867a6e96c7) (br 171 (k 3 4 0xbd385292623598b4d) (br 176 (k 4 6 0x15b11f7098f4d23293a94b3a52a6b16cf) (k 7 15 0xfb2673943c544c299a968195231e7229e9ca68813fcf7890ff9aa529898e45cc740ca62b67f1b53331e73932a23fd674c4fb47e7281952a30fb47ca9948b92a6629e87fd6c62aac3dbed4b9cdfcbe98a98b2228ad218b7d64452da45146673750a99aa7a31d454ccfb1fe63c7c91b16736b)))))) (k 8 13 0x315329a9629c935206a2d12f460ae4cab5a4688537d27ac889304b9a682490263ac27f8cab13066b312724c869224994e636214c12d57251c3b68d6722d3b55b844489d54cb919e98983477083dd1cdf33cc15e8d13049bd654a17260af45c982a526ee1919394951b11213a48b14bf67a6291b848b97aa93066b190fba19311bd0f2fccf21c9d8d9be464ab2629b09ad349db398219e609c4a599b4d2768648cc18f88d98b4447dc25ca32bf08752d3970bee4b29))))))
(br 98
(br 111
(k 7 15 0x254991bc7f1ec385014b94c6b09d70a6c22d7353c4eaae265fe9ba6c8d94e22136a78a7114d6028caa40c628a2f114650154afc4e82997f112ca3a9029aa3b314888b4ec9590846a3a91276320653da04715360226e869fe7b0919ba1a8b54abc8c97e5495e92a42bd03b2fc4b22c9b4088b26e6e24a48a2a9b13665136bf8d89b2bdfeb112e4a9523590629b1d3fc55d3b8e963311b536b9)
(br 136
(br 76 (k 5 7 0x22c3f9fe9b0fe4b936b5116b109b3f92eab1251fdf24892ea7) (br 56 (k 6 13 0x25c8520c45c8754a2c8d24445a549d08b2551b3fd524891a4eafc14c5f2fcf6a5916af09720e36a590e45ac44e9ac56d6b2d8d6344bf3da36a7) (br 51 (k 4 6 0xbf2449d26c67922a90cf54867aa57e2fd567b) (br 46 (k 5 8 0x1b2ab2c4a69f2a7232aaa1aa909b14d5219e8baa57e224d92a55631e6340c86957175396a7b) (br 41 (k 5 7 0x2fc6b26ca92bc6ca42ab0855395e21d172055252d2751d567b) (br 36 (k 6 10 0x274cf1fcaf2ac6b26c989f2a71164692a11241abc8b4e93608545a2ebf1ac9b5596a22e9d26d192fd4e7b) (br 31 (k 5 9 0x25c9d17eab1c27c96237956a702fa755e4a92e5f96b539567b) (k 7 15 0xab2bca7137430bf5588722c915494f1b15e4391a4a84e922af25d1b4189d359362a48d2549b5f89d1ac6525c9b5a84aafc2786e8da0c7f91a5fa6d5618c68c0d1726d192fd4e7b1f291ad626e862c4a72fccf8d853c6453afc81a6c4b92a4d91a53b44f62b0b129eae26e862a4972c4a78d854936bf0834e97e459224babc4197e4daac689365fa9cf635))))))))
(br 141 (br 76 (k 5 10 0x29a67c852d29b251c31509eb7a1e67c746cbfc2d51221d36f909b33c5fa394f19) (br 56 (k 3 4 0x435213e45e94e7b) (br 51 (k 4 6 0xa925ccf152bf2ac7c891345525c8bf3456285) (k 7 15 0xc929ca93444da424b9224e94e68c945494f390a921c7f4d9621fd0622d7e2a4972349b274be2f57b13d0353a145f97a5590353864cc4d94e464c8444992f94650a3514e5585fac4b917eab206a7428fc152bd96a7b5f8819167f4d8be13c5f20c7b5399e4907f318768189e12e5594f5363d6714f034294c3e4b93266232642232ab2e5c222ca92fd6268825c9529df331464c94845f97ae1344f65d)))) (br 146 (br 61 (k 4 6 0x17ebeaad4514e5f96a55bfd0d) (br 56 (k 2 3 0x145434ff) (k 7 15 0x991fe4c89b5ec3b40c8b2fed651d57bf8ac4c8ff266ae13357bf9245593a7fa1a4c8fc5ca1a7f933431fe5585b2e50323b0d3fd0a531b25f4b15c9fe4ea1a2326c9f281484b1384d14c97426cd925c8b5597e3653a2657226d6a67))) (k 5 7 0x25c40a8ef914f1f14e5f0a92c4b92aefe7f0f94055658952cf)))))
(br 104
(br 96
(k 6 12 0x93a3253ca438a4f4d08153a3293c444888153cd44f652a6a229aa8c466521ed1b88aa492a9ab9115be9118ca946389740d464c9528d)
(br 136 (br 81 (k 6 15 0x246854e5030f63b8cf1fd1f4da37672b618e1d4de4c26d5bc989b38432aae85b7844a623929d571947b21b5b19f1b9c9193860646d524913a18f334b5574292e81c945f87ea78fe57a3e8b) (br 61 (k 6 12 0x4953146ae2a1a6aff47c669436c8ff33e661beae334693faa43647f549264dafc435524082e9c47f2a43e8d6b594f194e9434652522532af0fe169324362ea5) (br 76 (k 5 9 0x50d2722c7fa6c4da4e8ca94a18fe3593670a32a7136a906bad916af) (k 7 15 0xa54c429716a58cfb58ac57a96158762bc771fd5b20ca7358529b4170b60e6f615a0d494dd0c679525f94d18d4e0e28c944cf52c6c4e88322d4a5f94b22d5e10f6b1aca1a6a3f8c68cc6d4e3f14e262a9386ae14e6b52c5494a9ba18a5916a52d6a71f8a926c9d29c67a963649067c6d4b26d625f94b5486b2a55e531175299e1b2a92c4af429744b93a4d8459451733d4a5f91b26c8b43445a155267)))) (br 141 (k 7 14 0xa6a5264aa4b12947da628fa8c94a644b8a533d0a25a46992a53d96d29a9899e850ee9751c8498a3e50d1f4c97b59d3147c775197e29aaca529a9dc9a93c632877b40d4e133694b573251c233cbf29cb99488aa74c9294a72a66b1928e648a950d279c9b25654d326630d) (br 146 (k 7 15 0x815396257d0c58d5c4690258a6a31cb970a8c46855234a3588b929dc23f0ca4e90a94a9a9a9c24908d539625789aa529b26aa3ced4653162408ea9a842ae5c25d1621ad466720621a651e48d4b519429c43853551894a8c754e95e7b13a276b2525595788925c7f9274d5393b26d7223e9daf6a3232af2e65270841a2c91a8f3b26d6299) (br 156 (k 8 15 0x23e919fea3dac96a5290a335715b48ccfd5b2648e9699d0c90a3246537436da325354a519328709b470a749aa527d8a8a3bed5b4eeae26a17ced6b56d4ea315e4d94e549722da649c26d1f48d5194cbe91a86a5a90a2a8c86529c70c55311c29ac8519435465d09ecfb1eb79fe6788b116bf63d6f53c6f33d466729ac49c29a93b5361a2252333e5238535908e1325174d632711fe8f95252943579c28c890a329d5153743447e767dca5467b1f68fa6228e94a8cc73661a9998724e9914c7f90a3285) (k 6 11 0x1355153d46531434968b9436421369da4653aaf21949238ca1431aa63fa3e21a9b67a1e97252a997243e1aa9))))))
(br 95
(br 111
(br 134 (k 4 10 0x54a626694b1148451952c914b012e515) (br 161 (k 4 6 0x4e53105b9d9372146523) (br 152 (k 5 8 0x81b6f370819da9753193451464d96329133549264d94a58c6c8da9629536b9) (br 143 (k 5 11 0x94a428ad244d93a5196a3d89d52a2b014f45e93a51c9470a4eb9) (br 62 (k 4 7 0x1925ca245196a4e9732329515) (br 35 (k 5 11 0x955853d464b913ab7aa6a294b4ee528d9735513b949728debc80a4a8c9739d2aebf87b8badf8b) (br 197 (k 4 7 0x2a51929238a7a4a6028c97259) (k 6 15 0x25525464b91394d52948515a48e29e86520529809238c9725928a8d9452772946cb92cebca289d0b2656ed161ed152963622ca39d88b24e9623246404f68a901474c94454a1ed15294479d))))))))
(br 81 (k 7 12 0x215391115492a5ccc42f4b927672a1a23231398e91a2d6228920654a72f9232869721f2a94d47cc6636465314362245c2b236852a686c92da118ca4893950c1fc6f81c6d5246448c95015e8a94056a52b3c29d725e853ae4bd4291d44501548a932453ae6722a4953262ae1) (br 136 (br 56 (k 5 10 0x126578cf4b0ac3b1ec1ecc68ba069b2522c592669c28b19e949c31b) (br 51 (k 4 8 0xa92449b294ab08946501435525594a7b) (br 46 (k 5 12 0xbe4599b314652519b0d116419264d9565395e6c99a6494a7b) (k 7 15 0x2331b2464aa4a52e628dd5c4d95f43116419264d9565395e26ca92adb22a48d24c9b29caf668a76494a7b1162acb5294f63f1125292567a46152e12bcd91525395ecd12a53b24a53d9244d99e9186345cf653)))) (br 141 (k 7 15 0xb92a445b24cd36449936cf0a9324bd24ca5278649b27ca3286aa4bd24cb5459ec2ac9b368beada2a678f65319270a3204492a7cb85525e96a8b3d9745493a559164d87ca3286aa4c92d49b294f6672625299e2a48d20c932949b29cf671) (k 4 6 0x365191564a902e129a91ae4cd)))))
(br 69
(k 0 0 0x0)
(br 92 (br 111 (k 6 14 0x319523297a488d63f8df3b0ef5b1572f491274d68729629e7718e768c9432a5198d85617b3b46cff1da5c4763635a0c3f8e13790e31e6f3fe9aad959162ff9891d4a46524458bfd2e474ff55d4a9b) (br 96 (k 5 9 0x27b294748ca428e87754d170caabdfcfe8f83b5ed5387b843f8e150d193ed3252946c7) (br 76 (k 5 12 0x41946202529f2ff43d367dd0c929f7510fe87c641fca1c7d0f928f943d1f8da72e1236879fec9) (br 141 (br 56 (k 4 6 0x40ca92868c8f9465c26c99285) (br 51 (k 3 5 0x8543c4f1bcff) (k 7 15 0x4e48c879465c2539b264a147fa1e17152819199c84b9dcfb29d0a2106d2949741936538ac41946538c71bd368c8d437a1e7f8fc9894a325f221ef98c924498c78789e386beb78de57dfe530d9a19362151f7095293a325d))) (k 7 11 0x8786d3ecde3fa147da5c70aa425d7a5389b2a63e3f89b2adff390feafa9e7fa1f571365490f57dc23fd3425d235e8e20e2b4a5c511b53194a3a57d4f43c28f7f3f8de879438fa14b57088cce4989f2449224992a24d624ea158f25))))) (k 6 12 0x8793a3fa8c3e4974c546d909b2adb3111fe55b0470a3219a7b92aaea18af47d464a44a51d92a32812ad821fd1f8d8d9334c71468dc7c92a3e5f53c3647f47d466f4d8c146c3fa9e2f8de9b4abecdf)))))))
(br 85
(br 106
(br 92 (k 7 13 0x127909c29ca034712c496526ca7286a028911286a035b28e29cb54d9521f69991f47939268bcc4475c22a5279ca623851d42ca949e5210ae142ca6c9e4249e02c107f15460b84a942e8e0c170d1d0d18c96511369ca1626c51c2d279092186850a2f2728e02a5) (br 125 (br 96 (k 4 7 0x2035f49ce123aa4a4a6ca02a1216a7) (k 6 15 0x49d3509126d275f9325889ac557a63c0431e9a98a4e14531455624cca4474da1399ac952d4c52947498974f6266ab8fe51c95294b5315a51d4494ae12a4ad84aafe625898e5e94ad9)) (br 84 (k 0 0 0x0) (br 128 (br 83 (k 3 5 0x1ecb52c4bd0fec1) (k 6 15 0x1172651a1e89a9eb04b138488911708fec704e1ca2abd04cb856a535155e98ead2545791e5897a5aa6caa9429891e518285c239a24aecc5154593657d272bc9b2962ebf)) (k 8 14 0xcd2d4c712726c916794a184759889b0fe4da45274488a9364564ea1908cf9488bc9d6d4d45518caf121228a653a6d622b667d7c48542568d3352b727262af26db22247d11731cfa7f2624951150e5c5883ecd5126314389262a4a728a87d88db498a921f5215364a1f6da8d24b276089899e49a843e94216d171114298c55212ee58a6a1f73a234952428a9f6f2534cf306aa304ad2c490a5662262ac9151550c95c2bf)))))
(br 136
(br 128
(br 99 (k 5 10 0x26d5a4c98267b4e5313599aa6a5b4e672669ba5b6b15aa3) (br 103 (k 4 9 0x17d5554b9a94b5164e94a63171225794ab5) (br 96 (k 4 6 0x262ad11ab68871f55a29c99a6b1529) (br 82 (k 0 0 0x0) (br 90 (k 3 4 0x3e4b12a499) (br 112 (k 3 4 0x29a9892ec5) (k 5 15 0x4a93a4295af925d31408851f54d2c8f95a531534d23e5694c54225d524cb144b8dab1)))))))
(br 95
(br 83 (k 5 7 0x56962d93e4c52ae3fa366c98ac103cb84c12859a26db27b) (br 69 (k 6 10 0x11b23cad628ad63a242da42a69125484c4b6a6b1521708a9485b27b046a9a8b9ec9d2b58a1ecad6698ef9) (br 62 (k 5 9 0xf67cb344eaa4a519e178632da6ec14844faa654ca52da6e90b84224851658227552c5) (br 139 (k 5 9 0x9986320eb667a3c66922679b2909ec315824cd4b16c733d9f26794c56aae33d4637) (br 169 (k 0 0 0x0) (k 7 15 0x2b451582c513a90a8451d0aa5962584b14fa0663cc423ac560827d82c5a68a123d9e19e519229f1de626394c629429894628d9e448dc489b2638a6304f914c3153e318ef5b2d8609127c99f4b56c47ccc5e2b47c912c518acda692d9093a23c8698a50a7c7ca55a30ec669dd0331c3619b8f18f29cc50d28499a4f7917d5a58a98a1b4d4845214c6769d5728c6f25))))))
(br 83
(k 6 10 0x478977089d0fef925d323e542c50971b58a44ac49890e39936d9162b50a21cce1aca2e3eade0fb8f19a4b8fb6f479fe09e871f4733fe9ec1)
(br 98
(br 77
(k 6 9 0x7faae40cf6478fb25112ad927495f21fca90fec767a641ecad2672246ad4af85b58eb6a58671c94b3d95b4c6af17)
(br 71
(k 7 14 0x143732b49cb1e57afea79fe2626513cff4b99e19a4b916ad3dd2ca791267889928cd8b8fa3e49745a141fc8b25d9a53c89578a92250eb10cd1a4d95687fa24cf4969f351168b89999492a2e7b9a83eb04f94c4974293319)
(br 65
(k 6 12 0x3da7cff07b29abccf24293a5a0e69f18eff33e66c3a6421535999f4579328b15759e672510f1706d22ecf42cff33aaf4f)
(br 35 (k 5 11 0x21c6333c10e63ccca63e9cc7f0d63f99c8b19e359fe458fe9919e438fe7b) (br 29 (k 5 13 0xb545c578ce7fccc13f250fb170c60fbf89f1ec3e25ece1ed33179331f83d95e2f59c9e7f99e53) (br 23 (k 6 12 0x13e57ccd4f2d51729642a64214c716cb52a43d9cc5aa5d3e08d1f5822a4f6894655e1173d8ceb3ccd9e19caf33c8bafea9a5e9e53) (br 17 (k 5 8 0x8ba7cff2bc2b64a4c89f45a2f7f0a12548b264a6abd3d37) (br 11 (k 6 14 0x99c2c4be5ca69f13e3f0e67fa6e4f07d07c4f25c6365c734f8ae33d7c2787e2b98f4f2668b96a3eb3c25c8b2fe939eca6af) (br 41 (br 167 (k 5 12 0x135304971b4ceb1b764cc6d2252dab93c3f182af18ecf) (k 7 15 0x214c116cf63587b3991b4b88baf292e65af24a8bdb41b83613d5ca3a967bbfa7c2ff5710aa5b2e4b8e67b4f87c10e3ee656d55c7b71d974f8fca58e66798e4b93cff30aaf856bf87b1ac975ff2e5fe32af)) (k 5 9 0x999ed5746c939475cd19928cf2bd6a33e2f7f09f33d325acdc13cff33aaf4f))))))))))
(k 4 9 0x2464e2aa16cd3648d2d4c7)))))
(br 96
(br 83
(k 7 13 0x1298cae50b3ec4f9713fd35534ea10e3eab65fc750227cbf10a3a92c398fa8129aff15a3e93966cd5f20e65d0e4ff5c4cd5341f5fef94c86d0da7333562c5202b69298ca6a10e50c74f92658ad908f4f4fa2e88f8e84fa14b12d49924a26a047d628ab91f253e41f64ac55688318c5b1dd6b1cc7f0ac449064f9ed7e0f69f23df6e1)
(br 95
(br 125
(k 5 8 0x3652145c6299b4d29427c779293154e76e10e14cd31b1a9a90c742768513ea9d84b17098f29)
(br 139
(k 6 11 0x2449394dc9b76529ec4895b16cf77f13e3b88d534f9294f76b07d469262b090c95021fc9633d2652a3c3d9224658ea304690329564a53e63252ebe548af1f58b57)
(br 146
(br 62 (k 6 10 0x812527c86d708f94d462bfc7ca4f4a4d48cca4a2be71e450a612c811dd03479464896c256ff31a066384e314534f5022f27a9dabe7c88549e6b21) (br 48 (k 5 10 0x2341aa7c41912c5094a9ae154519aba8a6ca3ca1) (br 27 (k 4 8 0xa88fe9aa4f311124708329b14a1) (br 20 (k 5 10 0xb9374a3a528ea6a7fa3c988d45c89a4491c2051e4f89a5688f20cc729b14a1) (k 7 15 0xf48d464b9374531c26e99a63c7727ca68f022ab4b947f041f39132a928c88f5ce7422aaa3529aaea7a6e99a105192251b79077708feb6a6a374ad638b1235354fa0693cc423ae13351e4f89a5689f13e830c61d93e8f29b140c74895e5cbe48a90a84989724c55a23c83629421b)))))
(br 48 (k 4 6 0x232e14a4aebe56b14d4694a949354a63333) (br 167 (k 5 8 0xa5e3cc7139478e15185099b39bf919ba875224c54f6d62772b63cc740eae7d) (br 62 (br 181 (k 3 4 0x15947462be521) (br 153 (k 4 5 0x4a49aa5681c74aba4f21) (br 156 (k 2 2 0x47519) (k 6 15 0xe11313ba069598f1b19c5dec28f1ec7ce743f94793232949f28ee247ca5298a3b7f18f7518ec7aa64a53b95a0757)))) (k 5 8 0x52c20d8a479429f23280e3c1c8e17f8f67726ec7)))))))
(br 110
(br 140
(k 7 14 0x145890fa9a935b0a362eca426aab9f4b92451eaf8fe4fa0411e578fb2558653591398b939999474d559266dda064b1d0af4785d53c4b2048f3eaf449557a3a2e4e5374f63a1acaf15e499027d23e5299)
(br 128 (k 6 10 0xbd29e56a2f3526a54ca44888f8b933309327dd3494a6aa6dfca69337526a314a9a6dac1f66ab6932a89592c4994a64e1f55361) (br 144 (k 6 12 0x4ed4d5897a5853d9ac94578fe3b93512c9347c5c5b527578ee62942479225cbec488912e64eb526a259262c33524d5e24d1e7d) (br 138 (k 4 6 0x3ed574945e5327da4b3924b31) (br 148 (br 147 (k 0 0 0x0) (br 146 (br 133 (k 3 5 0x3f9ac7d3ec7fa668f) (k 5 15 0x832b481358fa47a620e8561c88e3fcd47d94f9ab528d172a690f51)) (k 3 4 0xabd7d5111e7da9b0b))) (k 6 12 0x564b10fe85af57d2a21fe4ab8c751b0a3e05593366aa8a4e264d93eca9171468ff5104fe147f2a33d53cba25b145b69eb0cd63b3929a9a96128e9acf48bcae3b31))))))
(br 92
(br 108 (k 5 9 0x24a90a7a36b84811d4a51578b96a24c8121d0b92a371d) (k 7 15 0x9655d1b2e9a956d02177064851b95892b0a95cc5ff1d53423c9f2584d475027fbe4a6a7a18d4090a44ab55d1294ed0b21efa229f4aba573d9289cc941fcfa2694a2e85b5d2ef3d8c8168b2c6d3427aae9593ec6cf64224a5a93cb390e8193f5729f2b8eb84910a942d318e8a949e5222e92c7494a663215293ca449c65f2cd))
(br 98 (br 125 (k 4 6 0x41876bf9fc8e962214b170a7c8e962af) (br 65 (k 6 11 0xaf2c4e12648d8611f499bb899638b2485628103998e9f33ca6478fa8b92c335328b91b3e974a6a362b53d4652b23e4aa78af8b8fb35) (br 71 (k 7 14 0x534694f4ad334e12d4568da2d55e464b54c44d1b4aa348299a5c24c91548490a648cbe51d3e9354c5254759a8115a3a84f46a3a4959a34935114532d5c21fc40a2b252071b0b63fd5cfa4b2428a8b52669aab9214c64aff) (br 35 (k 5 13 0x7d2d4992159e31dfe264fe579ac3f95e8921ca905346853184ea21df28b932a1) (br 29 (k 5 9 0xce1bc94b51f452cf631d2bb5817a7d0f3fca1ab84ae9615c943ec5efe2667b16ece53) (br 23 (k 6 12 0x8ca35172a4972d499135614b146a7a2ea2e54a2425e568b98e319f4438ae3392ead0ea5a821eb2b78ce22c947d0ce43ad51a27cb51f52e0b27f3fc8113c63101a5a7d326b) (k 8 15 0xff13e991f4b50e643c72409fe1b8fa1027f27d0f3fd321f4872bd6b7f0e699a0640d333daae24a4c96a3e9fd978dd9c20725534ce18efeabd3c27c5725c8c9ee4a15c9731c9f5bd939c89f15cff31e3627c5731eae08cab53e21d423fdb14486331cfb2512e4fad4408ba3499a3ea1e7fa6421c5d4d53f17bf8c75bcff22f7f0fa8b96f45e4b6b11a54932569134d1524cd5e9e530cd4c8fa8b99319c95a8e7fdfc95aff670571ccafbfd3e4a10a6b1ecaf27c971644bab44b8e63da269a0ce35a7c29902afab89f25c731f5332d636172361432512e7d1fe3fa6517bf88baa6549424c94c264a74d0a12993215dad57a7a6e23))))))) (k 5 8 0x50b649958446542c7534529266c82669f23e4ae13355afb))))))
(br 141
(br 98 (br 86 (br 134 (k 0 0 0x0) (k 6 15 0x159125814e419ab19a94240933384a19cbe47cb640fa4d99a811a440b8440a25f24cd421ff2529d33588b54cd256ccc52d0b1285f31509ad6c9733dc27c8f950a6319)) (br 76 (k 6 12 0x22a22b4792a5ae1285212c44952d708c2d1e434d121408a4b85212ec749294d25e426cbfc90942485fef9) (br 61 (k 6 13 0x9d9290a9cbe4224d97ccc4205f3214644f5574745fced0213f355955f5344fcec449f24aafc722933557d595353b2e86692f25455fee10f91f7154866a385218e84fafe763368e1c9fea1262a9) (k 8 15 0xfb5954d1d23a8c9b37d1b27095258943350e1364a92c4974713910f25455219a8a72d6a6385212c68e4e5258ea042a662509622d5c26ca42ff033d3355eb325475c26c87fa84b1272c2b85f2224b91f6971027fa6af9374cf90897374f98c812b99af34d5747d7ca3b590d953a4b352668a94d9289f53bfe62850b523a9ca1492c55c23864225ccd0da6ea1572484dd6c9155484589742b85214c6325d1f28c9194f44fa6cbf2c64a43d16385212e4a93e9f610f428fe4b9b32506d25dc23ea2c3c9524096290ad4a6a8e9a96290ccd1e67)))) (br 103 (k 6 9 0x16263a663e8f92c4d94856add146b4a8a4c50d214669ec3fa3ca3928a3e3da32be9f4ad874de66bf) (br 99 (k 5 8 0x2fc95374990d99aab49b13e51d293e57e87c648a94d2950ae1) (k 7 15 0x2f495274aea667daa4ad2847dac492a667dae4992d414e56be5334957e50a1a7d8a95c9354c45e972a18cb344c64a9991d7da1ee12667d94e24b5b11e568c2f92f286b75314cca7252fb5f86e9f2bf5896a3fc5ea248cb74a55c932d9))))
(br 146
(br 81
(k 5 12 0x5795a1f4a15e96a63b74953ec05724d8ee150a424e97a274bd3e5b26eafc3e632859c2b9)
(br 76
(k 7 15 0x892d47b21e97708972b5625a4a3c563207d7fced4d45df2c54347ca525a962dd09b23d0f6295e5a962d9085a3ad93e5196e89731c7c9cc6926c709f58acf12e47632374a794b344bad2a68a26e9f2232a4c746ea33295359ab9)
(br 71
(br 102 (k 5 9 0x4a48a99e62a1e7db84a39269aa53190cf70a32a125293a32b9) (br 103 (k 4 9 0xad489b2bf25cdd2843e8d2589c250b14b5) (br 98 (br 127 (k 3 5 0xa792ef928f3112ee1) (k 7 15 0xf9224972bc8726d7d127464e110a57a1d212436b7cae21628ca62af26c7d13e95a1d219a898b85352c68e1c32b4cc878e8b1386168105b43d0a0ad278cef90d4893756a1c38f2fcfe12d2b51d44b84dd0d5161c34f43d2e4b11d5c93548562214971fc4296a4b96c3c897456325aa2dc25d)) (k 6 10 0x376a298c74b10a75c9f22046ca429111648ac4f9285babd11949d725884d8bc8b16d216cafc3e5314857e5a972e1))))
(br 61
(k 6 14 0x364af17ee10857ca42102852fd6f1e47f256ff25dc23849b21caf6cb14709126cad44cd212858a18ae156b3c3fcc53edc2cd)
(br 51
(k 6 11 0xd9244cd119629226c9427db841fc9f2563ebfd8af90791a57eb11296e9f2b904dcc5621365f8fac5374cf7c89b6c93118acf14d5bcff62be4973edc249d19204e13e572ad)
(br 46 (k 7 11 0x953ec972e4dd1f65f906ad1b290a32564bf3edc21ba855c94c70a428c9726c94b45d27bfe9c94a428c89526ca72b4fb708535c8ac5ca928c8b1475b222497454cf70dac6e98e628c598a428c8dd5a5316c863a2531455c357) (br 41 (br 86 (k 5 12 0x2c47f94e4bb84912d4b92fc70b347c962c721ed91b26698e5ab86c9a66cf) (br 103 (k 3 5 0xb1334d9284dd) (br 102 (k 3 4 0x4c51925cdd) (k 5 15 0x11234b8481284b14f84fa24b97f8ff5785b4b8b94661ec522a5cafc50b745fa1ed9)))) (br 171 (k 6 10 0xd9384509b28c9ba7db1c1fe173e4c641b14989bacd17e7fa1e20c6926c6b4f8e14a48d1734d454f9232dd15ab42f4bf31eb231efa5351db58832fdfe1162b95abf1ae8e3f) (br 31 (k 7 15 0x216816ccacab4204771cd7e359f61995b4714b10a489075b5f9ba7dcd4a7a8eff0cf398813fc6616c872754d56dac94a3a2bebf374fb9a83b8e6bf3ecada39fe206adb5eec0ad5fcd696959fe1fe3304c73b5e9c539f68189d5355a25a98d65b35f4a5cd422d7e3595b473feff93) (k 5 10 0x314dd3ecbf33d0324c5899a5c9b233dc2ad0cf6cb1a63a1e351f2142856e8fb374cd8a99e49))))))))))
(br 81 (k 6 13 0xaf2e5b2709621163eb74e15e933390509327c95a58a351942c5f9324fb8672c70af4ce728b8dd4cb3cb5) (br 156 (br 71 (k 5 9 0x136668fac518a7f94ab9070a2d8a1f4a55f90d4a5726e99e384a1434b94659aad) (br 66 (k 6 11 0xc72c44658edd334374f920d3e4b9214cd9e0d747204fec518aa72e4338bf33db214c33a0d8e13e5f8fec5ab867a6aa7b14ff18b012e52946666ad) (br 61 (k 5 11 0x26d3e27a8e3fb14669c227ade6e9b26797a5f9fead) (k 8 15 0x31c8b15a4199a5c98a991726697efb06eb1c6b1f9f66694e0fd8a5c8dd0fa33d8a7dc052d26a5eaa68bc648cc550d56dac6294e5c8993ec70902a8a2e31602869ff6b4555a5d0b16e94e53d8a5c9312940ad8a6ebe5151c31908b16c9315d7e26c6b4f9fe1756d5c6c850b759e5389f15c9729c54b3d8a5c899224771ba8b232cd17e7f99e7928a6ca5d5a530dd639f66c99e33cf92426ca5d8a5c901464f9374e13642a8974f8fec50fa99b3c384fa999f6bf2e55a67)))) (k 5 12 0x2e4bf24c53bfc16a5894f316297f350ff4d6624ccf5290996298e5c99f0120294c54629730d))))))))
(br 81
(br 95
(br 77
(k 8 15 0x224f9089aba2a7f9226d0896c9be6e92a2ae8910cdd0869129da25aa34318b546b1e344b52a62e7b04b15cea1cd1a1d69a11a8998939226461d46c9c23aa246a8a83a90a9cc8c428fe89454861be8adeda32d49113148d5b509225ac5cf6d50da3a84e2b891284b96a87b6c8409f248c948b2d4204916c8fe7d6eaf423dbe0f60b84e3791edf384444925d51d20c579db54bd8b85cb7c406768bb44d5818d106c4b1f46723d8ea50fa68a4ad18d11f6f6215b75745e8f7392a62ecf)
(br 125
(br 82 (k 6 12 0x4744e5035762e57c7e405c25e8e103df4a1a662869693f2324e4c3266a3fabe48686549c33b1be869194850d6498e75) (br 112 (k 6 10 0xa91cd351be45d1b3dd6c49a763f89f448f74d1aa8d91edb88b18d3551f1e355298b93f311396a93b949172f573232c22c82d584593989327c8d9c952c1) (br 92 (k 4 8 0x2f50d23a7124660deca1d7c5ec646a9fca9) (br 87 (k 5 13 0xd9469cc399d48116c271926f22c7b22e932f47f) (br 62 (k 4 9 0x29d154951b294749f1a26cb54bd) (br 52 (k 5 9 0x60c0c45b7ca912236a9a244811fca96084692665245123d97a73) (br 42 (k 5 7 0x3251d35480d34bd13e638d18a8d18188b6f95291) (k 7 15 0xa12f4c117b192a4649a28084558e8fa35823546d4354254cc43294e5e8f74514d46d92608fe6a9531d17a284c110c7b2b4a74688ba9a8d27cbd3251d389529117a548fe23182918da8a97a3d85ec84468f70da19159a8fe54836982218f68d24286d0ca9488b44690a6f9522a4356ee05b045dcc79dc544692648a24545354658e4fa2e5268723398dc3891a54844a34752043fb54a6af48bb1e7b27ce641))))))))
(br 141
(k 8 15 0xe129aaba7622552911c2549ba1c260972d5274215c29497a9db1c4f94216e06cf374fb5d0c12f4a1364fa26a46a3303455224ec9f1dce65c8c75ec852b739263151cdc3250739a8a24959e14335495c2a69394c51f28464a72a4c549cc343b94d42a73219d8a9a628fa8e8b4ec4e6868fc965225270df4a122e22d10fa529724c47094b114a4afa6b1d2becbaae9bc66ba18f474dc9f9c9434e477398a11ba44a2d3b54ccc20c6f1fc5b138e6354ee56c5b4de061063462a54a4516a70cf7091a2a7693f8a9b3cd13755219ee1234679a26eaa6de0e24ea6e2d9f4a52e606b5)
(br 69
(k 7 14 0x355352a41fc8d6a97a63a32445294eda27c939215b2345527d06f4983faf88e318a12d69ab651a364fe1a28131c8f8cabc92a226a849c643da35be2346fcd46fc662a444df27d529115a88a4a1ec515345648536717311b489455aa4c46aa2a6f87640e2cbcdee522728ab54c97f9114e58e1aa4a96a753643a9fd1ee1)
(br 157 (br 45 (k 7 13 0x4e4df04e4af64a9a5e98e423053194939575f286d0caa8c727e3e3e686988bd3e8671dc7b2386490a4f97a3d9cc7d2bcc73517761c855ed5b3197b51d5b3b8cd98c7319ea64e4df2c27354e2e1f52545cd11a2a7d6d8e1133150d3ee1) (br 61 (k 6 11 0xb50a17095edf14337ebe51d61216ae1f469356ee2bc369f42f19ef6630dfafad619ef637da351cae38463539dc6f9394b51d485436a97767d873993937e8a86c5c1f47e17a1a448ea9f) (br 21 (k 5 9 0x1f8ae20c7f25c0c5e99229c9d2598c2869aa749614e730ed071713a7751c1bc7d18c8327496c7) (k 8 15 0x13133c9f15e5c8a170c943850219ed79cd1a1fc735293ed129a92a72435a215d574184e9cc774fc5ca399e4fa0654ad42b81e1f85e384bd1a4af3184097a6348ce6df08d13a6f0de3f0cf3795c688e254a0c672becfb2eaba6e7f819151726ace703318c92f4418fe3197339d84909729d272aba5a90aea8eb542ab6bc3a3ead943abd150d8b89aac2a72944715c7f19cb7a2ed59be9c8d137e2a4d6027cddc8ad6ea622e7322e8327433a253e4553918d7b18b3ab8420cd19ca2b516392c27e4a29439a349f688bd0caaba0c9f8b96a1fc9d6f8344cf5dcde398ce3fc0c630fe354a5bbab7530734e5032a50620cae4c525ba9318e8cf86c5c9c90615ce631b1c4ea7c961b)))) (br 181 (k 6 15 0x11737d3940cc71aa2b9dc8fa7c81a72671c25787097a81514653fc70b550d21bcb3b87f9aa77d18e1c79431579ca9a49686d52ba9c9bf454362e3446f2d46a9f51f4353e7b) (br 61 (br 197 (k 5 11 0x252df4ccae238ce2468fb7d331ddecaba87a3266a3e3c428e69f) (k 7 15 0xee1f69c6f95c650ec37dab1727c6a93f6f22e4fd14509171aa9ba52e1294b190a86a6e7d1c2ffae8535ab5d2aeff4dd0dc9850b851f1f4538fa85c089ea9a9bb446f1f4a723ea1d76de1223eca4ff4355223294a4b5508c471f491a6ea147d0d6f89ba529ab7ca6a9d2547e2b7b)) (k 5 9 0x17f37d5f4cc8bd3d471bfb30fa53a2e7c8df4793e33d4c33cbd3e95e63))))))))
(br 103
(br 104
(br 77 (k 6 12 0x3da856d4548aa54911224558f2444e99262509ba808d52750db6885d9e2ab10728aa94a915e45437abc4e1dab421c7242a2a4896d2455ec7) (br 41 (k 6 12 0x85a36b1304c72166098e7d21c9d8b6af119384d61fd5f384a99d87d1ce361cce185e64a3890d1525354469930d4de761c2b11f4c12d6160bd67ad8738ddb44d4a9386762a76757ca6cdd3b85a3715) (br 84 (k 0 0 0x0) (br 35 (k 6 11 0x26bda2f0b2163da368790ba7a46a39ac1fd1918cd62d85b13b63b1e6b18e16af20653dbeb503b16eda85af642e2ab1) (br 53 (k 7 15 0x10246a442051131d298c96b388a9dacfe319355ed2945cf61c676286a9dfc2f0c74f85abc858c6c9236ad94763d0f1796b42c9aad71b48c8dd1c8cd6efe2a691dac90a2b3b56d0bb393b56c59c4e31c2e9ec10f66fa064bada25ccab5) (k 6 12 0x1f4a19aa862c491468b1708ff3b2868c8fe7099222ae11fd624b2428a9423ea1a304c9b3b1ebd8af3062e4347d4fc2c2b71942d5e7b))))))
(br 110 (k 7 13 0xa7a726f46c359064da36990d9264a15e93a568af099b3b1e9b4549158c942855e5690b23cb3b1e31a6d621528f2857adf091205015e92a5093a5293937d5210280af4952849d2958e7d135475314a5218d8b6858f642cd65794ab5) (br 153 (k 0 0 0x0) (k 6 15 0x4091aa12a4b14545a97a37d399d8f616b4a69e8b96a1aaaf535294ddbe6b129a79be8b8655b56b3b1ed5a0c131cfa379bead1ed061ed2a1ad1e17a548bd5695f1722e630ad3e8a64cb1d3701))))
(br 111
(br 94 (k 6 13 0x2149d1651f91ab6a694ab9454a104ee4ab9264a9949920e21f61642cfeb924485a6a46b245ca72a19089193d85ab6b92a43ea6632dd24694a423da2ad5) (br 100 (k 7 14 0x11914a1c5114655e5a952d11a254c349523c4e91a8695258a8425286a86712346326a8ea53195788d42c85c852958b745352d14ee1376767d85292e53cb53d8593b3ec4b9ba52a470b2ae53b863a04723c631dd4f85b75234c491d6cfb8c89cc2e1ab9) (br 92 (k 7 14 0x42d0da6a523792e91a6494a048ca464093227eae53b8498acaa290b26e4a25e02b124286a948ea1a80a5207359242ff1bc51a6925406b623b591bc48676ff989214750b2a6461574da1721435013fd4ad5132a6b325894a32922dd) (br 104 (br 72 (k 0 0 0x0) (br 87 (k 4 7 0x2048929429ce231a164dac519) (br 86 (k 4 8 0x4946926c8589d4a537152947d43519) (k 7 15 0x93224f6d52043da4a9d1aa9b93baf4345290e4fd5d6d1946e92520250b549db690b294e11c494ab69ba628fa6ca18a8524993790e9b27eae25298bec2e9a4cab111a409260da46a1d6212eb57089b39a9d1921a32a32a9)))) (k 3 3 0x3ec80a9cad)))))
(br 99
(br 138
(br 110 (k 4 10 0x235191395ed6142df668b052546cad) (k 6 15 0x995e962608b130460a4aaf7da84989368c87126d1980a1aad13542d193549b5793e232afa7a1e8fa4a8d87115f0b26d195690b46582d1))
(br 57
(br 77 (k 5 11 0x1c95d324697a32abd0f23cff1b23a972409aa5e9fe528ce27) (br 125 (br 143 (k 1 1 0x135) (k 6 15 0xb5dbe869da668ba6e4973e5eabc9ba66a3e3d7f26a4ee8637a3231d3c6e8d6449625ca3c5ad0b2cf3b358a5305629f)) (k 5 10 0x8d92b74e1344b91174cc8f1bcaf5c86b1bc7768c2c35a3e509fe579625e8ee385733b)))
(br 66
(k 7 14 0xb92b4384c916249992895c84dabc9f47da256d343851926d7256cc4264c921d72568a12b5622e4a13a926136af2b513231a22048d56d4d1b4895697a5110d5693223280a3abd2debfa9f573fd7221c6f43c9b1dc9127d1f68a9426d5a50ce14649b5cbe446a322e4a5a180e5192249d4c926b992a364650b1b24c9f69b1728c9f248a0222db28f0d67d5e8809b2bd2355add)
(br 30
(br 183
(k 6 11 0x70c94d5444344dd858bd53cdd294ff4d9c3571ba529f2b4d14a18bd929ab0f135234e1b5870c94d1266b64d48d464e14588d4d4e19d83064a8bae43793ed185852c2c632349b465f739)
(br 192
(br 174 (k 5 9 0x2c5a2385195cc8c5897256a2446572f915a5eb7411aaf63c9f53eae709fec1) (k 5 15 0x15a5c9a2c7abc9f47c80916ff1a2465728923e44a3b5b1c34d4c468b045e8fa9a9368cb74f9))
(br 201
(k 6 13 0x1435fd3b27d4f27641bfcb5a767da17331370f087578abacefb4ec5e11f0b66cfbbf88723e9e2357f1f8af53cde11f0b50c63234e14f88d50e3e26c8b42dff39)
(br 210
(br 156 (br 127 (k 2 3 0xb937501) (br 143 (k 0 0 0x0) (k 6 15 0x42c71235351167da2eb3b2e23a6e26f0bc7abc14d57a39f69b89347dfc2cf5b26cfb42d3b578bcb59f69dd3c18d5e469c23f08357a9e6f0a56891e6e90b5c9c29f))) (k 6 10 0x9b4d45ec650b384569725e9e4568046e89b2350b386aeb69ff690d1384bd929aa88b642355ec793ea79c27f91f3fe36c1))
(br 219 (k 6 10 0x63d7f47caf43c2e53e1f98f6bd4745d5e4656d878e42e6fec79368f8b3afe9bce51757919879944c916809f6bd08db853942c9b5ca02ff) (br 228 (k 6 9 0x9b42d19232858b970e6486a3a92db47c94a60af43849b5cbfc374722e50b26d193297a2164dae56d4d4dd405ff39) (br 156 (br 127 (k 4 7 0x1c23197f1de164dae44db7501) (k 7 15 0x10b50e2e3eae4fb0a64190e2386324c87328461370b2351950d3bab8b95eabc23c21c63d7d5d3759c7dad77f578bc469365acfb47d3c18c8d579c23f05320d5ea79bc295a27d91e6e90b50d7270a7c4d91b1f)) (k 6 13 0x50d351a288c650b3844650b2349b569725e9e45ca225895a0111b18e324d9118587f97ab9345c2469242e5c28588d26d0b386aeb69ff691f2929aa88b642bf5ec7afe47a9e8f9fe3851f3fe36c1))))))))
(br 12 (br 104 (k 5 11 0x4c4dd294a1a6a8ca164dabc9aa537f0fc1c46335906469c29f09b57d3d1f) (k 7 15 0x569370104ca855e4c46d4394a4dbec2bcad2f4ff468bd3fe6a4c686258bd3e94a17aaf23d368cb748593656c7d3ecb5a765e9bede24efea7837c2d193847e4649b57917264fb4fa3e42d1938446474ca2a33b46d0b26dfeb9)) (br 127 (k 4 5 0x1329b22c6e9515cced0b) (k 7 15 0x4dae4459f6859173ed1e123296166f26c5f6f1723e90e49dfd4f0b9478fc4d95a1f5a214c9b2f5b24ef7ec78932f446a32496e8458b6c79372324d534ee62529f2132dd3e4a54e8650b9328465b2f582af10e5e8d25c9371f)))))))
(br 87 (br 108 (k 7 15 0x2b6859f6c13544d94ebd1626a97ab90636e94ec917242c8d609aa888418bd1dd9d8f1f63da7685c5c85d4e72077674dda363d532224dca79c98d17db8d13551111ac10ff609aa2c5725e99339d283da166321717c98d521646b043fc3bb3b1ea9a2f39c08d511ac12e40eecec794f48e2ea9ce6de3d1237dad64d8f648c46cec7b42e2e04f3b1ac7b26c7642cc609ea673) (br 100 (k 6 11 0x8cce4c12628aa4660a84bda3c486862766a16d29672ad8d315858a2ce5118cb449488f468c63ecd19aa3248519a1881bec9960b74286719c891a2f393ee32859aab9) (br 110 (k 6 10 0x1f2991f647ac424cd6ad8f64a5370e69f5ed037db04b51320e2909226b4ec37a6cfb5eae494a326093550d255894ad1) (k 7 15 0x4e44da172306d4dcc41cd3991ab698842a7299a69316a896d345128436da49a92d284894dcc47d937230554c672285ab1522a9d29562d1099808892944dc0da25cad442d72464a8a329ace49d8f67d9cc1f6fa28b228c9431540da2c112356c515c95abd)))) (k 8 14 0x8e926972243fa3e0c64f4ea43932e15ca02c10929f697304acbe5b2a6a2abd08fbed82548c15895a8685490a89286afa166d0fe1ff3985952c15c85ccc54d304949c288aa56ad50734790eafa3e1c28ccc439a24f910b464da5aa9a8da5d035cb242625aa6c8d4650b3686b46c40a6d2e3d886ac4ad8a8b926c26d2e988f68a9bc5c8fe3e21ca92164d9cce12b42a48547d1257e624bae443b04fe2b68aced353061ed1))))))
(br 77
(br 111
(br 103
(br 98 (k 6 10 0x9d50923115348d4744e4692668a4ee364454d4ee6eb1046cd49942e328a93780a1aad0de5091b3f91b47522a9) (br 102 (k 0 0 0x0) (br 86 (k 5 12 0x45465949aa812349120299284a926a85c648a93a48a02b1) (k 6 15 0x5a5214c93a48b4ac8888a74958c93550890a665ad104b91a4edb450e0c50a632b455a248ac4122475553123d624e942dd1a26ea942455ea9))))
(br 95 (k 7 12 0xb5d35314542256a668755092a7b1c2142e1448f61ec89ada2a81374385122d489274afa6a2a6ea349aa369484d69a6d4b6624ec5cc5d296e87340c6345caca6240ca5124d49ad35298a81a4c68927622b114d446f68e9313771e23698a2b2947511818dd4c62e931212eb2b9db46c7a06888b9a629dc052d296abc44afa77218ba3aa5) (br 106 (k 6 12 0x22602a72841e4a55a9064c852912b520d4ed104494ab568aa45aab450850cc54d5a95aaf334405294f96a564ff1be9a57ab645c894ecaf9888e9fca90fe5aa9d4ab9) (br 102 (k 5 9 0x4faa4812844fab4a514e94a22b113240962b91425ca1a26b298aa3a4a5358c93125e22af) (br 92 (k 6 13 0x2c44fb14345328e9c2439634d09fa6ddd5b1024ec912be3a58cc4315628e90e9708525e4286a941031d264949624c9fe48b453edd) (k 7 15 0x15b534abcc49137446892408f28e8b4a92ff4ddc20928d1d49f4895245532a7284969524b8f24693e4c5151fe9726436912489529f628992a480a4a90b15ba4eac4215194f94d234994a62a4b94a6eab425c93949fe4093a20511122509128d4743768a9b9feb162abc11258a4da229a445217fa8a9ba362361a4eb454e529321524ca02909113fd292529bc35a27b2953e13f2929499475bab5))))))
(br 95
(br 106
(br 138 (k 6 11 0x12b10d5e531459234edf653c043ea4a53a73210a14b6922ca724b512d103dd6c7f448b1294f22c672e113158a424e9a329) (br 103 (k 4 9 0x866690a488fea1122b12944e55d4299a9f) (br 82 (k 4 7 0x4045ac851d44488a3a80a425cc5ce1) (k 8 15 0xfe730c68bc0ccd1b26894549d393349d889119683dc44b98e87b808339ed432f9355152d474db5b0b11c5613465270a728e939214d1386420a53551c55226025548dc35432f8f74d10d5889f5c96a6689d94c2b2571b22f4319cbe19c29dfc2b46d43139274e4cd1625a9b46a126a12c4cd2d45c91a6696a8b9b48622e319b3271fc3f9cc85335122d5374ac3b45c9f3dcc4525294c4e11e896dbd5d0f4951fd45399451fc9d9c99a52d175ad4d11722cfe3454badce498a73578084def63998e45e0c9cc5cbdca466a5ae18889ca4ed12869daaf172d6421165c96ae15b63b23))))
(br 136 (br 61 (k 6 11 0x68d6a2994e8d33c0ce3f95ed1496f63b0688de3994ea92149221ac53352229a70b156a9f1452bef657481a58e717) (br 71 (k 4 10 0x449c24091ac5364cd1b27fbe4a5122cf) (k 7 15 0x33c689b26788933ca542863a0c8bd7caf14ec51a8cf2940d51fb8a46509c49240c574309ba8a175ae46ada9a1230ba155b9886385d4a2945757116389121fed12d4a7529f267c6c5391638a2e919f26794c6899e0fe70c8c8918ea533c91429742253e2f9f25296267))) (br 71 (br 146 (k 6 15 0x14290af48117a49ae445df2408ea90a9a484815e9224e52158b14258f6b79fe5a8a124cb92d58ee110248891242af15d2958b74285c25cb344a4f95e92658b6418d622045318c6f508912153ecf) (k 5 8 0x26296a5286a42b509fd9b062c4bd534ddb5a2cfb)) (k 7 12 0x2d4cd16a66c94929275a94f2b0a79589c5ae3c3447d1bd6b3ed2219f695ed57548c55a8c5334ce9f0e14a5a25ad16539f6678d12f4d9274af0717091aa112648d1f3ed7ab99288d2944f94ae12365e9c252ae4a94069a4855d29d0d40c19e9f709b2242bd384815c88d50c9686364689167db1c6297a4493a6c95e508bd5cc967285))))
(br 103
(br 104 (k 8 15 0x93568bb39152435292049ab1d5a53162710af9ca144355a989422658a58c940a1b5abca9298532958ebfb542851915a548e491a6e96ebc3ba2e63e0ed71109d6a90a0391393eaf4c94a355522bd6d568392da46ab4a563825c72ad2158a13ad5264a52a48531cc5117158864450d466f6adc18a948d0c22a9593ead2a4d52656222a8ca5288ab58f1b04e9431107d50a5ad50de995783166ebba1f2b63d6745c9f1dd5a7b) (k 8 15 0x328654c8f7111632921ea909593b2526562578f6d910a549392c4e14b5314550d56a9a2642655a30be5214c4af38486932b192886a6e7b14c5d24a308fa709224cab44cac4a988854a2263a643855a58c9636c503dc5daa1849125d7a5295258836abcc7889434445796250d6b63a646f0a6a1e1cc98fabf8a631e874f13949d45b1af62d893a5c5d5a286c3a9e50e2ead1334d10d8b9331162c044a52d4662e4a4b1364f928ab49b222a8cab4a563ce532132ada684cabc7c8f98cab42453256ac64a26458c9636dd))
(br 99
(br 106 (k 6 12 0x1152622649d1ea5a4553150d42d10da263014354d2f99a21d01534994a48d8aab41e602989b288a9489091a845ecfb265431580af4264a552c7ab5) (br 136 (k 6 12 0x11343274a191a9a98b4447b141fd324193e45c36a2ec5346464951798899495f2ad0ad808890f58a68ad445d5aa5) (br 86 (k 7 13 0x799c90a8aa1c911f26917443a024651524501948877ca048ca529687dca64a285ba8a9014e5291bab9a6832a4a7fce47f335157ca648c9b2376024069a8a9f248923455193e542bd123375a26c840ce515215f28d0991851e4ecce3ecd18d84cce6ae1f2992f6868b9014569a1b25ca327cdd430a6426a5) (br 141 (k 6 13 0x1263e5393fc43c3d1f0ca419f250a7d3243c9f689f613252d5c913ed1eb92ba508fa4c9ba1ba7cc94709424ed75727daf43087a4c8e2b5) (br 76 (br 90 (k 3 5 0x151244e13e521) (k 7 15 0x40491464f927ccd1f20d23eaf4e180a84246af6cbec3764a4952394aca8a8fb43543a6b44809220fe40ce48f55d4350b148e9599c890dac6717a48a3c478875712992a428cd0e465ac86a3e47a2470d0eb62863d4b465a6847855b591d406af232d64e46544d6c2b2b4a532540502a38ab4328e328ab4d369513fd2b1428ece4869f6d111e9cc65ba194ff7cae46e890dfc2f4ad6f53ca1bfd1f5c8f2a5)) (k 6 13 0x3e4d934440881479f224c959268f708409c27ca3d0e204e13e53eb9087534893e48f5c881508c3a7247ae49f285ba47c9f285f62e515184812441950ae12e842ae4a13ece2bd0f93848d3087ab5))))))
(br 87 (br 106 (k 6 12 0x36d2da23d1a3271a280c0c2a498a1a5094c2b5ad4368ac45396aaaaf4cd286ab91e4f4689425ac852d28685c951d23a3591923ad9274aca196a479b662b9) (br 136 (k 6 12 0x274a191a9a9892e48c7158b450112644962b53643aa2e22e5a99a7b4685645c8d2e83dc34b5bfca645d5a224b53651e45d62c5) (br 86 (k 5 9 0x7c86b3ec48a3dbabd2d47ca9ac51f2cd172409291bab928532d1) (k 7 15 0x71484815eae4cd344224ea368aa4a8287256894e54ca5193e59a03d4b4da8cab6d110d48486c95a28927250e528ea32dd3e5725a8244d6dd1647d2334329cfb485015e850dba7daf4b56ca64162bd24519274588c248a32996e95250840dba8b9f6bd5ca025a9b20c6b12047b14258a358a8f)))) (k 7 13 0x2b4972a49910d445322230d1949d569f6cd13e548fb66b54d91a21f2cd4c9c22b5b22d28956c70a873110aa56aae42349f2945245a4ec444b8daad6889894b4b2967b22444512a96aad456daa355c22e59abd152688b94343a89f4397b1b428549b27b384872c6221ec9f2043e5164f962872f44b93ae11027c93b17568cd56c9b97244636f91fe8dc5532c5))))))
(br 125
(br 99
(br 57 (k 5 10 0x233434f91e588cec12772535492925478ce5284fcd4a542daa8b) (br 53 (k 5 8 0x43ab4cd2e4af29a9491a5ea4a2b4b5314638d8ad2f5aa8b) (k 7 15 0xa1314a51dc6710bbf8ce5f8eead23c85a469dc9448d3b9a88f85b544d529486a6c1c6c568ad46d0e4793e21cc55c98230443ab48f57a0c46d5a42a4a4d50b6a91b4192c4f8ad23c9f2c50e3248f21cad5789a8aa62a1686a32ad24685897252331b10e25aa691a16d54594c2869f23c855c8fa6689f21c8f578a510bbfaaead15a8f494bf91e5fb544a6a6c1c6d165b11e6a9822c4bf2d51663)))
(br 95
(br 69 (br 106 (k 6 13 0xa2cd5271151fd2d4951d9a86fc04c93651a24701284d13264e9111a4e96a691926c9f4cd1491b64a9cad24d51798850ce527918b527ca75dd6948e5296891a7238a849f2d63ae1) (br 141 (k 5 10 0xa6d4d7f115afd6d3352c9ca2b2707bada9a869254e62b4722b290a72a49d64921629bf1d) (k 6 15 0x205294348f579297083f488631ece64a50d465012c48f274ad21aa9259151eca7a97292ee93ab723476fe5bd2349c94d7d1ddb89d2b54d33b7c2c5be8c9c26c99b25))) (br 57 (k 7 11 0x91a9aa3a5292b044c52392b542849d2bc9e32a2a8f11f49e624ccb12bc9d94852a3f3353e3a54caf91b7c1da065c89e5094e0a794a3b5f13ea9d1cbe2bea1a7d03d7c6c3f9525e9262554e578765288f354708c662b0494a1a929aa852a53e30545344cd4344fb562e7b) (br 49 (k 5 12 0x6696a4e85c49174712143e97266a3c27a663f94c2c481475c25393a66b7c5496f5393e7b) (br 45 (k 7 13 0x3552912794c0c708ea19515948ec2bebbd4f6ed1a064f4741fd5a4eaa74711f1c25c96a271825f8d8b5244b92991e9f08f608c1534a53355b1715a5e95e0ad6094e579a25eca50d14a53b562e29cee182d51825691d6a9278d91ee13153e7b) (br 41 (k 6 13 0x12947426b3181dfd1717c2b4b194a3ac123a50c55230912b4b53b8fe1d94ba9d1ca592c305c25c8c148d225a83e9f117498935a9523248f354af929c7b853e2a5be45ca92d43b3f95e7b) (k 8 15 0x51c15c812e582495aa2755a3fd0c6c8da99a06918b52183e364fe4955e8f22a63c9f54e8e15a4ec652145652385358e851cee258ae4317c3e4548ca428aca51d1b890b84d93fc6c40e625294f8a8912d47d29c9d11aaf9487f4d5193863a91b7c1fc930cccd568913347d51d235095257854856a19299390c130e1508e13355a52a4c4a48621a434cf1ea719cee1fc932bd230864994e339df460ac931d92943486a53251226690a158662189527b562e16a54c6cc12b470b54649aa2f91b4cd7770862a44a92d44897c26385334993d3e7b))))))
(br 163
(k 0 0 0x0)
(br 87
(br 69 (k 6 15 0x1a22b28bb2542478d14659a5698b391029488ea327d20c8923c90a3286a8441a32a76495a465012028ecdc90a5b534358a14e4cc85195e9394c51d5150d4659adf19b25) (br 73 (k 6 11 0x23211b292955a4f4892b5ba4a4a52c5b2c11323d8b12a5196f88cca559204a560b4468a32cd0816893d22454b44816f8b3a32b7b7d571ed4e479722531922454b7582c9) (br 57 (k 6 12 0x1031fdfc45e424fa33432a619a3a25b5327e1691b7c1fefea19be8523c99a77251425391e628c5235030c529c8dafced0b2bec7acf3348d276fa4a7b) (br 53 (k 6 11 0x205829f33448dbe4291ec9294648764a51d1fcc54653549e0634468d2d0313b4a47f50ece93ccd3e3162e7b) (br 45 (k 5 10 0x5c93ea1b05251354f83627d0edf23c94a1a4083e2b85323c9ed18c123e2e18ac1494992b53e7b) (br 41 (k 5 9 0x21a25c9123652df25264972c123cad0ad2648ecdcca45cd12b6523261a3243b40d1e7b) (br 33 (k 5 7 0x1374352945c0dada4a53781a2ea70dd40f1e8ba3c4097240dbe14a40b051e2355a21e4a83) (k 7 15 0x22e3f1b24a582929034dda32ce4f55d0b49dbe5f06e95a4fc7a068f0814c4a7649428084093ac9295a25c8a5669293251d2c4a5204b96083254e6eb04b1364b93351e304cd9288d2955a8308e37c8f1ff5e55c4e4b8a6b14a52f4cd252c123c4490625d8a27da25091edf494f63b))))))))
(br 167
(k 0 0 0x0)
(br 83
(br 73
(k 6 13 0x14510239838ca51d3e94a54ca5aa699a872914b8ea3256a3dc242c776ab04195aab9152305152448b449153293350cee27ab6a3ac12e632c9047a32c12e63a23c7b50e2e85b34b78ded9)
(br 69
(k 5 9 0x11b2948a83d13ca95ab54df334478b12a5be9c84555265224776ab246faae92a36a68df46d2ec5)
(br 57 (k 6 10 0x54d372be47d0c8e99a9ac6c60a6a6499adf232c508cb84d96082e94a40912c16a99a11ec12a5922073d4658a7b) (br 53 (k 5 11 0x474d54094ac1364cd11960b24c51034653d18c776f8de19a8cb7c8fb785ab54c93063e1fd3e7b) (br 49 (k 6 11 0x44ae49735e2d92e1037725dbeaf9623f93ec1232c509f6096a46592628b5364bd31447b04fa11ee11fcbe152c92f4c54385f1fd9a7b) (br 45 (k 5 8 0x50d1b2062590edf47c8f1be9a90e6498a9f0d9265aa0bae12958223c9d6498a23d9a7b) (br 37 (k 6 12 0x852943853e52b04b1182d911acd18247b244bb1425dbe2f852b04bd324c51be378feb7b36ce14b4cceedf0bc7f1bc8fc787f25e2e324c11fd3e7b) (br 33 (k 6 9 0x37c8f22f531125294337d57a98cd3b0fa5299a14adf23c7f8190e32466b7c6f3b8d511e3fb04cd3162e7b) (br 25 (k 5 12 0xcd08f47c9e1b93e3b8fec118b15294890f2428be23860a7d0321ccd1ba2e31503334fe7b) (k 6 15 0xb3856cfb0e9baaf0305e3f27c40cbe1308708e064731e3053e1dc26192773150e6687d3348717e063719a0fd3e819fc3ba069711726b5342d3b2783b8f6df09e3ba7c6e09d352949f1bcfe1ed2e83))))))))))
(br 73 (k 4 8 0x5894a5495a41b444a4a548d5a50b04c9) (k 6 15 0x4850d689ba4792a64ad4c12f454982c51822b2379aa64ca4a2a6f1d0df235ca0c528b9419ccb109095270a32c535494952dd2b57a2b5622b51e8b))))))))
(br 73
(br 95
(br 149
(k 8 15 0x4347d21a534e1abab44a525534ff4355a7b12322515364cf3364a2b6728f22e5a8cf3ea721434f9294d4974e2428eb85a728f831d447b3c47aab4db59172d4929f436a3a57daefe49d7b4cd4b5dd4715a5794e8107d51d5a5794f2928eff3d86320440b8431ae4c723416e2e7096a3ea3c23d5a529625392c94a8a409eeaec105ab851e5ae8ebf84cdc23852933e6b7751cf651e4e14b214cd454a5ce8a5c38cd2152a2d582e1abb544d45895a50b845693a63d7f67a5319a3890ad252a2a50a627ca3ae125319ab886d1c92be64f1b)
(br 141
(br 103 (k 6 10 0x2748887d4353e4e942d105b0ae96819114364eb524e3554b4d4f9286a5ae7294753e2d49f52f1f2514709f1e57cb1b16c1d0d394faf733) (br 112 (k 7 13 0xc123cdf19a455924796a49499a256b574b560a7cb92424aa8e5c889256228c9f2a513ebdaa627d7b54c8b3569a49519c78a1c953338ac66fab49888f4c64a7ca2ab1056c4525474ff9894a4d5474762a31df2a1) (br 148 (br 140 (k 4 7 0x3048f1c46eab4b915fa9a66aba9c9d) (k 7 15 0xf9115374fa2447d1d4b2495218f89f1f30354cc70ac7ba189d29f2e2c7120563dd0d33bda342a681a354e5ca8e4e91c7f8ca3e522538f68a8ad274b138873334564cca72b49d2d47229c8f3515a5c9fc8a9f327)) (br 58 (k 6 11 0xd1304f90fe8c9f2a514ab914ab50f946a32a7274475821a9be47861274e2d7b4e1c4dfaf8770ed7b27cf6a1) (k 7 15 0x32498a428acd44566b5954c3d8d998983112428aa4aa1bfc4c6bf1d3e424aaad2d439aaa6495fe7ce9c465154750d2f8ff459354764a669f395131306228aa4a7f9f28ee0c22d7d335253e51abd88a9f35362d6b5ed634cd4b02da9dbd479a911435253fcf90e36f51e864452d455253e64f4d)))))
(br 69
(br 111 (k 5 7 0x284b1274af2d67f1015693a1cd624b24ea89c22bca7bdad613ebfb7) (br 106 (br 181 (k 4 6 0x10d0a170b063ac8c285c289) (k 6 15 0x11548cb8af6e102395f7fa5b4691b061d68e1c34baba660ea29c6f27dc34b68d834cf7649d33bd9ec38527a5a66a38e15ed5fab8acb796f2bf530c6939c34bbf83dd2d6f48d835cd53d3b5653)) (k 6 15 0x1230acf9abc440b1ab9c44348cf95ae225304fd2d276cda360d2355c4d4e1a5a2e8fb46c1a67bb19250a677b29a86dae227b044c46d6284a6444f73921a4e99a3fdc2a69baad)))
(br 61 (br 189 (br 79 (k 4 7 0x47c8f0aa7f91e4308f2a8b61f46471) (k 6 15 0x3aa945aab4af0a5384cd478af2b4a72850219aaf08f2bc455348da5a4e66ab4a794a1b1715e1be42a046fca50d8b89c2d4863699a2b4d92052277)) (br 59 (k 5 7 0x14b2aad46d296df08627b3427cb5a5ac6999be91) (br 139 (k 6 13 0x11f332d6abadaafa8693ac74b6ec1b240b051137cadb594bddd142c6e11c55a5395e4fca4a5c3449ccd52c571968a294a13351e19b193e55a6f850d61af99eaac44df94a1b8b) (br 29 (k 3 4 0xe115493ad471) (k 7 15 0x1330ad284a54688e24aad285c34b1f2648d3e5d6b05b32696999ffb31294cc7327d7c13ebf9b06893e960f8c139e2dc2494b593a323047938a7c1aa94b86960d52d97f94b85191c4286e16aa528690d3e27))))) (k 8 15 0x13b4962d7515dab430f929686c12b431e928e8c75a8ae8f0da5a99a3847114e5887d223c93adf0d537cb51e46e6394c27ce270a4e29a7cc44c122286b54ad131af94e864450d3e47c9ba53b586e9944f3fd1522acf47838a7d7f02e52443478a6e109f54cff7097eae22e7149c8bb842594e635fdbe5b0b92947d5a8da668f24e8e613a8f14d5763847b6e2384e2798e8bd0c8b8c73515727af61398e8bb852733cb62b15e4544f33c4b4791f4344b09611a3ed621a391944f12dbe0be25b86ae3b)))))
(br 103
(br 110 (k 5 9 0x8b932f92841ee366f9322455ab51bec931c1ec6b11e962b656af) (k 8 15 0x8dc45291828698e958f65488f1dc6fa86469ac489ed2b0d645cf6418a695881b5abc3db055b010e1244c1324afa1abe2b4c92bc5792349ef649cb651e062bc9f399aed61ec4456a8a932528445c2b54555a579ac5fcdf358773da2a3b0d63d91c19257ca49d514f61532951553275be5fa594b1826390615e70d9d4729dfcb3a8e7b2062a4872bca76b958508c19823dc44fa48522b511160a9448aa4889114356aad09519d6ac90ee4faee5ab1e36d1))
(br 99
(br 92 (k 6 12 0x386563869627c8eabe16c104e6af252d53385977a5b06142c195a3c14ae14e471273199597f23c7785a642648516ac1708d11f248a64e21c35d4e4853faf62ff4754ca193e4eca6331b) (k 7 15 0x22c8f82391aff1bd4f1fc835893e4e8464d6c12654a4d51950c1af529c4894c62210b18f5e3d14519608c16a9ac83579254451b19c775ab4422d322568bcd50b235593244d463464d6af2649f6094a3049946d6add))
(br 87 (br 92 (k 6 11 0x23d435ece2355af23e4e326326b13930555b591e23d6b45d254e63214c8f3f93923cd554a4f2b09ea9a5699b2525319475829192f0b) (br 128 (k 5 12 0x12b588f6d107f8f74b1ad6b4adba5adbe53895ca45729653a56ff689aac1) (br 110 (k 5 10 0x1a298952589f2cd364b515252d6b6fb24479fe1cd1d45696b5a56c1) (k 7 15 0x29e239aca7a19159a8df11d4393952324c122aa9247191fcf62224c95a2d5aa5310d354a617246a5b7c8c8fe7b29c6f8563d88e53ded161c48b0c9304e26b49c3b11ca91fc2a5aa53b586b2863d89f1ecd77f21aa18a1ebcd74f0d6a191c6bcd63da8686a9c3eb16868f65f8583594e92a64ad152d5304569826a94c8ceec55d4785a6a54a323f9ec465171ecd629dae56d1)))) (br 83 (br 128 (k 5 9 0x4c4a5116958a55ab44d90f62a5fe39ad6958ff688631c5aac11aab9) (k 7 15 0x364868ca37d1555c1b5beaba2c3994b1b42d2b58888d0d2b10294c2c7122294aa494a3640c6582234a911260a44872624bb84a55a854b7d1b3547b26592d10e18e9f214325e53252ae14d1f1d1ae961394858281a323e552a8881b8551cfa3c47ad70f3fe5614d1449f4f27cff14b1cc6a96cad609928f16aa529e7fa5e161a2a946636b9)) (k 6 11 0xb12d454854b054a3e8d61dc3a9f4a10fa6b5a88d92a2d9173128562d115f689064799b0d0b16896a6a929534a12961aad07d688d63d91701))))))
(br 129 (br 61 (k 7 12 0x20cb50b56885eb7d256e95a4345f4dd8a478d5182d12863fe663e66e9da56c51aa6e982c941abc4ad8a315a2808669c2c53253e0c13e9353fd111bd9a57b147f8de57b44629b268c0506a70b7ab50d628ad4ecdd4f9922f6b7d0cb3b362fccd3b4ad5ecf) (br 69 (k 8 14 0xb13548ca52bd106c924a162d93351e2d4b1224f923e222c4813149f17a6c9f4cd5685e912a917aa12b44a51148ac5be16264a5280cd54d29a94c9c8d455aabf25c8885fc55aa34488a6468ab48514ad5bf8d10acad21464a64d5b587fc94cd222c53551e37451224a51016ea6252d144451a8c888b148d4648cadfb1c69b48896294a02568815f9aa6897a916fabcb589993f6b8892bab86c99aad55e4a15abf3fe365acd955d1b428a2a729ea6a94d4c80ced3717e8098b2b20c6497a9f6f85897a3e53ec53351ea7) (k 8 15 0x1ff4319cdf27ccf21ca70df09c9f5f90e4b94e67d4c632b6c9aae162635f91e6792e66c7f0ed5e5cd57d98c12fc3b11ecf25c672b0df55c929a26fcad7e4392e4f92c23c31b7c1b5392e5787f8fea7d4c45e864790eaf25c54d4e9f33cdfad8cf259ac29e4fade60a9c929f2bf15a6a982afa18569826aafc8705b5fa7eae0762dafc8733cec22294a76d11434ad735bf362e49f9dc94afade19aa6df5f92e4dd2b2de5f9fe6fd4c87135bb97ec3aafcb1575f95361dff3b1be7f98d4f1b))) (br 110 (k 4 5 0x484d14642b4b592b1c97) (br 104 (br 99 (k 6 10 0xa6dfc48dff6f27c4a5198a87d91ab44fb145682ea515ab503f2942bbf88e026118c7570d52b47f376bc52afe2b2fad6af) (k 7 15 0x1ac22a289123f0acdfbf8a5a78a52c488b24c522a528ac22592629ec316a618efe93b4e14b4f39b7cbe1296f97c7621a92a64d55ac4894a4aa32df23888a14d52b452a9a62b7d06af1dc1be6aa2252d9ca1435623d8a51eca94459213ca95a8b5569534dd8aa7)) (k 6 12 0x2c4b53644657a8895258890b24a92c5191131121b252b55e05f3987d3851e97121a9a4a86a6e56c554e264b12d4af534ad4458ec5))))))))))
  · exact (br 138
(br 104
(br 147 (k 7 13 0xb720c8db0c4b5aa8d94d4b65237c91b54adc6f3e911296fad64c5298d88da5256a44a5a682b522931cd236a898c6c4b52329354b628298a531b3549b9aa52a534d2836b36e346f95a6598647c58a6a64d263646f1629a60d06de29293283236a9350a53f8b741b095530c56a5a4ea448d9f5bd6565230537246d580dec4a5964a5736f96f21) (br 102 (k 6 12 0x9ba5705205350c75b9beb126b1b135a4d84a526a9b92332d35b192d9dd0450535536c64dc9bd8eae4d4a52af63c0935a789d2067632c52a6b6d53d8f391be8da7331) (br 152 (k 6 10 0x4ec9494ac132c5b9223e90e2fd374db54578c62fc9f2b4af2cd36355614a56edf312af97130e6a57d368ba531b1479d89b6a99339) (br 157 (br 82 (k 4 7 0xa915a4aeda80aab392bf4113b21) (k 6 15 0x4dc4fb54638df3054d579044192c418df4d97c9cad65518e40a526a9a4b6857b14bf6fa9a609aa732ae6a9f42a6af4a6726f9aa8717e5496e31c812752957a44cb0c75b982659539ca52c3)) (br 79 (k 0 0 0x0) (k 6 15 0x60cdc94a0a9acad031039c983170814d48d96f053e8c146d222369b236a92dd4a1293edf5ad634ad2534d5746096f4fca8c12dd1bc588d95a2fcd42fa6cc5544b7c090348d1bbb91748c9cc6edac3))))))
(br 128
(k 7 15 0x1172725194e6093957d7e5e8b76595226e55b14b709f5b8fed518b5255f4e5256a95662afd362fcc118b3757cec6097e225496a9964dd756f9534dcb6a7ad52be725064b3118a56a4a5189d5856e608ad254b36389d51c53d6f4ececab65b0c17eab1268f658c13149d4ddbe2b2c537e4a5045271abddcca0e0ca4af76348dab27)
(br 100
(br 98 (k 5 7 0x910918ea731b54c29cb36589d53d6e2c636c3137275beaf) (br 110 (k 6 12 0x11b37c6fa369149c8d9be6d97663b3423463aaf510feb4aa67245d1e48c7f51a6a23d6e93847d45976255f4d4b749dbeaf) (k 8 15 0xc1217390cd29ea22ba6ad451a3566a93a165450b49d9630d2759d241672730ccda4d54958a39e96d4753d152cd2bd7e28cc74e4ee418a7478a74f4cd19b512346a90b3549d124f4872259659cc42967a294cd11d1a58646d4a66cf68253d3b49c46d4ecda488eace95c6e5232c94abe93c6cdf98a54335be295aace921aba3655eb2a88cd2967221c63976cd4ec4899a36a432713a4f672afa48af24454a16cdc2852b548155d1b13b4d59a57a4f4911d576935119a9e94b39bc8cd043c8d3b47d3566a3a93d249ec86da14ac72ae4893e63946d52dc43b2c66aba9eb7c354df66a7a4dea25496f390cd4f66a5496e93c6e62a1)))
(br 144 (br 88 (k 5 9 0x1426ea4b3b16e3756d534bd60c9c62b0ca51bb31) (br 76 (k 4 7 0x5095e48986c113d50a949d) (br 96 (k 6 15 0x2ad614dd2913758692aca5226f495848928329564fb1d23b3111d9cacaa697abca82aca9211a9396edd284d22c89cb749594abc989424aa945b94ec3) (k 4 8 0x32c8f2dcc7196dd0a5659bebd31525)))) (br 148 (k 6 12 0x2fcdb31cc32b49510b9dc9426cc35691b3117add07f42cb75793125457b763a2dd862b5313757b93b041bb1d4ed2730c916092a5693b92a6460ad24893118761658ad6aa72a9) (br 152 (k 7 15 0x45cd55046d98e469494e59a710c7348f221c9b33672ad14946d3966b749503f94663d7e724ed1b57eb223a6aa36921e5391a56e1654930c0fe599cb62a4b36a293b0419ac182ab28e9aa5295f4da4e9aa24448792255a4a9ba2a29396f5923a6ad248960a4424c63a96becb8af5b8cda88895264e15acd2fc66aba51b5562a11aa2ad3726e47d5d1b0b6b346930ca5ab924d52dac49978d28d82a9) (k 7 13 0xc51b66a98f3d48d3b2469286e2c4b648d6326f3b3fb343ca924ca3a91123496924c952af0fa4aaaaa530c6694a61824a9b49625790e4691236e98a9935a79488932fc5fa44a530ef727057dba24d96a32bc91b1c9ba068ba8e91d5e3a12357b1c57d5c57aaf6f54cd59d8ad528cb31d8619c48ec661a7626eaf4ecc326e6ad8ca9a6e73cf9fc6a8d5ab96d9b39)))))))
(br 142
(br 100
(br 129
(k 7 13 0x59983610a5ad9bea79662ccb9b09bb41053d6cb3306c2b68b0a375b629bb3925e5196e6f8dd29d2b2fe36375234e4a346cdf2dd7248d4d4e8a3284872e5ab49173291426e9392dd72374b9b7a9a26b79594898d85354e59b84978656fd465331)
(br 126
(br 98 (k 5 10 0x1370ee5fd6c32c9f41a6689122245414843b15d5d9b89929c9f5cacc4dd4d6464323) (br 92 (k 6 13 0x2db21544c88a23887fb0aa2546f2524694be9a1a6ee890e144d6c499375cd2b4bc7e14939c4951ae986b31674aea2aca4323242a5) (br 97 (k 0 0 0x0) (br 182 (k 3 6 0x3046d2cca527523) (br 62 (k 5 10 0x56ca52cd413852111b31eca17e4dc693a1827324ccfabab3a526391e45acd1349) (k 7 15 0xa52149d10649ad229cd532c369aaa11e49d1ad242854da4de4410855948127672908af166508d4224da5e876938516660890982a12a2b38c750ace924d050936921c349c29649990614d2f56c63a8573575662baa732cb3a6a466517e65966385515254271))))))
(br 133 (br 106 (k 3 5 0xa132cb918291d2529) (br 111 (k 4 9 0x13b4a69295a7add1ba4ab04a52df23) (k 7 15 0x4ec132b323ca548d422851228489a495b28d4e5856d485175254f5c98a5bce49eada166af93f3d292a1b0830aca90a52449f4cd6e863ada45e7aa1292a79cb043792722e4b478932ccbe3494f5fd754e4e65c88f1bd4acb))) (br 89 (k 0 0 0x0) (br 141 (k 8 13 0x13d14a44a9c385127118544b2c70de4608b757e82708e11c293b274994a42950bf226b62fe462458252a8452912224b7658938bf5b0a93e99ac129543612929ba5693851b8527448e159d379194ab914e5b97e6184faecbf17ec3449414845f93e9ad253791b1448946265426097356d3d4ae821129ea2ea11c4c15067214ec52de4294b749ea2e0ff79113b54a5651c4b2aa6be2cb5f5b95f9a8a32d4a927a44a85c331) (br 98 (k 0 0 0x0) (br 110 (k 3 4 0x24f835cd63) (k 6 15 0x29432982428a74797e65b1636b516a98e94cc431e636d25263a42950cb9880ff319cd457b4494a939c2b9129609166da5e659aa38444a9a872954632c65afd873d))))))))
(br 112
(br 98
(k 7 15 0x30a91cbd4d2142e6b6a6a4642ce448d394e97240b7c4089f55b04978b72ec9f1445f2feb6bb89c92e2fadd47a685dd6d4d133694851213e97aacbb20641a6695adcbf608b726c2dcbb50936bf91c6c13e57ae4812ad822be4a20d3348dbf0b25e9c98317)
(br 102 (k 5 9 0x8d9865254e9891b5fa24a0a62a4a544e53644a168bc9456d235f9564b92557976a1) (br 96 (br 92 (br 68 (k 5 12 0x949f46d2549294b47c3e8bb61b48f449a461266ad8485aeae2a696194a4a909e4aea4305) (br 95 (k 4 9 0x9f0fa49d2b8d90a829218ba4c42aecab) (br 149 (k 5 7 0x1023e8815aa4c16d26852a24947a14a0a5aa642bd2615e8fa4d6695) (k 7 15 0x1d4b521451e62b39299294155e9203a16ada929d44d1746f9f485b09256456d59c94d2537d4961495314df2e52424caf23c993a8fa42d870a5322e10a352827d12642936c22d541a490324eda16e7d11e751c485059475ac99a4cb70e929524834f)))) (k 7 14 0x4a4a7081cf54e7d0a73ed2438929538a7a48b24cc949e85eb22294147948529151c7cc54e48c5ea9c538f48da488d1e49992a2424ca36aa8a9b9024792949549112a32a57e9524a4954794afa3988f1cec29ba8a2253149556b3)) (br 97 (k 7 13 0x2fcb32369b956954f4262bf254858da244a965186b663c3b40d17988994951259c3b18d7ba696740e464bc8940ca959ae425cb348d7244a7a9d23e5f93148c4da9e5fa8c995c92559ad426e3624659ae5fabd) (k 8 15 0x236bd26651a46b94144c5235c8974a4448be24d2eb95384bab651e9a98889be926b9285562b65192ea6a9c5c91e539429aaad235e895585254c4b0a4a9e9461a4794e5694ba4627d2b98a8428d03369034b92b91ae410649bf4a33da9d6e0614bae45cc8d3d1174ad7254cc49b89b24c972ac9f28d7213749585254f5325e93a8907328d124b8bea75d8a156c5ca7a92d344492b1464fc5d72215424a56b31262126a128c9b8dc8d7ed5)))))
(br 144
(br 92 (k 7 15 0xfd45c36cc752aee4b93359de49da5e8bb749daae315053765e91a3749139b993b4d97e42d2f4ed17414c7a7db49191742d33a7d9c9daae97a364a5494b49cc2c61ced2f4ce9f612fe5797e47932534bbab93348dbe97840b14c77e9418dcac939361be9b246c58d8c1294b348dfb37159af8a4aaf1b5b8959029db1a20512c737dfa45ea331) (br 76 (k 5 7 0x224a72548d8be2ace6c51fa615962bca532d8262a849d) (br 72 (k 5 8 0x9392444dd471214fd0c5448c5b49615153731d1ba4a52c1) (br 96 (k 7 15 0x4798e40c2c63bf457ec6bbc6c2ad3731d124f5314de7231e9222e95a92dd254bf4f652af1661ba4aa7b2951537204c531d5e5f19631ccb508894a53d6e9a4315fa6e96d4c60a8b8751e4512848111294a34bd3e9cc6598ec31424aab2a5) (k 5 8 0xa38d9fac72fc4bd7adb07d6e8b35e8692fc894f54acb2464d95ec5)))))
(br 96
(br 148
(br 110 (k 6 13 0x1525f49d3b53c4993ca729f4123685aa254cac2dd278da167d0894ad72692a254a4e1bf0b3e9cc9ea62b0a5e95a2eaf) (br 92 (k 7 15 0x2faa0d24657425aafaa09415f4b5b0aee0c6d27d03cd24db3a8a0d85c13e8b0d05a54176a4d282952d2bea0aa4e742172b3a97d504fa1e50a1743e9b495144752bb415f693850fe4156e354c331dfaa8cc4a893b4ae164acbf5b9fb25) (k 6 15 0x790fab505f966a08f2fd234a92dcfb3105b9523c9f663610b32fcfa57a633d1966195e40d661f4af5fc94399865397e22f314f596710cb36cd5a488928349c28db356622be7a95)))
(br 152 (k 7 14 0x2de6aa6e95855d5cb0ccca3818919d5952ae362738f6ec9cab3638b86e9aaa32369b9ff4a55d4b45d1b57481a373322e7fcbaa4a3846d649351d1229547b2a7b5f0932ce56b88cd37cd599a724ae362e4cd30cdb81adc1c4b728572206c20d2712d4a1564acaa48d8b91782d444ae9252d1b2bb33293b5448cb31f1a0d349566a2fd) (br 164 (k 7 12 0x1573f49bb2cc331c4ad3b495fa85e3442d1b3f71a25236939fba112742cfd2f74261236afa4e85cf47e88348e36c518957ec6514e6669869383a98b6153c890a3c7966639f42ad129eabe1628d5730e0739) (br 168 (k 5 8 0x5356d28a6a8ee356565fc94b7986639ab3d18e2fb6137572585336698739) (br 172 (k 7 14 0x7d4942bcc3929615c9ba46b12549331b64e890a53354230e4a3e8b76ecf4b69176e9736527ac2a9ec7aba8d95781a2ec512bb09ba2571b3f4b1ae717629851f4c2b14628ef25308dd24a8da84c6d867b41) (br 176 (br 156 (k 6 11 0xd0aca9eadca931444a4a0e792308890e525d0aca1e5412858a9ec2c0eaa13776a9e8b91f58b6d1865ce8a81a6727) (br 92 (k 6 15 0x18f2b03a3f8a2a672729ada54a17a153c1d4a5dc8943a94a2e8e44d24aa796d42e578d29e8bb145b952938b72a76abf) (k 5 7 0x3347d6eaa4c524a308b242c52add271854246c9145d8a99))) (k 8 14 0x2ccf56d1f525322dc99a1567dd4b1462a8434b575d67acc8bacf4c538aa4664c592ace296a6db4c5496563156da786598e2dca9c6db57eb929e28b4f6ea6e8f92757c39134bf1dcc510b646ba93abec0a264a206c5596da53461c155f45d039ece435250cf4c55494f2dabf5c844c94296cd509133d16eb6b74a298e8ba06c59cdc43553754a165b91b40d8a5c8b76e93d684b73164a534c5b69a142c85c95c90ee5fa9ec5374629ba4d216548b9b6a4a62e145ba1646d526291b508d538cf68369)))))))
(br 148 (br 76 (k 5 8 0x1963f926dd3542a3695c51224ccb30d2e32cdf598a8b1dbab9) (br 72 (k 6 11 0x65cc4d517e6aa5481a4ab8b22c2af24943aa4a895469a46cb757d5111b544b56a99661bf66240d0531d6645c24d6e6594ed52f440daadf30d2eb9) (br 68 (k 6 12 0xb0da4b36146acc432cc3989674937428f691baa94e44b525a69ba61b0833a97a074b51ec3693750253492b836967591524dda894757d5113b6a99663bf662b9) (br 64 (k 5 9 0x1f55165cc45a5256588db1cc336c9717ecb98ae42a57a63996dd) (k 6 15 0x3f6668da2e7d659ab311315e53d659aa951965eb74216cb30cc75986f0e2932acb70b5536c2bca4ac2ad2d537ca8af4c34b838a82a8af4512edba51c81add5f0b74edaa599966198efd54662b9))))) (br 160 (k 6 10 0x9dacf232cc576e64cec35b09b85a0a298ddb0cdd1f22e2ce1681d3c47d4aa8a46bf342bcb1a4cd5740caba9a55c6d6e20b8d68579b691751c99de6bf31) (br 164 (k 6 11 0x7941459a465fa8413cbf5094ecce44414a159912b49bb615442a6364e51b5babea884ed12a8b54b332cc331dfa334bb30e0731) (k 8 15 0x414dd0f296db4a2c942ccca1956d47d365b69e5fa84286f26eb3253adb9111fb8b221d4c52864a810dd2a5a13a98a4e8b325cb89524ca9493b74c21ba612896956ce218b690a7b4a5c7e94ea540d849da3e97a56818d54e62e8d92b29697dc50329a9cc6d6e52d4712f82e3440d6e54e84a397e46e577920a28d96da23e97dc4614b75969aa5c6ca7c5ebe51d4d25627ca52cd8e6f986659844da56bab12bced4639864d0c737c9b8d1965753b63daa276812958e4ecc795a25fb3112591a9a81a168b8cd2ecc318f146db6a99717102c890a50855b54c795bf66351))))))))
(br 130
(br 133
(br 148 (br 87 (k 3 5 0x17253b0497272b3) (k 6 15 0x31cb79374af3e5b88f28cb74d90e52d39a78fd587161fa90b77024cd2d4feee3749fd3ec6304dd4fe76b9060d0d395cd1419737b092a689baaaa7b27)) (br 144 (k 6 9 0x139a18c14e6565856f4e69eb91be32cd1a7a5632cb7a4cec659b237583452c2366aa688d934657271a2e1) (br 139 (k 5 8 0x28268caca0a4f3d0b929aad95aaa9ece468ab69ecb535) (br 150 (k 4 5 0xad4f4931c21aab96c9a32b) (k 6 15 0x5242e5825ba87410cd3f54d5c8d93e93b56512334db354c756aaaa4ce4305c2a0cf4d11c2a89455542eaaed8545609fb2b19737a08e19e8fd51430572d99cc9c9c9455254f29f3995ccd35)))))
(br 141
(br 112 (k 7 15 0xad1465f986d10a327abf30c90ac5a213241d64694e55b4d2e4bbab25a4d93466a2fe7a1873d5a69290a24344ad22c9b2e4935b946559760da3a8fa46b44894f49526d86344ad2859a971522e4a95b9be5d8a2a85414e59a6ca945343d5b4fd5c92a2b33d4e55ac1) (br 102 (k 5 8 0x54ae4a10b92a44d172549d49998eb1a0b443054da298f39) (k 7 15 0x304d13642dcab2edbabbab6a68ad3f5822dd2f4b8a556c9cd3456b0497acae4a0a6a9ca529e8c12fd5b15b4da295b5173e4a5492b745cab16242a525cc1c0aee344b92b53d526da5249bdbc6889ea495b5f29a52afeb2c3061962d14c952ac891374c15c8344b9a0a7ac327cbf6c861b6672172c13765327)))
(br 163
(k 0 0 0x0)
(br 139
(br 101 (k 6 11 0x26aa19432a5394b6624d4fda285f93b4313aa1dce4ea50d128ce6549564eb0c9ca6217b212d64e28cb5549394b5457eae4a09a254972cd) (br 81 (k 6 12 0x186a0b84a7ce4a6d146898f3505295ed9384d1a18d131d45a795122eab211865cc7c5c9a28f8d14e67b2d1a22e586558c16d939305356388136dab31) (br 86 (k 6 10 0xd524e545279cb04992a4608c73353b98ae45c97a6197e4d58e6ac049ca8a478935c9862759a2ec9f2fdaae11726193e30c833558ed1) (br 126 (k 5 12 0x4e496abaaca9a9ca42b9159535215cdb4951726dd5460cf45ca425d9b62e582dd) (k 7 15 0xcd2f4ab19a2eccd9c8c368a64419866d85d8955fd0cc317e5d9865f6be549c35339895344dd4086691a6e952af3849f126bf36d1e504689b74d15e54a4e5d9b6dd14e5db35721036e9425fc9c6ea34a95591f235515ed8ec12c65390681903c795617250ce53d4b6fa1774340ed6136b929db6d5)))))
(br 147
(k 8 13 0xd53341bab92a682c11aa58589354659aab92a682d113254d444dd6f516f22c695d3495b1f6557d3f5c8d53f55331145b0937515be609ab012d67e9aad91fa6589358daa3069b21dbf2914d6097a305b66193114d60ae5c202949ab9a697ac1265b211e4a94320d1210244a7c8f285722e522c10b92cd82d96e8df2346d2526fa5e60b746ee3430e8a3744d5cd35a22f452a849914ad130468b0c2cdfa2e8fa2953a5eae59721)
(br 148
(br 143 (k 6 15 0xad1aa56bf43f6629b12d0fea9d153b4c65e515214b54b585375253f5dd632933b28a9dcc5fab91fa2de5ec3) (k 6 14 0x3f40d2beb049d364b16e92a68a5eaf25e9fd14374c11c686374c12cd6e4d85f582dd7eae4609669fa727ea5ec3))
(br 149 (k 7 14 0x2766683fae662a4add35384d91724cad2b0a02505c246ad654b045f4db2de9a5ecb7b093f58ed6d529e276b74d68aaecbc276a9cc5aa6e98ea49b2fd1322bcdb2fcbba18c12ecbf9c84c69a46b04d170936304bf0975cafaa2b4442a72c72ece15b841a7698b1cdb385fb21) (br 143 (br 102 (k 5 8 0x16916f3331c569be97b4498ae42a4b7a086da24b92a4b798b04448fa4c55a68942e1) (br 112 (k 7 15 0x149224812a42e54e26cad29d76177492e57e126971b5315bb542fd2a44931515615056d5c94556b041668f1cd3725c9b205be4f8b937d6e2fcb76a8a7972b397b445c9825fb64274b97e8fd4c837dad35979822e490a756ec3) (k 7 13 0x31d6360d7320c44ad258982689526c84da6479364a9a0a946c92f3f4e6515639b8d92c53a304ad3f58ec30a78dd9dbf54527699adc9b908b726ca98084dc065a1a25f94ba7adca926e82b91aa304b14048926c871fac3bc844936fdb492f30cfda48d55484b90ab726ca92ea5889a53553bcb1a2953b44bf57331))) (br 153 (k 6 11 0xfd4dca7d0d2f1fa5b9512dc6dbf5439885b9fb3152676172c170e4ca1a5fb71faa7a7650cfd989c339131a9a6ebea76345c2df) (br 151 (k 6 9 0x3446897a5dabc9fa9e7eae4a79a2c30b9685ba5869a9fd142e596618b968cc4609496c9454dda2e1) (br 159 (k 5 7 0x5bd51172c14e470bf4df0e1608dd525fa2f5bf3b) (k 7 15 0x16f17e1c3595455754ede6f8dfbb96dafcc5672727e9966fd245597210ac14e58e64ccde0ec237c9ab2ea74f2c25d9c2264b1304bb0e65db84bd04cabca56097adb7e8c3524b96593b514e12a7316f8fd386733730aa292d989454c5ba64d3925c2decea9abe36d3f6f3269cafc6d8ee2bcbfa9d3c659c24db7e7743))))))))))))
(br 128
(br 129
(k 7 15 0x14d515431c33d0bba1a5e4291e6acd470ca45f9833113b11eb7a69821869f976629b2e15b45f93e94a7f3b4c67226ee12e45ccc65e2fcdb1329da52b912f5dd3b5bb85ab2315aad932609773055b2faa8916bb6aa865fcbb2666cce498a926acbe47270b96c8ab514b93058a1765fc9daa3153b2bcc34c64725)
(br 163
(k 0 0 0x0)
(br 139
(br 81
(br 84 (k 3 5 0x131182a1d8c68a1c71) (br 66 (k 5 12 0x4d8feb913657cec2e5aab7a533109ca76988b6d5585291c57e579a2e1) (br 93 (k 4 7 0x9b2949797e4fb84c132cc3) (br 75 (k 5 12 0x29c30dfa318e2469371f1966d9bc6d9fcab1c24da3c9f) (k 8 15 0xa1a77231c33f163310bf9dace3a916a518e7b070c8d4d4fd31298cb34a5e535434c68a55864385355293b5ad93a68e198a86675b361e460711ac129a3557d4a6462fcc732d1231cc360d433d982294b9d34a1a77231c33f28b31306724c53f51457a76a1a7e97ce76e2fc509ecc11434ee469fa6217f3b59c709d48b528d131cf660ce74a2e4e112931d8650d4f5ca6270ce7262954d4fc6a98f234c4c1129918e1448f660d7702186fd234a526ce1b78f45dd3f61c4d9c261dbe76b3a5e5cd934d69e53ce1516d653c70cfd31306c62632158d454fc98ce55da19312de6aced434fe4673)))))
(br 73 (k 6 12 0xaf1c2c31b2bf2ec29d4a4cb04618ad534a5235824d93e5fb4425298956a2abd825db742bcc360b6c515299885f2fc8f50e4e17d2f47cbf619273f452aa572cb) (br 65 (br 101 (k 4 7 0x5d95a55a947e95262ae52710e278a92fa3ec3) (k 7 15 0x18f395855a4d53f7ea4a2c5826a8ab30ccf931766398653a7eaf8fe2f8532e4853055f571b66394e5d85297263ab45321452b055e15aafabca74f86095ac331cbb1766d9bc60abe9e295279fd0c2bd8a559b66a9a209d56982af47cab6198e7b13f629826e8c32adb62adaa30da32f1aa6898e8f)) (br 97 (k 7 14 0x1232fe33ac2abab453d5a2fd0c2969aad9312955b2f2b65169a91844d6d4d4c52356c942e49526cc556d2e4d69a3654a135bfb1e7f2bcc75bd1f91bf45597253b041ec7707c549725393c9a8a52e4a9a78a28e6d5d3f5ecfafe5f4b8894c4978f84eab4a7438bdcbd56244b52757ecb) (br 145 (k 6 11 0xc1314b908f55daa62893a76d53daa6bf13657a2c2869b22c9f49daa629babb262db1434d97650e62c7) (k 8 15 0xa6af26c9f0f6c705e95e9b31c86db1aa629ba63aec9d972cb15e4f94e26c536d996330a72ec7b2acdb6a8e17e9821b665ae53b49ce1a19431ecdb32f062869b2accbb998c8b14fbf8dd19ca7aaca7b6ed6354dd3065e1529498f3110f2710eb965850abc29531639a26aa6ca71ba63aec6394e5db2e862bd3149ce126c939c298a7743d18b929eaf2a3311ba6888765c9ce11965dd0f26344bb1566d97663b54639c26c9b66ebf4938db94a62c1b19cc2837d5656b5c8bb7084edfa3f9522ee86709cd4b53))))))
(br 145 (k 7 14 0x94ce5371fa9692b52672356a3311254d972629395289b2956e18262ce5256d939545873b18a13649b557e266d52a6c55b8a8a7ed55d89bce586e10d9a68b9b1cc12fdfa4bcbf6196f2e529287379d9714ec752048d5552d4f5650a56391b4d2f26ccd66250d2f3f64f21) (br 146 (k 7 14 0x4edfa2633bb69774c51b590c14fe76bd0b950e762ed862e68a98d349fa63352ee93a622d37d12eb4a6260adcdb9d9271873bb593130541af93118ab59337096f3ba69854857b97899c9cc3272e14c66a2be9dd15394fc9d9c34b5ee531f) (br 147 (k 7 14 0x4cc9ba8adf4e499b545f5aac5ac29b89fa753751566419261975b2ccdd999873516330d9652d4f709ba53d83306b1d2dbe2dc931cdaa9cca432e66419873b0b0a76a54f6ca4bd7a5bd615953b4dd45ac860b2cd10bdaaa7aa2b76525acc31af6853f4c5967ed8d3b4ce6b21) (br 148 (k 7 14 0x26e6892b4d97e3449eb04bf9dabc57d1425cc1a19362cd6e32cc77eae4a7a8a4f55f305779da6ec30a91fa9aad29fa46621aa9722454b053f2cc5357da2ddc5bd8cc99523a96f311fabeced7228a9ca5ab72349b2a440926fd2629dcd5862dc54cb36fafcbb2f44e5269a96ed50f69ca5e2cd315bb0dc31f) (br 144 (k 8 15 0x2772d554a2a624c45b52ba7aaea2a967616ebd9faa5a9d946e90246aca3f5515f4dd1fa3491b6d9da8a4ed374fc5d234fd5153359172618c52c29bafb2d2149f94a6c983651973d9daf45557254e9e2e4aca968a364b92c662186318fe4d96ea898aab194208d23f54a5b9229d16e7e9b95a52d528c53657a0f52d4cae4ac9b29cd16774d29a14accced3130cf228b5934b121973b4c4c34494d4fe720c39ca8db335) (k 8 15 0x38539153a7ae2c30b770d24709ab45070b6549a2ad29caa33114bc1aa612eb714f5ba949ba2951296a9d15776192f2dcc353cbe8b730e9a96d142fdbe4cdab77708df32cd54be63410d5294b7a689b28d8330ed69795d3f44fcc15cd947096e5cd343870acca56aeab632cbf9f982d59ca92354df4bc2969aafa826a8c370ce68a294811395b94d4bdb6d54de633b0a9365394dc9c9b345529452769b296622dc6fafcbb27244b54bd272c517e5a98a59b65c24b46cd14a6ce58735)))))))))
(br 126
(br 133
(br 112 (br 106 (k 4 8 0x5d956b929c24d7291ca460cf45ca54a1) (br 108 (k 5 10 0x479264d8972bc9f23d66519254a556b9065644511e64aa0b04c9) (k 7 15 0x242a4a8a48e52b9129515673d1762ce5699a2e91a8447829e93294cd2745d23485121e57d504b5246b39289328ca5962b34a949126559032951422b2a25493be96aa8c95722e452d3b92891b0ca492adab0b23454f55ac11295ca7a48d42df))) (br 92 (br 144 (k 6 11 0xc92f452865dcc81acd0c64d5456562be97b254ac56686aaa576316e4097a659926e9834f0c92f69292a56a7a9b27) (k 7 15 0x629be5d98e4ad334b51748daa4fd5b48d022ecdf31ccb5292d49cdf3153339524136d954562a497b253042ddaa4c97a354d9144c718e895a54d2ccc1b08a2b5434982cb31ef21a4a7a6ea1a56515024acd2c12ec95b1dba52c69364bb31cdf32cbd28a9ca973b92ca49189fd3d279486eaeab2ca6b248eaa1656e966baca523a89295468a1666eca692c9)) (k 7 15 0x13a55c852d16655b64256932927aa2a4a16691b24c73646498e929b246b05422ed2a242c9534bd156b162945538c156abc132c5354c76ca42871272bca7a76bd3549db1db22ecbd31e429b12748d422864227aa2a84a7609b24853d365594492a6e95aa5)))
(br 143 (k 7 12 0x1b331514c917e5d9864d95ae14843049126e8a0a35ba4ab930c589b26198e9b9889f172bb26c61afdc2193835cc832929ea976330e4f29252909c32f0519965352fa7ae49b172b6a9ec3142b0d167217296a5e9ea6b4f29aa8aa73b9084fd4d3052f5ca7a6ed3c5c9374594893136bf12f609aabb3265cafe97b0dc317) (br 144 (br 139 (k 7 15 0x192489624b9765a982dd254c52ca5b68696a5e324beaa2812f6aa9294f4a543b1ae4978b926ca3a7957928c126e7b3b0ab6297a5f8bb2fd926d94365c9c29e91db57912e60d849192e60d55724aa4a9eb0c555235c897a76b960a7a2e51b92992e1) (k 5 9 0x48d2f5c94b592849aa5f310735f96e5d92e6193652592e1)) (br 139 (br 112 (k 7 13 0x252a723c9b0949ec6d6195560ab4354bb2fd4e305555693689056e6a894fec29c93db69b227abf2d5aaa10a53567a95087b0ab2388a54fcaac8e724fc5f687614ae52b91722c2b92b49b6192b4fc8956d7e5d856d151b1468f28295123566528da8abf08a38ae58325) (k 8 15 0x13d5091262ac2acabc910899ca7aaca94c35442b4bf08324dbac9314bd579255452231cd52f54a0e25f96325132a69255e992c525586d914aa6aa29589fc9c9790296aa34f25b611926a951a6cac17d674ed62b0aa3559c84ed63592b2bece64ab914fa09864ecc392925a8972c1186578b1244c15f5672b2b193f5c54da7983615c92a0c1a7a8aaf1766394e55ae49b6e8dd172bfd86562bc4a95ac326e7a2e460d164b29)) (k 8 14 0x13d30448ca491956d909eb0596628c56c992c31b3450bf375b261a8a9b282a5145374b08b549d6560a8a6ed252b9486092e919bb2992ae41c562659866e98e508b1ab2b7936ab92b939413eafc52b0db21cd4b49c97374cb0ea91a9aa530d822c54d3545890291a5649d6fc9895b54c73756e27cc792ca42dca16a9b261cbd73310bf3e91216f31508a14c4a52a4ab2c52a4c495a93295c8895153124f2512b948b592ae41629328d7e9524697ab582092cd662a6ab624c9b91afc5caf458956c104f9cc9b5f90aa36c95f4bc3fabe97ab44f646a695398afc988fe2f97e31a6d864f4a0a92a12e592e1)))))
(br 144
(br 141
(br 112 (k 7 15 0x304bd364c32252b181184df2152a4d5125fc95526625347d4b4bd5c94d92afc45c63619be9b0b73245f24b352252fa692f4b93d4bc8145d822fe46c51623d92f51857d2f5bd393687b4d4d47d2932d12e5196a52a733d5b84f4e4855f8bb89645adc9b27dbed1) (br 152 (k 5 7 0x143159a196f55d6f232da5bcbc29596619a23759230db335) (k 7 15 0x2c2bcb44dd5553d13691ab2565236296ea192d2528ba4745bb852d04bd1652dd4a96a9a3494d5897b59b694d5949192f45b1ae4525614969a52982278b1a872355d7e50d5fb79354de3e978a53056f0f691afd1f4beda63d1fbb923304bb25e8ac3)))
(br 143
(k 5 8 0xa29c22ee5e9908d4d672a32a246af67098ac128a9dc949891a9a98acb)
(br 139
(br 101 (k 6 10 0x9d93598a9485a8a9da4a988a6d3d314ee8650cc162ae44c4a5b990617a5fae49ea96872714e25ca7978d1278a52d4a72f8b91463db457ec3) (br 96 (k 6 12 0x4c572b0aaa62a4b4d24ab0df4554a11c325be9f45097e7098a4a9454c53b3154e92cf432492a347f3155e15727988815cb746e942bd) (k 7 15 0x15ec925c3db44bd36cab0ba2e50ac98c35d92e28b6d5f491cf672514b927e9da9e9ece6d627a98d0ec22dabea7b3927b6f186bbab931276aaa624a8b0cc7264ed29c092e5dd0d3da6870ae495284d197a8cc0a7aa2b264b976535615942f94f3d9c8b9254c53465e9929a9f9ba989c22849fb14d931c6cb8532364e13d8d931ce1518bf31d1f25)))
(br 112 (k 6 10 0x4f468a8c5c891d1457204b9629292e49b28da2df14e4a89ea9d124f4812ad8a2934d1747d5cb04599455bc3ea9ab9609595ac812ad8b25) (br 147 (k 6 12 0x9e8d1294db2ecc95b91f392c2374d12e4a5a694d2967ac114f556c29ead6a6b2c4ee66b5853ce6a524ee6535774cd73c1a46df141afade99a7725) (br 92 (br 167 (k 5 8 0x515592aabfa732914a3aa826497a4ed94b98cb374c54b9b34d) (br 157 (k 5 8 0x14d4e432d576f8af11edeafd0c609624c97b2527f2b) (k 7 15 0x5668695a7e9b0a9d9d234fe8a9290fb32dea2abeaf28ab2a4b9f27ea2a46246df95a4b8b04dac3452be8637cb795a4b81161a2aaa5ba56534dd6095992ddca193f959252dca6a64588fa69294c9acdb45bc973669ab28197859fd0d6155d3954d234ae8b63))) (k 6 10 0x2dcdf0d96e94527635b267a68aaaa50c72469fa1aa6958df1be9cccc61ea66dd0e9e0c96fa4a609434ccdf3d9cc60a4a8328e76af)))))))
(br 129
(k 6 10 0xa2ce4b7a8a5ccc4558fa6d94156572619434d662d92626aca462a8a2a2b99885cb56522dcc56087f315354ed316cc8c9398648db250545a4a721b3415654d48c8d9886ccc5399aa531b)
(br 133
(br 112 (k 7 15 0x37caf23c126a3b7c479576f28f5f6a857ae4bd6c8ab62d346697a3e9122ee9d96b294dc4faad5a28651ab51e29d2a5341577d1e8a25aab5724dcb92ad8ac12763054751b26a1ae75b0aba529bcac8b5789b3057737c4f5fc8717caf5dc8c4dd2b51d5924d1e5693212c9317c55c968f1269babc57c8d822bd8ab3) (k 7 14 0x3552725c5c6b2a2c8cb31625cafa335aa12339d1466d64af2e73b2e7270dd6357d5357266d844de4e9dcad3da0b04589aa183415355929a4b96a60a64d5a293336c5e8b93055f58a6ab3938ab2be76d91824cd4922f4b4e42be8699a5691d1499a92a59234ce8a95ddd722669ca96b92be7729))
(br 143 (k 6 11 0x376be18ec328cbf5ceb6a5d04365712d749a0d347095f624e14d663290a6d448d4d662315824c5b22a3314d652246bb252a297297b0dc317) (br 139 (br 112 (br 97 (br 141 (k 3 6 0x7f2ae91a96adafd6f) (br 148 (k 3 5 0x91cfd4352d2f) (k 6 15 0x49afd2f098e85775c5955650249a6b6109da05594d6c298e2c9caee608875cdf428d7273081978c557dbc183615c5794e531d093991afa306b345))) (k 7 15 0x50c29d5e5a98a8b0a76098a6aa0c538af5c99a9315e9b10649a7c5c96a2bd822d4c16aa8c9aad6918398fe7b22c66a4c2b6ba9c90aa3bc87b24c8b10aa3dd85cc8c932ba42a8f4a252af1cc3990aa3c7894973232364db77430e642a8c8a1372350c5e13fbcb764dd0ca32dafc518bf918a32bcad2e4a7608a34399a50d8abb)) (k 7 13 0x4ed4549c6ed64d51aa18b454ec50cc3bdb3ea2c9e82c1151468ea6a88db356136cc72d2d5588639aab19c85d97e334696aac542286ad28ca1d0421d635925aa8d3493a8691b557331143a2a6a0fe5fa6a62d65862f5434d67620cdb106ab0b14293260b0e4e286a0a6ab11b691a6ad598b64609b22a29caf3435c9435445c686a8ae4a1aa2d9a28a8d0d2f136a1cfe6329)) (br 148 (k 6 10 0xafa86b94d4305415c9b3452b237e8a186ad2fd822fcf630cbf4494330d2e51d4d5bd732b2bbd9d3391b842beb7ae69330e965668650e6731) (k 8 15 0x139524d928aa4aee25d23a0b849ba87272eecab126a8cd172b4dc493d2683310e12e4c36096f4ba625bcdf0a25e9bebf91d64668cd2f5829893a49dbb5f2626cad2a492730c5b9766197a6297e315235ca92e124ea2b647096331a0d3450e4e619279c939a494330ca198777186459475b2ee518acd7d86a1d34a6aef3328a2f2a6afcdfac959a08c0afc8f37e9323708cf936bf31c5fb0d452b6619bb276cd1c5f9862464bd65614c4491a430eb298a24c0a4698d25c248c979c891b84619bb3149db335))))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 116 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, true), (101, false), (89, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 124 = 0 := hmem (124, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 0 := hmem (90, 0) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, true), (101, false), (89, false)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 124 = 0 := hmem (124, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 0 := hmem (138, 0) (by decide)
        simp [hcell]
      · have hcell : c 102 = 1 := hmem (102, 1) (by decide)
        simp [hcell]
      · have hcell : c 90 = 1 := hmem (90, 1) (by decide)
        simp [hcell]
    )
  · exact use [(115, true), (122, false), (116, false), (117, false), (118, false), (114, true), (123, true), (137, false), (134, false), (140, false), (125, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 117 = 1 := hmem (117, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
      · have hcell : c 124 = 0 := hmem (124, 0) (by decide)
        simp [hcell]
      · have hcell : c 138 = 1 := hmem (138, 1) (by decide)
        simp [hcell]
      · have hcell : c 135 = 1 := hmem (135, 1) (by decide)
        simp [hcell]
      · have hcell : c 141 = 1 := hmem (141, 1) (by decide)
        simp [hcell]
      · have hcell : c 126 = 0 := hmem (126, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1.main
