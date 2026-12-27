import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H4` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4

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
    ClosedState 114 238 (0x160000000000000000000000000000, 0x10600000000000000000000000000000) ∧
    ClosedState 114 238 (0x80060000000000000000000000000000, 0x10780000000000000000000000000000) ∧
    ClosedState 114 238 (0x400060000000000000000000000000000, 0x10090780000000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 138
(br 140 (k 6 14 0x96b2525aca969ccbd354a54347c9aa731327a91a5292c9c64abaac86094a64d74a7287959aa5331) (br 145 (k 5 10 0x8fb351d18e4dc4c629926a99a939434ad1f4bf0e991aa276cd31e23253044952d4451f66a4f17) (br 135 (k 6 13 0x66a7a6a9729fc952f1aaac9932d48414352c5eca356b225b176494f2b34347d4b88cc43265a9293290a9698c4c4696b45c9962859cfd2d4dc745c85c93e5195a59cfd3729) (br 100 (br 150 (k 5 11 0x5998a5dc9d3b44c25c3fa3691539765b98a4a956c30c359956cd) (br 165 (k 5 9 0xa89c4c319a61cd4599424c93a53a34c52dc3694f4bd2327) (k 8 20 0x4fc8dafcab26a44d27a89274d69231ca39c85296e55b0ca72daa49735d45e6249c9188d7c2fd864462ea7ad61574f22ca723ec345d6baff0c8bad6ae97e5594913d31d868bcc539446bfb928662a2229e8bcc54d4e511afebc222a525cab2fd864462e2fcaba7ad60de45d3c5ca9d175ac9da3ec3afe942dba162cc541e9ebfade5765e334b94ed2723ec344ebf9b111a7911bc9118bad6ae94d4bd11afe441be9eb594e8b8a529c972ad8644d1747d2750d4d2a32f18f39afe1c5297266893d445cce511afdf490aa2a187f4864e62883a273146ca7abaac87f9ccbc5dc9ebf7308bdb53d576624f49d2dcc55c89945d9a32d115253b07f5296f1f46d864c5394d62769))) (k 7 15 0x2848144495aa25ba444c54f9796e2de5683d5d7b135469524b8ab156ad2ccb4929446aeaf6693b25d6e5d8a9285965192514254956cb22ead0814c51a55b0cbb6a898ab4a16391105bd2522bea6aa8a22446628d1e58b2d11d96aceafab61ed5bb19254e5294f5358d92d436a64d696a195b32d559f8cd13ec3494b99d8bba3b4f4b5695551749656474929868bd7e3ebf)))))
(br 140
(br 137 (k 7 18 0x15f574d143e6292a4631caf95d2c95a4293a4a576628e9311b51d4b6521a2bb304c791d1441d9363e9660a6252eb6b185ad5e5ed3e5ec8fbfadf4b486ce20e60a634b262b0d1555af94b5be3695a2e486473523a30d4a2acbb83b26948c357d8743e626095191cdc4d5554951a57d0f3d96941d2148d374c6ca5bd7f2bd0fa988f31c5fbb86f2daae97aaf61d1c2f6a6349453063a314d14f8bd4755f39) (br 147 (k 6 13 0x28ac2943aaa3ad0b26a515e515378fcc4246be6195eb348c62ab268993074ac4c498cbd5f658c11fd6e61a4717) (k 8 18 0x22ec927abaa048d4a491a229aa5244529bb92b41ea6344d24f9651f5351b48b9a29d1a2a2a523e9b2a88c94ed741a365305298ba6a83cf66216653b24b72ecbf3045997e9309daeb2d1121b45aca942a4b3304bb316629b49487a3e5753999a564cc8b1834129e62af139515112969ec3c99a7317529312cd2347c59c3c4ca830745d8a21e43e2ecb608a115e88af58e14b3348d1f2969e9312ce830f11653c1d2b17758ea6a0c5db31d26aa093128abf5fc5f9b85fcdcdea39375dcfea195e17a62952bf1bc52ab698abe660c9aecc51d8f85e97eafccc60ad244d5c9acb4364c1324c5ae853d74fa14b65504c94d55db68a8a66a514a94a44c59ea5b312540ee2792ea7255255595f47c9f4dab7632a6a09419ca5b1d8b8bf25d293254144488d148dd645966688a3e54d415662e4cc761ac3)))
(br 148
(br 161
(k 6 10 0x2af234b537133a5a6e968bf49e47114853f0ffa597e4692e648975368229f3f47d3b96c34a6a4ea09365654f49d6a9f8b731d3149e4717)
(br 147
(k 5 13 0xbba9a64a6e96c4d2148cb34751b145aaa6e57a5a4ce471119296a4717)
(br 154 (k 5 14 0x5369664a62535319ba4696c4d2146d3f2ca91a5b172cc9b97e53592be8c9aaa5b11) (br 91 (k 5 9 0x1234b432e8291a5b1717e96c74b315eac8c95552d296768ec348ba3e91a5b11) (br 168 (br 77 (k 3 3 0x4b486d04609a30f) (br 56 (k 6 15 0x13789a234d0b5226a6a968de6b5a1ab6a262a6a343dced9545296889f44c61e9ba835d1134de9a91cb49da1ea0a5b0d) (br 49 (k 5 9 0x4ed2b32c25b136199a4adfe305234fe7643d1798a34bb) (br 42 (k 5 10 0xc92233748c91cb541186525374b523898c9304d9345fe4b5239d90f47cff45e622cd9a8d) (k 8 17 0x29313256ff2469fcec8792589a2f31166cd12dc08a5ae91144e964c47a30d1358d2e66dec9b8c9345feb192da7a762f70f4de622959bb3092d55234b62e48e264b61a22ccb879234dd3b32e227f1494dca7495fea78691f4a589a762970f24b1345e622cd9a3249924a8695a96a14649cc918e79314a4cd749197e64b34b1a5d393f83c3fcd23e8a6983814895548d375291345e62294af2cd9a264c924a86a5a851925ae4c5a94a4cd74a097e64b34732c6974e4fe1d0d55696a4c8c94ad234dd4a1867f9a5952467d25691a6ea50a52be1e61a268bcc4cd468ac3261e9195daaa8296892a9a96b2a691f46888228a943269b31166cd468e429c8bb5a764de566585f99260bfc55582bba9a91c4c9fcec8b8af47e27313351a47))))) (k 5 13 0x2d42cd9a07b4091a52b34972c58247485574976c9a30f12e59cb45997689a7723))))))
(br 134
(br 91 (k 6 10 0x7fa3ed132c4c92b58ab252a96b5186639972d18659982bf2ac4b9664fca4a228fa5c5094ec12cdfe25d22c9) (br 77 (k 6 9 0xc3a0ab252ad48ea4283a26ab1124b8d523423e9761ac67e59a0f2d1821264f967411671d2959b0f) (br 84 (k 5 8 0xc12bc96a82cb2fc2ce5a224a52cd7e4b96ac312e60907225aa41e224c94acd) (br 70 (k 6 12 0x2bebdaa244497a3f4fb6b0c839966a8c161cec58a9a47cb15a895acd92324ab5f9822fdaa30da2ff2765465a95c4c4469aa514b1d) (k 8 17 0x5052d43c4ed596aa22528a52bc57a268e98449513558b69d91665b3464a5b3925a8523e8da5ebe276acb554d444a514a2bd13474c21670f4b4c92fd9a4b50a46d2f5fc4847f02a8a3a611254751fafb348ea428fa3695a5c96a16f6276d553511294889174b5256684d276ba4b6724b50a46d2f5fb69fc9d89d324b36689f2bcb37f8972fd863549f2645fb0c91166ff16aaf256a53f8b54b50f24295b2425d864b50f489fe5792b529fc1e166cd53d3b17e59982ff2bc5fb0c2659a265865791f4ad4a7f0e860966cd13258abc6497ec32945617e5698259b34b11665d97e6398265abc5fb0c8fa56a51c864966cd16657bfcc319a618995792f4ad4a7f238cd222af25ea51862b499668995792b529fcaa2d4a513b41ccd96a3e8ba56c91fe66c3ce343)))))
(br 136
(br 85 (k 8 18 0x54d69364cb52e5a64c4d0f4cc44d1da6ab7370a9619b2568cd52c8f28cbb2a58a648a5b14b1186bf0af26c9130d52cb324bb4495d58ca5a82afcccb3cdc62c3c87311139baa6879138b887abf315243ccde667b1922a66e3261e4c62e97266334c9878c945e2630d351fca95466ea528ea9a9615b3f93ec32966e495214b45f98a64cddfeb314b5054729e5a9ba622bca52c4bd2de6664a43070a4a6e98a8acd474bb2dcc93650e314b12f4bb364c9898c52ccb12f4b73653723) (br 95 (k 7 12 0x8d1623d966ff1414f96e599631d2bc2bb3147d175297acb07b25cb37f933262a745d4ac915a8e95ec71660fa37a8b41276ad8f65dc95174f89f17c9d2bcb35e8b3649234c55d262a8a6b1752b342a47f2bc9f448be244b129cf613346e634b286a88ff375554a0f73727d433fd6632d1f0b690c6d2ec3) (br 100 (k 7 14 0x4b88d51ac4cb17b262a6a47454864e294cd9aa86bb135898fe66b1c0b63ea1ca31dd764896265b144b87f53cff5387fa9cc55d853bfd1f58b0c2464e29c9952937485277f898a2d9a3fd86b32469d84bb2d5b4ed220a33125cb37f8972cd86b7) (br 135 (k 6 11 0x3fcb31254c4b120d5e59b144dd6610eb328e622cd4ad112eb5a965284f97a4bc944d94ad159b344c51d528cd2957a62b2c2cd9a43aa24c54b32d5e162598de5eb163ac7) (br 145 (k 6 11 0x8b264bd3449724ea104d8d6a5a5ca968a3a106911fd8ab719a5e98abb10613b2f58a5dc4d1db7abec7) (br 80 (k 5 8 0xa559b345894abb2dcbd14acb09183a82bb966c7) (k 8 20 0x1515296254b0cad28cb32eccd3643fb2c8393141c7b224b3af97b63d5d54e962a4a313f534866e16254b0cb72eccb3352e1a2c332ccd1865b8af23ca623f0e30ccd32eb630c9724cfe344cd34a348e46ccb0d24717a4f96f5f153c392aadd2c27ea690cdc66a5ca21fe68b0ccd32c569365b92e6c98e659262cda26689b5e89723cb32dcbd364d131d62574c52149751a34b61663db351d15bae8cdb4cc46199a65a5cca19b0718a5e9b47b17a8925cde2b4913344baa466af4f20aa34a3a8911e49d5e7fcc4669969741d072d)))))))
(br 146 (k 8 20 0xcd53d3118648972b50b9658cd2e57a8fafc30eb25054d1635998a4f2d0c76694151d434e6632313f2269e1c4a0b147f26e8a1a2b118aa097e5499668a34588fa4397268b56620ab4de62bcad26858d3149da0ae28d2826956457a645793e5f972d514720682bd66c3c9faba938469735f17a2cd9a9b24644966c587c744c57e4b52e5aa46334b92a466a6cc587c6d3b0b1354c33365a4b53f48d7a25a9b97f4d26e972837725b3115f5d96f238f8bf48d378e8af0a34dad62bd5635b143db34d187bfc48a8a2da9ac85511a34b5a9511fe3568f312bea39ff3f8787fafa4c521409694c55158d3453d5ba6b06bec5c5469a4bdaca6cec25d63592722574da8a429faf65a18a6a8bd6caac589725a9769ab1e4713) (br 150 (k 8 15 0x10f08d2dd926cbfcc30c94dea254eda5344fd4d8ba375b5ad372b7539ac4c2dcbb649aa6c95b3104ddbd812ee273b25ea5a464fd4b5366e52d33b0937a78cd35656535238f89bb12a6ac2c50ab6292e9cb64d59889fa7691a9e9b0c35897a66a3535246c589a364fd5f5851f56c2ac8d89d3d2b0ab2dd8a6a99b318b85e9224a962c72ec5055691b14d529ecd8385e9635f0af2cd1766a6c9894183a4659b161f1d) (br 152 (k 6 12 0x11a93a865bb24a6a7a8124e4db549ba47350a693aff26b13a581b2c54d5497fa0eab9b865ab695c5d1b5f86097e5998e5899a8d18245d9a9b055b65492c5fec7b161e4cd0744e471d) (k 8 20 0xc92fe9a4bd0537141325379392757c1c6aad251eaaa692764c4d1b091cfe271709b7fa270f06299a50cae82af8992934156d339197ea7a3e0ab6197e66a345591a91b15279b93731490aaca0c8e0e8d816b9fa9749a0a3f23282a2c84579465fccd2f065d05455256162cde1e18b3726d0f177238990f8bc74247278ba6e83a3687855cdc4853249e8299c8cbf46c49e83170bd304a0a668bb35362cd233058b0f8ecf43253748e4e45d6ea1863c1d373143fe6e4daad4b48cbf46c8fc5c91937138eaa33914d56d474fc9fcdd691572389a3644d278b85e95f1349e0e33645ab695cdca4d2d4128299c8c25e6e91a830746c4853f19a979ba471345e3b35)))))))))
  · exact (br 100
(br 136
(br 152 (br 98 (k 7 17 0x5a4d90db2ec458ba66689868d1747d2a4a5ad29393752513a296712f55ba945b688760d5f2aeca2362a9d53c51952286519a26fcdd5f5550fcb8d932ea90886fcdd13d893b5150349d0f52cbe18693a1ea9246934d28a2aed2afa4e344dfa5c34a5a068790352c4599c7461a4e30cdf9b8bb2ad4b898ab28454ac6db2d) (br 147 (k 7 16 0x17b2f6a2a5ebb36c51e2eb8a9a364d145429cb72ac776f9a39f2f66c936be54d719bd6c2bf535ecb35d957730da25a6d3cb026095211e45e34df5054d488619a2b737dbb4bc5592e5ff4d37a2897b0d37505b34b0f65ba5f03179a5852587955e66e8ba82b9d0c56d4da584d5754daf855d366f33) (br 91 (k 7 13 0x21c7f244ab11a48a0c6b23cbf2cc5991e4292d4890d4b5527107b2acbb5393b4cdbe4ec6b2ecab8ba84a98592167618333a58bdced4b81a8654d4b625439782d8773b5ec6b12ebb2ae2e4ee3e7d08f3a8ca468a1214da2856d2148d3e8a94e69ad1) (k 8 15 0xb32749daac18f0699933346762ecdb4ee2e5269a29da72269da66a30ff57af86dc5d831a253ced4d1462eeaf5fd994d14f3b27689a1e99a975fd294d45c9ba82a4af33b146abd7f2e1766dc5ca09a299cec4cd46abd7f12116a327cb322ec31134cd475fbda345388b598a761853cb47d5f8751a33b276ad94f174a51a0ca42ac4a122e168ea1f4f268a528d1c8bf29d5b36d3b2388d2fcc12a8a727c4b93a53b0cdb1b6b3318a710a4b8d6519166daccc14ecff4311329e5a135153643db6a9a25d4b2ec518f638b12afa0c4a5be4594e8f14e61afcb3868b329c971768f10e31a0a3ab426ca5271097268ea94b0442a44fa0bb3a8cb0d6344d23482cb51512e8aa754221ea725c3db0c29cf647ae6b308fabaeda2a9)))) (br 134 (k 8 17 0x4ccbca0a973b2a655a969d92fad93b47cf645d2e59adc9da2e45d1f4ed6f890a5ade669da537b0a52ce66a08a5c7e728b94b34e9dd04a5d265e5ee52a9149297398fab69d8aaa9a952668ba9ca6d253b9497352e5f430df2a666515419792e9da96c512e4ed065f9634ed562eec12eea564d5b2c74da594d29690b04b3d286094aadd57362e35b64c52d34365824bd2f2256d3b40c64d335dd82ada9b4bc39494a54d2eec9ab6598a72ecab2ce9b55be95b2cd7750d93b9c9c29b5b0fe6296f1d44e662d7332dd4b36e3e2fe81d14a2a9b3352c6fd1d4993899d95492c5779492949c93ad6a0d6e775f08d315434495f11eb4aa47f2fec992b4349d4a4cd0355481d3d47162b0d0d2759a972d) (br 137 (k 6 11 0xa4ab6a12254d29a4a533a49334b6da388fa4cd2d50a34d12a49694b9985f9574d9d93b2f9334b4f645d2147d3b4baee4ceb6c5) (br 143 (k 7 17 0x475414849b827a2aa6a35271fc9d8faa5986b74ad54468fe9388ea370aaa8c322c991bd2a5543492266a54522dc6a1454752a8d57c59c9c7f2dc8218637a549a5151d334b2454c11b6b311a93a24ca264a32c43351d59a9a8aa54e222d4120b3326543490a32a69a149a6ced275dd2e2ab4153c5f96ec345e2a36c5b25cbb59b1458850b15272a5764ed4d4556e2ed66d1) (k 8 16 0xb496697ab690d452725aa0ab6a924ea08b5acd6996d0c4b5214a51abd8bdaa6b5cb465af94130cdf9394f505172069d93b93a5e949298ba541a45551431a952a5924e9ca2e94996862765ea35295ed5f2b659c9c93a2e94d0cfa2357b57c97a528bd0c619be29c9d294bf2cca1a1c9d13551415cd4b93a76455695357f96a5e47493a6690a3a96a244e94b8ea5a93a5c3d896a3ac3429464cacc5165a4cd4b8ed34559862ecc325dbe4c955a0c566ec514b4ee4e97a522428adb48a8f44d17494a3449d2e4494a8aa7494d366ed115d504aea828ad2d739394b56e5eaf8d19491d1223f8bd90a5258d3952e3a68c549799a998c552e3b6905da851a2e99a5ea3a3351d4ab0450d3393a528ed366f49)))))
(br 144
(br 98 (k 7 12 0x11f26295a1a4ee3f4d24696ad38929a86a3e95dfc86a57750bd3669b6b2d2add8459956264b553d415d98647d6e505332d5472f1325889bced6b4ad462d4b74b91e16e3d9ad3e13e51a14215464fcb451af45ca857627cbb4b586df) (k 8 17 0x1329d97b2f182989a242d34508fa68a1adf0df3569268a6228c30d0ac117a8ea7a6aa9b1525c8ba9e97a769ba56df3f84ad564b98646b7cd511aa4b048e37d4d14d98b04469a2d52ad446fa9a534509a286b7d1a47c8d6adec4adbe4693a8f88d6a98d3924648d6354d4f8e8bb2ae2e999159d93b5ec6b2ecab29a96c14509731d456624b5410b1539329996a68c165613b4bae65fa5428e56b952495a0e3e1565daf6a14cd2b27ea6a82b98d33b1432d08395af6b5a7699c7c4ba9a5eeaab9a5ad986adc3469a609be9ca5e0c34cdb30d2f4a9c7d17aa9414ed1fb98a69be9ccf4c14be464e430d7f8aa62b0b7e6f27))
(br 130
(br 91 (k 8 15 0x52d314cc94cac2a33d9ca526893937d4d0f69dd0e92264d12d65612f42942d137cc32d663232d2aba5e9d9a2252d1a18a1a8450a0696a9c9ea06d130e631515730c285aa58cec6b2ecab98931a19812f51d566564c533285034ada2375b317129818b8a6258c0e72ab894c0e924c53952495968d54e581273615c48bd64d1525424b48ea5b395246eca5b30d048a645db0cd1a49616c85dd35614be6209f2a5a25896a4c987434be531f) (br 84 (k 6 13 0x43cb15396a4ca2e45e72a6a8cd108b29cd1a4a62949159c8d1429864a5394ccbc4c61a29ca3509394a90d68b541f4a134428662ab25c5aaecc39192d2f50d948a12542c662dd50d0d3462edf) (br 161 (k 8 19 0x1beb52e49897a40942a325e6fb0cb30a727cc34c65e4297e2c4b52531f4544ee626cc5d0f51886d244ba2e3990a8acc5aa45cb129cb530dbe711315252d4a5152531f43d46919494c49196a7f6a88f21ea329cc39792328d172c4a72d4c36f83c30d31978a72c45ca62bf6a8692949cae54629cb12d4c36f87428d726f89f5e986598989872f214bf262a2939524d2528e6a31465894e5a986df29212662d5388ac43d175397e47d2943d1551861244a13453229dbe39095b554e5f96626294a2a6aa9cc3979be470a121e8bd448bcc4b1518a4a528aa8d31979311867f6a8b12d4c36f95412a2554e4eafcb92d5aa24653af51730dbe63) (k 7 17 0x51ae4df2f4c32cc3f9466f94d4be624f57f9c898b54dfb390f4a6c235498cbc8bb7eb624694b7d2f356aa4c4df4be9e4bd3113b9894e61976df1865db548e48d1543d31a486aa5f234b52943e6e2ccbb3554d11e3e4b52943c48d152edbe978712edab311aaa6c7cab510b52ecdfa89519c96663))))
(br 134
(br 156
(br 147 (k 6 11 0x8fccc81a3e47e67552760faaca9d3330eaad9514575331fd453d91f36545bf8bf22cc314d9f6a9332673b62cab5b9bf5f1bf2d) (k 8 18 0x1b369267412aeb49b32d13b5591f4cd86598a3264d537d52354df3189daa4e35f156609661565997f572929da3eab9fc47ef24e9633308b58af28aa8c4cb65536d08aa9d823057e598bf25d52504dd1bd2d06f29d46619326fd7d4b388b330c6f3fd0c4e91e4acc3a933b56ccdebcb64ed1f4b87d558ab5f86ccad5725aa0ceca489930db2aba8b4b2568ed6d33b694b56d2b4cc3a89a5a62a6ca525516db492aa28ec5597e96f6c55a96abcff9e2fcacd558723b414b48f91d6caf28a9414edb782266abd042adb2ab96d81a9369141b6cb7661565fda58723b415552d0996c89a2662a4cd624edb74a16268d54bc9628ad048a93b690c358a3f2dc48819b296cac98cecacd2d5ba193307f1f65a94a668fcec5b1064bd2cab56ebeb7))
(br 148 (k 7 14 0x1bb152551fc8d47c9d835d2c7b4ad3ba18afa4ebfc0d573754924f1fa6adc29627d5d034ed1f5491a40d174ad1f4ed6e3657540d1f4ee4e30c2fe926eeecb724f1fa1b049586f30ca32dd731035bd2e864186db65034b64f2f0a72248357e069394349c5d6765adf) (br 152 (k 7 16 0x284d904ceda2447353a932d5352f43d1514e9dc5e86a31434773a4550327743c492b476ea1baadd0ec252d419784cdb2b9aae9dd2d5fa6adc5ba26939523669aab88aadca949e5e4ee86c114b4554355d2f50a922dd435cca1d2d5f6c95f52e7652e4e0a9b6a2761141b6a934396b541dc5ba4845a1c5d9d51757c7b2ad422274d5c4ab8194b2e2afa276150e5adf) (br 108 (k 5 9 0x10f44d1729b2735493a5f3d181a6c746aad32d13b4f63e4bcd55354393a265363a4fd713765b49) (br 104 (k 4 6 0x117206b2a772b14d5b9326a9bb1f) (br 172 (k 5 11 0x4896250c9d1544c97a7b1d4b46f9329d8b4cb5aaa182cd1555a778922ab75b54397a3b41) (br 176 (k 6 11 0x1438195d9dcac95c5c57545b68be5b52a418a957cc5bfc7c2f2b781c7423d712de5ea18b4db54f6f93f6acb42dcdf52d5f9394b8f90f57d3d5063a8993f5a65b49) (br 180 (k 6 11 0xa162a86b6cbc89ccd3d1ab2d12b4b6866f9712ae5e14b5e6db1f55c97d269a23e819c44ca87124b4a16a92b5e58341) (k 8 20 0x18699abad8c9d1d47eca448c224eafa258d597428ab048f9aabea3a35742b12568e84d8f94d2660643d15b28b6b04d2968b723cdf106b6ab6d516d18b329920834a3ab73149da5b5f50cb209a30a2ac12da99508aed34b6d0c9dcbc6555fb2a9a50d2daee64e227b1f4bd2d47693411155163e28b4d2ad5fb29434552f8192fab8a6c9cd48aadea8b2f25ea6c76939108ea3f6522461112c6acba1455821a4cd355624b51523e95a5b4325b5716e6a8c260d348ea56df0a72ecc12de76559495b69b2fa0e2497a7a9da5a27655cbd3d4fd0f45c5b9be60cad1d25e6acb6838108ad352da09624cd2b49d82ba8abad7416a9274ad2d6fde42bb334f63e87a268a8c52dd15978df524d59694d354df52d5f4b64f71)))))))))
(br 148 (k 7 13 0x37ca32dd4f1515057355152938b5a9e9cd44c150686dd34449dbe37cb7346874911a54c4c50dbb31098b7d492632f4e6a2262a6d46f65ec7b2ed030df585babccad492c2a6a5f314f56e1ba3eadd2f25f314691f5253d4be4f1d) (br 150 (k 7 13 0x4c5492c2a68c5a0a6e45cab53662df16e93ce44c6a24c56e93b549b9572f0a16fa86a68215b947d46376af51089e7e7b711b69d9432dd4628481d8e0447d42b8da672272dd284c51bf493546f8a16acf68216e61ce445cc3abb543157344eaedf2bea596562676a0d0e6315) (br 152 (k 8 20 0x374859d97655abf1730c55eda46827712acd5d279e957aeb54c11373f851942bb30d8a157afaaaa0ced1740d535ba4edf2be22e3794aa318c9727c6aafc42ade7610a6aae4c12a4bf2dcd657c68cecf657d1740cdf459173548f305b657e974316d31527b8a86627061aa60a9c5bb7cd19d94b305572f27697acab88b72a53a2e9571536928dba47e7b390d53d9466f88faca81d8451d3491a9739292df29e55cbc40e9a47d034e4df8b92f37d562b1aa29d6d37582979be390abb0a9a9c9496fa5e472063769a9ca5e6f956a20b2a851f40ec2a6a735137cc62968fa0761206a4b7c99a3e8bce45c9bb4d16aa690f2f5b94b4bcdf6288925699a06a5976b710f2f46c7545) (k 8 16 0x2274d5f45d2765dad287aaf3d0fe87d74dd276978d54be6e5e55593a9e264aad34aacbc28dba50b04d58f82edbe5b9aa51aaf3b2765b94d978b96ac7c6aa4ea19ed0497a7aa793d93d6450e765353b048b449930d6e6093b6fd0c6ac4d3d91855b7cd51831f9b8d514b5bd0c36e86a6b045fe6ea1b7e4f490afa2ea0d5d691324f62ea7a82a38f93b1869d9cd9317645a964ee869ba275716e54da64655d1f4de5f3924eb084ad4b2ee9b1f5b961609be376061124dec2c112ba8a4e5bb54a0ac223c5db165689858b166edf21e28eaeda45b9bf2352e5652e3e9ba4f2fa493d245595247112b6ea6e9e8a12c6932f26e1c69ac105aea2c09c52f49d4d9eb55b24f51f2665052352e3ea4a27511b24ce7aa4a3f2718150933a8ac252c5b1ecbb8fade731d))))))))
(br 144
(br 145
(br 149 (k 6 10 0x46a9a979bf511fd390d55356a428828b34d4e5a2a09beb725e6095abc9a28985ec75bec50992ddaa6fa8268a0afd) (k 8 19 0x2da5acc33552f82b44c518aa2c74564c1ab9aa364d55b4b9a6a72272c335cd515b564c37e96e6aa5ea6b447e96eb9829334dd395363a5161f312665a5595d5398b9b256e1e1a25c9b3059bd54a8a3a9d9273155126cabdec6aada62dad3b9ba1f4928a22ec13469a4d672264bd1829ab0c61b45fa18a3c91ab12d4b92ecd730422c935096abd30dbe2f253662aabf498cd5ab130b75c8b72d5a2284d12e4c4dfca8dadaa314d51aab94a49aa52d16f9275b6722acc57ecf4167a6d247d5553d5b9622de5e2c67213693ab53925a57926b761893ab4b55e897a34b510fa6aae9c92ec36097e2de96931a6adc2669ac116f2f26b3949db2544b54bdae4fd674c499d253d293b30fa5ee944daaaada624c66e99dec4dd6b4bd33526fac6a9a9ed4453702d4933536b25e6633522e9ca7697c9dab01))
(br 135
(k 8 18 0x12e8a90a5eb04bf10aa9a26c33444ac4c5aa97a228b1536aa5e88aae432b689f0ca322673d292529a98b54a314627b0511b78d11aa50a362a12eb7d6c354ab4badf2b44cc61b695af7db0d54ba8c8b58c619cc609ae36cd75e9422e5aa68c54ff51132518b13464a474992c58213240d355a133375052f524d92b7534b622c5068d6e4a2b7153562d93db764c2c6b6975bd82518a8cdd175354551d4988a6c8aade5fd4f4f5375bd156d88ab27374bf364fd155a53dc5937456f6536261b645cdd555356753d134f6a735)
(br 130
(br 149 (k 6 12 0x58a9cb52652e9fae5aa6d8b52848f96657ac5a2fd1424b8fd4bd4d688972cd72345764e54d25cb95f9565e9394bc5cd344b97255cfdb2b7) (br 153 (k 6 11 0x22c9b36c56cf6449379f89bb44bd2fcdb598d12fcd59893f4c76e8522e599317ea6b39041adcb168841adcc36a97adf) (br 169 (k 7 15 0xb12d53140458986d136cd92f4bf17a26559365aaa698797a23511be2b6b5a765db548f37d11a898c5a9465795a5997a5c9fd390bcc452f3666e5fcd42feb69f8b91626aaecd72fcc336e625a5775356b4ee3efd) (br 177 (k 5 11 0x27e94a7697adc97a9eaacd5512a29f9114fe6a4fdfb3726f4912f5dad69dc7ca8a730d) (br 181 (k 5 11 0x16e5da5cab5b53b51d2f0d52dcbf9dc04a085f9b6fdadcdd1f) (br 185 (k 6 9 0xfd504505beabcdd4716e2d9772f28ea0c5c2c2a36aa227e858b44ab354bd6f8fd9783c9725fcc56f3b) (k 8 19 0x58531262b4c7c5a579c7b2f4f61d3751c61cab2fcd95b9376fd9c86a9e9bd5c4be1aa497255d775fd6fa78b6aa29a9b76f67d8f31f37bc870ece399b73b51f0e4fc6acc62f5b26e97a2e37c2e6628fbf42acbf86a3eb72628fa6f359deac4067ea39fa9784badd35187689aa6dcc6763f56da484c56f3b51d2f8684bdfb5b9ba3fa32ae88a5ea0a8e25f5b0b72e5a22ecb96b97f312cf4f9d9674549753c4e73e54473c3d6e6e2a33b51e1a8fe6ca7a825051d4d66e4dd0155d0da39a35065e8be4c37cd536cbf4067656e5e8b951869678fe2c16c736be9e64cb2a72df55e6e4de8e2ec5b97a2e26a7eaecbd2e45396a68b36c397a6f9b24b956b79de0ca7a8255c688976a97e6dcc4a6a230d9d93120250532d49125c9b35b9b86acc62e4563f7b)))))))
(br 150
(k 8 18 0x59a4a8691d989e42ae1a2b4651ae59989254b93134966316d35927e98d2529262558b75fa7e23e9fa2e9db54c3252b6962d7095ade3ac54b8b559ae45888eac49f2354d4d58a5e8b15f8df4bd2561a245597e428d54b96f214732246aa5cb35a562911355045eb15fa6da5e18a4697b13434b36f8974c4516aa844d65e9296e26ac36fc0492889628894354248850ccd665a4a14a70aa6c44a6a7e535134ba22d9)
(br 155 (br 95 (k 5 8 0x27b510bd6aa2292cd44ecbd6a98727089164d988982c5252fd) (br 90 (k 5 8 0x6fcfd31354c1262354c15097a6cc74989831f13a5ea7aa897f276df4964f01) (br 85 (k 7 17 0x4450147535336203353269b2235115f27ad89295b112e501474abd8ef655d634bee6445579984451d609625cdb6d689b0c4bd41475822ed62598b34553f5e972db1fa214bd4db5caba7288b647ea5e12e60a64ada2493982d95244cacc2652ec089f698883e93650a6479305492e62a3f626c5) (br 70 (k 6 12 0x1622658a949b26893e19c3f14c7b4a5871118261b7c609b6fd0bb6894e61b542658a6088927da26c9aaa1) (br 65 (k 5 9 0xc52ec2858a4955a6c94e5cb6c5c95a5da6ad51533395b3d9bec3) (k 8 20 0x1b2d71727d1acb347c9d82658a670ed591867d3562226cc557a3f6913a8e868a929954d3b656228fd04354db43a53552223163a408c5364db4c81a5317eab25693ad136cb93645195ec55884db5c9fb6cc55e826d2eb90ea8e89a25dfac12f5aaa11766c8c536562305b66a986344d930462ac4d526a62af5425108fa52fd4749d588c5355323045996230a4ac56d8d39ecdf618b9314262fd275a26c98ab10975c8a23d982d51764daf5425b1116d91d275623057a2c4ad2f5aa10e5387eb93043155a2ea3a4eac462a7c0fb1162b6d2e651be9f8f63562a36cd5988bd608314f64d9165dac4b5a564db543dad653d2562b6c94a26c34b9bc589325e9b6ac8fa809aa4ec43c4c6fafe92cd43daff2718209950962c16a972fd1b661b152e79)))))) (br 95 (k 8 20 0xc12c460a2a791a559143394a4d92f6b6a4eb922ea7913a388bd6d539389eaa6a0dae3e1cd39156adc9e662f52995d54a3892b472745eb6b595b49e664a657c323a186b73161a9e9fa9a889d1c446b6a9c9cb5c7c3988b2ad5b93a73332532baaee492a7a5c8adc4d63111adc9d1f24e9cccc94caeabaf15353e26ad96b8f95b938bdcc55b998bd4a65622279565394a4d916e93ae683a52b29ca526c972222ab3545cc5c59a2abd4a6ab9b2e25ea229aa52525114e49eb65292e683910b34557a45d712f5622f5aa88a52435114551747e83871625ca023054d21b156a88fd55b26bdf499a824cd135588ba16d64cd6b359764567773155589728085bd05353f5aa6b98b69) (k 8 15 0x132629be6d939609512c5ab0d09da65594e61a8ecac2e5ab3d18237cbbaa8d5235172c52929a9fd0506355712c5174a42533b86a3f4126a9491fa0e452e504972244ed2e37cb6c12cd31cd94d45cb12f5290d9a69174758245eb659d070e276c0aaf0d4751f3646aa9a9a8bb49e52589293657b55be84d9b65db54b12f5290a6ced3386a2e3451792a3f41b98430adab22c6aa5247e82971429595e49a765eb7c50a765eaeed2b517a808c12b497535b25c8594ec29a998895ec52d4b12e46296e9fa8e314d79d860b7cdb35cc599c3437d726c9fb3d0d786cae82ab)))))))
(br 156
(br 95
(br 108 (k 7 16 0x11130460962509ba56cd4a193e619c45e8af5598727096cc47d2550d8895a91aa41ba4ba463da2cb59bd4129d6249858c4d114755d504a75588edacab1575d29d414f923434a5ab655cc444d1f45a5c559aa7b618aa913235ebf462cab1264f9024191eb5956378b9034a4fd47d113085b1466ea74bd3e88528ca127c9d53986b7) (br 96 (k 6 10 0x14e54a94948b78e88f0da5696e932549758b7452952d722a9b9254054d9a899c346d47480d8d4d5ba4ed5) (br 128 (k 5 10 0x1aaa2a4a51cd4b9099b0c7b8890a2f55a51aa4549254555b4ad236a986b71334ed2d88a4727) (br 136 (k 6 10 0x2a4bd2c48b9561a496a97312554943552c314145d423f4b7bc9314545e2853a49e6ed515a86902cd) (br 148 (k 6 11 0x14aa90a949d5a545417e96ec30499fa5b94ab9388c2a0b74cd10d7e95a5b84963e91a0afd2b4b76e9aeb1) (k 7 20 0x8fa3a82bf5272dcd535c6a93a3384ce0a8aab46ea8ce228c2d8c297274c35b8bd1771f4ac11f5e9aa8b1acab618fa999bb2349447d866ac7491a57057ea4eb9052a2ab96a99aa14d47e9ae2f4a53f5055c99aa9))))))
(br 110
(br 104 (k 6 13 0x4d45c9660438cad9ac8faa2c351f26a94c556e9923e898d92dd458692b26b1f12b26d3757c4dfa45d2344d4980ac40fea2adcb32c61a9b972a5) (k 8 15 0x23ab11614f9275883886351184a18a851d449b49e3a28ca982ae48b853a64fe2d8da99a5eb489bc4d470123a44dfa4295a4bd0349d174b52947c28ce2309631d5ea1ad91315263a8f9fa20a8ed845ca648ea0b512a251284d915327e2e518a98ac057ab728aac85895b811f66a47d7aa09035251f03eaac9bafcdc266ab9aaa26f947138e91f44c89c76521b252ceaa89b658c76624a4bd54c4c95654ac42c56e5e9b62f4992c5571749c3646d26cb155d338b9672380869505bd5147d0d25f445de9b62ab03292bea8a4e365a14a56e6dc742ea82bea522dc958eac61a4a4bd16e9940c5e95e21ac6b2a928f8c9af49bd8eae7f05ee2426d33b54c6ae5b1414dd328e94f4957aa38ab045791e5684caa5275883f94293a6471214ad2c572a28ab2c48524e89ab602252691d449ca95594e990e254ac582cd))
(br 130 (k 8 16 0xb797c353755416254addaa599ae4bd3725a8ba3a86ac488aa28961cc4aa9529eca425ea8c452d4545e95717057d5d3323618bd6b891a5e95a228a91250af4b16a8a294735544a95d871042a8686409fd891233fa66aba86afaa40b2a13f8e244aae55d53516689312325d4258b54bd2ad6f011162d9b64b5174ad291ab23a195710aaba2e99d0cc622e99b54c34a430cfe2da6723475361ab174a4978e315214a35492347449b0cbd5b825b31618c34dd7b234ac91ca4d77eae4509520b780ae3234a51147497c358658861bf4b7287174a49ec75721fa5b957234a5114757ad9) (br 85 (br 91 (k 4 10 0x296a497291a5692a02c12f4bb) (br 126 (k 5 8 0xc337cd736450a4abd16252a3a2aa96c4d866f91d5552d4ad254a5aeb9) (k 8 20 0xd98ea5292a0281a23374b46ca03231b2888e488a4a264a1404d9918c33665aa0d442b499282c136511619b7a512591aaa4cd1140c8aa3b23af8c33668296e5c304d991925a0e246697a8091d44d0d6ca236d1be479324b5290c357cdb3066311436ae48f624b73e43488a5295973414dd2548e66265112f4b9282c136cfe2f4c1518b96caa428b1da589ba83110c1338f67718254a152d619411fdb62648ea8291a52c16c9116b8ab9bec336cd95c8c1444ad23d7a9b056b0cb12cc8aa46c12ee028ea56267234064b35088a035b58d2b40d259ba5a91a1b27))) (br 80 (k 8 15 0x30666aba8b0d135abc551d23afd0d15245d9fb31888fd49e3a808a1d5ca38acdc86ac25ca028aa3a7e8fd0d97ec7501455439bda486a021371d23b274051f40c2ee63159bd7c49d3147e2295a26808a52f62a40535445153f6835523aa891d4452b47dfaa191f4749aa3b15a0d2c5e972445be5b8565414762a7eae4a1c44bd6a880a2686c44b96688ea02b96ccb44cd418e8d537cd7132a09aad10cdab97a8e95ac18a8b12ccb7354d92f51d505fb23) (br 150 (k 7 16 0x2e4b72ecdf35ccd1faa94a5011865ba828b95a80b648e962256a35a4fd6a91d44d17405b20496871f44d178b0b97ea22445b23f8f76b36c2e4b1445fb4b61966152889b2d5404c35b85c912fd28d11405761727f66a5cbd) (k 8 17 0xbb68a922ecc398a3e94c45130b92ccdb7ea4f1d4045ae3f2516d2a47fb48bb51c552b0fd688a9408d54a4bd80a628e9822e4d923b3122701304bd2389b35c4d8f6adb0c68adc9a8c33f9b2a2858b44d5475fa971e91712f1f3f515aa8809a24bc54fd4768244d1f1b28fbf45b8da3fc546cc74a28fe18692c7dfa3663a8b9178087f8aa5ca22e49b2dc9915e2bd6f01186669aeb136444d1f2e2a0a5280c551db491da29b21865d96e59c7d1d7ea5cb6365131aa66c7c9d9b28fbf4248b6369293fc5466b026cc744d9529a98298a5280a3a4053b3fa8a1aa94c7d1d7e91d4a5b297328fd1fb314a41871f7ea52d11865eb64c11726c97a60c750145c4b8fe60c54de26b1f44c55e2e99c0492cc4405866f9af2916e548fe4bc543463e6abf4525724cc7430f56c9a8ac12f4f323)))))))
(br 136
(br 135
(br 152 (k 8 19 0xbdaeec9d1d4f57c735745f9a26282a4914fb0cd5063d3982bf31461b44ce1fb7659d8b6fda35055d53cd1ab8c1344a74789bb0cc55055d97d2c479b6dd8dbc994609754a8a60962c32fca723c0c5b8a7cc1619a3574be977318613ead316a4afcaf16cb1bd817ea9274a5459264fb0ca32bcd60a545962c359858dec6b68982628294adbd8a741716c32c4af36461962d7304c54d85c5a7565414be0a31b06a6b0cb8a9aa4afca6b04c5a5d0c45d4e4f95e0b16d9a252a6caf29c9ba5e6caad8236c5756252b456627ca51fad55f899a2e3ea5eab2668ba5edb2c58b5b) (br 128 (k 7 12 0x151292a9b27432cab0a82a92ef351524cd41bd8a92270a29aa8cceba58d4d9a8bde4d4d664ada9b5d4d68725179625615266a332bca93359b92f0bdbdd0e4b150c328d5ba1941515619988aa9b434ccbf9ac5c54d866c96b5f8a922a795e59a0ad82ae25eb26a6b0cd9336872d14929eabded5229aa9a58a6ccd4baf8a6aee68d8ca6d2e6b29) (k 8 15 0x38b44a113761314b5ab6a598b2f17e5194e45c5ca2a6a2b4d13162f330bd5355aaa98b2d19a5345e66b154bd29569154a6aa112c2af24d5b31d2672d186a0cbd8a52c9b2b72f4a53368cdc6197a183692cd5b978b356e6652d53344b1a8aa5c74c2a9b294cc59cbe6f490ad2c4bd19a54b04a6b14d755854682a2d3c8ab0b374bdb6185a0d3d715754928aafd1ca88a6a04adabcdca4aa262cbeb625edb1ac9bb985ee834f51d2f18b3728e97a6f5bb58a4aa5931b630d1664d565facc66b275b1534d152314a7cd59ac1998bd93e599ed8b12c5b13e6188e2d8ca3c92e9b1866b97e5e96630e9a8b15f45cbf5897a6ad6e8725)))
(br 130
(br 152 (k 7 15 0xb12b44d48d3f446aa56226a7e952b145576d136c56856946a95db541fd5a14b56d0cfd488a5d0ca1a6ca9a964e95b353f5626a90d0b33c8b294ab489295a24bd4929f3354c9bd0c975bc2ae668fbf4a1c549ba872d29e50d352466e4de5e8fd2d52c314b5894a5488525caf2668a84ba58d6a96888ba3ed15d868d24ada965daa5aa55adc3168b99ab655a3e3f4b76a9aebf) (br 143 (k 7 15 0x2af352d2c4d15291b35515a4b9152cd7a5896e5d97e30d41264b16b9aa6689116e5faa4b13552b490b32959a6a9b6a10b5a96c336ccd3566694a770d26697a5226d6b52cbbbf84b96745a494d4552a58cfd52d335166ed1) (k 8 17 0x995651714d5862e9da5e5a54d96ab25666e94b0a585174a49925aaca86f2ad07f55e6e4d5375165e998a5a8aa72548ab0aaccde5255cb9abf334ee2ed126e94942253372862a8bd545dda159ad2ada9a0a13466b378ad241b2a525d4396a9a9a894e154d9b8bca87691ed77534b34dd4999ab615222553a196f695dca8aaaa0a9244d6cb5956546b65e96e5d9ae68ace5e2fd2d55454af2a4cdc549332f5662a62d4f5554729b3b50c575594d5451b6b644837d0e9b338bc0454565576b6a2912286c32fe9a1515994352a93339495b535292ee76166a4a52a914a599b26aadc44ab659d0e5e35ccd2876926697ace5b0d)))
(br 95
(br 165
(k 7 20 0x137568e2a90408dc4912c912ad5289045ccc9acde625f45497152a514abd14a5e92756c04b12924091d16248cc569449692453b4b8bb4ed4a2462ad5133c7b4a4eef29bb04548ad4062aa692e282ab35582cd055a245f16547444a35565bb06662a682156894545ea44972c586c526e8e95b1863ed5c49d0c96aef6b116378fa8f4484ed3e6196f312f8b113e619aa47a2d3b1ad2e2acb12dd82d9)
(br 150
(k 7 13 0x1169d956a924c37a823ea9480a4abd11aa1a6a54ac41a5225d97a5b9562ccab589172acb12f552c50ab598be8a92e4a44aa2ea95297acd2668b9332667b16ef622cd62527b12c99a866bb584056652a633355b0c448b14ecbb9894a8ab542a54d4493b4b858cec8b2ae62d9)
(br 160 (k 6 14 0x354c10b16294a2959a619a4609427e886da499d65aa43501668ab619e44edaa628d52ad824ed634912e8aab6819562adae6091a5894a5b986a913147d3730cab6292a49e02d9) (br 170 (k 6 11 0x928fa45a35353f42de4a9b9498f9495766257d494de4eacb541a489304b1928a2d662ec52264c5372c6b6c592745d1355ad62de02c32522ac55b0e4ed9) (br 180 (k 6 10 0x266b12f48b2864c5519d90399b54529525597acd15b55cab4ee6286a02d924a2de66c50de26ad54764a3654e56cab61ad62d6adaa457ed67340e6737) (br 185 (k 6 12 0x4ed6b55ca2a6246aca8e962ab2aebb2ae339468997626757ad859b6e5298266b26adcced6a1a7737) (br 190 (k 5 8 0x49d29125ada9b332d7431aaada2b3b156b5976ad8ab355822ac489526cb0cc1a6a2b37) (br 195 (k 6 12 0x2dcd52d69d8cd29b161ec8b275aa2a4b15da3429aab5ae664c5159de9493a5256e67912928fa4e9da845b52554a065351d495032858a4cdfaa28a9314538a892a34a1a8a4f37) (br 200 (k 6 14 0x89a6681dec99b06c5a26ab266b7a4e8ad6d6b24a94a4ebb1279892e59a2a3d8a6ae2a4b96a3af73360d13558a1aaf3353eb64957629a529826694d497273356ed737) (k 8 15 0x14926731404c54944eeae298a49ec8b6a9775f18a6c8896a8bb4b933364cd2669db54f22b733156c324aa2dae6e3177754c6cb551d15b99986516d7371e8bb9768d1ed53474d52d737288d52dcbd2ac4cd25bdab69dad73732ee46aa3a4ec531164eb54bb46ebc6693b6a9459b89dd5c389164eb5458aec4c6b2bc93125cc16ca53374694519a6ad7c5ea5255c97356be8d32e6c45956b59159d9761577b14f3b2ec4cd664b94a60dae6e224564caa919a61ca455d274de62bbb6736224c106e519faa93647a2243919a62986a94a50130460b64a226e93987312aec15dcabadf153ce9470e66b58a8af2892628ad64a9526be152a4ccd175af7222493d64a9d7852b169dccca75ad17d28bca25592a736a1))))))))))
(br 150
(br 80 (k 6 12 0x2c60286b34d52dc8ab145a59a6d9aa5b97a2dcbd3562a989e415658b14b73566259a2b590b72ecc58a8c52eccd3d92e59aa4405135e8611624197adf45d15629aa89) (br 85 (k 6 14 0x3f6633344d521fb312cc955895ac32266faf45497a59b6c57d27235224050d54856acd62cd089989661667d1137e9843d8161fb0d52c52dc4c54d629625b97ad9) (br 65 (k 5 9 0x6daa4a6a2e94b0cb12dc4c5b244962c5334588db619aa5b99a13bb4ac57697) (br 60 (k 5 10 0x8095ac316254aec4badc619b2892f45b9862257a40d2eb3152aa8c380c546196f31) (k 8 19 0x2dccd2ec449254c552aca526ccdc2ec62cdcb2277375892942e1c5d8db354cd314d99bdcc628c32ee628ad2c1864aac4d2808b1948c530cd5448db1fab130cd52c29a86b48b34b7548c32c4b76ca5c5d99a5b85db0ccd314d99b8692df5e2cc98cdf3619a1ae6e591b6b116294a170e26cbb36ee64c515a58549b26d962c5354c32dc58aed2e33051a5d524486297a8b91661a25992a44c6d3594a5622c4b72f5b23d0d7354cd2f4a5488cd436524a5624047d2b552448bd6c8c3354cd2dc3f562bb4b91c2b4cd2547e9465ba5d52248c5254a91c4d2949122b4892f6022dcbd6c9440c530d626aa5d1226259ac6b217b014365230cc52f5b25b0c52dcd53344948869588c5354bd4488b92ec32c4b3162c52dcbd548c3334bd9485892ac3314892f5b2650cd2ecbd94891355120c34b94b694c56230cb12f5b26f)))))
(br 85
(br 160
(k 7 16 0xa92c498a1a4a9fa52c5351792a924ad5cbb54886a654ac336c928fa509334bc59c9e021672f86b341f53729e624c475a4853ccc14f5b99c5ca49fa53cbd1d8688d5343d33454a623a9f4a4934594364ac123a93a6628c972cca48b2c113281166b109d53549abad251aa64a4bc9dc951d869172847d2049d2c49da2e5266693a2aa5aa662c51492658a80adc0c3469533162a02d9)
(br 139 (k 0 0 0x0) (br 170 (k 6 10 0xc12dcbd36480b0cc52529dc3430e629d98b130b6a9adf608b127d7a2cdae5b5512033549d86202c3255b24958b37) (br 175 (k 6 12 0x37d892b698ac489d9498c746286bc94a1404c54c51a364d72ecc5348c164d6956c9dcc5622b64aa06df53d33316ca33499a4ec53663b37) (br 180 (k 6 12 0x6c9b65d96e62cc54913199a523f65f0d262c4a5297aa3012622c4a9b68fe13ec336cd935cbd4d925a88df276a6c966a37cb3364c17e88ea65794d5314cc54c944c9527d0972ed32589b256b0d8b37) (br 185 (k 7 14 0x13b4a54d1b24bd276194f30d8b31252a88adb7cd993a5f010c598a7694c4c3658a37e4e37dfa2aea8e14a8e4ca2aa35b4554dbe8acaf2c52548ad25012f3254c4b6887628df939fb91329252cf931ae33dfd6b26292d5d2f28c92b7d1a2a4b69b66c9ae54a6c9da8b273f4f236cd7152cd3154337) (br 190 (k 6 10 0x10121b5b15799a7694c4c9aa279325d4d454b5a06404c5494a8ebd82544b5acf2647525ad9254a62a2b694ad6b3a9689b0e9b37) (br 195 (k 6 12 0x1336198b3153c9524e98a9f5b25f4924e9da5f01253131fa6296d25ec52c68aa8a7f0df28bf46fc9f22364a92a2629649f68c5698a8526262d2c42a76b1468951bf272a4fd3c915475313154337) (k 8 16 0x10d1865dcc5150fe4d9527ecdc80a2626ca93f66f9b2dc98a024a85dcc5014351525696314b725ec15351524aa4a02226c335e6230d8b3732e94adacea79334a62630497a4a2a2ae97b0cdb2ecb73166226ab3c04bca52acc948aa9a2b583491b66c9334954f6ec4f60cc455dbf2ed323eb166e18b31535152ce6b8db5ad0359a6222a9962cdf4a56d15187311595e64a566023658a4953353e6337cda348994a316628a979224a9565494c4999524cb166ea122694a928694a4b86095ac3364db2ecb729ec598898c9e9a8a83e9faa9404ad2c4d91fac133459af4a48a7b7627b066249d359285da644c9f58a8d0c35495a13a85184fd1669962892a5252a659a5e9672b58280931405b2511369aa4e7e9e4a4a6262a866f91)))))))))
(br 80 (br 165 (k 6 10 0x24d6b2062de675f0b72ecf24549754e544ba2a9910d98a2b3b0c13155e5e8bd3054e1a26f97a66a7cb1295764c5b737) (k 8 19 0x56486a3e80a65492a4988da8a94a8314598a1a8fa3a9726a22a93aa2abcd545475324d5514489f354bd548bd0cd3595aa3acc9723a6a97b151625da7731a4945476b33723a4ee6280a3e28abca2a8ea6489165c2a3a8aa634917aa928b599be1c8a9664b91d1b68e9325eb059356c689aa5ec566f7d10e49d32455319d9274562e28a8ea64891aa5eaa55912e4ee628ad266f7323e34f334bd0e1071f4c9454ce762dcd5334c18b8bb314d52f450e8ab2a2a36e6b2f44c5155768ad71f2dab2971a2a2b314cc99c766f6926a5463e8a9fa3f4bb4d545456628e93193851936c12b4b59365d90a9dac49914659af4354f2448fd5154147532a524edb9bd7c545354c5134551fb488ada4f22af2f49d3145692515694c6b23f4a1ad6ada76b1a2b492da86d668355)) (k 7 15 0x1255154b3f5270d15295256925518d5539324ed552156211d518b725504996db042647d6d93eb30a36093a2bcd75894a4f96956549146796a8790ce9d8f6b12649f68aec264d13692256549a28fecd0f65d9b2495b62ec93b6d320ea43a24992a562c52aabe8ba4eb4642a3a1b254a751d336e256549364a9a69a733468a02929446c8fe8527d322965dad68d5343fb3652c3)))))))
(br 128
(br 146
(br 139 (k 6 10 0xdb1868797e519b62fcdb62d275717e850c38792b48cc3558c13556a4f5155faf4132d5304bd5a97e2ecbd304cd2fcab919b73b) (br 134 (k 5 9 0xaca52354bb35cc3a0ad493a56bf12f5cd436055e50cbfabc3d2d) (br 135 (k 7 20 0xadac695a6e4ded64d65e51846b04b1574ad2d4b92fcd53446acf42151a589aacdc08a327aa2e07561aa8d2d73a26ee6af2feb9ad60cd35d665197241986db5aec662e8653485add5c6d93695899a5e9f9572a66adb1668b19b2b4692b1b6959168d3295d51c8128cad304c335d562a57e5aaf46d9872d) (k 5 10 0x1dcaf6ac8d55247410cda0aac28697a7e8d91af493a76bf0bf5eae22e6832d))))
(br 151
(br 134 (k 6 14 0x13150468c3d154b42ac9f2c4ad6696a2b58630d762c5296092d2570fcbaa45996a6098637cc32d4d996d0c95a2a96adc5a8d16ea5b27) (br 135 (br 154 (k 4 6 0x6d8a7a5b0cc9a9733504a5a56d1) (k 7 20 0x19b414552d0bd35d412c4b32d4d147a622f55a4a533608c1518bd264c128f9e2673d4552d25aa0db78256c8b4af6653499214ad28cc1d295b4cd2bcbaa44557a688a95c8995247b619314cd4951583512825ad49458afada962f65743)) (k 7 18 0x2d6c3d44a8ccc688d199cd4a895a619b26ba872d4c460932133892e369564b91729f95437ed2ab98ea2544896645926479388c4d5c46e34910fa6895b6928d6d54868987053752d48cab5b8b5cdd7348d3fa18c0aae991e448eae51aa5599ac552b0d5c6b3f2751529)))
(br 111 (k 7 15 0x16e66b74b516a509aaa0cac2de6695cb4958b5cec4da56af24d6a2ecc13352b508a109794a62a6a6ac32e446a5258942cd968c128dbb13252ac96a335ba969ab271419b861cde6aaaa4e4d531558a550535969bb151ae5d9373352d8a93394c144ed5f1aaa124d6a558cd30c61cc535828b72c494962c1335bb17) (br 106 (k 8 16 0x1330a6d46d6bfa873d286a0a7a0a6d98fe8b62c6196c6b1ee6a10e5ea9b350bda6a345ed0c5ea8e570f142918cd0b95b97e5dc8e7a506564ae8a2e4892a2a1b645cb52bc923505b34d1516cdd6622eaaba7e99c8c2fcc31aef6959b70f2f3550c32fdb24c977419ac5ca09695e4d95066250cb795a930d14b1ecdb87a82a48a4cd49ad046bcfc5e8991a4b9578b95b8a16bd0c21943488b73fa1f3d9189b2355d4f541292a0d0c42d443ca93359b90f1726096f431439d64ca0e24a4a977598c54538216daa6cc54546850b645a943595242261f4d21f619a898976b511a5a943234dc4c48e865f879284bf8a85fc56c22fe1b27) (br 96 (k 8 17 0x29f4d50cd11365494b5966a2a535abca4a186dd0d5b9a935516669d93595c5c57e6aa2a872714355e6a155aba573509dd5c9743e6aa6aa3438bc8c0fb5f4686bd35755493b524bd17a9da934d9ac4c3762e296264a48bc8c61c4c3651aa5a6875294b1ba85ba766db750fa1cc44c95652454d1ac35e94a14955e46afa9651a1f43156a597f4d17f619a94d48e76534a6aaea4cd66e29535938a598c5430c5a97e5bd5c2c4db265bb43949291ba50d0c68d5eca08d98a530f5544cb7452afe9b0d) (br 91 (k 7 16 0x24eae5ea8b1714956eae253572569325699ced6b8bb444f54f8ba92a2848d5fa6a83179aa6228b1795a5ad9176adad629a35b662ec349c68a564ad316ca5a5d98693c34155ab922835fc7925d6b919ba5f9234c54f61a4f1515f9aa1a45cb52ae66374bf4165696a2a93d8448d454ad294cd272765065693c3448e0a6ea4f156884dc8d2724657c55176192949d2d4557b43) (k 8 19 0x25a99a56dd36529434d711e3d94636c9912657b0cbd28d524cd2b235454c6da36cd92ecd130e6a0f6b3436be1a2b328cb52e4db364455054cd2b49d234a5176e9b2bd04d9bc51828a71b6af468f25ab0e861b33512ea926c549368f26a54d9c25d523557c30ccd879a28aacd0d0dd5e9b62a59a29d8743bf8dd17aa95b55f1026e9a3353648b99a6d9b2689725a9052d58743ba91543486a6ca2db55f10f3657a688a727cb16692d26f154cd294358743b5854ada6b23cb34345c96a6d8b51e5866c97b43b09694b4455176199b051441fcaf619a26ca3466b749a99a6cafc4b4792d586519b64544dc3d0d578db47d0eaead)))))))
(br 108
(br 126 (br 142 (k 6 13 0x5452915130572a0d2429c8b26692a0a84a4937ac937a0b143e8c15097228e39a9733252afd3c6098a9bd041d4ab589728b16ec3c985bd3ca5ccc94956c3ce92d5048da69872ad234dca153e5f31) (k 8 19 0x489a2a8cf5354b5374ac9eca45c5aa4f4bd28b49829499a8dd29e99d465a4f52db08a5af63d9369d9ab712948d1ab4d0dd4dda2a7987359885b93e7d07b1a48d5f9466ba9e5297a8b2644b4bf9ea9248e62c394c7c5f987275045f986314bf9e85e9a32b9a94b56c9aa82a6cae6218b3d27b410fa60a82629a22e5873117f2b9186e95a5c98a5eaa4458fa53a824c58662a5c5ad2b158e60f7434aef76f9684fae49891eb13044ce62c32f6530f17a529aa564bd30cd19a935a2a922967a3445f98261b5453982619a26adc461a94689873598c4c5595e6197e879594b4c117e689833158853962bf35c9f36cb721e5fa5ac39486b987292c49498689d64a12b30f4c895afc9fcb5ab0d)) (br 142 (k 8 19 0x5e45a9733d5b4715244ad5b40862388c2a79418fa92dd25a5a9ba52973312a2b892298c343ea1a5098a266dd2d4a4a63234152d5b896b143750f9ea5658af51e206b78e6dd4b53751cbc47dba6292b43e921468d2d4dd2966243d315c5694a54986a6e21aab256ada9e99b752343d379788d29e8bb745cad73a4c54f47d374346e8855bca5989315a52986d37260a0d3656dd5b4a09874921e5fc3513c48dd315492930d29294a1b2fbf9354344c5ba4ad314a61b4dba9374346e92b4dd8aa494986d36d6c126e89aa25442d6a297a842476ba8a5e7d9e852ea2b527ca32bcb7244b130482982a12fd0f4be1a12da89365bdad4da48a6b0abcae4958a55ac511ed5b48e7aa1526820f651d7c48d6e7545c5ba1c2dd6aa0a5b4d26a5bcbe62d5) (k 8 16 0xb9264b12f42a3436e8d12e69ab729a2e5bb2f35455c6893261d24a1a5ea6d456e4f44a94244aab516ac8c1415bd0dba50c879185cb765f290a0cf54529b3548d2d4ad1f27a48e8650d456e0fa4acf4b96ac5c5e9566197227b51173416a9370f143554bf30c344bfa190f295b95a2aa5894287b44c33165e0b543d434d8bf23c9b25cb55b822ad4e2b10dd2d4c336cfa3492268a0455c5b97eb19874394a3582374304bfa58d1aa88b8dec1345ba2b61e8d10f468b76e9742fd6e51a1e752b21a2c194a069a4a549564a1034ca5515156e0fa5895729608b72ad8add252acc3d3201c5a34321e5299a2e95a5a6191f5652ba6adc94cbe0a49d134bca694d556565363e26650d2d5593d452d2269d8af2b4a92c4db27cc3879135f8b0ad4bf30cc8d0e5b311134b57e82d25ab0d)))
(br 104
(br 130 (br 148 (k 6 12 0xb328ab4c8c4f987154344c4dd8fa769f8952e549256dd2cc2cdba53c36864c438945bc96743919438aadc8f88352d6e47d37a18dd2dea250e2a5461f2f0932bd6e4f8a59169dd0d374c6462ee2adf) (br 164 (k 7 16 0xfd23cb12dcd514554686b5a6e5142ce8b432ddbe6aa9a37d4d9ec8c2ddfa6aa9a37cdd5364731131a59312965dd16472f1aa5b8b75acd5536472b0b7a18d50aab78f8d537e6e2b4b79a850eaead376631551c5995e5cac22b562ab92f619fb0f) (br 168 (k 7 12 0xdf354fd25e99a2e4ec9dcf6465fc953763e515414d52f4550f9ba1a990b16a93145d0d6f9314d50f7ea24a0a628aa1e4c51714ac092298c7d0d5b93d23f0d455aa4f46e963315054f435bea9262a7a864f55b50c9dcde4687a1b59) (k 8 20 0x11f45d0f45445d15a69be6aaea7eaa4691e497a3e87a2b890d58fa2e87ae4246fd456daaaa9a354fd0abe3edaa0aca451574bcfd5b976871fab313391a1adf4dc2dcbb40ca73762e8fd34b29faa0a9ba9548d55352f23ea1a5ea6a565362e91adc8faea99a569fa1efd5ccc4aba2a455aa435be7e89da068bd0d5715244d348f152a28f2b722adf2ae8fa5687bf663791433f66247c9f97652e4687a3e8acc55224681a669fcc455d365dc5d0f5c91371256979fa9aa1e4d5798a8dd6d5a32e63e2eab750c2ce862c65ead22e86a46bab7c2a6da5b53d91a568ba1e86b548fa56a2a7e87bf6636909bcc935bc91fb491743d722d3174bd1543c7ea251f0d58aa5e95a3e879fab998d841766196f5752c535575b9725d987174350f98a5759)))) (br 126 (k 7 15 0x9b96a6ec7ef251595b4cd454a6e2c4c3898549ba5cc4ee22e455d4591a6f136a8a92e69b311132d6e2a8c944c5aa2bc8555e6ab2c3c312b8b54dd536630d10d43e62b8afab2a9a5450f47e6b61098c8c354974d4b198a8a9ecdcdd89a4e2bd6587d6498a4e6e8c324a9ba6a95a661f492d62650f526560a955d5ea4c3e4a2bcc391a4f41) (br 134 (k 7 14 0x18269354990af6aaa5590b1516b24bc9f2c65223e92aa429d6e929036f983292768bd66820d246d045bca4a0982a5356d223e92d0447cafa0b546aa4ab1af8304a75b8df3054a58ca6aab504093b3a90a54ade52252549423cadd1a2a28a8eaac87d6555994add32252b30b52bd3b9487b54adc4a56e9914349e52a2a632f5284b8f254adc92a652f58b7429541265295792925eaf35eae355430f) (br 148 (k 7 13 0xad5a68630e6e9713b4bd610da3fad2ab95e9dd0d6edd43c2a2abc7d1745483918b5a771f29d1545dba2c56a55c2d75791a825ad3b6ec7c8fc0c5acaf4ed316ec556e23e8ba2a41c8d86524d75ccaf16ba4ae657b0e1f25) (k 8 17 0x4fd0d55316824ee466ec5c2d258a6b2346aaa2a23c8a9abaab23a08a2aa369224b95a89f2dd3b6eac31f1ba5ac4c3754157ae642c3c2673546935535baa09414d421c8b4ac97599364f94e2655eb109b9aa8257b0e1e5455743e2681d245a65e93a3e595355546a9be60d04609aaa19b93d554a0c9513135b48caaa8929ab69634a9a0866d04359955548a5c792864615e50b55652ca50d061e282810b317247d613eade82996e82ccbb9aa3e9296e61a65651334d06d1fc914b897a0942d5a4c5455e76282a69bb57515334ee3e274dd535554de0635535162a691add898852bcad143a495e89cd460adb413561e0a16a987371ab0f0b740b762b31)))))
(br 148
(br 96
(br 142 (k 7 12 0x989fb492e45c8fb4113350536469fa93cdc5c9124aa4a15f4b86ad42f549a8abe7ec3cbf1325e8bd388b09bf4b4cd362a297aacb14692b4bd154fd730b4d854d95a5e8fd2d335b828cfe5baac99a6c7baf94947e4edd) (br 126 (k 6 13 0x35c5ba924995e2aca92d4af34855946816d9324c46958b7424cb76eafc282db30e92b28774dd9315661d2eae25d5e5ec3d2314316f3b5ac6b4ac5bd2dba5e9871f) (br 134 (k 7 15 0xa916ea744c8992a53b469d87d1a4a5aaad4928b12652a9894e29d7f1534955d043b90a8f84f23e8b9be42add1a036a04fab74999a2a4b51565496a8125c891a5d4a62c0a3452cb55ba4cd253450551d48d27d654cd4c8a1a4e6928c816d8234ee1b52657cc498b026933562dd16e0d2b7498695899a6bafca5a6630d5258d4b4cebe2bd4955ea30f) (br 146 (br 91 (k 5 9 0x48c506469da5e2acbd5ae2e5158b4ee3e95b748f96ac3) (k 8 20 0xc34ec9da3f415dca09b655d4947d864c8dd588c35ea6c6f9868f86ba3eb11365db0c819663ea62abafa344ce460fa5caae8213b4bd1744d564d9675728d6915f5597a8bcfd336e91540d2e48d330dd2c4d21ab0e5edee1e2c4d75faa491a1e5a95d0faa4a6244a34dd558ab2d4696d88fb755d33562149aac8d0f23edd2d57b5122e8788fb74d71b48d0892a91acd5888d2c4cd5e8b1ac5334ed0347db648d374cd1347d8735028dbadb5163e3762a8197f43)) (k 7 14 0x2b41b69aa8379a1a5edd03f89f4343dbb8507d3366e2f5651654bd7b436e95b6116b4be76b1a4e48c8bb74bfa1d54376874f17a504db6e97e172c35066f4914e6f84bded3561c4c2ad5a46a1e5f853eae53cecdf5854344dbb31)))))
(br 92 (k 8 18 0x4ecfe93936df4bc6199a0a62293e30a5e34af551505ba28cb75fd0c5fa866ecc46fc4c2acdb61a8217a991ba711ba8517adfa88990d74c9fcdf3189f57cc32f45ea8c6eafa8537d52374bf2d5030dba8a071fa182c5ba55af42acb550d5ac337d36374c35bc9428351929516f85e97f515ed461bec328cdd4d9334be4e12b5eb74c35bc74518c34c5418a90a4ca4650e5e2964db0d6f0512b24d49264bd8fa4a4b4bd87849a925ea5b0f49c9997ab2a5b1d15758d2f50cb72653edb96652d4f58f4652d63b3a931f61882a7cb72c4ab6e9befd) (br 76 (k 7 16 0x1fa1253f70295468fa20b492bd1f8689f2bd5ac32dcdf11f24d86d722a52af45e95acd08f94e57b0e4a21f2550e925b844c94ad5e9be6d9272a59a143a4a3e57b0cdb3361ab11625690229434ab28eac4815e9665a96edd) (br 72 (k 6 15 0x5b859c35317e95a6f91228698a4a91a3e4c60afd20adf081234833f95e53ab4b754b0c2f4df174ad23d5251b5ca195a5883d956a90ab54c94a5add86bf061ab552cd) (br 68 (k 6 12 0x2fcc3929fa828c386a0419b254150252dc46fa4a429475114a71082ab4df6197f310b52ecbf36cd74788d49d5a374d724698c15be518a2ab2604d255afd1d2ccbd37dfab1) (br 64 (k 6 12 0x5b9fa56b0cdf0df5da86d72f4bf0b72b57e7eb74cd053bf44696aad6196e6f9ae1f5152957a15ac32dd7e1f412e8f929953d20aad6688aadc8fc94ad0bcac325416b2c094abd36c56b35baa9) (br 60 (k 6 11 0x528eb611866d99b410fd1f48d2b586294b72acc35f977310c37e91d3f4bd92a9223a5e8df66c9505328712349b2dd273f55a868694744ad2314b1f7e95abf26cdb13e56b35bab1) (k 8 19 0xa50fa4a9d46f96e1650d3347d174bd928334a25ec94826eac230cbd1a4cda4d44294b75f867494df618df66d042348fbf4df06924e0ab48a24696aad618bb5b9ba27c8d2aca529655b0d7e30cad6bcc42b435ccd468d23a8a41b4ad9182495a8d1b475b49439f904276aa9951a36de46696e569664ab0835e469fc951da491d1b6ad988215fa5b95ac335ccd8684956e7e95ac316ebf35d2a24aa92b414b1f21f2d24caf7e86d2946949d5abf152b736c2346d9295acd6eac425cb512398a1e86c144b96e5aa9414f31255257e9255b89b4b5be56ac5862c42b552c36b8b15e8b10b17e96e22c4b16c6b92b0d7e1a47e96ea514b4ad057e95a5ba3ab106947562bd36dba71))))))))
(br 96
(br 164 (k 8 19 0x9292537cd22ea9b1d0de3f58686ab2b2a2a494c38e8c34cf128d0aaa9d334957e91b542b66ab89aa375653561a494a730c91e74df3563ab103144d2571a8d5f54d87a062546ea1e5b86e98b2537d568d30c3151a3892a5cd344958949d5661b34aca625cd74619d466cd49897250b562a5854d18a509af2b2c2a6c7d3124695ac681a4e8fc963a0a992a5e99aacb730c8fa2a9917d2364a99a3eb1142d514792a3f1d86838b422acdb62c750d7ed04bd) (br 168 (k 8 14 0x10d4dd350ab5e51a228b29aa3a58c946e92b1bb1f4561a9a9fa4356d8e86d2d4953145911f40ede40d0f35de43e98a088b36992a647ea3a4551d6e94359050a772b47d1586a6a1245fa8c6e8fa7f43e4aa935abeabaa68d26a96d534451a4d59294a47d258eae4429625082c66a6aa9b2513337d17b496a50c7515348aecd5595346aa3efd093b9b0242a3e819431d313154486e90a50a3e81c744bd618ed948ed34a55c8589ab255494d295692c5654761b31) (br 172 (k 7 14 0x3142fcaba8add23462df62e40cd78ea1f251278b8d54d503899578785852fa5aba87abca14fc5852f53696a0c0d658ecc42aeb76e8cd347ad2344996e4c8ea1477946b764aaea3a43c12681a04348de8d1264b9461a46f46aa6db6e8a1a045d236bb414748eb566315089d5d3b47662fd) (br 176 (k 7 13 0x43eca9a9fab1294c498950aaa8924a3158d29481a3eb16263a4351d285ab691ba50aa440d5d43e3a8aa4ab91babea3e8798923e92b345c93262d345f9575d1265b9254c8eadd8a8c509558986529426aaa462da46e8f24b8c555a1e50a661a21a62a3e50a6492a562d4bf8fa06b98e9fb41) (br 180 (k 7 18 0x50e2e8ea3e29b5787c94186aea9f4b4fd0f979aa23f574fd0f0ca8699a8eab12a4b96e95b7111f515bab6d04d54764b3106194f13b8b125cca18794a48daa2bd1f8e9575951d37682a6bf4354a5164dda08ad94e6ed0495a625fb55555154d476ca2be7ed04d551555dab42c694b23a6a931b2d04236826a8b3b51e49a5054d2a4a0a9a8d62932355130d) (br 152 (k 7 15 0x2bbad58b2a46c9486c548f9fb3522b65312a6a3e3564a43d4b11ac4d361a8aa3a8922695a4693a3e11b4129452d34d586821b796a4c3a0d5c61d0c7511aa53562a11a3eb1a5e62a62d047514d4688a3a9a5710eb350228ab7960575575ba8691a9aac4d592aa41b6dda09aa374d592821d12d57e8d5535254bcc53f63ab9) (k 8 19 0x16753250d2dcc3492a1a62e44869fa9aa846291f4c93b1ab151644c902589a4932bd031574cc7cafa8657c3e4a9a8515579d93b4995e819574ee2e87a8e8fc952b4ce1a7ede428697b52adb74954c895a2e8fa2a9986a6a09995c35fa8ee2450ca36e89dcad1521e38cbd1f2861a9a8af49d1f03e96379558f20fa4ade51a5fd5ca315757c3e4a2772b4952748d357eaa4bc8cdaa9371d5ba2eadd334c305a668fa28adaa6ee4408a266e043348ab687d1b6faa69a455986753564a47c629ae8fc963ab9)))))))
(br 84 (k 7 17 0x15ad513e5396e3b85096aa1a9b2d176ad175aa5f8bab55436d9bb05095c3d2349d1f6aab225a8fa7ec343cbf3760afd05d6a93b2516e126b52edaa0df28dba42ada23c671c4df1d541968b52161ac50f64348d559ae5d90abf21a4e91a9a9bec32dc574931356a5d8b52ee1a4eb564a21ec537cdb2dc4d4e22cb0cbb354619766ac34619ab1f7e87ea1a44b0cbb37cdd2fe0ab1) (br 80 (k 6 11 0x6ac343165f1d1aa5b9ba5f98a3cbf44b4a0ab255e5ab6c548a9f5aa27e97144a54be3a29e99933524a2d5374c57e82772d1f5aa55c55beb9) (br 92 (k 8 17 0x42b15272dc8fa1f4153496a3e22cdb87a26d509b374c56f89b36cbf51833d44df28c51a6daa37ca33565e12e55d353f4952f30cbf2465fb556f1d12f494dfa0ab2504a196e93afd0f6aa3b1525a6f9ba13689ad52b16e97276a697e4bc8d27296ada570f6a8dd2fcd52be439570f588c511287b5527ac8ab133338972d4ab6f8bf315462ad6f2d16f1f16a55a1e5fabc2e9ab498ebf414396aaf235251d0ff1f7e8a4a3efd978b8a6d5b5b85372e31a7f432568fa46fd1227e962a1aae51a6c5190a30d174baddaa3f5760c6d5294b728c4b976fd5f9ba2474325e2934b56e3a95a7614f2ee5ec38fbf5ae3548ad0db705) (k 8 17 0x28cad62a4e5b91a9ac951d4149aa3a82b7c81a0b431866d98afd11743487c49894bc629226a96a17e453571325b88fd9a85f976d54bcdf30e0a355258ea243c8cab14b727ea8a1f352da9691a629bb4115f1d26a87a3ad5928d51a75865a57c74629ab0f47cad282dd7e853ab656b0c2fce2693760a4151d6148e9ab252b4dd2c93541456b54929ab1d11325b1d43daa6da3e62bf513692769aaa22835749e2e8189b878aed0451b750f86848d3344d8a5ba4f2596975207254bcd58e93b0df62976618ad90e896ac4c4ee26a1a6f254bd271ab231ab0f1123c8b8956c56765a2cc75fb5915d40d0d26aaeab30f50437d8a5bb764a246a3a8325354df1ab43968a1b0cbf3552b4b4dd4350f82847c94a32dcdf3563b49)))))))))))))
  · exact (br 152
(br 100
(br 91
(br 97 (k 6 11 0x911729d2d49712e4ea1437e464ec7b13efb0ee5e52cdf9f93b8ba4c2d896359762fe4699cb4536963da765dc7c1b5151ed3a47d4b4b89d24d4ecb) (br 154 (k 0 0 0x0) (br 92 (k 7 11 0x12b242a1c1d2925f1512e8ac7c40d398e8a327cc76e8ab27c91a69234542fc753afb0b14194d8ea8632c97afc5c3749d4293e47e969ca0733096a146535546588dd1f52e4fb4424ce68aa0623b4b40d154893aa7) (k 8 17 0x9f24ca7a6653a842850353a744f47d4855bb18be9d8b1a4a9e17d3b40d0d07daba7646515818afbed2b4ee3e37cd120d436d07d4286fced4f5091d81d6c4cedace93aa6a1a5a9a349bb8a11435b1283689a712745950a8fa064e9f50d0fb1ba668ba9ea1c8991526520ab9da334b14249c549d94299b7ca911d2cec2c48e2a692b16cbf0353a44539194e9be25e40eee4eec2428de5896c2871737cd19db7629cd112f363b1a2a7a674b276a79a28ba672b1a26f9ed227314e1214298e4ebec639f46ec5d3329c8f5086d0de6fa149d5890d13bd88f67111d4b50a4ea84868e250e54418a16a8a13db452287))))
(br 154
(k 7 17 0x13437cb51e4395e4b12f2c4cf4e22ca326d1122c3695443cb92548939d9e9f4659466fb74588429d0dd389a244d3453a9e13b91a2e8aaacb10f6bf29dbe1c4891f57929d0f53e0ecd0fa108e28fa76a4a9a588a52aca72a54d2aa9ea7596c3)
(br 140
(k 7 14 0xa50a37d96a24d1f8b9a228d212e4639769ea8655d1fa8c5c5cb450b2f06eae4a551ce4c30ab2fcb529d221565f96a53a449629cbb2f8e64384792650aac9747cbf29d9a2149347d86df0afaee9f54cab2ef23ab855aaefb37cb529d2629cb9509234bd4b2ec9fb6e3f0706f4bd1d29c8b08938ad4d14cd4a4f50d345862d451285334f56d47572cb)
(br 84
(k 7 13 0x53432cb3868ba7123e94a468792f27cb123e2edd0ba4b87b22c9325d96598ead11771574b634b1868ba4bc8ba3e86b7dba912722cce225da221a8fb7d07489f48690a2e9ba4bc47b7c68c1d4a871428f9174a52347dbe4552347e0e126a72adaacd05d688e25388f8f54d1043890a5d1642ec344b9f49d658cb435bec3)
(br 161 (br 49 (k 5 12 0x8ba9cdb2ec8aa42b92445393ac317e5d94edf23cb31b65993f37d770707b52986cb) (br 42 (k 5 8 0x5a962599c4731f448e5a2e92d3e9216eae46a9becd) (k 8 20 0x4850f518ba33a4697a0e42996b92ccb5196c313e5a942539625989494abf2cce6196b52ccfa2666dcf54d3752d41d154a5235c88ba9cdb2cd9a13edf252cb619c421ea319d2f41c8532d725996a32d8627cb5284a72ccb125252962599cc599f487a5291ae459b3465b0ce20f1466fa0e658971c485354cb5c8b92ccbb3e99a32d861d0714dcdd345466fa0e65881a8d2f10f519c485354cb5c84fa46b92cce620eb92ccbb3e8b32ed9a14e4eb2cdf618ac2947b43d2948d7e588b122d865989494abf0db5ca8ccb14ac32ccfe3916a598fe21e9345d2329edb5c87b1bce63e8a72cd223550737d9a14a4eb2cb137d8647))) (br 49 (k 6 11 0x1ecb541cdf32c6691dba9be3558d4f6ae37cdda68df9c89d9b67f2ee0e1fd975114da8848aa27fab8539fdbe1565c9fe0e65dec5a94d0ff57a885f94e5aabe7f6f91e14a688e351839976d) (br 42 (k 6 11 0xb97d8fa6894e5ac1c5f96ad517edf32c2cce23e82d4e3071bb2f0e26fd34a30da96a9ad5488df5353906fdb4e2509a2aac1ccb528713542955658b7d9b51) (br 35 (k 7 18 0x1725a8b32d54aa337d0732c225565294e5198e599866596a196bf2c4b32d424d96c338d4429d573f8539fdbe519961fe0f7b1aa6fa0e65843ac29daee6aa0eab36ca332ca731cb330cb517e439625996a619c6a36d) (br 182 (k 7 16 0x14e3d97e5196ad537c59c1cdb32c08f5597edf28d0732d0a2aca32fcb56a8d1284838a26aa4481924488a224da6c2334d13769a1865a9425f94edf28d4d1335996237c3d5ac1c5a962d50c35a942cb388a31b138b7c2c4e266c1cd514a6199ab4d854d0e8a11be97996a50e2cd1be58b0c5630c53a44a50a12248532ca32957e58986599c47351) (k 8 20 0x29c7b0f6bf2d461b7c9da8c18e8fae4b59da463dc1c5a9aa51b6ccb0b12d70241d3928cdf4bd451b9454bd176154a515179f8b32fc66ac4b52766da94c316a29d8643b2f66476522ccb52c44798e870be9798e8aa9459b34c3e7861b7c5d63a1944d2d69a96b5497c1ca3cb8a529ca31223559a1a489528cd3e852b7d3928dbaab31c3ee0eb31bec332c3ead4fe14ab11226694abf25e998db83accb530c50b2c3348912c691f5565f9661baab14ebf2cd226194a5a9fc1e1c49ea3a6ea941963a969f42acc72cd42528e2cd1965a962c30e8711be1fe0e65a945290231cbf36cb338b346f96a58b0c5614a53986df142d528ccb0a32957e588a52c586599c473512ae1ec85839462d4a76f9965d494ac28e91dc69ba9eb7c45d1f66b1a9e9ab57534a33661e94ec389fa9eab31cb53fc1c2d5296190e3fb2ea37b))))))))))
(br 104
(br 106 (k 8 14 0x2bc9130cb11875b32c9da6e1a64695a1a87d64545a15e5fab6a5a9589b2dc8d918a18ad2448d1724c7d2456a26cfd58986892468aa2e1275f564fe10a9e8ea4d17445d23b69f4454af48902ad5b85acb56d1233d27a5d2b536224b16848125eb71624292244c8c9194f2b43c58c85fab922a91a1e2bc2c50ba332e1a26d432167b290b78ba528398f32e3e9ba1e15f7963d2f1864d95f4d2673737e462b45d4de2aa9) (br 97 (k 7 20 0x5255b126a72e407f5bc9f41885208daafd5e2e4ee662be468fadc8b88cc5d1f5bdd43c9174a51f5bd845b95248d72a48b990a1a2e63f4d11a9a9522ae63a42855249347caf5bcbc8908d539125b89b5c8b71b48b528a6a0c87a6e979e552106a529c8921d5e2a52ecb1492e65e9986f27d8f2be4fae55b4bcaf918a1cb4af32e1e4bd434fd332bccb8c84ed6e4dae454b2e3efd) (br 91 (br 92 (k 7 17 0x47d2325c4bd15214553f40c23e9195d8f56eaeba923a1a0e20521a68973744217422a1467650af5cd3f4996654903538a7a869eab71540d4629ca32a48352cbc1d9337daf61d481ba91948e9652936ada7c28ca74294a3aac49eb1a1a9ba968babaa9b41) (k 8 17 0x14256d6c3295a94d248f06f9d8569522c9146e830b395a76a7242286659e449997198ba7610a5095a58b7c8f8189f23e46525198fa6c246b2122469fa79b4a9294952550f24090a2524bab54d46893588ad94eb6d6449126b2a068fc644194ea914e8ad24a4ca5225f15a2e91a5895928683c64a94a494d246fa0c4fa9d227310a2e91a7e9192a6b64648f20d36244a9b69966e9f4a0a52468ab9fa794a56225254d2459d6ca4a848f20ca5a5625a9d2287046a9a96a0cdd47c4b8facb548dd32d1f4552394860d35aba150347c55d3342b2c351ba5d50d0711f6edd632a51228fa464552354ab237549948a524695a0c9e9facb37632af)) (k 8 13 0x9a8cb23ca34de32a511f4d929464a923f3b529ec2a519838a9295be569fb230ad4d972286a329c5a972cb172ad0972829b5a99a58b7d4b171125c88529cb32e48bdd5078c9521becd374a92b445d2947ca76fa6c8f95e5cbf5628714d5a9664a469568a92143ca5252ab5627ea346e9725194d21d962cca72bdbe56853b7ca3234ad26c44952246855c9368fbf5629310d83a6a2252945dbe5195a224b97e9524d8a6a8c4666e539730722e8ab7c4689b5cab54a9f))))
(br 128
(br 91 (k 7 15 0x215625a9421cd2479187392669788659ae4639aa5f8934bc5b2bd865a8bf99c8c99a47071aa5f93e4ed6350e5e9f8fb95a0f1512d99a7e978912a6570d08537d2f3c84fa94c39c8cb24ca15486aa5ecb24c4ea8573171be978c726e7eb1a8b29) (br 97 (k 7 13 0x64c7b27696d0c4a47f4d4a9a1abc57dd427cafa1d5c52d269d95f2f1533914a56a425aa5214e4bc5d2d4550d4a55245d2f4e4f24552948572cb05492ecb136930f3594d62e9b8932c53590a52294ad8ab7c948cb24d122c8db319363492938832ebe7f26d72d5) (k 8 20 0x4ad2948426a54c552943d4b2f0b52c465aecb9054a6acbaba9a5195a9cafc9a92f50b1d4b1727258a8697a0f2309b2a454d459a5c87b23cb16389b2e59687087659ae2c57e8d17e5a8cb2b4bf5c98e28d072d4c758a4c2eca9152b166894972a56397e9f15a4bc5491290d3507658df2a56237d665a9725d8b96b8df0a533521a6972cb5f8164a9668c7510b3a89729b35e72ab02bd52cd569ae1511e55a3fce58e5c9150be3791f1729b0f658a0c552148e0edb15e1bc935f9965a92948c1ee4683a1a8aa535f1176695a86a0e9ca9ba51765c96b9722e57e47894d8b52fce22fccb2d48aa6eda22e83a2b5f6b50d4bd4d112349436d468af14dcba7e948c6b92c491ad43191e94b2c6daee8615a6bafc44b34bb2d6a2d5)))
(br 92
(br 91 (k 8 18 0x9f27e8acac289f6a0cbd3327e4ed4b4fd2f8aa670728a3fa7697c7c3794e99c849586327e672307d475422683797c9742c5c978de4ed774ad4710b237d91d4be2e2974d41d399993d4b51d53682c725e3793b47df64752f8b8adcbd4da0a66dd13e102af16e9a839199c850a44a922aaf6ab6c4b890ced3363d3f4bcb6051438fe9d27c831668aa449da5c9b2a63e56c3b5ec8fa5efb25f3b1ac8ca7e8fa6d0a2929fcbd2325e3fced7b12f50d1fa5897abeb350c3b48cb6bdbec9b49b0c4750a8f89307f7da2e970be4ba15aa0a73b0b75b61afd032528aa5e8f91f4a51d466822832b40d2f29915144a525c9b37849b1c9d2a4978b9074a44ea82a5998499361394a9d1fca925d86cb) (br 126 (k 7 16 0x23a9795a52beca7156b515653a7c95a76559264fd33c9a5e2ad2f8790f838b15e6421f693205a18f8ab1f6bf2bc5fcce46d51564fa9e53b74bc89f7d852a4e9e5ab1c54d3b499334ed56cb12e23f4b4fd5350cfb14b2cd63d085b0d4fbc794b50d172f4ed264bc65a5e4dc7c97a3e42997191971d52896c3d43465214ecfbac85f92931c9b2c4ee5550b572aea1a7a295632d4eca5967abc7e46c3) (br 140 (k 5 9 0x36c4bd399eada10ea54e99acb0c34ccab335968518e5d9566599a32d3d335b707) (k 8 19 0xbaa9ad5176455ab570af6aa146a97643e8e0eecd6d833b6c9363c1c1bcdb6aa0e6e98ea322a3549345cc38f89345cc38795ecb4e43549327df613efbcd907bd8963552f2d8d54592f48eb655d2f61893284a72470729a9ca8db643c9db6d962ec5da2ad52148ba2b3912343db65298f071b661a52879338bb2c6d94a58a8d375f1865d93323e1dcaf918cd564814f4ad8ad5c918ba94a2b7514daa0ba56a9abab54bf375461871f4a42948b2ad7e4bc5c57c557565865b0cdd3344553db6b565e26ed519d2f1ab6932ca34cc52cad239c887a2ad51b6cd294cb83aa49ba0636cd528c15c9d57d4d52a666a9b6cb8ba5e4dd03969172c6562b2ad37652176db3546e98631ac6421ab1522adb3360e196979aac322f5951e1e36caf2521fd5a9cb0c2ed296a8bb6194ab545c8b95e851f72f1b666c1e4743))))
(br 84
(k 8 20 0x934d49b7e95aa4a6ec31865bb2cdd3345bb54db1aa6585bccdbea198632ccd30e5f0d27a1aaad346fd4f506668fd9ba92335bb23191524a761899b0cab658b5335aa30e5f0f0d54bd5a2b4d5669bb1508b9162256aa51564994a9b658819172d596a537c37d56af5f8ce8fa2ea7a86b7c214af5bcbcad96f4303aaaa7ab691a33a9d714b286b2c86ce44d94e4bca74995e6443edb49b8f94365bf586018a24dd104a1bab2c4d49327eea24b7d07186839b6714e59b19534166539c46aa259a5b97621e53bf4df22586274fd2dd0d5f8df4e4fd2eca32ddbab1)
(br 140
(k 6 12 0x41d6e57926cb2fcd710723cb763899a2e97e7439936b1e0d356588b8e657a6acb5f8fd41daea537c4bd965f91a03c9842513515a0b2d075293e32db6cd)
(br 88 (br 110 (k 5 10 0x4a448afca8a3a90a5f3919a46ab4bb122fd2dca3) (br 68 (k 6 11 0x37c14a8e9c456e4655bf5bebf1366b8919269b2456a1c4915fb549188ba87793888bb7c7b23d3941d369a91acd03da4ca526dbe3191ac3) (br 80 (k 6 13 0x8390a56b34df2d4c72fc1beb524b543ed5e4d9be5d97eb71aa569665f98e690df4bd9a50dae790b73f58e4d9aa6b89988abcd459b39) (br 134 (k 5 11 0x9b50c61adca18a2a662cb0cbf3556f391a441d2f669396b9e46a8b758e5e29cc33368729) (br 50 (k 6 10 0x2ca523ca4466976349ae5353961a6c6194394a3431d9a6197e6a8c730c9b348c335cc73c95150c5fade722fcd54765271) (br 44 (k 6 11 0xc7334d54a450d512de9231cd7336723f65281e148e8c337cbf355fa40d9a3519a334c3a48d5348d731cd594a724d12681a1e9486940f224e5039b9391a503ad943545352dc5ba449b4b481b3692ad) (k 8 17 0x3ac322e90b1cd733410c2dcc78516e8f10fcea3a66cfc934908329d866b907669e41e5fa8eca463a6a7ea3a6905ab7d89619ae6684f98c8f4fc669e52b4851d18e5f99a6a8e6921866abf54d474d36d0398ba420d7469363892692214a4c7d0f9489c96cbb37c2dd866fa144db5c42b35033c8c33f49b34ab4354bf4e4c38ea9a186794a53937cbf355fa41d393559a2448fa0649a6cb7568d4318b747a7e1a88e99b6d6144dbf4f20d57ea9a8edb4d223652290c77ea3a4e95a2da490d4918d2ad0e69223e81ab4299487eab44194f170d52b5551d9c9041768d2de9215aa4b0cdf35c41cf2cd354e230cd531c2b5862bdaa71348b72b4df35cd5474cd94822b36724d))))))) (k 6 12 0x13320596af29cd72d4b32ec4e549639965a97eb71aeab1962dccb2d4b22a27ead4ab2fcd213a3aaaafd43672d5))))))))
(br 142
(br 100
(br 140 (k 8 16 0x14663ce495d142665e65a0e32d03525659c91740d1f4a545b087d16e51a5499224b519697a0ea5196c3334e21c4c333462294a72dc3ead4c3511be83903272bad450e4e6c25ca044cb3ac4b82d8aea27ecccf54b525b1978dd149d89332f25eb75d6a24bd5151503b08a5c7d5948d371bf3f83a445592a4f94e38976545614c85991e4ba1c915185992e871393e9ccb9245615b8a5ac72f47d2314f3d4dd3f8386ca94b941d96a1) (br 91 (k 8 16 0x1c4854e4b558829ce2c316499a88c390d2437cd8b2a94bec7d94eb323cb5a4a429103885291a8a72949f44b9465a9021036950f394a5621456956d979459da7b491beb0a67294884992f3b364cb90c34908b1a76fb29e9213923df653933492936d1214e60e59d844bc350e1f653933494e4b28db0d2a90743453a2e998f691398356a33d1664b8f6af8292ad479eac339151b0c84faa127294951909219d951254a8a05211394297a4aa84b143961184a1524509513ec84b11b8a12c482484b1258586528aaa28fa9295272a4a84b12a881484b12f83ea84bd2c4e6dd2c25867a3ec539397d932a11f653ac44e60e2fa9a599bacbd86921666ed84b145652584fb41da5061a699683db642b9) (k 7 12 0x6069294a453910d4f5b19c848e0692a12d29693b4dd3d45e72ac91b94d8441cfe41dbabcada20e94b763e2544d16465146b08a72d5aa65a722ccb5839c41943566922a125e9fa725fb76921fd7322ebd32cc74cc97a72a69bad91426ed2430e9231d339c98e7b51)))
(br 108 (br 140 (k 7 15 0x45d7a7128435c915e95e599565096a5ccbcc327aa4aa2142a0ae4a8ae2a0af672b7142a0aa24de723765ecb1712455145af22b72f4ad4e27e94dc4910bf5e996528fb519984291a4e9237112252d45862cd3f4de82fd14e5995e5a99629cb55b8b5272c4883412457b07) (br 126 (k 5 12 0x6397ea130c25b494cee2b499194af29c86ad254258902b9) (br 70 (k 6 12 0x90ab24bca4aef1b41d621c56a31ccb4c9130d1327d1966b97ea10a15b94e4c8a4c7d3746d075e8b728caf2ac996597edd) (k 8 16 0x31e919c4a520e916042bdaaa11726ea7b411074e4591954d16a1aab52cd42719e83fcbccb41dba2440fe7d2bdaaa693f35e0eb52c61b510a14f47b434a4a7a869bacb23ed65190d4dd3d2e4dda689f24c4094290a82a8b6c37682a8cec6ec8e0e2e47d284dd18691cf50d8d95143430ea33d626729b1663e82ce4379959298f8a88ba81184912829cae4a8a525c9c67a29c5c4b8e25a5606724bc6d296a2356833d27a90a5f2b27ac2c7c59a5e4bcd59edb542504a74acaf2829120e4ba4659855acca159d4e61ae69229d4f5056d27691d9c50932a8881aca522654da0cf4a09634914f2fe362be9a97cac83a5ea4a531f6e84093920642ac9f4551cc9b2bc5797e25c9b61ac4a4a5250a4420461a8eb19c9335ee42ac871c4a74419ba22f514859661a64a8a52aca42484fa5f95e61ad61ab7)))) (br 140 (k 8 16 0x2f44e57a83996dd3344ad2a669ba32984545862f54a2d5ae2a2bd6e8bd669c46b9861e5390c49e96e659c47d5e8955a8bd6e99b4117a5a883af4b320e4796ea56397e2dc545fabd20e8ba3f614e5b623ec1a56978754f70aada945ac1c52a5d964bc5454a4bb2c97a7f0766a8421559658cb1e57a6f9ae5a8c718ebd35cbf0fd52b2c6b996b5509ba811393f4cb5e8dd528c3374cd308b5374cd2c29c996c3388bd3750214a5ab2c5ab5cbf19683932cd50a24374cd4c8cd839465b88f274b52accd29cb76f8c37e97e9109ccbec2509392849151a8230c61ce56e4e47da82c72ec97a727da46d714edd17a4f93255b360e5844ad1f4dec2b8b5c9129248ac2c37e8389031f41d4156c5a94a4ba8596b9) (k 8 16 0x9b354839ab511be6aadc5d93b6244b57a6ad25fa468a094e5a933493ed6e52559a892f32edaa104e4596197e63adc5f9366bdb55158c34b69395baa258922dd2f2a7a9216f0756c8398c83d85492c2a0cdc5b9033d16e71af8b0ab69ba92285619ed7d360bd50adc50a6cbcd0712186b15c450d249bd85fa32d3927e59adb073eca3a465e4b39588aa72c736cbf30d7b7dadc4fd072cd5648cb3639496a99625d2361bf642b91669f8d54be1a19a9ca1b512ecbf2ddba7e890b2d1b13651a5e8d9975f0d5959ba2972b51ec232cd54bd3fa4a3e245419eadc2972b43ec25e63e0cbb0a966e9f84858663acd3fa4bf57329))))
(br 107
(br 140 (br 109 (k 6 11 0x2e440d3e3f969515155de3e47c6cab27e506422d5793ed43918894066b070bd4c912669455093d5157251ce446d075e90763986fd) (k 8 15 0x4860e8f93995a4c5ea7aa3a860b9bba64fb9c85ea3cbf8d8996fc8c9b9062950e6f8af3783791ea528c2ed4a7b14e51a1c2ed4a8db6850af4c7344b928d63498a12bd572025ca6e297515953d24301b6af43ed7b8b166b4a0e9f87d334a8a7a80af6db814c85ea9cb52e46facca32bc599064794e5195e99bbcbc23e50b456a28c853f55e5999a5f8fd22ca35c89fa8e7d8fb91c1c8f9f6fd246df14a59a0e2d4df91c6c399475dd23a586d526362eefb37f16b1cbd7a9f19a2f4b52ec5c9669997897ae4bf2d5462e4a727ea3cdc5c9772f7e95352d3f2db2f83846a8491af4992d5beab1b247ca58c2399761cc6147eef2f4c9212ee1f65f1b4285ea66724fc598b952cbcfb46dfa47c3c8cabd405bec3)) (br 92 (k 8 18 0x2d5aa4ca92569b32343c87ca51f09f1be769190747c37c6d236d8d519c68ab49961880a4648e368f9154b52325e42d51216ac1c6725283a5e8f86f2ec5d534a12d49790a64c7431b29c84ed47b0a8b2150451d234575a4ef3aa289dd8545c692f4ed4596ca4d90b1a4d4729682a28918866194aad94b442f4cd57676274cd536eea2d268611590a8343366f622a52d0cd91b691c86da712ac1876124481949426895b41cb31f6c3af283966ab13b47d2e83b54c3908d55ad2f12ec32963658471204a13461efd) (br 104 (br 106 (k 6 16 0x1368f9422ec47e46a390244a5e769783b9428f9e5294fad4a7097919029793e23576ad16a4fabc9314e4f87f22d5ac3091afb43a2b022a32340541436da0e32d2a8568f72321c9327d36b1) (br 97 (k 6 10 0x852ec266da48e862ecb19a93d43458d252142c6c45692b0ab290a52525298d88d4d65ead0952ecad8d9f6878b32ee3efd) (k 8 20 0x12946acc48d2f8d91f48dbe51a0eb50c64a4e23fabc2ce52b0932acab4435218391f574cd6f846edaa788248e8a52cb43c90aad14a6d126cd1be3d90a4785db7c99516428792143e0e21f238d98ca2926b0a02a092351d7d4b6423909798e463792647a190d1234b692a0a5287d0ebe33424637d0ce242cb4aa10aa69345b44d55692a8a52cd12e3990e4093242ab4b090a669566a21a50e367b51c4ee3e95a5287a8e871326ca0294c8c23e468690a56a4d1a21f494a4972ec4fc6c8fabedf28d36b1))) (br 108 (k 6 8 0x40486ac4bf2acb510d979434d6364f50d4292947c71555fac325e83a5a41e464b5398d8a8d15592449cc06922db1b4d67abd) (k 8 19 0x48d1b154954b686468e21376d145a1a8e7117b5190a6a9cd248d8e21a58126c44ac2aacd64233a96d251a9cab49491b0d0e22245e95a991fb3926b59b081a89a8a92ac2afa3695a96d0c97db436eda96d4431cbb6da5e37a8efda48bd3544d57a5db7d4f29eaaa14f4334bd53e769089941e4696850a5ea0c6c7f1363fc353f4f5150d55367a97c8c28692448f2624a337d3626c792250ab0cb521b6891a36978bbab29dbed415753e46d4ebd2368793b91ac42648546d7ab3246b525e4daec8da5e29cbb6a8a4a5b1b4bd156fb0e8627eb4aaeae99a9ea9a266732343c57c552d22b2f15d5ad2d2d64653d2f8ac1cdfaf89cc54a1a5e55d3b9c92f8ac8d0d0d55ec852da894917a5ac852d4a4a498152c7da15399785ad32bd2babb2c444ad60f230bd2ccc7839466f8bd50c566b01)))))
(br 102
(br 104
(k 8 13 0x12f45c93276838994a447ac719978df21c574be4637d26af196a92462471b2852643acca89293f936ad11a548af29cb3388bb3d90d4a50a22ea72ec9ab1e361269d9371f15e9da532345dbe13749405295685248da2a772358491c060eb11665495e568994ed514a4839772bd3ba198c4c906569be9b2a5629f0a997ade53a764b96f3792d55e1e13f1f1765294f2f2bd3243494a331b4293b3ec7d9323cd0d4d23e4990a9b202710f2a95688ca1e8d0ca469063b92ea910f1b52e1bceea510a4cabc26e2a52ab596c3)
(br 140
(br 172 (k 7 13 0xc92a45fa84af97e4f9868514237ade992468f091accaf4554254932405865e841942ab25c50aa4c4afca730d92df137a8a825c84dcc226aa2a52569ba2497455422d26eccd411e5612e52980b2c51ca8abc4fe3c5595f6b13e57d4e669f94b2e2aeb1f9b54e6e2aab0a866b07) (br 182 (k 8 20 0x12264dd59d1936111f3eea29aa829915e6397259992619c431cc3ab97ace8b327cab30e927b0bb27d925087dd45354ca14429524c8b96d961214995e9871b15e558c32f4e22c2a293326681a2f47515414dea2bca949745542144499b64ba2aa14485297a71674995494746d17515414ae025cb2c2cd424884496643a46a15e95226a711259d26586152ab80821d42ab25cc31c4bf0eaa92669ba9d92df054aea64d46665d551aaa8a36e7e5e66e5866b07) (br 187 (k 6 11 0x4ac599872f1871b0de2ad3261b2c8b93e5ad351bd8664b7ca3ad6af9b68fa5f0709f2bc9930c4f98653b25016f92330e361124ba8450a53012e596203394d60f45) (br 192 (k 6 16 0x37d070fb264c9404b98a947ad9ba9fa0f5712b3fa7e83dec4cda48d8992e59683b1c979558da0e9109fa85016f9238d8b9659374d60f45) (br 197 (k 6 9 0xaa3897361292b892fb0a848b9563ed4a6d987012aaa4a4499a735114241d1b4fd294ae0241ea251d034fd1f4aec345) (br 202 (k 6 12 0x64a02df2b691c6c4c9726eb2ca8a030717347e5e4bc455424e5524caac549328fb0cc96f941406362a4531ba86a64df1128fb0d9651cdb4be0f63) (k 8 19 0xdb45d231325c94283a46af32465b0ca08a1404a8a64712147b97985265153755b8d855682c4a2e97aac9927cb592637a6ac31565492e5f986c96f961645515045a54a6eab73337c549414cb0d962a7474bcdb83d8ca09228097241c4fce51b37d0e404c92f88db6cc9398db48d5e504505323890a3dcbc54532a0986cb13e47d8697a2edf1b65065f1b41ec7c70db1f6a5252a9809726493245d535095548852dd50d694bda535d4d4bab6355a0ef4b487b978c336e364bc6ed0486a3ec3659335a4809b4a0a45be4be0e0c364a02df2471b1012e6b66eb2c5ad42a889f626c280c1e8bb328241ea22bcc38088f8f72f11f6193eafa2e97b7c97c6cb8a0250972cb41ec7a905ca84914c8fb30e3622e4caacc31864bb25be5446eab73337cc36592f8384fa8483d444fb1261d8461c068b9f)))))))
(br 100 (k 7 13 0x735dcc34ec195226ea1a26485509fc8b89d454b15c686b08869567f40ce4598b330e86186b0d0e727111bc8ac2aa8bc93a8a8aaa1112b11458da0e4c8b14554271a4cd49cada6e949ac88da84fa4b5695661aa913b2daa2d264651561968712cca93763e8bd44a88dd9a9523e8a98697329) (br 128 (br 168 (k 5 8 0x2b5524fcc79ccbc54a669cc5c9da5e15242db65a9cab323065cb6670d) (br 84 (k 7 17 0x45d152b6c2cbc97a2f4325e46d17c4d3c4ad176595a839bf7b25e8aa2e32cdf2b69e4552f45fa35f22a95a5e8b88bb2cdf41cada7ecca0a1a91a5a9cea495a2a86a524351545e9f9f12948f124a6eace89b2c67256e549c91b2450f4ce9f8b25aa6a738125e95a2e30cdba7ddc1fd96839be0f644b0d5b3b20e43e821c5754ae1a17e24e24359692d5355b6d) (k 8 18 0xd521543492c5591e497a8a6265a890819ca9a6193e126bf13e3cb0caf6a9176fa0e6586fa5e5d41ccb1974d15ed52151a15ed5186df32c58a34aa354df32c2cd1258942c29028d318792c497a4658d243f9f686a248ba3691ea496a1aa0e257922e91ce4e35f21e196c324c61a7cbd93f3b8d92d8a93353d398b856a775f41e4641d375855b2368bd3d8b22e2c5299de048aa47770c38da1e8ba5345e78489774fa771b25b1545c9c8e25691e83c8f820c34fa771b43d294551748f6648d2d4a74a4549dc6d172b323cb91b455294b523c4945535414fd151125ccb496aab23b6a6c32e5e4ed4f5dd635662a958a7cb5594ed394ae1a0c6a2957bba7c6fcec47a9e4fb6c4ed1224d62c38d832e72a6a8b334ed2b169a2a832f8b86ec6e524e5494a494d6494ddc96db64743))) (k 6 11 0x4d49ba1e8fb7491a6e87a3ead1370d16212681a44815e55a3e883524a732e1a293412c5baa90b6a2a6645cfe48d1545d36c49522368aa47432a652252d51c4cba0adab9)))))
(br 97
(br 162
(br 145 (k 7 13 0x37d224caa290d244aa724c897a86d9a8cf426d326c939324d9908a194aaba65753f4d9a8c64ad0d92ab2930319488b746642b929a9b87311264aec97a886d234992b69212f43555494de42297432869ea1f1b55d5d9493d15e8fa8699a7efd46e32d113768ab62dcfdaa8992e4c95a6da16e9c88d255be37d4b4e4d156d0e92524df3247eca63eb1) (br 173 (k 7 17 0x5ad8f4646fcb44f96e364c9565395057b4dca0cd6be57d415ecfd4dd354853dc78c09be5dcb5572f4d9b59394d53dbbc6d3f2726fa9686a5b330df4fe4299cec2f66a9f87d3ed435550d9da7a172fb4365a37e6717) (br 166 (k 6 12 0x16f5863e86a1f5110d4dda3412de6f99721242b9090a655952da25cab445e5e87a669a8bb37e429691b9bc0539) (br 159 (k 5 8 0xae9765bcbc948b990a1ed517694ab487adefd1929d962df) (br 89 (k 6 14 0x25a9a93d97a86366ef1b485190df8d8df8cccc7e95a5de3652e5e6fc7c8da8652d6f50d5a7ec3d3708fdde3687a6652d215765e465be9bebc524d94b4bd5de3637e329091b4bcdf8f8fd87a6fa1) (br 82 (k 8 20 0x80a9e9ca831b3eca8cbd352372d27aaaca480c3c68ac2a0c7c80a82ac9329c9930d1358fa2f1906cc053d9c94f9aa6650e5e364bd94a1e324af86868ca4d9585418f9333ecaba871f45e3377139506367da6a97a5a4f55594a1e365418f9393261a32d393f63232cdf1b237d965ec6c5eca46595f0d43c5d9bea0c7c8ba3f19bbf2c80a72a090194a1e405392c4c986868ca4d93263e345418cef4a889daaf1b43d334d487cb60264864c6db24053d5549ac7d0f949294d5174ce33af202a7a5e999399ea5a94a1e2a29aca5615063e405514e4b13261a45d338ce8537) (k 8 19 0x29294bf4cb37e76a9a871f1971752c1fcdf65961465418fc6c8dc3c0ca8d26d7b5b51980aa264962355a2232df5bd222929aa5b1b26b0f15f8da5a949f73b04fc6d6e54541659fa6fc7d2e4648f912d11a294a326cd4541032d7d515b51944c044ba44b121896c6c96c5d0f1fa4c9bf1f2726f95a8ca24a22dd3536c47d0d5ba6a6d992551be8faa61971f4b4fb9da1e6f56424c8cd64db8096268a24be345414a53929256ac42ed398da1a8b9b70136887adf4354c8fcec6fa728ca24f769)))))))
(br 157
(br 134 (k 7 16 0x11b4e5293ed17141564b18da66a8a3e96943949332c4c79c992a50a19bcc39b63b98e5f2bac39fc5b952a1b1e278eebf2daa1a7e36486662dca950e5e505395462e099324bbb6c85415263f4d0c96a8955356e9c890d25555b65f3f2666592197a2f5b) (br 143 (k 7 12 0x12b516cac25697268cf45753d688a4b46a31527a24465a6aa1b4551b495127c576376754eee3f6469fca44fdb258972294b4b1aba9ab155353f68d040b736db49d648fd535a222a3ea7ed15688ad0d3f2dc4bbf57321) (br 144 (k 7 13 0x37d2fad9f4add9c6b1af61ede6f97e2e457c04d1918bf8b8a9e1d7397d0cb38bf1014ba9b1b4be874f2ce2fd234be874916fa19499ca5e31e9796c5790d635b84ba46b9286d1173497ebec64a6a3551b37e46324b93ee2b37) (k 8 20 0x1b25911d6e26cfa55552b6a870114d2de6dddd85a18bbd0cfa536ab41282aa913494d4405412c4c9b49b2a698f39068d45499e94346d4b4d6022beab95e5fadf019cc8c5349cc6e02a0cccb3a7a9b939a1a9a151a1943a6a37015653991cb4a6cbc5554a53d554baee2cedba95994d585a1825d52d29faa1d3c9aafcdf4be7aa493d1a2a8d0d49287572af3737e469fca49b8fba49371325bc8c56549a18fa6254daac6ca9cbe02286a4aab1b4be824b4a1af2a0aaa7d8ad9ba5a97c048dd65495c89aa9236985b4c06725543eda379524a1a92c0ae6520fb68d45594a53964c547d84bda2fb55543a88a1cf497a86d12c4fba0a725556d585394f45dd6d9ea829c9f49e91b6713959d695ddbe4fd0c9c9398acd4a8a872f1515767a9aa73330fb2ff3ed7b1eb7c8e0317))))
(br 172
(br 104 (k 7 15 0x579969bc65294b4fb2feb78b4a3335505334a52daf95727a9bd3d6f2d26fb5894b64cbbbc6d0d196569664a557526369fa4296c3c15eb7a1899cf52da684fd5d494b46f15b7f2af6f2ae96c3e364f5214b55b6a86ccf52127f1950d5b7ec8c90a666c935505338da5a5699717) (k 8 19 0x485292a42dc32d3ab697a7ed0e422891750d22a09234866eb906c996deada5e9fb216468628922a09214a54157ca99b9f45ca2a0b950e461f47b296368bb6455e369ba1f2948aa2a0cf420cb332d6a529123e8ca242852c2fd2c290a82b732d723f45b9fb8113f99a6f41113711be65d4552112df2431b32d93191229caa2a0a428ca530d0b95550d26f619488a88e44d0cb73f642a8ab43e97a5296a0855a32cb51398d996bd22ad50baad4489916a44b2d4916a6a9dc195328caf48213265af44353544ad444ab492294bd11aad2889d132a51966aaf4b220c652b46591b32d7a6a87f56a24c2264cb37cd513a5d98e4dab4d2294ad3c8a1ab45babc94a82931aa529dc4c9156aaf52222ad52871b136a1ab44cd36cb18d192dd722731b52d3743d0d0b79ca6b2323665c5db301))
(br 182
(k 8 19 0x555432e4c98aa832f3ed0d45c27ea5acab0aa38b504429fb550b716e963dab655acd0d979f71927a2c2a0c666b1b06fcfd6956e32a191b86a1e4662f330df4bccb8ca1e4662b3727aaa9154d6922caafcf5551669fa2b7158497aca8ba9299a6f518cc7c5789131caf3984d6df4d3085267e44e4cb2d6c9aa674d429374ff0256d3f5d92e16ed146456ae4c98ac844bd354dd1543c87b469221e9b85eacc898dd25356c92d4fd2f4d51747d0da084b9128aae45cab48db446dd255b1fa8d839ace5efb27f370d95b9926fc364222b2f4848da1a8aa1f2d4ce034f)
(br 187
(k 8 18 0x7e8b35b9966fc654d33f2115f63d6f27db24057a65847abc6cabbec8ca433f23235a1aa198f16d732f4af599194850d63a7f2f25e99a424be1aa4c3c4d54d8d8d6d5a925d9f650d4d4cd2f4d5ab5244bdacfb59b46c788ccf54d4846fcd46fa4333a9ace0f61ed2e879776b3ee7f1f1f6868fb4657a6ca3f170a1abb290aba949794cf54d17194d05398d94b46e1a50e429a91b1672199a7e21b29455218792f484a1cd62e55d3f26a9fb450d27eabca450d72d19fa9ac8465a66b9ad67dd443eed6c199699d263f4f)
(br 192
(k 8 18 0x13d4e5213ed532831f45c4a5398d93d4d5518fa6e87a2ea9a9496a7a9aa729b9015853952d344e52f8da2e90a6f5b16e6f9414f4569715052f9eca5398d8db4bd35908a0a42952e44bd5f6de36a0b06a5aa7498fa6e10d536be9bc6e1eb322f3f129346be6491f3ed835ad7b5b91aa8a6b1529ead94d5cd5b53c2ce3294a2b3d4365e53d5b7d85a55b8ca9e86cbd4d4f53529eb3a5e86ca497a584c9b25bc653d9f8b34fd5b166adaab2f4a448a526897264c548ca6b219b9352cd3f53486a6f2f455218791952d491928cad2b0a933d0df5990f4862b3727a27a86954869738d5cd664f6d3292333f8f93f21b2f47c80cd62f63)
(br 197
(k 8 19 0x4065a9e8a92f6731b2a64f59b1672f8dca497a53154d497c8490a37434fc54d2f4d53fa493f4d6422a6a5116a9b06974fe531f2965ae370f14354e7290c5c4851b47e5ecdccc2025c9929cc5529979571554d54a3d9615cd668aab72f8ca1a2327ea1b2f909f62735f14b1ed2156d664fcbe861a2b8ac31950d214367e14ab0cf5155345ed25212428ca933550c68d6754ed24bca46bc5bafcfbb5a6ac7aa73f8f93d455214d53f50ca1cbe1e243392026ca3f358b8b30af5993e63a7f2f69c4065e90e3d9b2d259a9a9fd4c90c5e6763)
(br 202
(k 8 17 0x12147d171398da6a94a1e4a5414d63e4b51f86a944065aa5a9246e529ca6a9ba5c9ba862b4d1324b98f8b93454990a1e4bd3946cad37e1a43d214375e46cad4e4dfd093952497c8490a8268c350fb4acc3ed538fa1a99a1e2de2f3f17264921505491b58d4b5a22e53956896a37434be03151418d8fb8ba1b5b1739491b47cb9cdc8d8f6b59572f2a2a4a1a9ca438516b97a6e54521c2ebc8da3e87a666147b5acab97e85664e53510f94aa299a72a0a6aa51a2a49b44be729aa82a49eca0a9290a6a4be72b326a9ca5ed24a50d43cfb09bafeabca5494d6d6c7b071f15b170bd8ca1b2f9f88d9359bc04aeb441f5a2569736117aaed245eb1a46abb191512b54968a425c9931f8a9372cd3f434aab3a8aa8686cbcdb25e86c5eb763)
(br 207
(br 177 (k 8 17 0x4a5355a486c844f62a94ad2adc044a5a22f6424555b5a52980897a726facc9725f3f202c1d346dd6c4d602949929094d68c54d20fb0114490a02d911a4ab44c92c45a2cc89153154fd5b14d4fed6454de4fd33c78d1485019a9015c5216d9926920847ccb3e9ec589946895264c54bd2aea447e7e9e93f998db4fe6e29b1b16cab97ab64654927e4ba2b295344bc877a910cb46da2589921f4896c897add1b2f6c7aa66db2ca8bf6325c4c9364b19c92f3ed3346d0f43499c5d2980a9417e7e9ea9aad9292af3d4e54d52854c650148539599394b848ca4c94e4d14048cc862ab9) (k 7 13 0x4046ca425492968a024fcade0cbd1931534ea421b494869a4ba7e46cc91bf21598c94062aad90f435154a464c848ac077a911394853f56d1256d2e43d214e56625f5f237432a62ab90a760cbd55d3f456526c86fc6d5143d35455178091b43672a5))
(br 212 (br 177 (k 8 18 0x71252d11925ec8468a434117a8aad2adc049c8c9c6c8dcbd3920258b7d66273694b897a2e7b6658319541a68ad3f458b7e7e2872f36d17ad854c05414a521324a6b462a690d25ac792ee022895158521405b22dca92528aab5a21c592325622d095688992d4bd6c941549126485992e5053d9fa2aa6dac47f1a5e9129fcd49fa2a6f1b290b6cc9349043899290a82589a27e8b52244cb4468a82a9324fa5513f4b95b2428fadc5ea6566449014862a2c25b9a24c962b356d4d7eae44a51543d964651557919197014a57a465172f5b20f6c1a7e5eca4d91a3198fa94a8a1e5465e1159ba7f198f85bacc59e947b1568537c891669707edacfb54e3e87a5f3f293159496f2244bf26ada9a8545457a5e422a2a4a82a6ab69f94152912a923e8bb7e6691) (k 8 16 0x2a541152d140437d664b9835069a37e7e45eb63262a69166a68b72a62aaf20268952648971beb34fd5b454c934864689925053954a02588b46c932a09a25499237cab17444a7e8a9bc80a42aacd4809637d36cc9349042a5a286a7a8090d4f501349541bea915e5ea66025891746d1f68992404b16ca94a0a722027f27271a184b9675f0853f92f434d8639b31b485174fc8ac7d335b9014e5524e5fab92865b9214547dade5e5bd4b4557b57ca0aa5438d844d34a1c555b6a8c9504a9405be3454148529295fa91)) (br 92 (br 217 (k 7 15 0x4cc4dd398da5e8ba1e8fa675f624b8a829ca02a912d4053d8da5e8fa7e99adc7da364e6ea47d3f6da67430b194ac290a72fd1668f95f5ad174be864bf12354a1ab51b32d894d9174cef650501549213ed3f4cd1747d6e46d2f2fac6aba47e7ab732e3225e90a72b3295fb63) (k 8 16 0x16b63d8345c63e3665939354ad32cff5f272b59294e592bea666dd0c68929536e236ccba0a7280aa44f5438da424b62e242b3534a54563e9f93f99adc878b343d1f5a53f9492f63e429cbf44e5294f636979374053d4e53f43d2f8a9333ee2e0bd59a7f29535158f8b5a2e97d0c8a97638dee424555b11f2f65e504bd9ca6448afac68d94ceba4bd399eadc8fb2e320d1586322c65290a72b327258a95fb63236599414e501549894cd7b5b8b5a5e992737536d33a190f12e2fc85397e91f4dd3d1366596f7b11f8bad64ce5f4308f97b2f4e5325f53d5b997191214e5662c54afdb1f1c4a53d8da5e4e52f8aa2e8f86dd0c2de2a5ddee4225e9ca64c6afaaeadccb8c8978b7949629ca42b356d4d295fa4b53f4dd2f12e59a7f2912264c542ded632ebea9a5f494e497a2e8ac04bda872121e94a429cbf69fbd)) (br 82 (br 217 (k 6 14 0x12936446e52a8b4464c34ad2528bace87a1b01157113518c9926c92226aba9b248c66822babe97a489fb19366c2589174bcabc6ccb688cb2bd1f8695a2ae94c6c65c651517a6cc5e0363) (k 8 18 0x71226a31905e9c6337123286d0412b194348954a4428665c7d3f4557355e522dcabc6c4bb2e3229b57a0b4494a9a86a829cac4948cb8ca72c9091122958c8513e897cf55d2354d68912d926e999398da1a23697d5cbd3662e15eb732e325cd5794c04624979968daaf296890d55494932d1a088da1b29505629c868b2d1b37d0d4e59221e8db444ca54896c897c6d2915f0d43d1780d3c948916c84dd2e53b2c99add1b688c9868d14e55a4350f45e022872f4ccfb2d6c7a5f1b2870f12f809a27da331712f6595f0d097aa69fca5a2589921f4896c93d4d5154fe331fb1f1c8c95a86a9a55535252abda54d6893d5554d4896222b3d46555436822c6724dd3516e65c652980855e52d12c4c91a2aa92a44b65392369ba1e9aa2e8ac069fbd)) (k 8 16 0x4cd374d4a78e22b4769b90665ca4649b321232909b22cc8d2a5a3411194d5124b90f4854f8a8ad37cb759a470111b37cafd0d2f1bf695992e47d174be7e465293262a4057d36e9a37c68a422367dadc9964acc8922f3f2434d242be993154069e919434fca0a532f13fa4a86978a9d26531f233370c96fccc49a2a4bc8422486b073f456525885bd259246d0d4a4896c88ab44b112ad9a089737d153264250cb7456034fde93d5a5212ea86d054d2669b8fd536bec7aa74923e99a6e97f448aa7a8696521f496885b953496496243c894345992f296c92d4554db0835b12d1364b1a0aa2434e8b44c99089756d1580d3f6691)))))))))))))
(br 92
(br 157
(br 126 (k 6 10 0x4f5a295d24a1a9217b618f92258a47291491625bb44cb4b8d135646345492f49f449bb210dd90a0f39) (br 84 (k 6 12 0x4a54923697a5a95a2e4553f3765341107a0a933925a4ad439ca845d9172bd965f9236cc044b54149a2e4392f5044a4795655a2ea5aa0b556e282d54f85b9747141c8532d4ad1) (br 91 (k 8 19 0x53d494f43267baf6846ae144fd34a6a5e58a9497b7408a36d3e4ac06367da5e5352d95ab2649434067250539a48afaaaa4a834394c544be0264ab29ca922c4d517c31e827f2bec79429f8dc1c999b29f84fc54a54fd2f4ce02506b24ad439cc5c9c87da7ca19bf3e3f8d55acb1286d14ccfbaf8fb5fade1a32b5267f230d1a28d12862a14a97cf4dda083551b53683452932f6c91b162a552cdd48d3f94c7c1f4ad4b49d4b84ede43ee14d15256d8a85fd0d2b5253f9194f4bd4922e6dd0ca0a5f2b47dbb21) (k 8 18 0xa0aaaa4a6f1b4bcfb4cd292c294c7d230d53254d41ca54992147caf4f9216da2e91891a2ed54bc6dc6c671aa97a368514e5d95e91a5e8fc1ccb3184b94ed546d0732c2f5072952640db62fe2e919fc7222ed54bd1b41ccb14d41ca549a468b8a329ccb6d9fc8e17e5d92ed52145e8ba649b69932c485464b89f538d5364d15797e659fcab431f68fa461a2b0ca5391a28bad66da73410d18a8931bc9f4ba4636dbb21a18a1d04d9486da712ac5adbb6a8b6b56ae22ed55194f47e3647caf6590183a721b7231b74f15a9f24294c7e8613f1b4a5330dba1a3683c8c94c7ebe9b))))
(br 167
(br 126 (k 6 12 0xd5374d126ccb31c83a728793f41d0fa9abe930a76a9ba63a6459af494a72a51126e9a26a94b2f1a22c4d54be424bd39838979ab2925ad14863eb7) (br 91 (k 8 20 0x68d047dcbc4eac44a53d4e6822732b4f56d57e5e58b742865694a7a968d132cd9978bf58a94d51aa6492d68941354931fd969725a1bab118e31d672f356524bcd56c8611bc96b449696652d456eca53fa0c7c0c7a0c6e5a9fa7299a5f072562f966a1a7e8fa0e514a1ddcae2b483dad295896b4fd6db292d1f50717daa2568fd050750d2d4e533cd94114d959f68fa7e972d707c797756c5f2cd43286adcfd07c189cd0565355b629b2b4ccb341d43a38dd4e54397c845265696a524aeca5de7ea09418d9418f89cc6d1faf89ca032b47c64db495d0d5f5765f1508fb748fc553fa09014853f6a8d93753f5895f3765e4e49ccbc4dac54b17) (k 7 15 0xcb3553990b128fa52db45c8da2e45edb4706aa1e366da2a8b82ce367d99646ccb649aa83a2b2f23edb25a8fc5cff5f28e6265e8b8d13649732cbf528d94a5392cccb29caf6d88bb2d2f3550755aa42ba567d99647cfb41d0f37abe46d0fa3859ca4d94043262b219795f29c64b2ca0abebf8b91b45c47d173ed215194e599967f14e4d9966f2bdb743)))
(br 177
(k 8 15 0xb732d212329b9ab2940c50d6ea994332d538ccaca09199ba7a9ca67072430f19b63d7712d834f8de49ad62de9f1fd6b2fd5f5b8a51325aacd07535b71b286232a9cad0746df6bcabaa0c542de569fa6650e424cd2b8cc5c11f45ebf5d40cafce4ab3f91b45d1f4d895c6d3d4fc8bccd2f17a599bb2941c3ee52a6a5e8bac31f16d4b8e69cc856e28c531c56b50d5746c6dc1cafad694a2ecd961c4907376ca41d3f55e82b71a2a0b2e322c319565294e5fb45)
(br 182
(k 7 16 0x16f2343c87b24d90b74dcc9688fd32d424ad37b0c654d0584d55363eb76c9368ba1e26f0732e334125696a1e8cc04cf95e4da3232cc94b8cfadd19b79772124627c9bc1d6117e68c6c68bf4cb8c9b2aa891c069a2c319a492b465493262a1a28bb64c996891a36ada5616e7eafcaf27e6777266bbe6c2166765196569fb539088da428c9bb7558432cfa5e9ba993568359)
(br 187 (k 8 14 0x46ccb41c99a535f24295a3617f6b3ecd19183fa8cad32e2f43252a5a7e9c957266a1ce64683a824acfb41c9ccce4214281a7ca0d7e36b722e9184ea857150672a49a294aa47d8c9344bfa1ac24ce0e324c73463665c64466466894390a72fd2368ba3e9f9234bc631c6be5ad530d5579665fc8c9c97681c5c4e4fedba19334f58f4ac80a7b2f2529cc8d071615e6826492f4fd5750e531f286504a6dbef7215b8998e291ce42b94ba18a5d0d3eb0a8250672b7123afb1ebf8db8fc6c5e9562f5b64cd8e68c1c4e97a83912cb8c868ac3194a4265335764694ae2b0ce5fb45) (br 192 (k 8 14 0x46d2947d1748c91a2e94e7caf2368fa2e45d1f48d29af9232ad17cb93945d41c4a6c48f16a094b56d0e4d95e5252958541c489b22f8b2bc87506f65052925301afadc918c73444cb12baac29cb6cab839415b8539a29f5063665c64346322c652a68b8c8d2929e72fd12910791a368ba6ef62525792dc4a7c8aa7294a42d5505975b92d4a496a53372368ae6c96e2541af856e6e91c1c4fa831b32e324e491ca52d0b33766e96a9aa4a8f212426ca729ea9696a33071ab1b43dfb59) (br 197 (k 7 13 0x45d3f2464fa5e8b9235ad174dd0c197294dac29ca035f2b69f95d9192f4ad072e258c8e722cd3f2ba9cc8e5241d2980adc5c672fd15b243232ccdd1a6ca1a25e94290c8cdb45d3e48501a9c64809a27e8ad25a94a2eb720e51c64b895a68942a91b263a4268bf491a7296e253e16f91a2e9f246839238aa42af0dd5ba86549fabfb296b36c689425e6032341c949531543d216a8839971924687bf6a759) (br 202 (k 8 14 0x56c7ed5579117b0a0227e434319296af29ba42fb1fab3272968ae9a3235ad17a18bd1f57d376322956b2ddfa4e5374b6be731fa4dcfe3f53e8791548d2dafa1c8b92336c8745cfe1ff3e3554137b1e2acb736d174f9194552daf94187a6c6e9b2558cb6d89f625415b89ca5b2328296c1c83c55aaaf0b1406ba56d2b32d2e485193f5239c97624571346062468bd0cb2b5ac48d2a0c643464697bf44be3696a2e91a3e2676566d89506335f39883cbd6f2deaba2e91c7d7b0895eb1abe9bb1927294bf49ba6697a5a346468ba1e8fd7d0e32c94a475d23e87abf4b2530322e91aec7e8de45d23afce5364649743d2123f071428ca52355a2488b746643231b67eacd5f45) (br 207 (k 8 16 0x48c9745c5da3681917af89fcbb129b1216aa5e33a368399640cfe4e4d14a52138841d632327cdb5789cc8d1736d374314748d2f1f680a9b174a5219c923b787dc8d1747d2e81adc25699ac5535c672fd12341c9737469b28bd324b72ad83595292432336d174f86ece4fd32ea719119809a2286549fb3f19255afc94a2aaf27294a5a90a2a8b95ca3868ade468b90e4c9566488451d5e8b8de324ab5fade33202689a6ca1fac7344c92ac7dadc639a26c8b764d7c4d96e56b6c3ed6e5195b174f8db1a25e54d4f60250c8c96c1c83a7e3f4be4dd2b4bc850f25290c55aa5ed1912655a1efd1968ca1ea759) (br 87 (k 8 13 0x3754116e65c64972cc8cc1d4d1433f6521aaa12c6728cc8c6bcb341d4da18bbbda33211fb0f20e7e9b232cbb2f4d9559392a4ad32db652d4750d0341d330fb91a0699a7d415b868a02508fd90c8c90d34a0a5b07257156ad641a2dd8c96683a9a4e51991891a9b435ed19908fd878d92ac5195a65b6c4fadc2844d90b439192343e9a48e0e8ab56b3b32462c672a0a0248d399490150632466428792b24d4327c99adc2dd3e5bd376ac8c43e868cd4c91a828cd7eb3a9) (br 77 (k 8 18 0x123117aeaf65da063f4a3a2e9f1a26927296e248ab5541accfc4851b455174f91b45cbe3fdfc36d3ea09630f2468bc7c51d179fafe87f440b735589acc8d074a5154649cc5e7e51d175ac8b97c7fbf89f504b1879178fef4558ab2dc81a6edb45d3e3791927d4748d179f89f504b1879032332345e3fc72465594132cd5ae92327d7681891d7c8ba7e720b736d174fdfc6f14790a5a94a2a91a2f3f15a46d154b682cd92d4a5156ad7ca0c3eb3b322e94a4648cab4b923a59235da062475f9c8a0cfd0f1b65bb1e8ba7ca0b375f2bed5ac88ba7c6f22f3f2471f43f8fa9) (k 8 16 0x5bd1f20fa94e4cb4bc94a721fd0facb52fd0fd9794b1cc9740d6f8fab2b721ea916e9b9faaf91923699bf53e37a1e16e6dd946496e6da7c54a3237687410975b95248dfad5398db32c4fd0ca19c48fa0632e86b722e47d6f892728399634a831916e4fa5efd2724ba0623f5d4e56f40d6e4e5fa3ec8ba471f27e3287a289ca6f5f6257b3f5195bcbb40c4f95f40cfe5bd035b89ca06b71ff125949fd049f8c9397e9ccb2943a08b74f907225aa23254a7c6f43d0f591b8fd464b72835f0cb8c9fa25b4148ebe73206b7b125d9397ea3222f432dd8920e9c997191625da72fd39d149648c7f0cba1adcb7ab7890cb41ecac4a831928e97bf431f3636ecac48b350e8227d2336dab5913eafa1e40c57eba9cade81adc8396e65c648c976b7a72fda2a1cbfb3))))))))))))
(br 87
(br 167
(k 8 15 0x11536cb343cd5434bf2c44e5ba5996e559aa5f84e5ba6aaf4c758c846a8b73557a638979aabd37c97b2c5bb1e2a484b14b4b537cd531e0e948535b637aeeafa8ecb31e1e162c7868ab57d7f010bd439aa6d86397add5356e16e4b97e65b74b39085bc860e41c5b9b6c72fcb38685359659b6cb12f4d541c871965f97aab87b64225353654a1527eac50e22a86cbcb32c532485294347e937451514ec958fa0e8aa952623e9341d2f455aa256505b259d2b54a931f12b2c5ba2aedd8f831a56a2c7d2f2923f071b294c844acfb94a9254c556ed1)
(br 172 (k 7 13 0x1969096a50c648cd05394a441c89659765f9ab010d591a5286b646592125699a465727d415b9aad10a1364d16ead21ab434e4fd0d5b38beababeb7adcdf9182a5baa6cad034a52d868639a32337e0e0894e4d541d7a5d9965fc05292a62b3b) (br 177 (k 7 13 0x2dcb4b6d5395a8e5a4df1ba59d76662acdb9b93783c6453656a393997a6f2104b5b8b7cd921c1926a99294865f1f12f809a290c3c94a6697868a66dd272c0d346bd6f5b9f69ba5e42525815e468b0258da4a4d84b49816eca4b7b025dc863e4f60e1aaa09be25697a64df505965fc046597ea91035ba9254912d10d568ca62b3b) (br 182 (k 7 16 0x1434cad2b88b727ad5a4c8c5264644cb52b5850d16250d3526c95adda321504434b795a5a90c0437cb52acdb2ec80b2d3232cbf48cb337d4232c95adda3190db505518f9334dd078c8611cc9790b644f549286aba5b01918b4b449128489122a95262a8f8992f463ac46fa1a979377e895a1a995bb46420a19e945b0a1a29ab736e829ac7d2d485b33b) (br 187 (k 8 14 0x52657015453950495a732f2927dca47ea862ab2b3ed43ab9bf230d934646a0a5f0712f50cad32cd525c8994c345256e5284897a9ad45336c8b5d451536e82b096213ea9d46531f1fa5e8dd2ce5fa5701434d2344a8c04fa157c4b2eb73f535c08bf31cd148c844d672449224c949544aea831f2472b1ba9c92f21435b22fc95354c72929eb66522864db754d28295bf50d23e87a46a529248e52d52469092348692194914ad0d506d225d233552194929435216cadda24ac59cbd354cd0757d2943e023f50711fb7a02a1b2c364e244922bd0fd1be5727d6ed12fe3345) (br 192 (k 7 12 0x43ca9a3ea3a0647e6e87b744fa5e6dacc6cad29ca4294868bf4df4e63323242a0ad26ca728085ec8c6899655d4e330720290a734d1ba5d54d3f53955cdf91880a73234be0e5454b5156958483ad2a2d046eca63e26b239088fd456952541485394a62b3b) (br 197 (k 7 16 0x94aa2a4b754d2664f52b5256e346866fc8c4d53991a5f07152a4a721f6d194c54a4ad258ac294c7cb38659fadd45523ca9233e8bf31cd148c846882c6526c9b71f2c2809a3192572143dba16e6ac7d0f4b82dda26cac31f2a71943d4a27cdb59901485392a719839214a45e97f190bf2ddbab116e37d07589fa4a4996ab4646485394069b45) (br 202 (k 7 15 0x4a541068a24694a4d96ec8468a6aa50d16865296a729086cad6b73553980c8ca0a7296c1c47ea234692a0a72346423454994c5428729525216ea0f0d0a085fac6526dc7d190bd6f85d5dc850f6e8d92c45bb44bf3552e2a2d13649cc650d43d4a2f49f36d66484346a71943c5bc7c5063f3b839194e52917e6ab6427d2f5b9291a4996ab464745) (k 8 18 0x91a5286c0480b64809426cc843f529435624fb44545694a561505b21b26daf4d5139abb5236946b4c5529436024050d586424a46a5214c9291c9526cadda27d044a46839ab014a4d95e8db5a97e4a51563843602a4b46b768a444bd6968ac20a98fb45074568226542344bb2fd629c897c552948e020a1a8a9741585354a5236ca94589a20fd2dda25e9b26dc7c5b9b29cb4247d47d7c84122bd2accb4c9b268c650f6e88fadcbb2fc87a762de3f694b89796eb0a82d1282b0aa2d9202346d227f5e08f47e82dd27f43192330d43d4a51d2f27cdb5984e65eaba6ea3c84a3a8650ea71943c4996f1f1495063e9ca033b838b2d25554a45b9aa5fb64a88d9a4a520e2dd4b46ea64fd588a4a6f4326cfd252b76a95152b442458e5f9b213eb768c66461b31f1b32343c8fa1f41404406decc9bf214e69b45)))))))))
(br 82
(br 167
(k 7 15 0x639565a9625b9295fc04a891734a024485ba5f1b43e52d12f4506569ba869e8b52ae02a8a0e9486dd045baa66dca63ed91359c8dfa8b2412f8da561b62b0165942404b79c86fc0489244a15f98e5888d22eb52c494b1c57465c7d0d456524a52f4cab2b76892d1795554340e8296a731b2cebdc1d2b4a49aa531f6c8692c5933b)
(br 172
(k 7 16 0x1174345d542b09ba489a31914248886a656168a5b411a3294e42368cb1cbf50899a0e87a3694a3236cd134ddc8d54c8cd0597011f69e8a14f63696a5694a46d913932d4248a5268aa29a91b32e32c922e37c86e24c4a349f54e0212b4c8d2d1a08afb2e7254854c6d53456522dcbd236c732db2584d15443f9529f54d933b)
(br 177 (k 7 16 0x1964d9771f4350f169575895d4996892251cfdc893545ec2a8c64b9a06ab922689624cd2f4ad176cd044d5929ea1a22e4fd859154c6cd0633392f250d1faaa7a2ead15463287ca446d074bd0d43d964e4d137eae46d176cc0429b355053950e02979f64f45e99663b6535325398d8c94e55186a5613f4325e9fc35379485b912d1325298a86e9969bac2d114358652c927aa289594b663f3b) (br 182 (k 7 16 0x264a888db1cbf151bbb2d424890732c9968c644c861134755449134633412c4a8a324ad33bc844a82cbb488996c048fa56808bd40e36584fd8cb6458632c929a2f5322fcd22be97b2cf2448a95e6a248d5527ac4a9a95a5a8aa470147ed22d2d12ecc758901b099247d2d29a9aa5696c05b2152baac3171e47da576947c97a5a5563695a0e8fb66833b) (br 187 (br 157 (k 7 20 0x15124412aa19ba53997291512ba656e4496a22b296384f6524cadcb531ed221b29b0b4412a53ca5a25d97eb123e83a2a9185ab45612c55194b248ba52d9152638b0aeb29196a912b4a5155ba65a247d176cd042c3434ad0d649b339099224a92b4696896a6d92f45db25d8a1cbc8da52df57d962a3174a51548d7f01) (k 7 16 0x2c3434d44d5965e93e27ac71964bb2463d854248c6499d4423ea16597e48d0454593290c955e3e8185b99259996819c4995d632b088ba6519a085ad74cb0b754e3e8cc0e52d1272a0a52b129a5844cac2d1544fa4e6860ab8ccad2f48ede505512346397b198bb645e5196397e4d5334bd0725f1b43d2917f196592b4bc5ac5db301)) (br 192 (k 8 17 0x1a3190bf3092e6f97701544bcca480a52c49fa20e9f2349fe26324a52fa89291a280cd48d252b7625513f43f53e46a82c4c6766202a5a4735544b099683c648ca5258bf7b62033511ac4a831954458bf78e7317a508bb80922948b72ccab2f5b258899465a24d519648a12445eb645dc04b11328cb44c934329ed88f91ac493ea9c653916e969965dc0480ca73e870bdc0589545295b9019a9294695f47cafa538920e9ca7d53236322c5fb8b0cb346323c9329c92324db294a5a4b529809629b097abecb2fe02a098e31d622dd012a4ab2c4b5136bd6c8b716a65aa445d2b556829ea6ad913256c0569585a22a491a2a9cd45694a5933b) (br 197 (k 7 17 0x9925d033642dccb246baad5a2345552ed63292a26cb25610b16ca1a389933914232cc931d75264b368aa247c9f626c31914227294cbd53659694a65a2351946db3010589965aca447e53791a489264589965aaa36931c94ab76168894d44688d1a8aa5924d52f4b52945db22a2aaa1a54b24d99c85ab445b9465596ad936cbb25ecb1516fafe033b) (br 157 (k 8 20 0x4342a38548e520df4bd3f3d9234693f292656e16f291a55a2368aca58e31cb512f8faaaada8751b489fa1b29b0b442468dca569585a25d8c75fac432d358fa0e96a2a918b55849154d2f2bfa12c55194b245163e99a6a97a5a50e2e1bb1f48e52d91795d63eaaa2a868a713296952b716acb16a34b1da217554b44bb2fd625085bc7d334bd2d4ad291436598f172f5b341086abe97d8551649b33904cadcb5689b62f52b48cab2d5b25d88b952a8a872f22e83a5a8da52df57d962b4a31358ba5a94a368ab2c949f68ab7d7f01) (k 8 16 0x25c4ada258ca4d958481977192c258ce4366724b9be5dc04545b26489ab267294868b7264a7c69234508da5dd0491e263225ecb5452d36602143aaa7b29584a1a6a6c96294ce4a8a6a6cc0491a3e2f5034f91a36d23c4c673e4a589253513f4c4c6497ac2d0a8e4e69a4be0ead95b91ecfb64052962494d44fd11a40d3ec4c644a5019aa862ed29a89fa625418cecf8e7311b6c8d980a726493d949fa41c68a0eadd045da347b1769f8c92925280cd4639fc8d20294adcbf8fe46e3e4fc6458bf78e2f49ca5243d2980cd454592809a2639fc94a349c8f25460294adc3d8fe8f91aa993f1927294962fded8d92ec1e92e81977192333912e6f9770123e2c4d191ca73e870bab44898c932a0a7223e91b465228491b45b22dccb364c72ee022526cb45629b)))))))))
(k 8 15 0x247010509e48180add394a45389752d035a956d92a43656eb10a324694b560258a3e4fcdd47e424b58f4a51753d1f485b6375234b5294851f6caf422f4f809be8f94f4dd0d47e422b6b72a4ab6cb2c20254b553e2f8de356be8f9212a5be65aec2428f93ab72f5b294b1c23e7b51a4627d766588d97c486466ea9a2862a9f63c9494324ca156e428bb7c25cdd45533c392d4a5174552aadd3c91a933f145a49971f5b9211bec79262f8b7a793f1b13e26b436fc5d232929bc7d62d1)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, true), (114, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 1 := hmem (118, 1) (by decide)
        simp [hcell]
      · have hcell : c 117 = 0 := hmem (117, 0) (by decide)
        simp [hcell]
      · have hcell : c 115 = 0 := hmem (115, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, true), (127, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 128 = 0 := hmem (128, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, false), (114, true), (127, false), (136, false), (130, true)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 131 = 0 := hmem (131, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4.main
