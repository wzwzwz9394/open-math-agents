import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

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
    ClosedState 114 238 (0x40420000000000000000000000000000, 0x8010080000000000000000000000000000) ∧
    ClosedState 114 238 (0x1000420000000000000000000000000000, 0x8050080200000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 92
(br 140
(br 93 (k 7 13 0x14d56c4ac1c82cc51520e29c7f1bc3b94e3faacf61046b2c4e2c320e98a2adf2fc4ecaf7f84aa64f628441c7b509a3492bd3e11562cd0529374aa0b3b54d473d91549d0761b1c1fca57f8de8d9074fb2c6395eb3) (br 79 (k 8 19 0xaf15e9729240ad4ac9fea90afcc5012c55e47c932bd4695897a471b53b349d2f411348d429728d9abf15e9b9aa8aa9a91a0e3d96e2bd2e3791a53889ac6af28d56d1025d46a54cd234563e334d52bc9d1464ba9515989232ae99a372b446aa15e99a36cd50b2c3349744e9648d2f4de368e84daa666cf0e65b93a65a528386741c87274cb45b0c958af4b662ac923898b9a85492bd9a284912c57a2cd861ad3156596df) (br 128 (k 8 16 0x15ed55d45e952a50b6ab95eb52ba5e893a46972acca37ca9228a3335aa5a8bd27297a668da469535467ad42dcc31b4bd4e9946b55040b5457ad6da5d4a52d56555d2d2bcbdb38b3ad42f6cea5ce867c9d2f4cc4e90ea6c8eaa6b12a5284bd54a5594ca1269737955594d52951a2a4df294cf30d23559f41b59a618c34a894a9a95205aa5a94aa12760c337e76b5ab8c331e5a8895e5e8cd102d52d4a5509232dcdf31d2e55acc58ea294abaa6ada25d23594b52946527e919af163356d19a63e2cfb2b) (br 72 (k 7 15 0x28443962b328c9513a234453286b2c52a8a88d5ab2c2292a3c996bd04b8db5532aea2a4af8292f8a8b71f52ad106b3356a3d93d8292a19c46a231b10f2f2647b2dccbaa9534bc6bbf87b4be721525accd27a38cd2d63acf08d2f60a2292a12b2711a7f22d3a2cd6a20e3f966955944a96665454b54a5bec3) (br 51 (br 142 (k 6 12 0x1134bca31e4a133433c97aaace33e3e3e97e5984cb35429524e25dbe16e7fa5c5ba84bf578872cd46d5186468ff4c99eb5) (br 149 (k 7 16 0x4fc975351548c4b8ec548f25a904889344ba46531949f8f64492e8aa466b29c30e22969f428c6f6a8ca829379f8ff4b8da4be2a91a846396a27497c5946195152d4d54c8d5454da99cc4a58de4ba7e8a93b4fc9325e471f) (k 8 20 0x19a578a154b545518e51a662dd5e4ec14a891f28442162a1d4a5450a62b5091aa688a5c6f2fdaa2286aa5cc32a8cab28c34c62a425114c60a1acb347d610c326503315ace497ad6998b5595059d85495ed519e63c1450a3e95186b5a3e344b9393e84b9aece454b519e91d1e3e50dfc8fa66caaca354c35aa0a2845195257b544ae556519e63c1467ad68f7120a30d6a5f883a6287226b715e53bfcb530e8f630955e99e4c4b19d92f48d4d4457e54d3b3fd2e3fe0a535315a849d2fad9ed332973f0cb2d96a61cc44596a6698ecf113a8a7e57c8e8f55))) (k 8 16 0x5a9345a9944990e559465b98f8b19a4453b22b394a52dc59f42867e534bf1bd3f3da2a91d546a99617e65a46a54558e6f9574ed9a31ca75acc46688aa347963c7c4595e6688b3e866a8caf31ccab28a31a2cd4e52a1c5312856a31c8b4cca3528cd1424b9be1b54966b544512e5f943755948d0cb63a9422a9240ad47a1b47d15e639956519a9ca545999eb52944b9be668a13288ab291a17ec752898a64cf5a8f45f1d4f49d))))))
(br 130
(br 132 (k 7 15 0x63d5c5b95661b2d3b051d4d5f51ca3b34cf30d3e1464e98e6199b3164d7795961204b15693133cc348c7c6599e6198e2b74b2ed572fcbba62c730e57110bb556569fa66968a32d4bb988bb6197e27c936694767c4ca6947988cf30e5251d392ee5a47d634fe56ff) (br 136 (k 7 16 0x4c52d4bd3e56854d2d3925e9cd8d8aa315a2ad1347d2362abc62a569d93b4b6260dec597aec6295e48952bd274bf2bea396e559632ee569da3e15aaf22e46cb1314a60640d2ecf176c308acbd3b9c89795e9dce515aa8aaa773953e468f95531445a5a4ecc4c309d31662675b496cec1bd3752a9b63959234ac9dac71f5692f30d76c7) (br 156 (k 6 13 0x2bf9d5557a40a93311869126a9bd84277314f6661455e95f314ed8ea5a7f2318e9fa772d262409224b53b4fe472b123b0a7b29) (br 104 (k 7 15 0x27ea6c7cbb0a313655abcff4f977310c7989772f091234bb98cb42366296d8427657ac6bb98c1c28ccd98828ebb9327d3354663cc63f2b1634ad813ea6a58e8abc97a2be9f2ec9aab45195ebda49314bed22b6c24ac545798f2323ea397683866a7cbb9884ed765ecc65b59) (k 8 18 0x12d52cc74fcc312250d153b19a5798e99c8d072eca2c54a9a6a47d4bafa0e54cc357e5a9783e8af33c7d2f165074b68e19a9799eaf9869faa845204b533c665452f63ecd30d2212f40b1576204cd2f4bf274c308a2ca6a5e93a25d8e6199b1f959874fcaf948c357d2f17a57ec2b6cac1872b97ad6afd549118665aee2a22c9d25caf31c4e92e57a455512d2f696a2cae473126624418662dc53e2d4972bca3334c54888a5e4c35ea6b318fa0e30cbf33e275915f95a7e99a6e7f8cf334c314d6298e4e98666cac668bd314cf30d3f554ec96a7f478f92b2ecad13e9fa5656c7e52838a32bca5aec97926cd2f4bf16ac333e2749)))))
(br 145
(br 128 (k 7 13 0x13b2852d1425a8e64b9572724e8b13e4b967332629daf650d4f93abc3356ac712f3367e2bccd998af274b2b364e32d8f1d29a4aaca334c16a88d528af2742250e6692a97328cd31c9d37865254d53c8c1262a6a52d5254a5508a8b352f286aa9673d27697cc46799660cb56b1b12a68894c9c8b608c18d9522fd75354952f55e17e5947452cc5432cd8f11) (br 156 (k 6 10 0x96927070b1a2a7693c4466c7447d2b66acf1514b3352f8392f8e96d5e54b475618aad493a7e6f89123adf588dfa5aac4f68a2f6aa6a92a585318e9fe54a2abf) (k 8 18 0x2aa8ea56970bd8d9fe89a3e47cbd142c519a8da3eb54884e93f1b29693c4eaa2de57a670731d1fa38df47d3b13b6f9428fdec57aa36f4b44eccb66a5f1b17e32c7b66cce3a226a3a3edf25ec795cc44a98a2f4af2da8faa69724eab23496de6aa4552d49d1bd48bd0f658a5c8dcd849f12bcd56fe49c339529d17e735bc55b7c55abc46b1e8e09950956df25c264aa4497aaf11ab8a631b4f88b2bd1b0a9c48af5f92f4528b1512f512ad5a26e98b7d1b1624a8621628dd88f2a897ec7087234992af4e44abe3a18ec391d4ed3da39134eea2df17e89deca8a269ea636f28e4f4bf63af72d454c3aee314c3638a5314d598a274b95c446692a514ca6284c59b1b4ccaf27aa5a2adf4f94b4f4952fd5a52d0718f1fa394b18ea7c453b47d3f3fe5729)))
(br 95
(br 137 (k 6 12 0x25edf30ccf222578b537cc33344b99a51d7d2d958579bf4940d114b63a22c7b2ad3e27cff2ad77312be50aae4995e2ee9a88a5b09) (k 8 18 0xff5545455f9aaab2b09f2ad763055a4bccd30d6d5153795ca44bc97d56a2584e22f54998ce44fcff4dd96b2933818c74d56d4bd373fd03a49010d54554549e92819e551948b14c67254501b990349ed20d65099f011c5494e4c296a6acc65a4fc9733c81a5b3115151d8332ca19595b97a6f49aac753d25a989319b8639be67aa661d2c529822759f6b1ed5b2ee5e5254d5d5514e5431824bd54274c1aa94a6acc42deee4f8a5356634b0d5508fa306ab370d598cb4c3199aeaeaa8a5a9bc76564052b51cbb1866797552e8e52cbb97d546199f7d0c12acdfaadcc8ea6257cb467cde4f1123a2858f2ab494dd2d1be6098e61c44658c730e22bea6f299588ebfc88b3d4760c61926679ff2d4de4f09))
(br 90
(br 128 (k 6 11 0x19e254cd4e6769b8a34b63b274bc2ac9faac0c4bd3d28e5aa5c1c4f51a6aa3a969554753d4b65e4b53f1b) (br 156 (k 6 13 0x52d378fa62ff4bc4bcab4d62a9dcaca1a572d1358ac0c9ac1ca6a7709212b4a0683a6f2719a4aa5e4be5b1d) (k 8 20 0x8fadab8a0440a5a95a368ed846198aa1147aaa3a9119e59a2a47c84a373b32cde238cf3fca34b8a35588dd5ccb40ca6a8e97abb1f2373ba592f51c4bd6b51d4dcca1355c38cd28cccb132f25ea6a774bbe8bb23e81a7c25e5b2ae3a5d93e61d56d24eccb4551f0cf89a3a27d5b8db1246e128ad56be27ccf176a3a3b2f28f4b9b8afa9b1f40d0746c9dc4d1d2265996cc45da8e46c89a368ae65854d6aa555272ed474766e237556551396d648e9134251b4554b9890951d3d4ae6e1031346d8596d4495a4e8e92f25699a4e30cdf3149733e26848c38ad5433e2651cb467a5e9dd2e634920e2ae561fe29e5f314895ac1)))
(br 150
(br 85 (k 7 11 0x84929255074d6032740c939fe5d927176ff64546ba927acc74262b4a8c958ea9a345312cccf4f93148c7c9d94b28ea39585192b011466a92a912ee4f110d5254ff488c3304c55d8bb8e9073fcc333d3f13) (br 75 (k 7 16 0xc7344cb8e8c134b06b72524043d19c9143865cecae4a4de31a3446d1d9db542352a9ea262450e4054a29daa7b2769ea2651a4c4ad1f44d6e28d1349d4c35488b2cd14391b41e525ba7c3562268a124fa7229545426024d4a52549f4e53a4051f6091d63b3c98a52679824c4c141daaff) (br 156 (k 0 0 0x0) (br 60 (k 5 11 0x1013046f99e5498e60a949515491222d512a629aa6094aa1) (br 55 (k 6 11 0xc131c59aecdf0b388ab36525e89cd463a52679543065e32d0e89a94d52548da5e1b4c132d01518619664fa2ca36f91328d762224ab0d3aa1) (k 8 18 0x63cbc9517ab3a5ea128c619666094a6a8c28faa55548dcd46fb5488a129546d2c5265eacace9ea2627c9792a8d44e9651dcc84a02a596752cbd43a5e1ad3529495b5480a129546cdc3058a255aa52888a12954bc874a4cf13a6098e959774b10eb8a5267e1c57982639775f25e6a8af31d2a89dcd1a330c16294a0879e86a164faa522298a52d5468f41b4c16294a295aa4a48990ea50d69499e5512948b551a47089e153d1f54a2bca52a9014a9aa488c316e5e926c54d4a5252d55094416e9561a8a608bd24d8a47491255aa1ad132533518e659a29512295b551a5b088d2cd62224c6b29d2bcc737d0e5252997911424cf8992a605715a55152444cb62f6be9b949a58932f547314a4618a365c054265))))))
(br 85 (br 170 (k 6 12 0xcf88a07273fc445394893f1f4ac6fa565dc75152862b7113fd314053d9389fa44ad27e3e25693c454d8a8bb2b49f89a6b4b) (br 175 (k 6 10 0x454bd405034ec2c73195a77112631322a80c1c4ba0661d6751c772dd471f20e95a06476222bd038fa2b37) (k 8 20 0x912628aa7cad213011bf1d11dac8a94a9764ae7a589135d53f22cc5424455228095ac137c80aa4bba58952ed3d2c42b5826f9525dd2ca3a523a4392a4ae7a58891404455225690980b04df1a26faee968d0cb4a96212a912ec9f20683c0696a115e45ac6a886f9771dacaea202af3050e4451f2ed629ea561769591156923273fd03257150ad93c1c95a4e9dc4c4fc7e9791107ac9274391f9e88d5894210160c0d2722c970ff8fa5250a8c81a3e83b7c6fa0ebba5e1ca6a72a8856c7d1d41eb240d27438d52f4d1314bb588a999eb5a77113fd031771541c98a2a9fa7693c4c4893e56c7e977d1be5497615e5dc751faca7a4251147d62293271fe81a2b2927e8aa9a9c93f1fa5dcc898c137d5a9c91544d7649e02354df2ee3b69))) (k 8 19 0x16d162c5294ad28a6a8ce4eccf3fe3a568cf8097664656512722549cac63a2631b47603691094e5358fa0281927888a5c44ff95888ddd655ac2c6235f0b188a1298ced358d8b125487223594fe3a334958ad545893a548b15da5e5e8b74bdbe162af2a5aa1ec8732d8254410b1a9f97b3130424d8a4ac250166a8423e489ae7a27880a573b5acacb075f24ccf27cff1016098f4b4f50e354c733cd11a31f2cd2a10e9f33d9a18a5ea1c954bc439265eb3542650952c4cb5b95f439264f8ad4059e2cd077f94737cb32dcc113252962bb275426f1962dca94f86d3055e474262b780a3a5698e65a573b11b1accb5bd7c4ad6e40d275325243a7cff11b5693e59ccd8e91b80b3d2e791a2849114f4952c55a4f8d1212cd254b18e8cd344cf8089f3fd7654cff13d88a135595898a1280b3466b04669624a8c194b2d428d))))))))
(br 96
(br 145
(br 148 (k 6 15 0xb0c55354949eaea2bd8a92a2a4f54b2fd21444ff4551f5691147d1541dc49291141d1f56dfc9ea0e92d1cd29115497a5746d6a9219aa4a49eeb0122a8f9ff2b) (k 8 19 0x16141c63cac88ab488a6266c04839154fcff31e564455a29689d0449555a0c5449d2da0c6c95a268dc851f0d18998693c445a98a92a8e31e573126a675b91a4a14b51198c04f3790237559d95e5ea268fe645797a9da3f474ae624c555889479084d55e50a23270c75797a88cc492a6a90a4e88cee022aa8faf2a3a573122b112ba68c075213557c048d99a4058d2255f3147f129911b92a7a4953d6255aa3a562ca62abaad12752d1b3e941604d3554f599888ad51d2b4b6c218aad51e422ab3d2f32548602a914b46c9d989328fa26548d1284c5889815cd3b29663832a8a6acc4cf1147d07a3892a6a7fa8e89d045755315d3c98aa988a5e953555c68aa8c442bd8abaaca9ac855a19a6d574d11ab21242692421ab212f555494ad348e46aaea9296a49242334f2591aa892a60369))
(br 95
(k 8 16 0x176ff334af046bfc7b264db2ad7649caf568a12b6aa4c53749d21336571551c57a5b0107d314ad2855244855e56969572be8e8914baba0657a66620af33d1c98aecadb48a3a4a892b5552a6c225b552ed472b6b22636956499a885295e50b155513557cd34b54b9595fa3821cea33656a1496aa2ad7731a49575245599f411fe67b4d2d90c4c5765e14ba3a1c658cb52b3d532acbbb6e4e1566da5eb98872ee86a9c9d37a29310875493258b14a4952908a52c8ce69d4fa3976a12625d545a4a2495a42ad89856a6e80b6d5e59c4415f472ee624c66a9684b8ceaba8e43b6c43aacb7958b79b9134a4b733e660c55d97126656444cb41b6ca3aad3722265b3e4e49cad196afcac95ca5ff09)
(br 105
(k 8 19 0x9123692a228aa9c88d1cc70cd90a4a23c974dc5d9dcc78da668f86725e2619d3731e5e4bea644d1f4be8e7b05657798a8284ad23ad544d99a84c063659e664865629d7f26d2b8992129511494aea9639c4d3714152e273324289c0e8e0929a3554d94a4794e63a0c91088e1c7f53a6e63cac26c8b4ad5b8999a90a4b4797a1c3e98a928a71229bb185194e4dc4c2d63e9d94e9ba670914f03a3888a2a84a9c9d494bd2d4c5aa91b4ec4bc4c25e2651c255a15a5e96a51c6ccd42602cf13648a2a0c588a53094954547ca54565626d1f454a58181122ed7d3b43cad472949b2064ba44ad2ee26ab13716a9ac4e4214648c4d2f55425d4789aee6244e5a10e5068f1392a520ab5693b48c8456922b8ca4aaa5214667a3cc63e14233a6ead26ebb8a8a4a6ea0c85354c490cb456ca612ff)
(br 90
(k 8 17 0x23e48c24539a47922647e13474ac4c841cc6d2a1109266624c46a12295933314270b791070ab4da1257a0ca3b3a75282aea4496cae6289141297475c4a0caca3cde636d03d143a906a2696465418a13a915c6afe456e222681a43414de560ab93a3f0928f132bc51e12579d52b44d2450612accf4398812c55e7f89948921506e23fc4b9024ca44ab95b142129950ae23caf2286d2b0ab2a8881a12a1a494957481286828ad54aca922be6e44d070d248c551ba093550455c4ca384ab49a899b0caf4b64295867c9e124248495f214b63701)
(br 85
(br 160
(k 7 18 0x28ea325cbb4ecc31124dcf2549624d833d8b494dd315553d2b6132726e95a8b291092bd8a6aa6b212520ad62d25654d642ff4942455990a630314b2b349177315564e556864866e52d3781c5451cad3c912548ad84a5a1e4a92262a32c8951cbb94c1c5d952849794f555314acd250918aa92e95708140d76aa8a195aa4629e72220c8aac292a4481a4e9f9fe419232b2b51313)
(br 150 (k 6 11 0x44d032f4a70a131612889a3550af8fa6e7fa0e49cff81d1c36cc58490944d4d4454a7f9872b222c49121f4892861294a444264e81a0e92a43010c3142c584a9217652bb) (br 170 (k 6 13 0x10940c4264e9ec444195a81c7d2b4951521254a2a09793c4461c551f4aef692850c24489fe99186a923855d4393c452b1a31f44d152e88fc26ca1867fd244bc25974b) (br 175 (k 5 11 0x107212898877f8ee83a8d3f25656a029713549626bb40c8fa0737) (br 180 (k 5 9 0xa72dc84a2294ab4424ffb1cdc28d27a5d1c89a0e9baec14b4b2c64e90a4a84a0f01) (br 185 (k 5 12 0x12741d033fc424794a5652255ac68ff4eec641d2740e8e44d075d883a872740e034b) (br 190 (k 5 14 0x12b3fd2541d15424444ff4c54d41d4793a5649e26356424c62a92a534b) (br 195 (k 5 11 0x12b4a54d3fd471376daa6b5889a8c234a151c9cbb40e8e7f909a6927424ff30e534b) (k 8 16 0x9ba767fded2912b2ecfa809a25d10194872cb2028927649e23c30cb90a566d96220292ded651fe4da2444b2e97b911254a528490127681dec7f936895944da52cba5ebc9394a57915576622c5fe848992a56532c4da2509a5e6c1d5153551254932848a517480c2488a76578bab2a6448a0289329092029298a992a42a113895e4b8896809772926a62c24a9149295646da64a9424b113254af284aca65d2c7a24a62ca5092a4a3a5101658ba4487f9874b1a238a9262a025d1012ee9c202c4a34c32c696cb1064895a80a27723fc95c9caf186314ba448a325d974bcd87f9874b25288a02cb69c8895a80a241947598a7a629774a790c5356426d89b15c65a2a8d1224d94ad50ee5390eb2996c3a5a843fec64257680a561113cde480d643cd2448a028924280aa495a428892b8fc269791)))))))))
(br 150 (br 75 (k 6 10 0x1a262adc958ded511a6a9ec89d4c3a9414a5222954924f094a5761429ac24a95265641e02db2565d9aaff24a6889ec25294891246e02cf) (br 65 (k 6 12 0x4893a4d94b01129124ca988ea1a501529f450547a4c94809aaa9344425464e95257a244693a3e97a36caf09acfb0cea51531245aa6147d5288729452aeccb2bd8aa1) (k 8 17 0x15514268a4a62aec59143011165995e5198e36ca34bd425552b165012ec675f136659a2405124a46d9867529248a52d5294c5508b72cca929484912949714a692a11e851a1c9b1fc890b7a39664d8b355e0221cdb2de565da34674b196449a229687484db4bd433711e358e259912688872f457890aecaf619967509495922d50915b9b643b144bc87c286a3ea9542472023e9a223e90d249a8876294b0917680da480ca542511a2389129a8893a9aa11321db6619d4d1122d516e43b15425b0d1a4ab21c9214d549406121d52b4488935652404890bb89a3e80a434926a90c2480a9329509942ce02294fa929a2449694a490d249aa4309509bc80aaa9a9aa959222a4ea52888a0f470fa52cacbca52914054279))) (br 80 (br 165 (k 6 13 0xa6cc56d314ad33a224fab695a62de5612a490a6a4451b2ee62b0da456ac309256a395a62a1290ca48995f2f57694929b89095691348657491077f894bfca54256e598ff51d536591141db737) (br 170 (k 6 15 0x1153fd273345dcbc4464e99a5e95a029aa0edb06aade7fa07314d50745434e04989ab6d22acda486199b155486d9fe61994753161341) (br 175 (k 5 10 0xa3cc5334aca9262b6a93094a49890355e5f11252a4c5426b1b4a5b62ed572de5f37) (k 8 18 0x4c4a3c1d4313b88a0e58d338493b8d895a9ad55953512256c54b79b23651494b548dcd6624d4d5de8d5a696122349d08c34be2a5249aa8f31253618396d42494a1331584c8ac32b2c307d7a0c206b732ca79597656a5ca38a396695b544456e57b14cb9093b54c4550948576a3a56ff6691129a9d93254c6d076d8abac6bb1531b97cdca6aca88a8ea9a5e6d9712f46a85a3aa9a5ea24baa42b2a0e2b62b4922a62aa48aa424bd61484db8dca452a8a514ea94a9b09a0e1c6aa2a18b795b5612a54922b2929b0917ab8a9a1f15a5d996b28cf0e4254340d1146d21454d53785ba4ec5294d548515418c52dca53552e3fd532a6cd14d8da0edb2228dcbd479bdf42a5a24a509b6911485294d515a4935b08425215da8e568f2ff2dd2f36e6f732525e8c54d506b8935569355d8af242d4aec90a5ead20e8fd1c90c066f69)))) (k 6 14 0x8fced093fc5491162a4a688815752534522212cf54cff22a83b6cb156d5446d076d96e7faec1aa68abcb71ee76afaa624b3b4c55352521445334d5296d91b67c041bd8e5b9ff2b))))))))
(br 132
(br 102
(br 80 (k 8 14 0x32c9b28cdb29cc341c28ade548fa3fc83a1cc33394949d194c4b34723e49d1947c62c6d0755196518a55395214edb4ed473fd6a5f8539b499a7e419eca561cac585355266e1ecb369a821b6971b5694fd072ceaa1669530a65214b58cc744a91a5894a5254d41c8d29a93a52a52c5fe264a529aafa534116b1922690a53056d8829eca541d86bb17e2ca650d48c97f85528499b77b1cd4f4a8db4296b0129a99a6a8ea52a19474c5298fa0e29b3147c83ccc5a92a83cd62612f7715fd5aa646cc65618d1b4891bcee30afe46d7e369f) (k 8 15 0x4f99eb534c478d2519214d52623a9340859a3a814c5b67f9b54047d0b382a626546831404592054a2865998e5f96b014a8a0a62a52bcb562a2462a424a93d5549523690c056a5d5851414e52a3e869534871d6035515ea50e2b58c8a6d245b2bd7e2da388fa27d8b21505552060aa918a05a711f4955f529a896d11b4920a4a96b199085195e5dd4c7b234a4a3e578c29f9885aa24952a502990b529b055d5351a8d32a2b2cac674d4bb4770a2d4aecc49a4667a21427e3f050c893e9ce660a42c64fa4ad3915d828aaba96a52c656d4489f276a9a8e7fb4c41a728e93eb5242243318fa7305628850e2a51864fad602b1))
(br 98
(br 80 (k 8 19 0x8761451264b11a44c962579562ec8b55ca334d333fc9bc9cf68dd6c2acafad9b4b2a3a4c95e488d22a4a32bcda37cf73f1523d97e569fe19c832b51d5b9324f969438b723a9321c9f56d222eeb727d5e9723e8da262d2add2585092955d889adc872b48f5791f44d276fa9488aa6a0a8e96a869fa769ba6654d474ee3e7f947938bf34c970692456e58956a31563a9224fabcda28ca0a4f4918893d05534a6ba90cc4939414c63650537949555e5854de3b07) (br 72 (k 7 12 0x58df4651e43fd46579275dcb45497627d1d96d7c7fa3a988511b53196d54968ff4f9634b0ad579be5d99e9893196d04b888a13ea3c4cb1548229533bc291d23b2d28f4b2db4190883adcc327d2ab51465d83d916df2a445ad4af8f890a631f4a666263214ac5195f1f7f92b4b42bc8a5555136cc627052a67f89f1ec8710f3b3fd4752836cec4fd4d4725aff486624ed473fd1346eb63fd1b598ad2d59ed3) (br 88 (k 7 12 0x873fcaf13f5192e20c9f57aac9093b47452d1e3e999472ad3b8992126e99c75fe4ee36d315e49e22bf13e10b1d5553927d5e2a8a934986b5036a43311ec972953f95a6628eb8cc6262aab6ae3314863f05) (br 84 (k 7 13 0x4b47920cbf2d427f49565915763e94a73050ab2d4bf93a5a51c52a5b279592b94a374125a5a9410a32d20cbf94a376125a5a91f1872b8292b51e6e2b65658d4b67f494a53da08cf4fc8415737aa92b2ae8233cb396913828aac9d371865292f2b5f90711) (k 8 18 0x18cc441262a488311254c8aca8ea9298c845a9290b63aa57412643e95e212dac8ac2419087b474a3a3a2bc7a5ad04a206220a432b05d6369290d1c9f4e66247482aca968cfa0c849ca3a95a4f491666d20a9588a244b5798890518882294a25a86d2d682127a492b115c4b516a82c85325909f474832b546338da399164292e6f98e0b212e7321e427b20bad6247fa7c52d4d1d4c9844c4a8c14b5a48822c94135a2086236cc457c14b5449a40ee49a940c47730a1c695182ad465fa1cda3990a458734b9be6396a11f9ba9682c8459254310656d60a612d5327112d8e8cb2bc57a5495a3a6853f93d268214a5acac90d1d399891d46d2923a3d9c4a98d23dcc48ec853279)))))
(br 88 (k 8 16 0xaf24e872dc9344c214a5254a12be3225d5614aa15a855489b294288aaf274cc5d94b2b5fb6d1f0af2752a3c941214838f6951bea5508af176b724c9dbfd6a5f848a149391983a3eaf2d4938ee83a8d5647c51cae0acb1069592214aaf9e8b36f90729576294b30bb4aa0a5a967555b4579773150845ad4a937c4c632bb388df0b54d60e52c9d3120e52a6659c75214ae0256b0c5994256a6a98aaa99a868e93729a9d99c33acd4714ab58f855a7633a8e53842b2d0f3125c43a9656156bb21c51d3ebf898cb2d53b8db4c5295e2565d92e41a553d0fa57d54ad9d81f6aa56a622f94b3b3791d406be55539474ad4393747e8e12b192d49595b055b880c6456c1586c7) (br 84 (k 6 13 0x1873f2cc89226cf10e679be9715ebf28424ec346e0e599195292e449273fd7e9b838a3cb32fc48a2489a3e8dab493a424855f8dc059e2248140452adc83b0c82b3d8eb5) (br 82 (k 7 13 0x404a4b3289127a4b328ea84205310932dd465f98f014499d5e53147501176659a749508d4508db1e5491a89144a0385102102918c949615425366228cbf80994c2a9223681266033d105489022567fa66c2afc87509111a6a10c350a3a8123a99a4891bc881196919e8cf4dcc72fe02ad) (br 80 (k 6 14 0x13e45ddd2e55ab69f8f683b2cb330c59b4c27e0e1452d4b9664889092a82adcff1d420c914b96edb1b67f95e816584b9764fa3adb2bd7e44d852932729b21127898bb55d276dc1cb3619a6b5) (br 78 (k 6 12 0x2ac2dcdf44aaa4cc144c986bf05f2cc3895acf36d22122ab1bc692dcbf234db31d1211e5991256b3cbf2ecdb40532b5) (br 76 (k 6 14 0x34c6faecb71a65fb1ccf0ff449660893b90a499cc4796656a44569a59e5b8cf2bd7e5d84492eb72428db3d8e12abb2fdb6b5) (k 8 20 0x46d9e5d98e2cd86b50af6596e598ab236b32fda66798e0975b9fe408972bc9b6d86da6d56cb12655b4c204aca8238902ad405313988fce420547474742cab4d2cf14733e425fb1d6a891a66382cd3e49956d331d5a1865f98eb580a546999e6189518c931d48112e8eaac5c505484cb9888227c9aecb0a2e331614e2449131e5055555a6152141e02cf166389124ab6c59a6265aec1460e2ac8b27d9e59b0c9b8ad678a24492a59b4d6a91)))))))))
(br 136
(br 88
(br 82 (k 7 15 0x69942ca98c4bceca0a8b0553430c2c9f4719887d2b67a03eb3b69baa76b6d05454f60279131414a1626ba2c8a3535024aa24475016397631caf44d7e58d5d44d1d698a36a8af2ed87192322fcd32c862466ba4ad64415866a98aa9) (br 97 (k 6 11 0x414bf2acc50c5215056f93a2631941576639ec41662a69426d0aa32c5590c5f57916a588715c671dd275ddbe10a8341454a358f231be8f98eb3) (br 87 (k 8 15 0x105284d31aa22b0a42a8a40d39829425658b3124e8190c2fca1628d34292a61575596322733147d1382a241b48ca7495215a2829a64dcd3414ab6291927cab414d35d97e9726e238ae33a4e64c9fa398e18e62933a718a5518abd36882b445917ec52843249d4746cd331c314aa5e9b44e18a82e9c9c8c5369548298b8d152bd1a98d1541ea8282ce4689965e98f1917a63aa48613f472331d0fa62aca8c92a82ce50144855b550521495152c52fd2f23) (br 77 (k 6 13 0x22d0365a74b32dc82a8cbd12e59aecdf29a5e84ec97689765ed55752aaca4bd2340c9cd144b9765ec4e0ad3146db15228497438d31f89d31956d5) (k 8 19 0x9893abf2844e58e6f99653c8c4192eab18e6594f3b15b2250352d7e539472f097272d328daa097276324cab2872252a6284a90b1956499224821aa62a8cc72ec95258d31be63c8c6d224568d1aa98a8fa5d312a8a326e33b4c20cbf6392e18b234ed636fa36518c569a1cbe13a6fc8d31224689a6429aa9734c746998aa288c8b2549f5595151d3d9051e5592666234c8737ca94481ed3e5594ed32a4df49e4634d2e0b27b0bb3148c892088c952a2ab34d1465d8bb3110e6f9528914b45a4e54c8c9611636b4c6897a62a8c9d1a697132bb2a84eb44c52fcbb17e62b7d230ced316e5f9aa8d9be69a1cbe4ec69d3434cdf274bb2fd3ebd8bb311168924f2325cd313036b14ad6993125632828d31e51926305448c549cbb4b8d332c972a48290654b16462150525482b156691)))))
(br 104 (k 8 19 0x2a4a131462aaca72f455a326993a4657663c7423ad3569165189925467ab4a32a58e08541662aca8ad328d7a31c975b91b4bc9f5da6c549a62a55627cab2b4a32757a2ac27d53a59564b51d81a8d5746c975b8699773e9ec2f60a3a98aa2cc4558994fa9e9726d77130fa34a8a0db36a844293ebd1aa4fa743aa0a4fa645e93a1b542439884ecc4be24e8faad2d236d31064fc15124754f05da3b374b5195b9024c9262653f1b1564f95a8ec4c8dc7c4090e3193255927274b91f46d278a86da429d24e952b4152abb7843aae4e8db149913ebd31e46af1399195233e32469563f833e4ea94588317d1f4543c9529ca33235792b465314bd2720a55c55762a4ad153052358ec3) (br 106 (k 7 20 0xb329c9533cc31492053a4aa2444829516b18c52cda64b93a44c1d57925b1092294d24491a4293b6925f5114a57996619e69222c7f1e42fc8b2154a349366598ad306523485b48a548c923cabc8e8d2a2aaa9d2c8b330cc5408972941263242abca312e529e5294a88ed24c51f642a11a64dd2d5b94e254a1578af27ca3284b7628df61a448994a284ab62855c8ca54558667966a9) (br 98 (k 8 16 0xbb99e59124894a42bd2144931949312be730519e830974155f23035af58548579448d24767220b314ee52d30da2c8bb2bd2a51857a951d0d32268b52a4e8e9862fd5e490af248e4459a65195e69a48558ea4093eaf1a45195e8711630a949097a9144898a952713eaf15ec394a848994a578af22d1b919132bcc38289f2f493a1ca530c49d868b2bd7e25b1317645a94c32464b91e52abd5628acac4d3b2bc0cb0c43a46579a44ba469150aa44b942518d348d5517e10a4bacda6509468717c691ce3a34c9717aa322cbb2a455a465f1a469a467389869da48b12e51994a8ac645ab2a7a630511d69a8450c6ca95282f48198a76898ca476aad30bd98c152299) (k 8 16 0x4292a3ea2444a6257986bd1053c84e60a42b4d12134b25b459a545d966450cf4ab6a551a6388b24aa14758c89196667a54d34c6aa34e022ecc333c3cb4d5a1a6328fb555848917aa2c05311552c8ea2cd2a38913192353a911069b9012cda65f91936c38a446dc4caf2260a6150a8a89b2bd014a9272f49b12e5fa0ac718ecf07541626d356a641ed151d505659662bd7e2bd13698598f2af2ed861a66dc4c5193a6da6c466aa4aa0a8aa444653a5db0d7aa1089418b28c92a5d81d16d075a665a2459255222ae021968d932bb2fc7f14b989311fd7e9da26d350828da661a44475136999e9910557922a591369986a156a9463a32aaa02244c34554208710f559395ebf2dcb32ec44d5e2aa80c8e4e5db0c4695e5b986c70c35fb3d5aa9)))))
(br 128
(br 141 (br 90 (k 7 15 0x2cccd2f4cb27ed31128c93224da65e8af2958e2765ec659a54c8cac8b152ccd4b4a9466475f1a64c8cb264b32f4d331c49e32cd91923af9bc3349b2954e5197a5d8cd49d1d26d8f2f23a4c9765e9a69f2324484bced1d659765e8af63adc35844a449191299988a3276aca5e4aa464e12a918e8256828ea42895e444c64449e45b555256829ea42a91123ca059acf) (k 8 20 0x2bd6ed12cc4c94a56aec56676cd31ccf19a5495a5b97a0f244adc2259b4152daa4ecb765a8418e5eda5794a4995793a4a59a31ccf2aacd49d5218eaf19f3b16266b2cf2252cd354cf3451a152cd2f5432315236cd15d8bd32d571552954e1552d90a8d285666597a5dcec2cccb2ee77810a1599466589528d7a63ddc5d9665ed642ee76a68a52265f636682c450a1c6324d9a659765e94d41c8368cec29aa8ced736059a6597a63c8d5e2f4cb2ecaaa96adc8c639772f33e4f1923a49ca14c57b2d26e63a628e99a12f3b3d967378c719a59e76bd3550e3353f15a5eced262f42c63a66c8c5e98e56a4ebe3354d1671d19a4b6628ec8d3e0874b4854d92ab3264a3474a7354c72b59ed3)) (br 131 (br 140 (k 7 16 0x13354c659be6a99e688a8a66bb55cdf6186190f6732d3d57ceca98d12f6775915e56455942b12da4894ab5618b1564c74a5be2c4bd65896ad59e18ec3246af688af37dab27176638cb5a942528b537daa4fd631d196578bd254a527657aa491225061f4b325471224d1288af2a4b6244ca112bd2ccde4ec852c4cb10e4fabcf232caf4b8c327ccf5a8aaaa2baabb3348d294749da5e91a52aec9d42cd) (k 8 20 0x4ece549276678c34ec32e7681abd3f22d564b943414d53719e43a774b1969da92508b128ccd5a867aacb52866f1d09dad58643a969bccc18667c9d5f52d6a9bcbc2d4d19793d52e762d4a12963b2d0c79b8d53349793a5b2918e49d4727f3b176679a34b558d196c94558549aa2a52f5ab0cbd14158b0697b4443a7acb12f5ab3c9eacaaaa628e9535548725e72cd938c34b4bd35457b449c8f294b2e662953b2a4cda5895334b11946f25a7925d8f23)) (br 129 (k 6 11 0x1a2a5a5a67cec196915a95eb4a5b3109327ccf5cd2b698a12d49f4bd299b97ecd49c5d88919e795244cd556a1665ad04bb3354233c95a675f5cd695557e14f3f51c90ced2b698a54a65b1d) (br 140 (k 8 16 0x51cdb58c6f96da5aee2f557b1cbd1d07317c4997a6dd8d7797896cae3aaccfc5d9beb1a3a47656c30bb66986528b32ec61976df97cecaf2c6bba7695a3a57cdcb19864ed1d16eb356c9dcfe5f332665e8afc0ae615f475dc9731d964e469c8419d47668e63e92252cfc6992e65d2c579964d8afa3cce761479dccd7731d861aa51d3757ae69d9973334cc70db335969dcfe3b2319a6a95b54ca4a6ea0a4c24d5e659ab3b17aab44866cbc731f54703db34d153cecab2be7e15ecd2a6cb28ec75289321cab4b8d50b147acebc8af50a958632ca72f4bf30c5397a5fb34a917ac727e4f68e21d755e6aaaf16752d754beaa90a764613655a46934b53b0895a9a2cb27e96af59f27) (k 8 15 0x9dd2d9a61ad4a5afc67a7e999335fa6f1d0b52ee3a5ecb54125b29276969864cca4d049fb4c9dcdd2d8ecac4752d30e57251864ed565fa6e16a4ba7e67d046199eaaafc67cdc5094b2d8ec9c32ede69a7e99854a534f66899d3d862a2cd0cdb799699a7eaf266a5b0e762bc9d15b15f3b478d64eecf3d175aed0d3f13baeaca3ea7215e9d9968f9e95da1d1c9799662eb74f2774b9386599e32d224e586b513b4c93b9cb549cb366229ca12c45a64e63a7e506668924e30ccf9d92fb9a5a79162679275cd2d3cde46997e6784eac5a263a663b23)))))
(br 104
(br 156
(br 105 (k 6 13 0x27c4b93eb12bcab2b43fedac08fa4895eb18bb2c52566a63190bd2edfe6395e2ed9b1524a2be2b030c59192e2c4c52ed9a90931ac8a72ee5f1d) (br 85 (k 7 15 0x484db52c58c0c8b11f2ce90a4f234c63a4fc9ba4f234c63247606484db8a91522a8713eb125b5983abc4f84e9d4992c49e9329127d5e9716e629272bd86a9155595258ca0690a3a4ae2abb0919395e4fd2747c994663aa3) (br 75 (k 6 15 0x14d1259d8cd4f5fe8ec64aca775552c678cd2a4b18cd053505323c6747d1541d5e136b15395a6299e26d8e13eaf52cc765c8c8fa472d) (br 140 (br 55 (k 3 5 0xb128cc72dc4ae2abb) (br 50 (k 4 7 0x274cd244a5872952642653b506aa8a9aa79) (k 8 20 0x2bcc71474b1075799a5498f2322a98a4b3710a3aa2a3886d1ed69534cf45716454d5bc915b39694554daa91d2c8af4b4933e91598a0ca58bd91a6e23ca0d5531418a43f9234c51541d5e6394623c552aacd164499f51d4c506331323a9524298b5564a588b12a5aa3d0bd5564a3a90a2bca38a8b72a5aa0ab5521498c5445716aac94d54191c4e97a5b8cd549468e86aac43ea549924e45a74b699aa941944474914a8ea428af28e2a1228f47555928af2a4a36a82ecaf2a95258d54850bb7fa63151214f51eaac944eb544891e3ea55065b))) (k 4 7 0x36d374c439a966397b22d5f074849ba5715)))))
(br 140
(br 142
(k 8 19 0x13f4cd632775127f5d5652d09d9f947838734b93e60d2f918b767d5417451aab7bc51474eeaa0cf75a0a5bb517347e7e9ba76b8ada4be5a276b38513fa893f96aba5b66f952ba2c4c32acbb12db39b6acabeaa1564ccfc9ba5b0733eea5516e5d89dd5559c28bb2a9149ba76968af2acac98e97adc97aeeaa65066abcab2dcbbaa93f4bd3319f4119e9fd7559ba9d425ca0c9d62679865bb54565556595557a762648127693252b22c9224c96234cc70c783aecca1769d234b11a8915448d229635464b65)
(br 149 (k 7 14 0x32c854566254a4451a364893f4ba6212d4ecfa34d3450d6c9dcc576122a14c57a4ec7d495631316251893af54e5491f24ab128ca76389f4bd76cd17a5b8974c576ff09d31d95214d5988ab3d8419574d54d2f8aa46c3) (br 93 (k 7 15 0x654cd24a96a5e9ba662ab4d8d9ec594cb9daa6829274dd1ba68cb46eb6972c6aaa82a4a96a8a3619b3b2767fa9289b0cdb9388dac66dcec9dc9d4952c61d1e5a276c32dc9f0b741a9747998c3abea5d949f979275e66f070ab2a64e90a661fe93a27650de69a7e5e095a9bfd6d49e6f1524e7fa369793e6589f1964f94697a170a4ed3328ea6a77134be0a25ea0a7c7332e2b31) (br 79 (k 7 12 0x50af4b729c34d7a25d6f130b16996e9b14d555479893141ec6acabc19c952154234d32246d32bca35e8835494e1f455114af91e8549562cd17a668f6459625496e44d0748d5e2dd374bbfc3f883a3f3348d5ec3) (br 72 (br 177 (k 5 10 0x49a8c9d34cab29ca90aeaf15e4c4af51adc558af22e0ec3) (k 8 20 0x28ccd29ca912d548a74eb0cb70ae9199610d86af156469a64b946668575794e5487f22cab2a4af6189dabd1b28d6f551a64b9466694e5496e22c5499b27618c357f4ca8aca92aba96a824ce2a988454556d10e96b4b31aaf1428ccf5e94e5496e1a55e29ca961edc45505a0a4aaca5aa8941495319d91b4b53313b3baaea45b986578ab34cf6196af29cb72a4cd368bd29ca32a59f9b24a7faba98ab282898c55055d525a0843b4a4ecc515aae344b5418392e28d9e24f415462a25c871150524e669b515aadfc22cd32be462be0e34cf628d9e2bca72a4b7369854166347)) (br 65 (br 177 (k 6 11 0x33432cb77f9865ee2699a5f3f19624d5e5b98e22cc717d870725e2152fc2a0a6acc4979b67f95e559522bcff5b92f17d8715) (k 8 18 0x669ac7d284969ab311328288a2a8ca6aa4a3d1aa9296449d5e459a6750bd9393b28f275784ec9c7f22cc70beaf618c728ca92bc82ac59a1567f22c972bcd37fd54999819d89db35816564e536627f9334ed7b155596469899f27276c734e8fc50d59893b918af839234c4be678bd997312629d9ff232471529663ae6b3c1c51d2f939fe6d25c2f48b2acc74e92e5b946cfaaedc8dab2939fe49d4d9d85b99f3315e93cec91a5ec734e8fa9193aa8cb59547838549473fc9321d5e5131e464be2a48d070879395e6689b9d8d37fd54da46cf62f48b2aca331d9f9b1414c6468d8b3ae73b5064e12f4b34dfe227234c451c1c7b18ecfa3e3424eaf2764628e0e678cd30c4be0ea68a92be468a92f2714b83a3667d6469bfeab7f24e49e6627b2727ea8ced3191a3634dfe153273348b19aa30ab918be83abcc734e8f71)) (k 7 13 0x33c519525399e6196e63d2c3c91a152792364e89c8d3716e639bc2629b5891e5198e5794ed31525555e5386182bd553242abd9a2a4a76785090a4eabd96274ab284d3214cd5e8af11b32d5f555b8af264a710abd34c5790a5e91acd2a48dadec675)))))))
(br 164
(k 8 19 0x13a4b93e45976ff30c9b17a5d95a469522ca3a9aaba8cd9ac4c604d2988bb66c549aa5e98c1c8aa4e9f915356431d50d048fa5e93a562b4bb4ae2a4fccf8e8669b6a14bd1d839312428ea84c5418a9468cb2426da7aaf2a4bb55cdc15e33d8d2b2ed2f89a0e2bcbb15e5593e5da7463b163b2d0bb4ce769ba62a299a2433b5153d50c90a97334dd354c5fe5565e968cd30d259595517731838669d4a692e3d99e9f4ac9fab63e0bb7fccd3f15a5dcdd0315b1f0c761cae2a24aa958c5b95e6697b4718aad18a21d4666cac6295a5d55122caf4c8a13145228c57a64720b6b1a9aa12b492454c554aee2705056cee429fa6a9ba664865e96a5613e3aa5662b363e13e55aec57b34d5af62626e8fa5c9acc53f8e95309f5ebfca72b4bb176ab31e2ad3)
(br 168
(k 8 18 0x4dd3d0a3c0c9127d5f55e27314b48acac9aa5e82c845c53f57a966998f2325e9199f1b0d3b9a062765b1d236335150f58db18a1a369fb89074ed2f4b5034551baa931505354b521a38812f55a33c6698e69d8c91a5e8394296a068aa375520a969a662921455425eaec4c60a908b12f5a69ba5a91d1c8da762862661ab4d244c1e4e6428ad81abcaaae256a5c3ea7461b1c7fa2661aec9258d712368ad5490d1cad06d5891b2c57a4b95a31542692cda4136bb2bc56a56972ae6e314ad2bcbd284ab91855ec7314f4cc8da3dad24ba7f250c72b65ea1a7e4be6e9ac549d93b979ff2115a63c8e0a1475c4f71313190c0d2b4951b4748e8f72315e5595a63c54b4a7a3baa68e90e51a5da6991134c52546d1d23a996982c98a4ea5e5a19e47a87250f23ecc4898b25ecb44c95b21829254b5214755759)
(br 152
(br 180 (k 7 16 0x48c63a4657c145194e5eb4c4b54282956699052acaf2853f4dc698e7134b52349e8e832768d88f9e68e4cdc448d1b455075515f4dc8348cab5793a2c6a5c7d211575895e55c4c97a2715699714b91350d074bd462c6af26e369f0b12f45e8c2a1234d22495613ed32429793f052ad32bb) (br 172 (k 6 10 0x9d35458a3a5d8c596a5c46d1d92b2a52f0a5066a46eaad31064893eb8aaa4b63a5d932ab28e7f9635c44caee26234bd968912c69f5c5478f8ff2ee4305) (br 76 (k 8 15 0x4146992f4ad2582a47554d53d1234170290d3491dc48ea2a46d15aa8a3a5f5523b5d5366e284b12acc52f51f9193f51c4fa0e97a568aa47552af4d4f60b99246a5a6e4ad474f60bd911d4bd35535219b889455a65360a9189eb15155548ea8eb6a9b37236bda6690a4f23115aaaae9e8a3a6c1733b9115aa9274ce460b147733554d54d9b9234554d82ea43145545535699355366e918d5316fa4692129691cf5355360b79) (k 8 15 0xd34b4579463a99a5e91a4ea7c62a2a911a6a0a5a91cac4f85ec14ab57d358fa6e96a4e91a0e90d1c81a5b1d17a6991a47d2d485238297909230884bcb32aeea4a6a7624379a3a5b8d4184699e55d1c7a2f4b716e6dabc5199a57a0c961053547dbcd1cb22bc9731cea54d2f4eca0b13474892348483e2428cb72a6af829424695696d8d3e5052d32cb134d27274ff31c415626397acd95818b795794e58a844eaad2318a90cb63a89))))
(br 172 (k 7 9 0x4744b976a388d8ecb44b6269a9079292d2b6af2ee3aab24a4fe3ad32da9e867d5d4b9289f09789aed4796c14207134755624aaba088ed85259689f9ed4d276971224fa25a619f374949d99a61c7c67c0e0b21) (br 176 (k 6 10 0xb727eb119a8991a8ee2450905489aabc8d333462474d525b79ccd043368209aac59ac0b1321a3869d8c44e82ad2428daec4164347554d36924696850ccd232ac91957254f449626a2cb682a9) (br 184 (k 7 17 0x60462aaa92d149125aceada92ea448d054d52d0668a25b451eada40d2d8e9152a5056692d515a93351dcc9154890519a8a9e4937937a82a2a9e90548ca154e24125554968ac487d627322a4d34892d8e96466a4b69) (br 180 (k 7 15 0x534a1a5a414cfb1a7c414a9c0adad4ac6ad30a50d379aa9a96a7b4722aa695255a5a82aec97a36107214b52746c62a872510692b0266e7483a376d4f6c6105b68fadea8a7914392a7a291635798e49164485074552582a4650aa55a4f5354dd274b52341e8e234a697a82a42b6a4a9e9a41a752a2a7a595dd0555) (br 76 (k 5 12 0x9aa7aa6b4caeacad08cfc8ada92a7b372f2b6a7aa6c8c6694d7fa77052a49ea9b99) (br 84 (k 8 15 0x91a8f896852266adb5d20a4b9562eedaa5d353d4b49584fb362a9684db7a91514cd92889a3691e04dea44cd9e87d176c52cadeafac0ab44852b41e0b6d20a8de7459716ce8b262a868ac9460ccf2ae2a82d575249492b3aad4acbb51c90db48aa0b554f792604cd5553d494829ab6ddc892a570524a95aac57c8c82aaaa1c4d04b699a9ea5a5d45355f50a4655c553d1234851b629aa236c5a2cb4bb99e978cf90a0e8ac168379) (k 8 18 0x8ed756d24682d352504a99acb40e3a95905b6b3a3164b4124b8109b9a71d6054b41482b36bab6aca9ea5a4741d47a2a99b8115e6998e668c44148d4b4aa1e90566c844a98a2f55e6999a91103899362ad2d8e89ea0b7723a4fac48ea8b3526d5e48d152f5a630d05639152f505669e682081c74f35d5b5654f52d0aa3fcaf1e8a14159a2bd2244d1d20a415629aabc91a2ad320ac727e8ab34f3411c83ca0b5d5b5654f52d082ddd352c55e4559a6384aa0aaf17acd31d134124848d378e99a8299f5d5952d4f45e95f2454d50945474912f5a63158e5dd04b223a188cf9092245496a1c2df067520e8ad7cbd33c95a43053cd04d379))))))))))))
(br 88
(br 140
(br 80 (k 8 19 0xd55945b97f052d4578fa9515e69986a712a8d16a4ad744a97a2d4a53547a14a89264528fa791087b1b4a5d48b51f48535495c688941d23296fe1e499b892e8315d9899a25e0a6754a4a9641659a468fa4e9be5997a5b97e61841c1c975a931204316a87d4ad54898b5087c29aa854159a7f8b5618d352cac2387db29962f43137d652fccb8286d57459528314a8a52fc975aaec3392637c97bb86db18d52d536348cd2ecfa438d32ec975288dcc5635792b2af2f1052fcd5abcc5332f62610ad325cbb2bdfe9f1022c231ae87d6154a2bb51b2aaa2daaad74312053b2656a0f281165aa4cc5dd456110f5d5052b1d) (br 74 (k 8 16 0xc727c93a36a0a669b852b0cd3354c7b9abc34ab2564912c84636d1e35966bd1665284696a4bc74af2958e31cb35e9be07b41da45d9071eece3110648977832cd861f4b327263a965d92f554ada66acec27c932bcff2cca5698bb245862dc972adaa63d5c93a364ecc332a59133ba9b6c1c7559246aa0b29dc8c639eca5118af244c3295576e4abd54af9873b3589130cff1eca547b2c4fd231eca5658671dc976997a49ca56383dcfc7fc8cb3295871f) (br 62 (k 8 16 0x99c4ca5186639ab273fd1d19a619a6638a346cd3b28c737f1e9314d42a0a6a8c726f8fb48c74c885494d566a36215053549911acddc9253548ea149fc14a546f56484669a6639777346f3a24652b0cdb354d331d1bb2abc6a92b2ec9f5f8cd82857a7c9327eff698d5559992049346d5c9c94b474af2958e23e66106c719cab93a36156c36f852b0d76699b62aa1b4592a73305114c2a1525668958f2cd274b72adab3b15e20d8e6994d554856687934cb32adab1f) (br 56 (k 8 19 0x131262834e49f2e31d2eca8a9a19a334c3a694bb5564dac756a242555451d564a5b288f88165926a5ba8ceaeecd19aff30ca544c9ca42a8a9b318292b27c4fd3440c75aa3523aba9055d58d4773a536ae6757bcd10535485988d2ac86590a6aac6cd26c87564549a4a54186a90a41b345e90ab29aa872625a8f6c329ab2b52a8905989a425a965612eb50ee65966a55d8a51aaff4f95d5663b852ae8f9965f89c93e5d92e9b334c35a85511dc296acd428bd1a4bf31ca8aba4af0abab34c382934b2a3e4ec3694b634188532d761aaff44d3e19ab5596733d0bd4ecd62aecd27c90b0cbb2f51e2ec9f2f56725) (br 38 (k 8 18 0x914e51d0bd3387a4fab248a3a8f1214ad395754d5a8b5228aa20c9f24465a832b4e54d828816acc4668a38843d4e52b2456a1215f68eb4cc5655754d828816ac7c3c93240941565315a4814699a25f3156c8948c9714124d59988df919718392f55276319333d1874d5a91d3354d5646f52266ab2b5ba82249748ab2b5b289ea6245a448d1e489228794857119a5b8d2a9205aa1a64bbfc8744cc730c5a986912aab09614e56f9097d715696a595a8ae2aeaeacd2fe0a1074fd63116aa8303caa58b8392e9b29c89079264912259a2a91d46a3e4a59) (br 32 (k 7 14 0x1b4812a48f96d576622bb6d18a0c54abb391fe52a632b4749117a47c944756abaaca8294a3345508f2fc9b064bea682faa2bd98849922bd2a60eb5356aa294690b4813567a2462e30748d3f296f2478cdaaa0c8d34e4a59) (br 26 (k 8 16 0x1523ce349894a1771a8311a5a8aa4294a3d19a5794a294bd2147a354bdc6afe9f23e988cd349fe528432b03f36d5d3381759a67108b54147a335671ab1f418cd3553e3566339165ae8d540c74a8a9a6d49899a52d3444a9a5e8ba3091b5d5a91d14a66ab28ee76ea475592a2a5b28a6aa2cd294a691b3182898941dadf4ace558d0634d595aa0f331335592a469204a50f240b5452c167a11a4ed6a0a8b51b57b310f236aba5ac746916a3cb345ed64a9114cc8d240952d519b05aa8d32f2832f2cb10254a245293a8f11a228c24e8aa3490236d54b32f64a59) (k 8 19 0x48954452f46d00a123051aa8293ec6da55d988354b56696605243312969a294d5aca3b85141534576cebca3e484d598a0ca095290a46c65855d5045a8912290331a39415754d6751f2ba7f96a228aa8294a6acc656081348aa22ad4d59c8312063b6d10a4688a2a94a31d1e47567250aa5e9324e9952d4a8ab3652b3754754a4c60a5951d6a89116f36952cd2748d1223c99a2fc489e57a1dc9b126cb2fc9936a9a196639b4bd0f2cd5a6ba2f48d409544ea3aca87aae902b8952ac99a2e8944891a2f48d574aa452461265f8bdac97e622069a262bd2653b534b7864432a60e31d2eb50f24c85d40952d5aa88105fcc53f534be2660e31d2eb51021699a45186638c746c1447a942a8ba52b567a2f48332d2b2a254a422a2a5b89055ede44751a4e94a2757a8f0ba2a9025e8db5518e619265eace4a59))))))))
(br 156
(k 7 15 0x23a81a3ea6b142c31d47d8b6d2663fcb381a3f254f42256a5996e5e8fa929aa6181aadab517140a42c54963a224c55152b49d2547606494c552cb583907574bd496aa2a70750d3b4cd3f17b03207712ee9b8bd2bf3a5c4bdc09556654d9dc8d2f4ac44a4aa6c860b31)
(br 160
(k 7 14 0x8eda51254ab250832ca143a24792a4ab0f371416f2c515a3148f4b9695e51b9f967251791c5523ccf482a0666435368b257891ab97a20a7d5b54255d8a40e3a0f3131771b48c9a9ab1d1032528e4fa3ac5b4851903a3c4d2748d1b20682a472b4748da4e44d23a395d1b5354963b694491b2ed475552740d2541caec76b331)
(br 168
(br 172 (k 3 5 0x49492a0e8da3b31) (br 76 (k 7 20 0x5b53d49482a368e9aa1232850a48cc7829aa7d2269592b91a3a249366a35505e091326b1dd6882c4f0a1633ec14d52d642ae87d574825e883ad4829f4b29290323a91a77212f58a61491a973535525414e331) (k 6 14 0x2b47d4f5252da9ea4a7920ac890355e2690a468da568e881a771341d1b28e4fc8c1f66aaac748da3a90924aaa8a529053e9648ec94a3aaa4f8794863ac5b4cc46547d6153d23691da5253166389)))
(br 172 (k 6 11 0x14b5a8c0a2459b4b14226d24dd67250cb2ecc3314d55591357c89a251d2e28eb156a494a53541a8aa529aa7d24251c8a5e8d2c5226c6a3689699134757e1a65f9f6ab31) (br 176 (k 7 15 0x12b382a9a56493329f31289a568dd8c4193eb1e04c4a44afc7498a7e91b1233656488bcc14a14f882d1d4d4eec620b89d4923414b991a82e273256a3b210a1225252b4d249489c093b48eda51cc524682a7d3d494bb6694f8e85ead5453548ea9417f478985fc4d374fa0e28ab68c734f0b478fa468da3a894944868eaaa3ac598da4a9) (br 152 (br 68 (k 7 18 0x5fcbcdb2ad5341457ed2aeced4d24682afa24b020cf033fd7d2071341ca5c8d270cd418d331d1abbc7ed20f4bd1b6bc916da48d2748481e269a28bb51f59d63447d2744ed37d535252cd1c1e485698cd4590357921495be519132d244cdfa9c15074949aa5e82a9b2128d1bb1a7c16a91af505486daaea4453626908b6e647924521828c4c4d05afa468dcac47d3b9b96f143aeb7d1b4ce471d) (br 180 (k 8 17 0x2148d2f46d06aabd1b1e8a2484aa7d051699035f85fd1d5527cbb829232f45ea6ab5514d511d36a95426904754a8288bad28e9eaaa91a3a5acd4bd34904698d52d5420bb8290a41b34d52465a9aaa12f5324d20a6993f5f9422141450a4e8aab883a369f532391355756d4296a3691a2d4a5349242656aa29aa528d513a69234fa5906aceada1546b68a454d44d68f21634514a522a6b713e9232463d5c45aa849a14a7d2c905154a1aa881a0e90a36cb36c91b34b72f4bf4f8db2dcbf30c529f63a7911d2ee6ae0ae25553522a42408794dd232c955474d325082d557123e93a26919b7474189fa05218e85f9426d2f53e1345523b212f532c5) (k 8 19 0x24293a4692d1c4851b237236596e6d97e6697a9f11f82a4e90a468dcac9aabaa2a7a514fa5e891dc64a591635c459614bda2abab6a84a38cec50b5628b29123e81c742e8c23c90a214b5234bd829aa35555474c6a3a49eab355c49a9e49120a6ac84fa21505354829aaa1268822427d184b2928b535505494e215461175211225198ebd629215c55d2f4cc8fa3096426d6a2aa0a714942ea425eb17720b535505cca8446a0a3c9222c9f52520ac5d4a64a2ada295053e92220a7d2f4b2091b352b50c14d52d532928672445ea658b89))) (k 6 13 0x28e3c96db48d5c49234bd4752d37414d5bc899352a95a69ac54d45a8f2b49234df5222656c8ef22a4e33d179b294b2f365b4a7b25))))))))
(br 84
(br 140 (br 106 (k 7 14 0x4ca6ca33fc9f29490902b0907c083da2aa1b695527eb252b0c50871254a713ea161b342256acf18652aac2b23cc84b21888241c9f4549750902af272b3057aaa94a8541b68579fea1484579fe593487527d21ac94ab7) (k 8 18 0x41ca52cc49cb78a84a9dcb7838be52966c307f49d86bf12aa3aaa122ff30e724fb3c1230748cb361b7c4a966389364094ac70413591e40a3e4888326c7fafc176052470a2e3851a89b6723d1f388a514b6110421cbf174e22fc828296a691866f99e82a44b2176c3122df50af45a9665f84ee574d4953951c5f9455915330d7a3b9277138841937255b44d22aa3a736715735de4aba54ab95f5510630a3cb315e7d27e8230c5a87d82a4b3923e57d1c6197e8dcac5a97e9f90844ad51f24cb32369faf52227cbd1b47d23427c93aa92b1645ea45852e91a2525d234fb051414f8c395a8e27d2bba89f15e5f97b052ceaa35256aaa8e1e8b22510648a542cd266d98641c974fad542cd)) (br 156 (k 5 7 0x41c5664a9ec151f4545fa8291862a57255260b21) (k 8 17 0x17e82b14ad49482a6e558ad5751a96a44a6a04ae979969a90a2cd4a69a4ec56ca54d596da48c9da532d9e882a8ebcd952d92c845e45da9ab1db4208d5348fa48d9b3d2ca96c96422523367a56a4b21b8da4949295a56516d106434d5145da8eb8a432d62a84a3a764f51b316465f93b9b93b5365a2372323456a5d4b2ac8aafc4eee32d94d8422b054dd2d48ac21fe9d95e61c14792d482de450e0a2ee6f6d18b611695858a5c54766c96435955418a66dc466a3ea1829155fa6e968579fe1e4c32bd8a28f872576328f3f2bd9b050bb355fe57a4e3499a8acdc89cb6434913b50d2b40d4b5164a918ad2ed2b8d9498a85665a4995ec6aeb134141424995ec53362644d6a82979b2a076d2da2dabaab3054555a2da2d3358b49049a5a57b16261f6073d20a5d97e62895c1457afd9b2590aab41)))
(br 140
(br 72
(k 7 14 0x1351e59b3cb737cdb2ec294836985923db66f89b90e57b4cdb3fd66bd1f4294b3619be24ca51d59669898a4ebb12d5d90ec3274a309528966df1b6cb14689a62d35e91aa10b1a3bab23aaae548eaaa3ea35535994665851944cb27d6f13e469f5765546549b9d02a1698536c145b47a36a94338a2955e8bd5bc2cc895e99c2e8d2935a833ce24dad4a528c47aeca71f532cd)
(br 68 (k 7 14 0x23b5d2056a16a32a0a52d1d8127d2b4e57a6acc424ca35f8972349f5786527295ddc669ff2f5948d5a93b210934ad1d659be6984f88357c14a7194851062ca9449a3ab52cd9a2d565195051a6278fea514b471be751a63f9be9f5e8b68d22d4b36694a8ed2427e9298a3bad13e8ee145aa05aaa1) (br 64 (k 7 14 0x9b3fcaf07527d5eb52751d1b667a9418cb36199669843bfc9b1be23c675db0d7a1b47903cb0cd327f0ab78618f2352f48f34ccb96ad54aa12347d08eb4d662bc732947720c715a8db28d210864b8d252ad47d24e21e0e8a8db2894e3d94ac313e8eacd42d5) (br 60 (k 7 13 0x5f86727d7a7114a6a9842d4a51c4bf5e8b5668fb314848a94a30cb74a96d474622c9631f6420994b8da1fd6f52abca70ce4acb225d4955d3e8eafd9a4ad051865b90c8ea626599b070750e8458c2498d4652ca956a09f3d9942519a619fe950a3aa9d4b51867f85d2d49566c5466c1c45465669b43f88769a957aa1) (br 56 (k 8 15 0x105254bf2ed1f1fe4ed491a51f66ad45aa942fc9b5a9265294e55966d530252aca4f9635dc5dc4cbb93eff4ecb3a884ab35279c85a94b8516a4d19432ce662bd042c74ff274df5f966274a56186055752467959491b47a2aea4cacb25263abf09930c314a8ca42a2a65aec2c976b36689f166c32644cc744cb340e8852ca956a22b8165421e2a82cc4414b5959155d8692650541b342d0249cd9a0d4491d56a36a957aa1) (br 80 (br 106 (k 8 15 0x1152cc8d3349f0eb7515195a3a335754f9246696a990b71464b8e867958a32acb726506185990c4ea334ff30caf25d1d09230a953e950253293a2e85aa2b813a86696a4e932428bb1d4ac2951d3289a4c91a2ea7c1668386515c09d41210495b351d18d2457893a67714a59a29299dc63a0651d34a82555954752d4548eda42744a668a9a4f555e515654bb997548eeb6625905ab0c619f45ab365658d314f8a36c59554432df41ee152d29ab2c8c334d328d7e4e9565b9ee8f21) (br 94 (k 7 18 0xd2cd07f99cdabb062a31465d27430cce2c87f265760bb33a36cd30cd34f99489a4e7f9876503349b44d31a88323517654656251764934827e5e91b35273fc9b36951124a32e93b150d21fc831743f9a60e20c8659ad4438bb6189f2ec392de1cca33da7e91a0e5f9a4512d2d8a52654b5456a25966a5434f02041aae05314e9813696a2d4594c4627513e4189f3f97607f419a56a3a87f34cdaa5) (k 8 17 0x294348678392d2181d1649352966c30a561afc41cb361b7c24c75838864b8bf52b2c5254a49b4c4594e6f8c308526cfa338769f10e30c875293e831854aaea4294b1d57818d5f4153e95c550725cdb12e93264429062ca956a2d4a52ae590f43d90e28e8b21caf6199c6052a2950a5ac7448da6999234cd2e9f5f9315c48dd8cff1a6999471d598839668d276b5aa6a3947399967b2d434dfea516a52cbc12e991eccb1392f41c97a3a90c4d1bbc9473fe56af91e9f1323d94647b6c19e0e41e2a5284719c8b1ccf647b0d76cd))) (k 7 18 0x41d5485295052ed2b2e24eb5a2d3550acaa2b4955052d6aa429052d49a315e94a6a96417ed5b88dad694a7d17d4a9256d55511e5990665085329044d092955e89890ab36a944164955a85d94a5f9659a6117e598bf28d1f12e4fabcbb6693a0c24d19f3d19497176b319e59a556b21)))))))
(k 8 15 0x82a2a990512cd323c94747512b523a4dd0a1a8db30c8d13e5d986599660a2ed1d30e2a2bc44db64f926cd166c35ad248ea2a48c3691b052148e987154d6520b30545692215122d2695e45ba256b61115194755d5054d65225cf220acb37cd34493222661db51522a6928261c7692ad28e22abf2cd321563fe829b92f96c744b8f698a7c98a2b2b26347a4922525794a6c2d52e21b68221cab4142bcea2e8871d50553682408af55e25122b4569022b4a23351da0a26d2244cd2c857922ff49cc333434eb69f9374ad2f1d94861c744155e61cc4c4902a0a52cda4891c4c5d92eff0ff48d6d4157e6d9465db3532c5))))))))))
  · exact (br 99
(br 97
(br 131 (k 8 17 0x2e4c1047b993b54ebe9b8b61228d3785dac4a941c64ad139246769b880d55191774193867c666649e624f65a15e8f2dcad8e9274761a8aad42b4715e4b92729bc653524e9ac34cdccd312c29c95b1d1552e4ad4aa7a66ca6760b99dc9d334c459d594f67699c66ca4ed5f12729ab92949c40923194f4a1a4e99c05312e65ac90a72bca52b49daaea9a8693a676724e9be7c969293864e4b667910af93a6f8319256dd52a13b41c9d374cd2d4a45caf3194467add) (k 8 16 0x1162d5050ec4bb1dac5b1ed532deb1b56b5a6ca1a722d4dd609378885b1cdab58d376f8ad37c5b9be5b9fcec50cbb11c1f37ebe4e493379066091f3250555c3f5692d25a831be22305112226f98241d54ad9bcac96845a774d2d69da5656ce54331695aa69db063f33162529522729d90ea1a9b37166471ba8a96c4e9bd6e37d1e414529669fc7d374e53523f2b2731d454af568b50b590a2add3258214a8ab74b188c2c419191724ea624d982c9374836f8c14789da571f26e41abc349069ba3ec956896d64244e16ea55212c62327))
(br 133
(br 100 (k 7 16 0x4ad2d2572147c9fa620fa972cd314751f4c8994f51d4b51f4c51f391315bd0c9f8338e25b91f3b12f632be9b4987b276b734836932b72cb8f69c5757e3e555014c4dd262b781c6c414cd27eaf92e9523491539314d93a12ecd255722761b896a72757e17e4b9ec9326d5223f3f12a80a5d3158b7c9093f3748b9593940e3a3763ead101374ad908d65897ec1) (br 95 (k 8 19 0x11911130497294a717cf62d4a74599632c7b445261eca32065dd471114a51b7c26ea54392651b2c9624c458a3498a36592c421624592c9304b659262bcfc43a7747197371784b962539ec88a2c3da4c5a896cb1ecac9fa6e277114668e2068aa2299222b19c99c9b852dbc67275038896340cb5cfd962749e91266a94c509633ac5be27e4b51c744ba060fecb28c8b9595e4ae22294819972b8a93f5350537642ad2728ea429893195a6f01) (br 130 (k 7 16 0x454276974de7e4ad21bbad26ea2a22aada6957246c2b70ce51847a5c25eaea4a773f2de569ba6a30eafcae624c4b73865a2e4a92d48f384b74de2a2772b56ce44549b92f6b5fd75102669c3619582dcb29753457e569bcc52d456724851556b2c12eb9c7d21455229c95adf) (br 110 (k 8 16 0xe115aa392257e3a9ba2a8c9554651f8d91d2465a304ad95a628723a8aa322b44cade569f8b79692d4fd4dcf888cad1546d1947d2dc8937465432872b5ac794b53fc191f4652db3a548fa8e9b947988b70b95292a5bc44c1262a795a3212233953555fe3626e9fc6cdf2de3a47d11236a3cdc88c748fcad5b3d05f21c238b63792c3792e438be564c52ba383aae4a58e90324c7b25c871bd2216c9f9bcce4ad3f56a8c37afe2a4a72d656314a92dcb5a3a3a28a4aa355b21) (k 8 16 0x28c8f27e8a952b737c2a4b90fa5ca949d958ce48b040deafb04cd2e48fa1e5614a70b2cc14e51148a3a4fce180844722708b926c9d2dd97552b266963390cd385965b8f71d2723063e9a895889118e9678aab42f936aba3b010cb2dd6b4391157cb7398be9daaf2b9ba5c5ad1b438be18c7b4d9579d888cad1d4e5012929ea628d96d048a94d3870e24d2e378ad405474d5312371d4552b9b89ccdd1f4d521456e6476d2256cb4e5155348aa3737304adaf9150954c8cf1b29a98a2a52962cb2dcadaa975534a5272a6adcc196ad48da72ba93f9a912988b746d4a0cb9fa369bc0458a44594b85891f3927280c6c9cadc2dccd2c6734d5a8df46d1b19)))))
(br 103
(br 130 (k 5 8 0x4de56b725656ce42e4ad314e10ad4baa6560f6a0cae6f11) (br 136 (k 5 10 0x31423b854e63695cf5674843143ca94ad9e8871ac79ac94151a42dd18a5c9366e9072d) (k 8 20 0x1551948eb0eb9abeb50c570922dd1299da3ec92365ba6b1920f2d12b5b91f40d5a09b20f36af88d57d414d52d466b33b2f6b5ab7374cc8b0839dab64d91699d9e0e324b5375192829da3b8311f40e82506b29aa528edd6367914a14a8f2762963e95adc5494a4dc1c419925ab067a6b0c52e4b39c8c940d5a15a2da069706940d5ac96091f23e81b24a7a3e4766edd466368709b4ad6e32462b75190a99da3f378d8c9293374b58321152538404c55ad049aa3e9dc653709926c9d2cca964a327b8d880ad48d0a92d4b31a67696a06c912d53a6e8383b344d9074683da5653637030fc5b4b45396ea6a0e936ea32a3)))
(br 91
(br 141 (k 8 18 0x48aaf3b4d54d13b24c5298269bb935c4898ced4d4d562127115ad3b8e94d4ed1d5a8989773b4d449c7454a2a8ead51b371962af554c676555012e4b14c6beb58b491a950bb3b91ab4ac45da073d4856b4126eb1a869fabe255392a4df2aa98a1a9c9a486a625c8c49b8fc58a3a4d9d8aaabea0cef022be4853da0ced2b2d93b5044fe8295b1e5b2eb5fb296957cae92e54a4c4b95269ab883966a6b069521b5921a98ac52181843b17412aaa0a6f3b57d298fb244ad4388aca3baae57857a429ed0457a3f29476d65cd575951d27a90c451fcd91d324bbc789347caf4a511c18951768ecf44752aa298b210f61ec8dcdacb833b6c193c64963909379ed042b52e9bd5e764754d4444c6228fa77671068e976a3afb74acaceb1acaaba564c451962acd06be32d572be6a55c09a9faa49d649225da729517654a72b52967719) (br 131 (k 7 19 0x1925a9ba86a229aa5a8cac73b53d3323a94a2b4327699a228aa3296d644a52d4652b83094a6a8ca567617695a184652d4aced6b99d9c504b98e91d6e99286a669893b8ca2296cf440d924ee3212f3b99a6288ac4a3) (br 129 (k 7 15 0x1312663d9769da5654cb11ed772ed2b12d4acb188a429891137ec24c52baba9b3b9ba5c4552a3c9414de4247562b509b94a3e8e89b9764da77294751f4aa56534b3306b25884da770d4c642c928e51e5296a42998554c54b8fb77484a3cc6565dc4a8fa47a632b4ce2a51e3f05) (br 153 (k 6 12 0x12d2d6a9b2ca18975cc65a575fa08b5b2e0a13da0acb6ba68631ed73d388ea6d8b5ec649ba829ed2b0c14dabf3658c2b26d7b32f1e2bf41536a6263392823dd36771f) (k 8 18 0x15f1be51d4c55505b1dac7b2a6b5b2d432ae4a482d5c82a86a0c470e58c8cd5f5e5bd3f0964a959439624e53f55e0bb31054f5ba448aba73054f6628a96150d3d9fa4ebe6ccb7e2d4f13953d435062377cd8a793d5254145551af93d96c44a4b7d3f2bf43c19634641fa53752aea7b37592c447ec73da987755c43ac71f32ed6096dd4fd3127e7321c55f0ecd90688ddc88a5b4fa3cac464dd244bdb56273c39fd047b419ab11db79cc1c922b9d8d2e20a8c92e7b27247539b7b564e5a79fd04b628248ded63af8c5dbdab55c9f96cbb27e5ad4f4fd574b8dfc30bb52912565ba2c5822af054f6629fd7c68d4fab9bebde6e573b16b4da7e65af65ad7b16ccbb1a8660d7b192cda3b6f13148b07639d894a5d192d44a5960c5b1a429788ddc56899628fadd16290b04bbb073f0abad68d82c565737)))))
(br 163
(k 8 16 0x4b48cc9d2b47c60a228311993a67731be88982419114e48d1dc2d8e6a720e4e99afc50c832ee064c63f37286b5ab657c4b55f2dc0e765acaf12d81ced0612d47ef6ada76a1c0e6e325054de6613157e868896c6fa6258a0d379585b0ad2db25190f6959119da0e4e56c6b58c304dd4c62250cee96cac20c5b93ac73b4dd335fa1c418835f89d911304b126e069596c9da5658a0cbf4395c9396f20d5f0b65f91141c9d579da7e9b9439989da1e3e6320635a229ba664b5119589696b9b57c3d87b5f90637d925aa5a8cc9d372866f95b93a7f2b4ce766f)
(br 67
(k 8 16 0x272a1ae6d5af6b196c2d9235f222608f665a0c37cb639ac6cb99697058b7cad444b63752d464de2b488c74c95f8c1444cb4191132d2f2728665864d0ccb93cdca69054663f33139444f61627b0ce35afc88a5d5fb58911ac9b9ecbfa18a4aaaa1c75314d5214a5be4151f030b5d551da7b7a2e93144996534b929aad685855a453e6eb31355695f86b05316487b2444c522c1d9c9b8c94769eb28bb3d28a62c85ba2d223e9a952d298967551625995535296331b06097e7b132679c91e4e55a5ada75fcbf99c8f8895fa18a517e5bd835ad035fd1f4b9ec989adbe2fcad26e24d2e41d8c5fa329890660ded972b)
(br 175
(k 6 12 0xcb4fd1f177519962ee6ec4539b1963a7cac4f6c6aba7eb3ab226f634c5115896929464a7eb114e48d9c64d649f94acd8d88f46d374d5294b6064456b23d4313fb18b539b2e5650ccb46cb7a5e3f3b)
(br 55
(k 8 20 0xa32d6726fa232741c2358c6b0a350f0e93a6f2b32c0dd8e8ae58a663612a2da660e29d3f2cc5b3389d2fcb36f81b3365b1ad1e46d9632d4323e562ecad14a5d94e59cb4830e29e9354f5725688a1418da1aa727438a7247a6eb32e4aaa1a9b9729937cad4a99b5cd2b4dccaa2b24314f22e846d92a7274ad2cd2a31642dd0c98da72bfb56cfa7e999761928ea9cb92eca5938a7418bb4ba569bc6481a6e99ae7052866f888a9c9320c4453241aee4e99afcf73b)
(br 49
(k 6 13 0xcb0f61ed2e486e61ed7e3352d464670badd06916cf2358a79099a2726eb992e932ff1e25c5b20c5c94b190f290b75050e22dae6264cb41d06932fcae0cc5b19293126bf17e49cdc7f3b)
(br 43 (k 7 14 0x2228341cdf32c93a9e970cb93a3f730df8ea564744ca452b4b8c1182499c297464539665d86b484954b83e25c6b4848edd11137e069fa668fc1412a976ea7296a0bc33d91b41ccb0995494e56a0a2eca741ccb8ca5a7b4186fa4465a0c29ca932d06267591773d485ba96a0a7bb98243572aedf3da7f2b4cd7f3b) (br 37 (k 7 16 0x37695a4cb627cec1964f49a0ca308395a078760c3da06bf17f6b2569f9032aa2067b41afab4e6c2bca941c64b519b9ea42dd4142d5264196657cdc2948c9ee363360f73024cb72710d4c91abb1ccf681afe777726e19296a0a7b12b4996657cde76093a36b79eee73b2d85b49c2964e9340d7e3f) (br 31 (k 6 13 0xb1a03374ac3a8df26592066bb976c924e9ea42bbb740cd77192721f4149396cf63257723abb89937d9295a4c648c954d1d3da6caf9b8939125b19c2329993ace46aed374ccb325664a4d7f3b) (br 187 (br 157 (br 25 (k 6 13 0x4cc6c58c1cdf0592d9068f4ac3a906cb25619a5c9d490a1a5113d274b34ab859212e9b9061dae73d20e4ad9d216e864a6e8ee6c834ae3226e9fcad7382865aec830cb17ce62d8cb5dcad7e7b) (br 19 (k 6 10 0x5cd3712b8312a4117411e9316c839e9aca0ae624e6e5aa332112e5a8979bb344dccb95c14659be0b6d58df50ef7273da06bf) (k 8 20 0x2d61fc772c636991624ac1c14e599522f1fcb639859a5cd6df16a4196220d7ecb08341cb6959963b8e635a3c1271b485274b8aaa0cb6958b1486fa13d2c4b7555f73613daaa1b27486e62e4ad19153ce18db3e659beb791b32e4e95a5cb39b9554c5672365d94e60927484eac9a08834dc2ea5d731acbab06b3a54baa8a62c85ba1922c96d372368399641d4e8323639dfd2b8c865a6f2b8281597ca725c4ac932d9fc37cb61f04649dec731ac3f81e3b8be24ce63b22256996475f9eccd89ee0ccd92b67127216e8975aa0a0fa1dade972cc659be932be6e09711d76bd8e67b40d7e1b))) (k 3 7 0x444df9bae72753caf)) (k 8 18 0x106959972708d632bc9b0539065d96c41cdf13cb6932973620dc30587b20c8e306d5afea7a7e5d8c193a6681a36e19ed2e1be99c9d1f53c307273daff07b98bf94d5fd4393a9e7b40d7f3b13665ab609c25427839578d96c09cb183a8665cdc649237309703d21255ba49d354751f33613a3e97aa9211ac47eaa556eaa2b268220e979690747d1b25e3209ca0967aaa32dba5f862872746d1f09919b76c1a7a9089ee624e8fd544b967292f68d996a1aec4d9664b94332d76279b9ecbf9de3c959c35ccbf09709cf61eee65fe3e776b))))))))))))))
(br 141
(br 110
(br 103 (k 7 17 0x2aaa2a7232571554ad4e6ee15a9cd14324ad41eab7561495a72c5454a5a08959929cd06ca26695c4cdb22ca3af8ad4e4aaa8ac99496351539595552969a61d734dd218baa49caca2b4a3a09390a3a08aeada689d9a495d95218b93d4863ab5) (br 100 (k 7 15 0x24d2aa2aa42a8ea4a836e0c4f1ed2b42921398f232a9e91a85554aba3e42954aba4299a55522264ab7d3ab740c4867650845154752969ed5442d956ec110e909291263d90f3b1330b0d643c5d5281acc5088f29c3f0c590a8a9989a42adc475415b98c899be76af8bbcee2ebb) (br 96 (k 7 16 0x10e8d384506aa505769ca56536ca2af2b2ed39948a344d2188852ceb5524299aed399dadc2aa5da571359cb4a1c1d6824451aa35b851a76b737d7c2aa62d2e6295a9e5c67290842d967a28cb32ec97444af8f64396aa12725aabe8228abb4e4418b75da736517641a73419d8a2aaabb1d69a1ed392ed2b50652db03aa56b729d0e20c7b2349c922b32229daedb62d54590c5c5194e50d1f4eec6bf95b0b) (k 7 20 0x4e442d52a3146b537c4ba424e47325d6a51adc8ea722829ec7450a3a9c8f3555babc8babe22690946a11e56e4744c53f515334869aafa2e8ea52a1141b29a449d427713329e39a272950dcc478de3a94a28253a84a95bcec505315089162973110855095248972284a92454aaf6daecad))))
(br 140
(br 103 (k 7 12 0x28424d3b3da0eb929421a8d1a592596029c865dd48999b61161b2a2a869c539a089f4e66a3249ece447a7e9ab51394054d27d6a5ba8c324b9aa96ab294a2cd3725635324b294a8a9c539a08aad06b22aa90ad4a12ae3fa424faca5ab269aa9) (k 8 20 0x48a029c8ea409325284aadeeeaf84e6cb3b53448a7295d045095db62028925d39454a536e16b5202b8a72e109ca0d0136c9f578a52d52245ac40ee1aadd6a9d16aa32760e1a0a854d033ab3655a9523848fa08a924533485625ccecaf6daec58976df23e3d97729d271ee8232e6a15e8327a42a9b010b54cd62a0ce4599ecbb9d837e835f0aaa9b57afcd53e4ec2d5075526a9ba7c4f6769bc049a883456f65a9473985b345a93a9a9be14eb723c3d96e4ba7ea92e49b15258b342273d6549fa356eb50f60f75510e8f4fd525aacc2dd6acb30aa0adea6a7e1fd21214f6bb9d9770fc632d47b282b2a9a42854c84916f84291a49a5d6ab70b2ade76bbb58a704b234735a8b54cd766fadc87af8a6d7d3e10ab327ca71315b93e5388559ad4539965bb7c5396a59b3616c9))
(br 100
(br 133
(k 7 13 0x974c4505739d8ea7b26248ad44b8a2368f6a920250b049e8b59886f15c932852e17290b34a93d8ad40ca160a9c57e62498c15ba6c45e625492e2fa7c4f682a2a4210a951ad6a589312b53d2c582214c166acc0574aa5d6a2c582cb)
(br 139 (k 7 12 0x5a44999a6f936609666790b731075895a1a521474b15a893a5d7621d2113a48ac582cb19a60996336beb4d5c9aa62909af19f9b14e5da0c452ab7319737bb8bb2d2975dc5dcdfaf2ea284cbaae6cb49bf7317659cdd6220ebbaeccd17666acc66b3e3b3b) (br 103 (k 7 16 0x5554b234a2a962c2c55d67a90d04a5aab6514189a735f1614353d55682504ab5913d62a8b29069485453ad34a5a52afa144b95242a7256535474f215b414d54da591d2e93523f375064247c8511e8394f3b4d626b510d54a74aaa022aaa129d61404ada58ad29ccb9e94b565294d537506425dc852844bc7c2d54f0389b045556150a029e8a12156654847a0642c056a0ea9a8975ceae99a6e7b41d72cd) (br 79 (k 5 13 0x13125d07196bb37ca904890a49b7cb5334bb32d2e2f8df2ee621764b93b695ec54a44b555e0f5f) (br 175 (k 6 12 0x60a9c2ee0e2c535069bbacb3b4772a1ccb0a62bb2744352ea6a62df21a43a0258b06d225c6d15307202c1177314695531501309035cadc25d072d56e4c45ba5d076f99a4d99693) (br 181 (k 7 13 0x12e33a0666a1c631ec4fcb33389e838914b89126aa0a8b692caa0d34a5cfc94a83316f87d5553d4350110659c0d82106478ea4690a49a5d035aadc254b150883ddc52c833494b42adc5b8d21b107bb8cc5b8fc4b11d5056e1f98e764ee06bb) (br 73 (k 6 12 0x5b1b4634badccb0ad2556e4d9071b49753966b516e6fa7434a0e4b9221f90e4f5952833f1429741d6e4d84bb5eb9ced664ec9b9baa44b932a09366fa6ecd) (br 67 (k 6 14 0xb4d9db72c6a5ddd2e9889960adc9b0b1245411ee76b313b285823c92245a9c53a3a9d28aa6982838aab023da5247ced664d83fa9648a42a292b3b53aa45d54152d4e4d92e90a66cd) (k 8 17 0x127509bc1825bb98cd254dea714e8305b20c6f53a3c11e4c8eaa2ddc271bd76549be9726c53ae69baccab82541329a08a0a0ca72589b9734d5051d28329384f641d3108d4889553aaf772aebb9145dc955d93a6093d56575aa8bb5566e7b2ae4c53faa8c1b48a99b859952512e43fbbac44047ae1aaeba9634e696436ab6524299a8a25d4d4c5071b56a18501097bba9a83cf5525c8a5cfd4d4c5be2d58341137555be5aa0e9f9671d9d9414a4b31ec1e4b129eb7a3eb0a63410f37d4b890d0513239413789767d6fb98bb9b8588d2b1a5c9ba5cef1e2d27b33654ac45d907549be60d04b7aaeb3d941a4d63046d2a4df4189625ce61533b5654d26e754a4e13d88353ddf06b7)))))))))
(br 90
(br 155
(k 7 18 0x4895a95a829c93b8eadc5bc2d1727c3992e498b19d8952c6be5dca52c62e254ad315312c53d85b2cb32b69f96695b8465ae42dc81294b16593ebb052a5e1626493579665d8498ce4bb2cb38b8af2cd0745d3ecd090adcb3629968bb04aaa3e47cd627cf212f3b282cb47e420694b9673b27d4da589f2cc7141d9acf)
(br 165
(k 7 13 0x4e682c527acb2ca2c5964695eab85cdc4bb176b1d7ce1a0b6c284cb47db66f13d1dc63659392edb74d0ee5567a55539629c2608b12c2506636321a5cdc45970a54ab35518a98973396dcec5149cd952e5395729d665c48fcac56c0539a0865cad3155d1f4eebe506b22b5399aa9acf18a1dc692848547d9e3156e23ecf23edb2dcbba6a7c27caaadd8a23ec52e5b6538a755ca319c712659b0b)
(br 175 (k 7 13 0x18267ce53113abc931b1cd46698b1d16f6593a4cee6ab8c1b1c5cb0a634d131294b1659b662c2c2ed39162cb2a56e7098266957306aca8cbfac695c4cab946cd678cf2eccd4f853a0cb1b1e9123f2b27c9daedb636ca755e1741) (br 180 (k 6 13 0x4ec2648124d2a3c946475b658b2cc129a56a02cf1272c676ac9612c63a85b1428d13485755854d6789127db65d98a2b58341) (br 185 (k 6 10 0x588cf8e9779ea733b0cfa8ae3352cab89634d1b64a9626299a4548e9629d535971709729515659b662c2c5b89dadd966099a60cb5a8caaac7133359e24c6596e37a449fc74832edb63361741) (br 190 (k 7 13 0x3344eb2eee585595e5314e736b29633b09da7fad50a1a5698b1d21a9895b4d42c56996304a7858c532d6e4f85daaf4d19660cecaadc4e16d90332d1f126319b649d1f5bd4f4ad334ef365b336d79bc384a55189fb2d3b55db666a5d9f41) (br 195 (k 6 14 0x2429ca4c99e6c6360e82cf19e9f15767dac256a119ecb47d57a0b6c67b066dad6b2c744e541659c26d98a60c2c859394cca1b2aaf17) (br 205 (k 8 18 0x29aaca3a2754d8b931858b19db2c4c561508cb5ca02cd30459a762ce2e8ea16c51334e69aac8caa9ab2cf513566764ce3acf11f4ad3353d9e018c629ecf498cf18ce1535b641cc12de76858cb3349f14690a2666b3c28d4257996db2ae8fc2d2e2ae89a9e95a66cf1968faaedb60d6b19e31ced0b198abb6c9f2668fb3c90a266697665ced0b2396b27d0b36d274189cd3d2747cdf410c19d85999a89b1aaca733b6793eb59b6274b39aa2e4d5312cd1585853c2d6b0bb4e58a65adc9f1c2db11d27ce225d5a60a7253d1f2392b53d3337b3e8391) (br 65 (k 7 12 0x8bb2c283c365b6c6daec8592738682c51b63793e50616cd10b097a0ced17659c25d8aab6c9f42d9a5051762e940b1659826299b559d95e196b75dd278fa07af1854c6768e8cb8ba1636d0ba086091298ced2b4cf5f91) (k 8 16 0x226cf19e6097665adc9f196abb6cabc2c32cdb2c4c1a69174ecb662966314db85d54a696631617cd19e6da3a2cf632c6b896c9d53676284934eccb8b85bb2cc536e1619a51b3c9f2dc27eaedb27e8fc2e83c30cd6791f4c6764c53d6d9314f61611e4cb34bb272c51466692acb304608c15654298af2dbaaee43359e304cb5b93e32db68590b2ecb736cc53046d96e85b2c65abc2b5313493a5bcec49d9e859970327685c7eaba51b6aca3a16f77474b19d95729acb8ba1614689b3c65adc9f10d2875a54a56db42e8259d63505074fc304cf336ab3b63d032ee93c7cde19ecd44c60b6c67a1655db7410cf9da06c7a3e6f2398f2765be83634ac9da3e45d966f2debc9da4ea0a068f8273ad4d571bbaca58cec2de771d1664e6c71715a659b70b18a6599a28ccd6793e55c932bccb6d91f85d052f91))))))))))
(br 155 (br 70 (k 6 11 0x48a5d6e4f842c2c9f2b55e2dcaf6089f45d76c52c695982e12168b976cd042a85520c59d90a8fa5c8b26d82cf) (br 65 (k 6 11 0x4fb2c55452c753962adc45d6edf2a4122b757d8a6f8de32e2ebb177504b15b8de26cf6af8b18ba16c10bb9da16cd) (br 60 (k 5 12 0x914e4ad11d5bb7d1709f5c53957b2c075509c2b72655f45d8abb2a42bcdaaba665db3431552cf) (br 55 (k 5 7 0x659c2c12be8b93ebb1424f97690a66cd045ddd411ed82cf) (br 50 (k 6 9 0x5553d276c52e459972df2168ba76cd22ebb162809772c62e3d90185b042024e97213d5a9726d82cf) (br 45 (k 6 11 0x4893258839adc935795259b144ed8aafa2edf13f18d0b579becb166cd2aa318a94fe425553f27ea99ea964e99acf) (k 8 15 0x5c94aaf3843863ab18912c499aab14a915562aecc10c1aab3c99b34122908daaf629522dcb15d8b757d0b6099a4f4c1484cd67d044855a58852c74ad6296752cb14057227caf32dbe11762a5462c84b15d95255d3b45d0b6694119b58d019090eb742d822a4bb93f4b09b4d46960c8460966cd67a84588ad4e58a5c8af2ccb712ea5ae5be2cd524f462c84b15d8509ed412c55f45d0b6089da2ea155d334859a12162972972ee48682c13359e3d13b5ba161726b2a4df9e85b9264fa2ec59084e58a59972af4397745d5f1965bc2d8227aa58da99a4297242730cb4f52152d2ec167867a849dd5ca08f667ccd216691c4758a23a95b15be54862952b72c5761427b5050b2c58242d9a0c526d533d52c95a0321274cd4759e51))))))) (k 8 15 0x14a8eafeaa9318593eaf131122975b8b75293e548b92a4e112ec513338a95b6bb056a44af5b9294f976df2165c96223a80adc6314b5b8c6abd7c2deeeaba0e90a7d0b36d5e518b74ed76cb0a36c52716d7b4cd21203576d901474bb9d95748616cd08d438ac95262c4d4b087278da94a8cb1c856e294b1a445b8634694abb09aadebebb8a332d0e93a532b6da16c1080add55594b92aa5550e56835a1c4b3a93e5146d34972c545552146565235548428d6e3b891194692e47d2952e53a4f2b09b8991ea58c54d64224e8393d46ad6090128cb33059acf))))))
(br 136
(br 96
(br 110 (br 138 (k 6 9 0x36c439b645d0b5f9fc1d4fe4197649634a5a725f95b5710ba590b47d2b505396da44a9ad62832747d076d9075ba16a3) (br 98 (k 6 12 0x12740c9712eb7156bb2e4b308d5596eaf1210ce6d469654e512a317521692524b2156af368bb51caf90a845195e9110a4e5295553d614625243a4891749cb299) (k 8 19 0x90aaf470febb25ab8a452b0fe1ed23391414e63e81a0e89a2e277414e64e5b53d9590b54d4120571969d4a6a7aa491a505395e54d4b45ccf4ea151219e87da6875486da2525a5053d4b4ea9c8d4489725d87d5194e2ed2b4e50a5516e2851f95ae2b1853576b1a57215c4811b549428bb4ac8b851226506daeb0ab8a9227b5d5c5492c9024f48fa56db27295a1cbf4286d1644adb64397e850a895e658505932dc442d244a4b57131b2b4e4b4aec6a2ec8b651224e8fa064b9135020e979188812c95a274b91b441a34ada48ad1463695a8dae83d8aec4aee244e1636a6a08135d2ba3116451aa6a0d24c4aa65d51b710aea0a04ea146539223e9b428d53506924b6e27512881274409f4ad282a4902b89d46a1f4812b44396e8b95d615b6409d48b55))) (br 95 (k 7 14 0x10b272830b4dca594614b7937eae2969bd5c7f216a333896b153d90833d5c9bc847a2967f0f757484b32b22a42899628c5c694b42cfea294618b8d1e8c54546528d4525ce49088aa06621fd69514a34858a256b3a73491653144a0c938e155931284c52e5278b9175bd4b243276daec28e56a2a268aa164de2e22e7f51c46a82a3938c551642ad) (br 150 (k 8 13 0x2945656590a72596e24ac5b94abb20cabc2b14619134692e31294af2b4a2b5d1b65155d51e1433cea1aa2aa95087b2a4519b6c28b254a84ab045075915e4b9b8a358b5505d645ad3e872449ad628c528d1318adb558899b6ab1646d07489315060ea3eb6c891911057d2fa45b8b151a36d5d1b65d8dab3e15433110a156a92458a164bb2454a29485314de3144125d0616521574ca2a45e64218b151a6155d18aa925d733d) (k 8 19 0x16b51c89a4e83a8e5be6c98a3e939572459f95d4c4850749c40cc51b892628aa7240e5254e4e9095c83a0695d944495a2b58ab123e98a869d95351e562ee26c32728aa430b16da592baf9451764894256a944e4ad5195e5db1515558b92b447b14891223397656a2a8f8a595a42a12383e98b274f53918b2b484a24c53948455cad152d8a3c9d3d28f3106faae4ea5cacb2a8b214e4ca2e4ad224c51b6628b2cca923694590a84de152c522481996ad054afb6d5558aa294a8aa85062065dcc5151b69dc9c30ef6c694662caca2c851a49d394c448cac5dc844c52b18b2167848976c56d94952a852f4115342c85aae962b6b25044ba96abcac54aaf2945e7a58945909411212caf2c528b4910254ab462a253141898a52a2d2d591033d2c462a8b214690312ba486d55d4554d2ca2c854337))))
(br 111
(br 101 (k 6 10 0xab2fd0512755a2e0feab9b842d56a363545968a5254a34b8bb5fae4282952c4a34854b508b996a0ac5) (k 8 19 0x285050ce8eafc12a7b2ad7ebb16621d294b54225a9514b4b2c5560fe548b22d9472b19c22ea53f946a2a628aaec5dd4a8a946a2c757eb911d275394c87f28c59657575c8910fe478952ad0548a944b52a1e49152a2a82a42a113aaab0aba8bf52a2ab961b7495a629dabe2c4a92aa954845796e95a5e6e28cbb2bcb32565da8425ac44b94a59aa57e27293a52a329424c9f5792e519175994a910af2cca54896452a62449841b522690a528d227122e98a5252495aaacaa113d36b0aa4ae2b931aba87a12ab72cd0a48a65ba27cb71474e599526633b4845eea29e86d525719893b9ca43172629da2f13153a3ae2b1c7e0a15e9f1fc5fa8cb30624a8b22aa944acbbcc86dc28492152a90a84368a1c2ae24a8952aae4528934b96683aa65ac5))
(br 84 (br 97 (k 5 10 0x11f2872b14b130a12ae3e89a0eaf18a4a90a19e8a96caa9fd215f8af55a5b2725652a2a5160ebb) (br 103 (k 7 14 0x4dd072529da7296a6e958a4a9e96cad4152d3b4dd1faba5c2af2b47d1729643a84ab62966568aacad4b5fa8c384abaee96b16562ad2da3a0e9dc0c51d55628fa8aa6e968f21ecb95595a25ac5555392e44cab57f27) (br 112 (k 2 2 0x4acbb) (k 7 20 0x1565fae449cbb2bd5611755a8cbb40e0a21c732ae519ed7e055db6a9cad1747e0a27e5aa34dc4c96243afc1dd3eab2bc96a6e5f95e2647b55e4c49d469b97e578af55e152e22e85a8c0f64cd54eaa38b25daac832fc2be0a49d7f775291f2ad6645c558d251d3f2d25293a860ec5)))) (br 93 (br 101 (k 6 12 0x1366f828ce4797e96850a5a7bb785b28d2d15e4f1717e4ace152d2e1bcbf25e2e83a7c3152a58a7a90a961c290b165a45e0ab7) (k 8 18 0x2e41654a294b35694917c511647b428d25a4a3514b4946450c25925a51a5521215422b4692a882da498a0e7f28c39967214c9052b4a32348288a214b2908974aa7c994ec12a97bbad22360e98add220aa4a9fd8d28d4512a4ca4572c52c427cb320d0548839a97074c54224e7b17c2acbf93a2f152cc514a396957075c88f17328d2a28eaa2546a254af22aca4ec911f4af4293144d2982a843489f2cd22c50a13f92251ae5ba27cab2cc2927b938dd95966a12644564e388fa9d7089521562db26ca594e3396e2de6ea385585bac6a19ba96a3b764215a5ca545de874b13150b6c3dac4274c56ea9b21938a0a97272dc6ea83478981b689c9dba910854554256da54528ac528ab92c60ec3)) (k 8 18 0xa99562ad6e2de56226a59bc8d20d2d2dc4ad2189aae8e4854b4b6160ea4195aab5dcbf93b1425d0749d8a5992b5bb3c57ccf95a86bbace83a4ecb26c5894a23f055696f52d2711d2850a5685b1ad0b5b88b2851a52d0349d07370a34852229531509c24192741c8f4bcb41d4a0a7d394751211285174b220c9f475422148f58aac9d94b55e3e9b8b8cc52d89c158a1469f54d3b24c23a895191e28d42ab2268f93b22cab93856c7e96c320650acc8f9576286b2ac9b89adc996e883922b717450a0aa35c9b640d4b49c8aaaa83a06bfa3a12f3b54cdb938acd5696a120654d2136e4e16f1f4ec58a733741d27a5aac4892741d7210ea12254a5553d70cb4b89875ed5a4dd5f2dcab81c15960c3a38c3bb926264cb9d9b7274dc4c9965694690af70b40d7eaf)))))
(br 156
(br 96
(br 100 (k 6 12 0x852044111749d3d4397e58ab41148156994b296a9a9c4b2a8a188da5175aaecc45f8ca52e6aba94ba29275ac345f8ea22a8a4290dba927116cadd) (br 110 (k 7 14 0x4cd2b47c3d895d055315e96152a3ac88b95c83d4d416d91754c519ee7a224ad214572757eab12e5a93a4d8974fcbb2bdb6aca7a25cab29c9d5f8891d4451ed46b71fe45e7a3d93b4a5535347b6d825cdf8ba52690fe7b5f946992ca629032bcb637caf3f83498a8ad95411ed2237d03c68afa28939b7411ed468724e26c87a59299e89d26db6c3) (k 8 17 0x47d354ad29145454ca15730e7ab3ab24399b292931722e83aa8b92151528cdc352c8b15562aec22aeaa36d373357286d0433cb736c131feae36c8720522202cf38462a0232902db51b1a1f5552ec914044baae4890b5190f4b2aa62cf42258b5936d5619e5ba8c7f10ec694648aad072d22e9393d0c695a24c54050d23e86dd48ad9d2735ab228285aac4cadc2046d434d239b3ce15191f4d5334ad072768aa2e265729898b5517262cb4b0aaa86d05b640448903551126292295d2d4158ad442d8ab2a2a455294dcca45d1549f2242d3728899a6f174351549d6a36d1722f2b4352909925e762ad96c49ec6297280a2b650a78b95c2b62e95a1ab1aa9294acb1a582ae9bc5e56b9ab69d9ec2dd3795a2f0b9688ad556d43682bf)))
(br 102
(br 131 (k 6 13 0x404c54c51522e45d6b3752c27d015acb4256aa42a6a8a89f2c52e2e4972d8ca25cde30c992ecb14184ecce8badee154432aaab1277014c56b19179585554c6764ed614f4d22af194f50ab2a5ac9) (br 111 (k 6 13 0x162379671920cbf23ec941456d4daaaea8a91724d7e47d9245529829677b058a5d35456329b90b27cc36492b5f9194b5174a53782d5c27d725398631552599fc5fa0aa3) (br 101 (k 7 15 0x1330934ba5a17d2c8969927d7e25d3382ae41bcff42d7ea313241a0a5fabc104795cb1457b0c45cff4c93ebb1311e55120501499614f47127a4aa04535378ba766d8af85cc53261ad4aaa624fd4d2caaacc56a45e0ab1) (k 8 17 0x524af47ca495e3263f7f0db4b95e5ddac9e8c5708b922495408bf2bc57a7e6258d5c5aaaa82993431725d8838c8e14c44a8ca59906812c48922f015a87711725d3e931330b2bd7e17315465474ccff4a422d3e25a665dc5e0aa310b9888eae483224954088f8fb19254c57096216c3865a9716a6f0b58fa5694d2c4056b411622e47d2552e328df1923e9695e8316355e2f05216bf5199c6293a548695f9266d93658927539762325fd24a08971f4b445c4b8297e932ed46710abae47d314629fd2e3253793a660b73b5d845d3f82d24a4c654110b5f91782a4c95a2e939772d519ec6291240962828b51c258a63190fa94c153264a142ecaf2c6328299211258ad497256a1a8e579769fa667fc15468f))))
(br 111
(br 100 (k 8 18 0x2053122e8ea06b150445dba5069a54e0e55505316627f23e9f84a8fa3aa5d074fcdd4c6aa2dccb2ec8ba069f6294b5653db28b2c1cddbaa0a2cb672caaad64b2dd505c6a449688bafd672174b4f6aa52d2922898d54ca59d593a8ad2fcadac531628a5c7d2b42d27b292940e0a41d4d4fe6b5728e1b4514167e45d03a695d1d571414c54366245d2b40d1f6e8b3ab2a5cec8ba96cb40e0f7b0dd41522b0a8258a62ada9b45) (k 7 15 0xab414ad1054493222e8e9b55751562bf0bf58aa4415524e84ad5a9161b74a0a6e969ba3b90b30c9525693a2f3b4b48596e58c0c93abd7eb925615eab28a57ac57ebb14b5597e22e4ca5c51a7a41e96ab2be859562650e61a8abf5ca0a2aabaa8a52e6a4aaacaba8abf41562cb22e1174ad237160495a53615446125295a4f414c5ba2e42a5bb414c65a265312a48eac57e2629ac5d2d42e0ac5))
(br 93 (k 8 17 0x15eab549227095a555054c89120a995bb14b12328098a6e91741d274292741ceeb98549625cc1c3497258a66762c64fa96afa8f074ed174ac8f22eb79695edb096a929dad45aa0c58a76ab0db4f522dd83869454af56b0c95a2e12e55abe215621632745eb2a5cee0e24e94c1ee6232aaab29ea970796858cec9f57cb7818414f68ecec86a3b034cb2483898c9d37455077f8588f73125d1541e2e4f46498a56932954148ca0ab15b895a2e975353117d1541ce10f683ac44a94682b153ecb) (br 87 (br 98 (k 5 11 0x41d034cc52d554de7e598b76ec7d3123b2d1c248ca441cad9daa62b68f27) (k 7 20 0x989074548fa0f4b28b3d36d5615d0b21c9f204994b97e4a60a1074ddfeafaa62ba3aab18d3b0912066e2b8ceab92f0b09193a664cabe85b6c80add6a4c49bc9d1d1359f93b83a63192fd0558901708bf4155acb11d4c946dd1129f8be98a2a1338cac60e404b1275055b883ad5017084ec1dba5491f27b27454bf11d708f221d2745522dd4155ac3)) (br 84 (k 8 19 0x3d93e9913ea31468badc0cea36e827d1f3d28d4b41482922895a9032d55a52d3746487414ab5988a9463eb8451a06b727681ab57ecf16e5683dc0c9b24d1f0934ba06b741d9eb92c45a96680972276995fb6c16b19388e14a8856e8b52561a127294344aa7a5fc9c9dc5c67c7d5a0b567957274fd4b4cc94a5b038380c31f2d90b4ad171ccd23758d2d65a49a5c95ac238a5a244b52c61b035bb244adbd3889f4896213e58591228b8cae16278d2715445dd3f8fa4e85d04b109fcb52e6ea45464155525a5f9bab0aa2a089f2ac8248962a33d90a27cab08258922a34788fa4e449c4829849156855cec4990a9da0648ca52d45e0ec513b94a3e2264e16a55c9d338396ec3) (br 90 (br 81 (k 6 12 0x71504b1081265014986912c8f26d6212eb955b2c95b845590b4c9621c541384b162b6cdd1ba40996bf2624c8d221a56a0a6926502808712644669269205c2cf) (k 8 18 0x9392e26cec93a4c8ac0c33cf224e4fb0d2b1f09d9fe4993edd5f8e12c5315593612b349724fa16bf6d85f95c4ed4d54e92868da690978fa069f4759e1b45c95a972cccf64a6421a44a6505679622fdb60dd33c974d5c258922994b58a4d8ad6493351c6749d86850c9245564d9624f9ba53845a573d59c6b4159e61a3c458ce5666eb3836d1258a834d2eea993d7fcfc6d97ecf2a7319393f4ed3747e961171756d1511e56b3e661c48132449a7a4097e4aae49b1b69e9024aa45014b882aacb117e649630b20acf81b2c99ace5c98a6e9676192d4cd1749e7a2acc532c8eb0d621565393613b3799c8b61c9c65a2e976d84593e999ba67c65153169707085d2e7a3154f406a64ad1f678c52fccf09f8ba0e95a3e73998959ff3d33d539f8a4a7b1d4ac6499f1f1124a97e70c5606b7)) (k 5 9 0x286a5a0acb20ac515662afc315562ad0b59e824c4c58297eb917edd282b1))))))))
(br 96
(br 161
(br 100 (k 7 14 0x5044a51749d0e42cd64b642669d452ccd94a8221ac29b55d3367a6516d5754d508fa6e9639e8b15694d101b6a969eca450cb6ea852164dd1f6f8ff9fa665dd1451cb7155458fa6229a98a82b8994859388fa155596d9433553819314f501505374ce4295886b7d338ba5b352021ae1a23d5ab5) (br 95 (k 8 17 0x43d253d4a6aac3a5aa0c9d214dd0b27e49d154feaa6e90b969274a521a0a9652d77243411ec3fc2d3f2c845a0651a3481a7f0b2c4260f75561d0b57d4b5045a8df4553faa9ba42e5a48682a592c424f52714e8b96e4392c5e55cb54cc1664e8aa535561cdd4b54b1e88722b5561c51a534152ccf2b12b1ee7628cb54d5454cd2b455fe162df49ca38b9214d5154dd1785ab426690c9db6af8cfa4251a8f274dd56135a49359d9975557c9da66b1cde2e5ae06bb) (br 110 (k 8 16 0xdf61c519bd3727a4b5374cd2745eea36ca35a8a5c9d3b4f5374cd2d2966dc5436902b8ca517aa9d451d378fa6228f3d435319393b30a62d045a98b479095342e2a27a6daad3329e2e9110e1466fd1d5755a2e28db628d2152d4e2aca7618a5b7c508b696a8d6f2b175314c32dd4545e422de9645d07157272bdb640cb751aec252df49d0329cb324eaf4382ad373a86a2add46551461a2e55ad64216a8ac0c31134a12bd46ad) (br 90 (k 6 13 0x35a42751645b9572b244ad06f12c672c5377fa76859378bb2c29b4b3592d4de4249d1f4ad62c3256488ab23ca356b845596e578a698aa0c9d0743517456aa49e8e28cb730e56db) (k 8 19 0x404ad0ea94a9a2e48910ea684594a8448542659691c949b69da9a23e95b6c90976c31332bd6f37e8e3fd2babace4a60e8d28e85aa7879696c519b666850ca51547e5b5f043b1413d8a409f501518bb5994a21d4d4ed292425199a6dd0494915a0a2f8728e2ee5b730bb96da46f8db96d7c3368355509bc5d96e95ac6282a6a52db24ec320295bfd0b96d2c1865ba174b22f210c35db354258cdc9a8c394a9a859294ac93a5694a43751279595a5db142464e86a3f654d45dc56824552714793a7686a2a55d1594a429ad06e6296ad58d472ed17406d2296a2ca51528f1f45ebe5342c4db2ca9eac6a355d075364e86a2a36d834f652146e1c9d2995d053545eaa57d0b12795a8e4897680a8c8fa4e406533d14193a2a95a3edb13f85a068fc865a29a9aa174b45c81a2e93c845dac66eab)))))
(br 166
(br 100 (k 8 14 0x13d4cd311ba98c9c8fa2e94870d2d2d9092d4c527b2a144a5219ea037526256942809171629ec9d296961b5511786a626e9215696248498c4c58c5d0b4513d4c4859393b4cd458996990a5a312429a4b18bcd44050a58885569571b48fd15652155217f0d22e98a033548485243455953a4ed0326b755156553931585014c95450933227571fccd4f46daa850d54dd4853d406ea1ed5330ccb9a9614c501a29d4358825893226861ac486cf4e244d5ab5) (br 128 (k 4 7 0x4de0699ca4859fe9fa66b4c8499933aaa6f17) (br 93 (k 6 11 0xff1869096e6d9273fd0355d05170cd50cdc24ec32dca550956143313e9732d25a2eea52c62e7f88ba82df40d5645ca0c9db6bf28aaaa52988bac84a393852d872799a6e36c3eaae2e14690aae06dd) (br 86 (k 7 12 0x28a8a9377530c5150d678cb2129432afa5094545682af8a0ca535aaa2eab067a84ab43963370a5349563d921a0a1645d62bf051b2d9e4dd564853761ad443a8a4dd2745d292855644d292d2a2c8586dd) (br 163 (k 7 13 0x4d531485293fd0b4dca290b2d0c3a288598685baaaadd0992deca859132bd864f5555a5629bad428a5196b0d4c4a1a59555f91f4cd179b9495e5559697515e99947451548195e5b946b5555ba8326e0a13d9875596889a42c342d6a1a493b0c52642b8dd4a4d55ba75) (br 65 (k 8 20 0x2eeb3ac298889a1ab59e97f4b2664f53b93a2b41186a0965605492438950662614a0cc41db0cb447d1785a823493361b7426ea0b826d524a4ad450693154d4a9508bf9e855a5a9acc44132893a769aa668aa2eb5252bf5061a13ab51d5bb551ba4568230a2caba90a83315cd4f283491bb61968bf4ed33505291f52d4c48a96aa10eaddaaea44c5354ee964ed0b4cd0d48515a084d6146516ab2cc452a2a0ed865a30d4128375595ba292615495aa6a8a952a14f45f956969944cd7e509154cd6aa0c34408ea2ab76ab9b25aa08fa45d336e890cb541988949b65de26a11948ba52ddaae3445d274cdbaafa825854f28349968968db5aa82a1292651422c9f4b08cb3d13a3aa524a4aaddaadfc4b662a58fa0a5968a75aafb31c2ada2632d506c28695328d4130dba4cca0a6b0d376ab71) (k 6 11 0x22c4e932b518954ca59466930e5a5aa6e10e47c4e82a11569694136ccb509f45c8c350502cc8aba07992c94145ee2276db21d2d45e92dd)))))))
(br 131
(br 139 (k 6 11 0x8d595532c4588b16599e5b9bb33066a356596956648cd9b962bb19a4396289b7c28f6356c2451346d5d33147516c699d965aa3) (k 8 18 0x1ba9996a9bcecb6a92648b128cdbaad0426ec326ea0b42dd906ab9d99e6d8dd326b33d1552ecc9a0cc4518c6ab9552b5735a8ad5c6d25da822a7554fcbb9b88733593351426da7a0ced55015590ea3cf450b366e36c93a1ca36e8c3504abcf45090a9ab35932913530dfe6d8cd36d3d2aaada7b6519a6db0e76262a4d8cbb326820bb7f99ecd2c244d64a32faadcf4999b7891274399a6da66c31b69ed06532d1294d52726b33a093349d6a262b9aae7d2b4aa90a98a859237d27187336e8b197664d0436d76648c5aa93355cdf2d48961cec234c3aa9933596c4c9d9533fd926e8dd326530d0a9d568219eb892e70d0451a2661b76662aa50d0452e82ab2ee62171489335dd065a9b91336cdd4b537948ab2d5374b66b15))
(br 111
(br 171
(k 7 15 0x49d3713b54e4e9fa6e51d5f95858c8e2b95f478faac95a5a86a2a4f5212c63e282c958d2b24626b70ab5cd3793a2a4a63e4a53b89b0c2dac9314ad4f547524a5c06429a93f1932d8f95f95a2b0b21a14265afc32d7e58aaeaa2aebe15abf4845bc4dba2ac753265b17)
(br 181
(k 7 15 0x14190cecaa898d1d772dd564b8b727687485ba555931f4542456e2b58640d1f4ed925fc4c2e2c1d2d4137642374c98fa2b0b08fd056e27f4154d2947f0e5168e53d47aaabf2b28e4ed92b993b47d29485baafc5c25ca5558b15b8f62ef3b8ba2a2f6b1cee5737)
(br 191
(k 8 15 0x282baa6b2b47d2917e94a3e326272d14719280cee4e25b3b51e2e81a1651d632b4c98f9354352944d0342d1f1bda452aca6292745d2b2aa9faba374c99eca493d24db7b14947d2b44cc39d847d3d2164e95ced56a9a162aa96ced1f4ad538b9fc296872c63e86830e96a9c7cbf94a2a9a92947d3b45e2622e61aa689cb54152e574513d8fa1a4ad0b89a2e0c99eced1793a2a103a5aac9eb26529114559535226b3cb67656c2ae5aa0a972b40e8e5953511a4c96e65b16164b62f21)
(br 196 (k 7 15 0x94d54b94349eb3e94b1a968b94f68a53d5b909d5652da80a7a86cd4b69424b602515216ea1a850915ba164c962c50b18fa4e8991f85a95152eec7aca4aebeacaa615b1f485152bf2b8591fa393d4851354e2f61) (br 201 (k 6 11 0x4ad4757c95ca48fa8eafa6f1754c3063dc7e8e24f475593544d86a9abe56d6344d538b91f28e8fcae1775) (br 206 (k 6 11 0x10d21a96a945514a8bd948bad3552168fa2ec545496859404c923e8b96d15bd96d15ac559555296d22268fcecb2c5d0b3f864ca5154891730c80cb4c937541155654d64375) (br 211 (k 7 11 0x17e4391f89ac6969b43354a62da427695c5d4f42d7e439fc649ba9ba4462acb2123e8ba2a45d3d2532722f6311396e34da4a52747d55314a5b489da9e95a16bf27685a1cfe10f3d5651544cb1488a4cb49eb74a3a2f3726e5527b41594a09ba96b14a0cd64375) (br 216 (k 7 12 0x16723e94a1b4b1566ea2e96cf495a824561681afc45e8a2aaaa52a2b1328ecd117a292d45eca62c849492b455172d9290db35554c5296d2c6858c5d4b44c89a7a58c7d0d23f29a2893a268fcecbbacaa9c5c95c2cfe5050d21b3d4545055664ca522293374b54151e4375) (br 221 (k 7 14 0x12d5b50d25689a2f4513b4693a5c91f45d0a2ad949684d404ad4357e9b99aa510e85a2ec519b151294dca3c7c958e65d8b1506c637a292947d27bd9274a50144d4542d1fb488ba3e89d1489a2f7b23f692d93b42c96a6f173f93749c89a4f41193294889ea56dd28f2d27ab6a934125737909375ed412462b75) (br 226 (k 7 11 0x12b21a8bcf458d7b8ba1a8aa52bf2a694a76bba2f13216a3b344a58a4b68a51d17b2c8496a5249d174a515bd9294d55525293b14a5b48c34eca9c5d0b3f858c5c9ac4c58c7d0d4a68a49d154a52229f2d253372dab4acaa4d064375) (k 8 16 0x12928f6727685a6e96a574b25286a2f3d2b6c3a8eb194795a824ad1585a06bf256949675de765162f1312d85a8ecd117a290b2658a3154745ecb2111396a525049da3f2952494a1a89a3e8b96d15bd88f90136a155517656b14a5b488fa573b2eeb2aa6b4af7172570b3f89e9629aa6f1714f96a571343489a7a58c7c8fca68a12ba5aac93a2add3249ecdcb1488a3a9f2d25aa7a929e977a298add2da9ea934120651e573790dd423f674de76bb91f61d2b5de16276bbc4ea64ae8e484bf13bbbaa7378b84f4a15266e9ac5d1343451d8d81ca444dba55c7cd79714a541a28a7c4cbfc691fb4cb440491b4c9c51d4953e5a47d0b4ad7145dba4f56d5268245e6f2121648c56ebcf)))))))))))
(br 171
(br 149 (k 7 17 0x8d594b1252515423e94951529629314a6bedd1754a53540ebec919b1ecb1a4a8a99a7a49c93afe8e5167649d634f66a5e65245cc34ec9eca5636e93322666962554fd935508b85ea3a1648a8d56d78a3a8d3fc38ae99a48a8ebe57c54e925967a28e8a5669f172be629b73b2ab354b86dc9c3d91a64c5d3512e93ced7f2d0ab2dcb130e76a9a173715349cc6aa95336cc3948a714eab206b736c5bb0e8f4b) (br 128 (k 6 12 0xbf28d212ca61aa72d434325febbaa6a38b1cb4c95cc3dafc9aa76a9cdd9e4b4a13244a51657cdd872719e9b96f032970b099afcb5aaabf17) (br 100 (k 7 10 0x10b2171345c94a2e89a3e2fcff3321a334b18b92113ccd2c63e1363dadc42aae26242dd284ad4d6169721a98aaa9a955948ab2de270308b1fd564b97e24275215352d6e60fb312422ea270d374aa376b327) (br 86 (k 6 13 0x25d1751aac4a5571326a4d545a0c848aa2e8990d0cf31b2eb5a8e89d2e42b50b5516422acaf89946dd252858c333e4337116658f68b88d679175287b15d56bf08f5597eb1) (br 72 (k 7 15 0xa0a6e469175acc44c55b15f134de5a45d6ac54349da06859fe8bb744ce2ea590d49e7614261cb65249e824f4b19bd54454a39892128c51b16c2b69728692128dba49d174ec9d27a58cdeab9b14198a522de8adc65a58a6f8d1ba9693b4a5412cc9daadfc49e821b45920489dc415697dbc865a146ab36cff30dba9bd8c93a4213d4c559a5c851749d6a49d0321556297315549396b3d9688f1feaf29dbb47) (br 58 (k 8 20 0x4c498931a0aac9aa2eafad44cd3fa48b59ea632d25a4b45bdbd33629334b6eadd1ba06dd6952a4a6b2d374b5468969ba5aa349dcd89da6ab522e9da52ddbb93b276dd2acf6374a1618b3336823366f5525a2f24ec4d6722e8fb6eaa9b99b8d296afa5a5b575315ba1ba5596a8d7444551a2293b9b22a94a3f771ec55942c3506ab7f25a5b56a575756e8469872d315414dc96a829ba5cb52829da2e9bb76ab711272ae5a6e9354ed41aaa6f63) (k 6 12 0x2a4852dcb4c3b74b504d94f274351f44d0b5a8a72dd0b6e8c35650b50d2c18cb11ac45b6c7b93a769f93b52e26bf)))))))
(br 176 (br 148 (k 7 14 0xa74ad4717789a8e9b98152ccb95a2ebb61ca9b12a0ad290a5c47cff4ae96a329689a76555472b63eaf1414dee629eff504db54e5a3fe7665a2e95ccc62a669592b52a2b3f13d485553a95328ea5aa6bbdd5954285bafd2d6292b4de2b03) (br 139 (k 7 16 0x2df3b27a9daa72d0bfbdcdc62c8451dba9b9065f8459665ddbc6761c7f4551a51547c48bf21d21b2aa7332429b92d66d5f28b895955399a5cd6ab2c4aeea9a17630aacb4bf998a4aaa98a8aa7cb6c6a3) (br 133 (k 6 8 0x4b4a0a6e58e5a2b5931f165a5ae6b4a5b211414b55f4de7e57d414de072b0b8a46629b9459595b15) (k 8 17 0x98b750352d554dc61ccc2362661cb45b986bbaaa9bcac2dd67a5a6f1f13360d3f5de26a7a5a06da86669fd5455ab45ab263e2669fa071f9b8bbcfca5a7e9daef1f4de574122a5054b4b4c98fd94a28a15565ab6a7aa48aacee62554ad3263e176b7a969fd04a75dd3795832683334c501869334de2b5f12189a6e485379594b4de3e4cd494f4a5aee9f88ad68a5ab70a4ae931f1b53aa929e9ba62cb447d4958e6696c56835913d524a595a64d063e1931f4c61a27ea7acf2d25aaea7ea5ced1f89a575313ba289da06b52954598a922073b4fd3390a6e263034ed495152195830c83234672a67a98d2c55b0e81d05373263f4713f4ccbb2fe624cd0328f4b1925ad9caaac656a8ea33363e2dd7751e564c61a15da3d2c516b2aecdc9fa932d28ab2cee42ff)))) (k 6 10 0x42c95a7e85aa64adff870eea5ddc40cb12ed9225d6a5fd9c9f92e5555e99a565da1737162b2aa625cbf5d94717)))))))
(br 111
(br 88
(br 155 (k 7 14 0xb197b2ed926299b3b11227d216698b492b6a1a76cb11d619966694d64c7d4f2d25a63abda8a48a62ab8649b4918cc1c51e43032ae52a7f2b26aab8a541d4355d4d9d8a6ceeee2ecaf1762f95e65aaea727) (br 95 (k 7 14 0x40535474a1ae6a488757aaf4714a56a9a296eaa1aaf3b24e296aaaf850ac69dcc4976495a4ed438e87b2cca55dc5c325019092198865c8531326322eb694863b0b276a6a6a5354f90a4e569273397713282a191d3264298a270305da7f55504f64493f4b8bd9b557515219894b2b) (k 8 18 0x4049f2b456ced4d57c14f3d93a42808634ed4d57e7e2be8522eafe24afd366210ea6e1c9fa9b7307e289bcf60dea5cc4315231d2e6498dea5c9e0ec909da96a7a56871a4912568ea2e9f26c49a9d929723e8ea56839214752741d176596623a8bb2d725d85566aa0c9d4540d0b042da62f314ac9f92e98c7c83c7498c8592ab08717c9b24556595474ad3e1563c9428515575257351435512295658912ea4ae6a4ab2d72244855b9665d8ab96c6492a46a6b21245861928e8c99aa14a692b9a914551928e9944ae6b7507d404aa32d559b1915a489764c497648a1a7d3b3259a42cad526424ed4b51d3f8c82154d649225dcc626334cb818ad2629f92ec918a64a463f05)))
(br 98
(br 155 (k 7 13 0x4ec9d96e4ee8f294b49d95e4ec37a774b618c3a38d58e6a2af6b1cec9dd2d6f1f02a5755dcedba16e379973b4bb26ada7f2b27a66a3a96a630723eb9aa6635455cd7b2451fb18b3adebb2eea9ae6b796c83ad7ab58d7b9d823accb72fc5c9483daec49abe762bcbaaeea727) (br 150 (k 8 17 0x14a611b4a12564fa3a5d9c44f8dd4fd064b97ea914246ae454b24508cd2ece228ca52a8f211a509c5721b47964ec42a4b928543518a9286423f895a7c27dba9fb26af9d1925c836a84cd1e422edd41d3e49aa46ea0e98b24e38922e9089f4a4bb2e2acaa6afa2e9da8edd64c2a53e5d972509935b2cd0738dd414b2b484bb326ea28375a49ba1a1baa8521bca7a98864a84474bb51a423faae71ce85bcacbb4744b97654b26c23526245d2b51c95a0d422877155d074c445e564f9218ea5361448b712ebf64924619665f9a127c46e245dca54230c9732cbb27d922855285) (k 8 15 0x11f41c95a0f8310f270b6b98fc43ac251121515576193e4996f292ea1aac256cec94a6a85a575f282afa622bea5cacad2ed422a25866225cb7295435557d3221ca554afc8fa0689a4e2dccb368bb2dca927cf623e52e7e47d0bb4adca92568ba7ccb4b8bf2ecb926444d725da7e6213ebb2b4a983b2428e5baaf0b95a1a17f318b84bcf571285815249dd044cb13318f95741d474fd3b2ae9dcac50a62626831f45e5224551123418e854c2c9dc4d034ac4756dceb125c53bba8422a46b4145e4221d5323a5d97e5c94ac345e4edd1329d8a3aaa6355a5567741091326c2a0cf4aaa8e64ae2a4933318f8b8932a4cc62e47cbb51c50e16a4a8f3f4c4569773b27703263179093140d139a9434fd3d16e9da8f1f53c81a3e9d935ba971abc4e5305)))
(br 102
(k 8 17 0xf73b2424ba4d0b4149f27e9ba4e14ec989853cac9687f25d424e952c92961650d2b0f64494b2743889a169393ac947483498b9a5b0b2173b0a543947274de8e4dd0b5948d0a546c051d3262ebf055455324d5151d446942990ea8aa1d4e29d2e4d99622a4aa853759450a334932c64c0ca98364e961b4cb53e51ae422d1a4cabe105b090b3f25d152948ea66164052655d4720b4306d94a43372cea9c4ca9c1d3eaf11a8297e8b91d49881aa6a1465052d71725d3eb317e2fd5222aaf2cc1c52aaaaa63227d0113f571064fa568097e6d106aba025b48542226a1a6e9f1435582836a428b21c4acf69fa0ea927d92c3)
(br 100
(br 75
(br 83 (k 4 8 0x4ad53138b954eee7b1425717e9325681926ab) (br 95 (k 5 8 0x126aba273b4dc9d90eafcacada569d91a8ec5c9d86e2a8be3eaeb0b) (k 7 20 0x15505091419051ac8750835886298b631d5d690fb21154388c65f0f6872d2914aadc9593ead0aa284914a8a1256951553eb92422d9229b23c8b9574fe564a50d4744a93721818312e49d968b921cad26c9d90e5b8f8ad2429b1544aa448742926ab0914a8409f53222d015693a2168bab4874f9425153d21d72cb)))
(br 131 (k 6 13 0x27c8ea7e9ba2e46517968ba8de9bced832ad5393a548ca3a968f2c291d4b52a256ca2ee6b5927624eb1ceed214e54d573b606f649eca96aaf3d15a5393b27d175dc4c96a4f4b) (br 110 (br 162 (k 6 9 0x2532b13d90a6296a3b0b0bb2756e43931b3c4c5f91d9d89f1565b17157535565c95a234ad2756f1f) (k 8 20 0x1515c48eded911cc50a7d0d0a123d1f3bb2aa9ad29e84eebb215c5695456d2434d4f4914750a2b45d252a8ada9ea3a8522890a7aab2fcbb29cb9329534f490a7a48a14eb8509b549023c9220c321584968da811c44ee42a127a8ea450a2a46d24236a146a20491122852a881c850d465274ad2d3add4284ba4c95a17654903412452a1b5691a8792548a2528ea5b615d498d34a0aa2ad2ad544ee629f9318ca7a9ba26486062dcad322c38f91f94c1496a629ea3a49d0d4650b475031432b1565bc7d2a0db7b27442d0b575a46a4b51daa89d2629ea3a855548a4649342d034ad1d1571f329314660b65)) (br 152 (k 8 17 0x1c5610835093a8510a4ea16991724c8bf44c874153a264f21c4ce97482a652213243aacb930cfe10eab30cbf429b42c855a284e9566a2760a2e4bb328ab2fcbb4282c2769ab086d20b611d542275051d5322aea12756d428644c84c9b436d85223c9054e9762705589a855094e5d97254d0b4e8d43690a29cfe5d86d4e85393e4e9b572430558fea11d4da4c8fa5d8f21d5220fa3993643a8450a450a4153a7b1564e9865f9764f5725f) (br 159 (br 47 (k 5 13 0x152399224eadcad22c8f30c48986ab32cbb296b9) (k 8 20 0x414ab5a49dc8442d146271642d532b8e242933572076b12a2a91a4e90142d8489a074d0911e4851cc9d5b89dadd264591e21a7d1cd7e65890a027d15556157614353d6189d5c9b412641248412e91340e9a2b90a4ca3a2acb71e4a916e55a14da190da23cb929d222fcab30d525d89c5494e559325c93a17e82aa479214c0a42809f4732c29ea1ac3116b9368d44e8f228a49484562ba3a418a72dca9156853690c4c901428e221471266d6254992149db089dc4d03a68ab2dc7924430d568518648aa4da51)) (k 7 13 0x13755c4b68e5d5579daa7271579d93f1340c90a570b24e55caac9e76a3a6e8f9614050d81894aa49d22c5b9971f4dc80c0c605134654290a83272a634c5cda1a5532529ba4ec324e9da8e9ba3e819eca230ccb274b92dc8fa26819ecbf4d))))))
(br 101 (k 7 12 0x2968ea2f072251525c8a8954b9433702ca55128a92ebf11744a5222f374a62b0514b28d424c88ba7d2e25c9120e93a2ea31323e95a1f52b3d25693a0f4b5587b15b0b1464392a57aac55b0d7eb910e4a94628cbb5f8bb5084392ea355825e829baac43a84a2946bf5692928e0aa5) (br 110 (k 8 16 0x2b4670c24094a594346b1f48e95a9910656a7450469294b21e92b4a52741895a6e89adcce56aa48f8612c91e5290523a8aa4285a269589b9cc8920b218fab522484a515a4d93e914c4f2408914e898a4443ab45794a56c9ca393f212428ac2c93a53071224855a4fc4c36a42a28ad4893b2b50b0c8f8b69d8ee508a14893a4b42ca3a339dc85957032bd7eb90af5585a4914864e9b8915160e60656a12269eae586bb) (k 8 19 0x44c7c8555443a9690a84429433705495c4759c878fa6a90c1422ca3274550b286a5449a1494a270544849d564992b8b986859fc8ed1485abca352895b0d1742e2a1169912645a852e21d172649754afc15e3e1839daaf1730d7eb323e45616958a11cc792649d2a57eb713a2763225459d2c95c4d421223fa965b28556077528aa8a9fca928c4ba625167e8a96422c0d8e659508b6818bc51616469863d2524ad378c93b938a2a85374ee2f01186a399c295153fad2a29464e8ab4dd2757c742ad0b8195ead5fae42d896c4d4b509562855a8284c8998bae42e4a55090a57aad7ebb)))))))
(br 131
(br 102
(br 100 (k 7 13 0x10352c5496a40c81a6f1d25d673b2963373347566ff0739994f1712e9f07e4cf1ebb8b4cb533336bbca51d7fabe232ff4ccb5a393e2632d4ee2ebb1665496a2d64e2a4b381b3c27d7617b53aecb613ebb5a8da9faae23d2927e6616cb51528cccce6c3) (br 140 (k 7 12 0x9993b5a99e5488b1cd33618ff57a0c998a79f95e51896a8c61abd3733d1c618c396861ced5345e6693c044ed374f56a589722ccc39f93f45d4630c874ed5f1d11a45ca532cf64d53b197174c87b265016d88a96a8d5c962085b4a661a56aa161aecaba9645e6e4c68e9e91744e5a2ed538e8a3d2cbb9a8abc5cabd1e669f) (k 8 20 0x9f2aa5da022ec2e90b0151e52a10a92ccbb58d43150c333e4e25c9f1fd769fc74286bba49969dc5c4cd3f8a93b525474fe3a31e99175792cd4d9a8a99e9274566262527262995d5616293149e0230c6f27ccf4cd3118667c542eccfa49969dadf179b91d4c51744ebeb526a9885a95e834049d8c6bb939274ee274b1669d9b6658b951cdb30d7611a4fa2e679fc8accd579babe44d47a58b92a427d3328d76a389d9fca38ea02a12381468d294c35da3a53602a12028911aa6ae4a92884551d7f9b68ba348715262b3c14e4da66a12bd76c32d827d1d646aa2bcc380a621658aa119e4f91ab9224ca13ea12e489294a732cc530cde23a4fa84f2266c3147998fe51aed062048ed841a5865293ea14c49d99eafa8e4fc056a23aff21d5f45c8ea0254b6c98a96809fe6da7d2f2d)))
(br 87
(k 8 14 0x44d3d087a089ea15334c66e2ee32b12a45aab449d0e23a5d585562aa55c9d6a2b3294f4b14c49fc766ea584914298a156196b142d4d645885558a093f9bc75334349b9572962b8450a9a448adac8418b695b390e24e56a8491898ad2aca59e84fca49fa7681c75276291d5c89552c911224693e792a4b95db7421cc32d6660c5aaa02ab1566313b55a1ca996a9b90155b0e4e49e1a49d3b15393a7f378e9371864fa851d09f3692251a66b10ab30eaa1d8ce80a3ab52e6324dca325c28d42832ae524ec9f3fe5acb)
(br 93
(br 101 (k 6 14 0x2d55f12a62a325295a5a8999e91945696465334c51758adc6705aa556e8ba5c4c8f67f048a84c91fc979ba669f) (br 109 (k 7 13 0x14d4a682a11dc4bae73b11398a2a94d7c4ee82ab21415c9ddde4f4b13b52412a2ea15a9524ed73190ab25c914fcb99d9414ee4e44d27282a2cee52dd0a324545215421a47527cc30e22850a915a89112721542b5514a3528a08f64fb7552584b52142d92e42a454b2a58a8087b28c5f19cddb0e8b9fcc3a7d732d) (br 97 (k 8 20 0x13749ee6c0a852d33e99a4f3b26a99933435199d89da9c99a8a48a3c549dc8a976e6b28a1324a52a4c596a93590771ac9f4886e5ae0c28e8326c2b4b541abe8f4a8ce4fd9c2539f19c5ac9d339d9274a5454ce5aa4cf407eb55169a57e6aa3a525dc4f16d5f0b796a633f19d9f9d834ecfb86cda8e83479373b17c6709ddcd6f4c5067763c5b27d8799a4f132769ba6a4ee66989310a6a0e77338988516a48a667719e4eb1) (br 164 (k 0 0 0x0) (br 110 (k 6 11 0x294732263c946b92a49d93e9122e559294351349d2d45ed227d174884b941435295bced4727d17998fec9) (br 100 (k 8 20 0x12724eaead24892e3f87f25e669f8a5a7f194349e9623ba7f1d4a56e4651d49d4b318a08f258c9d0d4cd314a5fe2dc4b18d338b80d49d93a7e89a965b0fc48a15573b16e4f9567fa8e4ce322153f94a4e8b893ad533e4b76d687fc193b58d334fe7a58541ac8ab27d330b55edff27a593b12e7b15cab27d1789cb42c2869c49ba1a9aa6694a2e4ecab93924488fea923a9d2e68510b91071215223fe0c3d9fe8b93f671338ca4f4b4a898da41ed419d8ae4fa2e98ccc9189962a10bda549f94a6a86a6698a5a938475334a52ab7b393b51d5f16aab27e2649d6303) (k 6 12 0x13f412ad032149d90a819039ecdc4ec7793d2c0a34c56e71215220fea1528a5a853e558ab27d72295532d)))))))
(br 84 (k 7 16 0x5054d93a669bad45aab44ba1a8b85549faba5e520b6a5acc9727c9d94239ade6612a4284ad56a29fca419e42d854280cb60613d2c4f73b0fe870fe4baac5596a42bfc1ec9326cab3a88a4296acf93b245683da2e4995699a5485648c928d6edd24e45ae4db06ea8d3f40e528b86493ea0ca44fc5e5a54c9ea6ea5cec9736cab93b144f49ba328b9989ba1ca720c6b26cdb1922b73a8096cab22e4ec3) (k 8 19 0x49d4b27c8733cc518b2d37422d46598ad5585192755d4c55d7c9e8f24a96249cec1fd2645a96529625594b51bfc9692e39adc2c667176591749dc26e88ea62a3cfd4b49c41a2a9692d488ab4ee3a8bb2db651c24ca72ae76ad88ba589321a45a9cab6da27270a0d55012b4a9c764ea3a2ea31279e94b22ccb51a27331832773d93a8e99a1a8a8ad5fd6351c9f89899a5b13a5c0d9e27a898b144e7e32cb33fc9f9985b9fe4fc645b94e4fc4e96972967f1fe6587f5591367c9c5599e4c4c52e4ad89a1a24f752c63b03649134cd150754d8ee1bcff4199e479130dedb45c9c2564e9fb066d9cd86b5)))))
(br 101
(br 93
(k 8 17 0xa7dacb7d4c5bd7ca9d0c4c53f5ba873b16e589375359b20d2d464bf316bbe1cf616a1dd065f8dca697e1ccee5b94fc993c99936bbe1d4a4dcbf0e199c152d8a8b75ad3b4b83c9067b1055bac24fa945dd4f3d93e97b7c5c9593725cb74351da98b7b59374aebf0303fd34a6a3296c5cbcace95a77773d8bf5cc8345cc645ea727048506578f6b79fa5613ea54845b93f151ee6e4562e45c22e998a94b5328a909ec5ba2f655049fa685bdac3da9b374ad17c98b5adc8acdc9bcac3d94b2745f1253515bf88ba948b94b4d17c8bad715ba817f5b4c53f3d89f3862a244b552cdc8c96a1ed92b713b5bd4a5bcf68ac5ec2ff)
(br 102
(br 166 (k 6 12 0x2fcdb9390e4b8af2d4bf2643eac6aab8a0c0ff5558d4230cde28cb14191f4de3242d335f9332fd2e28cb18ba7c8ca2f01) (k 8 17 0x4c55b4fd1522a4cd3f40e56b88ea4cd3f40e3a809c44fe329ba9682a142d451afcb1418a3259038e8b93a95e20c4aafd3e992664fcaaa3aaf40d339b90328c95ac680cfeee28d3f4cd0b40ece27c7b24cdb15f0b4bd84b1881cceaa23f3f4cd038ea0225d158b85796aa12e48fa669f47501b0e244cd77438ae33ace4b9158ba4f7f095ccd5158d4b267035293725d17b4ab68a895a774b40c6da7733b0dd48c9865a9721b69da2e85ad46dae4bf30cb1958578ce818fe790fe57a8445d4142c815c95e971fe1469d4848b4ce2ebf4f8a125c428a352afc42d214996261ad6035705b5cd5f1be82a588ea866e2c298aaa80abca32e49bad65a4fc93a0699a7f1d149554b98e964671469f5f894a6285a42999152963e8ba7cab8ce8bcae0b43))
(br 87
(k 8 18 0x2428adc555474a1943436aa8095a8ecfc8ca429495b3b172629c22dc872763490e97488b7204db2c4ce2ab4b4ed7b2ab3f418abe4d7b28c529624c58a122a2f055928eab4b0508f2492154abba9a8a957434f9775345f454b52a69da5d3f56a3b1f14116e8753505b595f2595f16b4d47586505574154d26ec3a9891475b659d4b534979dccc27d7f2b63e8a89790841956b719c9ecdcb5a5e7e5bef62ab1f4ed2d4d5154844ba7c90ab501abc2c52e3e9994152ca6cb4afaa69fa96ab2be99c156e16f3342d3fcb8c3a66a9c7d4f42d3f4b85fa7f2927f1fbb8a9a9699a86b726687b38b0a9b5520c99ca42d6c296a2a9123e9989794ab5219bc0c30cdb4895a80896bfd5336d3b23a80aac559b69dafe862e44ed628316a4bab69b27)
(br 90
(br 166 (k 7 11 0x10b30cb76d946a10d29911919f4b4b64e36c934b9335b845702a15c5414c4b1aaa0c284a38fa1a998712055126430d7ea193a2e186a5ac28926642ad22e45d27bb93148519b28973fd0349ea6256821566d17d8640d62c9) (br 181 (k 6 12 0x8ba2d1512b45d0b21b564dc34aa75747d0bb18cf36d1614a9b4ecdb33e669722e338679565ccad0b45d3f4cd2ea311f1dd374d4db459464ba674b0ff42eaec3ace4d48faad0b4b89120c7725d6f03) (br 161 (k 6 13 0x8bab48bc04484ee3396e2f8aaad2a5a5aff36d5393cfc8ba075b055d064e8bcc44152d546568e861a8541aa9231508f2acbf81a6636c8f4583a9dd46a5) (br 186 (k 6 13 0x23a9da83331558fa5686d2d03030cfe39917274cd0328d9e45d3b42eb6604a0d548f11eaaa169126d2e14258caca0a2e95a17012454b57) (br 191 (k 6 12 0x13b54e2f332574b25699c0ca9a073f0a36789b2aca322d4a2b52b2462a9f899c5d5f60d534ed410e6b7122ab09195b6d2f57) (br 196 (k 6 11 0x40ca30b77fa06a9cfd332a71715336cb8d064e819039fa665657754d5f958a79369728d032951585842eaa36f0247a5c99aa6cf4562f57) (br 201 (k 7 14 0x1314f50ac91d48ba169125aafa9701192338ea4895f52e025d121648ea48858a168580f655516225ccf648b130d0b809239d09134aa61b69728e1658a64a998685ab481a6e618a37fa3a595534ce2f61) (k 8 16 0x5b98655972489632b12e93a0648d8c5b963011364a962c922e284b1246564b54b808974c4cf648c92444b66a8caa301eca1445e02649174eeee25ca3a99221b6972430328e1616598aa290cac91349629919ead9815552e9f9375a54b5c541554918aab42832b58d534ed374752e54d379f8bbcacad5051d5193b9993f28dfe57c98ddd53476062b6c5b06b99659da5d1554ca9cccb2dbe2f6127e4ad374fd1d4b9465051d81a668b881264a52843ba4e259a48194a9e9470b30cb114130e4e9fa0695a165950b2c62f01216618c35050b8096267133a0abe9584cc9d3f4ce76456169110b2acb724d2e594695059e25d039fb246b53b16d5fa098685ab6af9d))))))))
(k 6 11 0x102cf42cb12e4a0870d052e50d4b4394d93aac5084392e9f1d4675c89756963051732d0ce4ba4ebf)))))
(br 91
(br 171
(br 87 (k 6 10 0xa111280ad4a92c45690b4f93b44c4bc2d2227d62c5156e12e42b6962da767089f62b744893e85a02db) (k 8 20 0xc927c9923c4ad414051247ad436d524fa149b0db26d6a911b626d6a9d256558d611a950d2755150514d4acb42ccb71f05b2352a568c44d0953d8d639a84936482868ab28938292ac9295ba245015c8508772b1ec958f6a596d7e6d870a55014c491234751228f2b44d8663495a7324c112509ace6c53747090adb09e359b6cf0a59595a80afd6a9720a5591f4552b5a93b4dd3326e80c843da9655c4d2b14e5699e80a62b564895c15722a4ab5f92147c4bcad0b2ad8b0313e998ce7f8a92649d29480ad4dd679b65897228e44e565850b265224fc14bf0ea338b14fad58aa3))
(br 176 (k 7 18 0x12b62c912754b18a6d972a32969989fa3ac52ae166dabc255ba98a2a9f95557d053262e9baec52d379888d5995e4853f2d5924c5763249d5fa2b0319261a3e3250a4e85966625642a2896d2d334c521145775ab24b90ab5aa02cf36d2e374e136cb9519171339da2ec92be9fb0d371174ed92ff5d890b245590d48592b528c90aec5a95685946bf8185a8ff6e9c280952c32e55f4d) (br 181 (k 6 13 0x11fa5a7655a166dabcc9156c3a2ebb20aa58bb6497e8ac0c085a5b24cf5aa666d841a02cf2e5466193b45d760f6c94ecab2d4a342cbb2fe0616270a32144e12c56a3fcbb6eb0d5f4d) (br 186 (k 7 13 0x4542bdba818f65d88fabd4a59b14b915eb19155db0c81afc6e922b496ac919e61a3e325014288fad5334b841a02cf2c4b95191745496a2edd30d37192ff5d8b525a9096ac98185a8ff385bac32e55f4d) (br 191 (k 7 14 0x62972a3055b762e8aa7ebb07b829425596a649765fa2b030dda5a76559b65dabc6d96a1ed0a4e82d63e99d2c9d8f655cfcb92fcdb4b841a02cf2e5461354a5429d8ef1316a999333db2494a5ac33fd761565ab24a32ecbf8189aa5296a32144e12c56a23e7fa8571544e16eb0cab2e55f4d) (br 196 (k 7 13 0x14b31462972a3296859b6af1428ba2a9fa6696ae69b95ebb20a509565796a64931295765fa2b0305ad2c7b26cbf42cdb4b8cf2e54626694dcd8f5949fa9f2d45c64bfd762ac7b26ca342cbb2fe061c26eb0c992e55f4d) (br 201 (k 7 13 0x1ec62972a3216559b6af25aa5a2e579869baec5a976579315a4b321d925fc0c26c7b2acbf42cdb4b8cf2e54625a5a53d4b4776dc4c99a96c34dc64bfd7612954d7655b24bf42e061fe2c5012b616c32e55f4d) (k 8 16 0x192a5aa42158a549b6a31ba3da7e52a2a1b6853262e9baec5590a5a8ba5d8a92cd925fc0c8e9ba6da025dabc2d606314db2a5465d95e9913b57a065d96a559ba5c97e2d592ad192618c34289f2d53a2763d9560eb4b4cc735ab24b906b2ad6acf36d2e33cdb2e5462c44ce7696b242c52d27d928a8f71713f508ee485928bb742e7219fa9699b0d371174ed92ff5d89dad486aaa809315ab24a3242bb2fe061c296a32384b15a98347c893fdbac32e55f4d0bea7a764ce2e414a12acb51ba52abc6ea2ebb6297209351b74db5f885abca5aed862ecb564852d926d94b67ad4679873328c968ee14254cfd868b89096b1364a6e7faec15ab564c0c2c4e11c2b5113509c2dd4f5865cabe9b9d))))))))
(br 86 (br 171 (k 7 12 0x2a45f93e5389722eb35ab24b91538ba3e2fe4e49e062fcb54b87b27d534eb3c44e6611eb593890a2693ad51649d3ac30678f8a72ae4e29cbf9f89f1fc8f2ce6616ac93160648893b0cb940cc94ed0c16acf2c4b9a6a8c52c8fa4e89a2d3b22b0b6197247d2149d8aaf) (k 8 17 0x40d3349d1744d2924219c8f50a0242dc219c8f40955242a14155216b8fcdc5097244a2b275a9334a5154dc5095f275db0c45d372e4c324ea5a069dafd5224e9ba965b22e93cec61aad6acf0b327ccf8fa2e4ed1f9384bc7c6924e8524d6a4851f4dd27282b581b24485292855e54890abc2bd539bace53c14828de9d6195611f9ba3a8bacc4315e55a96278af3c92a51a251529d6a22a2fb0d175d88fa76b52ed722bca92ec7b15e43a953f0fe93a7611252c9d0b578af4e92b0634ed13275ab0d7e10a81aa49d2d4934ecaf26e19d3b23cbf9388fa2e8e47d2756c3b16d3b57b0c12b2761956818a52acb98baedba1eca5acd3f23c930bec327c9da9c45d6653ad59343)) (k 8 16 0x96a922ad4b1fc7750c9d3345c8e9225d8ab24d1e5797749c52d1d5516a9f4745293ebb142913b85da4e6f24f4b3384893edd2844faacaf43a2ec514e8b8892650b45ce13753e27cce45d76bf0b3449025493f19d2b404bb52d4226a8f90b47e826f2838711faada57314e8bd7c6d9fe405265293f2d23e93d2d6a0de33d1c4388e2d8cea5cac328de5aa7cbb8284fe56c3a5a57c2d4b49d5712795c5d471638ba7ca393e670a11dc9f2155f8baed7ecd)))))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, false), (126, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 0 := hmem (127, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, true), (115, false), (135, false), (126, false), (105, false), (132, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 0 := hmem (119, 0) (by decide)
        simp [hcell]
      · have hcell : c 116 = 1 := hmem (116, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 1 := hmem (106, 1) (by decide)
        simp [hcell]
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3.main
