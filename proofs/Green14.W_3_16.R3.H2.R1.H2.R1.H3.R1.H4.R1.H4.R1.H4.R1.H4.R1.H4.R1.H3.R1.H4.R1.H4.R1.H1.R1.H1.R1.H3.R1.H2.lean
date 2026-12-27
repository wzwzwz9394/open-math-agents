import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3.R1.H2` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2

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
    ClosedState 114 238 (0x10000a0000000000000000000000000000, 0x10700000000000000000000000000000) ∧
    ClosedState 114 238 (0xa0200000000000000000000000000, 0x1010700000000000000000000000000000) := by
  refine ⟨?_, ?_⟩
  · exact (br 96
(br 99
(br 100
(br 139 (k 6 15 0x50cada3e8ca62af95b58d139aa865b24427b27465359d92d6b44455d11938b5318fe534dd8ca2c9e859cf65a9fa329a92d47d374c6c2a1c2c4f456ac4a3bd88e42d432e96b1b) (br 154 (k 6 10 0x9dafcada76a6a4b3d0bf28f8b458b6ad94d4e677130fa1d4314e4b1a694d9e8752c55b1b18b4593925ca91eed62b4958dc3cb899e55e765c53b33cdb0b) (k 8 16 0x12f3b2b30b3225a911457823982d7831549ea6950c239a4e4cd5349d2a2a76b46d0b33c8740eb49d9f688a164ed1142d6b3eea6a927646e9a27b1b88a1647d394953349ea7991f64c6223ee8257e16185152a485b3727a9e3c879154e6162c5f656cfb2267dcec98c448fa3698c2ecf8511fa0a9a47e8e2731b29ebb99f139d91b8588b56d0f2be9dc2c99bed27a9dec645622dd278992dac857e731f4dc87cc487a3f2db3dc416e54a32fb22d6b8f86ea6f1f0c669c952d9d83d95f33ce6506ca535432ea733b22d5316245d1d119385295a59a8c9dafc1d48e398bab1045dec364ecba4dd434ece6958593d5654d21c9ec4447c362ea7259d59afcee375d07f466362fcc1ced5393a1ea18c5dc57d594571275f1b61646527564bf2c6833f)))
(br 136
(br 86 (k 6 18 0x27493a3e8583a3faf25d095152a41e9522e8e4c684a54914899d4a0aaa50a9413d152a50e811f6cf22e7da26c326a46e4e47dfa50616b1) (br 110 (k 6 12 0x95242898551fd39439d4451425f9724b9465d1425f9a4518fe7b1463fa047eb0c9092a93a2620d218da16b7) (br 74 (k 5 11 0x4f5835368e7519d1721c6468f7124e549fb0f16e91) (br 82 (k 5 9 0x155504a113d47972509d4508ba5897f473f449d1765a4a5c9430f10b5f94291) (br 54 (k 5 7 0xa13aa8c5191b509522e4b72a53b135d4408cb3d) (k 7 20 0x28454ae40be81a48a2309862dd220f475144b210b5896e3d164512082a47a289d4c35c869448751a5429d16228433cea449028324eaaa450f19f474e954450690e42d594811453a4d534338b3a429ead23d50451284eafd0755097e21ccf5195e2829d589744398620ca95883fa1c54ac4ea65))))))
(br 88 (br 86 (k 6 11 0x1414b52544e6a859fb5d04198c474889e2a95746d43494a1d053a1bc8351c9c138893794a244ba9712a4b88f25c7a61) (br 72 (k 6 11 0x15d15d276e228f5da6c2ca0a9b1909eb71313e88eb29494c6168b89d4b543a084d0745d2e24a9f69b2701f6e2808ae160ea67c2d174648e1267d174c642c5d5b9cc2dc8124c9a528ba97) (k 8 15 0x1134cd1f33d3b0ca46d334b52144e6a18ca98b95750d4d3f6820d6970e6951f485a669d9f68da3c46d1eaf21690a3eb322e8e7512625ca32a4ea46d4721d3a47d1729a9dd1c5b87d549d52a28f4d24289a3f4145f5255d4728ea4aa74d2273545f3646ca3c4d17c691b45c93a6e92a428dbeca0c7efe104fd126549f4a38fa8b9343e9947ea547ea8e9db89655654d45c1f52d485fb355b4a69134112e49974549944d6ae276a3aa6367ea76aa831965361624aa1c2d5b11e378ee41b2c2252e29b3d275531b3289d194a52d47208d8f67a3e93a7ecd45a8ba3e93b17cc94745f06534fd1fa9749e830f2669b88b32d439388733c92a277127e89a6e9ea6292d3559859355ad0b22c5d2ae9d232b4d362f01))) (br 82 (k 8 19 0xfd2a53d2c209b398c96744f72328bf4f52764d816655db490f5a8e442cd32dca9898d65a5465f9a443d018990f4052a5f944ae9fa3f4b39fa75d08aec4c9cafd3a23eaaab5398a9a5167a4c3d479ed04664b3e14952a742c7a8e4549d4f68227a8ad06bb8905d59d75d08a93495dc4a7a5549ec3d472b6837d15a9ca8e49d438b95d24e9c9a65bc54fd2269da0dc485a021ac874e5019e88bc3c91404b9519154053d6355d4a95d4f4a687a36b1abe93a914057f652be57a6645cc6aca9532ca187822f0b34e5a1eaab155e4612855a456035923689ace25449502679433d2379f6441e94359237138783a99ea6a3698a4b3d23713a383a97250c4d599c97e24b3d56499aae98d9c4b5174ce9b13808aaa8250985011d55b35) (br 166 (k 5 12 0x96afab487a28942287322b6da1465d254a9328a91cc4c2e4491c7121c8d33d) (br 172 (k 4 6 0x10f555392b45795aa38978792d4567341) (br 178 (k 6 12 0x22f5558c8ca43472430f4e42e9fa0cf508cb892aa815043915793a365d9e8a3aba9cc6d1942d01b397f35) (k 8 20 0x4eadabaa44b1ab42dd6b4e8b75ae2a2867e9d56b9ed54af99f472b665ad67ec3c54d6745546ba89dd75538997f3925a2369cada2373d486aea12272d1971244d21a089097e8ba275519c9519f4722690a7b0f1411f465276265fce434e265fab5021469e9665c93a549d4952b472505190724b4ad40a8313484bf2290b405190751f6728da4b1311ba3a1e80c84bf28897274952b493a3646e4212e9cc6d2d42ece4e51b899d4ba20c651179e91b9091b899d4206268b97ead34cd445eaa48aea56a8e8790b2ded67e84ea0d0f24a22ec6d5d0f46c5e5021c97280c967ab389dc6d25899d4496265fab66b7d14355d39448c244d674853a1baa4a44ad4e62a23692c4c4e8d2969fb212fe6b71))))))))
(br 139
(br 84
(br 106 (k 6 14 0x12aa7a3e21dae479664bd9cab1192553a2ecab35e5a6ec8429cd72ee5aae9564eac464858b248129535968c94d69abe8812954d4449aa314e478a723d9242c8f6b956cd08351a4e6494f13) (br 100 (k 7 17 0x12353cc893f49d57a790f91d6d43146baac2a18ac19c814592c730a34455745dec999264b93f51a1f6b1619fad64653506d2353d7baba8693cec4b8da2fc3f23d4628c6d93851a3c2f2fe662c4a7a86a387b2c43ec219a9ecd527aba870b098935b92beb3ac298e7d452d96f25d3f998bf3688f2fd462fc9325cc327a9528cfe26b3d87c6c2544aa149a0ce3f93c6529cfa43c28ec383454a7969babb) (k 8 14 0x29cd732cab19619636a18ce9bb0c4b4fa9e9434b51b55d3a23ca735d9a135596f2d4a74cd1c89d5352d3364621ecd2751b49ac498a7a8ca5a5552d464ea419ae274bea5a66c3ca199cac986832b48da32d79aac2811ba3346bd65132c646374b1499029919aaca7a9097e2fc3d2b4d730eaac885699a811482661ecb30c4c91661896d73295533466e44a250c441dd62898968daa312f011d50f07d26546bb6590ea5)))
(br 89
(k 6 11 0x2ecab4ec325762ee7655cd48b058a7b5b458c62453328c51c3d765593f9dc9c12ad530d3aa695b254c93e895564bf485ba6448996c6493a7a438c9518a350d7f0b)
(br 69
(br 133 (k 5 11 0x21f354f4969433f0d55373abc9432724e87ade9fcc53721e4797e4b90f51c6c8db5d1f) (br 140 (k 6 13 0x3752d27e505494fd35adb3625cbfc5957572aa98a1ecb149b2aeaa2b1a6e858d3b41aea5b6123e9b967a992729e4649e274d156878bf47d0f5d861518ab28c564b8ab28ca1244e36b) (br 143 (k 0 0 0x0) (k 8 20 0x101ab95b88ccd232ae0bea725e7e3791f1b44c98a7e99a429e8a7cc5155352d2aa89d04a7a36adcf7124cc99af6adac7575fc9ed351b9a890a7b6126b1146f4a19258afc5f63d6f4fd0f1468f0cb2fc972ad7f5d4d55851bb99769f9ae630e8ba933cfa7a89d357f1926a94b6122628e629aa67112c71b1585fd548990643d96472829aa669ea3c2fccfad89f91d9680cc4ada0231b5c7327192b2a36a691b589aa0daa4a675735432992228a22e8d26a9674c569589434d08f5389bb24bb58946569431b9a9c435c9333cabb78abc6d3fae8c9355116691b5d86a99a44aac9335c47b3c8997f4feb6a32ec5dc6e4e7f))))
(br 59
(br 140 (k 6 13 0xbb4fd0f21e4fd0fb5b54a109dc7d0156ec64bade5d59f44e4e5667e87d34574dda0a9a12e98abacb30d4a28d6f49cbb35d0f6a8a728ca164d8493ab243cbb35cc9668d73353a58d274febb43) (k 7 20 0x13f2fc8d85f946a55d887d0d569d9fc0ba1e8dac099aacd349d1773da19c44ea5a0a43d284c91940d19a4e9c44993a528ac278e21588f3246d0fd78a520451954f62373128511538ada7aaed0e8228228992cd0f46d2744f686711c88793c559947b5048e43d1b3186aa228de64a71565dd04ff3509523c58a02bf2adaa6e8a18cebb12cb5648971566720c51b25012ecada46486870f6591b2edaf27))
(br 54
(k 7 15 0x99093ced1b64893c2c7f46daaa307f1c546d711b1ec9d9a91b43e168ca9c28d928795acb0cb8791b3fb0c18c551fd435ad191952d9a93228c992b4b564866d5cc1a7b2712256993334fc56a5b0f27b75a083e906a32948f29daa146a1d55273762281)
(br 49
(k 6 16 0x43c2763687a9c9349c87a7e938ce39b2c99afc9a88793a321fe86bb1aa53a5c32cc329cab8793b9983391ecb1ec870dc4311e2faacd72fc559fe4e398ab4b847b0c9325c324ad9aa16a735e3681)
(br 44
(k 7 15 0x122a330ca506f519262f90e3381e4b9275f9af0b06ba8ca12d59230d32236a3275aa7f0bb28cb5648c3529aa712229a9541aa7b46d3b2acfe1464b93a559fc28cfa6693a64972559a8b52b4a51ba66aad3b24238a86cb27a6b9971b938a0c3c52ab4a0a445fb541cc555196ac935e160d5aaa1e489ae64a8c87a963281)
(br 39
(k 7 14 0xd5294c923f5f1015f9966bc2c6b997270fe58c64146751bd9223d624b4c32b54a6a9c449d0b6b8c32ee3e3916247d925507f4646499b0b45485a6aafa873f51891554c94b9351bb1926250e6b0b8792d0475192e398ff5512241d8c3fab428c976599e4c48f50d570f1625ab24d7938648e22b4c93fcd46ed0c489ae289926ec2c9ec9e3681)
(br 34 (k 6 11 0x1151c5465894a7d12264cb44c94355972cd37485a869aa4e38ab42b67b46d3b2768ddecfe28680a278706d53938bb32e3215acb2fcd7858388722a86e6a95) (br 29 (k 7 16 0x21e648b14d55b310839a88d91e4e276335514e46471519f4518fe37d0d1f11148d433dad68da16d71533f90e4ba7ea7926658de2f9862ecfa4d54349d0b6b85d94a7f4650b192555088aaed3b42e3e95) (br 24 (k 7 15 0x55a362b6867f0faae8712e99a9695a3fcd4568a32948f2fcf63344bb75561cc551127165a366bc9c2c487374cd8790f375222c55a2d4ad29d926bc2c6aaba1f65a6ec646597e619462163fe84bfb2e2f97e47e1d53a1847c2c7fbc8bb0bf46686afa178754ece21e8ab2cbf2ec711fcfa1073549c7142dae29542286bb5ad3b1771942e3e95) (br 19 (k 7 12 0x1ae64864a5c7338cd4658969d83899c972fd568d837a8c8f270b6245568d9fc44cb1488a32d59249d1b568a33361e6bc2c1f49d51962324dd898d75fc6419327193352a83992f4317f270ce4ecd4e20fa50aed1b3f8a332cbf17f432851f35e1695) (br 14 (k 7 14 0x589aa528a32766a7112791b2220ca3bd8993996a7f1965f9af0b1321cd62550bd9ed1b16aab4ecfe524b913a7f0ea9e9c66a2fcbda8c1fcb52fcf643d6c9746c4bb2c8aa22529629aaae4e1565f94e4be9c47a3f7b146aba4e87d3c2c61e48992cb2d4489ccd7858aaa755d32c4d2ba5d1aa489932d3763281) (br 9 (k 6 13 0x518ce8fafe6b8d7b58d7a1aaf0b096618571b1264792e5b13a21c8f33546398b64bb2c4b8fe5f88e4d51947a3eab) (br 4 (k 7 12 0xa49724b4c938cd451a7628d9621a364ece62ad2f270cd21ca728e1e504a52c52228cb56485a992a343d1b569af0b039aa8dd879926bc649e92d4dd1f858568a14e9c66a1ae5093aa99c64e43c479428f9c6322c4511748132511193352a8bb26a93a16d71468f47c7295) (k 8 19 0x4f435c67244f6259438d90f55a767f0cd518c93984ec3c833252e2aea1a36ad35cc93fcd4418a34ec9723cbf3d911584cd0fe4bb75560ce30a8c431cc649549a992569c5964f63616a7b6bc9c504b1488990fea72d59249d1b56851a3c9e99b3150e1e6bc2c0d75194a559f6fa2771a35cc9ae95943c913265a6ec64bf91eaba366249728c4b4ed1b2a6bb1aa529c4658a35d80425d766583ca0922354a5388ac8787f519961fc875d8e686132409927f2a89d20c6486ca08ac478e45d8a14e9c66a46c9735c6baec47b2e4e4ed6b1ec6e8c92963e3e942bb176cb8c8a321e56b2cbf26f432851f35e1695))))))))))))))))
(br 144
(br 136 (k 8 16 0x16f24e89abc93a6e7da274f13da19a693c3c6b9ba69859c9c59d0cd30ca1eaa5aa37446e92d4972bcb55021aca31ae6ea5451aa4b35b86552489588d32ccd7266a19a654b54bdad68d9f6812365dadca4912b1d39d449d374cd1b47d7655506554d348b1a26b4b1ecbb5ad1b6e4a1a4795879232671b6ba1c619f61fcd34594119a26d24b9224429945140859142329d52a54a64375691966ed56869b94750d2553d3726f2744e6aa2dc43767aa0947495494d4c9d2e4e24f47244bba1834d1654c7e6e23f63635479998d1f4a5a8aa4df49aa4acd4f61e24e2a9525b9a74720c91899f6ab13391a3e32c9bac6998fe8b938b929ca1699134ccd743e6a34d0f4d4eecf) (br 154 (br 137 (k 3 5 0x404a3a1f1b32d25) (k 8 20 0x171654cf0d5809066bd5c61962143a59165dad6dcb0c93494ea50c57d2d0e32d250af408ee6a967435594b48d2567c3c48da73a9aa2af2367cfc419033b17669cdc5d9af3317e2c6aaa3a1e5d85dadcb16b9a626e5ca0445ac59e254bfa1e81659554dd316a875254b12064b2708b254babd8ee2ec5d9462548b6b8106aab48f519619a675ca892df59109d408d2194895888b2fe20a623d3ad5455567496f2c89442256369b889f97e69d1c58aee771b)) (br 160 (br 126 (k 7 15 0x19f63292a9966ab2eccb29f4b0813549d2c6aa51e332328e5554791d0c116b2c8d6f58ccbaaa32a4cfcb8cec6ba7aa3cdc2046faa9766b895a38b59965d9675591ccc13ac1aca9ed5502bfae24893f1dd336b976265714a9665557f5c4912ec952cd62fb) (br 161 (k 7 14 0x335750b33d0d0c3cd74484a1c8a3268969d76a35d4725b0f4e90f9ea045b53732c95278d743cbba990fb390f51d3d4ccc632cc3266cd3bac42c6babaa5a9994791a1ed505a9e93b264ea5895d5d52d43daab3) (k 7 20 0x7da7616fd3b669db077b68cb1a1e6be3d232f6a5d1d539392748cbda974736891a8f274a86ba7a6ec9d662669dab28f48d4f33d0f698ab26efb4ecb35bd5cb797636b5a6e99aae889956d55b9193890f4f5a6b6dac48e4e6990f34ed6cb))) (br 106 (k 8 18 0x8f9cc93a1e8fdec5772b91195aea4a96a8ba16254f22634d27c890f49ef6a7dc446465caae246722a7a6449d0f4593343d66ab226cf2d2baaba524549221d53a3f6f280d543aa035d5d72a2ba811a4459664fd0f40e0c46d0234b063fbe94520258d553214e57a2d6b67c8c9fad687a668d89fa92aea639560ccf91d945599e0d4775a4caad232a6445a9669b3e475918b5ecaad2cbb93a869f8cf99a6e2ee3e899432aea5ad650cb75de542975557575caab3a733e475321c4ccb29629fc9d1346c9fa0e8e53cbf2b25bc7d2723eb35d8b15c56513a28a5a6ea052248d3344e033b) (k 8 15 0x43ca2c6d130fd634aaa6f6d515692872d3a92d4c5273f6fb2308ce55718d96d2dd275c4cf266fd91d942ad4b2ed4393a669ba3e8984795e87dc4bce9c93b3e47532465b947245024a9673b13244c7e99e34ca94cc8cb3be8ab33c4e96a428ca99ca867c8d1f28e67cfd45496ca2e3230fa66a64ab22858e544526692a8b65288991fcd3254ba2468f9f6fd14958aa4b3348d743c87a268dd1d02106b12ecb340458a067759)))))
(br 89
(br 154 (k 7 13 0x494524af1b64b0f2b32d4648ca6292cfd3b14d2ae4a8cccc1d4c92052a0eac31a4c9b889556e763253b1a4d5c88c9206b2292d30f6c30ea69564c9438c5a66a4d34a4dc53b588bb2bd7f231aa6b99235cc958892dc5954ed4d4a8a6d2d3b51901266c935d7e2ad4d3f67b27) (br 159 (k 7 17 0x42cb750cc910f6a925648b724719454fb42d3b28e9dccd1fb3a545c48aa65653252a4110f246c94cd1f5053b144811fa994ad6423f675048fd652a4f1764588b2ee3e99943878fd7d8c9859433f64eb11aa52e82a6a8622caf2ee467da668f8af858bb9dafc3f4b7a088fc2d33b590ba9ab242e9a494fb13949593274ce76a316e324b1536173d) (br 174 (k 6 12 0x14b4c45ed65a5ade52cab699771f17696aaf3b2ae23d4653c8f5890128f1f2be97272aeaca962ed63233ec217414454d93acea783557e58a7b27a3a7624e5dafc3a9026aabd4f34e46176d530df749) (br 179 (k 6 15 0x12d52d3d445310bb5250e1525bd25194552d4a9625fc8c1ed5791b4f334ec98a2a8ca7a96a770b15efb10f8ca166996f1f) (br 184 (k 6 12 0x2bca2a5a92a7647e969519247e968724a9da7296d6452e3eab88f9395e4b54187a8c93976519254b54187ac44b6162c5112daba8bf28d4196a9a405fad534e4e49cb130cd3919592c61f49) (br 189 (k 7 17 0x10b4eca686ea65954b6b29da55832ae5b91f4a90f4b14b2ee3e9da728aa6696cf44961e998c922e4e5dac435c1f21c8f13e3eaba4e57a8c5056352d4f63ca3dfd6f23caf9394ba19279d858d1e6649d3330df619f93aaebf06aafcb152c8b9397669dfc5f90eaf91893d054d2b29ec446bac61f49) (br 194 (k 6 10 0x49d594ec9ca030b2b30f24e99a2a8f9f6272d5264c92c616ac847f06a31fab15662247d273ee7753) (k 8 16 0x12d405254c53d24e9da8c8f90f2be9621e7a42c874ed4628d628128ea1a2a8ca82968a5d3499918a0bf519998a3c2cbb56c96d2e4e2ee766048faed152829dc9faa9509da1eb221e87a5a7a2670f49cbb5891f23d7f25b0f51aa4444add3541223631635393959a5888a9727a1858c9d4f9d89dd1e662725db54c37d8b729e43a3c4f10eaf24eab8abc9d1999afe46133412b29ec444c946752ac9ed34275196bac61f4923e34cb71a687a5941515594a8a5c7d275fd572bca0c3d46266a0c3cfb9e91f24e9ea5498a0562155a0aa6a6c9d3b13993aae8cc2c22cbb5f95ea7c8ca0a46a6ab2465630fa4e648aa3292a624455753d4799858d1cbb2ae4e7d8589d493a62992ae160d3a5a1c5d902b191858a7a5594154e97273ec49e7a8aa3298a5b0b296439625fc8e938f))))))))
(br 90
(k 0 0 0x0)
(br 72
(k 0 0 0x0)
(br 159
(br 84 (k 8 18 0xbfb2a3b9f6acb246ba3e1ec93acb5496a3264a941bb5932e32992b26494a52533911326489921e8f906a532553ace0c534fd8da624b49954d4d99a6e9da167d83e93b570944ed153319680bf47e87ca1a930f918b735e3e93ac41b65a7ea1e4ca922662a43c4b49553adafd58d2c58893ac5594c55f9acf447d1b43d924090f589321197ea668b0ad7ea5c919f67f0f63fc3d4e4c43a8da4ab55592626aa04c326687ac499578398ee4bc6c57abefb22dae26293264b165b3491a8e17645a649398d92116c93491b1cd6e192419ae9940891a369ea4ec99a863144318a2952649d3f5621ec9932d4abf0ea4c94d2ca7524e99d183ab55720bf296aa14b552ecada496598c6d2d4ccfb1726ec7c4e52d649626ac9e760755953d536aa5cc6d3b4c53342d2d2671943e6aa3) (k 6 12 0x14d10f51ebe4dd1951e9b1b065c3ebe4669b252872d0bf33543193378da5b712cf3b066d353b8cc2c35c932b4c924b0f4069a50d2553ee2464ad9dc8c3f54d57dae358c94b4fa50a8327))
(br 154
(br 69
(br 103 (k 0 0 0x0) (k 8 20 0x28ccd2c42247158a626babc878bea797e29cbf2b6920ee508fb0f17c7f2b88257a1c328ea2965a21ca51965f97651ac4af3e875194d5295fa1d59a1d44556d3455d7b52cabdbd79aaa0298a9ea3a6e85a5a2fccd888b14b4a3878a343ca495f4b9390f28e27710cd3564e8ca1e35626ab15e3587332d1e6b8918e665d9c6494fbc91b44ecfa72848da5ad74397962d6735c151444994a61ab26a9632d18665125bcb1a9e9622c58d4f46d389234950f80b243263687c6446d0f4059288a869a12d2cde44de46a7a2688a376732296a8220d927d0d5a4a02a78c95a64a8f2369694b93b5ee295))
(br 64
(k 7 18 0x3f444d3d93823d9aac962898d8874ed71918afa8f1b48d27bc93d3f4cd5c856c6d0f48e635503355ea59629e97e3d0a6368583d2fd3d938874edad52cb12fe461f4fd32df455ab291a769ba1693a26d0cb444ceab29629e89ec6d2798b242fcda2fd3a98c641af272e323a09573f42176787d0e5a1f4cd0e64bac5654f4569659257d954ee3295)
(br 59
(k 7 13 0x1271fd6f2fc8f2de5f91f110aad35494e51193ccd2d46447933514be404ff130ea1d5561d50e10e751a465214a244cb2a8daa2ed9213c6529d6228d4b0f21e9ba263f97f230c992a925367a9b8bb0ca50b5c838d8c920d01898bb49d37918649626a94b5f24e8da8f71246659134d192588fc6a992631435d91e53a1e1e95)
(br 54 (br 74 (k 8 18 0x1012243794275174d50d63d94465a1c34cb2324fa5087557c876ba86296359969dc9d254651b19256a031314f0f2ae93c8c9e2dc8717e398dc2fd265196e9d90e2929c1db0c263243f17429d925b94464cec539d44f7b1926a864c6ca1a029ea9f0f23688c4d1932a326d3232782b49f1b43d2d4cc27c8f760ea57c8d11d08d54e891b5cc95b85295e5b9d49eb16a495ed096f4d26f5f09e4e96f3b13d9c072d0a234d8587e20ca22d864d345135ab62b59629cc332d0eafa77530d71aca13a8f65b90e288a72fca12dcc68e280ab59235d01325aa63) (k 7 18 0x91a9cc32bc49c8dc3c9e1d4d5444c62becea98b729caf0b85f20255a3caf04844d3511e494d2847d2249d128a72acaf30d0e324831311e3e8fe4484a20852d552d3250f4b19218d5389cf4918ad1c52611b48d4ec92ad194794244b3493a768591b42cfe59e1e3549321cab47a8c46d2728d92bf)) (br 49 (k 7 17 0x56b24451449d35407a3fa5a93464c33a8a229c9730d926ab3464d648da4e3acf46688da3c893e93a274517eac4238b23e9424cd92589aa4ce23130bb64962bf0d335ccb2dc7b23689b0cea2885d8d649e168db5c29e1e5d8e68db2d6249c579a653c3ca68baafb5c8ca27016a9012375d2ae6aa872d1ae808d6478b2ad15a5d942cd236a99262fcf59295) (br 39 (br 44 (k 8 18 0x19a75176872ac512964f56b4de3688a1687a2644d0f96a3249e477b2265197ea5887c6d319ef2c66ab29ea265197fb70cb9390f8da3249e4628c7f43f1fa319a5ad1189ab29ed4c55cd38da329695f878af34e26656476727a8894624c871b93d274523098622289a7a669d4334eac93545122693a1e87c7843e9666a7a7521e8723687a4f5f4ef6e0e5113245d144a79d457a1d3b26e8ca1f5f0fe878a13a95baf90f438a38fd18af654a5a7b4d57d3ba9828ab2b89931b4450f1a71350489cb43aa821c8a22e9aa64c8ece95) (br 74 (k 8 20 0x43d4f2bc8757d3b21e162a5ab32d19519285113269a49d37d38529263d944588fc66946a5a2675b88af438bf53e7628f1b4dd2729ec5c3ebf7b1263d90f2bcea4390f54d43afa77b716324d9d4051954cfa43d5fbc90b4ed134b52328f1b4788db25115087521dafa31475c48719287d7d3b8d91b85864c6e26216a3c3d4b4ed372bc6ac4e5a5c45c589504ea64e556915f5391d9c445892c439324ea12751d1e57a9e750d8a08ca24b8b649d6e246d434dc80c9d0faf849d4fb8e2c5de84412e3492bc89a4e87d348dd7ca20f70f44d272bd0f8f) (k 8 19 0x2be9b945a3c6d4f27aa7a970f44c87a872d0fa5091e57a1e6bc9c9ba4f230a23a9275590e3248221e9ba1691d0d3135d4f2fc8f2b6924652d53d3744d27af832bf55f8f089c3caf3a90f439374b52744ebe55a77b724621cb7324fa21f1b48d1e5092728dae2927521caf57cabc7e8c32d4b938b19190f2bd6b446269ed4c43da72b76b57d478da3250d4754e5a9da6e17f1b4652d8594f43caf8983a97e64e564767))) (br 169 (k 8 16 0x1194ed374cd314442ad5b4eccb6695f2be97270a5439632324e87c4c326462e912659896044499769464a122687b269a4dd3329b0f21f13dc8d723f4e30ccb2ed0e50d5b32d3744ebe9da544b57787a6288a4e91a2644d2717c61c3d4f2bc89a4e8724ead9969ba275f4ed2a3b0cd938b19186589943494fd1768716280a234d296ad9969ba275f4ed2a4510e49d469ea262ec8f32c504ea64e544f6af4d57c89ced2a59) (k 8 15 0xb693a5b95e950958da5a898c991dc45ad37a492344f1612d6b2ed5f4d2664ce269bd7cb7abea78de5fcec669625f83a8a2a68bb6d4ec8da26b74a914cf2228ca2687a462bcfa29e4756d231f6f25089328dae53e860512c69244f422479599c3d5f53c51afcafb387d284588ea43abed70af87a6e9da47430d72b4b7326369696f2930f53cbf91a162be27670fa1f6ce534752d225a228757dae43caf50e8d2a2f6871445ee1eb7a6649ebe2fa9e752ac3e9422bd5f6ba8624685a276d274b7b3a571e3b10f3d8ca28eae69869de4a110eafb5d434a99e10e5fd5c5b9ecd31135b94155cd54ea56ce59))))))))
(k 7 15 0x48cd330c4e9fa4659a6e8d352d6412a9eb2cc3528d26e8dd668cd3ad34b28752957d57420d5e47a1e99b35659185b9d46529495a693112a4eb5e1633676b1272163274dd0b46d13a39135bc8f53e761624cabc8f53e46d52b45c5674c47ea63a53287a35cbb2b6fa564a32fd132c6ab11)))))))))
(br 100
(br 99
(br 91
(k 8 14 0x9513e9f95224a9be3c94a4a86a6b5f4fd2b1b17f4fe769493f4ee7a4f4eb0b0814351a5c96a548a0d351122a2826d57e9a88d9d254a81c6a2b090250a8295acc7c46d615352521aa9a9f754ac9c1b6c625e764d83bc7c7e49c5e1361fc7ebea788dcfcde2782a9229512a30922b94fa8c2b493a173f2f859ebe3793e8fa7f1b2365dc9c3aa52bac2d2e23d3f53cfb15d1f59ac44bafe3792dc7a3e2b8a347d63a993b51d278698f9a88fa4a9acee9f13)
(br 136
(br 86 (k 7 15 0x9526acaa5267ae2256ba53d318b9314df3e5c55d26317dd93158525c8b348b917cfafc93a2a98893c6e2e28cb1a9e0c2669f13e27b175f23cbf8d84aaa4bf5be3e4c61e4c53785d9c5292e34ed685a364d95313) (br 61 (k 6 10 0x29491234619669514d4aaa49e97e6694a4a9535d14353d394c6cf710bb2cd2a469315493d52cd420c9b549865f972db) (br 81 (k 6 11 0x2a4bf19a4a8ba46a5c4bcc4a692a2e8b9ae91aa51064a972459b42352a92972b312a438a6256e2dd162cf) (br 51 (k 4 8 0x8d2846d071549865fc54dd33cb3) (br 46 (k 4 7 0x2c491294590e2951b55d) (br 41 (k 5 9 0x13d5751ea51726d097549865d93e58972cd0a538966dd) (k 7 20 0xcf2fc4b9ba3694b430b92c454afece2fcdbb89438b9319ac6c5f84f54d675459aaba85a5ca5234955893659915294b34c54d19a6154a3c144cfb5a2e45efe4d5178d8dd1b4a5a184b92a48ac4b308a30aa51e2b0d22c8dac2889aa43694b85c38a92e4b3296e2a28d49a8b23686d255521b4ddc28cfbdae22867311e2e2e4b16d8b12ccb692aa9478fc509725297e588bf26cb32c51e49)))))))
(br 86
(br 146 (k 6 12 0x3094a3a8fb71151455316696289a046651566a2659254858c628ca5678ea439319da9b5d03d1557e4e43dac8b128f3166a273512966b22809633f) (br 141 (k 7 12 0x3dcd54528a7527685c548fca42ba61a2a72948714a4836125231a2e21d3545ce228f6722735574424ed172273518d444b94a27f3b45e9abe8dd227154fe522966aa122a456729aa0459c8be0d46455295f83da4e8a90d613ed9b3115713d2e9894ab1) (br 161 (k 6 14 0x4a5310f661936438b6bd8c5c7c6f42cfb49d0f51e0cb11f645cfb49d0dc1afc9ba62999f685a522669f2d54f8ba1b7513f8fa1a7da1e9aa664a5374ce2f5910b8793b2ee9dc2e5367) (br 171 (k 5 11 0x13354d3b24ea9a8e49e769fa6e99d34c7adea797f1342c5364efb) (br 176 (k 5 8 0x185515053115286a84aec042178d388c25b6524a6b249c9fae286ca68339) (br 181 (k 5 10 0x54a171f4c5334d486a624d55f2a49b5b5158b8b3d455f8f9f74d) (k 8 19 0x45a05011ba89a62226a12c5314069a85a3c45682c08715444eece9aa04a1d8889dc776988ad92b272771327693adaafc7d0f24efba6a8c54d4193a2687a3e44e7647d1385a6222f5b3ec9b25c8d22c951f68f1f65323e879f6672a298a027ba6e9c8f894b35593d9592272942d35518dd4c51e43cfb306162832548d9da8c5326280a3c93a1e98a027ba6e7442e529392744d0f9aa6698849eb6cda2c45dec6b1ec93a269b24efba6e4c16d134e29ae352d5e515b887145682a8a6250859ea2989c48f0eaa108f4b8ce66ac501a6e244a535a8927a091524f4134d426855f5890f8091507194a2a5caf3710712e579b8985a124f9112743652d09918ad045caf24d4e35110b4d527a0ada6991f42e2aa19cdfc89a1687a5a93ae298aba4c61a54d474ec98acf374cc5492a86c4d0f3ee9b75)))))))
(br 81 (br 146 (k 5 11 0x2e2ae92a4091348a62575633b16298d346dca41551a2559b35) (k 8 19 0xdd3350d1625f90d4656d4b50fb38dd4c59aacd0c236528790e8b894a2f3f294dd2e88ac5c874a4dd2768b93d949625d8de7494a4e374cd434e39310f4b902ae8912c6364fca521e972768ba529ac6ccf38dfc1c62e8f84fe7685a2e3a9c6376b23e7da4e266b38b8a8abaa2ced594d48a92f178d91714a2fdbb432e91f2169ac6ed789276858b3948b3a1aaecec875650f27aa2c5c9eca6377510e3a91f949291d6169da2e28a9ea633b564b3a7f2945e376113b4c62e9ba66939f60e24faa4b92529aafc4555d9daee4dcfe375713659a6a9888f93a769ba664a53b8f89b879f6071468d23d9babf2445da54a526e4fe76285319aa5229aa448ae4b18dd342849b5491e59972434a68ba9ed456121a96d05312454a5c46d2a5296e81ec399d90ea6a523aaa4408eab92ed9b39)) (k 8 20 0x4bac4588bf44d22a530c9b262b52ea5fa66b310d4fd5d9dab285a2e2b6a9616520add84b94fa1a6112ab8a45310c32c4b58992a6ea3e9a17ea930cbb2e4a52d4549423a94a6196a8f9c89730cbb294b52c64a294972e4b526c456262a4b1418b9a2e85aa4a16ea4a8f1a89b1f41854a45afc95226216a930dba4aa4a8f1f8612549126c81102b50bf529365a90b58a3c920fa3aaa4952e4a52d442c95549865896a8f298bb0c2a52d58107b4a8f26686d45c8d5f5222e6ba30d445aa04a12c4ba22e99c545cd0b54936dd08324c95549865d9725a8914d9ecce0d3244faa930c98a1a8bad42d3574ba62b10cd1f4951d552619764697219a3caa49f20d362629faa33b13d36cd50b22a75528cd644914c57136d0d5a9ece31b)))))
(br 105
(br 134 (k 7 13 0x22aaba7b4114da799f294d452e9e9a99e33e772750c67d3e2786596e9fab9572dede2537515da147a4e5345bd0c98b569e67c8c52d139da4e94a7a4652949d2d6a844ccd41abf3b52e725057f5b6871f1654c53da08ad33c8791c3ca2848c8236d9d5f0a732c83b7abf3115f9887627edc91a9b7b9d856cc66b1b) (br 154 (k 7 20 0x10f6690f518a189ab4b708f89a1e93ab628e620dd2e4c54a91aa448d0f668a1898d532ca725c41222cd52d3d21e52a8c790f687549131ad6e6d10f48d5277091b5539549315699e8122685a1e21f8b11e87a4652ccc83549768b2e466889d349296f2380901a08ad408a950a549da9691a4e2b91149e66b3) (k 6 10 0x92c7d4306d8fced3321c9ea1692a228ca3e99c3c29c8f4a8994a4cf3c90f2313b5190e5d91f33e9727)))
(br 102
(br 134 (k 6 11 0x21e4fd6d3f4c4409155496a47a63390814c51f504ea94a2a28cbfa1ab427aa1cc6764fe8e45646262adb6271262ad4e66b1b13e4c5466d81c66230aa54e4c57e5d89f25d0f2ed7b28d62d5) (br 109 (br 81 (k 7 18 0xa1a36b903fa649520c8727c755cd35690fea793e9fd6c8da9c94ad429c8f10d523bcc43f9765a8a7c45432d62e4fc9f8593f23c9f8da5c20c41a3c9554888aa54e254a75dc5492a4e9da667d87f8fa3627f1b3ed0b5494e46d76dd040ae4a7aa4b59389fae4a72d61627e367b) (k 7 20 0x5493e509724fd3344d4e5d8b529cb992a64ab85f13c6f16a9f3d8b942c6c097aba867f24cc347c25cfe9b27c5319c939ed524283fa84a75d8a726d7258c444ba3625c2625b22d4e4993f1b54816d338da5d628f1524c81ec973faa5364f89f88d4ba36a95387f12352cfeab8e69b24ca75c89f2c576d5)) (br 139 (k 7 13 0x24e99aae970db3f4c4a8a6a9882f9ba4ba2c98aa495a6ab44cd2743d43adaf6b59274d90f358b1254990728528d7711131479ae43d465f8732ec6728c974f8bf8be6ed544d6b6539bb3109e99cdd161464793c98e1c694085cea33d0d2a8d0d2b1b1325f881162510d64628ca724653ae44f91ea93688da9c8f27c9b2f84f8fa4a916bb1163e92a47a9d2ed5) (br 84 (k 8 19 0x42d0f49c28e9e4f8fe22c974cc7f49cf75b0bf5dd375bd5f27c5117c978d95193a1f4d24e8da1f312869c9ab2308f9fd4d4cd1b49c9743d5a1c4ad272754d52950c58a668fa1f4d5189ca7a71252814c4ad26343535322468da1ea727c3fa6c9890258a8dab3f08b4cd5f25c7fad90fa68d59190f48e6246d4d14739272a6a64a6a86ad10f46d4e4f93651b567f6711bad919a694d3550f98a462b4d521f1b132a6a76a39fd7450cd523e87a8e7f53) (k 8 15 0x51afc6f1fc50cfc5117c29f794f48dca622a891b4454f508a22fd345d94e6b9862834f56a5ca0c8c8da76a6a8ea0a1e26d4316319918bf28d1b131544b151d0e164cc339239992e2c5471b1470b1471343c87a46bb9a8ad445250da5184ba8e6b1b0b19fa232314e9ac3d13b88569371b247431473923ed521e23687ab4bf3693b9988dc4ebf35b392342c28d0f8da6e9da1691cd6ba23e2ee4650e173f44ea69f)))))
(br 90
(br 139 (k 8 16 0x24d2e5994a98cf426c8f4b9676d26258d344792b0d1324f52940551b09232a291d873a5852742d51c982d17498a2aa2df71249d2948d37bf894cb5515b4e09524acf46d436ea27ea95ed5f42d51b58a965c9ba676d2535f16298c9d51a68acacf4d25298cf493a530da1b2c4a88aab2899c441a689749e86ad0db04d54ac495a6b5ace8ba368fabe95112e36a2a812c429d53319e850e633d8684ba8c86a555b1b) (k 8 15 0xe2691555a5ca8c40b333d2c4569292653b5354621562a914d5690b5b94d2b53d8da4a1c4cb28c2f8da8526480ab55295093a6687a3ea3a18a39c9014c49124e81146acdc64ab311f9ea7296a4614667c9ca699f133ec33d97239493b60448d96a19139cca51540896a7232d3994b1a269c438a52a3b89131e49548851c9d0f48e6250d234f4abac645c4d0fa0891a7e98a86b721e89b2c98a471b58c3486951204b126240a664a50d1f49494a4aa1bec27b299ca4a4c91b0b518244b1a69615467a86a549eae4378f6a78d89729c22b295064e9da664a63649d3f919fc93a7699a468993c93a368989746d13af97c4b8bf4f236899bd96db))
(br 81
(br 84 (br 139 (k 8 19 0x27c568db4a91a49c49a1ecb23edb27b1b36d343fa1e43c7f27d2e1ad6c3a92a5691a0fe8fb6d912538329b3d36cfc43c7f47cea24c7f19c791d449a9d5a4688d0ee75354ad11e32942888e248a5a451aa38a9a5763688a9c9936cc485996c9aeeada7e4b90c1c4d51949523eb08726a8caabb324d0da1d1314475e446ae2da6975566fa114935f46d9e86aa0c8f2551a1b61a1c4a69ab3196a948094d132a6a34ad436362450d0833115b016593157454d4d99aae8dcf4a7a3e6d2b6231512a53cbfad93f53a02b3) (k 8 17 0x12a6ec7d0f15fbe8a5d7ee22353d4c8dd2348ad75a1514ae91b49d5b7d24e99cb676272991d46e91b3bb288dcec99ac92747d3343ea649d3347d0153e9a2869b8dc3f97e8527d3b1af1f4cc27e86fb27aa6c6e533f1678da4e8c97e4650fb6a2652cafd9d590da5292f132670fa688da1e93cc53f11b49c2b36d367a53412a735ec9fa6c6d431422c66311102d54688da1689a1e939ed3f22697297312cd5a20489a4f012c65b3513fa6afa4fe7a5fc9546821e76a6b1e8f1fdba46ca6a72a1cec4ac463e2773f63d110475fcd73f90f5f0a12cf5e6bb2e4f07f9d89588c7c32cd727a3f4f9395d5ad614f48d55c94a33434d499a87117d885374950febfa9e8f9d44fa6436a7b2985b6c8faa6deab6a1aaa4f961644b19da62899612c5318d9294555946df6878a12c457e3687a5293cc66b0d)) (k 7 14 0x14a879f6245152952b0d1354f448cb50d52a2a234a54552b172367da1e08552d353d4b48d454438b8a5868a51ee6a9f11f99a1e7d84aa355d4f52d8b84d254a78686551a9ea5b3315e6ab313550e7e26a7faf93e0f67f23443677198f81ecff1f0fc96d7d3f53c23566388ee419426f93837a5d1527e8face2edb))
(br 75 (k 8 20 0x1ed0b35c9b30c3da36b731e8c4d61e2f91e8fa2c43d35659ae439629f25210f3d564b19ae3c588b19ae1448e368fa1e276439b487e2d3357e6b672b2899637113d9a90e58d7493a3e879339aacc44d5a4c9aa0759ec3d4f23c99c4c8794e3aa559624d134f8d54451f5990f1fd1f61c5c28902564772352a9390f246964e465a02959e89692286b54a5235633f1330c23ec8c53e7b0b44c1f522aba663fc9c38a55960f67f0693e91a8f17c9f889231857f2351158d4b11191ccc46a230b0fe2faaa6b92a59c9daa3748d0cb35d1e27b1eaf9439f93f572bec7a7e4fd146ea7ac7a7e4fcce36db1629e94352c41c8d1b49e6a14f9e8cf1106b47d2a53962d523293936cb2662e12a4194ed54e452b2c9923e48a369393eb7868b5b5467444995988cb5525444284fea292227c6f1b1358dccc488fe99c9c8dc5db6bb) (br 72 (k 8 15 0x11b2dc8c91abf14ab1286658f627e364c88a8f6955bc34b5927658e22c463114954284518c95a1845434958d89f2c495889331713e48c3890646a94b129daa294f62e47d29d3224f5d2544523622db0954ccdb42a1a4cacc5896e236951164c5514a63623622bf29a9691a11b31889aab144e2e1232cca5b0afd1328a96a545b91ea10a75fcc42de9a6aac61a2dcfb0a21fc8b4c899388ce0f64fc6d0aa192342ca6c5d2965827e36671cc2892a7f5bafc968cb5fa1f4b14d65859d356e6aac67e2665393e3fb2c52d968f50c49dba3691ad50fe45c446aaec2547da6b3a1f6ba29c9f19c7d3688344ca74684590ebf2168f2ec931aaa76ec6db6a9) (br 69 (k 8 19 0xa527c0f7358da153914e3c90a4d93e4054a1f50d58b54545278b9661ee6b1116252b2c27cba93a321250f1fd1a991234dd0b3ee7e898bf26e4e45d474dd633ed1f2226a9974b2275712365cfc56a7a7d915376fe8f8fb4f67f1b0bf23d1fa5a3613a28d71476da1a7da2685a2ebf17f6f0cb93d3d1f11748d962fd5a36daa4ccfc5692344d964fdaa88e348f8588cebf47e3646cd5246cb9fd14b61331b05f3747b5fa964392aad1b65690e4ab542b4691f57e4aa6e8db2c3e95a9ac44fe4a54d51d116142953e374515f9118fc5c4fb1e47a9e8fd4cb3101918a25992d52cd48d93253495568b16acfe6614280a544ad644d6364ca9a9ca233d21a9aa1c32d0a889aa388b399882b144e1ea9) (br 66 (k 8 16 0x21e3f9339aa7c50932142dd4552b1721e7d8954e4a1446665c55dba89b4648d4cacc4c91a1c5154054a5891b4f8469ec6550b6c5b9aa6589e6d89aaa68bc44ad3548f32c3fb0cb39982fd064c9b636d3f3996c9e9ba251b66b96e1cd9f0e57e6d14d5fa629e93d9faa68b9b6439fc8b9ae6daa647d6733938339b53312a4f9fc278c65b1421327f20c9f5f8f224c9f58cfc58af75d0479cc875f93e27cce26c9f3fc5c1cd7e3d91f162bf4187d4788f659264cc419967f4fb6e361ed1522e7d8dc4d8ee5b90e5f96c45d7e4fa7f3307b18ca1264cb5f92a439fd7623c6756450a02951664f93c4f5019aa1c4cd3e47966b119652c4e1ea9) (br 63 (k 8 16 0x236954f43d8a54acd45052a5091a52c343d9424ed358d850c7d3388853b552546d11918a08f6a52864edb08da95aa2953317117b093545ea22c32914a7545438d4501285114a895ba852cd48d88a9c4a14052a27a1f3fa5865a365ba9b3f44488a9b352222791f179e9234c45f1eca5144205394c88d5b883254a15689565cfc988ad409430d11b18c5b5691b18d3246e2285977175f931204a122224e7b48d31569ab3515a6ac5d0e12a1c531205331b0da3e91a234f7110473ed4e4f9264db548da226a9264da3c1f4dd8d9239993f858950ea3692a9393b2db6a9) (br 93 (k 7 14 0x2949f13e87aa445d2ab88a554a6a1425393edb3dc442950e50937390db46cf72509b4648d5995244499c9d3946db61d4952944fc6e2e46e1a9914a589364c84dc9cfb48c17c878fa7e2789929d7f7b2d83ca54a923446a668a1324193e5914a9696241cd43392d3ca545393ea9998b3a1d4b0f254a54b187b544d94e2fc4f4350f4a887a6d524cd1b0de4c92b0f4fb2c22a3dc352a3093e25552b7) (k 8 17 0xd52651345d3f11ecb1666d9ae5b8735f91132cb71965b8468e4651ed1533decb62fc1c8ca3da2a2ccd72dcbf368cb09dec499368f87e5f8df3e2dcb321c9b19618cb32d9132fe2ea9a3eae444d554d1736c23e2ea99b6cb99c9c27db65353d9aa1a9f8db4d53f4376257d7f11abf0fa46a7c36cfe8a45cd726cbdd7c85ab26bdbc23ca721c951ba98e7db68687321ca767e2ebf0954c4b15396e5fcfc9f9266b9371f15713d7e8f858a9cb72fe7f452d8196735fabeb7c5c374436dd9d1f27d350f64fcfe664547b102c8871a8942889b413cda8a8041317e9f93f5709b9f93f4522e9fccccf1b14e3b91e39951256b2236a723c6711e6b9865993e9645d3526b1b5353926aa98e71112a9ca224f9e84d636a586e4d8f639a9c3db0c9f2cd0e10e4fb551113e61a94b35889194b3554e270f))))))))))))
(br 110
(br 139
(k 8 16 0x564935855712a5d127a0a042a69a8d28298ac2abc145d913414bb33d223c90a4592ea50a0ad4cd4088994a0a26230a02a513e42a1e82a044f95649ca55205fc9d675d8ae902bf44c9554a947548b2c336864892e4e84ea328b1cc93a329765856956cb116bf2cd52990bf5499a335323a82a57e66ab49ea0caf97ebb949716046d9651857f314f54a4cca1a93214f60b1b12750d5a4f9366196608d5fa445f92a44a7aa55d856aeca195663b6cb330ccf508670f4791b4ad1b659a145752763a457215ab930ccf32d2e2933309b5dd053d4e9320a1c9c9746d32ad15a53a8453c3c4f8109ec9b14e852b542bb66c4443d7256966294db27caf8a5254dba18774849593936911114852d489e4b6a4e4dc0450c5947d6b4452a6d89b2351982a244fd1f6d89f4c64652aa576d5)
(br 99
(br 136 (k 8 16 0x2424a91abb2bca30923093aa51460f67f2354a911222453a710895292a790a548a04205052950e4699e23685a1e8fa676723e99a1687d649c933b3abb1344ab4cd23e999865d88fca55f414c28da409fd8726693a1e95a98b708f12cc326d5a5996e6925299e7423d4346d5a47d6e7f21e95b3939454a1c9c1fcea334a252cc6ba4cc5dc9d1346d0f90a845070accaba9094d54456a3487bf4b742f0e4855f3f4b749d0b36c99a4f5324f5d05d90e74a646d13236fb6fd331b6ae93749d1346e42532a69b91b4cece6f30cfe2428dcdca1a3e5b54d5d66e87a26a9ce451cda66ca6e2b9) (br 130 (k 6 13 0x9d129b89c48d96e56ae281505210cd194a59ca9a56929196512946912928e04e29891b40a42a90a90ba38a948f8d8bb2e64a103511038d2755a9129a909854fd5d4863646d0f4c672a1) (br 148 (k 8 19 0x44d4d2fc87549f455152cd0908dab750ad42dc8f46d42952b490a627921699a4f01066d05015696a50a428907e996a9284954185ca0eaa16f4313185a8e9ba3efd32d254f82d24a9391493df55a49d374cd1380a0424c8b5a99a4a8fa808f24487e9969f49501409442dcbb0daad5089f55547334952fc4fad48aa4e9fab501409743f51b2b54215b3f549722b4712e6e22a48f28c40a2aad2668faeece46cfd90a34408f223efd5353946c5ba3c484a6ada8d155091a0f4791b5154a88725513568b94c59a75) (k 8 19 0x1d4512729fa637133c15319b8a7aa8902989194951f44d2250cec409f687a0250d6493a1e89a3e98a3243e4aacc2c4692a1c9712e2a938ac2235891c662808ad3120e5890db8fa267ddc676a399ea5488b89c561234915c8215654258531404b92848a16ea91c48924559254a13342a44938a025c9424949548a94a261495524ba244714c50122498a84d21425ca94cd3ad3444cdb244712ba4795aa12e64e99a6249c914cd0b2e632286ad2aab8a8e568ea9c972b78f8fb49d0124eb3ab49d91347d213a8c6b724ecb10193a168cbf50341))))
(br 109 (br 93 (k 8 16 0x1251525bd2d6b0338ff7762d4fbd8c5a9f7bc9d0c88a4b87222828ce4296f6f125a69aa54ca6aa7434c6221eca30a3a254ab712238972d5a083da42a1354b52e4a994c9c54daaa1a4e22b1f5ba4b3f1438f8988a350d22a0c7daa47ca913ca74556e929fb3b1414a686518a1b5541535392429cc45258fccc16a9cd1c5d28e75a68d24842f89eb78872de3e5fcec98d35aa2a5610f6910d2a14860a12a90a84d52e43490ea99495f49e231b0fd1ed595282a4cd285fb2934931284691d56e2968250c6729b1b4693150501224916aa4a1432747e2323) (k 8 18 0x1064faa4a3404af12546d328083f87126539828a52648da689921d3994c6c2c6a3a0d398d8a54a64eb72328d94752ab249d1b94bf55222652ce48da6689a469127294a0aa908d919530157afc9c8245333951d5e49d1b0918da6651e4e51e464fd334fabc4893e57a8daab9045a648141439a023da949f54849d23418ce4fa02a95b92755946cb28491a360ea52ce5550eaa116f0157972c317e29a30a59664415c445a0ac298942999c852ae2cb46c0e5334d29a40ae5224fad4928e647c8fce54649a8e23e9da66a34f8505325c9274713123c594c93a44ce4a11254c899889fa9fa6651a7d5e2e49f538af5492723e4fa8c939f6af559960a79caaaaf284816184c4ce9913248dfa51a7c3f53e92a3665a056acd)) (br 144 (k 8 18 0x11151d234a92326d3ed55d89197e9557966678a0aecab205969111a40a2427cab46daa5f848d194fb551b30d761aa9f7e902b90fd2e4b7578953f57651a842ec4451a95565414149f5090243c9f415415cb348d88dadb3d7e82de3e93a273b176598bb2ce765cc8c4f9665dca5aa44c5daaaa393e47a4659a2687b56b22366aca59627ab6902fd28ccb0d59a17659b548f2dca39225d9131b334cb43cfb82aa412744e028127d331b4af94a4ab5) (br 89 (k 7 14 0x611a479205012649f86b5797621cab14657a6481252a915e5d95240d764e27655c9d3f59e662ee3e2d4a385afc4c9225693a5c88c9fb234cca4c9cfb57840a92fd1546329a94c9d6acf09b5aaba57b0c122a31f651a4eaf10f51ad59e5b97616a8b1f6af2dd8753) (br 84 (br 169 (k 5 9 0x5190ebb2acaf2dd1324682a26cb10282905a491acd) (br 174 (k 5 9 0x52448a62b8a94cd564811464aab24c52d48e92d523e8791f8ca2705) (k 8 20 0x8b27d7e9ed34cd35559237051594148127c4c9464fa957e4a50524c9f2955e2956a46d6e414a55c89f5d95953440ca59628c9516e5cc15596acfc5869aaca0a534a535450c167f991aaaca0a236bf14ab52e4b72ec94a9a52b2cacb567f8f159529014fe9a949492860a5c9054a57656505123496a99b851754f69a669aaac8914660a1a48d264aa8fa8fa86bf2ec94b2c40922b0b567f7b14aaca0a2629dc6d2d6a891ca54d4144a6369d88b46e1646d4d29646bf2ec8d92940a1e52b2c57ab247d6e6592ad59fdc451d0b5f885afe9a66ab248daa12240a669ea9a9dc6d3182852aecaf2dc8f8732ee36bf22a99a4687b2c40a0a46b367f67))) (k 6 10 0x22c6aa4a9c96ebb12a5a97e32cad2848d2059b230cd91a0b0f2865b8a35f88794ecd2dd970b1595d94e5699efb)))))))
(br 106
(br 84
(br 91 (k 8 20 0x59f22dc923d29225127e388b3cfd0d48cb441aa31923212a6b91eaf2ed3f53529919614c676223554c543464af8d81a8b3554c4d72ce4e2475727c3fa9f277d839957272eca28ff1b8fb6c4991e5994a25d3749cfb46eae1d447e3657a0c9f26abb7e89747c4ec6e8a435555f4154b43d48ac46da1a2531f46d279f86bc9c94c6cfb57c9e29c830cc972acfe35c772e4fb4fa8c59a6227cd70b329c716d9622ecd74a9d453e8e20d773b06daa91a51dfb2991894c8e6e4fca39af234c49fced298d894a773f2cd318fc842d73f176db8f8a1aaa9ccfc9cb02a49634d8d9f7051612c69a9089f1fcaf47e4713) (br 102 (br 88 (k 7 13 0x27c9921c328e24c8ea2bcd729e7e41511c28831c46523ca7bb8fd16d0fad97c388d236ceb4d11e5389f95e8fa6ca73a851c6d4f4cd0b47d0629c8f8793e970af47d364794e65857a3e5b485336b9332bc4125d3e23e1f232664f8ce2d9fa29e1e1cc39994250b44f8e42d90546146d727e8fa0c32c3c6a48d4727e2fa3e4fb6c26862813a851b5c4f8cf4743caa89) (k 8 18 0x1c5114843a8e331024ea240c6d0b49e7e49d1b2368329c8f98989205110e21a8752349f4fca3830a7908e2a49029ca629915551d1b90a2298ca54d91855d216bc8d554e4672228310733102458ce5592a47c9c9f23655c3d0b4babc8921e2bca72349520a94a4ca39f8fb47d2d13f511c5123ed2e2534710290d5488ce50f9187b1c551a6ae4434a6986c253471a88d71ec829b4c0a5a891329da2e9ac8d021323ad5591414b8b1238cb66248d3141622ad)) (br 101 (k 7 15 0x9faa6999fc6d94699a2e9f21e5d922568db4144eac521aa8ad24355ce8486ab3f22e9094f0f2aa7fc59512c521bc8d45c8879fc77a193f6710f9f8bb2b64627d0f15c5f5287b146569b4a5b391c25abed9d053892248ca588a42591b63f47e94a0a87b7d14b5d01ea94db8ba1691cb5628295b311765192a90a2624e87abe3a97c512553121e22d3ea55891755c3422aa221e45a9448a2487c8d628f) (br 93 (k 8 16 0x234912ac939ec9f53c93a365f2bd0f119416a2c0ac238905588db51d352893536d052fd344868e25a6a6d8b948471244f620a4b4d4db20a9093a869eca227c711d486ac49144cfc449ae568b12b66a286b14168e13546a8d052c62223e8329db7310be2783d9726721c778f8a3904874cc998788743d5eb315e3c9b64f9311a68dc65374cd2d0913fc9e762c5312627b34e6a13b5d46c43546435626dcc62e3f622a513e278a72ccb9468a5184594a2948e23d8d24c91b21245114a8889237f24e7b2631b13f436d90f51427e1a2693a46c843d94a71444f21dc2799d7f15e87c6d4327d6323) (k 7 20 0x1274ed3312b2320a90c3c4ac7c20a6ddc4e2246ad3f48d46436d4b1e5059f822482badc505ada472d0ad438f289cd43f693b126ba11ad48d8996d850248c970959f8db24d65a692e44dc4919f68fe45222aa7d92ec290f598db256476d0b3b6e757d24644acb5d21e578be4ba46ad3f62243d912966dd55191758cd343c92a8d26a8ba7ea6ab6a225abe9fb3f28e3f6aa87c8c46a1e7eace42b9274b1)))))
(br 105
(k 8 18 0x4aa24a52528f880d2e4e20240a5646991674a91fa590151a0ab90a352e4e9994b2564749048c9f47d0f468da43d01186ba48dfab33345991648d2abb17636b2d322469533d222653b1274d95e53b3c9710f91a5480a1e46afa969fab35cc844a90e2b4ab21ccf2eca5a1e5190eb314b5d90f49d66950815691acd448205213590fb3a869524687a42b35ccd44a951505315d90f47d6667848d2ab710245ab4af1294a90e90aed220e240a62ad28c9b29d9b0d)
(br 102
(br 68 (k 8 15 0x1d52a46ae2a8a7c2669726cbb6d9162b66bcd5715253e27d021ae6dd5c9f2ec5d93efd43e1ab12662561e2ca743085d4d50d1de6223e47b6c8b26a409fa9f08b4d9fb0d58a8c6d93e45a1a4a851b6c869068b27d62a702a3c93542c7f4582171723906a332d020e341544790c4612052a12e51a1f35262b8aa2409fd3ead01ae6ab118489d051f4f8610c4713689727ccb409351b4816d8510c46125a46a052ab9) (br 92 (k 7 12 0x5051121e8da4648d1b1771f13540ae2599f93fa98b126a58c8d1144e929f129446464b897233234c96233c7b2ab2325d0248c6b25d1f4ac84889761e4b1234994f89b0f6a325d02445ad4846b1651f4ac5c55428ce453907472ec9f9f88321c952349332ca726c9f3d8832c4cb27c8d2aa4e55e93a6c46a9e46db) (k 8 16 0x28226ca723d396d8511847116539459211ae879452a255312369b4fabd1703ec64fd2354e4d87b29c836d8831ed16075a0c8c7b4aaec4a88b28d494f9215c5414c61a27e2ebf26238a2ead0752647d51cbb4a6464c6368989733c569768b8b89733c24e89a37473a9134197656a2c4b99e9193c2ecad4598e1a46d3745d1f21e7e84f232e2a4a6b4d15a328ea4ccc48c8c64c4991e5367ea9a6453146465106465127645aa248d0f7e936cf10656a5d3e2649f13e419765f11e23dae418af4f977231573f48b4d8ee478ce17c8f419764fa5db6b104ed045111e4a9e50b4155e6594626d5b48c28d365690a4e91e458a323c8b43e2e3f50f4fb3c519361069b9091620c8f6da2e4fa5d6242c9f5f91a81)))
(br 93 (br 92 (k 7 16 0x12349ca0bec590d68fa9a1ad1f9691a132969fc9b2351f4a967414b22fc91a229531c5c48d3f4ac841e49a20b2d1eaba0fe4dd74ba469fa25479234bf9a93f48e429f0aa4d9274d4b8ac290cb49a404be90a96c851a2348713c654d521525fab32eaa28aa4894524e8fc6451555052369a2347ace848a36fa1e491b68ba4cd1f48e5a14a5d536badb) (br 88 (k 8 16 0x48c97141244de8797e141529355d2da5d1f49d3b8712944ec649e1368da872317535444c71712128cde2fa1e224a58f97e5056d1369145865bf5491c4b72789b2ac48a2cc70d1227e8fd939f68da1e25a8c8cb992474124e44a476d9a848a5ca526e2e0ca96a320c84f232ba26b1a969fa86a5e42950e25b9361c51926e2e45e92322ac8cb9959c8ba47411476d9a8b750c57bf44d52a65c3ca3868144654a84f230659190c4dcc40ca5e429f2529888b1bc1fa974aabcbf939354a5419f93f2fd279d8fd49e6649c4a9ae41adc2b27e670894b8ef439193f254bf8b8a512299c8d318fb6c9a8958c93650ca08ca6717ca32873f09533856a1afe4e21b6d1fa954963e7d93f53c8c9fa9adac9a9fa32dfc7e89f1592d0bd0e4612a80a4a278cb4328e1eb3) (br 76 (k 8 16 0x47cfb46c25e424a85fc9d333ed0f59d1c524a71fa3fa7e420fd3dacd7e2fe962fd211d479458ae9fb210fda09847111a7ec04ae8c3612152b232baa495d8b97d2755d3f6422fca32249094eb386880a92b3484b092317434b21652145d0d6549131886c649b3f527459bca0a32868fd26d6645a9448d7b1c48fa371910b27a6b3ac685516adaae859203492eaa1a4e42c8438892954691746c8d2c298a4248c9e1a57c44c9d3a19c7b17e599124ac9d3b09593ccc90c6dfadb) (br 128 (k 6 10 0x6b9662362e9524aa69fa485254ea442db264884ea462e8ca4aa50958b966ad1229193548e2e90c3c8b9169a96727) (k 8 19 0x274a88954e89527485529444d53a5295b110594448b2154b310833d8be4481fccb2893f2303f8ee5191906b72ac871235b9fa3f9ec889855365226f423f47dc692d5a6f2436ca434fda8a5c22292d74852ea5aa693a7ea252a0e441a242564e4ee3691b6c5b8fe46cfc4b4fe46c5d4a49c9b0b29556a444b50d3f92d8c9fa4351a5b887294b72c68d4452a4d4954e8951ecb35682f9121072325c895b90e9510d3f93a7e96e46a94ad4898427622188aa254c29889d2b495485226910a26a8ba544fa3edb4e85f2242dc5d4452e2de465b54d3f49d4b4f644a552214edb27c6da2e8943430922950954496d115284ac342ac8d4ac5cbf569c42949d254c2294a22b4e22b6221563aa5a3d1f46d92a90a744e91aa5117294694aab52279))))) (br 139 (k 0 0 0x0) (br 87 (k 8 15 0x4fc45c8d314c93a28291a454a244a5589194a53344e02db045a664698c84246464d63689c3448d134d94e26a90c8d134f8adc8d1349c8d294ad86b3c12993d2c1ae46cf4ca86266662da3299e9985890a661eb3216254202a38db2325d2a52b6c44d1b4a94b0d13652a7d2224693a27214340c275214914052e399461f43a9223ec9d134d83aa532344d1edb2366d93689a7d62b719e4b9132464bc853f4f92117c97246a69ad2a49d3329aaec6d1309397c451e4da1e6babe8ae9d5295f4ba2549f4e65a4051b236d88c91adb1fb2128f4b0a33f67280c9d330eaa3aa2234fd80c2c85a0a9a88d5769690c3d66b9) (k 7 17 0x2024fa42b7264b133cbf24eb319659c3c24f0143c83435624f9560ab4ea2444906b15b84fac4956597e5050b12743d1f5993ecf2acb14c880acd4920c4d6369f48572a3058c9ca74dd0b2ad462ccb128d7e65a2c1eccf1628da62a390851adcab2fdb6869729113a121589129d5b94e658b15989aa92b34857297)))))))
(br 102
(br 88
(br 75 (k 8 19 0x4d1ac9b284879ae7127e4faeb49176439264093eb90a987a3e9f93e2e499a4287aae53cd486c652742c8d428b543c8108131e1e37a3ea338c6c20c82b5d0f22ea71528bd3453cc4419ae87c8e368f152153571ae5d88ca78da646392124ec736d062b6a931e1e2e48326d7624e8da4685b6caea6a90aa5ae2a53f111066b847b5c4da0c41aedb620cbb4590f2ed8e2653f2509b1deb62f8e2b894e4788d87e5d2648f089204ba5491e4cd5423ede548a2751b6852d68d91eaa90b714188f1362ba90a4b234ed1b47d1e50973471166d871b890a8333849d1241b6c8b31d1f5d834957352830d28247b1e1e23e831dcb92853efd1762b7355c55d5241a66a22974318aa508c46cc2fd6d719aa258e31e1a11689a3ec726b3343ca31470b26a86bf53ead) (br 103 (k 7 13 0x10e4793e85b1c6321487a3e26287c8d1f4ed27869279a95551c671dc9f9090f07d93a428fa32a32348f63bf443d6727e423b87da464fc851643d271dc8b8b90b63c4487887cd53f4f8ee458ad43d8f25) (br 145 (br 40 (k 5 9 0x50c14c672e5fa9f13ea911b1053e27c83459529909fa2d334f89f5d89f87b2c4d53e4d51725) (k 8 17 0x11190a929aa7d1715a6591b4fc344d93e6b95e810ea4193e29c836b976db1fa3888329d134ca2219c5b22d96a90832ecd76d845c6d6b50cfd908fd2b543868ad4088795f5317657dfd692e53e0e229bf438b2d52890ad45a2e5388335cbb6d90f2d53e20c9f35d5245d0d0ea419ae5db6c45a7c7eaa5120b09f878db33a4e4a463124532147129a8f265114955e26494d1d11494ad4588b2229f5d864a68ce15892299291d5435351e38a2e27c6336ca91164fc6d434c8db45e22525352064a27c4f8b70f2ed9627cbb5689c65a222aa7520cd72edb62ed0f8b8fd264ad32d4386887bf51126489b2d52352d665a4a23c6722c53bf437124b516e3622e9651cad35e6693836dfa5aa7d7610614d334f976fd14f2557845c996595e53a7e1e43)) (br 68 (br 166 (k 6 16 0x36d1731d85023a8cfd4f859c9eb6a52aba62a8d6d714658e23569285196d8ad6bcd424d8e45847a6b1b494cb6d85518c9b4fd244f90f20c9f5189ac3c9f20d964a53f4d5faa9) (k 8 20 0x85a529ac6d5710f1d4bb4d4ad65a6f433f49ac94869520aa90b3a868e31b4299d658e2aba86c6ccb4c886c6d5750d5a28287e1caaac65694ca09a4a0c65fa4152992cfc7e9298d93532e864d64a2864edfa92c855d15a6cdfb351fa9295a81434a99febc65b2253a924d64a19d576368510acb196992b49abf482c967fa110f42d27659358d9fa4d64a1c58da1445a64ad15a4cafecb5ad5713ea395a87a32fd253259fe4c42a624caea56a4a4d5fb851358da867e9359288da1499286ad32c4fa1efd20a94c94a99fddc40a665c58e6d88146e2e45cdbc287ea06ba2b51b4969221442b2c8daaea1ab52523692bf66a3f5130fd9aa631b8689fa9e57a8e87bf5535b2863ed1349d5a50e42ba88797735928aba83274949f43c93a6e4fa3f217e892cd69369)) (br 47 (k 8 20 0x4a427ca78d881aba86852aea1a643a94e47d3e47e1efd26a82a532518ead23e21e9fb2f061974346d1152465e0c9e4d547446ae22292a3c85328cb44486bf68230f1b53cc446d57429574ca8620c7523e9f43dfa41529928bb31d5a55d1b26b110ad2ed974316590a6aaec966289ebc4293232aae8d9359294ea48aba9e99c3cbb6590d56857636aba86852649aa82fd18ead20b259fa27a125250d574293232e4a27d0f7e8c756893a16cb21694a6b2510f9abf45c66b1b22e6d98f1198a279310f49d0b6593536cc788935929fa21693b2d253f67f85292c191743eae3f682444ca538ad10f4fd5c65504a79fddc8b8bb6d98e3f55750cad4967f692be5793e0b7174361e639292868526493a86ad21e63bf5259fa275b1b66395d45d52a4856d55054666a264a0bf43ea86cb2b67f4d) (k 5 7 0x10d24a9915760d064da82fd1064f89f2a4c787976cb))))))
(br 76
(br 134 (k 7 16 0x1612848d96b5855750c9d32e461425ac8ccf3ee772147d154f4b8a2b3911744d960af25cbb52e474357d1547d5a9c85db43234c46864698c3d3d7ed049082ecbf28646fd47e836513f5ed4b2ec98c9dfab094649d96286723f63e1533989a2f29) (br 109 (k 8 19 0x24aaf46c8b25c9d2a4c32e4ab23d1f2625195255a2261840a62af28cc3448ababc8724ca347cab5c91e4148291f614c51155421912a1464b3392aa7ea728289cac2711869a889d48d8abc8c90a6292cfcbdb2629d0d3344c45c6d5e2e49751996505214c47ea848fa269b5a952539569f0a35c956830892852e22d3609594a4a88c9c17e2292c8c88a869ea528ca4a98c2c91a5288a9a98c6d5e45cfb46d4f47c9f2bd4646d4e262795f54d55519234b554956d70f65bd2552e8ea792358c5ad0c5315e2f8894c4fe6769d152be7b0fea7a8e4e9f88ac9e7649e6646498bf498ad4a31439fa63218d931505158f911286afc6e2ebb) (k 8 16 0x14d5f5054a49ea0a1b6524aa8571129859367ea0a81253310fd32e468aa5298a6687a3f4122a2332316a8cd343ca4ce21c50298a528287da87234c51523498c1622a91fa65a4a2a4772368b2868fa829da2687a7c8791769223854b84da3271552a1c153b49cb6976b09474f5438da6693ca47ead687a3f419f8b6acb3f31269cdd3b4a444b42b2a52fd2aa7eb0aaed0c5da1ecb040d55fa4a4fda1d044694217275a0c46465046d1dc9f1a67ea4f114959e98c844f8ea6b956548d75f976504a14c448c9f5f682b895298d356b568bf1d4adab828cb93a8b30f22c9f12ead09b4f92abb658a1137526b3214c455e634d0a1cfe42ada9b058d887ac6b8ae4a72a4c32fc9489d4568282942ad11646d7e53b5c4d87f2349b4f84f4f68adecab4aaee2317)))
(br 92 (br 70 (k 6 9 0x7529b0f3dc6cb88a238aa25084a953470ce9f2ee520f6a11c69afd1472ed0f3d90f27d2e27e4711) (br 130 (k 6 13 0xad09f9a93746d2d8b8593ed8e45d136d93913ead4967e7b282908a3690889ed52429434d15a429715a53f484859493a971526d8a936d1740a8290a2440a22909118b90acf) (k 8 20 0x129484678b6d853d4b4a15467e24b3f48db68b8fd908854e4fd1568b8ada731b214fda88a3554847ea8490cb66a4d5611516066a8ba5d8522ecf48f12045b6a4ab515b2d554a19fa108a232e5b35b892325c89242fd3127ecd6fa4d427e6afd49471097254ab2d4b248c8e35b2c9f8a19aa8eca812c34d0974fd02a693508e35a05964e47123ea894344e2e8127e2eca55b410c72e9021ad432851f4f8be9424fa833554c5da1f1736eb62543d92e9ea857da68813ed434845dc5c5db6e461f68f942c7081a3a1e4fc8487c5d9f11))) (br 80 (br 136 (k 7 19 0xdb1b4cd1343c12e8b25236a4698a055a5389f5f89f5dc5c13ebb30cf64ba46950ad234c33d8a24b8a6cd6625470a1867b146f691aa42b5525397e6192a12ebfa1ead29cbf8bd9c2ecd72b62e829172ed7430cda91d4c1ec9f5d95255986db1465684faa4bb2b5854b8a2b487dab4af679914de62c7176c9b0a35d0f6796591c845697613ebb2b62f15) (k 8 18 0x9ace44e84a26b3944afa48d17aca2aad22e9d9ae4ac6c4d5129eacafd17e619065d857b5c832ed46484a3338a74790a434919515b46948e273526a2d2271b15244d554de6b4d0811dadb43568ab2ec54a1b5b5fd9110dada9b6d24263cdca70d236a55fa4d51731c8f93536e2691a6e2270d36cf64291f390f64292a47d0c36e264ac6c8a2050d10d5695e5da0c90a2f3710d31cdb9ca371329cba45d35484a6aca4dd0b48cf6fd1748528ca4988db2a438ab48fa19334c5193ed0f9c8a714e3894656cfc63a2f5b2329a8c2b29134d8dc14117a69b5312251528c35d7e7b22e6da42858d8349028924e8fa425367e484f73d26b6524e5da464f8c354a4227cbb63ca5fa8d)) (br 64 (k 8 18 0x4946da3451a548f2529888dcd6e23f6faac9551497150d5949531968879f67ec3486d0e8259c85a3e899fcd3829414a898a36a333e2ead0d320d3e8bb2c38a8247892b3c9f564beaaa4188e7e8c72956b1c4993935db6468db4860ab515a4b88b4e91a4d8ad2355ec30b58d9232d5556588950c9fc6d5a48c44ac2b56e5559c85ad848927ea9a1a9ecc5fa14b8daaead2ae3dbf49fa4646d13c0a62a19215c5fac4d544fea339144989fa7915a2b646c48e290cb66a08994bf51a272a8d6d312733f0fa7d88fa7e7e23f3f32f0243a62ad828fb15a4c4cba50d74b95a2f8f62933132a2b7d292b08528d0fb47d299892f0588aa485) (br 84 (k 8 17 0x48d4d454515552db08adc89849fc842fa32bf4a32b4c232d3928828bf494ae2c4b2ca32b4464a32b52db89c66a3f52928e427509aab4ea3881ea5d855352345457898ab4f2750f68aa621c88a15beb721f698986ad1f471c88569e4521c4a4e44638499c43f14c9f579d4ca2468ae9498a2a3d9979128c44186ad194c2208f23e888d4461388cb2b52926e96a7e989c4611964c4935695657c44ea908a692998c45211c94d12e4e9c4545394deb694861a6c45213482fe735153461485111264fb2ca3050c223d6198a421156393e5597e8f8893126231184890e490995990c741a1e7b23dfa11f314851124288afcab2d5468d) (k 7 13 0x1ea82ad144b5484388a71c5fa26afd9084a8a34f99e6190471569d450576578cf24d6a1419aa2ea4ae22c862988ea9f56c142bca727d1e4d471485170e290a54988e290b1ca72d5460a294cc49ac84a72d5fa8d)))))))
(br 88
(br 90 (br 103 (k 6 14 0x1128b488b5c8d3b80bf4404fb7ea1e7712347c9754d0f7ea169f5254d2b653a1f0d11e50b1d17127494fd40890c9cfd45a1acb) (k 8 17 0x1172321a9711f48d6e1f6361f64a7ea244855f3892aa10de5791e8988b234a91231ad2a4dadc99494fd5d8a912afd4961e0af91a4a87c851780b0c89a020a727e46fd08b9193e5da647ecc44f977252943b93eb76dafc1cd4b91a1614917db64a9534d55e4e2467d9dd7629cc30479ccaf5f9872321b3109b23caf5ba24bb25e361028951891a624bb6d2192b5c44b0290a4e4b858e9a92c7cfb089254734957680c9d135b89749cbb8d8971cc8b14a4ba7c672ce90c04a0c3dfac71364786f26c8f112529cc49e6c86e344ddfd638da662464094a8f13c549fabf1bd6345844c9d6f2a58e0931bc818ba0a85cc45491622d8e86a947ea2493917238788ba1645d0542e1f3107d3f61e8913649a6649cfd2a51645e1f23338a93f452c9c2f90d37a6cb70a53ba8d7613b2664694c8485a5289b1c4ec5e02cb)) (k 7 18 0x4e848a544ba349d2956e2744ea0d012370f19dfa224cf21ca50468c6893590e30887388f229e6b298b63ed1f41a5d5a16e27d264aa9448a4e39a2596c722e256425f8a51224394a474f821c8d1f68f9c52e41ab44d52e52bf4cb6396613e52c6db6bb14a419121e4872449aa22892047e8ba568f224a9444966752758e2b485087638ee4f9b6a565a8c112b7444a3638c75f92e31d9eaf))
(br 86
(br 92 (k 7 13 0x1765a99657a544088d27e87a051141586a910554a7c226af2d5174fb3ca182ca35528fb4c8d94a8886185a1e10f0f96a3e12da0a6a88a94c190e52a0546282a54a48dba84099e4b94a294475512e52896a949733cd7670da52964234a5a6ad31f8982a6529aa228d2046d1014391aa55f9494950f45c9ccfd6953426c9127672cf1292e91a970c6dc4e240a8288a960ac7) (k 8 17 0xc38997e518f2a112667a44598b325223d6eacaa49f4357e8986d2a4f21128a9c5014aa644c9749ca4a8aa2e54849cfb44d1fcac345f946679973f2265fb1c4e61a548cf9f98e45089b2cfd8693e5998f7d0cf63a965d0a344d5293a2b17948868bb3912347d0f86d2d2724f170b34367315a0a042550d296814c41fca75f94689aa499117434cf5f8ba3ca2691406520c34aa62892a431ccf5fa2691a6a3433cc31124ea4a99a774959942152c333e7e0e42a549469024e99e912528fa364ea858e19e892762f05))
(br 84
(br 90 (k 8 19 0x4346d0da6913c61902bf1429886213eb0cb43d4347d3f5021fa811c92d102fd288b448c911b6bac85311ae6da05fa4fcb34c44d9e91b36914658a32fcdb079b0cc440d65fa32cfd5b53d8ddf4263294561a4a5fa9e8accf46d228acbf6fa1397eca6e2990fd0797ea04c6a727e9f48d9014f672c69b4369465365086a2ed734c7eb1e528d1464cce2d89221b6a2989714c410adb34c9a899fa914c8db254265b65fcc429cb96d9a663a269146d344c5019e91a405497e8db1b6639a6912a248c4c5f9a6a3a686192d4545cc6d1f45db6a5d3469a02a3b893d595156048922abea1a1e91b51206b2a50a58d96e4ca72485a614b1b0a58dadd7e2ec8d176b7265865342b9c539638968fa63a430f2ed9705) (k 8 20 0xea9d14a408489434d06d51c91c3d865f92e12a61d34fb294b3639a71146a5a18f11223614e84454a9d4b6727b03c97e6d9a68d2552d275393d99c4694a204a521f1161848a3481295114e57e14a59a3f1169a143fa3e9f91348480a558e0cf1b0a6a3481368f64492a4e94ac76d857a3f134849569840a4652c6c52c9d7eb714d29a82cb4a6a224454a6d2558e14a82c3c90c7da65fa8c444a12dc87a02c34685358f1118f0152863a948540bf462539808a22e22273536f13015445353da8944a18b27152852d54592aad2d0e2218930e5a9e9d65225a1a9faa51fb1108996ca49194a854094d444814860acb))
(br 82
(br 90 (k 8 15 0x11b32cfd5f93b33e7a534cf898912860ac7099678f24960a404b9518a39f9765f9016198eb31125092342c2889d3f53282afcc74888d98ebf494b928d3e2dc98bf491a7250a7a98c6d2d4552514da48892e6e228e832724a22c7d76db0a494e912629e91ec721ec38d99e27b012eca6a5a9165c5c09a256b5222a2256b515509329e84e4bf5ba8651c7e8214148a62bf204a30fb1772346c996d94689b888911b3f5b63c9464caec9f286b30d) (k 8 16 0x23627532db13e4ab2c0da4edc4e2a89021e48d062409b49d11a4e9c6222ea9ed0d6709d388726b09f4dd54274611cd2640976476584a912750ba9e83da548d4b53d0a296c4cda1ed3a9f4056ec713e4a8a0a229c9b5751394047536d34368f38d5f43c83a984da40d7424cb430a0288a758e282bb205016da8c2a280d34a8a733b5c49eacf3524f11638c727ccf59bf44094248d1f12d51c3c4ca4e8faed6629a969fb3951c7e99624d2d51c3d8ed3))
(br 90 (br 130 (k 7 16 0x2e4a16daecbf34c2ed125c893489029f9434dd3b4ccfb908bb6d98f2524a949b68998f39046b6d761393db6d174849fda46d56d7e1b6a11ae87afb21619a625c8f284bb63c6c50a624c414e92b6c77256369b91b58d3f3f6b890c6ca35f8d72eca1619a625d3f4c490a62a12058eb715b4c5b6484c787976cb) (br 70 (k 7 13 0x92a2a9eb6d17434679a72121689a2f0105d922b32026197652cbb4cda721262449230d13ec77e90d484c75b85d93e8a922c734cd78d8999f685accc792ca44f872868cf9ea528ab024f6623f48f11328e1a35cbb6d98e71099105b651cc5121fa715c917434c71fac68abbcaa246c998ab6c6d9674b44d234d) (br 64 (k 8 15 0x17e659669d34c909b6fd22b0d1724a97e4f4bf0fd9ca2b675c55363828d9e619a6fd1b47d31d66545a135b71098a459661bf47d0b92867e4b96698cf45ccb5b60d78fa6e998cf36cc7938cf3ed3736cc391bf448dfa5baaa3ea5a9ed0c3f52d5564689b2cb694b9ec6e428b8d335c26672a19fa2d1fa455f444d1748b2e1b290c325cc7247214353f5b89199e9d4b50d18e86c3d0165865b6cb331d2d0b728c5d4b5b65998f6d22687c367251d554e49f404123216798f2727e93a6e98a5a91c2c918c793c3dfb41) (br 76 (br 166 (k 8 19 0x2256e65a729e9fa36b6cb323e87a7289a2a9ea530d45c2110d5b9fa658c44e452cbb25c9a129128a9fb716d93958d1343c9da8693a2b71868cb8b9c4062a48dadb45cb3a0882169717ee04434e22828ad258522a952e85b6106d225b659a2e09489168957e889454cf86a8432db61fadb2fe928b9292fccb86a7b310cb2824e6e3ad5d5b620819bd6b2db6593589892e25d310c6528ab6cba262b8a2adba58db898db635297ea1a91) (k 8 16 0x59405151b446d2149e1a7e8da2429d2850d1b45bad22a4e89d90a025084e6da8aa7444a2b0d1973d24286bf683950cb3f53d4c5156d8cb46e2e5d21a2550d16d4ea7b21ca88aa43411968dc5cbb8909d90a02508cb24636e4efda0df49ca824542d2837d4e9016858d7e90d36dc4908224916d9668ba7aa4d05214e890d05fa1b73936d949092a08f224b91dd9e699865f5672125461cfc2149f4e57e2632746d7661b6dfa142a0a62db4851720298e34da24e61a468fbf56112744ce2a0923391865fd0c22d225db2e1b29)) (k 6 12 0x1fad72ed3905c6dabea62db0cfb0afaa0c85fa156cb86867bf65a9121a79044d8e5f9b66d255211870d5b853c850d0ba957e8bf33d46a1))))) (br 105 (k 6 12 0x712343db3c499465099e4bb1c445252654d368b79ea5a1e882a64b746acc24a97535232cd6e24c815199648491a1f3526a909754d7e85bacd329508fca49ec444f5028891146cd50526a82d756685) (k 8 17 0x32c99090a64fd4a893a5290a662f96612746ace3e50c9d2668d91c448fa4f2505393e7ba69354a67e0ba9929cbe285354a51191c6db613e752141ae223aa549965aec4a85d1433d2552d0e29d2cdb67e97ea3046c9e2217e3610592a227eacc9f67891c6d115fabc4d4ba4d5717e89ca4a6d1972d24b350da2c92a0daa19ad3449cbba68a39c997413a836a7a4493d2852b4d2cc4f4f6cf888611c43d8615b5294b99e5d1112cd2a50cf52d8280e2909ec978d94665c148299e5d196a1d04fd0f665a0a5b8673f59e59c453a0892cd1339848d3535938932452eb71294f8ce5da1e2869afd0dac0a4e5d8f61c47b2dd2e59c451ac7))))))))))))
  · exact (br 144
(br 92
(br 83 (k 5 8 0xd528cb721e5d63625d368112e25d0255976a11dc4996e46d3b26cab4091c5ba5e8ca2287946b3) (br 90 (k 6 16 0xcd49cf6519760f6a332c6f4095e254be36cfc659765794232d032309920526275c243cfd55b0487a267e95e82b3c11b594761e828af7f91d3fd1f7e98221e9951acc8d9368995ec70e2a9) (br 146 (k 7 14 0x444e11148d2568d9fa89a82829fe5a5572a695c3cff3f50146d05bc860c3d27a184cc15133f4ff8fa5426a97d0e7e3f4c767af48ca9e4ed272ae9ca9f337fa5e2ed398fa562ed7b2acbda7eaba9e63cae1eb3) (br 76 (k 8 16 0xca268aabea3250bf4629fa60c743fd828ea1e308fe2c9748e9d4a08ce1cc613a9b4445133a9410a887d05595952944d1b0eaaea7b113f4521545d1b48350a0acd27ea1a02508fd3da3e49d4b1cc7f32c872ecb7608979830f44cfd67889a026b20270bf45dc7d1282a542763a4893d1240a942519b4a1ad6aca34aca76228c91923a48bfdfa2673f272ff80a0a4ad270de43aecab87acc2ceb216650a0a612746d808af28c1861e80a0ab333cce10e5bc8c7b33c80acd2233d06bd) (k 8 17 0x51c3cff44c89a3282adc919464ba7ecb082a5d6e5d92f2ecfd57887b04971ed4643d275985dc3c9cbfd1311d4098f11a08cb1ecbb1969792f88d074612eb743ca321e5dabc87acc2ee1e7fa261468131e2341ca87e9832b62c7b4eccb21e7fa2688d070e4050f44d8f49c87a0a8988131e2341bc9234bd2b15e4d9770f19f13b588896eb316e88c8d690b36ab3cc120289a1ec7a4f4fae9bd1b14f4ddfe958cf32e264be362be46274255aa4e9faaf32c59a7ea33789ea9e9bbfd2b1aa65c4d1b48c236955793a659466f14828cee59bfd3f4bc7eb3c5d9962cd466f1b8c14fd2f33d231465d9bc8a23efd0d58ea3e979faff4151333cc333)))))
(br 96
(br 136
(k 8 18 0x991467d2746f2dc89a1ea9a9c2248f5183aa3cc55591320d4253a2c448d53354e5d8cd4747d5096e45044a8c972aca1458de21e8153a4a4f1323793a5b88f32cab0fa679fa62a2497264328a29d2ec89906a1459643e91b43d4e5b84798aab284a74598c314895583d264cd5191320d4253853d246926479409b48f8449f4995593a5b94e3c823c291e51250aaccb2ec7fa3e87a8ca7459dc13a992acc53549a25e87d24763e83ea74be13251a753d9294253acc3a9024bcff43d1f45851644790a5323fd1f4be6625e11c6d132ed0f53aa44e9665ba4a62952c7)
(br 128
(k 8 20 0x1fe7d4fcfd2752b43c7e90e8b2bac69fa9514b494a5cfd4743caca8f337fa56133475a549143a3a4a892a458d4ba3d94a3953719386396e67d1e2631ab0bfd2b44e761fab09496643e84379be965dc86f10f421fb655872a99179585b9464a94e5322cca9d08e422d32509444e8d72ec8b4cd644a8328a2b08fb795653254dc646bd0a1beada459fa5e5692724c6469da8e92d65890a10cb794ca6692df57a690a9b8aca9d9332a6467513f39896a799e48e4e87a2648d3f49cb39d8b7132268ba5e9334ed3ab317a4ea85fed54b45e821c4979666e2ac93d12a928debd1c88a0955ec648cd6479289391128caf4ba545612c2a1de47917b39564d23fd1343d276acd44c8a712c87458995257a59833ec2cca64795244fd3343939615ae262c2691e4b0a654932dff1d)
(br 126
(k 7 16 0x2f23aa925eb5c91a669baecc495528f614c5434dd2fac9372cca7acb23b4a931d2465d9235e8bb6ac644ee328ecac8331cac88126735354aca65fe4ccd58cc7c9f891b3a56278a12d4c628ca13682052ea599b3f23d1f3b9762dc8728cbb5e98f1b)
(br 138 (k 7 13 0x554e95d3e85da1f19554a16692519a3e96739a0a642d47d2a5326905597653b36729ea4a7521e43eb235d2b43e5e24b1f4ad2744e761766bd852f4e64621e91ab33949682bd1062479d6b58d5b53d9c8b52575d17b8d054d5451464b54edb65e2f58d5756d4f64ae10695ab12a094226287cbca7ac689a6287d86b2586924c54948c31e9e3f99e6bdff1343e731d) (br 127 (k 7 13 0x1593849ad7455a77412b26aa82bca646bc94564d5266c21c5379c8a9cee5e1664ab0f3b4ce4b1f0a0a6a8932ca12a4bd9c8d52f52348833aac97a3c4c98a9e2ec93a989933527b192389c3c349325069226b61bf89965961266ea265275265e2929d2929b9d4a4d96731d) (br 140 (k 5 10 0x135147bf863dfeae5192393a3c4f17c9ba4ecf1329294e28eb2a9d259a8b6c9cbb336830f) (br 141 (k 5 7 0xa3afeaba3c709aa556b29ac7c21e6a8e9325aa4b0f) (br 142 (k 5 9 0x584d529f392d78f063ce549a793ccf1fc67cdca18b5d0d139c94329d770f) (br 135 (k 7 12 0xa3a5e91a6abd1338d2b297a6b6d4f4a39474bd3555a4628cab6596353e5727286918bd156508fe821bca7a3aec274cf28cab5e8ab40b342f5279aab291844ed7352d7474bd165652f4c85d92665cd54ea9) (br 143 (k 4 7 0x337475645591692cd417b592dd359ca8f3b) (k 7 20 0x4ae8f5728eb4c95615ad5948d352f2c1a7aa3947ac9394ad479d92b91939267614966b4f123a7a6a5e87c354bd47ab29d9399aa462f12b47923bf11e5e89cd3d259aab29192b9debc23e8e244835ea769ae7c4eef6958fc9c8bd3568eb596eac88151cb79da464e4834966b7f16eb5939554c5a78a7ce5379aab227295d3cc54de765f14628d325a94e92b3c4e6ce56425c8eae7f)))))))))))
(br 112 (k 8 18 0x1323d92b153fd5750d0d13253c44a32228daec4f91a22a4b9f49d4cd564ab2c9ca221f49d4c92a53adc5d5393e92ac70cf2cd2711e4d9669922a89a0ab79c8ae9331541498a570f9786ba73154152b22a678f698c3c8ac4e4a11e51c3cb7a18b6c153148d138d89ccec2ed6635c9f2ee2aff4ac95977231329cc75492465dc6dfab513991a3e0a93e91627cdecb4951b22aa38782562a59a8d2524ab721eaea3292b2dfe2733b125555378a93747e6247d669fbfd2b26f2350d1d46dfa14665a2ca79f54146e1a2aaacce52548d7746e26bd1525381a4a986a32a3a0a7fa544e9524cd24a720a95a4e8ca232559899434a92ac9565a2614e9d12a912a5315b89d2349f43ca329cab2449944d9e1f49b2822a516998fb2320d3121a7eacd7ad5) (br 128 (br 106 (k 7 20 0xb332c5193a4daf48d1fa951394a57a1a5394ea44489e42664ba8e93a76ff12e99a5693cfc9f43d6627693a5687acd9e166ff43d464ac95a976b0b6cf24e9b5794e27e9892eff4ad0f09b8c8fe5392b235d89f6153125ca329d9632cbb558a72ae269924627d0f5999e53956296b326cab5796ea1) (br 84 (k 6 12 0x1b48d41443a0a50d6131d294d4919fe8793c26e4713415964d47b27315518892ee63ac2b52656ebd) (k 8 16 0xb333d152ba2ea2a9d6b44edf44ea776d1968d2ee4d95efd14b2edfa5b99619ea7cf6732908131d296584a966995a5fb1d19632e1e99a5705082b12678e6728c8b59489ac9c9abfc4f93acb1ec5aadc94bf51207b92ad4912dcfd28929144baa72929fa89308659fa8b196a19fb330da7e923251f4d21a53946529286ab89d2ac9b65a4a7ea24e210f59a2667a2b3916ab73f491b2d022dd3932d294ed1d0af10e9b23cb323294a55fa29ebb4542d51f276581ad6aaaa336521d299cc8cab9297e9969c91d93cac41444ca6724c54f51d3f49d57585964c5154fe4aff12351e724159654d2b92c3c2ca94c8d159c94b49c9dc546d1ec8965c4d32bd08ead4a75b82d449115ac955894c946bd1335e8eb294d6720954f89e47a7e5a529a7af5faa1))) (br 136 (k 7 12 0x8a89f1ed0f48d32bb20426d324194622a67a648d40a1aaf1365796d598bb2ac8b5088b24e4d9facf45448d154faec41692b34cb142651557848d9a4ea7b331f428aaa32a0a9962aa4b72463c902679662ccb729d52d5) (br 84 (k 8 18 0x4e48d8693289a2a8dca49fa6259a724cc145b84d946b522d332667e0b55ba26ee27e4ca668f8998cbfd1b07197a8e7fa6b0f16aa7c3662898bb9369ac3c27d961d56f131614a56a45c353391843d397fa524e646cb0ff9cac294a8c9cadcbf9fe918835b9329b9972f8aaf4116aea66cb1964e5434fa644be2aa346d7a4544d9564f946bd2349c9328dca44cc156a2b294a0aa1a644cc6d5ecd12f43d054ca6aa19332d482a1e98a46998d84593299af52911699cd42661e8d92f0565b1486a0a9587b87a262cd2f4c5374f51f4ad2349d1b0da59c3d134c87fa3686c8d31292b3ae83888345c3d051070d44e9e0cd91c350f44d4e4152344e66d5) (br 80 (k 8 18 0x8e9fb71112accec86a2a89ca451b3c12b2f1b62a2561e46e26990f62dcfd8a8a3678b5a7699a8c7fa6486adc9fa7699a56fd46d061ff3322c99246368f667b627113228339264e2511327dc88cf16a45932679c6da1fa879465bacc1ec51505fb15132cf4a898a7efd0f6518ff4bd6347d2b7ec566e2729933cac8faaba8d1b89af41154ca673950cfda0913949434bc4c96a99c6c8f21e86a26cf0fd46d0687922a35e94e55844cd74c8fa9aa050d27d5e2328fa6afd21b1b5db344ca864e48347dfa8d8fd0992f4617ebfd1b9b9592f51b89b144a6464b933678219372328d3122686b3d7a26caf62956539135055d29d6e464ff3f49d29d66d5) (k 7 14 0x59a7459956fd33ccb13a166678e5a1634659069d224e63fd139384e912aea4aff43c3d96698bf57632d2521f2f8aaf421e9b5d92a1f4951fe4171e224911051645682bd4f9593fd46539564554135423689255766baf44d87d4aa7d5ecd13e1fa8b5589f20a8b5d966c5))))))))
(br 134
(br 90 (br 126 (k 0 0 0x0) (k 8 20 0x16ead554d72ecbcb2b2d17a44a9a59ce43897a40a631527685a468ea9a5353b42ee24893b4bd1da58659463c99b2798a8a4c51d5367e4c6b24b54f25ab72ea33e5a49e7f2f24698b2d4d948b7129beb2aada08389229891467a622d196a504f979614c4cb5199a89c9e722f54d4ac3ca263592acb17a67a8ca68cf57e8298ab61e4c4b8ab256a532f14a47cae23ea32dcadaf98aa4ce45bc93a0d362a185694e49eb1a62a73612c281272534c54e6c2c8a4411a9ececbd3c8bd4fc9f51851af59b318db24a1)) (br 136 (k 6 12 0x4ad354a45d93a5699a62c8cff47c1f5c2515922acbb2bd9a334df271763e94212f53aa592bc854b26d64e98e192a72ecaf1bd9a7098b1b) (br 112 (br 83 (k 5 11 0x6499f134ad0b056946a9649566795e5dc3d1525a91a5697a1efd) (k 8 19 0xa2cbd4d3550f112348f294a92fd25e4e9931510f12f50e9f2d063cf6c2a6a9f15549134492d648aec54fdbcae24f51d2b2153612265a8ed76d24b51514d549aa5694264d76628c9f44b51597841adb594a5497e92d6a8b32acc7214cb1925dab4d53f6ba5155122a31c85aecbccb25ad5176bfa92aebf79a29a7ed65314646a8bb7ed3f7e25ea95149d4b465c54448b294bf7622baa92149d18e6a9972d10a65c54525665d99e63abafdd18aeaa4979972d45434a52fdca92732d2f2149d5145dabaa4bf47e99715c3856b2c2a6bb2f10a65c545d95aaebf47e952d5bc90f44c31e5b2f53496b5444e5e91a9a85c543c8b234a92fdb5a2c4ea8a19697aa294ab47d244d52945b99634a765a11234a7a3cc8c449aa4e92234cb497b22a5a7b2b4a5fa2ccab2bcb726250a52fd17a41b2e2b41)) (br 100 (k 8 19 0x28e628caa42832f4c55a5187b4c4bb2a5aacd0cb354bb1c682289411250294a324f6622ec5da9c5da2c7d488628fa4092f56d05294645997691308ad14653b542068245a532f668a4a9c712442f3614bd4ecaca47d4c5532d07156a62505954a5225849129d5d4c55228b4158531146914b445a9e9a94ea914ecd87ce44594f285312a57951aba03c94b395ea8e8253863a1f414c450a62bc887cbcb3cb49da971fa094f395692f284978f64792741a691f42ca75b9315745698a3c97a4ad05971529a53662476728c9395a4a1273711136acbb9cd848a9221e539336c2b892f30d244e4d52deb64be9331a78cd2273915a6596f79464fb2712266ab24a8a92de3229a9125aa299a48dc454a2a9699b3119a5288198d84336635913554ce428d525bc654f1b) (k 5 11 0x4e51529c17a5998a43d2b42d2354dad16354c5a088da4687aa4cd29491538df19)))))
(br 99
(br 90
(br 128 (k 6 12 0x52e5296a56fd304cb2a72517b3909ec94c16497a7085c97b2532e0b0f24a609969c83cc954332e3ac193d2f4e187a2a32d15a5c9c6796e6598313) (k 8 20 0x505314a4e12a4258a952e7657c6d390c92e64a70a5298a722e52947454b267b270bd92a3a32d1b4ac70ebc38a4a659828f292a0a7296dfe5e4bece304a12a4b99e8a0a3ac92f45652f92b852b0f052b2481226821753d9c8c94f662949424dd251392bc9d479424dcbc64cf42c9024bd4dac8c9a0ac2b491d948d295709531502f94a3ea3c8511e732dc7722c9b649424bd3946cb70cf47d249b70972071a48ad408c68f1dc7f292b76085bb8447916c12e4384af8a99f29b39494e40b28f52b0423d4a9128479224a92e6bb1313b4dd2b4be8223ab1a8e9591587a541e61e9b2cdc20e24ab8542448a5c7457966e1126c14a572fd09c8f254a3d3314a26c4da4cf647c6cb77088d996934ccaf2cd7305))
(br 146
(br 92 (k 8 17 0x33d3f19e7705c37e5d4f12ea9911274fd67911529829f93f0af4bd3f17ebc37e5c37a7e5f3589d3f4c1236306fecb9123b8be6f087378e6448ee2f8dc60914358ee2f94c4644d2f41482dfc1722651aea828df9717c6b792aea786e4bd574fc9f8def217a369af3a26ca51fa932448a294a647111324a52361e52d3d4be4eb32222bd39182872733d136a795e9ea8d7516b4aefed7cbe1e9d94b4ee374311b87a1689a0a88a5b1f) (k 8 15 0x911663292a4684aab49f0e243a8ca50e63eadd0a12f175135697b153082ce5f0f445134889ea9689ce4f2c912a2451d1b47d518a28887d5e848af49c9d47d4e90b43c98ab2244856493d44d15166721171328d2f8ca3c21cde229c423264a1ca3479f4bca864753f3f50f456823f51550d0f8ca554a0fe45d2c8aab280a548894faca8c448f28e90f64dd52f3168fc4d5a087292752252a4894656b2566c10914492a454fd5b9153f5664e545098c3d014ed3747eb297bf43689294a728cc557a24448adc44d1942d22a2a2abd64843d134a912a31fa8aa3287a868f9594e51925ac9478c91e5393e9494649ece596a512a48acd82e1))
(br 69
(k 8 19 0x65a7232e2a43dfb0107f508899ac950fa329422e8964652a2552256d3443c911fd2a65a1c1a6724a8f223c95a48ad1948f889d54a1fca14989510f4aa94a16787d21c41a7487a44892543593512cd246473245012e92f1fd0ea112a259224e479254eaa509244cfd3cab57ac1093d05298a8428f2ad9caae23aa3c3d01167a0aa695c5428c9544e4e87a2b0b08f89dac28e1e8fa3280887dac4b18d4f17d1f89d3485a27576085691f0f2571947c4d549b5a571397887a5e89ab42fa02b388b24369134a87d22a7ea5444cb2649228f528cb4b88f21ca54e88ca568fa272f21e18e26cb11e3c8fa449224a94ac125697a528fbf57a49d2b53d334bc88c7d66e10a5284b388a9e10e878a125922a69113aa94ad2cd82c5)
(br 62
(br 98 (k 5 12 0x24c7b1fc812328723d4a232a54e887a94754655259b048d) (br 100 (k 5 10 0x50b051b2b408f9ccce6a8e92d476828cc4c4a92d43d39a0c2c42d82a196f01) (br 112 (br 153 (k 4 8 0x44d1b51aa446d13518875494a4bb04b3) (k 8 20 0x891522cab244cb53147496c648ec5501414fd13158539549fb0f12f96a2a8ea02829fa28ea987d3c8e896c2d1d4651524e8ac05053f50faee8c89a3e1e45e9648923698a02828a551e168aaa6bb95113227393f50faee1c7e91d4150b4fd3910542d3145552455828ec6cfd0a6ac335454814e5527ec3ebb791fa97a0282a2a8e9394562629a9caa61e4d50fa7dac25444a743aa9582599420c22ac54913057b41)) (k 7 16 0x93a3f3526aaea4f1d46c6752da0a9a8ec5489aba9ec2e7244cfd3c85b903133f515534bd4485995b410d2248f31d2568788a966723ca948d8a323e1ebdac8892569ac3cfd2830b9890b2f51d80b0408299c4e6a988a587a2a2268aaf50580aa428cb340879101135465bb057a13395a3a87b049f2254a829710895ea04694155319))))
(br 153
(br 55 (k 6 9 0x3052f445050f6ad96b23d43958872be3628c8f65c3cada569dc9c28ccb5c98b445015688ab2d7a324cb4798b13) (br 34 (k 8 15 0x1114648da23511e48517a568bd549294653144505404e142ce464851b25015e98b150a12049528c67a963a268da0da871eca92969a445314055a255012257ac125e3d8af29a4bc4d054563646eb6a592f49d0f06c7b5ad96226cb56c7b52d2747c46505aeb6e4ba2b1bc789789789a0a8ac6d5b13ecb1974bc292f1ec96982dba731b56ccb1974b9a8456228d8bd9cecc8d8979b10561d1587abe67dae56214c14051525d1f5be7e53) (br 27 (k 6 14 0xcb52c0a960a1c9f2b42b32e1e454c18ddac46c961de6c87a5e93a3e7b18c44d1f51a5ea19158d8c93862221d9611b879961f99e871dc7b20c67a02a32cd8261) (br 20 (k 7 14 0x56a22808ad48ce423a9ece57262a141eab69792a8caa482942548b9314a98ca0256a74146ad2cd9225e4aa8ccb2b4af5e98b1505f32ca333d0e3b8c63d85f418fe44d014b966c109f21d9635a560be60c6ccb2cd4b2591b56c0652c362af1b52d5b15e4b9466bcd8cb56c2b4bc4395e5992e6b52c5c97a64a62709831bb585697a60c6c6b318a52449527cb325d2747cf653) (br 13 (k 7 15 0x52c44e36a5ab79b0cc4be2643e56ada96658872f49f226c98ddac20caf21d5f5dd9b8da966310eb1a9e65a4e8f9ec80a222b51117a56901444ad36d4488dd5522b511ae9113c90a21e8990ae1405114e85299eb914a59b842a626c9202bd9c88da22c915a65af4c58a88f25c8512ce10be46d3187a1ccf10e1ad1e3d92ea510f43af58261) (k 8 19 0x47aafb323e9fa8eaf89bddd5f61f671b11bd9e2c5292e3153ecb52d5b196979778dab60323e95e6c2583b90f0f2bcd6ad8a557d3f27c8725d96a592f57c974fcaf13e4b0ae376b09f25c5f2bc878d86b4bd1f0ee966319613e8717e3697a4e8f9ec275722e4b3709015e9924a5194043169a4ea7a569931122280a337526288d75522263da5693a3e8da5270cd5311729a9c31d464245415ca322a5c3051522cd9270c45019c8b31114bd5a59b2450592989c2808a965af4c58a827b35959970f22b1f22b1b464438be65a6f1102f9accb438ee418fe4b86b4eccb47c4c1accb438f65ec058261))))))
(br 141 (k 0 0 0x0) (br 160 (br 41 (k 6 12 0x4acc2c10c185a8695c9c88a8680d2d3f24f4519695a166092b93ce432d13a5ad63d8b7c9d3f8592f44eb71515a52a2a7098a217274751560cb46593f55d4785a6e4f54b95a5efd) (br 34 (k 6 11 0x10f15d4d64f514fc88d149388edd4c2314ad27727aea8a474f3390ea4aa22409426498262c54455829498a70a032d10f60a02fd) (br 27 (k 6 11 0xc98a9fb3f51c65a7239a2b0f4bca7a1e97c9c8a98b1312f93a969f91313a569670f4fd824bd3b0bd2b5830f9c844a728cb05010c15e9114bd5a52b24e13162a45529445194bdfa61) (k 8 17 0x878e2e118b19444c0ad2a89134ad3b9394344d4fa5b053f22225f27416a2a5a7e912264da5697a762e5112f4e13246297a7923ac15361f3905924e34a6e98d248923e8eaa739465828090f44c89cbc5e94aa6a3b3944592535397091962c544dd194ad2f60a025e929475c2fd131146cba1a7e1eeb6a985192a82cfd4b21e169d8aea7239c3cfd52e564ac7b56c56b2e5e2024ac2d2b2c28597280a22a1d2c60a873d4be4e17262ab49cadc95a772f22acb446266f15a5a55121695a772752d3f608ad27522111aea3aa6c3e7229a9cb25314a5114650109b204892959298a5280af497a9a9cb84c58a88ea5e8cb04e1405fa15a3dd6ccb0954167ea590f0b4ec879faa5cac2b53d958f6ad9972f143a5a7a97c9c979965698a88c4cde29)))) (k 5 11 0x12b405392a6474cbad95995a0b0f079244b99ca9a65a52628b732cb970a0313))))))))
(br 94
(br 141
(k 8 18 0x2844662a9c922e12325da2ac1232244cd4649587b250520a8a9522bb156492355d3b4dd2f2264bd1f87a2a456468598182d7482cae32474c10c997a3b154641475d64982a4c2c28d82fd98a652925e2a49d304a32552f3366a9ea3a9891915e8ca533f2532b27e57b1e59ede9bd262a052cd6728ca2a9488fa4a8c8c91594a7c5cabe2622a30976e1264465465db0494ae5fa544b982ccc4a522146fd42d1346539455c224545464cd44c9fa571564889adc87274ad0ee9fa8cbb6093f21e82d0d1f5cc94859594e4a913749672949527ea1e85cfc4ad244aa2687cadc2263234bca34749489b226624089570c544f9470b44d9222a4aadd0b1393851e8f8ff1343c9da4e85a262599287a8d82b5)
(br 126
(k 8 18 0x1311254c915a0de58910ba0b128911f47663692836122a8e90f5751da0d64b4a3ac4902ac88ac3e83510612628ea57152eccd8794b5d5674ae17492624cd3b2aaa7cbd378a92f11228e929cab29ac3d4b92a524be564e443a5e4ac3e464bd7548d2b8e94b23a9aa52952572f8f892a8caea929fd2c94a836785b843366628eba2eccd48e82254ab584cd28e4a20d3719ac15c4b589db89c48a8e68110e4a99a5190f4ee5e95d05322642665e669443353292d0c674889521e95dac5323a91d7497a574125f3350c642c2795f48d4e64a2730f48d1d99a5228659c963243d25474b8d65490e666c6532b912a9285c919456b35d54c8ca16a6a53674d48ea174b26e4553142ece9aa1e4659d4b9589b26299923206729aa924aa2a4cd3f4e5478cd9c9ca6226e4a9aa32a3d661e22abaccd314953513994a4a87c2d4701)
(br 135
(br 140 (k 7 13 0x9ca8ab4cd465a6c97a3e4be7ea4a569925e54d494ad326f25e8a93642d3f4ad327d19a62a8a44ccd51e724e54d54d498a92ba8d04b587fb35131315ad5e335152a5372f4c85f6b626a8b1eed655cbd1f133435189890280a6460d464aab28b65d744d553475479c9594d51d6588ea8f5959e8615e45d6cab32e5f332264e460b13151b4cd577720b37962cb335f464bccd44d364066b25) (br 128 (k 7 13 0x14912365899545aa2664a354cb4966a9d153574b5cae0a19f5d49d054ae2651892c151328d3b3920a415594f64a6592544d46b50ab2850e33d2a5193589b044e460cd62651a0aa9123506724fd3d4e52ba6860cf4a35064b15) (br 92 (k 5 9 0x569965191d228a34acd532cde4c8912cd1f92ce4e1) (k 8 19 0x1254be2a8ea6b412044cd3f47d2ba6a5e5d4cd514a3d051f9286d6f455335456366a8e856a8325476d24d49aa3a8ad06b2c10a2aba8fad2c992a0a9124a8ea2a504812831514a5d946c12459351122a0881545418a95d8e8cd9a897cad2347c5588b1847d51949528614ecd49aa931d2a685a8e4d55b2560ce424a56a5e51ce4f22572f3684dcbc47936a35a92226d2f28d9a9a92f564cd19b2b19a95dc4a4a3f671665d99b3f14652cd5833123a0ab33c8f89845ce4c9b692ac19a832656715753520e62a102ca3ec15467208b9c8c23eb04a1030b0673519a8a32b4cb314bb05a2ca7e8fa6ac198a0aa915150582b4abaa28c14e9512d451956ac8c25db064a28ca4cbc50d6489ab3259c899a272f2569fc956950495a7f398a969183394bd134d5498e8871529fab2a4a6ab3a8c4dace9a8c62be7e95cbe62e1))))
(br 138 (br 128 (k 6 11 0x4944f6629ba4b3b296525824f53f928a5d4e73331394954f27265cf4d6149466c2c133e38519ae95b254a9394950f2312a43cac4ed825b9969ca571309eced414ae4b27) (br 112 (k 8 16 0x2be929dc2a6c2a6a4a8b09556e5ea68892ee4ab316e9f2469ba66494b54cd23979552ee4e272a2c94cb859258fd4c60a665195b1ecab9794151489a2c6f4cd96336bfabac935e4b8f05d584c154e5e4bd6b658c92ecd79292f48e73851539991d89a468fdec4e69ea08955a891d6489465399294d15361112b0a3325aedc46587fa668fa26c935e5e9cd9c49d9697a72928952248b32cbb294a9609254cd2f49d473f25e9ca6624e8f929255b933495972b) (k 8 16 0x59d3347c97a73414c42ca044cab25667e2ec89566ba24aff48ca296a99cac518aa56ae73f9c8b5554918b593a6741a493f4ec5acdd334bd2b24b1f25f27988559677b63455d144fe5f3310b41a72a38cb04bcab24fd2b5756b4cd2f28c6093ab78c9734cd131068995ab9b067226ec12573998a844ca6657440a649ccce324e4c14ce625aaa492899262b519698ccd5329099d2582a8913a093f5150b4ad33988c11bd8126d295446096f19246a596f8fa2741a69314a5374cc4095b231469e99b0b29f1347c3f96a14a54a8ccd4f6168fa473f2d6a789f5aa672b9c9512671931ab5a8aa79275aa3e91a67532329994193a473f4ae5e4e5291834916f57d0b53d3749ea69cd045652f4e6a7312464bd3748d0ba9a3f71151a4ae2564995c66230d74919518fa4e28cfc60cae4ac9))) (br 147 (k 8 15 0x27aa5947183494ae825c851b054523eb5708a9b04d5256a4d3466c9662324b523f2527e959474ae4b3d33672526524e5411825ca732513d5154b609529c9f66b0b25227b49284992e428d826596ac94a4a4a7a9ace6171d0cdaea4a15665d74a8c965f191394a54167cb0c953551939504a912b9c99692ad67a304b550525a592b5245190ea5a753d292c116e65a4ab58e91d21d3d4e646575418cc046590e5784dab72f5bd4f47c6f4595f1bd6f47cee52451d63aec65292ba6798301c78aea831940529b88458fac12a55d335392738d273459a89cc945799f194d65713) (k 7 15 0x4758254897b04cf56e32708c1808775546b19e8f62cc5a494f57d1fbd95d415014a6ce1ec67d6f2bd534d152a533c3b92f32cfe6783ea7a67dbc7f47b066a15266a734d294c133e571313f4d6021825ac045ca5e82ce5294d63a30497cd6264d55318270cc63eff09ac063aa4a3323))))))
(br 89
(br 154
(k 8 15 0x474a93252938485a869da568fa5f192168ec05051114a52d20a9ea5f1f27b1d7fa5691ccc536729692d5347d608cf0b99ca5a5498287ac8d55342ed83432b5254a89b518a926692a9e9897157caba0ad2c19e8caa8292cac9b978a3314ad82c3c0a3478dec1146a988898a02c1266a99e91143e5f27053a4b3910f53a97115c885a4ab9146a5a3aa1808409570f474a5c4487c05316095a3fd2b47541405c2fd)
(br 164
(br 135 (k 7 12 0x7ec45414b44ece44b5228a8794f672c940411b114e592a92229c8da96952ad20a4f495cbc40536c5a16a364972b508f97a7a82941889fa56b144a9124792228c5ca5493cbd325c45c922994091d2048ea5e753150e1164ecf52f21d56c1) (br 147 (br 151 (k 4 9 0x92a6649533ad93655a83114653b) (br 158 (k 3 6 0x36254a530b40515) (k 7 20 0x10126d15222998aba9f8b64c1debed3adebb88e9faae57efecba9f83858892e4b54d8afaab0b46515446b642d194567642c9b5cd5b4cd3bcf856aaa8ea629ca52649525cc2d192b71145722a30d5193258589d51447b04a98886098b114962b4b))) (k 7 14 0x4a51d56d052329ea0298a5282ced4351c13b054f6223153d8accc88a9e7f88896e60d9c9ca4a5bcfd4f8a91596c8c8ca725ca5270a22969114ee66272a2c452d91cbc8acac4ed598ea7a50652296e14a4b99293d53e560deb0a96951824a52b3d21c92c142be7ea9a8e5a464928dac94462b0b)))
(br 149
(k 8 16 0x4fd2f1197e96e4fd8252e4a4e51997a9f1512f7ec7497a968a87ecbcd79caeeaba8f114b4a693d3f62a96887534a5326729889e9735d4cc4f6aea74949edd45c93a8a952568a749583598894d50c4967b110af933b34384cae4c52d55e6bce43254f31978955652f4f422279276b24aa7b77a084e5ab01245414c4274a95c95a62c460b0f21eab91e2832d2830f4552a57c3855e4793f571c2a6a533f2a25762298a830f1c2a0cb461ebe87a7f159e8870a0a1c95bf93944541497264453953d77abc3c92c56b229a548d5505730f82c2c5aa82a5a5e8294f50494ad5331916a67a97a0a4db68a0b8470c65294a90529e5abf52d4cd731f0d5506020d580a7298a830b9ea3e8c8496833d87a2a8892550c4e98254c451f13388c569727)
(br 174
(k 8 17 0x22a6ac054d5454147c96c64117110d521c9b87d6e4e272a7ab687b6ebac9e169d93b8fa8c8aa7651e16455334b496c654f879318fd647fa8ea1a7685823cd588c8c88c952d8785cc45318fcf44cdfe9691193a7615b7fa4ec92b62a08b19293a6eb71119262c64ab87a3f2f2227e93d4c5552ee2a4453348d7f57e034b023cd580c961e97a2285a3e8cc145655150492cc62a4953d2aa3f4c12de2b2380895116a34cd5b1fe99cbe3228701505394bc97a0292a9b1525e5dc664e49d314749ea7298bf515466164e5254c4fd2e5198f84665e475469ed6c4b60298a338b25a64a330b8790f42d1f4660b3f)
(br 179
(k 7 13 0x2724bcb78ac8c52e47114145054f96a228aa3228cab2ee662d53397c3c96a8e87c2c9482da3d2a1d96e97afe4cd0f5cc7c2ed3b56e2a0c1298f65bc56464566622b5b48ca74ce5e829294b531465158581366f29caf97a675b246abe2c8ca66a1ded0b8790521e7ea669520a5bae63f3f)
(br 184
(k 8 15 0x2548acf54f52c8cd1d43070c553955e4a96a528ccec544ad4c5198aa5248d87494a788cbc4be2aa5a5b1f2328aa9e42d1929b154454628cd643a964551152e5f271594652a2228fa5b4324ab9a3f7f9e8b9a864dab72753d1f5193997c3c8f92f47e1f052868596e476d6464fd4550f11d80aa294cf52a1197ea1e96a56b242d1522b1f28727a591546453b5e454c94c527a7927bfc2c3ba86a7bfc7ea4a8ca2b1f0af85c3d4643c8cc9c7fdac93afe8eced4b97a0b3f)
(br 189
(k 7 13 0x4644f6fe3d86b5bc5511070c95392a4c98aa324ccfd888a94651182c7ca7a2291a3e4e52947e7e47c8fd056b16ab5a833f9693b48c94a333f8ac2c53e7e9da3e26701494998d753e7e95ba90e4e52d4cc96a2a8ccfeb2495114651f82bfc50d579f9522668aa5b014652a267594394355c8891e27e3761d4fa1aaf539e8929ab014460b0f)
(br 194 (k 8 18 0xada9eb19af2750c9cc3d1f22285a1e8f896a330b3f50f4552a42d0f47c70982952790b43d1f21687a2a952e90b47ca19ae8fa9e953590f444fd3c90b22a70a550f75216a3a3e15f2548d1f4ce1f590ad8aa4688a4e8f9113253987cbc24b2d4a5155561697a66495554064e283153f63f4b23e85a1f050d5466824069a8e87b2dd439491d22b0b2328ac9d3343d1f518809574ac2c9b2168aa6691dacbb359414748fa6687a8cf24651d4cc8cafea7aaaa1c8c67abea6c3d1fac84c5fa96c2c92a9b2750c7ec7e9643d2711d7fdac7fafe98a3b3b52e5e42d1943e0b3f) (br 199 (k 8 16 0x2a90f594bc2ad2ca7e7ca5dcd3d24a809ac3864aadab50528699a3e25a6b4a5479e84dd6d6b9793d47e96829b4878ab47e66c991f48ede2ad1f42e2aa592f93a044b4fd858e14a62a24a6aaaf2750e0227a6728d434be1e4b53351d2f8ca0a9515b2ee665396ab5a9ea9105565c26494b5650580a528c90b26d6b56d4b252a8cf5194bd0536853d1f51a7a82c2c9b4bc99a476b2034b21f5b4088aa0ae122a87b2485a0a8aca491a1e9395b85c042fa5e53a3e82c652a47d0543c82c65533f) (br 204 (k 8 15 0x87a3b1925a8ec0485a3f292869da1656d0b93a6656e1e42e3ea325a99a3a53d43556464c61e42e3f5920298a525fd8b85ab73d24a94a32938ffb5931494a75fd1d9dcbc4bd231b62a49e034b21f05097b85414c5191259ca528cc8e2a08f2dcc17fabf154a60250d23889114660a12a1b64b154fd2d2765dbf63e2a498a736f19c92cb49ca2afd85864a7288c944447950c8f9e9414ac8c6495280cb51f4644d9572f878a1d0470c953353c53cdbe0e162e536446b6455339da8c80a234b2669da96a7cbe4f53) (br 84 (k 8 18 0x8aa546a96f3d52c93a668fa1ea34bd050a5a8c9da968fcbc80a3d5799897c550bb589cc550b4150fa788f17cd71dd6a2165dc3d4f5313148e2a80a0a88a164b53353e1e8f8b553e4fd51435aaf223c8fcbe6648ed7cb22a85a3e82a1e2236d2329516b012e487a9ea7c104795b97a72abd4e6653896ce55720a87cbd6a4450bb5edc255019990543e9e4ced643d4e4a5015a88fa1ea322b3d52c8ca552f4167fad24685a3e4ccb553e4e4be1e4652f47d0525f0f4ce7fa3) (br 74 (k 8 16 0xb90c94762ae141485a0a8aca491a0a87a17010be53a3e82c647ea52102c92ed292b62a42e0249492a2a99a5a93c061e828b93248948c9f385058cd4c8aa025d53d4be1e4be3282f2c64915415c26091549d975cc87d0e024cc9d182fd4b5058c88ab248aa0ae130453afeb9a87010be85a3e53c667fc11154caca829aa60887c05156491549dc2456525b45cbf52d8c8939fe82a16e15048aa66455fe82a1e85c042f94e8fc667fb712d45592509724b46ac9d1580a0a4053345505709059489d5352d17280bf470c55058c91f384a0a5b1541485a2a82ca482a1e85c0450cbe53a3e82c667fad1157090f45592948a3c3d0b49e024bd474b6321c264a53154cd2f1ff274149ea9f0b10b80c3c2f94f192325dc7e7e115649734112570d6482a2b2920a85a1e93c047ea5a8ac675ba3) (br 214 (br 44 (k 6 13 0x454c14fc928975ca8c928be5c9ac791159ea1c8aa234b24abf9732f41482a2223ac19e460a233d52ca321d05ad9152687ead4d5326022d4995057281) (k 8 18 0x43d3323285ce488a154b17297a97272b6b689a53a03154148fa1e998c18a9154cd2743d1f519153f73e3f5394552dc892743d1fc190b26d6b3589f22b5b35c98b067a42d2747d15a588cc3d275ad3b52e5e82cfc455925ca529f8fd27e7ea2aff4cca99370f3069dc7d464f4fd454f222b3d438fd4551127e7ea2b0b2230f47eea405152ff11a591919256c550f21f3f97a0a6d141969654b672a5a4e272b5cccfd2d62a3f58123e93a8c7e9833d52c87a972f4567e828b94a53f09ecb4fd309314450a4ba8c791159ea1c8a97f88d2c8aa528ca1e43e7f2f414da310ad1f6724e5fa4065a4456d234fd4062a14e5ca8c8fa4f4b22a96cf493ad69da972f4167e25b275bc974548aa234b2529890f9fcbc96a7f3d414da45)) (k 7 12 0x1111925a9224c94260a236d25a46887a8d2f52e7e82ae43f5aa56972649392b4fd5ac041470b4ec794167e99a5e42d9b2ae1ea72da8c8ad354c98092d2357253829d0151a7a82c2c9b4bc7ea4693a5f4b5ae7fa3))))))))))))))
(br 84
(br 154
(br 83 (k 7 14 0x1334793356e5e4f92f4ccbe23c9f4452f44a464b95e12f4f17c9f4bcaf9cc4c57c2c48d3128c65a166d6495e5d8a3285721d470a04d524c2da165da1c4388740e542f91e9597665ccc91a6244e574f60c3c1cc5f9f95e4f8c125e26262c915748c81439aa4984646666c12e61e5355b5ac87cac7727d332b623113a988a0b1b) (br 69 (k 7 15 0x12355c80aae51d7489a027fa3e4be232729e404ff4464f9518b20d826a9766498a324c5aec3c51ad2a7901938c1355394be1f791455a6268ca0282a460fa4e95ac1316c910ebb226c54161f6b055a3c47a9e9f17d2f89a3e44e329fa4610ec12ac9f156c52ec1ddc2cb878c1808c12edfe22294b160b33) (br 167 (k 6 11 0x1724bdc31349cb099729404ff2530548d1f22687a16267131770f415c24e50b648bb324c180a627d) (br 62 (k 8 19 0x2365b127516228ca026d19aa30a3298db2d19a6498b0f1c244e4e314ad878dca287b6683a88b112948158582ac84f97665c4592156c12b4c92edc28c8c180ccc8986d5a55751460a8e362bd5767d275a46d28e5a3161e32432cbb3d92bcd8971146460c0667bf11f95b1e9f8a2947114651341636324c5878c1182e111388b25611c33946460c0667b11c255ca3938e14155728e36324c58789cab27fb04c914295a3eb3ac29eab7114650199e8c899692175728e3646501232a31b65a3161e384ff414c9256b3a869eac31122282c6460c06679511956582649133fd052bb5970a62324c180de4518c93161e28e5a183134b52b46c89a5e87c4470c1455a7682c650148e676b) (br 34 (k 6 13 0x23ee11c3392732946432d9a27caf32d198994697a965767b110cd234b9889c305183011928c8c5324cd889c28098261) (k 8 20 0x1c3134bc70aaf2b1134f5c31b49d2347c5699b3915e9cca450c64b498266a72196cd28c23ebe2f95e8fa331352d2f4f7625353d10f4f996cdca96956d4daec442e622446a22ed1f70c1464983010774391e14ac922264b153e1013fd0e4ab0467354ad5d88f5785698a5c9ed4b46d2b4b98444dc29ca528c86323f2b19a439469ea7c2beb7678886697311104e1828c18089723c649113258a9f19a809c25cabc4faecc21b12a1dd462ecd74f89fa3e8c9ed2e27270a5b0f4fd2f49c28e227092b1f48d190e11dd3e2fa3e97c4c3362270a330518301298a413f0f3fd136a8ce978669929f2bcbb568972ad2f6091f5190f4bd9637))))))
(br 164
(br 90 (k 6 12 0x1c25c8b0d348948e53134e5311c2336629c9729ec3c16f6723d437089fc6d0b5de5298c1446e52a6a724e66315196b0a869ca2b01) (br 83 (k 7 13 0x1aea58a34dac31b222a6a324ce52b0911919831519270c0423b16bc91f05236bca9e8ac2c4cd5f5bcc69372faa95e5554b5dc9bbcb1648d2f183334e51b19266c551f13131649316095e4444b32d9a5c8cd2ecc92e5363045f4558b23ec30f) (br 69 (k 7 15 0x25ea5c4d294ac7fa5f234146098b0b22685de489d3c1ff114b50142d13aea9f2705351e2fc452d4be26445fe8092f918cd4052d8c853d2f629971382cccac816bfe9a85a523fd5d88c540eaad23592559764158a1c2b0cb49d2b5830f) (br 76 (k 7 14 0x11e3153e57c4d2f29a98ca53f15f2b465230cd21caf4bca388895a3caf89c9c4f95e94a7a334790fca34cc95cbcaf88a1626d4b2960b1b11a4e95a57976628569364c4f7114659a254771656160c3c4c48d88a322ab1115b31649116283a92acd5753d2758315) (br 34 (k 6 14 0x25f1b4ac47b2cab1114a6267fa029192b2ae1e8c9114e62b8d066c45513058abc9059894f4fcaf43ece6b862acf1349cd73fc86a1ddc44539304d56689a9695a2e4ad4696491a2b4b) (br 27 (k 5 10 0x14f4f8bf1349caf0f66095b0f4fd2f0cd226ad4fa5e5794661) (br 20 (k 5 9 0x25e43b24bb2bc56b14cd30459d316595e21e97c45316290f4bd925d98253) (k 8 17 0xd522687b350520aad27682db4c6aeeb0d3480cf45591525f1343f1a4f57d2028ae34b22bd4f4fc82c3eee4053946515b0a979525665891cc48f35d43bb8cb4ad6b2ac864451925315405052ca97cd10f63d6f4be2296a3289a2a8097752e0b5d0e1404c189a468da1f7915e6291e6b9133fd0148c95c3c94c651511a70804a6a527085f1a20a949c31130465d5c4458a98d34a6ce543bb870c44ad1c2c14e4b25653b5345cca6c212cbba59843242d628afb39ae47a8611ebba8c7fa5c62a7caf218c1354a8a2b114e52f1155a5b188982c4aae6aa72a1ddcb228c8f27c4bcf6a9a46cb12d3b4acbbc684735cc523d430ad6494a46986c22ee960d11e2f95e978d3aeeb0c45474be1e9386b91e5927697a7f618da4611ea50a6c458a70a7c3a99a56b2420d925d95e66a34c21b))))))))
(br 169
(k 6 14 0x14d4bd1120a9e93d50e230f1594bccd4161f390b585a9e87a0a8fcb411e33c461eab9973311166a97271194c5334ed2f4a5278a91580894a8c6d2d54512b2d15f2785a3e25f19385018791f4660b3f)
(br 174
(k 7 14 0x336625cc3d1f46ca8c4c8da63152665c8c14c8ea40993192aeb49225391f998c94f4872e4adb361e0fa45b348711eaa95f13938873062b1110ea58e1446264ac0427aa51b5c2534cd2e6228c8b925e030505195f1b19b0f49d1f4ee627f95925f3110b535c3618a8a35644cd36322554b28c4ca974d8095142d1f237194060b3f)
(br 179
(k 7 16 0x5a48c96a94a5e88ad71521f5127a8cd5c82a2b4552c97a465b4cd2eeb529d7953e1e8fce443caf10d4e67c4f57d0f5aa9ea5a3f2d1474150f1f6f25ded68f95743d6b1b31eafa9e5798f57ca3a0aaf15f778d8a1aa31187a3f330af97a3e91a3227691b2d292329e99b4d1473925691cbe2a3850529c94a1682a3eb523f4f968a2c550f41482dac28d3e97a0a87ad63646cc14bd0f4150147e673f)
(br 184
(k 7 14 0x33513255012f28aa5a57d5b87a9c91a2a4161e8d91b2186692a89c3ca3c6d322264aa0b0f45dac8da1e82a02b50e14c62a82a0294a4f4f23291a5282a028a91b47c4bd4d8abfd0f2368fc1482ec5015a8a3384b9254464cb6692a992529592a97a5a8ca4626e1ea7406f213770c548da1f310fa528cd255331921f01416d64aca6c9d2347d0f4169f3f)
(br 189 (k 7 15 0x415234651f53c40529a7abe91a3e88c549ca9ea1a7aa8a028ca0a88c3cb596b1b082a329ea86a8c3d4b44d3747e224dcab94a8f33051b8561545298aa5a1e48fa8d338c915465fe4661e4f54b28e02545294048dc660b3f) (br 194 (k 7 13 0x4144161e96a4e8b2368a88587a9c9ca8a8aa4e992628297294a02b515919a8ae7d7533ebaa1c9cc149cc4e2229b11415015152d4c68e46e5333131545614a451ce62a253158d894c56324c5197f866cc453a6719878a352e0246d4f43c8fcb60b3f) (br 199 (k 7 15 0x45421ec12453253a671941485a0b0122a91a3e859152d4998dca4302c6d355956c8fb05692b3154652909f21e9a52ed2add466653c444a62a969157fa1e4a60a25e4aa6491a9d334163252ca3416033f) (br 204 (k 7 14 0x60c3d374bc8522a304a547e1e93a6482969515378a91b52d3796a1ea714d4e62a93a1f4f2468f9018a9058d90147e1eb511f9ea968989891252c3d1f82864c4e533312d49e1697a664a6468f84c5c3154a45a923398d898c552748dfe4c61e29d294ce3280880c3d2946d1947e0b3f) (br 209 (k 7 18 0x2d68a89ccc53d87a4e9912f5fd058da2a215514f61ea721e93a2a94d3c456628297242d2347d0594a02b52028c91346d0f47e225351546e5257d4fa3ccc1275196b154b616a3a5e99836c56468f894a67158d9154ce3226236a671549d23133197f8518c966cc4a6c64e1878a32560243d294651b47e0b3f) (br 214 (k 6 11 0x24e8fa8e9dcc49ca5a53a372926694c648cbfc4e5c24e51b4ed2f98a52535298cc544a546ba92aa5c048ca0305) (br 219 (k 7 13 0x10f51c8790f53de4af89e8fa5e4bd5150e1e46f0eb522a8d866adabbce54387dac9393d41577879778fccc2c297c54ff43d0525282c044be6280a5282ec56a3fd0f4048ca524192a80a6491a9ef220b2d46c4b5515f5c2b2919acc56d6253154f4ff405054be673f) (k 8 16 0x1194a50125a87a9c8aad2a8a5298a02405294170eb52268f94d8a8a2c161e93d3c82a329192f25e8548c97a0a59272a2dde1e164b58ddac4e466a968fcc498a7a87a3ec126ea5c5462e9b518891146e5229abb9831353e8f331238790f10587e552f5a90f4bc4be1e99b5929445054552d28a5e67b0f5388288f2be275f33e57cdd27286a88a582c3c88c7e67cb14f2731524f294b61697a66253154e646262b0c55338f92921670a7294c563612951929a2c55338c84be629cc552748c4cc65fe4b496ce5511474bd924bdc33112f2bd325354e99c661e4a49521ea352e02272e1545314a5014660b3f))))))))))))))
(br 79
(br 154
(k 7 19 0x11294a72a293a7e889a0b2d3f56e2dcfd538f25089d5595e6784ea5b054f4a15db8422cab2eca788b344cd4188b142b5aa50c0422ca32555a5b82155a5396f1321c1055aa35665a28c879c8f29e811e45cce2698a7e2b69fccd258da46858cf6554d87ab443d5a47a9d9ac9)
(br 164 (k 7 13 0x6696e4a946334cb4f49528cc5878a3314b77f8a34f49585b245a9ab010cb3255a5b8ad5a892a671b3fd0b82887bf6b29e85a9225935d2ae115e6294a5b82cb355a6a96a21cc535c8999a592266f5dd921fab53560216a244b2bbc15590e69cc4dc32b) (br 169 (k 6 12 0x2eca732ca5314a32dc254cd28e2a8fa1650ca387b25050cb4aa7a43d462d4bb82b8487a169e94682c048096e8a8e17e90138466c4480c161e55d454e480c3d2d9190f4ce3f2b) (br 174 (k 7 12 0xa74cb34b729498a828c9337f93d8ab2423aad2bcb71dd464ed254aa7a4952d464ff42e0ae11154750b23b235a95a28d3d48d0b649ab010af668cd6594a5b84191b4cb355a564874f45aa170519e5bc4dc21fab52b432cad879fa5bb5602142cd31632454a0a223ccf4a0a329521c88a3285b35932b) (br 179 (k 7 16 0xbb33ca3294b731441495878952b4b78f88dad616e123e456368c915465fe2771b85b248ca522d4d5918b585c045d99e5298a5b899ad71b2830f42dc20c7332949932cab29c10c592159aad354e12de222d4cb2724ba2aad10f5d95a5799e5bb560211b5a9164c9472ee668519f25d0f89a7a4a9bc51e3680a2646e1f77648cd2563f2b) (br 184 (k 7 12 0x8c9c2954f45695e6799262c4c2649117656a9d25888ad2ed92cd1c294a3280c1444a52455928c846d9270adc80ad4af518b519295ac864a52959e89928ca7244c522a51a16538ff56b259a0d244b85294660b3f) (br 189 (k 7 14 0x42c51a7a5660ae120a9e94628d93391154aa7a5191564a0b291766599262c644161e858d54f647010974562643a0a3259a3845696e5796b131928716b054f4494792462264b34b232c2649188992cd25b0520294cf4da1967921c8d9971325b05335022d4ad2828fb2464c6439b852b2b) (br 194 (k 7 12 0xb52b494a3280a5446dc26a99e8096e5788aab477254994056aa341429d322470f3fd0b64b343548aa56b218b59438a8a82c92728ab846ac05118992d828a0a645391b455325050231523111315694e5db259b2b) (k 8 19 0x22b1321c7928288dd50509924541889412d592cd16a9ea0a3259b3f0b532cd5324f24b551237158990e4e52d8294132caf244c96686a992659e45b95e5aa8c5a93294a3262c14cd9fa04708cd385058c8b5808a0b349d4562221d13414cd146a8a8266a0a456028ccfd038f1aa4cd7746d5725a8ad7ca0a9b0f89888c4eea19259438c5325019e9395a5454b60a0b3114659a2449910288b2519404e1133050e8b51aa5ac4d9121d3d25aa2c14649428cb34620e64ba2b132ec874f5050995052529e228cb348a1469eb245190b82c043e93a43d0b5185982b867e32664e36879018ac4c62cf427b0f5451b4562264b34578ad1f56a26529464c58299a9ecfcdb9908aa656a569294548ac05921465395699354a5176c98c8b7b028aad448a2ac932cb728a399fa8acadc295)))))))))
(br 149
(br 64
(k 7 15 0x979fb1541535474859fa82a2b4924e50e5a8fa3a859fa82d042dc9d29d8257942559c264973192368aca45b9aa7ea2b010c16592e22693b2c8f569422263c90f4384f1e48f67939226e2c1284bba2ac953833a643294e3e91e44b0411e79609424ca0a94ab4438f2e133c504996092250a52cd4055619260ce489a0b2f20266bf460b2d6a8b)
(br 59 (k 6 10 0x11e50ad447c3ea3d825aaac50aec2d4c987996a7055c94995c9c22367eb847ec056a2e59a0b52662ab729d9208f358aa8dc3d131c2a8a3aa4c5491a2687c058295) (br 54 (k 8 17 0x794155a43b2ccd23ccf19a97274609c2a113343d82a724e19e3ebb043a14bb6099e49d1566aac294bb274ad60a522948d50992c524a1e582658c197ad416ae1284f24493216ee15c885a1ee121e70a3cd750ca1ae69228289cb52347d1b42ce12271d6491b4b433e8f2726a576830f0bb6097266bf42e65b0b8c84bc6c5c9c2fd42e521295a56a5293ae128499335195262a2368cb860a092a168a4e96a60c3c496ea9ea272715a60cb51517260bf60295) (br 49 (k 8 17 0x11324d92658934160270982ad0ad4c91a439922648d50aec22666a3d825d887b058aab09360933648c1559763261ea709370932449422658224d92b50d638843b046096acd4788f489ae16ec94d4992851d47d0b3f6825ca0a1425d96e4ca3ac114e5bb24b94163213299a82b932428593159491b26a8cc3d0b414a5a4660912fd0b75a91267932659922d4a7275194cd8315708a6a664ca3ac1085184913869a60ab462cd61924cb04e1478c9384fb2512593a66d521687bf60295) (br 44 (k 7 17 0x43b2c9724d4ac104399ec12254a66a744b992669c260ab4978674bd2665ad42b47d226668f28f11e97a2582304994a4894056a21e8ab0450913114a58aab22a8893d21e1e93a3ebb2268e95185a2a304b5244992851f4750b3f4b9416822e65216e9d99ec1334c98c891ad487b05452ce9ebf45599660c55c216ae13245db04b728ad509785a3a8aa1ea5bf60295) (br 39 (k 8 14 0xa12154b1bc41c7c21449609125099244e9637a3f7118288a02509122eccd3163252d1f64849d8279404a146437b243b5d0fd2278b47483609966698a4ccc52ed933509ea5f3552c6f60a024bd4b1bd93490cf22a67ad5c216ae14654147ca15c85bb548ca944484120d1d8c9d48ca866bd245696a3c885a4d72e16093349d1b47d1926a42a3f0f135929ab0b648c114ba7e2c7d1825bd9c5ba8460a3c87899c750f93d0e0295) (br 34 (k 8 19 0x1266599270a94828c166ab44bd134cd0f60a9c668a52649743a0ad9ad6bb0878fe97c4c7921d82678ad4a59a2852962aac2b5c2508fd8091360ad43c91249d234753f4cd1f46d0f455924c9425ca0a0cf4ed4a3a9325094ec12ec5b94e5db2450b34ab2868f942b941632172fd4565246cfd0b5ae9847352c304cb4951baca3294c5527708b53f425d0abba6a49cdfaf1825f4dc87a3282d0cb5aae5b90fa1a2b6716a2b5828f079609c2649f45b96a8aa860295) (br 74 (k 8 19 0x1e51ec11c4a5a44d750c24ec19aa3e8e9255351f859fb412827ea2a991faa110f4951d44e827eae50508fa6aa524c97a1d1d25e899d48aa1687a2693a648aa4f3b14ecf60853a64bb2ac691d535668972eca72dd9226487a17414957282c643f4912853350572648c92862b2920a246b510ac187882c3d1f44d4b998854f54b7e9134751943e4e142c92246096e929968dd65694645a943298ab8437867dd54b4169ee389733c1cc87649aa4cb0499932459565796baf4782fa146f4d5134154b16a4c8dfaf19e60a3ef222b4d2dcd522afdb3857485578e6439765591f0f49e861323cb04e132460ad4fa21ec125ccf4554301) (k 8 18 0x1bc5094e4ba1cb51ac88b3505202149128c9394c4c91fb190ad87c46ee38499224c913d8799ea7a5e66a0a93d4c97a2666a0b71428c5304b52b4de247153f51141513a585f0d697a0e3e2d4a7a7e43d9f77222648b560a1488a0a89d2c6f0be41c7c135d18a5aa528ca02708873350521f13bb9113f50544d2fa58b525c9d384c120aad08290f6b5fe1e93aecdf4912f12f1303f4c54e50a1d820f2c124c8d3555a2b4d565889b04896684f61ec14c5054a511628c14e52d3359335)))))))))
(k 8 16 0xaf99e23a40c3cfd21e93c2c99acf13a4887a948118ccf354f233c873551246d1d2ec519765954b0f3fe32c10a387a3e8992585855c3d05505258cae420b33495732905cc3dfa969253548f568a49423c9724ce327521e939fad560c041469d495726596e48d014744bcad92a6645c7dfa15992a671b47c93c4d193fc3e812d93b5a8d1b308d75390a93c3d82e10fa24f132af0b2268cc6c8dad2a8a8a9397642c3d820a71f62691a3e8ea368c8bb87b046096ea1c04552165a2054149c5d9370f47d1b4a51914e5cc2d9ac9)))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, true), (132, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 133 = 0 := hmem (133, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, true), (132, false), (105, true)] hsym (closedAll).2 (by decide) (by decide) hr hb (by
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
      · have hcell : c 116 = 0 := hmem (116, 0) (by decide)
        simp [hcell]
      · have hcell : c 133 = 1 := hmem (133, 1) (by decide)
        simp [hcell]
      · have hcell : c 106 = 0 := hmem (106, 0) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2.main
