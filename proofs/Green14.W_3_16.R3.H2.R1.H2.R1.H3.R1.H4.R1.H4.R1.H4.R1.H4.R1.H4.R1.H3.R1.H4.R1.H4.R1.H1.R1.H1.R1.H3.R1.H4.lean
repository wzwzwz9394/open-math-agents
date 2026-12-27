import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-! Compacted lane-parallel inner-symmetry `rejectFast` certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1.R1.H3.R1.H4` (p = 114).
Adapted from merged/open W(3, 15) and W(3, 16) lane-parallel propagation, inner reflection
folding, and compaction certificates by Michael Siebert, @para1lel, @bigdegenenergy,
@jmillertasirio, and @wholien. -/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4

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
    ClosedState 114 238 (0x10000220000000000000000000000000000, 0x2410400000000000000000000000000000) ∧
    ClosedState 114 238 (0x80000a0000000000000000000000000000, 0x1050700240000000000000000000000000) ∧
    ClosedState 114 238 (0xa0000000000000000000000000000, 0x9050700240000000000000000000000000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (br 94
(br 74
(br 108
(k 8 16 0x4bd0e3b92fab899a3a9e1219ea2a9aada712b61e28670a1c9383abd1749c0ce56c5cbe27317378fe57891cf4a9d561e83a9c8fac2ada9e958552e54f9e91754e1a2cca3939354f52f49ce224cb329cfe30b3d4852d455355142ae8a9ac34558feb946b7c47d1340d0f54c7b43893a1d621ed271624ea1e5e10f1f43d2713d70a4f2f0639aa4eb155afc1f5859ea5aa2a1a2be539e46fa2ea894e6f27ac920cfe434c2ef51527b4510d3ee04184fb6d56456932553341e5be8a95ab94682a9924cea48fd84215452a96459df68b946b914e5c9fc8d0aa6567a45e1ac0a8a719a87dc7caf1f699c1ca715b1743dc22af1f43c96a670729d369f)
(br 100
(k 8 19 0x50c89aeb2d5c4cd4e4544e118d2795a0e7da9622cfba185ba4f0724f2b50e5a1f715a285c859caa75290b98fd466a54433c9f2fdf69d45495a26df0e195a6b1f49e3b550411e66a1063aa8955bc89a4b579646536d26a4d53aa2b42475351e4226df8ea5a9daa91d684cd2689d25b55bcd84968ea2680a3514b48b2158e51d562aad0296511672a9f54d2f4e845d3ebbe56a214a52674a8a875d6f448ea44891b03535388f2a58a845aa23cc568a899511356d4a43ca755d5e59b4920e5b99e638cf41e6613a83a7c4eafc2451d5165eb733cc77d80cf5d83a7cbf33cfa21c632747f33c8d31d162ac4f946489c435a368f9467f2268dadc3c94660a35bf3d)
(br 92
(br 102 (k 5 7 0x545612744e8eb355148399e6391699cf427ccf2cea2fd) (k 8 20 0x25f471fa93aac899f6b711f44d3e4996e6254997a463ee6a12624d16fd235625849391ab1968ea2567da872d177cadb42869cbf70b5d15f54e568f92b91dd55522695a8675037a2c8324c9f165fa24d1ab1bc8165a9616a249e429a8fda4cacad07eab32b6255197a2e939f64d96ea1d562a41c1edbf2f4d543234b726e7ac722e4590ae106393ab386e7f1dd0715ca326c63978911fca30ee83b7c7d2653e14f37a668f932c71dd0f37d27919262656ecb06731dfa13e67319365b8338ee2aa4f351969b0b1a384d9c8b14893efd8f97728e87cbc45936b1a182a93b3549c7f07f4f93549d632d9584fcd47f26cb79eb3cb3))
(br 76
(k 8 19 0x115286939598fa271d2d224e9d98493936b1bc88ba8b5114fa894eada972b41c97c9c41d276399f4318ca1a6cb78a85b5392a8fa33d36b1545299a9512a3794e44d4554556447d91286d231ccf50d27bcc75fb5530aaa9592b28ed54a58a82cb82b0c5539a2ada47d2712b49cab557eab4094b1454853e9854a5952c515556b2139bad449ac5445ac63a18535475a55d4254a54add0559c93ecc91a123a2a6aaada4bab5abeadad2aaa111a9bab8b59666a2234a547559da8baa6aaa91d508b745d99b0d449a24e9ca57753f4ad295a519aa994a8e91a61bc88d18c853f5630d)
(br 60
(br 148 (k 6 11 0x1515d70abea8afd1966698335454639968a9c29ad541965b95455dc2852432daa92d1554b9a849d51c2aaa96d647d6062add12152535a790f33d4e31ce17d96316cb3609854d5bb3d) (br 156 (k 7 14 0x16d1f4e147427eda4b535654faac99a4d5955b5593847d308bcdd4616563b5110d2b4a1526a225134869fa669c28e9d432a7ea8b912844d546aa25b55bce845dd534be9e29ed64bd072e745999512ddbf3d) (br 164 (k 7 16 0x33d170fe7e8bf2a8c65b822b2b515e4a294b154f49dcd8cf48cab0c6b726b17e88bab3a52a6aa2c55794f49ddf9ec8b89d4f61ac893b2dd962de47ad195514cda89215e4ea32e2a244cd4ee244ed2b45e9e869964f50d516475313d45545336a2514cd4f475275159a89ab1cbf32d6e31cdf7ea7c244a57e99a19b512766aa282dcaa2099b514d67b2f) (k 8 19 0x32a2668de970a144c1a2cf51719e70996568a5a86a128761615916ea7b1537a6453d8aa7417122b2a50cf575514fdc2ada86d44545436163a90a5a50e2a50d13584a1cb5ba47575276da24e8ea4296dd44fb5ab0aee8ee561a4b4fd47495a7686a5a8e984a1a5686a5a4b53b8e9d41acad95aa68bc54a38fe708d69daa84095a29c66a3ac72ad446351cd2a2a8d18eaba8f7b11b6d2ab431476f99e8195340e5eb723ee19ede41c67a86927aa93db08bac351d454b0b5a46a3b2d25a9dd54568a75ecfe4696e70cf6f29af2496896e54476f26ea5f75a8a2a909a140c70cad0d48499a1e8da5b8516e70903a8b0b7521e5ba3e839be67a43159e90da2a6bb92b27e84bd1d5baa33dca93d566ea21e8d93381cf5613f52dc28a9cf62a9ae649093a8aaa22c32d25abac344be5b5525a99a871d4846ec56f389))))
(br 44
(br 148 (k 6 11 0x1155153518e518cb489c258a6b5533429d8e9a9c266cf4a48a89c3851f581aea5a9e8e11f4b1aaa6add) (br 156 (k 6 16 0xa2c34ac9c230a5a8eb5286d444fa5a1f4e1286a35519b490944d23aaaa1a7511d6e9a58687d38475aade4638cf3e907539a541d459983ea3b516fcf493857b52869f5454766a4d863d55fab1) (br 62 (k 0 0 0x0) (br 180 (k 5 9 0x1fb554346e98e86aba545152c68a13a4fcd4fd575456692349) (br 188 (k 7 17 0x5550d4f5151513867ac2aab950a74ce7a93a1acd2864ed275262ab099a5450f4cd81226d1d74cd2c68517fa89c3159e9fa6155d8e92f49e5a8682c65696a3b0d25749586ea2a258cf5855d50d3f72a49d4326cb1304fd386ab59) (br 204 (k 6 12 0x615914b440d76c0a2640d7bca8a18acf5614346e9629ea1a2a2bdcf57549d354372a434fd5749f29d9a489c349) (k 8 20 0x71aed4475455914b48783850e229665716ebf07bca9c55b7d97154d034752b999075388d2f6b3addbf3d45c9ea2a3ed17489627e9c35518599b2ab59bea7a2f6127a08b75186a30d175515c2afa6a5756126acd06eb0a60ac2559e85a668bb9aaab9509f54cd656ae745a8822a5ea9b051b2bcea4bd3527d3a11b3d943a993f595162a2ab275153d0c132c811ecab3526d634925a46cb193a96d7ca2a2b5150e7a656c286870a6b3d26a2ee55374cd4d72aa2d449d2669ea6aa2c54b1a4ee493a869ea1e8393d4369eb592b41c48c35be15158f0acaae33d2b4a89628ab7483c35f65462e26aaab2aa2d44a58cda8a8b3d27a9aa744f54348a8b1526a4dac693a9)))))))
(br 78 (k 0 0 0x0) (br 148 (k 8 12 0x47d2f49f0a29d5749eeaa2bf424aa63d93e58cd467997150e27091633ce17d89b2dce15387d334e1244c1d08a72dd431365bb3c9cb1c8fa36e1c28e150c41124a19c22ec9266a84b129259b068a2da8fb1ce133585684c19acf42dcfb26cc12c58e6783095f489fc48a6cb73867a32ccf3862a9ad54526ba186da2565654983a3e5e51f89d770a4e51b4b5813867a15d0f4c2e127c4913ea124eb1aa8a1cb490a7aceaab5d9a8104e21690359287813862add) (k 8 17 0xa196e4dcf4810b72d75f50e7a71050e7b5d38902753525b47d4767a86aaa2891d30903510c64d9fa22cc750ac49793e33d2f57cb74d67a5745754a610609567b95516a22ea45a36912a6815162a49d0d575454f416cab2aa8b3526d63490e250a8aaa98555481a89622049132aa2d449aa8a86ac427d22a290315a4e248eaea5d67a7e89e963955d61a22e910fa611fa4dac6aa5b59529452c343a922fd3345472a5d6da66cf4ba91652c5693790ceb9b0d6a4e2509555d6f21289a5883099a7ede44d28b5114ad4a8b152ba9aa8ab1a4da4144a8e15455567a2856212f4cdfa86de44d24ebaac645a371516eb6cf493a1aa2a7ab1a4d648d)))))))))
(br 134
(br 82
(k 7 18 0xa6aab79544c2882a48fa2ecad14256977493082b4c349da86514455104dd2b47d554538e26ea3a5d95a61096f24889a8b6b1d2456de4ea13e3ad249a9c438ab25f9053a7913e8e976568ea2445d8ad3a9e4cd096f22d2bc99a71247421e47d4d41fd0356d3e8e97656986a226ce4616b21c4dd0e26506abb244ad308a322c83182bb2449a1c4654ea64328e23e936a9)
(br 154
(k 7 13 0x1653d176812c461aa64f96220a7465cfda393e1f6aa5847087f40cfba91c5899594b5daa470875c48cd51692790f23a89a334c119a79526a2164669763190a71d0842e442c90ba9525633905fdd4b18e8591c59a3e84ec7458aa2b4d147d328bf0b238d442fc5fb34b2328e29d2a83353a592c47d42a64a796e2b72746d2b6f8a32ccb114ecd8b8bf26c2ab763ed9)
(br 162
(br 58 (k 6 15 0x1270555092754b929e962284a91c8b124d6493a67891275052354da42a71a9e96349142308a22c8a3a7a7d24b1a58ce4da88bd65494e4b1de93958d8f2a589c2949164a27920e57a4e6f96e4d97ed9) (br 66 (k 6 9 0x8f97e6f86734e4ed95244c92747cdf6c84b8d0f29c985548a91874260a933d0fa14ac2a48d94e54956882b1) (br 42 (k 6 11 0xbf2bea5a265fce52162457a4e6f9175b91749d4e4d89f5fb6549266a1a8296ab2ba927898a7c9d414cd2d5fd4461451585b23c91fac9339ca933d) (k 8 19 0x5d4509272dd514c8538d4f4b127a589e42c4fa568cd5d456d852111b593888d17e790f256dc4b21e5a520b64508ba4c82c9f414a65b3a90712c4ad6a458905b389142a38713087234e7a265b2284fd58ce415b2750532116cd2fd4b99a722648d6cda49e93d3c963491824c8ac982991e589282a9526a21e5391f430982992a4549371a32250ce4c2d64d4aa5495887928e61ce5499e8832b43c89946952710e229053a91044d8af1fc61469523c965b2652720e224d6479626a21c48d2b2b0852269e5a910446965b20bb5936539589592b4b16a5399ea92152a4ac4a4962392929c934a4cf4234e228c52d48821f4792cb64ca050792c499acad222e6fa4ea72fdb22c6721c6920fe459373912da8b1a9e9629f24e67a3e6fc74ca150ca29260a846cab4f2364fa24ca15491a25))))
(br 66 (br 194 (k 6 11 0x12750c51e4e6fc751f1176c917c68ea3351dbc97950cfd58ce52306cdb4b19cad2b0ccc34e362a6669ccf4335a95b6732d) (br 210 (k 5 10 0x47496a72591049e93a7125add2dad4a3a70a9225a913851d2c9492091d569796349cb65bb55) (br 218 (k 5 7 0x25693d35494f449e92909a91e5599ed545548d2ca7b2d) (k 7 20 0x5e449cb14c9526cd3521179a6a3b3b24258d841634793d246c9865af42c68ea58ce42c6732d1525b9a6c0cf433d6b3ed0341d1345d1b08762e4f1d47c13379585a92764f21a3a92a192752d634ad1f475579d8b12443eea4489b258db46c963599c87950c58ce65a2a49b2dd4334e7b5512b1b33ba6a42b0a9253cb130e7296a7a23a7ea3e90d1d4950ca4cec3e922acce52d4f6abc5)))) (br 58 (k 8 18 0x4e8d3968b17e8b1284835913a5095453a3ea79f68bb843b93650a442a9b2969f43cb52c4ad26cc743ca9249c916a4cd564b1476729194d4e6563ec9cc5e7656479163390a19ce865a352a91e5499edd43f4a9ac922708fa5352d19aac923394f470d26ebc51593669a90ad296a9257c799e8c8af2a09e43c8e449725a962458a82c4aa56928349366abb523ea4a7a27a54d7cd3384fd4f93952712524afcf6ee49ca93f5628e8508fa489c27b1c27ea7c9c952a4e24549223eac4589223ed051daae544e5692ab1a9689396e69ce52d4f6eb85) (k 8 16 0x3ca74a92b470a84509596545a990991e53a4ed3d1e6eb1d15258a7a6c8d9969f426672c48a90b3395a549a88569e4c124e5b936a895a3ea642c932248f249eee91bc8a79872741c559bf1f6c891091bc942793641f59524752a95667a0b732a64a90874194e4da7a3583fa64d92a57e591744123aa14e95415449308b1364fa548a928ca11794f4d92aa2cf22a227db2554c8154114c952a4994a1474411e53a150ac9645d24e4d96e654c9c25895a265524f49d25a9c949208994e9b29e96543488d94e4a96f58d4b4fa350594c8ad365431852223b51508d95667a122608834c9b2594e84e882609e4b12b450e3a991b24c9f4ca45))))))
(br 110
(br 138 (k 8 18 0x48a3abf98e5397fb3c9c9394e91c3d1b0af43aceab97ea794e63a6629d336f8ad284a74ee4e4d5338bcaca9abaa095d2e4799693b8ba669394b143acad3335064250e522ee6b071338398e4d62e87bec4c9724ed5550533ae8639be8ecbd23959435a5415547990869ced335062e264b96466b1f21e47581386a61c36328670abd2d1035134c87a5679ac8d3d48a9abb59cc92347d0724697c3d722a695d7c53d0cb734d356ccf4408811d4adca90a3088113e550b493904f20e45928428d16499e4855c943166519572726d2349) (br 154 (k 8 17 0x162b96256918458ce42c51a40932d9121264b1b69c3295253d1438e9c2209855cb6a61529605415a7521b2949c496b529c87958872b9b682e4f2b14a7221728d20422d72794a67a2e6926506526d02468b90f5321513217230ad2949f42c972991b28d3289420c588d636a344f9164991a795ca3a709752e4fa7532a5c929144713044a4e2491625f93e9496445ae4fa07543926b12dc37cb71c5724a4fa9f3c8a72ac8b26d022d63cae5694a51a551b55cad24ca926a4b9585b22e4711b3610f24097349a89532fcc327ca4a8693d2e52a5) (br 170 (br 82 (k 6 13 0x94a92490c23e832a1144bc830a85799c86161579a485ba8493a96a70d63fafc95a0c7d949494e529a89e4910ad0d4c2ac89a94a6431ca322cdf3a89ab92867d91f4a6ba95a06d9) (br 66 (k 7 17 0x1d492189273c8a22c84994e797089b1f68b9be394898247d33790396b5894bcc35c982b49213c933b504116572609238d0b22e8e16367214f79524f24c98495a0649e42d92922487d146538fae13c88bb84b2565b260933291365b9a73d) (br 76 (k 0 0 0x0) (br 34 (k 6 15 0x14e339763f906458ba36a8434cb7175426ca7c60860ca5512e5427d2bc4993eb12b44f870a3a87509623e9721fd2741917458509f65cadd2675) (k 8 19 0x4a437d42288df5c9827d17426cfab10a1064b138652a48b26c9842c4c1284daad0a72ecb71ecb12b4af439160fb5134ce12dd3e2dc7b2e4b1499e46c855afcc727c9b3d8ba2bcbf31d5a21c9b27a9f31d96157276fa4445d6b47e72aea064ae5a8d895c3d2d47c96d1d3b45c8bcbd1d708839f4fb22c4fc5da643d1b15b174d8df29d1793893aac9b1f72f4ee8637c7714e6fa4c6f9f6a0a1c9b5b9d45887950922286ba474da284b114ecb136c1236938539fea2df0df53ca750adcaa0501e8c22e8928726c7b22d423697214329384c1364592e4fa22c7f21c5d164a15685195a134a124ce46595a5917e4f95e51ae45195ad924e57b7d22151361726d3645130459568c223a610c2755085098258ca4948e4d92e4fa4e4593645f98e7b1746cab426ca1248b2cb37d2235))))) (k 8 18 0x28d672fd132b247d435e672d8b2a25f431acb35c98144d233d11f6058d366b223f3343d1b9e90f49d2f44d1f9cc745e53d9c93d5ca532d29aa48c34765a2da8d4e54926cb734e7a2568f942c8af258ce5415247db22a4af34d1e4a3b062c553ad893de58b59d47a79f695cb48fc748188b37ca75cb92d49132ed81cc8a737e72384b7a4cf4eb75226b0a922f3391726cac351524a49326cca6ba15a4890a99364b91e71a5048da8cbf44c4c97250929524a1244990eab9366b24bd49c8d7479c298d5e461545491e72a0ea6cce4389024c9b351524a89b2bca0ea4d36ea13351524b91e4a6b642fd13aeca6da5643ca86250bc9f52b50ce21427da87795c9792f3593c9d42f2799cb8aca9848baa635966959f6a1b64c2979616267da87299692f43d2b44cfb47e3aa5))))
(br 86
(br 138 (k 8 19 0x14328693a5b5111f8ba86a9d045fd341286a428ea3f6ba50d1fa0c84a9a9e5b94e186bf57d4f10f2f29e568da1e8b92756c8332ca7839f620c63a2eb918eb5b2e3f5529a4ad4343c96c1eab9114147cfb50d2d4aeab850bbb2cab2dd5b29c5f9272b93899c9d5f55d4f25f2b63a2e7d88b9729f21c8ba46c72fc97b2e3f6125617f2b43ca72de4e8b92745d3b4ce0e22c63c5e3f492662dd0746d2b97869a7cbf2bcc78f9235457b57e1f3d) (br 82 (k 5 9 0x12743c4c99355584648c9566c22f2c7325515c9274ad176ccb5491329ca925c8eafd) (k 8 18 0x30254b527d0b736ae4e156490921bc8b741d1f9c91f485b2ac95489a866396e538fb29c9f2c4c3838c3938c98b8871927d1e4589b2910a85c9f4912846a164d93248b2d06d31cb79793d878c35052b9392b8f979324d9ae92796c7549276968959f654b0cc72dcaf97895de45398263ac64e18e9913f4f2bcfb8fbf464872d08d3588a1cbd0743d1f18ea19365babe69d5469853999f65392f61e94a4a07959e8d927aaac3d2747e3a18e69de58d1a6b17ea1416479364c91423c95264cf496d343c952fd0f2b49b31daa88b90f2bcc72dca79ed557255692752aa6c8b23cab2648a72bcbf31d2721543b08458fa619f72f0cb304c32bcc72dcd350e5e90a5b070c92c2d9ae94348d162469db1d07999f71f151619930f9e89e9f72f1399ec3d2747c8fa4f618e897a3eb1545491d5fb45)))
(br 92
(br 138 (k 8 15 0x121534978fd6757e43d2b5664235143a0a5a50ea2a69f4cfb128d98617563682a9b2461aa72b26818cfdceb6b211ad243eea2a092b2fc83a4ea3a4e148f92f489070cbb1c7d3e604fd17ead891979345fa5eace14519213c94a7d95d845dc3a9925b98e53a1f5393a3630d5f27d3b37ccf0df2658f2f45e564ad17a48679466fc5c459be4cb1c37e5f5749e3e4adf7550619bf2b978a7afa9e4ae461dd331bcdf55cc78f861d8cc98385398650f5a7928691936bdaa3815561f3d) (br 126 (k 8 19 0x16e91264458da399423cac4489341623fb1c834e4af22d324e44be5681de4f351082589271dcb748b2a1dd272e9214ca744c8da5488327c53b0c1ca653a56539269940e4b14f8b22c5221505d4e88b5885ba744d2c5221361ed169d328d43689d489623c89da4ea1a3e9d1329c934ca4513a264a913b894e435aaa93350c3aa895d35594e4958c7a9d556220c224e74212895d571a5566a10614ec334e57554ea1426b1f50d634506ab684a41a8627d3aa5) (br 102 (k 7 14 0x7da572d524536be69cf4c28a72fccf6569a29e7a8509f58872a89b222c69d74a74ce7a1142a27cc9b08d3135512c692234991290a28669cf4eb452da6c864db53aa489f4ad0f9e8d91f499cf50a3646cdb4588727d1163e935855246a32a355047913441cfa35a868fcf4eb35) (br 158 (k 8 15 0xe134c91923d0dac359428fc4d8153454936af8f25b92bc0a266990f46c99cad4940d13c2a1434e8e43cee6394755ca7206c73d94631c9598f5157dbe37ca740d6e31ca728cdf2dc2a28e5398eacaa4e134cb72290f2bccf31c6f2dca737cea2be53aa497d0c9b2dcd342d54544c337d433265e9691340d4333d3b90a1e21ea128e6b50e46113aea9290a2cae9f53337e3f45103a39929589f28c9d24dd929275116558fe5387d468a749954853c8c94ac4e9e49a11d1b14dba9851298bae8da7d256cea066b21e97986a7a67432cc97a170228e53acf1b40ed60aa29cc31553a6050ba90ca42b66ab35) (br 162 (k 5 8 0x27d713246c94358db549286544ada4ea8c4d43aa8a52c485326c32d) (br 154 (br 164 (k 6 11 0x3ae35512c45d5a54e92f296979956d2c69ca9755c683284a1abec5565f1fa88590e4d326d639550c4eb4a676ea25ea514a3c93555c68795556341) (k 8 18 0xa91e432c855194b60571664853c94347d7e6a6429d015682d4cad0750d3ba1146390a32fe568fa86d9143ad94381956b11212c42a71a3ea5a2ad475251da1634b156c3c8fad086b51c48df2fcaf29db20feada06bf186a9d2c63712547529c95d6ccbcad91731e5eb19584faad71177a8a428d91731d57b1cbe3e5056b624c936539a1d544ed1baa917ada660c797ae3558f91f43e862c60f9d09925a3da43954e94347d2b5888da0690a9696ea423e9d296ba96e243a962a1ce6ab911b2588d92fc268723acbc4be5687a4eb1646aa4be8683e1447e8eb8858a0cd916543aa82665e519635560497962352965651d7106b2b2a26cadf5525e5589931c6b1f295074f8468f242a759361)) (k 7 13 0x15160d395354b24e709a72b16efb25e52e4f43041144594e89d2e8fa488d497b2a618958c4db68e9ce1562286b1aa855b4c8dc68a6d55915856d4ea1412a863253a37cb76ca94358fa4bd2349d5b40d21ba8a5959f6a19854289b384709a72b24ea6a9ea5c4c93d0eaa75)))))))
(br 164 (k 7 13 0x47ce124475252a8d14a28aea8b2f2fe522368fa7694dd545a88eaa519620a8a6994a34ea655420ab23517ebae153e15b95a0f27544a93f587152c40b1b19a75d6d49da6689dccbdaa270b0cc1a28c737d5f2dd5134cc38acf432cfd1ec5d4f9062c6725d8a2ca5514e4309e54acd) (br 170 (k 8 19 0x325965f94e47d0f2bccf29d375f2be32d5b57ca7d49214ad1f57db294aa46594e83d0c1fca94565681d448f95e67a0ed3139454bf97a3ee1053996a9d48f294cd465a4eada9aa5837a96cb5751731e76538cb56ca79588db2ca74ad5da18cb27e3e48497a5690a8a489861872f47dc28dce44872aa2f2435a3661ea426cb750cd3a28d30c32aea5224ed034acbf28b2f47dc32915d5ed2140e8a48ae225697aa2df19632b0ca7d4aa487a068aa3e95a37599e858aa689a0f27544b73854324ea896fc90b750ef389058a9c89b7eb237ca738752590fa2cab27093d30d532c4aa4bc7b2c4593a94b391a6938c7304d3899862dce134e7aa1ca65a4b52f50d1f1951514e61ce5a91279ca3f891a7692a425ea1de539207a92aa8a8aa65fa29cc3574bc97993a1e5e63e516269909394f2b4cda63aa1) (br 158 (br 80 (k 7 16 0x1527da44411f4d33851d2d6899820ca574aa81e846156d196a681e45719495d28669dc4334bbb1aea69ce49234d0308b755c4609a7392c890ca4c3d4887d4d03484f240d1f4842c65da1f5d1f503d086d34c75b8ca55221e60d4c699835d40eb3450134b359d6963476d65d90f2af2b3c8bb104791f7320cb29e56909e6f315) (br 138 (k 5 9 0x2ec4d9be5f90653b645db03990a76c9967909330d664d906c88e15399779) (br 154 (k 7 16 0xd5a3791236428aa3a9c2712c6206ea8d9510da128ba3a8cb812ea8784a368aa4d14ba3ac658c553adacbb54893a914e575ab58d1b949646065e8f9760bb28c522c8ea429c4b130421475388b2a994e64328abe44591c652790cb4f91a5d92643d0724d564d966c9) (k 7 20 0x9119e9b234c920690a52c0aa441eba54992d327697a3ee119e5b51f548a926ebe26ca7a19a64872a85085152551777b1d58138852a184ee4291a3ea915249d48822c8a2309290e5626092150cf219e9b50c1c4c1aea0e99b4e7244c9da6696c1cbf47d2f6c8df13ebf33d9345)))) (k 6 10 0x5751d45cc2b3b59624a9286a2985acb32654e1516d2bc91d4acbb4c92d564a9664f31522aa294524639c7532a5)))))))))
(br 100
(br 102
(br 146 (k 8 15 0x33c5f99f214d42acfa186a53290735d7256c5c6786798c4513d7e1aebf45c0c90a562748d35e6a229861af355f8229f49d294851e55a13a992ecc313645da6ad2c870ab4bf329490fa3c9af351328d26d729f121328e21166521e714698231abcaa27152859484451a6850d342944619267129442ae2529e55a25cab24c9f5cacc2ca396342647b468e23cd453d5c8bf328a88bf309c54a2647910e52a927122e97a6c97a3f432e296a432756a52c721e8f8a899c9d1665f9e48b3045f932252ab31d0a27572609566a19e31d94a9a2e978bf28c8f4e9b34f0c64e53c9f22e83a3f5150d273f854c9da793eab18f2f33d23252bc93b174d847d3e51afcad2ca1689722e6aab1334ad3e5faccc77087333d4f48c9ab2a8ecf439aa69ede42ccaba8af22517e2ccbb2fc8aca9699ab64e227c7b2cca3294c113659ae51a95) (k 8 16 0x832353e59cd427c8b9add4651d54525a4b54a0c26cae2c29b5654b521576da644c2aba6c9c490d868a31d2159475243459eab496af28e87da6645cd42756346e6a4d9c246c8433df645a672b15a4fb1e7a950c238a56ca9792c475c2aca4cc99c7d4330e8a18765514759e957044754a43047f26c553c86214897aacc12ecb345c9f2c851d4565274553485997655d44e33518294d742ccc72fcc1378b37d9173d4ad2427cb3b2aea2749f584506924d13226874a89164e8755946da4a542ccda4e89a589f4b2a9391162a8822bed0750d41a4e1427d3a1c8851eca358927b2db66a2c4fb23f5123ea19f749149a89a62156361a2842ac442a75651d65a30a85594baacb2dbc85998e6f07f2352a599f45f89b1c59e4fa2c9ad067ab9))
(br 138
(br 86 (k 7 16 0x43c30d53494bc55686a4a7a9d8fb47d554f48fd268a23475d488fdb53dc088b27d728ec849da1e5f93b48dae2a65e186bf35e4f2b246484bf938b727d2130e0e424d327ab5a429f15134e7aa5c8e3e11696a54b90c261cf52597b1ccd9264cd4550549b398615353e4a8fa474549d6953555525414ce4229ea0ae5332a6b1a3ea7ace99d165f17) (br 82 (k 7 12 0xda50e5a4bd2726cab2ce3a0f64fd769246a544fa36a08dac689aa69c4a6a8296ada256839672d5152a59cbf52d999a84693b35517222966d0fe93a5a95aa827d46a59b4bf27692b9097aea5fd758e4e90f49d2f958958b8a3151aea5a95b881493b911668ba52a69c5525448b2758d5369325) (k 8 19 0x14d3497eb6a12a91354f89f49e5627d214be2eb903286ab6d253ebcaaa92851ae4ab2fd1689382449513896527f222aaa1d4d7727eda1ec9f594b1d1692384bb15d92aab212daa90b72a5699daba90a4ab6a671709127cba16972b289f596da27d65aed24a582d13e625a96652122a12b9b6cd53a05c9767f2dca9aed54a2aa2b2aaa485554f9213ddb459d2152eda27ebb4936867aa49d28cbf2ed232dc109bdddc7722e6a43d079098e959ecb595691eb43ec694266a1fcb75c4cf3848a2ea7c2cca32e4ab8396e5f98e2dd556fd4c3866a63cbe7a09fb6aab2b41c95a2f254f65a4848fa1e97a373d8ea54b6a4a2e516548b72cc45ea29aa429911f25cd74f94645d6e45d6654917d68b32a4b9be92f96c9496aca2cd1792de51d4a8b92a410e31b7d1f114b93853e5196621c9746d6e54a567a8d)))
(br 142 (k 8 16 0x43d1f25cb79aa7c32b3250cf6226da49543b088f8aaa1dbe1592f3549c7f386569517e84a4e12a2c93eb725c4ac9e4b0348426a9f3e8da5b4651c32b4aa433d0d31c4e14f89f5b8b731ce15f8b731c34d8e6bcac95c865e4ad259398140c9ec861e2544a8bf92d745553d4cd2ac290b2b2ae3ead0fb47e6a35c9ac7cfe4d92b26d4393a261869f24f032cc9aabac71470aa1e8f3611c6a2bc8ab21c6344a564a2072f49c92a26616571f43d5aa5) (br 86 (br 158 (k 6 11 0x31cb34ac24c9f2ad4d879131735d63899c1d4750d3b1419dc7d0f908b9104e1a48d71fc8f1870f4be5725) (br 146 (k 8 15 0x45d031568b2cc27d0f4ecc39588b2542a5872b9390f8187b5054753c9f63a3ebf2ca4e84d9a65ba7ca28faa9306ab8ca958b8bf2a29f2de0640e564ec8ba7669a4ea508fdc7363a90e5451f8ba7699d158f2f043a9b5d63870a8aa931e9249cc7958b721c5f5bd2f53d0f81d2c97815c93a8aca9f22e95cbdae16e70cbd4f3584fa06d72fcfa45d2f5bc34c6b24cab4fb5c7dc588ba12c74ad1e2ae53e5ea3a83178fc4c939a64f9661d552276a1889a0a5ab2e242874d4eb42c6a5ab2e6463599535914eb4369b689513a6c954190bf4593e21566275527dd4845b7ab1a5a52469e44eb8d3222c8f2969a7a124e31d2769a24a3a3e93b668a28cb32a44ba4e8ba2c4fb4d2d7081f516698f2a4a2445c856392a752757321) (k 6 13 0x16152b2a3a8b8d868a4a98356d4daac5c93971978a8c5d09aab1c8bc849394b8196690d0c2c2aad9d2144dae5551360e2e2564f2b2aa4aacac297240cc72cef307))) (br 150 (k 5 10 0x89117448632fce1389145190e9797f5d1032cd17136a2bc8df448713a9b295) (br 166 (k 5 8 0x22cb92cc4e89d1c722bf16663a0643d2741d610ea949c5534b071548b91c69313) (k 8 20 0x45d032fd4b09a94903364c1a2a5494cd412aa91d4911869220ac2286479675158d0934d8d25ea4aa49115659984699d4e22ea5561d63176613649128c8b34d121d4545872aac6519a6895c881cbc59a074b10384982bf3e8b325443424d3212609a67d26d7481a5e08f599c48951851a24b9b8b3a28d2f9a8a8a529add444d152a5956154863922459a64798254cbc6fd2cbcac238912a3aea342fc978187f234d34f91321d161e5132fc3c9f5529d)))))))
(br 103
(br 102 (br 92 (k 7 13 0x11f48d2f49d252324d63e35c9143e4b17085133354951690cac24e7ed3d651cd1649cfd2c8ab3185590a3f91699244a136c0c4b9260b237134fd4c9424db1c4e8fd3488a3a84d4657926c7f3f5329507d43d174ad253d8ba4654f47d2b3f5329f) (br 99 (k 6 12 0x11d07926c714a83a9c459255324884aa652992a7a24448c9e3250d3d4647150a9c3f4a7868b246542b1) (k 8 17 0xe11fcb28c892950e13f4754aa9c0ee86a3b192554e9909522d4e9b0d29d2321361a495194bc92c752aa525e4ae3a0cb0d4ad0334a7aa10954e5754a4388fe7e8fa94c0e7a5163240ca322ca727e4a43c9f24a4967b2ba49190e24ea5445a9c8ca94256329ea4a9f9a93d09f34933259089acad39146d711b4adc231852c6dfb4713e5294227c9d22ca128d2aa4a4b1f24a5294253c9e1abf13a274a14b6424f8a0a3b1f2772786893c3e062728ec3582ab052a7e5614e7d2862e9088da6691a574708b8ea732745e1ac309ab5d7f51e92106724c845d0ad31391e4834298c5526c42a95422924ccd4a12c826ef2508b234a930d328165799c9330d28aa13e8a4a2c27e1a45a074508329d0d4fcd41b4ca50a9632b1))) (br 92 (k 8 17 0x9f1d43a8cb1c53e3b9e45493ebf1ad32d353d87b3a87bc48c70eb354865eb289b4f85490a5ba744d1f48a4ad0f27dc24ac9f2433d1f52d3487d4ca542fc951125dae8da4bc7d8a827d7f254e854afe9a18e9592a5fc965a58a941325899c4b94e93a0c4cb5d163b8458da691769240e6a3ed4319d8e5492323f2f49caab0ab0af24bc5da1a2a37d33163239ec8490d24a92329ec0c1bf891348fac6aac2a868a89f9e92fa4cd52a1624a8ee54865454954fc844c8fb97a6693a32a1c0c1629540d064f933354e9031f6539166fa7c81a0d4a47c8fa5a9dd551b49ca950c27d2f645552c63f3d14397a4e8cc0cfafd) (br 88 (k 8 18 0x9f40d2128412e93cacb740e329504ca0d493a9955b48a1a44cc7445b2883429499a9495e51d4e4592244ecd439a3a579164b93a9b23a45cc71918226d2e5793ab713a43ac625dae25e56a94ac3431c958c94222c9d13ea90fa26a86538891a55b6995285232248f235d52c124e2571746d276993654a8c6b92a538a725a3ab786a944bcfb46d2d90aba47d43604414766a1852967290a8aa1a6a4e6671f2872d075a3ac625d3f1b13b4ce5aabc0c25545a3a3f231794ccea5e5334188b4b673278689ca6a5753594952950a9244414a8aa9a9649c929819299a9f67a25452a730d40e32fd) (k 8 15 0x27a3a84a3c90a369634ad522dcaf30ca94ec3412b2b47d1750a7a1f53d92c545552a4e955448fa1f53e1f69994e951f522fd2068690d5f892afcfd43552558fd2bca7638914e56ea524a9a92a23295206a10d6439032a5462a57e1072f1f51d4b52b255284663abf1753d0caa31752fc891353d274f613ac89ef12384b6b02a2882d720eca4651f23e8758cdf2753d8ea54594a4d051d518572cf1d4a84ab5d1d09a4ea0d7ea586881a6a9ea547d26aa29064a94a294956bc3519475fac1))))
(br 112
(br 139 (k 8 17 0x30cc112d979274b6262e4b32ec5cb0497b0d5b2518e952753522615aa72dd826c9762855925b136388f61c349a94a5996e6993921a79ac8b71dc2856e4d906619324b572c73044fb4e5e0b99ca8e60b1c30672d34ce2631cbb34c5da748d244ad908b314ec128e4f94a2852e4eadcad4ab744ad1e27e1a50853c654914e4fc344694add1f4a15d86312a50a1c21d2a3795d5324ca523425d2a5093a57c6f478a551a7d66047c3c474353e3ba9ca113a50acd861474aa0645966a741d8221a1768b4924b7925b3924a99151a2a5ad956b344bd8e4ed334d5ba4acbb47d3a0dac7374b72752b15) (br 135 (k 7 16 0xa72fc91abe97aaa8a897b04bf2e4ab9aa54554a52b453c94cda5a723742ecb96ea751d364a524acd9a8cd19b35a4a7c09794e95a7c7b6597661ab64a8e8bb1865dab45f8eeb96e8dd2c72566c84475825d9b26597303050c8f97d2461c855a2962aa9) (br 131 (k 8 17 0x46a9ac7364c10a991aab06ca54a7284ce51a7d6663850acd214d58660b3490a6a9d053a9b494e5792c9b24c88fb2cb923cc130c66acc47d2f659565b9662bd86669a72192ab4569723052a2e4a1294cd4f842672b71ec9330c670de459864ca42668a147c995c94e9f18253a0c4998653a458e126c12e4cd182cb81b740669569f51d4fa5cee4a9ea860a566a7c7f53c55986a3c86669a84fac6b7cce320af31d3e3dcecab16665983478f89120c9d96e61ab64f0d0b934cd9908aed54a92e4aaa9aa563a6b15) (br 143 (k 8 19 0x9aa5691a7697956c12ecd310d43b2c2eca52cd9a5c8cd698ad2a4b90aac854552e4a4719ca59768765a7c5c9154854949490ab442676af48d96484b35d865942bb2cd9a9714b929f6848a94d521b292b4d63a2135725c65a36abd1c32e8f774f9216244a89eabae2c3a7d1d13ecda3b5f11d0ce27a7e8e6fb59354acf624b270cb46d2e3b9a75ad1d295355ed1ba3a7e76276b5c349f14ab32a43d93f494855611b4f91654cd46e99b211f6a7cae5ebf0a53365e91955435211479aa42a189f24e7697a476b272a2e8cb5e5495a42a2e1d3215e529532310e54cbc7b298a52d6528f6c1308334a94c8c29f48e9e19b2f4ed23998cd2349f4744f8f68ecec66cbd2392891926a4a84a929612c7) (br 147 (k 8 19 0x959526597259d7c919fc5997265d3c5fcfe3369ec30a91f90e23b0d2a535af8cb5cc32ea634a3b252a68ede5330fd349358eaac61c5343ade4596f50e66a798c475566fa392521aa4a6a909527b4ce76125514854588b90ab4b9102a119a6cacc3f51b56aa58623a92c853597afc97a9e2b4a161863d66c353a3c5997265986152bd9668730d7e970ad928dd2449d29469986ad868cb4a89590886822c94a7265a68dab49d294fd45552475399a8a736606b718259972544c1998b345848a8e95a94cd928afa8e48add234ae9e538dd13250b3586c7) (k 8 19 0x19a5cbec295824895a5093a6c8a1669724954f23d961ec8f518c31357e8854d6369ca2abf23d172b0ad2ecaf438b9b392b4968f2114756a2a15661afc8f7eaa424a8ab0cb932cd32aa5464a8a93d52e3a52afe5614f5fcacfb9a857c951d0eefb46e429f132459f70326a3ed259084f4b97e94ac136606b70994950957c4f17c20d4e294c24586b92a129f4ec4f9bc3f4a557abe4fa4c4f91a66b0e561872b9985d9725494a29ca566a7c2553ebf89818e1a52abd5f9192b4744d9335092a60b7452e4a9991636a6a11f2546a8a96a2aa511a6094a555134c93d52586fd17661b365e24aa196f470cb4f9863f5611fa52d55352352506f30d42dd3365f2b0de2793e5b8dd14b554f47eaa72d494cd97c4c12a529826f3365e3dc0e9ec7))))))
(br 97
(br 102 (k 8 15 0x5f4cd2b27c25cfe4f9472ed2b5252527e6a13294c94a146895a725da3cbf91e9f8cc5c95aa623d66908869fd213b91d10ec7aeea3dfc6f10648d1e37dbca693294d3d8e14e9592e7f27214a9795a3e2f2709f20c92a7aad2c58f2f0b3294ad17c6f166a7a78b1a449da2e8cce44958e408eebb24ead4791731e5e2cd2121aa997f8ba5f1913252cd4ad4fc1c4d4a595a4253d251458e8fda3a7256c348c93986d2492aea52cac8689d59cd49aa4a4ec864e7dafc92a6a11aa71fc3f95643afc338620fe851c53a8da5c3791949eeed3935467368f599274d5198b8a112ba5a929ca8a9ec646e9194c94b352b53f0f) (br 108 (k 7 16 0x93acd2125691853b2e29c8a49a764e10a92a760e59cb18bc34b94540551166a5b9a53e215351943eab245599161e5951152510e552ca8540834a3b350bf23cdf59957271355993e559c44be3ab74c89d4689391a994889aaaa8aa7c55a2c8b8a2b35c9212325bacc2050d2366b7522c550ab5558b746f8479726f96f172a65eac859b74b92a562a5) (br 110 (br 139 (k 6 12 0x4648d24e5ba329aa1caea4a304c79a96e93cbc11eb32ee6a8684097735ba88f4588f22caa2dd0d22d4a22ca5154b7aaac42de2aaa8b12766a9385ca7cbb49c5a53b352b64b21) (k 8 16 0x5ca530f41d334bc5ca329da666fa0e9929421d7713534a329787935a38bf9394b20d232ae2bd0e8ca6b2f26a555356fd1c97d3ca71be65a5f0f09aa329d97afd3f2b13a4889d2244556a4a5889d1e66a1630f2bc15f5523515a18b12e66a93c1cdf45897a76919beb73f49da53354f893a84ef212321332b2449c932ad2c4a55f88f538871bc8da9e93ddc9592b93e9c4b94f9b63c29e861f89729d27ab8a7bfd4c9a86961ce293d1e1e12e4f8ae52e4e25cbf52eae4d48d49e8f2b24eab92ea3c3c90c6dbeb313b18d4d4f96653891cbcfb24297c1ca7a5f27568b91e532264ad29d8226483a4f1510b751275250b65133555087da0e7920e2ab2bc3a472f52b1c0a558a9cc714abf9389194b4b5654f26695afd216f92d49c52ac52513a58c860f0d)) (k 8 14 0x40cbd3d92a3aad0979f47929e4a56a9437c8f4e95a49d4f24e91a9e52b7e9651d079ec342de4e97bf45285fa25594e50924e87c755a1bcaf08f6389d3789d14ea55fc9c1572d49e9e23460e4e43dbd1e57c1c568a52b48d478bf17868ad0b23e95a2ccc78cc9c5498f2f1428cb7dfab113e6387d4b45b9169d9789f5f86b1079da2e289e454afc4ad359797ea58a8bf09f46c8441cb731e5ec188d176424857f2518e8acf46149793f7163a2e90cb55a1dca92acb7123979f6c718e1532b0855d56545517214d5195f96f2702715c9f31c1bca95f9072755c295166393e4c8a34728e63cbc58a4297cee5691b7dfab9))))
(br 85
(br 91 (k 6 15 0x4862ad716669bf4ad15a81afc12744d2f5fc74911d53a5ca2a528b356b64869664a886967275f976dd15925e40c4dba214fd234a5869523f48d59a06c1) (br 74 (k 5 11 0x3f5195248fa069391f40c4ec9cc6dd135465272349b2cdba86b642349b86a3a59b5cb9) (br 66 (k 5 12 0x18c9f34c8d508a18c820e3335285211271fae6a3c34fa34d5acd2fc21eb340d9ab91a6fd) (br 42 (k 6 20 0x40cb2d246ea924e942102cd96acb1709f40e32a483ca7c9735d72043a2c6d9ca8ecd2bcd32fcc12edba46a3a4e8df49dfb35049d2f6e9bebf35cd390a2f55514a9) (k 7 16 0x364b2c8456d2426dba3e91a4e95a1f6dd1369d284b9234ad96c5c29d07669ae6997f0d0cd819024fa92136dd1f48d23246cb4ad8ba1b852a423ac1364b92ec8fa4ebf6e8538ba9f40cb30a73ac3456e323aa7a7d13e97a4e8394edd20659ae43a8959a176dd4e91f37d277ecd422cb36e8c134dfa56d54029e32591061a750ea20d253d1193aa7a7d2e4a1669fa13ed326c8d3f55b45)))))
(br 88
(br 126
(br 111 (k 7 14 0x9d95295594755145ccd4a292b27d1d4292f49d1f0de4b94246952872de11ea9c8d2f49d0f5f2da1bca1aaa32994a8a13a94ac708cdd585556564f66add12a0a3a1e5695979274cd2f9084a94b2f639525996ebf) (k 8 16 0x914fafc4ad215f96ed33340d24aa7c7da8265a1c4ca829395852a6b2b50e0615a5f20ca732c4aa8ab99185050e49cad392569cc7486ace50c8e26264574b92144cabe9dd3e562e6875515a5ccf40b94ca5295334a5aec654197b1c256b5c8d4f65822d0e53e8ecb2cc339ba4cae55710ebb4f848eaea3a7da6334af4b9471354853e59b74c134c4adba9091654cbd7e1554a95a5ca647b1294d5329f23256a7a264635ca272f0871d5292eab28ea99aec8d3b0f61c955435354cdac9e95f4a53e9da474f08f5ac7b9d87b5fc3f23d3e51d5791bed8f1f10d4d4a92dd2f5f99a8f88b1e4c125e95d3ca75058f27))
(br 110
(br 74 (k 7 19 0x20e632349b29c5786f93253abc6d1cc8b10e9d9a90729e329393625eaf1b47322d1acb2cc475824e92eb708d26dbe8395e5b8872dd96bb232939364d4734691950c8d26d7659b644b87b97837c998fa1e97cd44ad136f94f274650e4f96ebf) (k 8 19 0x8b96e81066c5d3d8c96e45da69f22e8b1a66682cb651920ea7a3e6d868899085fcbd3b24d17818a38ce2660e2661e59c8f6f96e53b2c499063aae41bd1e3d9965190753b3423d3a5d92e5bafc8bb4d3e34ccd3050314754d965f99a69a7c699826fc5c6fa2e93458479831729cdf2fc2fd1e519be9f1729311ab71a68797e609956735036ea469a74d2b68bf5c89f66a3a1265bacd170cda391fb19278ec34659725fc0cca47c874a46698245c5c8ba3e5fa4f0d1194fa2f033ad948f8cb2e4bf2dc9b34d3e21c9323c5d1f5660d343d1c69a7d174585f96e4d9a69f13e8ba2cea34c93053b2cbf9a9a62fcd395a7d17304ab5510737e6a8b8bf868b92bcbf8188f28cdf1beb7598cd34d16a5))
(br 102 (br 154 (k 6 11 0x9f22c53c5cb30c735e2e43d269783d9d4994fae44ad3e1ae699069f14eb322d2f8c9294667a7d1066594e53c5994f1754c53d1c9a0b3396248bc64fb0d) (br 82 (k 6 10 0x831348a51441134db1920431e9a5151914e7b23d42ae89b490a18c89227da6272494d8f30d11f86ada14f45a49b2ad) (br 162 (br 58 (k 4 8 0xfa569a69f4f52111631831c64d34fc34c7) (k 8 20 0x86972b090f2b6932720635a455346d8b883ccd6b14eadc5e1aa488b306ba2641e27cc72cc561766bc5d0749c8bc7d0f23c6429d164f89f59b4c8ba823794e3ea6c32a7a45d5d8ca342b51963897e16060db192e62e614c11b4229f4998696190847c5d4fa48148c9a64686d234cab49821524e18c998c9a6464b9468945c95d8c8ba284a716a3aa691a29286c9c2662e91c648ba428d23e97b4c6593269a7c8a351179392326653d24459826d0ba8ec36322928cc5c4fa3f0d6985c8cb854851a85)) (k 7 17 0x8b29a9dc5c81524c731222e330d2e4868b996a3a14d9ca5e99ab29ea3b850b9a6d247da2ec2b6ad2c363248d2fa191f4bd2729d0709fa6a1b176984b5738546895a2ed34672a851a646856d252d09f5b65ab9328d3234b99ea3a51d2365583292a0c5c998684fae456a7b49434eb65)))) (br 134 (k 8 20 0x2cd52a528caf214d28ce5495e9511ead1124c96ea39474ad1d10491328a72dcea23254934a11050a1051d29e6a224a125a4d16f1329d4a2249909f968ce57adc57aa52a052d448b4b4c7270b24c9128d27c89a92b756b1c9a87b26454a3c8b8c71f27caf4a8953e91f27caf5285f26d1f56aec0852b32a6a4288d2a420c8d16b0251539208a93ea3ad74a8bca3220a9211e8faa5392692ad75288d56b0443952568d74652a4f8ad5bafc9d15e468529bc9d16744c835293a9f8b8c70deb722c31cb35295aa716e45afe4e1135693a9f24c226ad639831748e3e57d1f2be0ed309b14e89ab49d5b92a12345c978f91e5793e952b57649cd711949cd7438de4fa557ed90874f97e2bc9fa3848c938fa346993e5bab58e4cca3c7e0e2fd07132b70755691e5fa9e4ecb) (k 8 16 0xfa9f2cd0348424e5bb2e32ac97684982952842243ed0e46a56322ecbf34d42a524e8f89b34c81a430750d2b11341ebe27d0e2e4bb364d38b8a59ddb65a2fcb934cd9036a663a956541726d2565aa514a8eb2b5db08615a693cac93c84226b730527272afa8ed38b89dc9cd39591790cb6aa43c428d9486aab0cb69a2c26c92a2c8db1754cb340d2120690d0c47d2344d5363a4281c768a31d0325f2b4845f91e35e9e83a5f2d9ea92ad)))))
(br 110 (k 8 17 0x951f689a465f9be9f125a394f29f8348c4f942aaa4248533b3897a7d1e262a66f34c50a8647a929088ca6533b3c8e5e2774f55d2324a8e8879187752e67477d896a5e908a1aa9d42665e96a42ad0a12e4de8484acedf64ca7cae92a9aa4250aee0e2664ca4a7551c9aa431d13225c9969a5aad93b1c48d1b6084a98290c8c35a4333246b3a8f136397e495334860e28e751824a94a50c7452ce64f0d053cdfa3a762ba82671824692a4d50d529431d2b64e7dacc2329f1fe26438a12b58f9089f9791521a89d5547069d4a123690ab6ce41e555456b284ab456a129928297a8e568aba9ea0a66a3c4c69cbc4da553ea5638236428c93351d4f898a15565ec71dd72247135652f13389a4297a8497ab576ad835a7c8123cb3434bb6c895227472264ace484aed8317) (k 8 17 0x699b48d2244b5ae65955638d727d4a46c549d0145f68993295234a56b89f2269928efb639a665bf428f174d4811ae96a550331cbb12b1d52826a7b4510454954516a69905da244db6b02811331d0c0a54a34f5136b8df53d0745d815da3a8d27a4c9028e91a85012d445fa2651935ae12b4b28576a50a512b1d6fa0e9d86849e062961a9a966d734c9d7eb041172665e89b1e4a9e83aa2e848957d8af46b1d21969fa5f8bc903aaa872526509658c711a5393236c851769ab4ae8b34840bf8e8bfa3c94a793a9e46dbe8bc353a11d2447527d7e2a51a2750b0d4c9728a925132264db0d25e9f24a96a1b171134bd4b1aebf92a7a4690786c0c2664e8da0e8bacd5a1772545435e4ab92b54ad9)))))))))
  · exact (br 96
(br 144
(br 84
(br 139 (k 6 13 0x12755d7b1764992e65dad1109925cc324ca365ad655977431865395651af6b58a1e24c35dd4c88af628d4331ed6274bd4b55763163a2a462f5613767e4b6922af3524d115bd2359e7a4d6871b) (br 97 (k 8 19 0x21c810e2890e2349021a5c2589329d1123490e4c9424517a551121c53a5085a12f5e96270a0c7f95c7a75132852544c8a75e93421d62c4ab23490222ca104a8aa257a2877d709535a5321d4811a495ac4994e9f42843fa2497a1d7a12c511e5024c83d145c26d25ea98ca9d48710e8154cab9a84aac6b251d354bdc32d28e978349426d0d238a766aac902b92ca50cb91576155d699acf4368509b5492653a284fb11) (k 8 17 0x16516255d644e66a7fa46bd2869cb85111395866ab1aca95aa61775791a8e2933d8884b17c872ac62a3c9325c7097a3e9baaf1ba88a8c1f4835e926cbb5a2c98a8e1d55e518bd659234469f870abac9353fd2349d7a55d3920dc22573955c43956479264b8bd3747d579460fabd24ce165dad177929eb2947a986b96723ac9234f5aa2f4708fa5e9016ea7a8b9aa2253063588f60ff6a98d021ab2f48d0e25a9eb54ea0fa2892a42ac45ac8b40a1c4e90eb5b54759a92f26289a7a4e69f3526acb35c4190e51a3622d966bac4a9a7295a3691a5edd5e96b131bc94962cafb5c8d5314bb5d1cff26b3911665947a5a6295cbdc24d4b188a9cc6a4e8a8709ab795aefa268dab6858a96cb35d7a0fa5e9ab7953d534467a99)))
(br 98
(k 8 15 0x19eb9156e11442ad1659a64d5222a3a6a558751e4b9a09623e8445566aa045cacd322648dae5498b9432e2b15acf422c9945d3b8d0a0a26ab2bca105f244d74cad51626497939a5a8689aacb916aaf35d022bc67ad4a1639492e4b545d671d16670902555495a4a12d2509e5162cc8111d9cad2a48f28ba08224b940aad71144e15a91d13417c41559765ca746313a771414ea3ab34cdb4274b923ab52cede38489464b9d28b3c988b1f4b5429772d)
(br 147
(br 139 (k 5 10 0xbb4f57b0b12649728d96559315dd0cbd94655d8c6e97753) (br 146 (k 6 15 0xb4af57d5b4dd45b56c9e2d7b2eca09c213b7d2f56d4f6caa98dd88969224b99a9655868f4b17d445b363e82a9951a3a5f4326a4d6a652e8f132926eae22db4b53d53a09ff2b) (br 90 (k 6 11 0x14927a1e4894e57b412729e973711395ed945ea6422ca32ad7a2249d3ea7a6eac45257a6eb845268697a731d) (k 8 20 0x2f511384959234d55351d16374bd228a5a871d3753d299692248ece4fa4454732ce14cd3c599aa4a97a1193556f5eafa9ed5cb6a3b39444a5cbd1613a8ea7a8b2f42726aaf517471541a1474ea3a9e9aa8b31c2ce8e2aaf43629689a56a1ada9d4753d354979aaa18aabd148bd2feab99697a2c6e292a18aabd228a5a72a1c74a6264b4a2a91a6abd256a1df51d2aea1cf4fa52c7b28688a732b17a45aecdf41))))
(br 112
(br 94 (k 7 13 0x5a6daa9a3e791a44bd4e6b94644d9626ab4a3d3147d568d8cb244ac9129d2d454d6947a3e98aaca3a593ca19568d8a72aca3a58f41dc44a1c8332d3a3f956578bab1a892754e51aec45d231874114e5a9225193a69bc98d2249d0e449ac897d0633150fa4887d495415186198e8f35d6a22c5528c795648c9f4b5538a757871194b5504a0c653b39) (k 8 20 0xbb46ccb16a194491a49ca829922421d764794e5596b6d12e9ca2bbd106538524548526913ad4e88c93244a771a35d6f52d15be8496965d92e8a906badf46d3e89332cc32bc5d92eb12d4a36e8591a4539864e91b519135596b6f19e97246659178daee5a52c88a4749293552d2a4d8c2d692a3c6c9ca37138ea2c264ab1123886aa7644512d53abe8a5a2b7d2d4fa16b494e63a2564b8f6a72e429e964ba2aa312e4eb2dba1175194e5596b6f6944e8eb932165a810b9b6a3e1baa3172b52c4a72791d0c81f696a32c4b529c7a29c7d2c49d4750a3747d4b8dd2751d8aa5425d86a0a2e2a74f5dc4bd8d131eccf29645a1d462745ca5d6a23a854e5154b55e52d2d27562c7))
(br 140 (k 7 14 0xca840966c35599e8b87d174dd2756335162b792e5dd6455a364b8a745d0a4d4ab45d769cb542ed394e9592e8dab6a641729d4b89d5da7236939b6d048d9474bca1cd4a1d067255d3928a9ad0d2b46d76bd0accfd399788faf68315) (br 154 (br 42 (k 5 7 0x14b1ed1b10263b3c59aac53d412787a9caf4dbb26b78891e91d4f50b17) (br 63 (k 5 8 0x891562ad4e811dc3cad2449419c976bd2b213cf2448199c9768b10a48d7717) (br 35 (k 6 12 0x13a691e489214bb2e45ea3a19503390f236849da48916279278a135ccf32c93116a72ce72578b34288945c851dcb32c4af2857663) (br 28 (k 6 10 0x2ad7689214591e44ea9642d64b917a8e9bb3904ea25591e49e1e8b12aca12757653d174950a274dd4767263) (k 8 20 0x1968b2f4c712e2c6d242a24590bdb49e4476dec992d5b51d4295346d76a58bd33d17cba875912f1e57a63889165033918eb90bd2cef6919965e44331c50956599624f64cbb214970eab2a03b91410da57de41951696c98875d92f991764292f893c89d474492f44b90aa893a8e9a6b2156bb29e5d8334b25c58a1512142bd374418b29d286a0acb1d2be72632f69198e6592d0829d4744ea3a69126b22acbb52c971628512eac90a567322f6d27144844a0c4e9bba1286b2c74af1ba599c9720f0ba91a9e0a72ecab2f4b334ded23162cb1249199659966d225a5eac5011069dac88e9ba752f49d9c9721d0619265599e8b97a1d565407722f34b2ec97cc8a125f12633c92d5b51d2f6b21d5019c9722b))))) (br 63 (k 7 12 0x9e92b495bb11296a0c74a9a2695a362b32f50525a5976bd354889aa5f4409772da09392de9ce1c7d265418e8ee2acbb8b94b2bc55942bb4e57b430dd88a3a52cbb5e9112968fd04c3932a0c7477123a59769caf6876d) (k 8 17 0x2c5113551d0af8da5655a5c55a376f1322f959474b4c458648e9e1e49957d2c5aaf29296d32e833912e265665e9563baec9ea2a9c8a4a72812d28b2563a476ca3a96950d492923c9134b64c44e9450d12a4aed151595263aa0ce57a274158ae419a40f4bb5ea82b29e496a242f52da8a7b49588aca8669142579e4b96a8cf474a0a5e8ea5a6917a96a3a6a99e7912f5ea3a8945c8ba3a96d24b919e958ee2bca35e98e8bd0f2e505715948da5f1d12f279768aaf4a0ab22063a112bb52c8ea82a2ce57b4322ea1b57121734151c8dc74a7c5c61857af56a5664a2ee2f43bd825d15449729ca048e9a475292544f2449491e94bc99769caf6da71))))))))
(br 139
(br 158
(br 136 (k 6 12 0x204ab95b53cab57e8ac08c0ccc6bc6d23bdaa4bd8ba65a9f510a9c0976174cb53ea3430a152579264b943882204bea83492e88152562c50c9abade99aa335) (br 128 (k 7 14 0xb52e2a69895a5495e9aa2a8c751095428772552e1e5774306d6a4bd255323c8591b4bd25592a49732712e42a625855793c2c5e8f22ed434ad0b146cb5ed4f64865b24bd25aca5949fd35265c54d50e46a9312e497a528dd2f6b229f8b4cd925c92ba49334aea335) (k 8 14 0xb4c945c94357d6555ed3351438edd45cad32d0c54cc549a9351b4a1af4adb6a6e966d259571534b124c96ad2a516140ae255d6fc4af267ed335548bd5c46d2a493152bcb32c6a2a8108ab1a8329f322a6d2a524ea198b234ccc455d8958616a195f9a92b29aa7aa4939fca7a4fa557d0b0bd65ab74329f3598b24abadeafa168aa5a4fd5742ca1aaf692beabcb662a2d64acad2142bd648da2c88da66b9e445eb2d4f5492b53e6a2e25ec952d2a7154d68351127b0927aba5e92a3a9a861a9c651dc2f90e61a3cbc8ee5914624ca3478eed70bb548a385acd9349)))
(br 151
(k 8 16 0x4ad6b46ccb17a369598ea9a96d54708c346e5a5ea9a510cb4990e372e4998a6d8d8b12d33dc2af98ad7ad98b5fd97b586798aafd8d5367c8730d562a2c3146d72a25566a88a9caacb63665dbc2751da8b1a5474a5be8a9694d223454b7262324cab2649c31d2634d2328da4b2dc0a1456afa5e935a68b299731564e140511a29451314fe6aa2af4a29b467e62aca934dc0832eaaadb8455996a69871996aa456d8b3f931445525ad9b54d2528263d6ccb4adc2224992a58b1519e1ec3da8cd714d45a4ccf2fed785ec7ad95b35ccfddb5618e43d6c8fcd8cf95a98b1456f2ecf55845a66218988fa775198f5b2b68aaaf7309351d0d9727)
(br 88
(br 150 (k 7 17 0x42ca955d2b245275d46a893d253fb88a9624c929264dd69a42d51accc42935732d25ac9894c4c3a69aa4ce6b190a548d5359d75464895645918e925245918f0a2b3694666a46d8e55d1b62452d2552e129a625b92a691a57495a462de533ba8c9624812570616359d3f85aa665a4695976ada674926b79c88c097749255514d6b341) (k 8 17 0x64ab263d145521492a549ae6419349989c28092b752d2ccb02a285d85154b13452d2855445487d9aa9381c896a4d5412bea4cc523b3898c646956449d4342e6288a33492329514998dc6eb4d16ab387ab4aa22553556e7464d6fa293549531c0aa20fa5daaa64cc519ba9751e87097d9310ba52676f2ed5b8d0516578d4fd278ca4a166825055528b8d9a9355075a56a7446662a0a6a918e113543987195d8c6a9b3511731264c22b298cd523205012cecf90319549234d64ebd0bb99a7e9396918477177279893348d27808972ed279288dd14b4d64b4d9cd2a8a4195f5e533524e1686ceace066a50d2763498dd622dd))
(br 81
(br 147 (k 6 11 0x11155c624b9ada17452174150caab1288898d6d3350d7651579445162ed431ef3655831e62bcaab5b5cd436592d56d4940453551adabea7cc61775) (k 8 19 0x536936335d4f4c485abe70a8a88c6ca6a9e8cc748ea334150cb19aeb9a36afa87351435851b4391b6bac7331c26396f556ee54d254fcb2a1f8e2ab314753f4d52da791525d6f554b9b188b1ecbb2863dc6daf590adad6612a45aa5d45456c61ecbb46d156b84ea2ae12250fbb04ea2ae12b2bba2565287c743838489b3aa49adbc97456c6565554d53f4752d4969e2ec9695aa9455afad07b58d9b32cab99a168d9674b525a9a7f9f26a55d53b794faa9725dc8da22c3ccd5753d53b3e441aae12c30b2b6afd5e624c60288a82a184ecce322a3314654150e3a53cbb4ccd75567e196e11af192630b969414c53f15157dbd9891e17b3154d41859674f0bb70aa2cda32b5b5d4392dd40bd85cc69ea99118d94f8e90b58d1da092535d55a18b99f854d3e5b83))
(br 74
(br 186 (k 6 12 0x524991762ec9d3e92742c8b25cbb5991d46542177611bdae3711995ad6859962cd77a30a18c9c288a1492ac658e828e8e199a464665b6f) (br 193 (k 4 13 0x14558d51505114552546d1d48d274b53f) (k 8 20 0x30c8b0dc6731cbb0a73e8c347897a192b42d666b9763312d548a135cc32ce2a46d762ecb34b8970e88b42cbb46ede48ce1428bb5ca1ca78c94052350511455254752d288a90e8e14052d205114750a4d523b791d2852d5c93c99a828aa368ea465445ea3a4ad1ba2b1a5e56fb4aa24f1aa4097acea3ac6941a8a766a2a6c3a83494ad1996d9ca28cb48cace066a92a3a405194974a4d51d4971a495278a9494951996eec5e8c92f68a8eb1a4d51db48a98aa5a504275a1b4b033520288c8d1d454a0a332db3eb4444fa445ae509115993546d1d28a8aaa2a9ccd234b6cf9f31a80a5a8a98b25cc329ecb2039d2151e2f52d2b6f25bc852a4bb6b953599425c93346d1d48d2d18b57e5691a3699cd6cf91)))
(br 186 (k 6 13 0x2936f17b892142a32b5cd0b98a86a0a3a50c8f999415265a50e4628b7128299a86812874928670af6b287) (br 46 (k 7 16 0x1452d4854755123b154b43751dc09492f68a1dc812ce5a55e2a2748551499c54456932dac84eaed6f0c24be055921515179a4b0b2de48bd3751d53491d1485a4f1508b1dcc72ce92c2cb776565a5664674743b966accb515d697f0a76b24693a662f9ec672571bcf885455514b422c912643f5da2a4292e0fc42d4e4992e50c6c9ec3915d0933a9d9f22872368ea46969234b6b383) (br 193 (k 5 10 0x287312631b474a0cb52328a8da46a7a829f91531b5198a3a55d4f5553f515715065b59) (br 200 (k 8 16 0x11d40545545151521fcab8a92e46d766915b298f648d1eb595b4ae364f15659e1c80a2291a675315392953b0a368898d225a12931540776262b0a8288a02692ae91e1d53b38a2a2aad0fb4d4b49ab751d28a54a2abd4392d4748daf42ed5a8e9ba4557a870b88f2ccd72844051134b0ea9e7c3862a80eec96a465450134aa76712d3ea3a6e95a6257a8712896aa48525c568fa8e97b152ec214dd5497a3b98e59956871993522abd1ba96a3a4557a8720854ab4549f488b751d24abd2365392e46d866b97655a1c9f59) (br 67 (br 207 (k 5 12 0x22d76638a655dac5599c95a46999ecb9eeca9dfc4ad234cd613d87b0fed6bfd9c99a471b) (k 8 19 0x132bb2149730296aa4b59028ee4cabafe47a376f4548d8f65ad5750ca4a62bbc6d766b91e4988b2ed864b9334b55625d66250c24285b548b34b95750c70acb1b5d9498a9651c345544a8cb5153c8245e9663b88daec8f24cab25ed64b54da89438e904155313da362369d2b52d374c95d91e4992e19c91872bd2048da2d862df6538496972b7a24a1d3d8e515ae42d6522523598814751155d645e9356ea3a30b355351db491d536a2504a0b852353e5a4ce2a2148ea759926a8ee3470a9e91cb499c5496a9a8e9ba5ee06b3c91ba8e84b986e148d7b968195124eaf32dac9355ed4348f4acc891a57494cd4d54d43c697b3862a132479264b94e63b868bbb1314b5523b966203334c70a07e56a868daecd723c932ac97b59158e93550581454568fa80acaa6d152d476b3ad)) (k 6 11 0x614a924ab4a8a9ab741bd92b099e5594a40ab4a4aa2a0a6a8c852aa4b5708e1295414d5032d2a28ac744771aa296a4962abd)))))))))))
(br 99
(br 154
(br 146 (k 6 13 0xb93693b795243cd64c9172850f27090ad2ab22cd311e692375728ce0452cda564b9467024ee645cb3264a338d095c44bd2f3414c696aca269eda45293a59856a3d7947e2652d46276b339) (br 97 (k 7 14 0x13911c57b8421c6b25666b1a5e9e9eca196c4e51e338f69793925c47b5a2c9e9635ed3da1889a7b81a68a99782b4e27095287376bfc4d2f9ccac259438ea62272a6dfd439597f51c8f97d2ca4aaa988874fc952c5138f955a3aca12a58a27696acb9446669e8a952f62172e111c5d25f39ca8225522bdc28529b892e6f31b) (br 153 (k 8 20 0x2cccb1ec975bd3952d2719b54d6b53543a587612e6b2ce56655b18d8974f4f66594cc9adea5a729386b44d3d28c9cc6c95d2ccb298349ea564ae966593d3d88728d394f54b4bd273786c12e6f358f66590632c7b519662907b3190657966658dc1ac6328c7b438e1405653154a385926796245080dacf6504bda5889ce5439586ece5198d87b659f432a82166652269ea8b41a597a0ca6b20c632f636534e117749e269ea0cb39588728d3d4bcf66112fa5b568d94b4bf36d98c5cbea64e52b4054922695aaa8fb8447316d64e48549c973d92f46cc68b) (k 8 18 0x32d594f498a4f4b14b9ca9ab093923e50a624c766710740f272348ac989c2390a57091cb3c2c1854a4b93a5095a58b16d68b24e29739445611ec62ada3ddad1945e542bdc22858a4b52712d628c68ba7de4604c958559a7a5a70ad225665ace51a974f9c939405314b569ca862ac2ac9c298d3ef28c9f454e7297a8625c97ce54bb5895a5f4b0be43a5c97ce52737843ae49e97ccb20c52e267d0d8c52c53d127a592797a7a6f14865a26974bc97ce5271b86d0db395155124e9ccb48a4e4a32579125693d2d134f4a625f27256a9a16a5ce48899697458b7a974327b2f5855115a42e3a5ece467ae270afa5ed14c341))))
(br 149
(k 7 13 0xc51398ca86709af44ca554b0c7098ab50a570a028cc9449ca6d453d56ce2324aa7096d24e9cd34bd8c943464e149e6216289a7b2729262a4e9796d042a89d588afa74dd2734d8ca7a52d3d4bcb16294d6357d374929ba61ae49d7089e95a4e94ac354c4425d274e68250d395a86797b75139afa86adcf45aeeea9a86afd664b0b)
(br 169
(k 8 16 0x1199798a88c548ca8e85222a3945524774b65f2724e9ca5e808a68c6e15b55f282a398b22d7397c9e4b4b024a93e2e968fd045bd3b76c991f4b6fea1dec70870cbd1150496a23a562470db48fa237b35a861ad8a548e112d2f5c32f5354744488e24a0a2223dec8adb4c545dac97a9e18a93cbd16495194ce835b0c5d0cbfb474b928d1c962a8c9254b56b67d8b58cb54663e47c2c51e23d5b47d4647d73a5c9447a3e9cad64f0b)
(br 159
(k 6 13 0x2969ec951b24a9cc64096a32bc79292957093d629254e6331d2324663b4d15216aa1a67672877f5796bcf933b191b52daf61cbc4954b455397098a56d634e6334123e4e51f5aa830b)
(br 184
(k 6 10 0x14752cc542c9ca968ea3e5a4cb98d0425aee57a72b51313893170952c316398a3f4f2969789e9ac952c56a24f2d52d1d456824c69e5e497a3d312cc97ab34392858b845995e632a58749)
(br 189 (k 7 10 0x22a8ca5b4125b4f222a6a8f332f262d1e59a872513d8eab2a6901475394f68e2c55946d4b85ad4baa269ca969eb0c16ac515ee142e3a8c8898f68da8f398f8acd1d4d18b4ba728ad050b9696b50ccb46cb59871151e6767) (br 194 (k 7 11 0x28285a8f2d4651b27288c7c6196a2de96d6ccb5ad43a0cbc629528cccc85807d3c3712d9680cc4ad911ba8cb2665aafea0d6c54c6e5e456b211eaa98b2f5051d89862a4f1d23a8aadb4128293c2e9749) (br 199 (k 7 12 0x4f5194bc386f298927a1967250cba5a168d91b4bed66f0cf88a9a1de5ea38a73325e4c4b39291b4be664bd0bb5a2c4588b3d9155793d4b966b50a9a5a36c30b7cbd4347c8fd2e824bd433271b32c8a9527b999772cc97296af44d6a12f1b1ac8b52d8767) (br 204 (k 7 12 0xb5d2cb14f49ec755f5648dab74d24a8c94393d0450696afa8693c2c55531708c32be868c9335064e54cbc8fa629e8a4a8698b849ea66c54663a4f69a4c462c7c65ab743466824548ab856d57c8dc6465d0c61aa65e50e1767) (br 209 (k 6 13 0x22298b850b46470a6288a82a8a3238a16811c285a5470adaafa3285af499ad661a16a9065e2e66b9ac617aa0cbeb65052fa58a5b845525ec5b599b4b636495312832759cb3d1d1b858c342d5349) (br 214 (k 7 12 0x56ccb23a9792d44531369315e92ae123719232c526652d86a916b0b2b63da366598b66d5b2234b938a0c9caa5152d4e5312db1115e5ab2ec6c75c24ccc3506322d493a974123b6d4558a2968d939a3a872524f41296a1a369cad61630d2f42d5349) (br 219 (k 7 13 0x11d46465c450b14170a169522aa0a3aa1a3285af4979111ed432fa96a4498a86bd4564a294b12da5c8f64ab84cf15ebd5a91549c8ad2e825ad2724f2f24f472b6a5d066617a57962e12827146587491863e8c388a16a9) (k 8 18 0x4650b22aa093170a868c8b585af4c527a26259c946ea5b33216a5a2ca6ad52225ea6ccc70a9ab530cb5d3eda52d134f49ee049ea9b7521693cb68242e2a3141c64a5a9875f11d57d8a858aa8723262a16cf09d294b5488f64b6dae14089ec2cc51968da164be96e122658a5e36a7b4d29685b3c49e4a1ba9e52c7b58d1b5ad7c4e10e679860d28748ab4930491a50e6196a70a7421e963da16b316a5691eaf13a52e822b54d48ac4c624a98b8515336a1a9727186a0c645ac2d7b4922658a964f622a691b52d8630e5e53cfa85aa48593157d0150d1942d7a30d0b54f2c455312f5c2a89511b54d3891162a324652a5ad4b32d4f18665c45528584c65ee125ea5d948dac6a5d7d59236b5d34a3aa28c98a93a7b1d45452e6646d6b4598692a2b111395ad6a317472b34392c2e93c1)))))))))))))
(br 94
(br 159
(k 8 16 0x4ad2d751398ccbcb12164d6624e5c28c9f4a4a32455193eec44951da0a9298b268aa3228d2f4f672672621e6724e632d510ba6aca4e66b0111929ca16184580c6d3c89d58946a91195ece157d0b8a9a34bf265885794e7914eb154854abf3d14e57cbe723709aa2caf2cc332a441978b30fa9929483244f25051542d434d492a2b010b2e14652a2ec612a5625109ace4578ccafaa3151664d5174b10446daea9978579fd19384a9519014656355)
(br 149
(br 170 (k 5 13 0x4c5495d45d5452f44d454f541246565674bd139ace43547d8990e5497693c642a6e14665f15) (br 196 (k 6 13 0x5048f858cd4ff5d9355654d4f50b4bd5255e4f311795666aa0a1633d3597a7a2b3354f52f5050b49d0e5e4b5d4627391762a4bb49e6a21e73011458990e2c57693c642a27f2a4e14665f15) (k 8 16 0x1012037920259b242e90e3cce42449d5d50e208ba4a962bb113458fa5ac9c85c54a5a5e3c962a90c25da4e4c5528c9254674a293354671a20298d2d834f6d224f315043ec96ea2332f42e2a181a9cbd3d44e7252d394be3652569264c94646b87957997391972711958a7abb0c997a9285c548ca2aa90ee8c8990e44d3dbd93d44c568590b8a90b308874f52f44d5207e8da1c955da4e196aba373d15b5ad5f9ca2a30d6b54cbc50c4f4611b5d8c354a2a4a8f3670a19ca4e8ac4c29cc35067254cbf7a372328a9392654f4cc59c9497a6a5527229cf9592a5495a5392470146492bfc1ea728c97630d0586184bb49ca93242ece49cc05155682c9e49a97493b1a8ca5485c550219692cd63651)))
(br 169
(k 8 17 0x4bd274cd4f2965dc953d0bcc9d7b5b55f30d43192acd454529651aeaac94b61da64b41097d254f50d1349f02b4a82a88baa874926ab29e4519ae5db2559282b8a92acd164ae128616f67d45566feb9d2d3d166a1b3eb9a8e4a11ebda6a3ec962644d474d64e2926edacbfaf2b9d2e5f3924e91a1654893d06a2ac9415551f49d3370885c8d339c9132b6a59569eaa2afce65f152865acab50e5e89a4e061aae6aafcbca1c8d0b49e7248d2f9e9694e64a4bd2549d238ac04939524bd2715197cceb622d43bd851a5f392a51547ed6146c1a8e97ce4a945499c9d5623e99d9d83565764e61719)
(br 179
(k 8 14 0x2de6268653552accc450e3b394f50124699c5499a828ac6430ed6bca9e99a825da962628caf2c350446636a5cced2232bcb0c8dccca5d471a2a54f504612ed4ba2842cab4394689aa54b10e51962bb23297a82a194552551b5af2a793c186868de844bd7980ad27096b5e6324be836dc084b25e615a444ceee08bb3099eb48ab51ccc2bca38d88bd3a8b6b292afa96a1a468f96b97de4aaa964cd234bd475162655596a1d0428e3a8fd3e7335)
(br 184 (k 7 17 0x1551633135c51906439ae6797655931539dc49e4a8aa0228e622eca735cef8f2022972742c8798941aa8876ba2c9ea2a80a737b24e85acc98986a0941a4893a4b0138464acaa8d074a07d53956529528728ca4a8313644a4cf4da5053a2d6a7e071a564954f4a8ab36b49541b48b5986c8cc54f5068a53d2324ea3c4d594be7335) (br 189 (k 7 14 0xa5a2aacadf2546c3864a9ca037924e99a369cb5d5527293aa28cacc8ea02acaeb430b6d2d3d44e8244dc244d2749602696b25bc8faa4bb0dd92a9b4ba891b2a23bb8501c6a32384a19aaa3b12b5ab341466d223a92d2c8da3e91a4ea5c4e7335) (br 194 (k 8 16 0x2668da3ca5d553135c5186f1ec5335d1e558a35a94e77048d2d1b51e6297a4e998ab35ccf2eca73be3c54a4e4e6aa2a325bc94b24f2f566620bb2f56487255ae8b24e8ca16b30de3089d9294e03ee943c9466d2764b4b10627adaa89335ce72a2cbca8963e58fa8fc4cabd651616b27ada536a34b2968d9196946d4593b2f2a31329699ac68dad6772338d155a58a5dbd6b5b627390deb1b315569769d1853555a8b1a4c5015e52550d5523a35c0a8b4b23264af2a896bc6941a2cbc54b12aad64aaa3f13c788b58c4952f31a4f4b1252bd1da5c2d6735) (br 199 (k 7 13 0x928c9a0a33a5113449316493154a326d1465092a552029d202a8a628ce34496624f56d47e828cda4a194198d148aa023b975135aba374b31256d1b30ede93cbd5998889d5ca8aeaa2cbeaa24b4b48d2714d49d163dcbc97abe631ddae0c327a8b4b4bd5126292dd68618c55c9d19146a1c2d6749) (br 89 (k 6 16 0x8b2ed4b2ac4be965598d1932651a96a1c2c319254bd230743b0ac47a097693a3250cf64e51949d564584c5438e95f4b4f61735) (br 209 (k 8 15 0x4e6aa8fa329eccd6b504589564ec948f979808bce346d988c9a0a3206da5cc53d50519b4891ad7134be728b152708a7152890a72b489a59622ac9aa4e54a2e5e359885b264532ac13cfe8aa4e8591312ca528caf2ad522a5c28b478658b6a321c832accf2ecb2141a58a949e5e8b6bd2497952809235cd4b4ccaf30cab42d1b4791b6457552cb1aa93924eafcbe624bdae152449928cef443889464ba3c9499ea266d2368ce949d2f299a9f8d131a5b3e9eda4978f289ce66a63) (br 204 (k 7 16 0xcf2acbb29d413fd231431767d9986e378c20de4a53cd497941aaaf25054d5d454cbd59988a0a5eaad2d776b90b5ad132973946d975fd2347d272b29ed5c91a632f13162555a59af5365e3126d5558d2767a25e93d8e27cb9aa2c5d88f2b33135c52e4a52d1b61a8299aaea7cd51663) (k 8 20 0x4bc8ea835542d79296384a949e5f3125e8cb5c0a32546e9628b316bd4d978b49b49d6367a28ac0a976b58e273507b519ae5d9566794e28f8b4bca0a7355152accc497b5d16177335ac371466f184d28da4ec94b5abebfa9c52e4ac48b5b2f139ca3651569bfa468f9134f68e939594f6ae48ca5cc65e8b9a8bb33cab23c4be2693a8c46f16aaa5e566626b8a4a02aaa634b13151697594f448e971314b98cbe6a8b1394132eb9cc4978eed7165431965594e5ad335cc91a5f1347d17351d8ab2d4a70a9566624bd1e49d2f6ba2c6591e5594e48d0b46d1f49d4755ca5a276b24ab5dcd17352794123699a5e8f2b33135c4e51ba5a4ea3a5e506af351767731edc1ed466b9765599e539555b4a93850b24b7927aaca5ed724e70a16accc517ad))))))))))))
(br 89
(br 154
(k 8 17 0x4cd2522d8f2934114342e3ab6a7a54b548eaf6d7ac2c927222e4abcb74b6972c503aac4c985a321f458cccdd30d52204b92c58a2d2a8a734b5ec279ac5b1ec58aecc79516228d27238c9374726193929d4125f25256438d63db0cc629c7d12a2096252d0ec3548b162dc44c4da52d864e4b14f531a7a4a162a9e052d545394466625f2b22cbb42e9214b3ab0cd55798b4d11e3b90e1264b21d5e0db3614e5786e4b1df1630c934b9461d849abcaba5ca3358c5354a0a4cc31866b2d85b55c3b1aef616ca33d8871ec3db54b15dd7c298fa5391654897272550744b9422b13a394648b2a58642c894cc2fd3c7d2e58aab)
(br 159
(k 6 12 0x1314e423a5d2252a5056256d4656d2b979392ee9b191194a8753c94628d024653158897917194cd4f4c5aaa929e8e8675fca355d436495e146a753dab0b1aa2665e9e962c5)
(br 149
(k 8 17 0x2749298699b743391e4a962aba5e2662ce3db4a73112ceff131a592d58d052fa184ce22a0a5f43a898c1863d63e227fa5ea08a0a1c92a832f2c6324727298a022c49930cc0a73414ce32551314b5629e864c969613ab11bb4b889ff270fa07b50cd73d13c565ba6aa1c44a54536aea9a86afac64a1bcdd2c54e0559e9632529f0e255875356a564952c69ea0c2c3fd394bd11538c925eb12f655c45864452d4c539a789e92a4e9631199aa497896ac52f2689ea5f114b572c5)
(br 179 (k 6 12 0x1112b655a3e5dc645da5e55d0c5ca32c52468cc2c5a986999314bca798699cb55211699932871e53d1332f25ab162897ccd418c9234054550d2d464a6cc61749) (br 184 (k 6 11 0x1934917655a962b343a4893a5ea5d4ea26324e3924a8aa3e93a5a28d4b9ca8211c88a5a98b744a946c9146588ae930b1924ca02889154e51f4b4b161a9e98aa44f69243a5e1132d53d62c5) (br 189 (k 6 10 0x465415353909530d1655a3c33ab29ca979323e9695262dfc92a329ed5c559774322232511156a69777525b9f589234b527544a6aca88aa447aaec59e9234cd254e43f55c99d0e96465432a6b349) (br 194 (k 6 11 0xaf98a99ac450d1f4b539c194dbaa8c8fa675912731516359572f202aaa734b12742c552a4c5439594bca72d4c3af95942e9a3155749) (br 199 (k 7 17 0x26661c4515287254b4ad97685c648c8da49d4b4090b4652b411860f65dc9d891556d16dcac2d192a4c54c943544a918a8b1ed0b2ef4e2325498b951163d91d5de9d0e52d471ed43af8c550ca1a335ba684c9415ab155749) (br 204 (k 7 14 0x17647e9655c9c49511536728a94193a3f0b14f88a02a90b188b14519622ae5f192962ab4eafa9a4395f66c7b534a6abf5b31aa252c98a4ea6a3add2c415532afb2616444c35490b8c9564453d2329eac58b49) (br 209 (k 6 9 0xa3858aa4bcb18c98bad2162a90b47e329514f30e229697930e028caa45d9168c9560c92be96638593d2651d5352f27a96a32b162896cf4ad9572f2ca58d2d5349) (k 8 18 0x18b113251911f4b6165064e2a8858c4891763295097cce324ce024ccc38888aa73114b69ea91626246b6498649d192b28ea830b216551594bd9261962a917da5a5a9e9628eb150e0c63dab65dc9c2ee4f6d4648e93a5951d565ba10caf31c2c5513aa923a97962c52dabea3a22ca942dbbb94c93d50ca7d6430e3a92a4f4b4bebe4652750cc51151564e2c5528c98b5b2b29e9470ba682c5325ab1557491454552d5a56140539938aa1ae8ad050185855cbd592c6324658a22a8fa5b0b22ab0a5a80c9d191552a45464963014454f548c92c493a328590b2a9112c5522c51d62a1c22ca952d0b6eafa28cb14ea3a9e8bb42f4e9929697a3a588b193915a0d7c22a2ac9ca9464c5ad919cd858a2d9328e174d058a2c58a64b562aae93ad)))))))))))
(br 84
(br 154
(br 97 (k 8 18 0x70cb5515a45d956458cb10e8b2965fad14e154850f49d4385c2ad2b438cc388a610e8b262712965e15a2a90a87274a50b85ca5e8719e444394a21cfa2a32f4e8944b65e6494a4110e408fa1f465205194e8d26494b5915613aa8e557b2ad0f4b06570a028ca2252cb9405193a94a952b252cda1a4a53e8955655f569e45c4e11143947cd093a699c89d5e6b2a8859556922b52d80a32274ad47c7d4650225433a4ca725d922bd592ad4b132c2aca92888ab52855cc55952502276a2b4cf470833a2c9535c45a1ca73e9795a559525115467a12a8725d3ab1) (br 153 (k 7 16 0x2724ea94b103f942a76498a2ec676b91e1aaa2a2c775192e5792d1b56d27772871458caf24453db4ac2516b2a88cb808dd9cd7c324451a4a52c5b16354580ab2a88a39ca234d1163fd466b88752ca32c5765781ec53438f25894647226959f4d753b84968a33693a1ecff384faab) (br 83 (k 8 18 0xf61b9165d95ea696fafa1c446a2b293a5894464996589d497a46959ae47a622c298dbd473eb8462e5e95901257394c6e2354b13269a2d31954501297394c58faf9614c52b44dc3790c91013e90ab1444d543889b24b13a8a9dbd55624c6226ad3752d70a7bcd1ae3c92a439464c696196319c27d375626ad472e4a389a7bbf1c2b489528d1356887144e15e5ba2053a9eec4b8abe6056d4c69a275c25c4e1535164bccbc789710e3a9c2a6a2c70abea320ccb2eed7a32164e4b4cc4e1bc94d5b44a4c6a2808874ea7a12add58e5451ea6b197f54cb922e569ea2298931516474f) (k 8 18 0x93e049facf31584a2c44e1325594b4a5ce4254b14f576498a5659461c29d5355662cab16255a0c65b14af3e8cb254c515e629f470a9aad14657b748a2928ca036b10196afa7d1c2a6ab45195ec4b753de6888a7b4f1ba3eabcd710e70a8cbbdf911534a69ba3855b6bd894d374ad2149d635394b42bd0e3a8832bdc252e9a5a47d275576bd19234e52d1564c6ae274ddcc8dd328bb3dadb6bcaa2c578872ec8f24c28aaaaf083b78adaaa8d16611c29894d4e44ae5ab68c54e881569bb6b4f51779))))
(br 159 (k 6 11 0x192a71c2c3099ac8c91d4a5146ca1f46d0fa97cb5c26a9e41f5c22963280a54525c22bf2d545451aa5dd363280a7a2172d37662b11314cdfe85a9eaa972a3) (br 169 (k 7 14 0x12f1c26b977332ad7924f4f13a6ea64b5a9e22d1ebcaaa2ecb152daea72669792fa5956c350c3ba2635f113fcb1a972f50d8629a4095a8b12f45b0ca72ad932b2b3aeed6455194f6f24e511a78a5a9a9e92a58c46672b) (br 179 (k 7 14 0x889724450a4e511dc9456e762588a16ea96a725e7fa46bcb0c25cbb3b92342d2f50d45bf83cce543889736b26291a2a858952c6234f2dabea7a4a9633325e48ca3cb5431172fb584c54e6bb24e1bc84edad794c8b09632d4c586246a3ac72da78ad4f4b296270c8c88d64584b15398d584f66eadb2f25a255c255d1e6749) (br 184 (k 6 17 0x97a4685a8f2d455394c54d375176b4f46baaa98a9c6baaaa1a62c327298d3c5350b8a92f1b4a5a5edd2f33d988ac92a89dac9eb0e5a52d2f4f6232b) (br 189 (k 6 12 0x2728a92d918871f54d13e232b28e2672b47c4f53e2280cf48aa5a445795467a5e543a4a5491a4e29f1148e574b096d654ba4a029e8a6d4460e7b8188ac44655f959494f4a72be4713) (k 8 15 0x3854f17655cccc30e1bc8ad376aa4f5ae9898a8b18612a62a1c99384ab45edc6192d21cb5d3488b84ab10e4b4dd70957b74593c1353d274dd458dd2986d37532539dc4ea7a458af2ec439455892a89a5e8bb593d06a3e942772b29ecb42c6d71352ca5963795382c93d4c50a58a972f2d6bba86a5c8c14a9621cb152d57116191129296d64aca474b44e9e14da5a7a4f52a535514f49d58c451399cac17c7718cab14e6650d31618d7314954c8d75392f44c5b65ec1afebba96afa86c3064d5d4352e5e4064685de48891142eb297a276b0ad52d3d254b188cce578f0c353d333192f42d59535114586ea2c5329cee07744d4e6ad7f2e5872f15a5f47d979631142e5785)))))))
(br 149
(br 64 (k 7 16 0x505350854e8fa2ad5a1854b4d4852ecbc5292e5a9325587d1753d5395f1311e6594e628c59e8da6e95a7908508e1714d3346d4e5792e6195612e7162842d4d154452756a1c56a7a4c94a25a93b8499578af498936b99e6b10b3152e429353169632e4e8cac426aad1345d1f49da08ad274dd7086e8f4552149d88a32c6849d5a4e8fb414446ec66ea24f11385198a8144b94ba4f414665a95) (br 59 (k 6 15 0x1c2890ff8d1bcd7062a2b6b4cd414955621ca11ed762949d2ed963f1623c90e5353d97cc45d94f1b1ac62a5c4cd762ed164796a4c9c2498318fe976799646d4e95) (br 54 (k 7 14 0xc99cab430cd747a360e23f3146746c99438a71acbb4b2362b47d3769679272649333d186498a16782b1854b27a852e83d4f461214821850e07b6d1f53d3ccbc708af32ca7308a71588dcd525a58a538499325014650a93c4c449328c97212f9ad042be6ae114e5caa2b4aeb1108f21c8b6193a5395f01a585cc452d4045394319428af23cd767ccb9389ad050114e9eaeb114657695) (br 49 (k 8 16 0x62ac4d538499b24438f2588c59ea263850baca5e504ff163114bf0a21cb144c93cf52fea83c9629ec450b48d2fe08ab264b14652742cc5d69644bcd68990e405315887d0f56d4b4dd22dc45dab23fd413769635e7a8993997d24a495e6288fa988f1ed1b9998b54e5e50533b3858a3c7b2cb7f32e9e35d2529ca5d3eaf351aa7082cc44b10832cb86b235c6e93a5a9ad12274a72227526a88a0244ac4e1a48a72ec8932e3229ca12ae3d91e65a364f19e6594e5d9436d1156194e5dd4d9244c8aa028c974464bb6d20cdd119384c3a99f53295) (br 44 (k 8 15 0x939f42d69a5d0a592a2a98ab43a9326795ac6a748ca16dd18b3d12da09592c622534ad2765e85e142c5594f62291a169795944d4b4bf0bc11454552d708e1274993fa4e4f61662eb42bc834ccc5a68c55593d2752d678ad1f52d375c3350e23f8dd70932858972c46b62dc4156ad37696276261aec59e8b5ce54b97d24056cf32e16174889d45a97650b246e8fa8da64fe1aa42d64a0b25191af4938837ab4a12ec37ac48a8fa992a8995251929541324b92d45aa8288ab4579625a996dd1f5c295) (br 39 (k 7 12 0x5d4c50c534af2ac892449937129e9289749c2bc58b12732f44d3d4191362cd449cbb58a269793922470956ada58c59e9bb4914e1745c9d4a098dc3a4aa53fa4e282c91e453c654938832479225ae53996971ae1616ac92c4aa30c8f35ccb29dc295) (br 34 (k 7 13 0x5d444abd33222c525a1d4a5445393255a6ed246e8e13e880ac5113255b9907da6ada569392ed27969bb35226979621e90e56539324fa6edc447a3e6b941515194d5012e85a1e8e140464b325cc455a1325a9aca147dba1337d132acd351f3e89392f4140453c665a95) (k 8 15 0x1ac4ca1cb125e43962324e1568b144d2fa685dab2b124f13968c59e9556e8989746b21c62ac498b7463491332bd493150e10a4be0455aed275882b5248dabd3331696384a729aaf32c5fd699c9771ed0aab25d2789862d2cb6a9b399794910ab49e4c99ecd41725d16a5397650b24455921c8f25ca945c9d488a02a0a64fe15499287494064e15aaf32c1e4b91590e33d4d21cb12aa5c88a1488c561612d4d682c91e44052da191e275156bd24e21765c9426795e53927456ca3115e49d9e539742655e4e94e8932e324449aa92a2a8292a338115e4799653e4ca6a6aa4a82a2a4b4b2272708f35d5e5396a6e8fa4ec55c295))))))))
(br 150 (k 6 11 0x2ed270874b8c20ff675657667a4e4bd432eccb3195949e174111f6196d9994f192928c94a5c84f4bd9301) (br 162 (k 5 9 0x14919670a9a67ccc708bb8ca0288b0c80a3289a476b504b3a7f4f) (k 8 19 0x1276555f2245da4ec910ba0ae4648ad53572b4b84b6a7a8e8af28ca52e5c28885393d272ec6564d24a4c0519162163692e6225b6b28ca028527a80880b245d384da550b1a49c2386325c9129d1921d4893c9c2b0a0227abeadaa18f54d3745d146619765794e329b49da497244c80e0633bd2d28091d5345da4a322253d4050a2253bb10a26487a525196e9192e6fa524b99e87d324504de4594e92ab4ab94edd0b93255fa0cf6d3a50a753dba3767a3752f5f4b4cf4a0ac270a02a49128cef47a5c8dd4f49ea03bd2a85cad31138489a3e8e8fa1567b4140519368e1445194ee643024f56a3ab69495a479708b11438e8fb818c8c92c4a580e3414f134951f70967704c6de48f35e925f53da08a58098d5249fa9f1d1b53d3754d47ca6afa5d9ba9ed4d9351))))))))))
(br 99
(br 101
(br 88 (k 7 11 0xb1a7c731dc8d2328b0be3a91a2a44f9525f628a95e8a92ec348b2478fa935a88ca44b528c87310e12e65a2624acb50a2448b8ba854fe4229a7d4455211b314848b2ed6a892222324bcf32d1192465a851843ca744f92630aa5c22757211f312a4bb22d6aa5) (k 8 15 0x45d350a5549762429ca4490a243eaa57a2168ba942eaf454c156b010a32057a18b17185531918a54c44a0905998a5414815a89b92854a948113705152bd8091a25f4314689d54c58c84eddd4d8893f2f642b913e2d6ada36a1b06a3282a6a8f672b74b0f2a4c154a24a9cc851544c48a6290a2aa32548aa6c8aa9450e2e9991e4e5169d5e8535358988b26e5e1e4612760aa514a82a7c2569f90a0abb6285ece428e66a0a4a8bcb49fc842734130a669d5c845496418ae318ea3d97a40d742354620d3e4b896c14954bcf73312d14c371f50ab089d88c5d52e1))
(br 136
(br 98 (k 6 11 0x4cd1723ca50b8d2696294b39793982a42910ad2eca59c9128ca84b110a9093ab922e45e0a90962a9) (br 110 (k 7 17 0x13329682c948b22e2566f99a4a295864588b4891930897a32c349d334948c9848ca2ea2564b94644094b5dcc9252e28cd771a5245994a70d76ea384a112b51b4a745ad162e438a94852766610aa1112b92b4a52f607a8e52a7587391422855e619661a539568569468b10c5519d931508b2ec4da6a47b0d1750861abdc21768d9bc4894c598854eb0c8dc5d7321) (k 8 19 0x2ccc313ead14b4bd5a5d94a1c50b3924e8586d4754925e312ba49a895130cc22b7325450bc393110b45accc3ba88625ec3ab4c32a90b33c5410b4a9746d10b1d235669111baf91bcaa9a254796193d4be2ea92f2508af1527b2744da326728d6646cc311aa90de61a754a22e911195158642cde9d16b504e29393685ce4b5a9695c859e45ca892548d1539095415865462ea9a6ae43288d4895211a9119e9d48572b123a5d91a8b91511e4dce54a4e99212a808e2a161a421873948430d176794a9d5c84ec5c26333534da530da0c27b4693a2989d33b0d52e1)))
(br 86
(k 8 16 0x1452372d2148a8a945485936548a926cc238ce6a22a56d0b55b6bed799ec18a943ce6c2454a9509621528ad6495d2c54a2aa314667a4f2f2c6620fa970ad274952f0e34d0e293a164d90250ce46125eaf8da93a171529a8b99eb5a0b2437a4a8b9865a90a09d50d1f9aa4a829c44e90a229225164a5aa6c9296b0b2a672b90a98290252822d4692a2697cb497aa49395d92c5592215622244fe726913693c549ca2aa95e84753c9394b85d0c25f434d91785de4a959d7212ab3a9689a5ec94156b01)
(br 81
(br 92 (k 7 13 0xbd24482a75210a99c87b978e123b39466362cea9ce4912a48b3327246d3956553476ce4172e102e141491238a5a1739534a5cbe826f0de8ea0a4e666a6d3c70a0a26aa0ce49127b2d0ea58a7521a18e11023b8b2238d69bbc89088bbd2244d88f3953d668fc9413685d0d2f46c1fbf92f46f5e46f2e2d74356e9f17) (k 8 15 0xa1a366f14cbb1f4a1a9a8d8da2728ca449d4548aa86020f24a9ed4d4c42d2a0dad599cc55c2bd1221844ea2a892f48f0851851527512af255c259a94ac9025289aa0ae14c51999a9e4851b10ab088f97b862ea908997a9a25e36245419297a59ac4709022ec914654a5989ca428ab857a26a49ce48929f215082266a8727d05294814cc82d3d52dd0a12992d4562e4e545284c2378a0d6d8b52c505223ca8a5050b4ce5b251220e72f96d8452e5f4d25b43232a593685ce5660a645d444da4b154e44e5258a93e611b4795e88518444a456225e8dc5d52c9))
(br 141
(br 61 (k 7 10 0x2f4b51765293f25ec312a97ccc2550ab0c5d524852f374549f4955ab8470c644da861c66a414b554a164d51d24a9524a8fc152f7089525ca9495172d64225f3349632b913661d1f465835d52a4c67a26c54a7b354389b12ab52e65ec9) (br 56 (k 6 16 0xa59c89e448c24bb85193245a93ab12665aaa437672489426296a44889286b25496264935416a21c31742c914d66251d354cd258c9594bd054d64285) (br 51 (k 6 12 0x2334d16a2d53354a3264b74979ba41a4b310acb84895a93a628dd2253154a322a29ca32dd1b4895c8b5284b964892cc4b48ee5ca256285) (br 46 (k 6 13 0x9e4bb84c92c52109aae4912ba40a6b39225c2312bc89e48b86c2112b9294b5ac8895884da17396490d163358c8b1614512248c92a50b764285) (br 41 (k 6 15 0x2723089e4bb85190f2c922e498b641aa405f21d86998faa92eca5142b5176c5708a120491113215ca32256b52a59285) (br 36 (k 6 15 0x2a6e237531978d2e132454c64589426e97a54c844d4499029ace49a8d3692a559225c24d525588611d454ce59232483375259882953ae1374c5324a98c897225313764285) (k 8 19 0x70d34a4cc445a67194842d4c31e46970a326493354ce44e479225c28c8b564c94135a8ae5691ba52a5f3914a4bd648970822487618fa5ab8552294895892d4d51d153396484f2c4833752598849a5c58a6a37a253115246a3add9084968ee121d5f0c9a3d646191692d3409ee118d4dd7a562e4a52a6db3542e32851395a4792246970a324c54d588b12f5922d5335484bd055c861ce4b234897294f2549124e517b496d60c54a46c2e124ab124a4d672c90c9ad9ba92cc45c98a509528ba5e58a0a9ac844d58645a4a99c650a350a12747922469708e18c94d588b5649522b24b51d3516a811726f12a588de4f90ec917290a3383186314b94c66a484b1829318bcac4f0b91a48970952226428cdb50a3f)))))))
(br 146 (br 61 (k 5 10 0x5a912e112f415c29ca3290ae49f9475351d9e89b97a6ac92745e8b51e491648b5295c28f) (k 8 19 0x4ad1f1676d45480895245214049d324b1bc8fa48515244b1325398fa636b2165d8e15353d4d54b4865638521b692148d0c958a2c04b54843bb86da8a95b22f5e1f4b3bfcbc2057a3c8b525c9527c578459372f5aa95c25344654a506624bb849d2f5622f48b2c42048b5a922431624c56b2d0875993e5a97a7964a3c29447b84895a847ad5ba1e57a12e4aaccbb2f447ad49f6484bacc59a94af5c94c1943913c52cac915c93a0b94ab85214056a295ba25497c045293f194e592464c9245622f45993e18d4d5a97ac948425d6a5e844abca4ad54ae114a4497aa6966b14797415ee1464912349b5c8c32e49f648915893a2451927c952cc4fb249d29613d1259ac51e670812256a2d495205356489147d724e8895881e56a52b8412b1525d315a94ac916a9093a5eac51e71)) (k 7 15 0x267152cd3115d2a4afce5935296657c90a730168c83526622722b11c9cd7caed9e2b2b22e5a916c98c3116c9d4f16b999b0cd05b1a269b2722a6020af30dc2909926295339505338a94915283406621ed3316a649adbb6b098af6026e92a292bcabab52beb9dac8ad048a8e12c72aa3b0d33c9861992dd454a522a98a2d2b28625abe939ac4e324b1315674b)))))))
(br 90
(br 128
(br 101 (k 7 14 0x5c951456922c445a6505ae858a0b5d4548a49d4342c9e4547d574dd2c891a2cc662565414da49c93d44496162c64f5d40c5c28d9258896cad5d829514562e28cb19faa424e54d95595888b4c60b210c95244fc8b2453264cc6ea2ea828bb31a896b07f4493244d9375546822627111e992a64248c93cbe2a162895e53f27e993264a25690c1454a8e72bd) (k 8 18 0x485491e48aa4261a24a916b8ba56c93744ace6384c254e4e5488ba82c316667b262a52c7b2628ab0cb933e429919e90972852669393d97a5a4c52d27d216797208aa6c7b649572f4857a5d9271925dc5c64aa5216b92f42cbb6ea8c4144f5e8e113d486b25e8bda09c2992159e12f5ea8cbb6e826e5e3da0a27af521132b32a5873908544af29c8b3225322a65193214753aeacc204955057d2967a468fb17052a15332656653cad9229c9f22e908f6cf28d722c49528c995d8518614cb257a28c11652cf47d2355164c5c9ccfc2635d5c5534fd329caf4286995ea97216b84ca5446936b3272bd2a6b9a46a1aa3170bdb693133e86a8c8495a2e909c4958992e62e909ed87251668b8b32549f1759e13e8bb3e0a51499469524e4a9708cf45ca95c8a95d94b4c5454b454a8226e2a96cbc4f84d986b323d2b25649baad))
(br 112
(k 8 17 0xc332498a0a994b430ca547c94a991a93ab51b056c14991e4b1678b91f5466ea365d98a9f05c9932511e4cc56569514633cdd12a40b0c455464ab24b9928c908b1ad46cf314325164db0e5e20a4ab0c9720a58aec9f131648f6a38dc5c0b2389ba8f1f44291e45532951531ee4a8d93246a2d86518a8a2eb91a42e65e994e4a70a493343495134aa8d9e27246e3aa191a26e5e9923d8b2113256897a272d455925c8969ed3126482a264aab5866eaa4524dd2c9594c52325edd50cf24851337672548a727d9223cbb27c9cabe362949b29c9511b97a168eb7546bd)
(br 144 (k 7 16 0x2daaeb2cbb35c3753926d9651932bd1516596662c149f9512a5864297651842a924caa4a3d0c8bc9c2ee862664e21c8c49d232b8bd4b523a4932892924ccfd962b2a9a46bd45c08b38b2d537128dba21428cc365d0d7b196630ab65c9d9e08b9199ecb46d8ab111350c954c8c3314dd8d8dd51a84246cb1866ec6ca38e82753d6299699474a3a092528ccb09565b3e0ab9) (br 92 (k 5 8 0x9f0a8d265a62c5c4c90ab312d8b9671d18a25e82a64a35995339) (br 156 (k 7 15 0xa93152765a4ca733cb32f4619365d9664f8cb3195f27c7e0dab3122a0c34a927d322b4a732d9e32c59a657a7913d4c8f642a36568b32f6964acbd979742da67a2c778690d409255993e6b13f8684dc35324f89959a9a27d9e1c5412057aa30c533d2786aa2314a949e5649d7b13) (br 160 (k 7 14 0x869455757a45b2c5ea1a4fa64a329296a8a9f93f2525a4353f45cbd4ac67a567b978869278acbd321471723ab325b4917b2b4fc7b0796657ab6a7ea6a3aa2a664a4ad1712a89d344da4f2f2568b94b86d0d5a21699951a1c5cbaa5b491518bcfc22d4598a5b2b2beb68992b4972046d62a870d65b24a1) (br 80 (k 2 3 0x71374a7) (br 84 (k 7 16 0xa332ec22c69a18b615455b2d15b150554fd9656865a141fd96992ba96c6cad3c8bd2a29ea2b1713d24c418bd346594eff2870b518558c953a3cc337417a6e9c50dc490ab09572ee9a2e3895854d2155b2ae5a586ba3741dca7468d26e9247127e85a2b2c6592e6497a6ea8c28cbb6592e0e6cb6ea656331) (br 76 (k 7 16 0x18a85a2c45abb0d0f2488a39397630ababd27c3092218491b8b028ea2a28c61c815767a62a2a2f55d524c55968a2f74209a8ac352b27d451a9e49795a22a44af4518f31765e0422aaca3a791ae1a22b0d5c46a929244565e9147e62c9) (k 8 16 0x32cdd35cbb30c8bac8dd57465cb52517471534a3a4c5c5259632cbb35cc58d8cf51c346e8691e444aad968d946bd27c4b45dba95a8a87160492a3aa6986c227a4be4a61515151468ae06e214d8692a95b2d1b28c3cc956214f2f10d44acaa2a8c3187e31449e1b3d18a93a7b5d4549eafb458b8cb2b49f6790b50d275e9e48aacaaea7e598a198b172cee208d29712afab28eb2ca78692414ea32165e09e2cc352b18c29e2e95a042671793a568b2f59628cb327d5b819883693daec5cadacc8dabaad95d1b48165cac92a5e279172055d51af44bd669591525e9ec749eaea98df62e4c53d45420712d0acb2524a9e8c3755e925456e349a8b2422e5ea1aa6d25964490a13e53a368f0b18b92a124718697a16317256c245c952f6a2cb2159291))))))))))
(br 84
(br 93 (br 81 (k 6 15 0x1390f22ac44529371b0b91dcad2cc9520e2e29a9e54d5b52d1b53932d51123b93e12cfecb242156891364c8fa41a95157095a58b5c3ea9e1ed4edd) (br 86 (k 6 12 0x1916b4b39bb2360cff708bd3fe022e4d588a1c8887b1f5c3590ff70a020c54e51298b0ccb2e4d588c146a9ba95) (br 101 (k 7 15 0x1170ff53cc63d89960cbe791179093c1f49b2e4f227cf48da864c89b8b84b99c143a90a528fa198ca44936224c625ac43d85897b231d415db32f936c58e613dac7b4584b246a1a6ca1a7e318967349e2e2d65f62cb3a968284e7349c4b25a7b256667717a3e89f1ec753248d2f442b74f24849e4ad174847fc05118292aa713e3d84abfd8b26d4e2550526d322554b416667f) (k 8 16 0x131245194043cb84c54850502fb0c82a65c25e98a12a992c5926ec6c32501484952c5326b899629726e9c4384909c2bd8d84d4413754e5092b1b649ec0da9512a2a91699649625c9ae485051245313d8a12ac9564b14849d314d73888329c7f2e4c93dc44a5a0a589112e52a51c88c14952984192b1b263576e47b0f79f14a6e9124a9ae4f90e3ddac15f23546ae35c9f15887b58a63dd3c25636254f73345858cc49544459a633d286a98d727e4688c85058b88b2449f234319c28b97a41111484f62433544636872423854b989fe88c1490992889ae95538254a791947ac9ff214e4a514a8bc64c938532d5)))) (k 7 17 0xdd1ae58a42990998ca7290c6ce11baad028a419c48121d4e4cac6629c86e91a43a9c459568f266421baa74cc998cb542329ca2d1e25d3f4c539295196a95a888a5444ada794920b2b2c51999b14b307d4384a94ee14296252535544512043690e4ab855a29d32202ad5eb0c444b32ac43a26a76a98ab9))
(br 81 (k 8 17 0x484a1c349ca428a9ba22b192449d485321e49d588914851570af442d015eacc4c9620b649d1655c849f2f490a730d679012852144566d51aa529668695a58b5c9090b59846522bd27dba44ae470a422431d4051948a2a2e4e127c951724c9668697b392c44c8dd589c29d0955ca0249d322cc9758c84908225724291a4ea7d0d2b5c22cd632d17a4f91a4aa45aa2a2b3254a8a4a8daf50d07959a6a4fa1b3922e9a936538469e49b598a78692a4349548cb425a6f1367725d6623535224771c53e4aa1499917928a8c5e2315648c9274ad08c94a6ea45214542713cde3faf43f8fa4c94e952ee3850526a8dddcd63f82436b60cd74314d5ba79fe9f0ae5ad369393e77658912c445d4545452a448ba74a13ba7290b85aebb) (br 78 (k 8 15 0x56a54b14849f0e128475619625993edd35c4650b2ad2a4c93e59b54384a76a85b42d1b2c532bd0bd27dc250b142b59e62ae45694210e58c6d11485163b93e5c861b8458a657a1c299285190a2957212cd3222b2152ce3112b58a1ec85494ad15a956e849d254d53944c0521464469218ca6445932254ada188ba67191e4991f85ec6636b10891e5396455952e6a11195a3ea1c154b3684ca2e4229d3e112872c57ae16a9174cd251c2629627d2641f69e119327f9ac1adfe8b17a6284693f2109639937057083eb74a55881bc5c955c9dc3847150cc528662a33211625ccd53e5e87d2661a5f05f1dc7b4f9163861a4aa5c3849122c8e3849526cfa86a9d96bb) (br 75 (k 8 18 0x10d1163e9218895ac516256932dd162d70f21e62280ab258a324cb54b30384f23692246b54ad4f9213552a599ba13ed54ccb32151b62ae44850d375115894a2cd8ac32e2ae9179a8da314b14f9114a89f53d2359a1a17588a3280d44629969f16282c5d0d1926295ab3488254911b5316a93d255964363632e92c916319232a0966b911b8ba9227e6a314ad324cb86b8456c065a464aca7a9f5240cb3c9429faca0aa5cd46b901265aa56acc2459256c367222246d32c537448a02888469329f246b35c92a464e158b5453d8b4f94e5c92a6eb2e420919fe851ee4a2559611a4dace22c930cd7111649aea109988996c52228e996dd2b62abb) (br 72 (k 8 16 0x12111e56af45690120258a6480ab57add13e22c7d4a9392657ad52cc1025ea64852b59e2549f6aae44797224e9cb84b117a4fa66b94c5aa8891156b1456a322229ca368512a7b2659217a99214b122e5e9625992a50ab5116b81f67288a648508b82a22ad6284ca62889723bc154b2c488a54829624ac5c58af45892b0d28649d7f50d1b918f61514fae5ba98c85aa434bd1c2889aa355321329f5c94f2117a278be868435c24da326f4583491242932e146496a469b4fac44da323b89f278fe53a5596bb) (br 93 (br 138 (k 6 14 0x2964ab24dd0c99ca32909c262a640f73d52d926ba42628c96ec4423486a32a5266b26e959265195e98a10ac94467a35a424ab2cad) (br 144 (k 8 16 0x11b5e97246d1162a64dd2026e9c25c9ec234ab29d725882f8f6989677517a3ea7b45575322644ad513e3c91a4d8832248d588b14c8794458a4a846a7c955cb2c314b34c9ba234792657a4a912808952cd721324a912cb58838af4c5375423103caf43e91ab1254b9658b129cab6a8f6508f42f4b916688b15326e8dd384b93d85ca64e12c4a72adaa254a765924659662ba91ae5016a9c22e5ba1330146c4d95657b857a172cb62899509b41c28ca6459ac5aa6184f956e14458a508b35c9ba85) (k 8 18 0x8b8c75d5c43251659247351b45098a9f0dd8ca22951925c942265626b9ba6284ab24dd9295ab31c30d01c28baca7a82d7413ee150eb2a5a0b8520b7127a829b47099262972509de56a48b92b464942375735952d059a84c9124950ac9404a12e4dd35cc52b56614a44906cb35499285192b57a2629aa82c986ce40954f64a9ca159210aa56b98a235192e464a033d4144dac41e5c21e46b6489f26d6262a2c324c53ca32215630d255961593ca950532519116598892cd3e64a829895e55ac44fae4956a8b9568852e4ad40480a5464cf40f2a570c14db2d))) (k 8 17 0x11a36a1a4f9ae6e95ae1354c51666e98ab914216640a32a12b459a65aa70856a0ae1444892cd8a354a72650b26cc55c8d5464e11aa38ae4c54f8b9224ad5ea1b390589e4c52f493c64509c3390bda0a4a53ae5aa35511284b130c6a912e117ab94c8458c6c5374b33546e91293a724c966bd478e144495284b918a234ab29d72d5232889c25090111ad52f57261a64da13253b54dd1196aa22588fac512529d9e26d666e98ab942c843548f6292f568ad6184793ec5494dd35cd533d6280867a7c6aa5e4daccdd1aac55ccb4272a195a1a909114bc8f6e9ae56830d0b8c9ba992b43c8aae15e8e113e59a93112b58b15))))))))))
  · exact (br 138
(br 96
(br 99
(br 140 (k 6 11 0xcf2f1615ed054d2268fb84a0a9a5ece4664bd2a5499ca947d89d574bd204e14965e534fb2b3252f467c4e172b24a4946130e765769a2f5f617a9bc94fb858954e44a94abd24a59a72dda0b2501) (br 100 (br 84 (k 5 8 0x610b6888874be56184458da17171665095ac312afb) (br 91 (k 5 7 0x12a89a5c9ea264aa84449221d5423ed2aa312a50af423d1d525414052ab5) (k 8 20 0x22e7dd05014c549022a3d4a5e90643916448a8ab31f2f52a23c8b489262b52e2545d4f52f5a97b4ec73509fc3ecff6d1f68997a5a966631665aa36535718b94b4ec7b2aefb226a9c968227aa5d263a9793b22d4b44d5324b49a88a34954154c2d636a5cbe6222e3dcbd1d8082ad2c7b46d2b88c9c7da4a9b8cf272b6a62b3a3d4628cb32867a5244ba932546c92c452a45c5194b2526f114e57e89c2c272813a8a7a2692de51759c8f27aa6a4ab8925a0ab2b34a88f4fc955e9395051126e59a54914984786b59a552e4285467a46d4d2e97a8e8bd4cd1da0a556a0f63a97a46cd6b38bd8fa545e882ba85996a3d4ae1))) (br 84 (k 6 12 0x1391d50105b284fa299867d8a3485018ba16bd13342e734d196a5a76a69174ce5630d0b9cb8414232c5cc33ed3aa68c33ed5b11) (br 156 (k 8 18 0x14a22a3a88dc470aca888d6cb6828ea048e8c65b9c285af48f9f662c845694a284a32948a0e84195ad6d055929511475022dce142d7a2271d4469247d6d3ee42690b35b9494858a46dc24ac452f54985824116e25051d4085d5ea4208a6b615492f48dcbc5095b131c2a314321348649097a087229477123a88a05492f470adb21348a4444bd3f91d534506e2cca92a54458a14652c4d2b2cc5e9671f7092d2848e97ab53ec5ec948ed0616591679695a276afadc9321e3aa68375415b8c650c74ea42e22284b742d7a89) (k 8 20 0x1011865b8eb115345792e4e96e23d46e111e4053a56af48596e9888596f114094a5e92d47555a08592f6422bc11e4aa94bd20caf15e47accb32b709172de035928280a2218a42a697a16f1d2a25ba17112f45693f8ed05212a25bc06b2691c22488596f11484bd2aa5e95e59b86562f55a2f4754442de8249a6288a4470a6288a5b2b29a988ea5eab51280de4aca165843ac6e3aa6971127314b7b8a94314b7aba9b5514b5be4e7dacea7ab68ba6e898b73169ab5c7682144aaa82a502aa1c9393941858916290b5296622093d0521b0a371d53440ad6ac96ebd1a58eaaa8095aa50595295b110c8ad5543ecb3b0a371d11da0d344a8dd48c442964e8596ebd149112f5015053d15a59a1c1c64e196165ba8c53e8313223213488dc7442c631fd0e6196e3ac44b596eacaf51349)))))
(br 94
(br 144
(k 8 16 0xf3590fe31a25491fe2faff45c9fade7f91f23bd9595f4ddc4aa45667e89a3e9d91f4ae5e13f4defb6155cb0b2aaea6f2f4e49997765919394952f47cacc4e83190d7244952d48fa567faacb329c659ce6623aa72ce7e4e47fd5d255d941176ff47517518bb177234ad5ee115e2bca323dba47cfb4bcaf6badc35d4ba0ae2b2aa69da2e7f9235c51d3fec216b233fd960cb4c953551569dc65311534f978a0c6469224995264b27)
(br 139
(k 7 13 0x12b2ed3f46ca30abb24cb519575d857d92aca93318dd4451a365051ba8dec236c932d46282a8b24a4a3b014c67a116cb2ccab97c9ca69592be93cf52f18d47d92a39884c90ec9192b2a952380aa46251d0b2b3d44956492755d3fa0c2c4cd2f496822ccb529662192aaa8cbb146479ae5da943e92aa7bc84591ec9244b53493346c49592aaa8cbbac93a176a723c912751229cbb21c4197632d9247a8d52e1)
(br 149
(k 6 11 0x1014c4e1131545394663646e3f2f0b7bd84fd5e41d65c213f526af5944d7b2ee332317693a5e89cec9eace89a4f0b)
(br 159
(k 8 14 0x57c5d9af1914e52b8445922c68cbbd850adcb32bc579669135880ad491203b123f7b2ed2c8c8e146525475337f9013fd4d5864e5ecb72a527464e153636464a97d8b094b9ccc52746d1985a8c5ba1652d7546e4e266c211f64d06a2ac89ba3ec9565c2177670ffc6afeb1d66324653349e02951c293a662724eb84a949e46af9b11f6173d2ce709525ba3628c8b2bc519c2caa9b1b8cabe197192a4b76ce46282a319659e7d452d64f2f)
(br 169
(br 93 (k 5 8 0x296baa66ff47c55dc25b9678cc8c37a3f3b19651b0727) (br 87 (k 5 7 0x1fe85d8c97d5456dfea094b91a173924e91a16ad) (br 147 (br 51 (k 4 4 0x4047fa3f4b276ad9572f) (k 6 20 0x23cbd4f23cff658de25a76ada16a318c0ed0b518c6cf21635adc3e96aab216b32165999e5590c928c95a8de4f146898a6bfd235051fa5a5e4bd9e599568b)) (k 6 12 0x7fb850b544276ff33eae9ba969884333c21d5c8caaeff5bd932a34b979254656385a3ea311f3fdc27d8aa9929ccbd3759d1f3ee32af84ddc2afbfd4733))))
(br 179 (k 6 11 0x2be8fa173158456663512174124635e5e99c6491c049da722be4642e622768eab237dfcc39f76f2769c8b5374ff5f2be362df1965d895066749) (br 184 (k 6 14 0x11310b19d923e9324ed0b5491b386b33162470d8444d4489a4701089c49934112349c91a7741256964c5252972746d4649d2346e7aac9415562749) (br 189 (k 6 13 0xa7a275958464ab28fd049ec0499a6f192ae918c2adf413fd232828cd84d1aeeb0d346bc964e3ecaca7b235d8a6a4b274666657e3749) (k 8 16 0x216af10657c9c9eaed1b12350696ac8fb9ea274924e8d8e14654999b1a5ae6457cfe4dd2f47d46292a3a5897b24e135c5190643b2cab93931465498d976772f26491298885b2499a0a024dd138c91b28b272a551466922332f4054148d1d42c91a3aa0ab349db9411c3594650124e4c6168cd275a2669b87319544ac9928cb848cc2c99946a911d93a168caa349d194154497a271940446e1693aa28cd27328b16e7092f55ef2b0893976c9226a2386b28ca022ea9ea9680c9d234ce92b305964f2f57d1d42e62c4854b851d536c20795196a48cc5374f6a22165ba64b7b2559a0a02405372ae99cbd598c92353493a631d0d8d2e4ea79f69ba4699a2741566938f17d5951d56662496a2b089932559a0889d04ff42e32476024ec85a4f1d24e9ba674144d755669385)))))))))
(br 144
(br 142 (k 6 9 0x4454125e29789b0a229908bb165e88ac25053f5bd6448ca0a572788862cdec3490a0ab3234bc5050313629c339) (k 8 16 0x2da54b2a464b72d6fa9d1192defa7d1392ead665a4aca82ec958c96e99be8aaa975732eba2667a245195c5256ed0430cfa8b919664994e492df55da0d945747d5f54b4f4aaafeb8b76ae524995bad6928dd9c9d46e84e956cb25667b5c659f4167495552f55a563cb764e1669cb74d75b87d0a1255863aa75520a12667ab69747d1158b1112b2ed55ab9968888c9535716654ce511232a0aaa8896b5d4e911112aaa335d1e9595542ec64a92685994b4eaef5744525be919342b2902548ea6855959632c88919ff57446fa2656a9db6b1a55462512aa932ac9258c9535d6344ad37216ae5651744d2b929554de237d3e88b9024aa244ce5645cb35dd6519246aaa5697aa448d1654ce5ba4446ba565d9e45de2455d11496f298a6454d555164689ce67ae1))
(br 139
(br 84 (k 8 18 0x5d9ae26d64aca56b88054fa42d86aa4e9ba25651d649be249db129bdc65aa292d154652142ed2b52986409f4dd9884aa76a2e1262ac8f22aae19e93a4ac676ea6447c850ea3c90a4d9893126443a14956e995568216632d254ada8b254d0950c68b4ea2e2c6aa22d4acb499b1a96ab4dd64d241d4952155d05a9790aad25edd64c04aa94623ea313ca49e42ca3e9523699a167a23ec4ab35537279284fa21d6532abd9d47b2049330d5a2853b11) (br 74 (k 7 12 0x324a52054928235e22808aba36c9282810bb11296a246d6124a52a3e88a3b51157afc06f67f057e7aa7d051164892d05614453227a6eac2a7d0501bc85694652de4b0b5c28cbb2d5926ebecb3a4c9c46f12b89228e9274fc4c9bb57a0c2c4caa24483e93a44b5d2bac82696a5923cb347ca89668f974dd47592e1) (k 8 15 0x24e1fcb5a88aa70a16c918b59132ac8c92667a32462cbd592e88b444bb116c95644f5f8c452911474f23851218a774c9410a52d6ba5d474dd649143f8aa38aa260c51dd4874f498c2c7154516266abd051162d24649513f8c960d3d1932f9391d628b52ecac9326487dcca95c219e43a7a1564797c9c64ab2712630b2924494a1742d135328eb141ae629752d1f59952b8516590b264a9252455914593c87723d0e2651d384c95f927315513865e63062d654a14683146ad244d724f2f4968246ca35fd755ad2f8e92715ac5888c4af288a64aa9ae95d646909d51a25c21c2dd14e4bad49e85d524ea1d51f96a3aa311b55d3fa88c6282a333e4e85ab592812ae1cd7e22c431cd3b2ae5e519895051127a6ede43a9228889132aa25ab2495977592249d70851c9d4d24e51d5e162933f16c972ed8ab3)))
(br 149 (br 84 (k 7 17 0x11b12716d0a4f48759d134bdcf2c93d0529544eee4be96325ba29aceafa7d2b4dd12d5caca9a2ed317092f88e3453d3fabb1a24f5746e26979244bd1bae8993e86eb254e47c56cbc9fa5f3b618218eea72648fb0e22445f67f1c24bcad5353d64d14648662b4f333) (br 89 (k 5 9 0x49c5da325b98b2315e93c2c4b95e5da660c948d2c32549a5cce4f112665ac748c98a5ba3f2f) (br 64 (k 6 10 0x70d5d274fd2f18aa4a3323099438f24dd1f9ea5f1115a4cb244ce2297c7444889888f24c9920ca6ec46923263295) (br 59 (k 5 8 0x93c452344d2f202534cb46d2f8c9274cdc22de2295) (k 8 20 0x4ca1d2f44c44a028c8c9405190ed74aba7e49e7aa5a27492be8da6657932448aca4aa9889a6a5e9b9fc64d5c93cccc4a46221852dd22abb25590b729d92e1226a2192fb1928f24e3256f790b764b5e9254488a7727808dd14e50b243f922aba66a50fa47a3ee18ca545590b5650e18b1148e968987d1c4c54665e24e5ec915ba17114041f6b2e119270c652a450c9226e2404c922464c66ba4f513a49012beaca924496e85a4f112b244b85194a93c70a3a5593346d8349d0e42d1d48e7a24e7098b1148e962be26384c54665e4055127a89c9c939c50b14a64c643751d28a999749157857d656ae14a9644450b474f22b499284a733caf439715255d9ea2646e5e42c2456e93a17112175912755e235124f014644655e4e94e4cc995ab852a63))))) (br 159 (k 8 15 0x4897680986995f44cdc565216755341165acbd4d938dd5654d4b4858ca16c91394cd8a5ba5e93c744665e56ec2a684e926dd12f2529e464761624a2ca8c28d279dab72f7f848d2d3d2fe3ee12aec6a8a142c916e50d34a513252b857e3ec8b1943ea9499374225553a8fa6eb854615a2b6cabeb246e8993eb84264e1404faa53caa41934d4bd615464e85a0229a92b24bb4063222492a7ac92451d708cb374a50ad4b692c94046e93ab08ea3eb855295) (k 8 15 0x649d464a76a55c5591196baab4d3142c8ff534ea42d4b2d23296a744ed2346d2718443a773330d92446aa192aaccd31aca5a2468da4ec9a6ab40d26528c87154b2a5592dd1fe979f6266e18faa28c98a8586eb2464ab555297634064e2af3b22c21dc3332961daf6ada7635c9c8ca96a7a4f0b16e54a331f5189cc8cfb42d2713349d0b7098a912b55e24e8fb8491a4ec95d9254b51d13243a8caf1ae59592a68c5274dd5b54d889118ec9c5351d93beca0a8a37546ff29657976504b55153d93c8c2172548e965d85196b4d5164f3b29a888569baa5a7ac935e4e629418ccce92b3)))))))
(br 90
(br 128
(k 8 16 0x12e57c8d273fd4131c5446326d278ba4211ac92268924e995e8c9246bd5498ecb0a0a46998bd9fa2e991e45eaa5976110ab0abe509961c2af9172bd3f93b3c4adc24dabe5796ec313f45e4e5bb2d3245d2b484c335c4cb2cf20b75e91aa094b892b4852651204224845e24e24caf44794642932e15484b53f93acc93a662667ebd1515b4adb18e15455f9f95b4eccb9398971545504ad99c5c26e26c727eb1a972b64cbc38532448b8cbd2b64ad218e5fd4e821932711264b1c5c54164cfe2e1936d27e8b97ae12de4630cbf19244af49ecfd217fc94ac89fbfd2b2f7235e93328c95c8cff709133fe8339)
(br 112
(br 141 (k 8 19 0x95649765f98a28d593257b3f09bb5cdd3267ea90699c86230ad217e7b23d7a705ad27d5940992548c94752a17fb3ce44a91ec92631d2ef322cec9c784ab24bbc293919c9132447c76f6564c925454afee2586bac7099d9d4b4a94b27d39898d7113c5b3e61b1c8b2965ba6e4cabe5e52c94d45312663b2b17e3589bafd0a4aa4a25759324ba214954bcce18f591a529324e21533d24b3b478bf27cbb4c8bf3254717) (k 8 18 0x1925fcfcff2fab63fdbab32a5130bb2be4685a272b13a9e9fe8ec848f9fe2566752c9590c95a968b4b49d638c99392731d2b5792112390a2f1d11657cac62a4433e7e99a4ec94ccbc13f9d8d645ad699895adc5d925f9ba16349d336497f17485ae324dd7fa2635cbf4851317a5fc2e72a312b45d3194a7244c95649210c9247169ca52af8dac725c9598eaf1514c593274784ab253912e31c9735cbf968f29395e8f3891748493a3cf62a296a7e8bb24dd2fd3912764aecd75193927247cac8bb0cbb079aca9a4fe7a4c51ac94cc9423e959bb3f314bf44d3e176619ba5fcfd521256b9766918a4aa64a990864c9cbb28c9d2bd7a25e90ce4c92a49695e4ec9c8e8ce218812a52b5765a243394ec4d8eb7))
(br 144 (k 6 10 0xb25bd859d28c85264474af2656e2dc99b698b390cb264a35e88125c9930c5da56cb9484af1294a44d79784c9030d1f4dd4f4204c3bd92f4af12bd9caa525) (br 87 (k 0 0 0x0) (br 80 (k 4 6 0x7d5f50d3742556e5694669146bd) (br 100 (br 152 (k 8 17 0x27e6262e998bb95a4e4fe16cb15f5690a4c863ced1d4a69652cba13ead32c9947db6042c5c3f2f4d25b9fc4d96e6f10245a3c56a7d1f5185c62f896748fced1d9ec6c868b8acb3f0bdb8b134b4dcc785a6621a96ced3d8da3e4f58d30ead4b49fc35fe1b6bd1b67dd263b3908b95b512dd5f9fa568f83c9b62ea34a8cf63611aa708dd7e2ea7a8271104b73fd1f518569c5376385996e6394638d6c869416da2ecb93cbc8b97a5995f5450b6d92dac8c736d3f576962a6a5c9cb75465f25) (br 160 (k 7 11 0x3f8f67110452d3fa88a3264914d95553d139388f2cd8b2f0b329b0d5693744d3242c9b51ce4a4a2e17a71104815188b535994fd321e59924f3f545bd4b55b250593146b555b61c4914586b23d2a49d0b5e85db150b86b2c42d274bd8e545634fd7a47c22a5ebecb61ab7) (k 8 16 0x13f4f45bce49ba732f028cc2ad2a5898d8cb27e96d346da7a54899534fb45c4793ea9518d8a9b2d2a52b1b3889fa5a6125b6992885a9a9da5e6b13225d5a6590b8d8c530b6c6b9525b97a36cbd264cf3890b2dc821326797a7130a8e7215593cbca7b2ca4c6c5942d56b1a5e92b4be1a96ce497c944c9968da4a3125a22b2ab29446d89b1cd466194dc42de9a42a4a5351d9c85bd3539c0886a4a9ce46d21ac415a49cb6c95b881fd96db25525125a5a266de445be06929125e5199624f2f32d5a2dda18d88dcac51a5f3744e9a17b91665bd2b44a9036d928bd05d5692b9685d9e856aa571a691f35d7a8e9c427b9154ae2c28a4332c2e44793691d5ea240953db8971244bda68bd8ede672ae8968aaacb1d5755a25b1d59571e2851996692dc9e8d7131b0b72b71294d5c44e3aa9a77390a346ebe8b93db8aca94c969351))) (k 7 16 0x12a3c91aad35c9f11a4ca4448944244351b57a2f48a288dd2b4954c9c442a72a4852d3f97ab462a449f27eaac6c96ce6c2811fe204451448d2657e0ad58485408b46ed94b09977d0569ba96a045a512648daf5b62452a2648d205477121a0b54d5685936816ab52d5f4dd4350230c815e85b9fed731ccb16e7f8c4812451b511962b4d73fd2b97846df4dd2b63731)))))))
(br 87
(k 7 13 0x18a70add250a92cd8a619b66ec44444755494280ab428248c6521405b67097e9916e97899a3693a849d272488fb257339488324512c588a324454d24ca5374c354a021128cadd271867da16a95e888cad195a5292a4aea6623d3961a4b1b28292c2dc2c7)
(br 84
(br 99 (br 97 (k 5 8 0x4acbb12a50b2467192b712a19cb764c44a59b64aa26ad15abd) (k 8 20 0xc5887978e19dc6c88cac94a5f1313b2727629a569984992ae114abd3159614a49b8414ae1486ab2f4049da66c9519293255a4069a2924366222b2494b74c50a34f97623c8564a565845230b863636c649433d2374d256a8861386368d2748dab43693a2855ac588c5c65a725ba7e8d9652f445d2b42d96aca9a42a5e9c92cac90b7d0bf255965193a8da72a51363da564ae369ca04909464aa52b770929568b725e85a8c8d0b77091a80b2d1b4a5396e8812958a7d051a165bb24a5316728b856a925eca494cc53946494b74c5296364f4253752fccea8a368d2a2ad13a3685fe555a52b1622fb)) (k 8 19 0x264a7224b746cb0a96278a55187fa2e91c842cc64f2cb35c4da36c31f6122989428507f2fd4e4a5f6a38d95d2f4711197f91945d298dcc5328082c9174a4ff4e6624c61abf1044f12798a0279255964acb30f275154a51668fa544a8f2255b66d196598ee2c92a4ad428d8888d9f6a723e86a556ec90a194ab43244a662998d8994850a0e2db52c4f2fc6d4f40b4a528afa50a74149f6226554d32a1469a3ca64bd56894a232165b1428c9b2863610aae8db174ae225b8995d53913e1f4d229818c9f3e91a99444fe792367f93c295235851b0fb118b92329c91c5e1a90afc13d4f27e2e938a77fa8d9646d112ddae46c27c45212dd86e103ec8d964a63653c2f636a79d84a5234f89e6492a3257ecb2b62edd))
(br 81
(br 99 (br 112 (k 8 18 0x22e99a4a8d24a3aa728112245a1436886a11929513345c489ba4aa672564a9a88925536169cacc939428dadc648a18baec36a7242d399f9272d3170365a2ed392de3642d3945a944e67e33894ab3178d852ce5690ea368d22b88a2685291459512941a27e8da443232519494495928ca4445a3685ce44a4e5691168da447a25e99a2d3f19c92c6d0b45d59248bf1dc9b17e8593e8b4fc8b99c94a731b30889b25594644fe668bc6caca32cb2dcaabd2728c96e93a3685a2e9d) (br 94 (k 7 19 0x1552ed39041348e65291b3ed0b236af91a93a16bf0cf9b1f689e14a8a7e4bd176f13126e3692c5d221258ca1623d365ba444a4e44bd39458bf45e36911e8691c47321c7da1642d272357ecd939b7a2e9124849e5e103412364aa4a735112992a5e9ccfc4d91a93a168b2662b49ba4a731b3094924e989338ccbc4c62eb59f699c6c379f68dadcaac92732111d9392726e2f01) (br 86 (k 6 15 0xb2aea1a0fc8f33d3634885d0438d44a8c45312634910b3a9135d43488a54aa26288964812550a142551c50b36b2491088b264f01) (br 100 (br 91 (k 4 5 0x1bd1b10a4a923250aa33a36fb) (k 7 20 0x9b22f2747c4650b23522504c280c94858cf114e48b9f61225d11d654364e45f3ec59274e6eea790d8988d25446168dd2546e1227511c71204a124a88a35192084a9d4a11118ba4a8d258939339da271b10d4a1546739afc939368ca6650531105019291b49c9b88a72bb)) (k 1 1 0x101))))) (k 8 18 0x36c8ba6693c04a12be92aae4967ea7a9614e80a4abd36e6e2ccdb4364e49e664e533495118f9511424893ebd2551124aa892a53b6d0d8d8bd4fd0d7d91149492a22b1a375165c2fea28fe248fdec236228dd7c58d5119e22104a18d9fc59a3688997270b337a3e9b8bb24d713e27e1a494a745d3313e3fc6d275e893922bd1dc9f97a9f4349faae5f8b32f64a4f62317073359174957a86c6d9214a4ec5d0d485aee123e2f6367db74ad))
(br 78
(k 7 15 0x468e24daed231120519176a10b746d8e4bd392dc45d8ecb80af4659b6990b72648180a948885ab28ea4cab40da894e45291abad25212e2146922ae42992041c48363a8622132bb8cb144f90b46c44c5c6f25e9ca368ba3d7a4e542889860975762693d048d9bc80a3ac35b8b75984ad1b278be0d3174f8a77fb2c90abb112429eadc27cb362a6576e1)
(br 75
(k 8 16 0x29e8fc4d3d186955b93ec916ea1095649c280b74709428c88db856ec50b74e592324438891e2ddc262acc0a7252164da2c23db7171276d901899859222643b2511509222458aad2b29088d5b52120c5522e90a4622485195091913e509365389f29ca14cc6c167012451f4c50a235332508dc5d2b31e7a2cc67a58ff49db71127ea793f3162e93936cb12ab7648449923cb1463a1a90a34911211e53e369669921a3b93e63a949e8f2a170888a3e3da7229e366596ec96e95abb)
(br 93 (br 86 (k 5 6 0x11ab08db2fd8a911b68b9669904aa44992857b01) (br 110 (k 6 12 0x27c9170a36a8a4e4d92acb2dc1fc95429964447b4e427ae126e2ecb4f96e555313ecb753966c90aca553d486223c9211e6724f47925636a1) (br 94 (k 6 14 0x6dc64c924436cc98c93647d8b3914a23236cc56124532508a170c6c9ea424a9226dadc235c24493d4f96e22c872254a385364a922245322449b909598c833a1d3d09b48c8602cb) (k 8 17 0x4442b31727d0d3c912cb222d716663986a12dc22d4a4f9669948436a7a8ea1a21a8b89b4f9b64aa648b9324d8bf4ac4ca56871e53e4a9b6858d8449664f53626d224aa141247980a8298845afd229992885284b311b8b8a2808ce3d84da37172cc8bcad0b3d09529ca546c998b86738566bf1535256695d2c4694e59a4edb88893916a52449926c0911b57e8d26e2eaca7a21c7942a7c4f53f2b254468e15292a4d9598ca4f0d6582851f9588d8cefb4958e86a5442cf56ec9242525666da1a2c645a649b28438a3a3ea7b21192509b42c8daa49546da96116a8a347d47642918884fcdb57592851f48917e3ca844fa44444914fa6488932a523288a6e361332136d6e0874291290a7c4fa44b70ff3c9229b0914fa6596c5)))) (br 112 (k 7 12 0x46d2532c4f846d2589a7d22b7254c301bcf71b4e437ab2cb2dd3ebd091658e222d1b47888b2519267395f9391747123d11628894656ea5025516bd2fc45d7a5fc6d1e618c346e728883e8ce8f93e479274f5042a88657d1f8da7e338e6c35ba844892a9c8aa2445290e223398a508a53156eb3) (br 98 (k 5 13 0xb72fc1a4cf204237291a75a8d569365296e17d4959840ab4b716e5286d569c48350c4519) (br 94 (k 7 15 0xb714a6e92a419364c47f25e5f93e26d0b49d2f4590b339842048d309246d569131bd1b09146c5b4abed255b8ad2dc8da72929364f96e9147b249cc844bd1d32ea28c9411f56e32cb72851d9392f49d2532e2f01) (k 8 16 0x272b7149225394897546d6e618a15997f11223014645462242a324a847a3485c44951514c4858d885a4f1b88a957e2153626c2351d88afd421314053342c953911a319368588633c45662348310e37a769f26cc30e2509123a91a8b1011ac711bc694a91a5b0aa5fa5e44d1b1b65fd445fc9c5fa270b45984888c21c44aabaa495449a89512371245e1625549404a1b699c35b4555622616a2989114c422d1b5462280a6231b884da16a89428ece497cc50140911406ba44471205014aa145296752cbf4bd6d3f8a12632f266309f75746c6dc464e4e494c46166d5689ca9b1327c3095a4892b411364f9135692a44d232527e256361426d1849b21626c3136222ab9b4912178719d1b4a91b9ebed6ec9))))))))))))
(br 99
(br 141
(br 125
(br 96 (k 6 14 0xac8b1284a5a6b06b397f1929b2d4f5390a34f462afe7257e6290c749097e28cb120ebe2dcaca731931451e1543144bfa6857896b7314a93a95f31c4423c7f67d3f4f49fa8cbf988bf88a4317) (br 100 (k 7 14 0x285614453129645d46214a35d89b28d6e5f94a58a444f976518714c54a57431083568fa8ecd481428a128cda2fd1d51d2948ce49ea8a5fa96a4a329c895a733f2933127a5192add949310c27b296b24fca53768e4c46d294dd8b89bcc622a911759cf29e894a3b51244814a898a528f22d62b5) (k 8 19 0x1355649696a27e7b13ec3055351d05bda58154a72968374bd38aa45bad6e3290712342d52e9fa0a629baa9152bd94d4410a5ab749754a5a27d2730d3f25cc0a9672810bd2d65211e51aa502890a39025bae652910816e98a4b9120da52a14a35ca845496a5365ab1089b4917475ba41454af4a39f91d4889aa3a8bb753f1176e90689508974fd632109aaf4449bb292d4a5549633124225a90cd4bd5343daca4ba9a52c1496ca5724d52941494a8e82af5522752d484bd58885122909ed8b1917f4f8a9224b1b48a92eeb95282bcbf30e72b90bf5c943452c69a988c2aba21d3a2be87294f252c8528d13392045793a4ac845293646a45bb11)))
(br 136
(br 97 (k 7 14 0x5c99260d0c609ba594348ea62908e12c6fe5ff3e8f0a52e4e19c86495b4d5a53110a4ba625bb84b154a4210e829c2dd294b14e92127a58d344ce9a3f296b59068713ae160c7c18c8ca1d17385822e4ad2944e95a52ce54b6e919386632f0ae4e94d21c636095211e9512aa9234a11ba9d70962af) (br 139 (k 7 12 0x99a86dd5dd3d091bbad2a6d444f53357d37a8951a6a6214c452a2c92c6d2a90da324e19895f27d3d27b7f4bd142c51e3f93515b3150d334dd7e4cd2bac97d63581574dd97895e7d779eb04b493d609bb21) (br 153 (br 55 (k 4 9 0x56543b3898e05934e66eaf23cbf1832f) (br 69 (k 5 8 0x23c5f1fc60b26aea72af0f6bf2a2aca8aa6c7d2f) (k 8 18 0x5f95eb9384c92ba648629a9028514240992629246d2cea48e1aea44a6d149e84798c831ed0a158bf2be724bb046ec846099215f2b57549a689f21c8112ec957443902c12e55a4c52f9eaa4a39672575751d5e31ea928454ab4b13253e51d675f8609532b262a1d7535095438466e8db57d9ebe15f386c6d992c5f26e4aa1ca6923138f8afb04dd979843251e50e8eb3a6e55d6751dbf5793759d7e5dc6dd8c9babebe2262f90f6b5ed430a314ed63db37632c75f8fa5e1b152a2a4221ca3579674dc58eaeb3abcfe66caf51d3759d7e1029ace42bece910c95691aa92cec1af8bed45435155926a95d3430ac75f8f8c13765e2916317c2449d4fddebe59d475795f5f8af90e318f6c1978dca194757d1f4beba6d83db04a54c497b3854976dbd7d1f958dd908c9152c53743daae9aa56c1484c245))) (k 8 16 0x3cb6697ce54528a9d48412e87628a525c9d28dc2c109521c97274a1196a56095a588c12449797f3964d744e55d48a8a4e8970ea31a9a439c35d60a43b11b34be724ea423850b608ad324b11c231b06bba327290843b14e1608a52fc4392e4e94ac12b42958295a72c92c6bb950bb70b124bedad9af646a163850baee1c8fa56c7afebb9394f52ba3aae4c65e294ad12a4b93a5095a5c4e15290ec132460ac6bb79))))
(br 134 (k 7 14 0x2729693d5e56b6116a8ba44a1152618db4f56b31095993315a93aa288ba77319692ba8ac496949a889dbc8aca92b4a8a9d2445f9632d2eab090aa98b8aea629aaa498a2f2d3e85d8bb3d8a6339695853142aa45496298cb586e105a8faa92c543314e19f8e12f4b5474a1b4a63211c25347d58952648bd3258719) (br 130 (br 144 (k 6 10 0xbf91e8f91d28cc59fa5c8f84eada8eae4b52f42f49d3890a9caa67e7b16d5ca7248a326591f23e9d23491255c22733345d52dd) (k 8 18 0x2d44cd2515e5fde48f5292259d792fc8f5a8b723d3d28d4222c4bad53362ce42d6c227f2b4f6722d4a334da4a69421e4492ed4a4b8aea9a42943395152d2cd6496a7a09d1d57927f3d246ba7d167999845b91eb530e72a91614e8c3969529289ea4a95a3a7b19c715a8b3a56aad7caf4bc6f2564887b62942b50e12caaa50b0d259cae462af2aa859cf65f92ab50dd254cbb3a74249ba4e8d28f07b5349723d6a999758bb14479396253b797082dcc332ece47b85534904ed24a92e54a524b92a52eb110aa89525889d18a6d234dd30945285512c46e4e4dd228276bae1284b13e85297a50aa258cccde2a4b1376f2384bd2c51627539295512f4a12c4a961a4b191395aa8a9683753f99d44c3548b52f462a66b922d2548861af2a9496323754225d6329)) (br 139 (k 6 11 0x5a9524b44faa4b598b24192bf21cb15653d98b04b915529b515495b24f97a28c92c4975a86ea9a4bd553d96ca4929251472d4c59216a64cc525b8ac64a5222fd754f63ae1) (br 133 (k 8 16 0xbd324a12c498b849e86eb255998891554c98c93756ccb9c84f6728cb04b10c63a97ac924e9ea62e14589ece4c952519192a4ac422d7eaf95ee11b95130491284a92c498aa29ea8a9ca3ae11224f97f28d929cc648a56d1f51c589c32711f7723e870c9566623745f5dd3721e320eccb9c9f4a61c331233394f49ccd51d308e14d448cc4a1464ad2c4dd0c670a76c937d74968a5d2458cb5454f559709590c152cc923d43a493dbdae2aec745097adb9c864942549c34b1ba65cf4475c248afcdb12264ac66215b271b697131709626da1427ca6a92ce6d9679fefd3932a254db649795c9c258ec44ed7ec7afebba3e9fe8c4ed9fb38955c536bb9b78794ad4ac8bd589614c559709594f49eb86728c8afaae23de4a3a9662eae14ebe8f2af4314b566bf31a49394a531464b16d88fce66b25) (k 8 16 0x325391c33525a9aa6692ca4aecec70c744b5492a4929b5c24b51d25ae19c94923ec34cd25948b130d258cd34315c28c9922d45ab25125f157c798fa6ddc64a9270a322665acbcaf27d1249cbf5b26a5e9359085aae65226729548a3a76aba4e8f23a94cbd1f16abf70a32143394b4912a592dd0c99a939929622672f11664a67351395468e9aa3e96c95c21f44fcd49dccd25192c38ca3aa517e4bc40a8e5ad1647d2f6192f5a5675dd4799cd422d332d58a5bc75259c848992a4cbd2b11661a673517e8fc945f9471d708c938495993591399797ec792f2bd8692d344dd0664cd53b8c8a3b84a3af5590bda38c39bcd45797f1d90b045aa4a2da329234758d4b4ad1e4ed35574fe2bb47aba4e0cab6cd52d1c2b2ab29ac8492ca63e97)))))))
(br 150
(br 144 (k 5 15 0xc12dc25d9651aea2a4b96e8a0d5d82b099e5c52b92c4d434bc3864a4fe5e65c14519970d2af01) (br 134 (k 5 8 0x16329295354e5191222d51958a62c925e65865cbd164be2ee1) (br 125 (k 6 10 0x1355c96b394c44952ba098f282a55f62ea6a728fb049ca52a1c742528eadd3949572306b128cbf4758319) (k 8 18 0x1554e465b84978c93852f15395b07069e8dbbcd0470860af264ce4faa0cd45269ebc94b5268329292988c14a4e1a6a7211341324a0ce4574bf2ce7251b85293e85853d4ad4da0a62c128262a533914d60b8516282a6a62c11833918264a72b7162cb5a8a4ad233d934119246dc432682b1192b953452d933114164a625cce4a48f25c9494c5924f67244e56e192c2c6d89cd04b51c32585c7c4accb4e6823052932516bc8e13256b1d157a4ab695a6255d3165a9a1925cd055153464a56e14c64a5e5550a9c2ccb4ad834124a97996e114d5694665ca62717060b24e15162e94c649aaa6aba5ea096aae855d3560a727d1828b16e65a72b5859412ea5fd4d4b19270d764a304b72974329f2f8e8e14bd1d4a63301))))
(br 153
(br 147 (br 125 (k 3 4 0x5053b51d29) (k 8 20 0xc1337735a4c99ace49aa5ee125f4126b2930a5fa862eaa8b24bb51e8a5d52b44c5c98adb4be7212f3695a8b272cb336a3a874b0a2a1cac4ad92dd608cf1776f50cbf10e5fa2d3a15a4e8ad326ba97e8c658f66da5e515bc32c7b204db3695a5354c440e1a398d614d59b58d2b4e58265947928e119e928c29d3748d88c844ac6da8ca5a568f1b6909ed4388c7cbaa5e57696bd94b9589d6d9614ad3790c74385169c961a090ab29b66594632cc936e5e9497b32cbb19697d4c89cacdb88c64304a32b5635ed166d8b9d5596958459b763324afaecaf9b689cae231726a2fc3dcf596305515165ea18bf2c4afa534b2972f888c9654e1929170b188d7d4151d292a29ccbe3256d1732d2b22ebf26b4b26b3d26b2f8e897ab6bda2d4b0a537496cb4ae264d52f14b4ac4eb2d7b474752990c053b)) (k 7 13 0x385ba598dd9c870aeec71146421d3b6588b32d824dc8b36c6e92e59aee23170dd304cf88a332b0dd8886ece5255184a5355493a5ab759623c5ab2ca347d2e0e64b8e1b5885d5a2c5050e7097b4b14f9ca8e5fcec5f8fecb4ad8228d3b24b2b67c4c6089aa72cf21c234954d5bb29888c121e3a18b114960afb))
(br 156
(br 147 (br 125 (k 5 9 0x1465bb24c51469296eb917ebaa7a5bb0429582519b71948417ead2dd929098b0d) (br 136 (k 6 11 0x2d2db3072b155a9a565ecdb1b7134ae9e36d1342d2bca8cb2ed7b36d1342d2bbca2c2fef65da16197134be6a324b96d94f33cdb95a4242cbb48490cacdb29890cacbb36cdf41) (k 7 20 0x29f535c53f051d5b42d82949927d0ad20d2b60a5264a2d6910b51d82709934189cd4aea9a2d5c3312829a85eafd9270b222e4a4a569bb867a6d8b4cd4bda574111ec92e4a0b8627251355749a9b670c96171f25625db72126ea0ac62d706576ea6d9259ec746d92b36e8292c64a096a9e9292b695d3c9aa8f5d21695d06262fd3d929414be324d4bb4ae430108b2d59290a330d))) (k 7 16 0xe14586da7587114652505e96a4eadc4eb845c93b35464a96e85c9525aa747922d2e524ab8af47e96475534d511cd9ac8896c3e9865acec62a328b32ca0a772b608c1494a367c4d0509d2e4b55ba6a628dd1829e9432dcc16ecdc6ec7e228c8c54fe1afb))
(br 159
(k 7 17 0x26cb153e86cb4bd2530460d8d0547d0d4ac2152b9285ec5d8286bec9795260a5214753304cb2a2a2cbd63146aa9654a67a97d0e2e4f4a32fd4b2969ed0c6096ab1a972f8e92953d1749642196569931725290992b529a9ad3e1a494193758ca7a98b040db1edbb5ce5292ab4c14f62f434851f435f60c998afea4a02c12dc4768270d361727)
(br 147
(br 125 (k 7 18 0x183412e455d4d60a8692cc4495225456e4e95214d2f62ec920c536eb551933b17f470c1d7d9f5895f2b60c65351438bca495895b04b3a08c14962e94a6b2105eb06820c9ba97ec18ca5290c743069a90c7c0b7a6d05822d45452b60a8b4192a6a183252934d98a530b0b13256e2d69a3255b0d) (br 134 (k 6 12 0x51488a5e9d22297c84c91c2649f4284a52c4c98894656a9a65a2c52942a292f549622a49d5689d5e84795aa964c5c6595a262ad2dd92b5) (br 136 (br 146 (k 7 15 0xc9234a511ab12b4a9aba95b7464b845c951245495696270d1489a96a8a8a2c4a52a349224459063d90e2a94ac92e55a254a52e4b7101a5a5eb328ca59474d226ad3694b5d52f50c50e972b8e8a36eb04204a525719225824644958859c5d729d0cf5c9c25898321) (br 139 (k 7 13 0x98a8c48716b7a2c9b1315f8febb08bc59b65dd8c58f165d9b783182a2a529adec58f164c596bddcc4ead2b1aa232cbb90983433165ed364bdb62fca7a3c5169f6f1bb2f65c4c30575645622934f33d7754d57899b72b) (br 160 (k 7 16 0x1b5a55d45c9935d0c665d4caeafa325ba56a3a1927523a95a1ca4949aed348eb3d165a4552a258d748eabe31dd45217f0b32d2b1b96923b752284c6baa9a6b0b1eca1d2c45b2c1d90b28a872b298a1aa74b1ec9bc2ca59632b37b040c245ab4958f61d516569b4a597ebac7582792bea6d14449425c96252ccb2bf2b6084bca34399e6fa8a8a315169d0c18e962629ba1d4cf4e8c52c4c321) (k 8 16 0x12b36d2f52cb4a74a5d14b487b6792f6ec84988b130698d2e563db049596960575609694295352e8a314b1908314c3492253a13160a8a4eda5992aa98d2433d824e94a589bb191474c52f6091f262a69375342e8ac9ae83847f466bac115da5a174529295a2694c877e30426297b248929b49465835d0e1aea328515da5ae685d1521d886dd4418c98b85835d1314beba8512faea74aea5321d184d69685b04aea14ae9129d0f2d4b32a4a5321caa2ca787b0c9524b9d45194c6ba5769abe87932489569ba8b608aead34f2ba614e8c1284b12ba5a6da469ba8ed3e4379)))) (br 133 (k 7 14 0x117b094145cb5a494d989419a9175e602c10c1276825aadca0835a763d946bf5bc8f8b96acb11760864b06ba5196ea08a5c05419a8b794d5c292c94c5012e5220f22a889a3cad45b24b91925cb856a256a3a3b41282894c4e12f2b4a8a257755168223cb347ea22d541708dd2f662c915e38571324dd2b6f215a59b24791278244c49cf71698d2456a3a59a3e80ae58223eb9113c5d253b25) (k 8 14 0x5752519695a9697dc4aea9e92867a96bd97d943e91692cd529296a08aed3d41a18a5a7b2b257714d64a485355e52597c7432d2fa088b202a09b72f12f45b2d4d9a8b516b7928aa8d065202f517474ad835715351eae95b2e420a5d257b32d2b60d043252ba8a92c6aea526ba4ad6ae10e133e8eb8a6b2192c4c9794651e022754530521a0901304de50501474808fecb5346099280cbd165052f28f21045ab6c1a387099f479589130593134ee4b1928232d2b495c2504c1325454ae3232e524964256d1354d7b22658cac586a627abfadf57ada56cb2824f656b9ab7250bba78fe4f6fe3059e5194f33d6233cc1c18cb2ee4343242a2a26515514d95350d9626abd384c92d4648c92b63a9a8ad4c6a2c1adcbe0317)))))
(k 8 14 0xb9374cf4c45cc94384b1305165bd4b9286eaed87114645b9470d0cfa1a5e8ea52183435aeae2f6de2d4b128cc1b1845d8c98cec9dc949db2e0a27d5728755151a1ad6bb5bcb499eae84dae495284b36e96b60d8e231703870ea5b0d4188a322c6b782cac4a5414b8c52a4b12e622b09462e4b52c5962d2b92f64a50445cb554b2c5056e1e529579225f9175cc4488a57256e8bf23c9da2e25ccb4ed4ba0d5c8e8bd5b66b612561fce145a2f11135464b7a3a572560852d2b3793661a2f112764da9695c959f1326e4651d45d37a189f5bc8f256cf256a5acd6919ec2ad29ec7d37256469374f50a308794a895ae53a4dd1f4ad22dd8889badcc318c9bb3c67c7c4897a8ec5d19609192769ba7ca5aecabcae4afb)))))))
(br 96
(br 144
(br 128
(br 106 (k 7 17 0x29d4f2648ca2c4c916a7ae2576ca51ea622e3a9aa764d64b2726a17b2354c1165e92f9350d57474d53b93ccc29e8b29f4b4953b93cbc4c94e45a3253d334956554d3b93cac348f25c91d4ec9c9735d1769de5438e1c5cc964e4ecbd9a97d1dc951345d1b45da4ebd8c8a753d255bbfc4ce6a4ce4e5bc4c67a5e49d572ed3b50e462a292a86bb378554c543576d62caa2c64692e66b17) (br 142 (k 6 11 0x49961679bb27159979733525eb722e4bcff45dae67dfc4cab297a57750bd45e4e9ab2c544e25bdac9f86ee2479524b9939660df274cd3f2ee2f43) (br 76 (k 7 18 0xb72a416b7d715ad2fba16545deae97ac3492f2b1ae298ac292ee455646bea2e9d9427fe64bea8e7fe264e9c865c9c7fa2e9daee325f439195195493b3fd474bd6ebd0939525baf64649d192dd374ae8e17a2f6db2797893af4a98bd940ee9d176bd8c919b68c344d6f59) (br 94 (k 8 14 0x53a4abb2ae57b0c4d596a5ad73f15f471973b0ff2874f1bd762d67e4653911e45aa55f232329c9524d4a97fa87332966595e6b854cccaf91cbc4fd4b91cac99aba1fd4353d3f5d89f9473511f2354c5c374cf5193551c5f53cff998dd33d5f130b152d236599e07fd7632b16e458b424ede5491621ca2ea91523eaf2929a6fa33c6f4bca7d949cad53b3fc464a9bec5f1258489494554afa7a66918de92ce66a29e92da5792d250aa6e327) (k 8 17 0x4ec7591a26938938baa46e9134be5a8919e2d8d62a7122a5992e6e21ba9683b8907d3754354de4aeada96c6461a2e20d338ca75622329ce245a254854f4aea5a6ea7a929d4720e571032b754354a32ccac48a09d685631962539288aec64894e4b91338c912b12e83e8aa4293a35ceaa92243c9bbb94e4b934cd4aeafa3ea7a117619967d4f56d58d948c89522c9798dba0aa591a53a26add274e2b68b3a196f59)))))
(br 127
(br 142 (k 6 10 0xb1cbd134ccb5cfc9993f4ccb997ac2585239ccd45d8b3619aab730699aa254597272669f8af10ebb5993f319275ad334fceec5) (br 136 (k 8 17 0xd51aaa0aab51214891c29a9529ca92b4aaaa09d4328bb49eaa2ac755dc99a088b132a9b4942163650b453b579a132a498a4a945911ab412877a9d13a4288a3a93462a4e2aac8b84bbcd527ae8e1c297445966549424a81e5c293a2cb3254c8aa6ba7d0b13e8ba6a941194a14eeb41f4eaa896226854967692965997755194a14ee3493a6a2ccfa54870a6a8b254a94edf435d27384cb314da4ac4aaecb49d53b6d) (k 8 16 0x4ed4712fb19f695a462732354d6351edeaf196ab941b18b5966a7167255067660d8d5e4a0a776f918a0ce52551e56bb0cbb19ae7d8d717ac6ce4a0aee764ee6ea30aaa736d6352d51d7d7096b4b5792fa95a7325655aa55d2f51d2b5aeb230e6a2dea3df5515b6833f11629932a08a392b5d32d2f4942ceaf7d1655764abd709416297d6b4bd6ac9c9ca566b91e61956338fe264c5167393545bc9576377334b9332ecb1a6654b554607f385165b9472f2ca5eab3614e5694c6960952a6ba5eb54c55b64f1f0afa385accbaea2c709aa3d2664b266a5e343adb4bd1966a9c2c6966722664bb845396e57b54c54893352e5713)))
(br 125
(br 140 (k 7 16 0x4ec7d0ab45ccfae8589ae61aee67d74ea1b6db410d7a089d67df449cbba08cfbe941b6b1a36a652d1ae2898a2c75d2eada2ed2b969335904fe471b246a0abcb730cbb6b853ccc48abd2b67af4b2899aae732155d49e5ebaad6524b9a19534ecbd0a397a2d176b9279589dab2a0d5d5346ec6246bd2cd1f45d762ca8f90b6d6347d2d6a9acaa0d7672e1) (br 141 (k 8 14 0x27ea1c8caea629ca8a969434fd451454b5ae5dd5e46e12462747d70d9454a866292370a6447a867096e1236baa4b797af425f5d70ae24cada50c6baab2f5ea5b59152a198a30cbb24dc2ac93d4c88f29ca3244bb5ec5c47a5e2dcdd314ea12ac3b88a32ec6eabc3e93aa922dc22557d174c51f49d4c83f8bf374be2f11256998afa198a2676f22cfe28ca7bf9234cd7e1fcc522c27a562dc995e916af5fe6e2f4b8d44a5949aea7252531a8b8424ca157b165e18b3750e2f1d) (br 136 (k 7 20 0x2ad1712e4bd465793352cbb2bca34587d2289728cbb278af2ecb9264a32c93325cbb318a32ecda28cbb3b9331771f2672f59a2e2ba895a5595245655e5f946592e4994ab84256ce4bc9e1fcbb958af28cbb36aa625cbb318ee2ee2f430ab2e4b135cbf12eb39988fa6697accbfa586d2cd5e116995db1495a3e12a6d57946265763b8a359adc3a8994a98a50d45574c53e9a94e549285239e8bf2c53aa9) (k 6 12 0x14f49d6115750d2e518e13764f551ba6288133dc25c5624c97a911432167e2c4bd93b5c50ca9589564c861cfc6f47d7abb097aef4953d7b58d414f455a7b43939771d))))
(br 139
(k 7 14 0x2c2266e15f57150523ab891d5e4f5518b5ec91b08a325ed649eaf6316199c748fa929ba3611655996a3045aacb36e997272a262a871baa87f236e12f6559966ec9cc5488c5135aaa7a928a13166ea19fcb18df4f133ae9331fa36bf2831f5d853d5529d25526babb1ed1b6348d9b45d8f68dcf5af11)
(br 140
(k 6 12 0x2aa9ca4ad51952febaaa99ee124e28efe2f55e51d7e4e52767d0433cafa3d645564eaeb0622cafa3d4ca3a573b15e93c8c2bd6346e8e51e6f35)
(br 141
(k 7 16 0x2e66e9997b554e4264bd57afe544c5386de2f4b78f8995fd1c41a575925617aaf5fc53dbe8e9b97f1d2f6244fe51e3ebf97b5fcec23e4eadcbb1591e4894aabcb128586b584aa568731425d395797651b86662dc4a9fc4a8f2b4b84bf3153217eb74d52b5396b1465dcccc329cee27244cd49911d3753d57946e115e4c94258b151630c9931461a66539329d2ba5092b556fa7d14e2bd8699932a4cf55311)
(br 142
(k 7 12 0x1c25b8af1f477628ff4b0e1a5af63fa2c59aed332565d94f52539458b4aca91ce4fa594c52753262db52c6a1a6e5b69f835bca1aab51a08b2a6b4f50d3799c9c9a9c25f98a11e2f97f3514e998be5fb842acb55f996c5459333f84f18d2b1dc7098a29ede8b4b845d3d671359cac2712767f29e99a77512dd464d47f156b716b0fc8f45b155f13)
(br 159
(k 0 0 0x0)
(br 137
(br 94
(k 6 10 0x52c41c9c4d5599ca8333053a2c7b41d8c93d1c4d50666d6b52e8e679479185eaf0cb1fe4e6795f2b0fa2be8e91a7691)
(br 84
(k 6 12 0x18b11384d526457a4e999395866a446a6752969395f231ab3b26693aae3da469da0c4cd564c8d554ceb630a7a588b53e4e9995e4ccaf6ed1c2bdaa91a772b)
(br 74 (k 5 10 0x911c29a95e2bd9b25ccf1eccb9396f470af5b9c21baaf25ccf32e4f2b) (br 59 (k 5 9 0x266a5cd433d1f99b84b708b13c7f5596e4b9462459727) (br 54 (k 6 15 0x1972731452caece682686a6918cfa3a764e475ca8a728f128113940dc49918a5bb5428eab2fccb45946e128e5c8a71f49d9c88522493272448e69d29ca12bd1735) (br 49 (k 6 10 0x1fc6794e51d514d5174b08f26a7f5592e5b94720d7e67c9ca0a7633e8eaaa57330fa315514d516af) (br 44 (k 6 12 0x8327b392454709d63673670fa6e8b55195f532667094793cac1c539292d50e4cb938cb4d4fea889a9624f622ab25caf1d4cb629322664f64eab24cc332c9726462a465fad49ea829aa8dc28b) (br 39 (k 5 9 0x3154945d2c0924baaccb4596b2708b4ed75526724193b48a8c3e916af) (br 34 (k 5 14 0x1161eb1439544ce1f522224993ad744d2fb8d5b43aa7295b752d) (k 7 20 0x27493a969ca8caf26a23ea0b84711fd5954ca99972748c8fcd67218b391e899ce4962649325cc332c629d419d565a942499865392e8e26651b84c51fc559424b95e51af727418cb1465fa3ee11c47f16b51315228b139138912bc489fd17671c26292e3f99e5455e51e662229ca4b4154c5799f4793cac3ea7a30c7d3a9274d5231d51622c9611675b1857a2d3b418cf2bd234ee563b))))))))))
(br 147 (k 8 16 0x3844297250b3ccb172d528250a54b48a22e932284cf0b950d253cb84ea1525c9d5516a8891d5ad428ab284a9629b49c9721428b368b94e4519766d378b4d764a3d19ea8996628b32545dd1f496caa89b6ba4d2ab7d12a4095d5e4349525111faeaf3b90a391194a145afa272349128ba0870d74aee54646bbad2bb754d56d5f66628f49224b9928aa91e62966151945108328a04a94ca74aaa8a92a6a3a9aa20c95354cb496ba574834975a495372832b556fa7d0793e8de1d5512849caa2a485d1a47544aaca8a1c348f218d12b1458a4d1ca4d552b1e4b94086f5d4891e52add) (k 7 17 0x22c54a4a54d165a5554dec60c5a9a6e8b2daa9b7aec2565da6edd5a5917089d1f53d6296d4f553330c3b6861a749a384ba3eaba67a7a384b76ed2c2454714e52499548cb62a2e9638430d4729e96bd9166d6357d14e33a9f3d1f4a58fe4596edd2962a5176f5789ea865498a5bd3d6f1fc50ebab693a6ed5c459373f9877b5d8c54f54f2bb4735e6723)))))))))))
(br 139 (k 8 15 0x286a8c75454f4a912f4ae92a19519e85fd25451629ed445697b5992b84294a95fa7a0a38e9af4930e5ea292f9bcb4af8e15454357eb224ea1a3d5f2caaacfd6235ca723e7a11ea308f51b5c428fe54a9e5e1527117c58953491172529d7f312566b8d729e7a35ca7ac8631fce132cd729c65a8d1e4d55149c55d3148d33b3ab24d4e1315519e9fc99ac693a3ede28ca72ce7f17ebe0fec38bb244e7b326a39a869e94391a678b0a1315679ba629ea4617e679f26a918a99b9af99b5ca29455455f4c706cfc9d7e5553d14656527aba675d26a64ea262e3455d5b4c67b8126eaa98d98a7b4597c445faae4b93d28cbf479634eecea193f23c569525eb2ca724e9d952bf98822ca998afd6f6b9370bd568bd64cc451a633d08f569225fc949f97e9ec749713149592568ad2f63acb15245b5dc30b) (br 136 (br 149 (k 8 17 0x708e162a4eaf23c29cfeabcbd1f0b732cc3bd9194d4b5d76ae08557996e1999494895927a99d773267f4a24461deca6abf571c333a8889384de90ad293b8f67c70dfc4cc992aab35f091a6aa29ac7ed295093aaeaf4bd5fae88b5395f7d87f4bd86095245c2af57e666322621ca7bfb5e10eafc78be378c335ccb29e5e47a3e5253d6949ee64afa5e5373ec1a269ea97512a2a5a27694a9b435cb78f8de47a5e2eca7459dc2647d30ef65253daba66488c329d33a888f2649d294d725ccb2c48ca9d168107d9fefe999332ecb729ebe44c4392a3cab47d2ae99cf4b157861da53325d7b35cb78f8a3a7aa8d5e5ea9) (k 7 14 0x2b54d1314f6aebd847a8e72574af998b2a7b5dcc93da88bf2bed3a32fa30d5a9ed2ca28c34eac4b38ee40a3a0f7670fa3d9dc2555e5d98e660c733378255c3670a2d9ca54adc427a1c70ae2a6952d198c5791f7b1dc4a90e816184793d2b49d5497e52903671dd4e2163f9068fb24891e45dc64a2aba1fd5a0f5499e8e14eaa51735)) (br 133 (k 7 14 0x4643ea32464b1bd857d74d747ca7459194f54b32cc64f66a2bccb2dc2c662a79f8656bab2cc54d5153d263514d4e1466cebd17a12a43962af2babf10ea3459494e4af2fd5f13b5148598cfd4e5253d4e44e54598cfd32a9) (k 8 18 0x9751ca72ec51c99922b116faba664af3e35d5e5b98693cbca38ca7a31e4895a64ae29f8b795cbe62147493252b5643191695cc63abd28e16e4b9865da7e5fd1d238ca7a12f95d25598ea5a95262193494fd2b09fd5d2baecc54597895cbe7a465594ae72384d55652b968aca5a4bcb75ec64e12933d4e68ea929a4e9923253996a7623c6b59c4cea2ac88fa4b84a128e64c64574a728abdb0c3f92e57ad3339c95525f3951c58b263230ca3ccdc2a99a84cca730d4b9ace52516e53b24ac94713b393266b190a72dc7b30d1e57919b3893c654526a9dce51daad257a4d45fcafa38c9abad59729397aaf1fd5fa6c64546329ecbd1d135bfa8e9792f5bb8497ce65713)))))
(br 130 (br 136 (k 6 13 0x9cb6c47d0d25d176197e6bb84b117e5a55d4e5124e52ed5032e6b6954886a33514e92b4d50d9cb14314d52c4b94bc84518b938642baad248850c84dba8a72dd) (k 8 15 0x4b4d529296944dd1336a9b69106d9533948ae46e86d93f395ca844492e6eac44349d5f54d14edd314bd0f64296e915484e4a962972914c8a92456229499132c52c4b950c644e67e8f8659bcbf13a4893c969649f98c378ba52a6a6d8b8ae98665a75452b72d8686d0fe8f9ec96a6a89294dd2fccb548b726495896274de5bb544e4a9529124bb2d3ee112a4f9b6214a313e3fb2c37a6a5b9b6971174fa3e431c254946d232c58a3eaba5cbe18a4c96ae118aa9284da25c9f3d97e272a9384b91525b96251af4bf1422f5522751d17d72db1c21fd194c96ec521a2d692a663245d5258972d59f8952f4a3a6a5baa49126b19196b1152e1135465b654ae5bb21)) (br 125 (k 8 18 0x6325291a8e2fcee3545fcd51647cc62c4bf28ee20fe8fcd4dd2949ac8d47b38bf296aca7a589465fa3f35ae94b2fcb128e7e1d4b7354a54c4dd4f4b14fe56a90429733f28a5acac544a15496296cd6528c8a94d54588a54224a525d319589e9ab2948ca39f8d55649528cb14f66a4d4cfa5291b1625cfd7e2c288a7b354fc9fafd8a9f1595444ecd43f97e3553f2d475c22464b9bb45246449baa91465893e5fad449efe5fcb65210e5897ea91dc5197e9f9884f4a33faa4912746f24652afe23172226a8874f4a3292bf0a3244ad9693254b54c37092d28cc35885f8a39f94aa924e9fce59212a589469cb24bf5ac348c9ba21cb128d5248cdda291f5a8a3464b14eaf447d868e89faa44fd52d72d5c248d29474b728d7a5c97e1336913e6197a5bcbf4c96f230bd4a5333f6285baf5bb21) (br 146 (k 0 0 0x0) (br 136 (br 144 (k 6 11 0xcb09d999864cb14a12c427c7f47d17629aa58972971b66189ba2e7f35c55e2e61d158a589436a88b70c8c50a3e6a8b94e922588a14592a2fe2edd) (k 8 19 0x16b293332eac197f17434518f655d2e45d0d528db45dba918b1224a1264e1316d29d17e4ad3d3f8da4889f2fd1f5193d998c321a4357db28c2d094d94b24b114e8ba66d51b6a4a1aa597ec5b48a4ab29aa536927b3126723d294d295234c5a12c53d165525a14a592569aa588bf62da732625594649123ea328f3322e252c8ac34d4c48d5f50d649c236d4b2fd0d62da7025250d292a3a7a5194799d76ea2eaaca96659b661972629628918a648c329d1736d34998c55555f8b986a5a8aa45553d47d31ae93749d5fa495d29cc34ce6a324c331427cdbabdae1a09136cfe3689aa7d2e37dfcacd7c49d9f17f56daf93b3f5791a9a314a93dafe2f4529630d5d2bb8526eafd25b62bd7f1514f6d6acac6a5c7c6da975f49e562be93b6d4b9a8c30a393b24ad3561b39)) (k 8 16 0xb55153915d3f9464f4613156a9691d4fd592a5359cd844fc8bafd1f9396e45e86912845aa72548a3314b750d354f9274d67e524cb29d7f3127e5f923595595353b4d662a8ac4589aa9193117b4517a6ace53227296b24bd538a6ab29927296b24b1ae9871925a8e93a525194c5515943fd6454aa34d28b35475160c93f8c53253e5fcb46489b65906a90de9d8b885274518f25254d51ed21b47ba2aa53223e872c586e10b39b6b5dbcbf988d529cb59f8e125c38632a292ab59865396b3fa38c35ac59d69595318caba26319676d653b54a108cad250d64e14cad661b14bd143286b25ead6463145eb863b21))))))))

theorem main : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro c p hlo hhi hc hp hq hsym hr hb
  have hpv : p = 114 := by omega
  subst hpv
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use [(113, true), (124, false), (118, false), (117, true), (130, false), (133, false), (136, true)] hsym (closedAll).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hp]
      · simp [hq]
      · have hcell : c 119 = 1 := hmem (119, 1) (by decide)
        simp [hcell]
      · have hcell : c 118 = 0 := hmem (118, 0) (by decide)
        simp [hcell]
      · have hcell : c 131 = 1 := hmem (131, 1) (by decide)
        simp [hcell]
      · have hcell : c 134 = 1 := hmem (134, 1) (by decide)
        simp [hcell]
      · have hcell : c 137 = 0 := hmem (137, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, true), (132, false), (105, false), (102, false), (126, false), (135, true)] hsym ((closedAll).2).1 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 0 := hmem (136, 0) (by decide)
        simp [hcell]
    )
  · exact use [(113, true), (124, false), (118, false), (117, false), (116, false), (115, true), (132, false), (105, false), (102, false), (126, false), (135, false)] hsym ((closedAll).2).2 (by decide) (by decide) hr hb (by
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · have hcell : c 127 = 1 := hmem (127, 1) (by decide)
        simp [hcell]
      · have hcell : c 136 = 1 := hmem (136, 1) (by decide)
        simp [hcell]
    )

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4.main
